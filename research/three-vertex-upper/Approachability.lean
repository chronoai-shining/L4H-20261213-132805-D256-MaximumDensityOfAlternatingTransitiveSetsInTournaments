import Target
import Mathlib

open scoped BigOperators

private theorem listsFromSubset {V : Type} (xs : List V) (m : ℕ) {ys : List V}
    (membership : ys ∈ sikoraKucSubsetsOfSize xs m) :
    List.Sublist ys xs ∧ ys.length = m := by
  induction xs generalizing m ys with
  | nil =>
    cases m with
    | zero =>
      have : ys = [] := List.mem_singleton.mp membership
      subst ys
      exact ⟨List.Sublist.slnil, rfl⟩
    | succ m => simp [sikoraKucSubsetsOfSize] at membership
  | cons x xs ih =>
    cases m with
    | zero =>
      have : ys = [] := List.mem_singleton.mp membership
      subst ys
      exact ⟨List.nil_sublist _,rfl⟩
    | succ m =>
      simp only [sikoraKucSubsetsOfSize, List.mem_append, List.mem_map] at membership
      rcases membership with previous | ⟨tail, previous, rfl⟩
      · exact ⟨(ih _ previous).1.cons x, (ih _ previous).2⟩
      · exact ⟨(ih _ previous).1.cons_cons x, by simp [(ih _ previous).2]⟩

private def transitiveColour {n : ℕ} (c : Fin n → Bool) : SikoraKucColouredTournament n where
  arc u v := u < v
  loopless v := lt_irrefl v
  exactlyOneArc u v different := by
    rcases lt_or_gt_of_ne different with h | h
    · exact Or.inl ⟨h,not_lt_of_gt h⟩
    · exact Or.inr ⟨h,not_lt_of_gt h⟩
  colour := c

private def alternatingColour (start : Bool) (i : ℕ) : Bool :=
  if i % 2 = 0 then start else !start

private theorem alternatingColour_succ (start : Bool) (i : ℕ) :
    alternatingColour start i ≠ alternatingColour start (i+1) := by
  unfold alternatingColour
  have one : i % 2 = 0 ↔ ¬ (i+1) % 2 = 0 := by omega
  by_cases even : i % 2 = 0
  · rw [ite_eq_left even,ite_eq_right (one.mp even)]
    cases start <;> decide
  · have odd : (i+1) % 2 = 0 := by omega
    rw [ite_eq_right even,ite_eq_left odd]
    cases start <;> decide

private theorem colouringsPerSet {n m : ℕ} (hm : 0 < m)
    (vertices : List (Fin n)) (hvertices : vertices ∈ sikoraKucVertexSets n m) :
    (by
      classical
      exact 2 * 2^(n-m) ≤ (Finset.univ.filter
        (fun c : Fin n → Bool => sikoraKucAlternating (transitiveColour c) vertices)).card) := by
  classical
  have listed := listsFromSubset (List.ofFn (fun i : Fin n => i)) m hvertices
  have allSorted : (List.ofFn (fun i : Fin n => i)).Pairwise (· < ·) :=
    List.pairwise_ofFn.mpr (fun _ _ order => order)
  have sorted := allSorted.sublist listed.1
  have unique : vertices.Nodup := (List.nodup_ofFn.mpr Function.injective_id).sublist listed.1
  have positive : 0 < vertices.length := listed.2 ▸ hm
  let inside : Fin vertices.length ≃ {v : Fin n // v ∈ vertices} :=
    Equiv.ofBijective (fun i => ⟨vertices.get i, List.get_mem _ _⟩) (by
      refine ⟨fun a b same => ?_, ?_⟩
      · exact (List.nodup_iff_injective_get.mp unique) (congrArg Subtype.val same)
      · rintro ⟨v,hv⟩
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp hv
        exact ⟨i,Subtype.ext hi⟩)
  let outside := {v : Fin n // v ∉ vertices}
  have insideSize : Fintype.card {v : Fin n // v ∈ vertices} = m := by
    rw [← Fintype.card_congr inside, Fintype.card_fin, listed.2]
  have outsideSize : Fintype.card outside = n-m := by
    change Fintype.card {v : Fin n // ¬ v ∈ vertices} = n-m
    rw [Fintype.card_subtype_compl, insideSize, Fintype.card_fin]
  let colour (data : Bool × (outside → Bool)) (v : Fin n) : Bool :=
    if h : v ∈ vertices then alternatingColour data.1 (vertices.idxOf v) else data.2 ⟨v,h⟩
  have insideColour (data : Bool × (outside → Bool)) (i : Fin vertices.length) :
      colour data (vertices.get i) = alternatingColour data.1 i.val := by
    dsimp only [colour]
    rw [dite_eq_left (show vertices.get i ∈ vertices from List.get_mem _ _)]
    rw [List.get_eq_getElem, unique.idxOf_getElem]
  have outsideColour (data : Bool × (outside → Bool)) (v : outside) :
      colour data v.val = data.2 v := by simp [colour, v.property]
  let allowed := Finset.univ.filter
      (fun c : Fin n → Bool => sikoraKucAlternating (transitiveColour c) vertices)
  let embed : Bool × (outside → Bool) ↪ allowed := ⟨fun data => ⟨colour data, by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, vertices.get, ?_, ?_, ?_⟩
    · intro v
      exact List.mem_iff_get
    · intro i j ordered
      exact sorted.rel_get_of_lt ordered
    · intro i j follow
      change colour data (vertices.get i) ≠ colour data (vertices.get j)
      rw [insideColour,insideColour,follow]
      exact alternatingColour_succ _ _⟩, by
    intro a b eq
    have same : colour a = colour b := congrArg Subtype.val eq
    apply Prod.ext
    · let zero : Fin vertices.length := ⟨0,positive⟩
      have starts := congrFun same (vertices.get zero)
      rw [insideColour,insideColour] at starts
      simpa [alternatingColour,zero] using starts
    · funext v
      have others := congrFun same v.val
      rwa [outsideColour,outsideColour] at others⟩
  have cards := Fintype.card_le_of_injective embed embed.injective
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, outsideSize,
    Fintype.card_coe] at cards
  exact cards

private theorem sumFilterCount {C V : Type} [Fintype C] (p : C → V → Bool) (sets : List V) :
    (∑ c : C, (sets.filter (p c)).length) =
      (sets.map (fun vs => ∑ c : C, if p c vs then 1 else 0)).sum := by
  induction sets with
  | nil => simp
  | cons vs rest ih =>
    rw [List.map_cons, List.sum_cons, ← ih, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    cases eq : p c vs <;> simp [eq, Nat.add_comm]

private theorem sumListLower {α : Type} (xs : List α) (f : α → ℕ) (bound : ℕ)
    (all : ∀ x ∈ xs, bound ≤ f x) :
    xs.length * bound ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have first := all x (by simp)
    have last := ih (fun y h => all y (List.mem_cons_of_mem _ h))
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
    omega

theorem sikoraKucApproachabilityExact (m n : ℕ) (hm : 0 < m) (hn : m ≤ n) :
    ∃ T : SikoraKucColouredTournament n,
      (sikoraKucVertexSets n m).length ≤ 2^(m-1) * sikoraKucAlternatingCount m T := by
  classical
  let sets := sikoraKucVertexSets n m
  let p (c : Fin n → Bool) (vs : List (Fin n)) :=
    @decide (sikoraKucAlternating (transitiveColour c) vs) (Classical.propDecidable _)
  let weight := 2 * 2^(n-m)
  let scale := 2^(m-1)
  have oneSet (vs : List (Fin n)) (inList : vs ∈ sets) :
      weight ≤ ∑ c : Fin n → Bool, if p c vs then 1 else 0 := by
    have sumEq :
        (∑ c : Fin n → Bool, if p c vs then 1 else 0) =
          (Finset.univ.filter
            (fun c : Fin n → Bool => sikoraKucAlternating (transitiveColour c) vs)).card := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro c _
      by_cases h : sikoraKucAlternating (transitiveColour c) vs <;> simp [p,h]
    rw [sumEq]
    exact colouringsPerSet hm vs inList
  have weighted : sets.length * weight ≤ ∑ c : Fin n → Bool, (sets.filter (p c)).length := by
    rw [sumFilterCount]
    exact sumListLower sets _ weight oneSet
  have powEq : scale * weight = 2^n := by
    dsimp only [scale,weight]
    rw [← Nat.mul_assoc, ← pow_succ, show m-1+1=m by omega, ← pow_add]
    congr 1
    omega
  by_contra! none
  have each (c : Fin n → Bool) :
      scale * (sets.filter (p c)).length < sets.length := none (transitiveColour c)
  have strict : (∑ c : Fin n → Bool, scale * (sets.filter (p c)).length) <
      ∑ _c : Fin n → Bool, sets.length :=
    Finset.sum_lt_sum (fun c _ => (each c).le) ⟨fun _ => false, Finset.mem_univ _, each _⟩
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul] at strict
  have lower := Nat.mul_le_mul_left scale weighted
  rw [Nat.mul_left_comm scale sets.length weight, powEq, Nat.mul_comm sets.length] at lower
  exact (not_lt_of_ge lower) strict

theorem sikoraKucApproachability (m : ℕ) (hm : 0 < m) :
    ∀ k : ℕ, 0 < k → ∃ N : ℕ, m ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∃ T : SikoraKucColouredTournament n,
        let total := (sikoraKucVertexSets n m).length
        k * total ≤ k * 2^(m-1) * sikoraKucAlternatingCount m T + 2^(m-1) * total := by
  intro k _kPos
  refine ⟨m,le_rfl,fun n hn => ?_⟩
  obtain ⟨T, bound⟩ := sikoraKucApproachabilityExact m n hm hn
  refine ⟨T,?_⟩
  have scaled := Nat.mul_le_mul_left k bound
  rw [← Nat.mul_assoc] at scaled
  exact scaled.trans (Nat.le_add_right _ _)

#print axioms sikoraKucApproachability
