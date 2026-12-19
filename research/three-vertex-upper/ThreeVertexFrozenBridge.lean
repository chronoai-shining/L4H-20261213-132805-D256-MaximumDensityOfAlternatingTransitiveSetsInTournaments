import Target
import ThreeVertexPairCounts
import Mathlib

namespace AlternatingTriples

open Finset

private theorem sublists_eq {A : Type} (items : List A) (m : ℕ) :
    sikoraKucSubsetsOfSize items m = items.sublistsLen m := by
  induction items generalizing m with
  | nil => cases m <;> simp [sikoraKucSubsetsOfSize]
  | cons a items ih =>
    cases m with
    | zero => simp [sikoraKucSubsetsOfSize]
    | succ m => simp [sikoraKucSubsetsOfSize, ih]

private theorem sets_eq (n m : ℕ) :
    sikoraKucVertexSets n m = (List.ofFn (fun i : Fin n => i)).sublistsLen m :=
  sublists_eq _ _

private theorem sorted_vertices {n m : ℕ} {l : List (Fin n)}
    (member : l ∈ sikoraKucVertexSets n m) : l.length = m ∧ l.SortedLT := by
  rw [sets_eq] at member
  obtain ⟨sub,len⟩ := List.mem_sublistsLen.mp member
  have sorted : (List.ofFn (fun i : Fin n => i)).SortedLT := by
    rw [List.sortedLT_iff_pairwise, List.pairwise_iff_get]
    simp
  exact ⟨len, List.sortedLT_iff_pairwise.mpr (sorted.pairwise.sublist sub)⟩

private def isOrderedTriple {n : ℕ} (T : SikoraKucColouredTournament n)
    (triple : Fin n × Fin n × Fin n) : Prop :=
  T.arc triple.1 triple.2.1 ∧ T.arc triple.2.1 triple.2.2 ∧
    T.arc triple.1 triple.2.2 ∧ T.colour triple.1 = T.colour triple.2.2 ∧
    T.colour triple.1 ≠ T.colour triple.2.1

private theorem has_ordered_triple {n : ℕ} (T : SikoraKucColouredTournament n)
    {l : List (Fin n)} (len : l.length = 3) (alt : sikoraKucAlternating T l) :
    ∃ triple, isOrderedTriple T triple ∧
      ∀ v, v ∈ l ↔ v = triple.1 ∨ v = triple.2.1 ∨ v = triple.2.2 := by
  obtain ⟨order,hmem,edge,alt⟩ := alt
  let i₁ : Fin l.length := ⟨0,by omega⟩
  let i₂ : Fin l.length := ⟨1,by omega⟩
  let i₃ : Fin l.length := ⟨2,by omega⟩
  have h₁₂ := alt i₁ i₂ rfl
  have h₂₃ := alt i₂ i₃ rfl
  have same : T.colour (order i₁) = T.colour (order i₃) := by
    cases hc₁ : T.colour (order i₁) <;> cases hc₂ : T.colour (order i₂) <;>
      cases hc₃ : T.colour (order i₃) <;> simp_all
  refine ⟨(order i₁,order i₂,order i₃),
    ⟨edge i₁ i₂ (by exact Nat.zero_lt_succ _) , edge i₂ i₃ (show 1 < 2 by decide), edge i₁ i₃ (show 0 < 2 by decide),same,h₁₂⟩,?_⟩
  intro v
  rw [hmem]
  constructor
  · rintro ⟨i,rfl⟩
    have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by
      have := i.isLt
      omega
    rcases hi with hi | hi | hi
    · exact Or.inl (congrArg order (show i = i₁ from Fin.ext hi))
    · exact Or.inr (Or.inl (congrArg order (show i = i₂ from Fin.ext hi)))
    · exact Or.inr (Or.inr (congrArg order (show i = i₃ from Fin.ext hi)))
  · rintro (h | h | h)
    · exact ⟨i₁,h.symm⟩
    · exact ⟨i₂,h.symm⟩
    · exact ⟨i₃,h.symm⟩

noncomputable def orderedTriples {n : ℕ} (T : SikoraKucColouredTournament n) :
    Finset (Fin n × Fin n × Fin n) := by
  classical
  exact univ.filter (isOrderedTriple T)

theorem frozen_count_le_ordered_triple_count {n : ℕ} (T : SikoraKucColouredTournament n) :
    sikoraKucAlternatingCount 3 T ≤ (orderedTriples T).card := by
  classical
  let pass (l : List (Fin n)) := @decide (sikoraKucAlternating T l) (Classical.propDecidable _)
  let masks := ((sikoraKucVertexSets n 3).filter pass)
  have nodup : masks.Nodup := by
    apply List.Nodup.filter
    rw [sets_eq]
    exact List.nodup_sublistsLen _ (List.nodup_ofFn.mpr Function.injective_id)
  change masks.length ≤ (orderedTriples T).card
  rw [← List.toFinset_card_of_nodup nodup]
  have witness (l : {l // l ∈ masks.toFinset}) :=
    have lm := List.mem_toFinset.mp l.prop
    have data := List.mem_filter.mp lm
    has_ordered_triple T (sorted_vertices data.1).1 (of_decide_eq_true data.2)
  choose chooseTriple props members using witness
  let embed (l : ↥masks.toFinset) : ↥(orderedTriples T) :=
    ⟨chooseTriple l, by
      simp only [orderedTriples, mem_filter, mem_univ, true_and]
      exact props l⟩
  have injective : Function.Injective embed := by
    intro l w eq
    have selected : chooseTriple l = chooseTriple w :=
      congrArg (fun x : ↥(orderedTriples T) => x.val) eq
    have sl := (sorted_vertices (List.mem_filter.mp (List.mem_toFinset.mp l.prop)).1).2
    have sw := (sorted_vertices (List.mem_filter.mp (List.mem_toFinset.mp w.prop)).1).2
    apply Subtype.ext
    apply sl.eq_of_mem_iff sw
    intro v
    rw [members l v, members w v, selected]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective embed injective

theorem exact_frozen_three_vertex_upper {n : ℕ} (T : SikoraKucColouredTournament n) :
    24 * (sikoraKucAlternatingCount 3 T : ℝ) ≤ (n : ℝ)^3 -
      (if n % 2 = 0 then 4 else 1)*(n : ℝ) := by
  classical
  let P := {v : Fin n // T.colour v = true}
  let Q := {v : Fin n // T.colour v ≠ true}
  let p := Fintype.card P
  let q := Fintype.card Q
  let red : Fin p ≃ P := (Fintype.equivFin P).symm
  let blue : Fin q ≃ Q := (Fintype.equivFin Q).symm
  have size : p + q = n := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr (Equiv.sumCompl (fun v : Fin n => T.colour v = true))
  let M (i : Fin p) (j : Fin q) := decide (T.arc (red i).val (blue j).val)
  let dP (i j : Fin p) := decide (T.arc (red i).val (red j).val)
  let dQ (i j : Fin q) := decide (T.arc (blue j).val (blue i).val)
  have arcs {x y : Fin n} (edge : T.arc x y) : ¬T.arc y x := by
    have diff : x ≠ y := by
      rintro rfl
      exact T.loopless _ edge
    rcases T.exactlyOneArc x y diff with xy | yx
    · exact xy.2
    · exact False.elim (yx.2 edge)
  have dirP (i j : Fin p) (diff : i ≠ j) : dP i j ≠ dP j i := by
    have diff' : (red i).val ≠ (red j).val := fun same => diff (red.injective (Subtype.ext same))
    rcases T.exactlyOneArc _ _ diff' with e | e
    · simp [dP,e.1,e.2]
    · simp [dP,e.1,e.2]
  have dirQ (i j : Fin q) (diff : i ≠ j) : dQ i j ≠ dQ j i := by
    have diff' : (blue i).val ≠ (blue j).val := fun same => diff (blue.injective (Subtype.ext same))
    rcases T.exactlyOneArc _ _ diff' with e | e
    · simp [dQ,e.1,e.2]
    · simp [dQ,e.1,e.2]
  let redTriples := (univ : Finset (Fin p × Fin p × Fin q)).filter (satisfiesSide M dP)
  let blueTriples := (univ : Finset (Fin q × Fin q × Fin p)).filter
    (satisfiesSide (fun j i => M i j) dQ)
  let mapTriple (z : ↥(orderedTriples T)) : ↥redTriples ⊕ ↥blueTriples := by
    have h : isOrderedTriple T z.val := (mem_filter.mp z.prop).2
    obtain ⟨first,second,ac,col,diff⟩ := h
    by_cases c : T.colour z.val.1 = true
    · have mid : T.colour z.val.2.1 ≠ true := c ▸ Ne.symm diff
      have last : T.colour z.val.2.2 = true := col.symm.trans c
      let a := red.symm ⟨z.val.1,c⟩
      let b := blue.symm ⟨z.val.2.1,mid⟩
      let c' := red.symm ⟨z.val.2.2,last⟩
      exact Sum.inl ⟨(a,c',b), mem_filter.mpr ⟨mem_univ _, by
        simp [satisfiesSide, a,b,c', M,dP,first,ac,arcs second]⟩⟩
    · have mid : T.colour z.val.2.1 = true := by
        cases h : T.colour z.val.2.1 <;> cases h' : T.colour z.val.1 <;> simp_all
      have last : T.colour z.val.2.2 ≠ true := col ▸ c
      let a := blue.symm ⟨z.val.1,c⟩
      let b := red.symm ⟨z.val.2.1,mid⟩
      let c' := blue.symm ⟨z.val.2.2,last⟩
      exact Sum.inr ⟨(c',a,b), mem_filter.mpr ⟨mem_univ _, by
        simp [satisfiesSide, a,b,c', M,dQ,second,ac,arcs first]⟩⟩
  let decode : ↥redTriples ⊕ ↥blueTriples → Fin n × Fin n × Fin n :=
    Sum.elim
      (fun z => ((red z.val.1).val,(blue z.val.2.2).val,(red z.val.2.1).val))
      (fun z => ((blue z.val.2.1).val,(red z.val.2.2).val,(blue z.val.1).val))
  have decodeEq (z : ↥(orderedTriples T)) : decode (mapTriple z) = z.val := by
    unfold mapTriple
    dsimp only
    split <;> simp [decode]
  have injective : Function.Injective mapTriple := by
    intro z w eq
    apply Subtype.ext
    simpa only [decodeEq] using congrArg decode eq
  have natBound : (orderedTriples T).card ≤ redTriples.card + blueTriples.card := by
    simpa only [Fintype.card_sum, Fintype.card_coe] using
      Fintype.card_le_of_injective mapTriple injective
  have realBound : (sikoraKucAlternatingCount 3 T : ℝ) ≤
      (redTriples.card : ℝ) + (blueTriples.card : ℝ) := by
    exact_mod_cast (frozen_count_le_ordered_triple_count T).trans natBound
  obtain bound := matrix_triple_bound M dP dQ dirP dirQ
  have castSize : (p : ℝ) + (q : ℝ) = (n : ℝ) := by exact_mod_cast size
  rw [directedCount_eq_card, directedCount_eq_card, size, castSize] at bound
  change 24 * ((redTriples.card : ℝ)+(blueTriples.card : ℝ)) ≤ _ at bound
  linarith

end AlternatingTriples

#print axioms AlternatingTriples.frozen_count_le_ordered_triple_count

#print axioms AlternatingTriples.exact_frozen_three_vertex_upper
