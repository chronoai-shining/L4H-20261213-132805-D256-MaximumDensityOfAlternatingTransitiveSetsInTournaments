import ThreeVertexBoundArithmetic
import Mathlib

namespace AlternatingTriples

open Finset

private def oneIf (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

private def pairCount {p q : ℕ} (M : Fin p → Fin q → Bool)
    (i j : Fin p) : ℝ :=
  ∑ k, oneIf (M i k = true ∧ M j k = false)

private def degree {p q : ℕ} (M : Fin p → Fin q → Bool) (i : Fin p) : ℝ :=
  ∑ k, oneIf (M i k = true)

private def columnDegree {p q : ℕ} (M : Fin p → Fin q → Bool) (k : Fin q) : ℝ :=
  ∑ i, oneIf (M i k = true)

theorem pair_difference_eq {p q : ℕ} (M : Fin p → Fin q → Bool) (i j : Fin p) :
    pairCount M j i - pairCount M i j = degree M j - degree M i := by
  unfold pairCount degree
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  cases h1 : M i k <;> cases h2 : M j k <;> norm_num [oneIf, h1, h2]

private theorem pair_products_column {p q : ℕ} (M : Fin p → Fin q → Bool) (k : Fin q) :
    (∑ i : Fin p, ∑ j : Fin p, oneIf (M i k = true ∧ M j k = false)) =
      columnDegree M k * ((p : ℝ) - columnDegree M k) := by
  have point (i j : Fin p) : oneIf (M i k = true ∧ M j k = false) =
      oneIf (M i k = true) * (1 - oneIf (M j k = true)) := by
    cases hi : M i k <;> cases hj : M j k <;> norm_num [oneIf, hi, hj]
  simp_rw [point, ← mul_sum, ← sum_mul, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, columnDegree]

theorem all_ordered_pairs_eq_column_products {p q : ℕ} (M : Fin p → Fin q → Bool) :
    (∑ i, ∑ j, pairCount M i j) =
      ∑ k, (columnDegree M k * ((p : ℝ) - columnDegree M k)) := by
  unfold pairCount
  conv_lhs =>
    arg 2
    intro i
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl (fun k _ => pair_products_column M k)

theorem oriented_pair_le {p q : ℕ} (M : Fin p → Fin q → Bool)
    (preference : Fin p → Fin p → Bool)
    (i j : Fin p) (increasing : degree M i ≤ degree M j) :
    2 * (if preference i j then pairCount M i j else pairCount M j i) ≤
      pairCount M i j + pairCount M j i + (degree M j - degree M i) := by
  have difference := pair_difference_eq M i j
  split_ifs <;> linarith

private theorem finite_linear_score {p : ℕ} (f : Fin p → ℝ) :
    (∑ i : Fin p, ∑ j : Fin p, if i < j then f j - f i else 0) =
      ∑ i : Fin p, (2*(i.val : ℝ)+1-(p : ℝ))*f i := by
  have split (i j : Fin p) : (if i < j then f j - f i else 0) =
      (if i < j then f j else 0) - (if i < j then f i else 0) := by
    split_ifs <;> simp
  simp_rw [split, sum_sub_distrib]
  rw [sum_comm (f := fun i j : Fin p => if i < j then f j else 0)]
  have lower (i : Fin p) :
      (∑ j : Fin p, if j < i then f i else 0) = (i.val : ℝ)*f i := by
    rw [← sum_filter]
    have identify : (univ : Finset (Fin p)).filter (fun j => j < i) = Iio i := by ext j; simp
    rw [identify, sum_const, Fin.card_Iio, nsmul_eq_mul]
  have upper (i : Fin p) :
      (∑ j : Fin p, if i < j then f i else 0) = ((p : ℝ)-1-(i.val : ℝ))*f i := by
    rw [← sum_filter]
    have identify : (univ : Finset (Fin p)).filter (fun j => i < j) = Ioi i := by ext j; simp
    rw [identify, sum_const, Fin.card_Ioi, nsmul_eq_mul]
    have cast : ((p-1-i.val : ℕ) : ℝ) = (p : ℝ)-1-(i.val : ℝ) := by
      have bound := i.isLt
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [cast]
  simp_rw [lower, upper, ← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => by ring)

private theorem unordered_agrees {p q : ℕ} (M : Fin p → Fin q → Bool) :
    (∑ i : Fin p, ∑ j : Fin p, if i < j then pairCount M i j + pairCount M j i else 0) =
      ∑ i : Fin p, ∑ j : Fin p, pairCount M i j := by
  have diagonal (i : Fin p) : pairCount M i i = 0 := by
    unfold pairCount
    apply sum_eq_zero
    intro k _
    cases M i k <;> simp [oneIf]
  have split (i j : Fin p) :
      (if i < j then pairCount M i j+pairCount M j i else 0) =
        (if i < j then pairCount M i j else 0) +
          (if i < j then pairCount M j i else 0) := by
    split_ifs <;> simp
  simp_rw [split, sum_add_distrib]
  rw [sum_comm (f := fun i j : Fin p => if i < j then pairCount M j i else 0)]
  simp_rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h,not_lt_of_gt h]
  · simp [diagonal]
  · simp [h,not_lt_of_gt h]

theorem alternating_with_oriented_endpoints_le {p q : ℕ} (M : Fin p → Fin q → Bool)
    (preference : Fin p → Fin p → Bool) (sorted : Monotone (degree M)) :
    2 * (∑ i : Fin p, ∑ j : Fin p,
      if i < j then (if preference i j then pairCount M i j else pairCount M j i) else 0) ≤
      (∑ k : Fin q, columnDegree M k * ((p : ℝ) - columnDegree M k)) +
        (∑ i : Fin p, (2*(i.val : ℝ)+1-(p : ℝ))*degree M i) := by
  have main :
      2 * (∑ i : Fin p, ∑ j : Fin p,
        if i < j then (if preference i j then pairCount M i j else pairCount M j i) else 0) ≤
      (∑ i : Fin p, ∑ j : Fin p, if i < j then pairCount M i j+pairCount M j i else 0) +
        (∑ i : Fin p, ∑ j : Fin p, if i < j then degree M j-degree M i else 0) := by
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    by_cases hij : i<j
    · simp only [ite_eq_left hij]
      exact oriented_pair_le M preference i j (sorted hij.le)
    · simp [hij]
  rw [unordered_agrees, all_ordered_pairs_eq_column_products, finite_linear_score] at main
  exact main

private def countSide {p q : ℕ} (M : Fin p → Fin q → Bool)
    (direction : Fin p → Fin p → Bool) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin p,
    if i < j then (if direction i j then pairCount M i j else pairCount M j i) else 0

private def integerDegree {p q : ℕ} (M : Fin p → Fin q → Bool) (i : Fin p) : ℤ :=
  ((univ.filter (fun k => M i k = true)).card : ℤ)

private theorem cast_integerDegree {p q : ℕ} (M : Fin p → Fin q → Bool) (i : Fin p) :
    (integerDegree M i : ℝ) = degree M i := by
  simp only [integerDegree, Int.cast_natCast, degree, oneIf, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem sorted_matrix_triple_bound {p q : ℕ} (M : Fin p → Fin q → Bool)
    (leftDir : Fin p → Fin p → Bool) (rightDir : Fin q → Fin q → Bool)
    (sortedRows : Monotone (degree M))
    (sortedColumns : Monotone (degree fun j i => M i j)) :
    24 * (countSide M leftDir + countSide (fun j i => M i j) rightDir) ≤
      ((p : ℝ)+(q : ℝ))^3 -
        (if (p+q)%2=0 then 4 else 1)*((p : ℝ)+(q : ℝ)) := by
  let Mt := fun j i => M i j
  have left := alternating_with_oriented_endpoints_le M leftDir sortedRows
  have right := alternating_with_oriented_endpoints_le Mt rightDir sortedColumns
  have termL : columnDegree M = degree Mt := rfl
  have termR : columnDegree Mt = degree M := rfl
  rw [termL] at left
  rw [termR] at right
  let a (i : ℕ) : ℤ := if hi : i < p then integerDegree M ⟨i,hi⟩ else 0
  let b (i : ℕ) : ℤ := if hi : i < q then integerDegree Mt ⟨i,hi⟩ else 0
  let d₁ (i : ℕ) : ℝ := a i
  let d₂ (i : ℕ) : ℝ := b i
  have restrictL (i : Fin p) : d₁ i.val = degree M i := by
    simp [d₁, a, i.isLt, cast_integerDegree]
  have restrictR (i : Fin q) : d₂ i.val = degree Mt i := by
    simp [d₂, b, i.isLt, cast_integerDegree]
  have sumL := Fin.sum_univ_eq_sum_range
    (fun i : ℕ => d₁ i * ((q : ℝ)-d₁ i) + (2*(i : ℝ)+1-(p : ℝ))*d₁ i) p
  have sumR := Fin.sum_univ_eq_sum_range
    (fun i : ℕ => d₂ i * ((p : ℝ)-d₂ i) + (2*(i : ℝ)+1-(q : ℝ))*d₂ i) q
  have count :
      2 * (countSide M leftDir + countSide Mt rightDir) ≤
      (∑ i ∈ range p, (d₁ i * ((q : ℝ)-d₁ i) + (2*(i : ℝ)+1-(p : ℝ))*d₁ i)) +
      (∑ i ∈ range q, (d₂ i * ((p : ℝ)-d₂ i) + (2*(i : ℝ)+1-(q : ℝ))*d₂ i)) := by
    rw [← sumL, ← sumR]
    simp only [restrictL, restrictR, sum_add_distrib]
    unfold countSide
    linarith
  split_ifs with parity
  · exact exact_even_three_vertex_bound p q a b _ parity count
  · simpa only [one_mul] using exact_odd_three_vertex_bound p q d₁ d₂ _ count


def directedCount {p q : ℕ} (M : Fin p → Fin q → Bool)
    (direction : Fin p → Fin p → Bool) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin p, if direction i j then pairCount M i j else 0

theorem count_side_eq_directed {p q : ℕ} (M : Fin p → Fin q → Bool)
    (direction : Fin p → Fin p → Bool)
    (opposite : ∀ i j, i ≠ j → direction i j ≠ direction j i) :
    countSide M direction = directedCount M direction := by
  let f (i j : Fin p) := if direction i j then pairCount M i j else 0
  have diagonal (i : Fin p) : f i i = 0 := by
    have zero : pairCount M i i = 0 := by
      apply sum_eq_zero
      intro k _
      cases M i k <;> simp [oneIf]
    simp [f,zero]
  have switch (i j : Fin p) (hij : i < j) :
      (if direction i j then pairCount M i j else pairCount M j i) = f i j + f j i := by
    have hands := opposite i j hij.ne
    cases hi : direction i j <;> cases hj : direction j i <;> simp_all [f]
  unfold countSide directedCount
  change (∑ i, ∑ j, if i < j then (if direction i j then pairCount M i j else pairCount M j i) else 0) =
    ∑ i, ∑ j, f i j
  have split (i j : Fin p) :
      (if i < j then (if direction i j then pairCount M i j else pairCount M j i) else 0) =
        (if i < j then f i j else 0) + (if i < j then f j i else 0) := by
    by_cases hij : i < j
    · simpa [hij] using switch i j hij
    · simp [hij]
  simp_rw [split, sum_add_distrib]
  rw [sum_comm (f := fun i j : Fin p => if i < j then f j i else 0)]
  simp_rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h,not_lt_of_gt h]
  · simp [diagonal]
  · simp [h,not_lt_of_gt h]

private theorem directedCount_renumber {p q : ℕ} (M : Fin p → Fin q → Bool)
    (direction : Fin p → Fin p → Bool) (r : Equiv.Perm (Fin p)) (s : Equiv.Perm (Fin q)) :
    directedCount (fun i j => M (r i) (s j)) (fun i j => direction (r i) (r j)) =
      directedCount M direction := by
  have pair (i j : Fin p) :
      pairCount (fun i j => M (r i) (s j)) i j = pairCount M (r i) (r j) := by
    unfold pairCount
    exact Equiv.sum_comp s (fun k => oneIf (M (r i) k = true ∧ M (r j) k = false))
  simp only [directedCount, pair]
  have inner (i : Fin p) :
      (∑ j, if direction (r i) (r j) then pairCount M (r i) (r j) else 0) =
        ∑ j, if direction (r i) j then pairCount M (r i) j else 0 :=
    Equiv.sum_comp r (fun j => if direction (r i) j then pairCount M (r i) j else 0)
  simp only [inner]
  exact Equiv.sum_comp r (fun i => ∑ j, if direction i j then pairCount M i j else 0)

theorem matrix_triple_bound {p q : ℕ} (M : Fin p → Fin q → Bool)
    (leftDir : Fin p → Fin p → Bool) (rightDir : Fin q → Fin q → Bool)
    (leftOpposite : ∀ i j, i ≠ j → leftDir i j ≠ leftDir j i)
    (rightOpposite : ∀ i j, i ≠ j → rightDir i j ≠ rightDir j i) :
    24 * (directedCount M leftDir + directedCount (fun j i => M i j) rightDir) ≤
      ((p : ℝ)+(q : ℝ))^3 -
        (if (p+q)%2=0 then 4 else 1)*((p : ℝ)+(q : ℝ)) := by
  classical
  let leftSort := Tuple.sort (degree M)
  let rightSort := Tuple.sort (degree (fun j i => M i j))
  let R (i : Fin p) (j : Fin q) := M (leftSort i) (rightSort j)
  let l (i j : Fin p) := leftDir (leftSort i) (leftSort j)
  let r (i j : Fin q) := rightDir (rightSort i) (rightSort j)
  have newLeft (i : Fin p) : degree R i = degree M (leftSort i) := by
    unfold degree R
    exact Equiv.sum_comp rightSort (fun k => oneIf (M (leftSort i) k = true))
  have newRight (j : Fin q) : degree (fun j i => R i j) j = degree (fun j i => M i j) (rightSort j) := by
    unfold degree R
    exact Equiv.sum_comp leftSort (fun i => oneIf (M i (rightSort j) = true))
  have leftMonotone : Monotone (degree R) := by
    intro i j hij
    rw [newLeft,newLeft]
    exact Tuple.monotone_sort (degree M) hij
  have rightMonotone : Monotone (degree (fun j i => R i j)) := by
    intro i j hij
    rw [newRight,newRight]
    exact Tuple.monotone_sort (degree fun j i => M i j) hij
  have bound := sorted_matrix_triple_bound R l r leftMonotone rightMonotone
  have leftEnd : ∀ i j, i ≠ j → l i j ≠ l j i :=
    fun i j h => leftOpposite _ _ (fun eq => h (leftSort.injective eq))
  have rightEnd : ∀ i j, i ≠ j → r i j ≠ r j i :=
    fun i j h => rightOpposite _ _ (fun eq => h (rightSort.injective eq))
  rw [count_side_eq_directed R l leftEnd,
    count_side_eq_directed (fun j i => R i j) r rightEnd] at bound
  have leftEq : directedCount R l = directedCount M leftDir :=
    directedCount_renumber M leftDir leftSort rightSort
  have rightEq : directedCount (fun j i => R i j) r = directedCount (fun j i => M i j) rightDir :=
    directedCount_renumber (fun j i => M i j) rightDir rightSort leftSort
  rwa [leftEq,rightEq] at bound

def satisfiesSide {p q : ℕ} (M : Fin p → Fin q → Bool)
    (direction : Fin p → Fin p → Bool) (triple : Fin p × Fin p × Fin q) : Prop :=
  direction triple.1 triple.2.1 = true ∧
    M triple.1 triple.2.2 = true ∧ M triple.2.1 triple.2.2 = false

instance sideDecidable {p q : ℕ} (M : Fin p → Fin q → Bool)
    (direction : Fin p → Fin p → Bool) :
    DecidablePred (satisfiesSide M direction) := fun triple => by
  unfold satisfiesSide
  infer_instance

theorem directedCount_eq_card {p q : ℕ} (M : Fin p → Fin q → Bool)
    (direction : Fin p → Fin p → Bool) :
    directedCount M direction =
      (((univ : Finset (Fin p × Fin p × Fin q)).filter (satisfiesSide M direction)).card : ℝ) := by
  classical
  have point (i j : Fin p) :
      (if direction i j then pairCount M i j else 0) =
        ∑ k : Fin q, oneIf (satisfiesSide M direction (i,j,k)) := by
    unfold pairCount satisfiesSide
    cases h : direction i j <;> simp [h, oneIf]
  simp_rw [directedCount, point, ← Fintype.sum_prod_type', oneIf, ← sum_filter,
    sum_const, nsmul_eq_mul, mul_one]

end AlternatingTriples

#print axioms AlternatingTriples.pair_difference_eq
#print axioms AlternatingTriples.all_ordered_pairs_eq_column_products
#print axioms AlternatingTriples.oriented_pair_le

#print axioms AlternatingTriples.alternating_with_oriented_endpoints_le

#print axioms AlternatingTriples.sorted_matrix_triple_bound

#print axioms AlternatingTriples.matrix_triple_bound
