import Mathlib

set_option autoImplicit false

namespace AlternatingTriples

open Finset

def centered (p i : ℕ) : ℝ := 2*(i : ℝ)+1-(p : ℝ)

private theorem sum_centered (p : ℕ) :
    (∑ i ∈ range p, centered p i) = 0 := by
  induction p with
  | zero => simp
  | succ p ih =>
    have shifting (i : ℕ) : centered (p+1) i = centered p i - 1 := by
      simp only [centered, Nat.cast_add, Nat.cast_one]
      ring
    rw [sum_range_succ, shifting, sum_congr rfl (fun i _ => shifting i), sum_sub_distrib, ih]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
    simp only [centered]
    ring

private theorem sum_sq_centered (p : ℕ) :
    (∑ i ∈ range p, (centered p i)^2) = (p : ℝ)*((p : ℝ)^2-1)/3 := by
  induction p with
  | zero => simp
  | succ p ih =>
    have shifting (i : ℕ) :
        (centered (p+1) i)^2 = (centered p i)^2 - 2 * centered p i + 1 := by
      simp only [centered, Nat.cast_add, Nat.cast_one]
      ring
    rw [sum_range_succ, sum_congr rfl (fun i _ => shifting i), sum_add_distrib, sum_sub_distrib,
      ← mul_sum, sum_centered, ih]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one, centered, Nat.cast_succ]
    ring

theorem degree_square_completion (p : ℕ) (q : ℝ) (degree : ℕ → ℝ) :
    4 * (∑ i ∈ range p, (degree i * (q - degree i) + centered p i * degree i)) =
      (p : ℝ)*q^2 + (p : ℝ)*((p : ℝ)^2-1)/3 -
        (∑ i ∈ range p, (2 * degree i - (q + centered p i))^2) := by
  have point (i : ℕ) :
      4 * (degree i * (q - degree i) + centered p i * degree i) +
        (2 * degree i - (q + centered p i))^2 =
        q^2 + 2*q*centered p i + (centered p i)^2 := by ring
  have total := sum_congr (s₁ := range p) rfl (fun i _ => point i)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    sum_centered, sum_sq_centered, mul_zero, add_zero] at total
  rw [sum_add_distrib]
  linarith

theorem exact_odd_three_vertex_bound (p q : ℕ) (a b : ℕ → ℝ) (count : ℝ)
    (counting : 2*count ≤
      (∑ i ∈ range p, (a i * ((q : ℝ)-a i) + centered p i * a i)) +
      (∑ j ∈ range q, (b j * ((p : ℝ)-b j) + centered q j * b j))) :
    24*count ≤ ((p : ℝ)+(q : ℝ))^3 - ((p : ℝ)+(q : ℝ)) := by
  have left := degree_square_completion p q a
  have right := degree_square_completion q p b
  have sqL := sum_nonneg (s := range p) fun i _ => sq_nonneg (2 * a i - ((q : ℝ) + centered p i))
  have sqR := sum_nonneg (s := range q) fun j _ => sq_nonneg (2 * b j - ((p : ℝ) + centered q j))
  nlinarith only [counting,left,right,sqL,sqR]

private theorem one_le_square_when_center_odd (p q i : ℕ) (d : ℤ)
    (even : (p+q) % 2 = 0) :
    1 ≤ (2 * (d : ℝ) - ((q : ℝ) + centered p i))^2 := by
  let h : ℤ := 2*d - ((q : ℤ) + 2*(i : ℤ) + 1 - (p : ℤ))
  have nz : h ≠ 0 := by
    dsimp [h]
    omega
  have cast : (h : ℝ) = 2 * (d : ℝ) - ((q : ℝ) + centered p i) := by
    push_cast [h,centered]
    ring
  rw [← cast]
  rcases lt_or_gt_of_ne nz with neg | pos
  · have below : h ≤ -1 := by omega
    have realBelow : (h : ℝ) ≤ -1 := by exact_mod_cast below
    nlinarith [mul_nonneg (sub_nonneg.mpr realBelow) (sub_nonneg.mpr realBelow)]
  · have above : 1 ≤ h := by omega
    have realAbove : 1 ≤ (h : ℝ) := by exact_mod_cast above
    nlinarith [mul_nonneg (sub_nonneg.mpr realAbove) (sub_nonneg.mpr realAbove)]

theorem exact_even_three_vertex_bound (p q : ℕ) (a b : ℕ → ℤ) (count : ℝ)
    (even : (p+q) % 2 = 0)
    (counting : 2*count ≤
      (∑ i ∈ range p, ((a i : ℝ) * ((q : ℝ)-(a i : ℝ)) + centered p i * (a i : ℝ))) +
      (∑ j ∈ range q, ((b j : ℝ) * ((p : ℝ)-(b j : ℝ)) + centered q j * (b j : ℝ)))) :
    24*count ≤ ((p : ℝ)+(q : ℝ))^3 - 4*((p : ℝ)+(q : ℝ)) := by
  have left := degree_square_completion p q (fun i => (a i : ℝ))
  have right := degree_square_completion q p (fun i => (b i : ℝ))
  have sqL : (p : ℝ) ≤ ∑ i ∈ range p, (2 * (a i : ℝ) - ((q : ℝ) + centered p i))^2 := by
    calc
      (p : ℝ) = ∑ _i ∈ range p, (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => one_le_square_when_center_odd p q i (a i) even
  have sqR : (q : ℝ) ≤ ∑ j ∈ range q, (2 * (b j : ℝ) - ((p : ℝ) + centered q j))^2 := by
    calc
      (q : ℝ) = ∑ _i ∈ range q, (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun i _ =>
        one_le_square_when_center_odd q p i (b i) (by rwa [Nat.add_comm])
  nlinarith only [counting,left,right,sqL,sqR]

end AlternatingTriples

#print axioms AlternatingTriples.degree_square_completion
#print axioms AlternatingTriples.exact_odd_three_vertex_bound

#print axioms AlternatingTriples.exact_even_three_vertex_bound
