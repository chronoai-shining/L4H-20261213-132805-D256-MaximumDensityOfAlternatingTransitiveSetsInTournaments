import Mathlib

namespace AlternatingMoments

open Finset

theorem even_weighted_moment {Ω : Type*} [Fintype Ω]
    (weight profile : Ω → ℝ) (nonnegative : ∀ z, 0 ≤ weight z)
    (k : ℕ) : 0 ≤ ∑ z, weight z * profile z ^ (2 * k) := by
  apply Finset.sum_nonneg
  intro z _
  exact mul_nonneg (nonnegative z) ((even_two_mul k).pow_nonneg _)

def threshold {n : ℕ} (cut : Fin n) (position : Fin (n + 1)) : ℝ :=
  if cut.val < position.val then -1 else 1

private theorem threshold_pair {n : ℕ} (x y : Fin (n + 1)) (h : x ≤ y) (cut : Fin n) :
    threshold cut x * threshold cut y =
      if x.val ≤ cut.val ∧ cut.val < y.val then -1 else 1 := by
  have ord : x.val ≤ y.val := h
  unfold threshold
  split_ifs <;> norm_num <;> omega

def productThreshold {n m : ℕ} (cuts : Fin m → Fin n) (x : Fin (n+1)) : ℝ :=
  ∏ j, threshold (cuts j) x

theorem summed_kernel_powers (n m : ℕ) (x y : Fin (n+1)) :
    (∑ cut : Fin n, threshold cut x * threshold cut y) ^ m =
      ∑ cuts : Fin m → Fin n, productThreshold cuts x * productThreshold cuts y := by
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro cuts _
  simp only [productThreshold, Finset.prod_mul_distrib]

theorem kernel_positive_semidefinite (n m : ℕ) (profile : Fin (n+1) → ℝ) :
    0 ≤ ∑ x, ∑ y, profile x * profile y *
      (∑ cut : Fin n, threshold cut x * threshold cut y) ^ m := by
  calc
    0 ≤ ∑ cuts : Fin m → Fin n, (∑ x, profile x * productThreshold cuts x)^2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    _ = _ := by
      simp only [summed_kernel_powers, pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s := (univ : Finset (Fin m → Fin n)))]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm (s := (univ : Finset (Fin m → Fin n)))]
      exact Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun cuts _ => by ring))

theorem unsigned_coefficient_nonnegative (n m k : ℕ) (profile : Fin (n+1) → ℝ) :
    0 ≤ ∑ locations : Fin (2*k) → Fin (n+1),
      (∏ j, profile (locations j)) *
        (∑ cut : Fin n, ∏ j, threshold cut (locations j)) ^ m := by
  have factor :
      (∑ locations : Fin (2*k) → Fin (n+1),
        (∏ j, profile (locations j)) *
          (∑ cut : Fin n, ∏ j, threshold cut (locations j)) ^ m) =
      ∑ cuts : Fin m → Fin n, (∑ x, profile x * productThreshold cuts x) ^ (2*k) := by
    simp only [Fintype.sum_pow, Finset.mul_sum, productThreshold]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro cuts _
    apply Finset.sum_congr rfl
    intro locations _
    rw [Finset.prod_mul_distrib, Finset.prod_comm]
  rw [factor]
  apply Finset.sum_nonneg
  intro cuts _
  exact (even_two_mul k).pow_nonneg _

end AlternatingMoments

#print axioms AlternatingMoments.summed_kernel_powers
#print axioms AlternatingMoments.kernel_positive_semidefinite

#print axioms AlternatingMoments.unsigned_coefficient_nonnegative
