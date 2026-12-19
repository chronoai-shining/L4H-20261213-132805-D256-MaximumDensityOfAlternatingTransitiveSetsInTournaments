import ThreeVertexFrozenBridge
import Approachability

namespace AlternatingTriples

private theorem six_times_choose_three {n : ℕ} (hn : 3 ≤ n) :
    6*(n.choose 3 : ℝ) = (n : ℝ)*((n : ℝ)-1)*((n : ℝ)-2) := by
  have h : n.descFactorial 3 = 6*n.choose 3 := by
    simpa only [show Nat.factorial 3 = 6 by decide] using Nat.descFactorial_eq_factorial_mul_choose n 3
  norm_num [Nat.descFactorial_succ] at h
  have hreal := congrArg (fun x : ℕ => (x : ℝ)) h
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega)] at hreal
  linarith [show (n-2 : ℝ)*((n : ℝ)-1)*(n : ℝ) =
      (n : ℝ)*((n : ℝ)-1)*((n : ℝ)-2) by ring]

theorem three_vertex_upper_target :
    ∀ k : ℕ, 0 < k → ∃ N : ℕ, 3 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ T : SikoraKucColouredTournament n,
        let total := (sikoraKucVertexSets n 3).length
        k * 4 * sikoraKucAlternatingCount 3 T ≤ (k + 4) * total := by
  intro k _kPos
  refine ⟨k+3, by omega, ?_⟩
  intro n hn T
  have n3 : 3 ≤ n := by omega
  have seq : sikoraKucVertexSets n 3 = (List.ofFn (fun i : Fin n => i)).sublistsLen 3 := by
    have helper (xs : List (Fin n)) (m : ℕ) :
        sikoraKucSubsetsOfSize xs m = xs.sublistsLen m := by
      induction xs generalizing m with
      | nil => cases m <;> simp [sikoraKucSubsetsOfSize]
      | cons a xs ih => cases m <;> simp [sikoraKucSubsetsOfSize,ih]
    exact helper _ _
  have total : (sikoraKucVertexSets n 3).length = n.choose 3 := by
    simp [seq]
  change k * 4 * sikoraKucAlternatingCount 3 T ≤ (k+4) * (sikoraKucVertexSets n 3).length
  rw [total]
  have castN : (k : ℝ)+3 ≤ n := by exact_mod_cast hn
  have nPos : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have npred : 0 ≤ (n : ℝ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have bound := exact_frozen_three_vertex_upper T
  have weak : 24 * (sikoraKucAlternatingCount 3 T : ℝ) ≤ (n : ℝ)^3 - (n : ℝ) := by
    split_ifs at bound <;> linarith
  have scaled := mul_le_mul_of_nonneg_left weak (Nat.cast_nonneg k : 0 ≤ (k : ℝ))
  have improvement :=
    mul_nonneg (mul_nonneg nPos npred) (show 0 ≤ 4*((n : ℝ)-2)-3*(k : ℝ) by
      linarith [(Nat.cast_nonneg k : 0 ≤ (k : ℝ))])
  have six := six_times_choose_three n3
  have totalScale :
      6*((k : ℝ)+4)*(n.choose 3 : ℝ) =
        ((k : ℝ)+4)*(n : ℝ)*((n : ℝ)-1)*((n : ℝ)-2) := by
    have multiplied := congrArg (fun x : ℝ => ((k : ℝ)+4) * x) six
    nlinarith only [multiplied]
  have out : (k : ℝ) * 4 * (sikoraKucAlternatingCount 3 T : ℝ) ≤
      ((k : ℝ)+4)*(n.choose 3 : ℝ) := by
    nlinarith only [totalScale,scaled,improvement]
  exact_mod_cast out

theorem three_vertex_both_target_halves :
    (∀ k : ℕ, 0 < k → ∃ N : ℕ, 3 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ T : SikoraKucColouredTournament n,
        let total := (sikoraKucVertexSets n 3).length
        k * 4 * sikoraKucAlternatingCount 3 T ≤ (k + 4) * total) ∧
    (∀ k : ℕ, 0 < k → ∃ N : ℕ, 3 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∃ T : SikoraKucColouredTournament n,
        let total := (sikoraKucVertexSets n 3).length
        k * total ≤ k * 4 * sikoraKucAlternatingCount 3 T + 4 * total) := by
  exact ⟨three_vertex_upper_target, sikoraKucApproachability 3 (by decide)⟩

end AlternatingTriples

#print axioms AlternatingTriples.three_vertex_both_target_halves
