import Target
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace AlternatingSix

def sign (bit : Bool) : ℤ := if bit then 1 else -1

/-- The last two signs relative to the first, invariant under negating a column. -/
def columnType (column : Fin 3 → Bool) : Bool × Bool :=
  (column 1 != column 0, column 2 != column 0)

private def determinantFormula (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : Bool) : ℤ :=
  sign a₀ * sign b₁ * sign c₂ - sign a₀ * sign b₂ * sign c₁ -
    sign b₀ * (sign a₁ * sign c₂ - sign a₂ * sign c₁) +
    sign c₀ * (sign a₁ * sign b₂ - sign a₂ * sign b₁)

private theorem determinantFormula_sq :
    ∀ a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : Bool,
      determinantFormula a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ ^ 2 =
        (if (a₁ != a₀, a₂ != a₀) ≠ (b₁ != b₀, b₂ != b₀) ∧
            (a₁ != a₀, a₂ != a₀) ≠ (c₁ != c₀, c₂ != c₀) ∧
            (b₁ != b₀, b₂ != b₀) ≠ (c₁ != c₀, c₂ != c₀) then 16 else 0) := by
  decide +kernel

/-- The determinant is nonzero exactly when the three columns have distinct types. -/
theorem sign_det_sq (bits : Fin 3 → Fin 3 → Bool) :
    (Matrix.of (fun i j => sign (bits i j))).det ^ 2 =
      (if columnType (fun i => bits i 0) ≠ columnType (fun i => bits i 1) ∧
          columnType (fun i => bits i 0) ≠ columnType (fun i => bits i 2) ∧
          columnType (fun i => bits i 1) ≠ columnType (fun i => bits i 2) then 16 else 0) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, columnType]
  convert determinantFormula_sq (bits 0 0) (bits 1 0) (bits 2 0)
    (bits 0 1) (bits 1 1) (bits 2 1) (bits 0 2) (bits 1 2) (bits 2 2) using 1
  all_goals first | rfl | (unfold determinantFormula; ring)

noncomputable def arcBit {n : ℕ} (T : SikoraKucColouredTournament n)
    (u v : Fin n) : Bool := @decide (T.arc u v) (Classical.propDecidable (T.arc u v))

private theorem arcBit_eq_true {n : ℕ} (T : SikoraKucColouredTournament n)
    {u v : Fin n} (h : T.arc u v) : arcBit T u v = true := by
  simpa only [arcBit, decide_eq_true_eq] using h

private theorem arcBit_eq_false {n : ℕ} (T : SikoraKucColouredTournament n)
    {u v : Fin n} (h : T.arc v u) : arcBit T u v = false := by
  have hne : u ≠ v := fun e => (T.loopless v) (e ▸ h)
  have hn := (T.exactlyOneArc u v hne).elim (fun h' => False.elim (h'.2 h)) And.right
  simpa only [arcBit, decide_eq_false_iff_not] using hn

def evenPosition (i : Fin 3) : Fin 6 := ⟨2 * i.val, by omega⟩

def oddPosition (i : Fin 3) : Fin 6 := ⟨2 * i.val + 1, by omega⟩

/-- In its transitive order every six-set yields a determinant of four
with even positions as rows and odd positions as columns. -/
theorem ordered_arc_sign_det {n : ℕ} (T : SikoraKucColouredTournament n)
    (order : Fin 6 → Fin n) (forward : ∀ i j : Fin 6, i < j → T.arc (order i) (order j)) :
    (Matrix.of (fun i j => sign (arcBit T (order (evenPosition i))
      (order (oddPosition j))))).det = 4 := by
  have hUpper (i j : Fin 3) (h : i ≤ j) :
      arcBit T (order (evenPosition i)) (order (oddPosition j)) = true :=
    arcBit_eq_true T (forward _ _ (by
      change i.val ≤ j.val at h
      change 2 * i.val < 2 * j.val + 1
      omega))
  have hLower (i j : Fin 3) (h : j < i) :
      arcBit T (order (evenPosition i)) (order (oddPosition j)) = false :=
    arcBit_eq_false T (forward _ _ (by
      change j.val < i.val at h
      change 2 * j.val + 1 < 2 * i.val
      omega))
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  rw [hUpper 0 0 (by decide), hUpper 0 1 (by decide), hUpper 0 2 (by decide),
    hLower 1 0 (by decide), hUpper 1 1 (by decide), hUpper 1 2 (by decide),
    hLower 2 0 (by decide), hLower 2 1 (by decide), hUpper 2 2 (by decide)]
  norm_num [sign]

/-- The alternate order in the frozen predicate yields two colour classes
and a sign matrix of determinant four. -/
theorem frozen_six_set_minor {n : ℕ} (T : SikoraKucColouredTournament n)
    (vertices : List (Fin n)) (length_six : vertices.length = 6)
    (alternating : sikoraKucAlternating T vertices) :
    ∃ rows cols : Fin 3 → Fin n,
      Function.Injective rows ∧ Function.Injective cols ∧
      (∀ v, v ∈ vertices ↔ (∃ i, rows i = v) ∨ (∃ j, cols j = v)) ∧
      (∃ colour : Bool, (∀ i, T.colour (rows i) = colour) ∧
        (∀ j, T.colour (cols j) = !colour)) ∧
      (Matrix.of (fun i j => sign (arcBit T (rows i) (cols j)))).det = 4 := by
  obtain ⟨witness, covers, forwards, changes⟩ := alternating
  let order (i : Fin 6) := witness (Fin.cast length_six.symm i)
  have forward (i j : Fin 6) (h : i < j) : T.arc (order i) (order j) :=
    forwards _ _ h
  have change (i j : Fin 6) (h : j.val = i.val + 1) :
      T.colour (order i) ≠ T.colour (order j) := changes _ _ h
  have orderInj : Function.Injective order := by
    intro i j eq
    rcases lt_trichotomy i j with lt | equal | gt
    · exact False.elim ((T.loopless _) (eq ▸ forward i j lt))
    · exact equal
    · exact False.elim ((T.loopless _) (eq ▸ forward j i gt))
  have next (i j : Fin 6) (h : j.val = i.val + 1) :
      T.colour (order j) = !(T.colour (order i)) := by
    have different := change i j h
    cases c₁ : T.colour (order i) <;> cases c₂ : T.colour (order j) <;>
      simp_all
  have h₁ := next 0 1 rfl
  have h₂ := next 1 2 rfl
  have h₃ := next 2 3 rfl
  have h₄ := next 3 4 rfl
  have h₅ := next 4 5 rfl
  refine ⟨order ∘ evenPosition, order ∘ oddPosition, ?_, ?_, ?_, ?_,
    ordered_arc_sign_det T order forward⟩
  · apply orderInj.comp
    intro i j h
    have e := congrArg Fin.val h
    change 2 * i.val = 2 * j.val at e
    exact Fin.ext (by omega)
  · apply orderInj.comp
    intro i j h
    have e := congrArg Fin.val h
    change 2 * i.val + 1 = 2 * j.val + 1 at e
    exact Fin.ext (by omega)
  · intro v
    rw [covers]
    have every (i : Fin 6) : (∃ j, evenPosition j = i) ∨ (∃ j, oddPosition j = i) := by
      fin_cases i
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inl ⟨1, rfl⟩
      · exact Or.inr ⟨1, rfl⟩
      · exact Or.inl ⟨2, rfl⟩
      · exact Or.inr ⟨2, rfl⟩
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ | ⟨j, hj⟩ := every (Fin.cast length_six i)
      · exact Or.inl ⟨j, by simp [order, hj]⟩
      · exact Or.inr ⟨j, by simp [order, hj]⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Fin.cast length_six.symm (evenPosition i), rfl⟩
      · exact ⟨Fin.cast length_six.symm (oddPosition i), rfl⟩
  · refine ⟨T.colour (order 0), ?_, ?_⟩
    · intro i
      fin_cases i
      · rfl
      · change T.colour (order 2) = T.colour (order 0)
        simp only [h₂, h₁, Bool.not_not]
      · change T.colour (order 4) = T.colour (order 0)
        simp only [h₄, h₃, h₂, h₁, Bool.not_not]
    · intro j
      fin_cases j
      · exact h₁
      · change T.colour (order 3) = !(T.colour (order 0))
        simp only [h₃, h₂, h₁, Bool.not_not]
      · change T.colour (order 5) = !(T.colour (order 0))
        simp only [h₅, h₄, h₃, h₂, h₁, Bool.not_not]

/-- The squared determinant is independent of the order used within each class. -/
theorem sign_det_sq_permute (bits : Fin 3 → Fin 3 → Bool) (p q : Equiv.Perm (Fin 3)) :
    (Matrix.of (fun i j => sign (bits (p i) (q j)))).det ^ 2 =
      (Matrix.of (fun i j => sign (bits i j))).det ^ 2 := by
  let matrix : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of (fun i j => sign (bits i j))
  change (matrix.submatrix p q).det ^ 2 = matrix.det ^ 2
  have h := congrArg (fun x : ℤ => x ^ 2) (Matrix.abs_det_submatrix_equiv_equiv p q matrix)
  simpa only [sq_abs] using h

private theorem arcBit_reverse {n : ℕ} (T : SikoraKucColouredTournament n)
    {u v : Fin n} (hne : u ≠ v) : arcBit T v u = !(arcBit T u v) := by
  rcases T.exactlyOneArc u v hne with ⟨huv, _⟩ | ⟨hvu, _⟩
  · rw [arcBit_eq_true T huv, arcBit_eq_false T huv]
    rfl
  · rw [arcBit_eq_true T hvu, arcBit_eq_false T hvu]
    rfl

/-- Interchanging the two disjoint vertex classes negates the transpose,
so it also preserves the squared determinant. -/
theorem arc_sign_det_sq_swap {n : ℕ} (T : SikoraKucColouredTournament n)
    (rows cols : Fin 3 → Fin n) (disjoint : ∀ i j, rows i ≠ cols j) :
    (Matrix.of (fun i j => sign (arcBit T (cols i) (rows j)))).det ^ 2 =
      (Matrix.of (fun i j => sign (arcBit T (rows i) (cols j)))).det ^ 2 := by
  let matrix : Matrix (Fin 3) (Fin 3) ℤ :=
    Matrix.of (fun i j => sign (arcBit T (rows i) (cols j)))
  have swapped :
      Matrix.of (fun i j => sign (arcBit T (cols i) (rows j))) = -(matrix.transpose) := by
    ext i j
    change sign (arcBit T (cols i) (rows j)) = -sign (arcBit T (rows j) (cols i))
    rw [arcBit_reverse T (disjoint j i)]
    cases arcBit T (rows j) (cols i) <;> decide
  rw [swapped, Matrix.det_neg, Matrix.det_transpose]
  norm_num [matrix]

/-- The resulting three columns have distinct types modulo complementation. -/
theorem distinct_types_of_det_four (bits : Fin 3 → Fin 3 → Bool)
    (det_four : (Matrix.of (fun i j => sign (bits i j))).det = 4) :
    columnType (fun i => bits i 0) ≠ columnType (fun i => bits i 1) ∧
      columnType (fun i => bits i 0) ≠ columnType (fun i => bits i 2) ∧
      columnType (fun i => bits i 1) ≠ columnType (fun i => bits i 2) := by
  have h := sign_det_sq bits
  rw [det_four] at h
  split at h
  · assumption
  · norm_num at h

end AlternatingSix

#print axioms AlternatingSix.sign_det_sq
#print axioms AlternatingSix.frozen_six_set_minor
#print axioms AlternatingSix.sign_det_sq_permute
#print axioms AlternatingSix.arc_sign_det_sq_swap
#print axioms AlternatingSix.distinct_types_of_det_four
