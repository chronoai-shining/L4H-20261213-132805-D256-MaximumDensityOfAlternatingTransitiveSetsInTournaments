import Mathlib.Data.Fin.Basic

structure SikoraKucColouredTournament (n : Nat) where
  arc : Fin n → Fin n → Prop
  loopless : ∀ v, ¬ arc v v
  exactlyOneArc : ∀ u v, u ≠ v →
    (arc u v ∧ ¬ arc v u) ∨ (arc v u ∧ ¬ arc u v)
  colour : Fin n → Bool

def sikoraKucSubsetsOfSize {α : Type} : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], Nat.succ _ => []
  | vertex :: rest, Nat.succ size =>
    sikoraKucSubsetsOfSize rest (Nat.succ size) ++
      (sikoraKucSubsetsOfSize rest size).map (List.cons vertex)

def sikoraKucVertexSets (n m : Nat) : List (List (Fin n)) :=
  sikoraKucSubsetsOfSize (List.ofFn (fun i : Fin n => i)) m

def sikoraKucAlternating {n : Nat} (T : SikoraKucColouredTournament n)
    (vertices : List (Fin n)) : Prop :=
  ∃ order : Fin vertices.length → Fin n,
    (∀ v : Fin n, v ∈ vertices ↔ ∃ i, order i = v) ∧
    (∀ i j : Fin vertices.length, i.val < j.val → T.arc (order i) (order j)) ∧
    (∀ i j : Fin vertices.length, j.val = i.val + 1 →
      T.colour (order i) ≠ T.colour (order j))

noncomputable def sikoraKucAlternatingCount {n : Nat} (m : Nat)
    (T : SikoraKucColouredTournament n) : Nat :=
  ((sikoraKucVertexSets n m).filter (fun vertices =>
    @decide (sikoraKucAlternating T vertices)
      (Classical.propDecidable (sikoraKucAlternating T vertices)))).length

-- At each fixed m, use the error 1/k and clear the positive denominators.
def wishpool_target_prop : Prop :=
  ∀ m : Nat, 0 < m →
    let scale : Nat := 2 ^ (m - 1)
    (∀ k : Nat, 0 < k → ∃ N : Nat, m ≤ N ∧
      ∀ n : Nat, N ≤ n → ∀ T : SikoraKucColouredTournament n,
        let total := (sikoraKucVertexSets n m).length
        k * scale * sikoraKucAlternatingCount m T ≤ (k + scale) * total) ∧
    (∀ k : Nat, 0 < k → ∃ N : Nat, m ≤ N ∧
      ∀ n : Nat, N ≤ n → ∃ T : SikoraKucColouredTournament n,
        let total := (sikoraKucVertexSets n m).length
        k * total ≤ k * scale * sikoraKucAlternatingCount m T + scale * total)
