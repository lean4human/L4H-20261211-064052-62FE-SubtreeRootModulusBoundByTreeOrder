import Mathlib

def wishpool_target_prop : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.IsTree → 2 ≤ Fintype.card V →
    ∀ z : ℂ,
      let Subtrees := {s : Finset V // s.Nonempty ∧ (G.induce (↑s : Set V)).Connected}
      letI : Fintype Subtrees := Fintype.ofFinite Subtrees
      let m : ℝ := (Fintype.card V - 1 : ℕ)
      (∑ s : Subtrees, z ^ s.val.card) = 0 → ‖z‖ ≤ 1 + m ^ (1 / m)
