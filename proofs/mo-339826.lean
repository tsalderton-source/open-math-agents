import OMAStatements.S_mo_339826
import Mathlib
open OMA.S_mo_339826
namespace OMAAux_S_mo_339826

theorem main_aux :
    ∀ (V : Type) (G : SimpleGraph V), Nonempty (G.Coloring (Fin 3)) →
      ∃ O : V → V → Prop, IsOrientation G O ∧ ¬ HasBadCycle G O  := by
  intro V G ⟨c⟩
  refine ⟨fun u v => G.Adj u v ∧ c v = c u + 1, ⟨fun u v h => h.1, fun u v h => ?_⟩, ?_⟩
  · have hne : c u ≠ c v := c.valid h
    have key : ∀ a b : Fin 3, a ≠ b → (b = a + 1 ↔ ¬ a = b + 1) := by decide
    constructor
    · rintro ⟨_, h1⟩ ⟨_, h2⟩
      exact (key _ _ hne).1 h1 h2
    · intro h2
      exact ⟨h, (key _ _ hne).2 fun h3 => h2 ⟨h.symm, h3⟩⟩
  · rintro ⟨p, x, _, hlast, halt⟩
    have key : ∀ i ≤ p, c (x (2 * i)) = c (x 0) := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        obtain ⟨h1, h2⟩ := halt i (by omega)
        have e : c (x (2 * i + 2)) = c (x (2 * i)) := add_right_cancel (h2.2.symm.trans h1.2)
        rw [show 2 * (i + 1) = 2 * i + 2 by ring, e, ih (by omega)]
    exact c.valid hlast (key p le_rfl)
end OMAAux_S_mo_339826

theorem OMA.solution : type_of% @OMA.S_mo_339826.main := by exact @OMAAux_S_mo_339826.main_aux
