import OMAStatements.S_mo_336187
open OMA.S_mo_336187
namespace OMAAux_S_mo_336187

theorem main_aux : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
    let B := fun (u v : Fin 2 → ℂ) =>
      u 0 * M 0 0 * v 0 + u 0 * M 0 1 * v 1 +
      u 1 * M 1 0 * v 0 + u 1 * M 1 1 * v 1
    let bracket := fun (u v : Fin 2 → ℂ) => ![0, u 0 * v 1 - u 1 * v 0]
    ((∀ u v, B u v = B v u) ∧ (∀ u v w, B (bracket u v) w = B u (bracket v w))) ↔
      M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0  := by
  intro M B bracket
  constructor
  · rintro ⟨hs, hi⟩
    have h1 := hs ![1, 0] ![0, 1]
    have h2 := hi ![1, 0] ![0, 1] ![1, 0]
    have h3 := hi ![1, 0] ![0, 1] ![0, 1]
    simp [B, bracket] at h1 h2 h3
    have h4 : M 0 1 = 0 := by linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2
    refine ⟨h4, ?_, h3⟩
    rw [← h1]
    exact h4
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun u v => ?_, fun u v w => ?_⟩
    · simp only [B, h1, h2, h3]
      ring
    · simp [B, bracket, h1, h2, h3]
end OMAAux_S_mo_336187

theorem OMA.solution : type_of% @OMA.S_mo_336187.main := by exact @OMAAux_S_mo_336187.main_aux
