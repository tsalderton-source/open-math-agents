import OMAStatements.S_mo_225548
open OMA.S_mo_225548
namespace OMAAux_S_mo_225548

theorem main_aux : ∀ (k : ℝ) (z : ℂ),
    z ^ 2 + ((k : ℂ) * z) ^ 2 - 1 = 0 → z.im = 0  := by
  intro k z h
  have hk : (0 : ℝ) < 1 + k ^ 2 := by positivity
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [sq, Complex.mul_re, Complex.mul_im] at hre him
  have h1 : z.re * z.im * (1 + k ^ 2) = 0 := by linear_combination (1 / 2 : ℝ) * him
  have h2 : (z.re ^ 2 - z.im ^ 2) * (1 + k ^ 2) = 1 := by linear_combination hre
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hk.ne') with h3 | h3
  · rw [h3] at h2
    nlinarith [mul_nonneg (sq_nonneg z.im) hk.le]
  · exact h3
end OMAAux_S_mo_225548

theorem OMA.solution : type_of% @OMA.S_mo_225548.main := by exact @OMAAux_S_mo_225548.main_aux
