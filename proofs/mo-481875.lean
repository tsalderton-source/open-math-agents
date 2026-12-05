import OMAStatements.S_mo_481875
import Mathlib
open OMA.S_mo_481875
namespace OMAAux_S_mo_481875

theorem main_aux :
    2 ^ 6 * (Real.sqrt ((5 + Real.sqrt 29) / 2) ^ (12 : ℤ) +
      Real.sqrt ((5 + Real.sqrt 29) / 2) ^ (-12 : ℤ)) ^ 2 = (396 : ℝ) ^ 4  := by
  have h29 : Real.sqrt 29 ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  set s : ℝ := Real.sqrt 29 with hs
  have ha : (0 : ℝ) ≤ (5 + s) / 2 := by
    have : 0 ≤ s := Real.sqrt_nonneg _
    linarith
  have e1 : Real.sqrt ((5 + s) / 2) ^ (12 : ℤ) = ((5 + s) / 2) ^ 6 := by
    rw [show (12 : ℤ) = ((2 * 6 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_mul, Real.sq_sqrt ha]
  have e2 : Real.sqrt ((5 + s) / 2) ^ (-12 : ℤ) = ((s - 5) / 2) ^ 6 := by
    rw [zpow_neg, e1, ← inv_pow]
    congr 1
    exact inv_eq_of_mul_eq_one_right (by linear_combination h29 / 4)
  have e3 : ((5 + s) / 2) ^ 6 + ((s - 5) / 2) ^ 6 = 19602 := by
    have : ((5 + s) / 2) ^ 6 + ((s - 5) / 2) ^ 6
        = (2 * 15625 + 30 * 625 * s ^ 2 + 30 * 25 * (s ^ 2) ^ 2 + 2 * (s ^ 2) ^ 3) / 64 := by ring
    rw [this, h29]
    norm_num
  rw [e1, e2, e3]
  norm_num
end OMAAux_S_mo_481875

theorem OMA.solution : type_of% @OMA.S_mo_481875.main := by exact @OMAAux_S_mo_481875.main_aux
