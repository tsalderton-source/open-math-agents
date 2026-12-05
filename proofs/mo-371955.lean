import OMAStatements.S_mo_371955
open OMA.S_mo_371955
open MeasureTheory Set
namespace OMAAux_S_mo_371955
open MeasureTheory Set
theorem main_aux :
    let f : ℝ → ℝ := Set.indicator (Iic 1) (fun _ => 1)
    (∀ t ≥ 1, (∫ s in (0:ℝ)..t, f s) = 1) ∧
    (∫ t in (0:ℝ)..1, t*(f t)^2) = 1/2 ∧
    ¬ IntegrableOn (fun t : ℝ => t*((∫ s in (0:ℝ)..t, f s)/t)^2) (Ioi 1)  := by
  intro f
  have h1 : ∀ t ≥ (1 : ℝ), (∫ s in (0 : ℝ)..t, f s) = 1 := by
    intro t ht
    rw [intervalIntegral.integral_of_le (zero_le_one.trans ht)]
    show (∫ s in Ioc 0 t, (Iic (1 : ℝ)).indicator (fun _ => (1 : ℝ)) s) = 1
    rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right ht]
    simp
  refine ⟨h1, ?_, ?_⟩
  · have : (∫ t in (0 : ℝ)..1, t * (f t) ^ 2) = ∫ t in (0 : ℝ)..1, t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      have : f t = 1 := indicator_of_mem (show t ∈ Iic (1 : ℝ) from ht.2) _
      show t * (f t) ^ 2 = t
      rw [this]
      ring
    rw [this, integral_id]
    norm_num
  · intro h
    refine not_integrableOn_Ioi_inv (a := (1 : ℝ)) (h.congr_fun (fun t ht => ?_) measurableSet_Ioi)
    have htlt : (1 : ℝ) < t := ht
    have ht0 : t ≠ 0 := by
      intro h0
      rw [h0] at htlt
      exact absurd htlt (by norm_num)
    show t * ((∫ s in (0 : ℝ)..t, f s) / t) ^ 2 = t⁻¹
    rw [h1 t htlt.le]
    field_simp
end OMAAux_S_mo_371955

theorem OMA.solution : type_of% @OMA.S_mo_371955.main := by exact @OMAAux_S_mo_371955.main_aux
