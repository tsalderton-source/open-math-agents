import OMAStatements.S_mo_251511
open OMA.S_mo_251511
open MeasureTheory ProbabilityTheory
namespace OMAAux_S_mo_251511
open MeasureTheory ProbabilityTheory Set
theorem main_aux : ∀ x : ℝ,
    (gaussianReal 0 1).real {z : ℝ | Real.log (z ^ 2) ≤ x} =
      2 * cdf (gaussianReal 0 1) (Real.exp (x / 2)) - 1  := by
  intro x
  set μ := gaussianReal 0 1 with hμ
  have : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  set a := Real.exp (x / 2) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have ha2 : a ^ 2 = Real.exp x := by
    rw [ha, sq, ← Real.exp_add]
    congr 1
    ring
  have hset : {z : ℝ | Real.log (z ^ 2) ≤ x} =ᵐ[μ] Icc (-a) a := by
    have h0 : ∀ᵐ z ∂μ, z ≠ 0 := by
      refine (ae_iff.2 ?_)
      have e : {y : ℝ | ¬ y ≠ 0} = {0} := by
        ext y
        simp
      rw [e]
      exact measure_singleton (0 : ℝ)
    refine Filter.eventuallyEq_set.2 (h0.mono fun z hz => ?_)
    show Real.log (z ^ 2) ≤ x ↔ z ∈ Icc (-a) a
    have hz2 : 0 < z ^ 2 := by positivity
    rw [Real.log_le_iff_le_exp hz2, ← ha2, mem_Icc, ← abs_le]
    constructor
    · intro h
      exact abs_le_of_sq_le_sq h ha0.le
    · intro h
      rw [← sq_abs z]
      exact pow_le_pow_left₀ (abs_nonneg z) h 2
  rw [measureReal_congr hset, cdf_eq_real]
  have hsym : μ.real (Iio (-a)) = μ.real (Ioi a) := by
    have hmap : μ.map (fun y => -y) = μ := by
      rw [hμ, gaussianReal_map_neg, neg_zero]
    conv_lhs => rw [← hmap]
    rw [map_measureReal_apply measurable_neg measurableSet_Iio]
    congr 1
    ext y
    simp
  have hc : μ.real (Ioi a) = 1 - μ.real (Iic a) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have hd : μ.real (Icc (-a) a) = μ.real (Iic a) - μ.real (Iio (-a)) := by
    have hsub : Iio (-a) ⊆ Iic a := fun y (hy : y < -a) => show y ≤ a by linarith
    have : Icc (-a) a = Iic a \ Iio (-a) := by
      ext y
      simp [and_comm]
    rw [this, measureReal_sdiff hsub measurableSet_Iio]
  rw [hd, hsym, hc]
  ring
end OMAAux_S_mo_251511

theorem OMA.solution : type_of% @OMA.S_mo_251511.main := by exact @OMAAux_S_mo_251511.main_aux
