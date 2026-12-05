import OMAStatements.S_mo_23404
open OMA.S_mo_23404
open MeasureTheory Set
open scoped ENNReal
namespace OMAAux_S_mo_23404
open MeasureTheory Set
theorem main_aux : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {k m : ℕ} (known : Fin k → ℝ) (target : Fin m → ℝ) (U : Ω → Fin m → ℝ),
    (∀ i, MeasurePreserving (fun w => U w i) μ uniform) →
    ‖differences known target 0‖ ≤ (∫ w, ‖differences known target (U w)‖ ∂μ) ∧
      (∫ w, ‖differences known target (U w)‖ ∂μ) ≤
        Real.sqrt (‖differences known target 0‖ ^ 2 + (m : ℝ) / 3)  := by
  intro Ω _ μ _ k m known target U hU
  have hm : ∀ i, Measurable (fun w => U w i) := fun i => (hU i).measurable
  have hbd : ∀ i, ∀ᵐ w ∂μ, U w i ∈ Ioc (-1 : ℝ) 1 := by
    intro i
    refine (hU i).quasiMeasurePreserving.ae (p := fun y => y ∈ Ioc (-1 : ℝ) 1) ?_
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _
  have hint : ∀ (g : ℝ → ℝ), Continuous g → ∀ i,
      (∫ w, g (U w i) ∂μ) = (1 / 2) * ∫ y in (-1 : ℝ)..1, g y := by
    intro g hg i
    have h1 : (∫ w, g (U w i) ∂μ) = ∫ y, g y ∂OMA.S_mo_23404.uniform := by
      rw [← (hU i).map_eq]
      exact (integral_map (hm i).aemeasurable hg.aestronglyMeasurable).symm
    rw [h1, OMA.S_mo_23404.uniform, integral_smul_measure,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    norm_num
  have h1 : ∀ i, (∫ w, U w i ∂μ) = 0 := by
    intro i
    have := hint (fun y => y) continuous_id i
    rw [this, integral_id]
    norm_num
  have h2 : ∀ i, (∫ w, (U w i) ^ 2 ∂μ) = 1 / 3 := by
    intro i
    have := hint (fun y => y ^ 2) (continuous_pow 2) i
    rw [this, integral_pow]
    norm_num
  have hi1 : ∀ i, Integrable (fun w => U w i) μ := by
    intro i
    refine Integrable.of_bound (hm i).aestronglyMeasurable 1 ((hbd i).mono fun w hw => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hw.1.le, hw.2⟩
  have hi2 : ∀ i, Integrable (fun w => (U w i) ^ 2) μ := by
    intro i
    refine Integrable.of_bound ((hm i).pow_const 2).aestronglyMeasurable 1 ((hbd i).mono fun w hw => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hw.1, hw.2]
  set V : Ω → EuclideanSpace ℝ (Fin k ⊕ Fin m) :=
    fun w => OMA.S_mo_23404.differences known target (U w) with hV
  set v0 := OMA.S_mo_23404.differences known target 0 with hv0
  have hVm : Measurable V := by
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun j => ?_)
    rcases j with j | j
    · exact measurable_const
    · exact measurable_const.sub (hm j)
  have hnsq : ∀ u : Fin m → ℝ, ‖OMA.S_mo_23404.differences known target u‖ ^ 2
      = (∑ j, (known j) ^ 2) + ∑ i, (target i - u i) ^ 2 := by
    intro u
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    rfl
  have hsqi : Integrable (fun w => ‖V w‖ ^ 2) μ := by
    have : (fun w => ‖V w‖ ^ 2) = fun w => (∑ j, (known j) ^ 2) +
        ∑ i, ((target i) ^ 2 - 2 * target i * U w i + (U w i) ^ 2) := by
      funext w
      rw [hV, hnsq]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    refine (integrable_const _).add (integrable_finsetSum _ fun i _ => ?_)
    exact ((integrable_const _).sub ((hi1 i).const_mul _)).add (hi2 i)
  have hsqv : (∫ w, ‖V w‖ ^ 2 ∂μ) = ‖v0‖ ^ 2 + (m : ℝ) / 3 := by
    have e : (fun w => ‖V w‖ ^ 2) = fun w => (∑ j, (known j) ^ 2) +
        ∑ i, ((target i) ^ 2 - 2 * target i * U w i + (U w i) ^ 2) := by
      funext w
      rw [hV, hnsq]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have hterm : ∀ i, Integrable (fun w => (target i) ^ 2 - 2 * target i * U w i + (U w i) ^ 2) μ :=
      fun i => ((integrable_const _).sub ((hi1 i).const_mul _)).add (hi2 i)
    have hval : ∀ i, (∫ w, ((target i) ^ 2 - 2 * target i * U w i + (U w i) ^ 2) ∂μ)
        = (target i) ^ 2 + 1 / 3 := by
      intro i
      have ha : Integrable (fun _ : Ω => (target i) ^ 2) μ := integrable_const _
      have hb : Integrable (fun w => 2 * target i * U w i) μ := (hi1 i).const_mul _
      have hsub : Integrable (fun w => (target i) ^ 2 - 2 * target i * U w i) μ := ha.sub hb
      rw [integral_add hsub (hi2 i), integral_sub ha hb, integral_const_mul, h1, h2]
      simp
    have hs : Integrable (fun w => ∑ i, ((target i) ^ 2 - 2 * target i * U w i + (U w i) ^ 2)) μ :=
      integrable_finsetSum _ fun i _ => hterm i
    rw [e, integral_add (integrable_const _) hs, integral_finsetSum _ (fun i _ => hterm i)]
    simp only [hval]
    rw [hv0, hnsq, Finset.sum_add_distrib]
    simp
    ring
  have hnm : AEStronglyMeasurable (fun w => ‖V w‖) μ := hVm.norm.aestronglyMeasurable
  have hVi : Integrable V μ := by
    refine Integrable.mono' (g := fun w => ‖V w‖ ^ 2 + 1) (hsqi.add (integrable_const _))
      hVm.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
    nlinarith [sq_nonneg (‖V w‖ - 1), norm_nonneg (V w)]
  have hmean : (∫ w, V w ∂μ) = v0 := by
    refine PiLp.ext fun j => ?_
    have := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hVi
    simp only [PiLp.proj_apply] at this
    rw [← this]
    rcases j with j | j
    · show (∫ _ : Ω, known j ∂μ) = known j
      simp
    · show (∫ w, (target j - U w j) ∂μ) = target j - 0
      rw [integral_sub (integrable_const _) (hi1 j), h1]
      simp
  refine ⟨?_, ?_⟩
  · rw [← hmean]
    exact norm_integral_le_integral_norm V
  · set c := ∫ w, ‖V w‖ ∂μ with hc
    have hc0 : 0 ≤ c := integral_nonneg fun w => norm_nonneg _
    have hnn : 0 ≤ ∫ w, (‖V w‖ - c) ^ 2 ∂μ := integral_nonneg fun w => sq_nonneg _
    have e : (fun w => (‖V w‖ - c) ^ 2) = fun w => ‖V w‖ ^ 2 - 2 * c * ‖V w‖ + c ^ 2 := by
      funext w
      ring
    have ha : Integrable (fun w => 2 * c * ‖V w‖) μ := hVi.norm.const_mul _
    have hb : Integrable (fun _ : Ω => c ^ 2) μ := integrable_const _
    have hsub : Integrable (fun w => ‖V w‖ ^ 2 - 2 * c * ‖V w‖) μ := hsqi.sub ha
    rw [e, integral_add hsub hb, integral_sub hsqi ha, integral_const_mul, ← hc, hsqv] at hnn
    simp at hnn
    rw [← Real.sqrt_sq hc0]
    exact Real.sqrt_le_sqrt (by nlinarith)
end OMAAux_S_mo_23404

theorem OMA.solution : type_of% @OMA.S_mo_23404.main := by exact @OMAAux_S_mo_23404.main_aux
