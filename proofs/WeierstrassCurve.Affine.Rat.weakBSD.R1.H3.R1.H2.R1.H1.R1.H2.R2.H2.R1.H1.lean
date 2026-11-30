import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R1

open Filter Asymptotics Topology

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R1.H1 := by
  intro h E _ r hr hr' N
  have hp : 0 ≤ r.num := Rat.num_nonneg.mpr hr
  have hx : ((r.num.natAbs : ℕ) : ℤ) = r.num := Int.natAbs_of_nonneg hp
  have hq : (r.num.natAbs : ℝ) / r.den = (r : ℝ) := by
    rw [Rat.cast_def]
    congr 1
    rw [← hx, Int.cast_natCast, Int.natAbs_natCast]
  have ha : r.num.natAbs < r.den := by
    have hlt : (r.num.natAbs : ℝ) / r.den < 1 := by
      rw [hq]
      exact_mod_cast hr'
    have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    have hlt' := (div_lt_iff₀ hd).mp hlt
    rw [one_mul] at hlt'
    exact_mod_cast hlt'
  obtain ⟨C, _, bound⟩ := h E r.num.natAbs r.den r.den_pos ha r.reduced N
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with y hy
  rw [← hq]
  simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hy.1.le N)] using
    bound y hy.1 hy.2
