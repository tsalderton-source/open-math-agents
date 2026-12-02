import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R2_H1_R1

-- Step Erdos40.erdos_40.variants.weaker.R2.H1.R1.H2: hypothesis H2 of reduction Erdos40.erdos_40.variants.weaker.R2.H1.R1
-- Credit: @tsalderton-source
-- H2 := ∀ (B : Set ℕ) (N : ℕ),     ((Finset.Icc 1 N).filter (fun n ↦ n ∈ B)).card = (B ∩ Icc 1 N).ncard

theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R2_H1_R1.H2 := by
  unfold OMA.R_Erdos40_erdos_40_variants_weaker_R2_H1_R1.H2
  intro B N
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Icc]
  tauto

