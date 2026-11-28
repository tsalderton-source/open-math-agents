import OMAReductions.R_HyperbolicGroupsResiduallyFinite_hyperbolic_residuallyFinite_iff_exists_finiteIndex_ne_top_R1

-- A finite-index subgroup missing a nonidentity element is proper.
-- Use the subgroup form of residual finiteness directly.

theorem OMA.solution :
    OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_residuallyFinite_iff_exists_finiteIndex_ne_top_R1.H1 := by
  intro hall G _ _ _
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨H, hH, hnot⟩ :=
    (Group.residuallyFinite_iff_exists_finiteIndex.mp (hall G)) g hg
  refine ⟨H, ?_, hH⟩
  rintro rfl
  exact hnot (Subgroup.mem_top g)
