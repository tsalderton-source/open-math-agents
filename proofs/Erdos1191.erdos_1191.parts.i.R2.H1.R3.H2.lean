import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3

-- Step Erdos1191.erdos_1191.parts.i.R2.H1.R3.H2: hypothesis H2 of reduction Erdos1191.erdos_1191.parts.i.R2.H1.R3
-- Credit: @tsalderton-source
-- H2 := ∀ (S : Finset ℕ), (∀ a ∈ S, 1 ≤ a) → ∀ x : ℕ,     (S.filter (· ≤ x)).card = ((S : Set ℕ) ∩ Icc 1 x).ncard

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3.H2 := by
  unfold OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3.H2
  intro S hS x
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp only [Finset.coe_filter, Set.mem_setOf_eq, Set.mem_inter_iff, Finset.mem_coe, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, hS n h1, h2⟩
  · rintro ⟨h1, -, h2⟩
    exact ⟨h1, h2⟩

