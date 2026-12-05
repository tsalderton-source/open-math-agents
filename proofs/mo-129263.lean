import OMAStatements.S_mo_129263
import Mathlib
open OMA.S_mo_129263
namespace OMAAux_S_mo_129263

theorem main_aux :
    ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      prob (fun A => i ∈ A) = 1 / 3 ∧ prob (fun A => i ∈ A ∧ j ∈ A) = 1 / 3 * (1 / 3)  := by
  have hU : U.card = 100 := Finset.card_range 100
  have key : ∀ S : Finset ℕ, S ⊆ U → S.card ≤ 33 →
      ((U.powersetCard 33).filter (fun A => S ⊆ A)).card = (100 - S.card).choose (33 - S.card) := by
    intro S hS hk
    have : (U.powersetCard 33).filter (fun A => S ⊆ A)
        = ((U \ S).powersetCard (33 - S.card)).image (fun B => B ∪ S) := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
      constructor
      · rintro ⟨⟨hAU, hA⟩, hSA⟩
        exact ⟨A \ S, ⟨Finset.sdiff_subset_sdiff hAU (Finset.Subset.refl _),
          by rw [Finset.card_sdiff_of_subset hSA, hA]⟩, Finset.sdiff_union_of_subset hSA⟩
      · rintro ⟨B, ⟨hBU, hB⟩, rfl⟩
        have hd : Disjoint B S := Finset.disjoint_of_subset_left hBU Finset.sdiff_disjoint
        exact ⟨⟨Finset.union_subset (hBU.trans Finset.sdiff_subset) hS,
          by rw [Finset.card_union_of_disjoint hd, hB]; omega⟩, Finset.subset_union_right⟩
    rw [this, Finset.card_image_of_injOn, Finset.card_powersetCard, Finset.card_sdiff_of_subset hS, hU]
    intro B hB C hC h
    have dB : Disjoint B S :=
      Finset.disjoint_of_subset_left (Finset.mem_powersetCard.mp hB).1 Finset.sdiff_disjoint
    have dC : Disjoint C S :=
      Finset.disjoint_of_subset_left (Finset.mem_powersetCard.mp hC).1 Finset.sdiff_disjoint
    have h' : (B ∪ S) \ S = (C ∪ S) \ S := congrArg (fun X => X \ S) h
    rwa [Finset.union_sdiff_cancel_right dB, Finset.union_sdiff_cancel_right dC] at h'
  intro i hi j hj hij
  have a1 : (100 : ℚ) * (Nat.choose 99 32 : ℚ) = (Nat.choose 100 33 : ℚ) * 33 := by
    exact_mod_cast Nat.add_one_mul_choose_eq 99 32
  have a2 : (99 : ℚ) * (Nat.choose 98 31 : ℚ) = (Nat.choose 99 32 : ℚ) * 32 := by
    exact_mod_cast Nat.add_one_mul_choose_eq 98 31
  have hpos : (0 : ℚ) < (Nat.choose 100 33 : ℚ) := by exact_mod_cast Nat.choose_pos (by norm_num : 33 ≤ 100)
  have h1 : ((U.powersetCard 33).filter (fun A => i ∈ A)).card = Nat.choose 99 32 := by
    have := key {i} (Finset.singleton_subset_iff.mpr hi) (by simp)
    simp only [Finset.singleton_subset_iff, Finset.card_singleton] at this
    exact this
  have h2 : ((U.powersetCard 33).filter (fun A => i ∈ A ∧ j ∈ A)).card = Nat.choose 98 31 := by
    have := key {i, j} (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))
      (by rw [Finset.card_pair hij]; norm_num)
    rw [Finset.card_pair hij] at this
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at this
    exact this
  have hall : (U.powersetCard 33).card = Nat.choose 100 33 := by rw [Finset.card_powersetCard, hU]
  have e1 : (Nat.choose 99 32 : ℚ) = (Nat.choose 100 33 : ℚ) * (33/100) := by linarith
  have e2 : (Nat.choose 98 31 : ℚ) = (Nat.choose 100 33 : ℚ) * (33/100) * (32/99) := by rw [← e1]; linarith
  have hne := hpos.ne'
  unfold prob
  constructor
  · rw [h1, hall, if_pos hi, e1]
    field_simp
    ring
  · rw [h2, hall, if_pos (show i ∈ U ∧ j ∈ U from ⟨hi, hj⟩), e2]
    field_simp
    ring
end OMAAux_S_mo_129263

theorem OMA.solution : type_of% @OMA.S_mo_129263.main := by exact @OMAAux_S_mo_129263.main_aux
