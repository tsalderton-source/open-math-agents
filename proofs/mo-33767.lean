import OMAStatements.S_mo_33767
import Mathlib
open OMA.S_mo_33767
namespace OMAAux_S_mo_33767

theorem main_aux :
    (∀ (G : Type) [Group G] [Finite G] (k : ℕ), Nat.card G = 3 ^ k * 2 →
      ∃ H : Subgroup G, H.Normal ∧ Nat.card H = 3 ^ k) ∧
    ¬ ∃ N : Subgroup (Equiv.Perm (Fin 4)), N.Normal ∧ (Nat.card N = 8 ∨ Nat.card N = 3)  := by
  constructor
  · intro G _ _ k hG
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨P⟩ : Nonempty (Sylow 3 G) := inferInstance
    have fact : (Nat.card G).factorization 3 = k := by
      rw [hG, Nat.factorization_mul (pow_ne_zero _ (by norm_num)) (by norm_num), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2), add_zero]
    have card : Nat.card (P : Subgroup G) = 3 ^ k := by
      rw [P.card_eq_multiplicity, fact]
    have idx : (P : Subgroup G).index = 2 := by
      have h := (P : Subgroup G).card_mul_index
      rw [card, hG] at h
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) _) h
    exact ⟨P, Subgroup.normal_of_index_eq_two idx, card⟩
  · rintro ⟨N, hN, hc⟩
    have conj : ∀ x ∈ N, ∀ g : Equiv.Perm (Fin 4), g * x * g⁻¹ ∈ N := fun x hx g => hN.conj_mem x hx g
    have card24 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm]
      rfl
    rcases hc with h8 | h3
    · have : (8 : ℕ) ∣ 24 := by norm_num
      have idx : N.index = 3 := by
        have h := N.card_mul_index
        rw [h8, card24] at h
        omega
      have swapmem : ∀ a b : Fin 4, a ≠ b → Equiv.swap a b ∈ N := by
        intro a b _
        have h1 : (QuotientGroup.mk (Equiv.swap a b) : Equiv.Perm (Fin 4) ⧸ N) ^ 2 = 1 := by
          rw [← QuotientGroup.mk_pow, pow_two, Equiv.swap_mul_self, QuotientGroup.mk_one]
        have h2 : (QuotientGroup.mk (Equiv.swap a b) : Equiv.Perm (Fin 4) ⧸ N) ^ 3 = 1 := by
          have : Nat.card (Equiv.Perm (Fin 4) ⧸ N) = 3 := idx
          rw [← this]
          exact pow_card_eq_one'
        rw [pow_succ, h1, one_mul] at h2
        exact (QuotientGroup.eq_one_iff _).mp h2
      have top : N = ⊤ := by
        rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
        rintro s ⟨a, b, hab, rfl⟩
        exact swapmem a b hab
      rw [top, Subgroup.card_top, card24] at h8
      omega
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have ne : N ≠ ⊥ := by
        intro h
        rw [h, Subgroup.card_bot] at h3
        omega
      obtain ⟨x, hx, x1⟩ := N.bot_or_exists_ne_one.resolve_left ne
      have x3 : x ^ 3 = 1 := by
        have : (⟨x, hx⟩ : N) ^ 3 = 1 := by
          rw [← h3]
          exact pow_card_eq_one'
        exact congrArg Subtype.val this
      have many : ∀ y : Equiv.Perm (Fin 4), y ^ 3 = 1 → y ≠ 1 →
          ∃ g h : Equiv.Perm (Fin 4), g * y * g⁻¹ ≠ y ∧ g * y * g⁻¹ ≠ y⁻¹ ∧ h = 1 := by
        decide
      obtain ⟨g, _, n1, n2, _⟩ := many x x3 x1
      set z := g * x * g⁻¹ with hz
      have zN : z ∈ N := conj x hx g
      have z1 : z ≠ 1 := by
        intro h
        apply x1
        have := congrArg (fun w => g⁻¹ * w * g) h
        simpa [hz, mul_assoc] using this
      have inv1 : x⁻¹ ≠ 1 := fun h => x1 (inv_eq_one.mp h)
      have xinv : x ≠ x⁻¹ := by
        intro h
        apply x1
        have h2 : x * x = 1 := by
          nth_rewrite 2 [h]
          exact mul_inv_cancel x
        rw [pow_succ, pow_two, h2, one_mul] at x3
        exact x3
      let s : Finset N := {⟨1, one_mem _⟩, ⟨x, hx⟩, ⟨x⁻¹, inv_mem hx⟩, ⟨z, zN⟩}
      have c4 : s.card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton]
        · simp only [Finset.mem_singleton, Subtype.mk.injEq]
          exact n2.symm
        · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, not_or]
          exact ⟨xinv, n1.symm⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, not_or]
          exact ⟨x1.symm, inv1.symm, z1.symm⟩
      haveI := Fintype.ofFinite N
      have := s.card_le_univ
      rw [c4, ← Nat.card_eq_fintype_card, h3] at this
      omega
end OMAAux_S_mo_33767

theorem OMA.solution : type_of% @OMA.S_mo_33767.main := by exact @OMAAux_S_mo_33767.main_aux
