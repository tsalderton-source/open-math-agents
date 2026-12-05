import OMAStatements.S_mo_215062
import Mathlib
open OMA.S_mo_215062
namespace OMAAux_S_mo_215062

theorem main_aux :
    ∀ T S N k : ℕ, (Nat.card {x : Fin k → Finset (Fin T ⊕ Fin S) // Good T S N k x} : ℤ) =
      ∑ i ∈ Finset.range (T + 1),
        (-1 : ℤ) ^ i * (T.choose i : ℤ) * ((T - i + S).choose N : ℤ) ^ k  := by
  intro T S N k
  classical
  let U := Fin k → Finset (Fin T ⊕ Fin S)
  let base : Finset U := Finset.univ.filter fun x => ∀ t, (x t).card = N
  let bad : Fin T → Finset U := fun j => base.filter fun x => ∀ t, Sum.inl j ∉ x t
  have gs : (Finset.univ.filter fun x : U => OMA.S_mo_215062.Good T S N k x) =
      (Finset.univ.inf fun j => (bad j)ᶜ) ∩ base := by
    have mb : ∀ (x : U) (j : Fin T), x ∈ (bad j)ᶜ ↔ ¬ (x ∈ base ∧ ∀ t, Sum.inl j ∉ x t) := fun x j => by
      rw [Finset.mem_compl]
      exact not_congr Finset.mem_filter
    have mbase : ∀ x : U, x ∈ base ↔ ∀ t, (x t).card = N := fun x =>
      Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))
    ext x
    rw [Finset.mem_filter, Finset.mem_inter, Finset.mem_inf, mbase]
    constructor
    · rintro ⟨-, h1, h2⟩
      refine ⟨fun j _ => (mb x j).mpr fun h => ?_, h1⟩
      obtain ⟨t, ht⟩ := h2 j
      exact h.2 t ht
    · rintro ⟨h1, h2⟩
      refine ⟨Finset.mem_univ x, h2, fun j => ?_⟩
      by_contra h
      exact (mb x j).mp (h1 j (Finset.mem_univ j)) ⟨(mbase x).mpr h2, fun t ht => h ⟨t, ht⟩⟩
  have good : (Nat.card {x : U // OMA.S_mo_215062.Good T S N k x} : ℤ) =
      ((Finset.univ.inf fun j => (bad j)ᶜ) ∩ base).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← gs]
  have cnt : ∀ I : Finset (Fin T), (base.filter fun x => ∀ j ∈ I, ∀ t, Sum.inl j ∉ x t).card =
      ((T - I.card + S).choose N) ^ k := by
    intro I
    let A : Finset (Fin T ⊕ Fin S) := (I.map ⟨Sum.inl, Sum.inl_injective⟩)ᶜ
    have e : (base.filter fun x => ∀ j ∈ I, ∀ t, Sum.inl j ∉ x t) =
        Fintype.piFinset fun _ : Fin k => A.powersetCard N := by
      ext x
      have mbase : x ∈ base ↔ ∀ t, (x t).card = N :=
        Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))
      have mp : x ∈ (Fintype.piFinset fun _ : Fin k => A.powersetCard N) ↔ ∀ t, x t ⊆ A ∧ (x t).card = N :=
        Fintype.mem_piFinset.trans (forall_congr' fun t => Finset.mem_powersetCard)
      rw [Finset.mem_filter, mbase, mp]
      constructor
      · rintro ⟨h1, h2⟩ t
        refine ⟨fun c hc => ?_, h1 t⟩
        refine Finset.mem_compl.mpr fun hm => ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hm
        exact h2 j hj t hc
      · intro h
        refine ⟨fun t => (h t).2, fun j hj t hc => ?_⟩
        exact Finset.mem_compl.mp ((h t).1 hc) (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
    have cA : A.card = T - I.card + S := by
      have : I.card ≤ T := by simpa using I.card_le_univ
      rw [Finset.card_compl, Finset.card_map, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega
    rw [e, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_powersetCard, cA]
  have ie := Finset.inclusion_exclusion_sum_inf_compl (G := ℤ) (Finset.univ : Finset (Fin T)) bad
    (fun x => if x ∈ base then 1 else 0)
  have l : ∀ V : Finset U, (∑ x ∈ V, if x ∈ base then (1 : ℤ) else 0) = (V ∩ base).card := by
    intro V
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
  simp only [l] at ie
  rw [good, ie]
  have step : ∀ I ∈ (Finset.univ : Finset (Fin T)).powerset,
      (-1 : ℤ) ^ I.card • (((I.inf bad) ∩ base).card : ℤ) =
        (-1 : ℤ) ^ I.card * ((T - I.card + S).choose N : ℤ) ^ k := by
    intro I _
    have : (I.inf bad) ∩ base = base.filter fun x => ∀ j ∈ I, ∀ t, Sum.inl j ∉ x t := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_inf, bad, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, fun j hj => (h1 j hj).2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun j hj => ⟨h1, h2 j hj⟩, h1⟩
    rw [this, cnt, smul_eq_mul, Nat.cast_pow]
  rw [Finset.sum_congr rfl step, Finset.sum_powerset_apply_card
    (fun m => (-1 : ℤ) ^ m * ((T - m + S).choose N : ℤ) ^ k), Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nsmul_eq_mul]
  ring
end OMAAux_S_mo_215062

theorem OMA.solution : type_of% @OMA.S_mo_215062.main := by exact @OMAAux_S_mo_215062.main_aux
