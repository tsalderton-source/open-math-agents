import OMAStatements.S_mo_240470
open OMA.S_mo_240470
open scoped BigOperators
namespace OMAAux_S_mo_240470
open scoped BigOperators
theorem main_aux : ∀ (m n : ℕ) (_ : m < n) (G : Subgroup (Equiv.Perm (Fin n))),
    (∀ (a : Fin m ↪ Fin n) (g h : G),
      (∀ i, g.val (a i) = a i) → (∀ i, h.val (a i) = a i) → g * h = h * g) →
    Nat.card G ≤ n ^ m * 2 ^ (n - m)  := by
  classical
  intro m n hmn G hab
  let a : Fin m ↪ Fin n := Fin.castLEEmb hmn.le
  let H : Subgroup (Equiv.Perm (Fin n)) :=
    { carrier := {g | g ∈ G ∧ ∀ i, g (a i) = a i}
      one_mem' := ⟨G.one_mem, fun i => rfl⟩
      mul_mem' := fun {g h} hg hh => ⟨G.mul_mem hg.1 hh.1, fun i => by
        rw [Equiv.Perm.mul_apply, hh.2, hg.2]⟩
      inv_mem' := fun {g} hg => ⟨G.inv_mem hg.1, fun i => by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, hg.2]⟩ }
  have hcomm : ∀ g ∈ H, ∀ h ∈ H, g * h = h * g := by
    intro g hg h hh
    have := hab a ⟨g, hg.1⟩ ⟨h, hh.1⟩ hg.2 hh.2
    exact congrArg Subtype.val this
  have step1 : Nat.card G ≤ n ^ m * Nat.card H := by
    let T : G → (Fin m → Fin n) := fun g i => g.val (a i)
    have hrep : ∀ g : G, ∃ r : G, T r = T g := fun g => ⟨g, rfl⟩
    let R : (Fin m → Fin n) → G := fun t =>
      if h : ∃ r : G, T r = t then Classical.choose h else 1
    have hR : ∀ g : G, T (R (T g)) = T g := by
      intro g
      have h : ∃ r : G, T r = T g := hrep g
      simp only [R, dif_pos h]
      exact Classical.choose_spec h
    have hmemH : ∀ g : G, (R (T g)).val⁻¹ * g.val ∈ H := by
      intro g
      refine ⟨G.mul_mem (G.inv_mem (R (T g)).2) g.2, fun i => ?_⟩
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
      exact (congrFun (hR g) i).symm
    let F : G → (Fin m → Fin n) × H := fun g => (T g, ⟨_, hmemH g⟩)
    have hF : Function.Injective F := by
      intro g g' h
      have h1 : T g = T g' := congrArg Prod.fst h
      have h2 : (R (T g)).val⁻¹ * g.val = (R (T g')).val⁻¹ * g'.val :=
        congrArg (fun p => (p.2 : Equiv.Perm (Fin n))) h
      rw [h1] at h2
      exact Subtype.ext (mul_left_cancel h2)
    have := Nat.card_le_card_of_injective F hF
    simpa [Nat.card_prod, Nat.card_fun] using this
  have step2 : Nat.card H ≤ 2 ^ (n - m) := by
    let s : Setoid (Fin n) :=
      { r := fun x y => ∃ h ∈ H, h x = y
        iseqv :=
          { refl := fun x => ⟨1, H.one_mem, rfl⟩
            symm := fun {x y} ⟨h, hh, e⟩ => ⟨h⁻¹, H.inv_mem hh, by
              rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, e]⟩
            trans := fun {x y z} ⟨h, hh, e⟩ ⟨h', hh', e'⟩ => ⟨h' * h, H.mul_mem hh' hh, by
              rw [Equiv.Perm.mul_apply, e, e']⟩ } }
    let Q := Quotient s
    let fib : Q → Type := fun q => {y : Fin n // Quotient.mk s y = q}
    have hout : ∀ q : Q, Quotient.mk s q.out = q := fun q => Quotient.out_eq q
    have horb : ∀ (h : H) (x : Fin n), Quotient.mk s (h.val x) = Quotient.mk s x := by
      intro h x
      exact (Quotient.sound (show s.r x (h.val x) from ⟨h.val, h.2, rfl⟩)).symm
    let E : H → ((q : Q) → fib q) := fun h q => ⟨h.val q.out, by rw [horb, hout]⟩
    have hE : Function.Injective E := by
      intro h h' e
      refine Subtype.ext (Equiv.ext fun x => ?_)
      set q : Q := Quotient.mk s x with hq
      have h1 : h.val q.out = h'.val q.out := congrArg Subtype.val (congrFun e q)
      obtain ⟨g, hg, hgx⟩ : s.r q.out x := Quotient.exact (hout q)
      have c1 := DFunLike.congr_fun (hcomm h.val h.2 g hg) q.out
      have c2 := DFunLike.congr_fun (hcomm h'.val h'.2 g hg) q.out
      simp only [Equiv.Perm.mul_apply] at c1 c2
      rw [← hgx, c1, c2, h1]
    have hcard := Nat.card_le_card_of_injective E hE
    rw [Nat.card_pi] at hcard
    refine hcard.trans ?_
    let Fx : Finset (Fin n) := Finset.univ.image a
    have hF : Fxᶜ.card = n - m := by
      rw [Finset.card_compl, Finset.card_image_of_injective _ a.injective]
      simp
    let c : Q → ℕ := fun q => (Fxᶜ.filter (fun y => Quotient.mk s y = q)).card
    have hsum : ∑ q : Q, c q = n - m := by
      rw [← hF]
      exact (Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ _)).symm
    have hle : ∀ q : Q, Nat.card (fib q) ≤ 2 ^ c q := by
      intro q
      by_cases hfix : ∃ i, Quotient.mk s (a i) = q
      · obtain ⟨i, hi⟩ := hfix
        have hsing : Subsingleton (fib q) := by
          have key : ∀ y : Fin n, Quotient.mk s y = q → y = a i := by
            intro y hy
            obtain ⟨g, hg, hgx⟩ : s.r (a i) y := Quotient.exact (hi.trans hy.symm)
            rw [← hgx, hg.2]
          exact ⟨fun y z => Subtype.ext ((key _ y.2).trans (key _ z.2).symm)⟩
        exact (Finite.card_le_one_iff_subsingleton.2 hsing).trans Nat.one_le_two_pow
      · have hcq : c q = Nat.card (fib q) := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          refine congrArg Finset.card ?_
          ext y
          simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
          refine ⟨fun h => h.2, fun h => ⟨fun hy => ?_, h⟩⟩
          obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hy
          exact hfix ⟨i, by rw [hi]; exact h⟩
        rw [hcq]
        exact (Nat.lt_two_pow_self).le
    calc ∏ q : Q, Nat.card (fib q) ≤ ∏ q : Q, 2 ^ c q := Finset.prod_le_prod' (fun q _ => hle q)
      _ = 2 ^ (n - m) := by rw [Finset.prod_pow_eq_pow_sum, hsum]
  exact step1.trans (Nat.mul_le_mul_left _ step2)
end OMAAux_S_mo_240470

theorem OMA.solution : type_of% @OMA.S_mo_240470.main := by exact @OMAAux_S_mo_240470.main_aux
