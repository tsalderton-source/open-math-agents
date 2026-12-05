import OMAStatements.S_mo_401582
open OMA.S_mo_401582
open scoped BigOperators
namespace OMAAux_S_mo_401582

theorem main_aux :
    ∀ (h : ℝ) (d : ℕ) (a b : ℝ →₀ ℝ), h ≠ 0 →
      a.support.card ≤ d → b.support.card ≤ d →
      (∀ k < d, moment a (2*k) = moment b (2*k) ∧
        quadraticValue a h k = quadraticValue b h k) →
      a = b  := by
  intro h d a b hh ha hb heq
  have hq : ∀ (m : ℝ →₀ ℝ) (k : ℕ), OMA.S_mo_401582.quadraticValue m h k
      = (OMA.S_mo_401582.moment m (2 * k) - OMA.S_mo_401582.moment m (2 * k + 1)) / h := by
    intro m k
    unfold OMA.S_mo_401582.quadraticValue OMA.S_mo_401582.moment Finsupp.sum
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only
    rw [pow_succ]
    ring
  have hmom : ∀ j < 2 * d, OMA.S_mo_401582.moment a j = OMA.S_mo_401582.moment b j := by
    intro j hj
    obtain ⟨k, rfl | rfl⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
    · exact (heq k (by omega)).1
    · have h1 := (heq k (by omega)).1
      have h2 := (heq k (by omega)).2
      rw [hq, hq, div_left_inj' hh] at h2
      linarith
  set c : ℝ →₀ ℝ := a - b with hc
  have hsub : ∀ j, OMA.S_mo_401582.moment c j
      = OMA.S_mo_401582.moment a j - OMA.S_mo_401582.moment b j := by
    intro j
    unfold OMA.S_mo_401582.moment
    rw [hc]
    exact Finsupp.sum_sub_index fun r x y => sub_mul x y _
  have hcard : c.support.card ≤ 2 * d := by
    have h1 : c.support ⊆ a.support ∪ b.support := Finsupp.support_sub
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    omega
  set e := c.support.equivFin.symm with he
  have hf : Function.Injective fun i : Fin c.support.card => ((e i : c.support) : ℝ) :=
    fun i j h => e.injective (Subtype.ext h)
  have hv : (fun i : Fin c.support.card => c (e i : ℝ)) = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf fun i => ?_
    have h1 : OMA.S_mo_401582.moment c (i : ℕ) = 0 := by
      rw [hsub, hmom _ (lt_of_lt_of_le i.2 hcard), sub_self]
    rw [Equiv.sum_comp e (fun r : c.support => c (r : ℝ) * (r : ℝ) ^ (i : ℕ)),
      Finset.sum_coe_sort c.support (fun r => c r * r ^ (i : ℕ))]
    exact h1
  have hc0 : c = 0 := by
    rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro r hr
    have := congrFun hv (e.symm ⟨r, hr⟩)
    rw [Equiv.apply_symm_apply] at this
    exact (Finsupp.mem_support_iff.1 hr) this
  exact sub_eq_zero.1 hc0
end OMAAux_S_mo_401582

theorem OMA.solution : type_of% @OMA.S_mo_401582.main := by exact @OMAAux_S_mo_401582.main_aux
