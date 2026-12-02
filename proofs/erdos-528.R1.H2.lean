import OMAReductions.R_erdos_528_R1

-- Step erdos-528.R1.H2: hypothesis H2 of reduction erdos-528.R1
-- Credit: @tsalderton-source
-- H2 := ∀ k n : ℕ, 1 ≤ k →     (k : ℝ) ^ n ≤ (f n k : ℝ) ∧ (f (n + 1) k : ℝ) ≤ 2 * k * (2 * (k : ℝ) - 1) ^ n

/-!
Both counting bounds are proved by encoding a walk by its sequence of unit steps
(a coordinate and a sign). Walks using only positive steps give `k ^ n` distinct
self-avoiding walks (the coordinate sum is the time). Conversely every self-avoiding
walk is the decoding of a step sequence that never immediately reverses a step, and
there are at most `2 k (2 k - 1) ^ n` such sequences of length `n + 1`.
-/

namespace OMA.SAW528Steps

open OMA.S_erdos_528

/-- unit step -/
def unitStep {k : ℕ} (p : Fin k × Bool) : Fin k → ℤ :=
  Pi.single p.1 (if p.2 then 1 else -1)

def revStep {k : ℕ} (p : Fin k × Bool) : Fin k × Bool := (p.1, !p.2)

lemma unitStep_rev {k : ℕ} (p : Fin k × Bool) : unitStep (revStep p) = - unitStep p := by
  obtain ⟨j, b⟩ := p
  funext i
  cases b <;> by_cases h : i = j <;> simp [unitStep, revStep, Pi.single_apply, h]

lemma unitStep_injective {k : ℕ} : Function.Injective (unitStep (k := k)) := by
  rintro ⟨j, b⟩ ⟨j', b'⟩ h
  have h1 := congrFun h j
  by_cases hj : j = j'
  · subst hj
    cases b <;> cases b' <;> simp_all [unitStep]
  · cases b <;> cases b' <;> simp [unitStep, Pi.single_apply, hj] at h1

lemma sum_abs_unitStep {k : ℕ} (p : Fin k × Bool) : ∑ j, |unitStep p j| = 1 := by
  obtain ⟨j, b⟩ := p
  rw [Finset.sum_eq_single j]
  · cases b <;> simp [unitStep]
  · intro i _ hi; simp [unitStep, Pi.single_apply, hi]
  · simp

lemma sum_unitStep_true {k : ℕ} (j : Fin k) : ∑ i, unitStep (j, true) i = 1 := by
  rw [Finset.sum_eq_single j]
  · simp [unitStep]
  · intro i _ hi; simp [unitStep, Pi.single_apply, hi]
  · simp

lemma exists_unitStep {k : ℕ} (v : Fin k → ℤ) (hv : ∑ j, |v j| = 1) :
    ∃ p, v = unitStep p := by
  have hne : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hv
  obtain ⟨j, hj⟩ := hne
  have hle : |v j| ≤ 1 := by
    rw [← hv]
    exact Finset.single_le_sum (f := fun i => |v i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
  have hge : 1 ≤ |v j| := Int.one_le_abs hj
  have hrest : ∑ i ∈ Finset.univ.erase j, |v i| = 0 := by
    have := Finset.add_sum_erase Finset.univ (fun i => |v i|) (Finset.mem_univ j)
    linarith
  have hzero : ∀ i, i ≠ j → v i = 0 := by
    intro i hi
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (v i))).1 hrest i
      (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
    exact abs_eq_zero.1 this
  have h1 : |v j| = 1 := le_antisymm hle hge
  rcases abs_eq (zero_le_one) |>.1 h1 with h | h
  · refine ⟨(j, true), ?_⟩
    funext i
    by_cases hi : i = j
    · subst hi; simp [unitStep, h]
    · simp [unitStep, Pi.single_apply, hi, hzero i hi]
  · refine ⟨(j, false), ?_⟩
    funext i
    by_cases hi : i = j
    · subst hi; simp [unitStep, h]
    · simp [unitStep, Pi.single_apply, hi, hzero i hi]

/-- the walk with the given steps -/
def decode {k n : ℕ} (s : Fin n → Fin k × Bool) (i : Fin (n + 1)) : Fin k → ℤ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < i.val), unitStep (s m)

lemma decode_zero {k n : ℕ} (s : Fin n → Fin k × Bool) : decode s 0 = 0 := by
  simp [decode]

lemma decode_succ {k n : ℕ} (s : Fin n → Fin k × Bool) (m : Fin n) :
    decode s m.succ = decode s m.castSucc + unitStep (s m) := by
  unfold decode
  have : Finset.univ.filter (fun x : Fin n => x.val < m.succ.val) =
      insert m (Finset.univ.filter (fun x : Fin n => x.val < m.castSucc.val)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
      Fin.coe_castSucc]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · rintro (h | h)
      · subst h; omega
      · omega
  rw [this, Finset.sum_insert (by simp), add_comm]

lemma decode_sub {k n : ℕ} (s : Fin n → Fin k × Bool) (m : Fin n) :
    decode s m.succ - decode s m.castSucc = unitStep (s m) := by
  rw [decode_succ]; abel

def NoRev {k m : ℕ} (s : Fin m → Fin k × Bool) : Prop :=
  ∀ i j : Fin m, j.val = i.val + 1 → s j ≠ revStep (s i)

lemma walk_eq_decode {k n : ℕ} (w : Fin (n + 1) → Fin k → ℤ) (hw : IsSelfAvoidingWalk n k w) :
    ∃ s : Fin n → Fin k × Bool, decode s = w ∧ NoRev s := by
  obtain ⟨h0, hstep, hinj⟩ := hw
  have : ∀ i : Fin n, ∃ p, w i.succ - w i.castSucc = unitStep p := by
    intro i
    apply exists_unitStep
    simpa using hstep i
  choose s hs using this
  have hdec : decode s = w := by
    funext i
    induction i using Fin.induction with
    | zero => rw [decode_zero, h0]
    | succ i ih =>
      rw [decode_succ, ih, ← hs i]; abel
  refine ⟨s, hdec, ?_⟩
  intro i j hij heq
  have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext hij
  have e1 := hs i
  have e2 := hs j
  rw [heq, unitStep_rev, ← e1] at e2
  have hb : j.castSucc = i.succ := by
    ext; simp [hij]
  rw [hb] at e2
  have hw2 : w j.succ = w i.castSucc := by
    have := e2; linear_combination this
  have := congrArg Fin.val (hinj hw2)
  simp at this
  omega

lemma walk_finite (n k : ℕ) :
    {w : Fin (n + 1) → (Fin k → ℤ) | IsSelfAvoidingWalk n k w}.Finite := by
  apply Set.Finite.subset (Set.finite_univ.image (decode (k := k) (n := n)))
  intro w hw
  obtain ⟨s, hs, -⟩ := walk_eq_decode w hw
  exact ⟨s, Set.mem_univ _, hs⟩

lemma lower (n k : ℕ) : k ^ n ≤ f n k := by
  have hinj : Function.Injective (fun c : Fin n → Fin k => decode (fun m => (c m, true))) := by
    intro c c' h
    funext m
    have h1 := decode_sub (fun m => (c m, true)) m
    have h2 := decode_sub (fun m => (c' m, true)) m
    simp only at h
    rw [h] at h1
    have := unitStep_injective (h1.symm.trans h2)
    simpa using this
  have hmaps : ∀ c : Fin n → Fin k, IsSelfAvoidingWalk n k (decode (fun m => (c m, true))) := by
    intro c
    refine ⟨decode_zero _, ?_, ?_⟩
    · intro i
      have := decode_sub (fun m => (c m, true)) i
      simp only [← Pi.sub_apply, this]
      exact sum_abs_unitStep _
    · intro i i' h
      have hsum : ∀ i : Fin (n + 1), ∑ j, decode (fun m => (c m, true)) i j = i.val := by
        intro i
        induction i using Fin.induction with
        | zero => simp [decode_zero]
        | succ i ih =>
          rw [decode_succ]
          simp only [Pi.add_apply, Finset.sum_add_distrib, ih, sum_unitStep_true]
          simp
      have := congrArg (fun v => ∑ j, v j) h
      simp only [hsum] at this
      exact Fin.ext (by exact_mod_cast this)
  have := Set.ncard_le_ncard_of_injOn (fun c : Fin n → Fin k => decode (fun m => (c m, true)))
    (s := Set.univ) (t := {w : Fin (n + 1) → (Fin k → ℤ) | IsSelfAvoidingWalk n k w})
    (fun c _ => hmaps c) hinj.injOn (walk_finite n k)
  simpa [Set.ncard_univ, f] using this

open Classical in
noncomputable def A (k m : ℕ) : Finset (Fin (m + 1) → Fin k × Bool) :=
  Finset.univ.filter (fun s => NoRev s)

lemma card_A (k m : ℕ) : (A k m).card ≤ 2 * k * (2 * k - 1) ^ m := by
  induction m with
  | zero =>
    calc (A k 0).card ≤ (Finset.univ : Finset (Fin 1 → Fin k × Bool)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 2 * k * (2 * k - 1) ^ 0 := by simp [Fintype.card_prod]; ring
  | succ m ih =>
    have himg : (A k (m + 1)).image Fin.init ⊆ A k m := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro i j hij
      exact hx i.castSucc j.castSucc (by simpa using hij)
    have hfib : ∀ a ∈ (A k (m + 1)).image Fin.init,
        ((A k (m + 1)).filter (fun x => Fin.init x = a)).card ≤ 2 * k - 1 := by
      intro a _
      have hcard : (Finset.univ.erase (revStep (a (Fin.last m)))).card = 2 * k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
        simp [Fintype.card_prod]; ring_nf
      rw [← hcard]
      apply Finset.card_le_card_of_injOn (fun x => x (Fin.last (m + 1)))
      · intro x hx
        simp only [Finset.coe_filter, A, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq] at hx
        obtain ⟨hx, rfl⟩ := hx
        simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_diff, Set.mem_univ,
          Set.mem_singleton_iff, true_and]
        exact hx (Fin.last m).castSucc (Fin.last (m + 1)) (by simp)
      · intro x hx y hy hxy
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
        rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y, hx.2, hy.2]
        simp only at hxy
        rw [hxy]
    calc (A k (m + 1)).card ≤ (2 * k - 1) * ((A k (m + 1)).image Fin.init).card :=
          Finset.card_le_mul_card_image _ _ hfib
      _ ≤ (2 * k - 1) * (A k m).card := Nat.mul_le_mul_left _ (Finset.card_le_card himg)
      _ ≤ (2 * k - 1) * (2 * k * (2 * k - 1) ^ m) := Nat.mul_le_mul_left _ ih
      _ = 2 * k * (2 * k - 1) ^ (m + 1) := by ring

lemma upper (n k : ℕ) : f (n + 1) k ≤ 2 * k * (2 * k - 1) ^ n := by
  have hsub : {w : Fin (n + 1 + 1) → (Fin k → ℤ) | IsSelfAvoidingWalk (n + 1) k w} ⊆
      decode '' (A k n : Set (Fin (n + 1) → Fin k × Bool)) := by
    intro w hw
    obtain ⟨s, hs, hnr⟩ := walk_eq_decode w hw
    exact ⟨s, by simp [A, hnr], hs⟩
  calc f (n + 1) k ≤ (decode '' (A k n : Set (Fin (n + 1) → Fin k × Bool))).ncard :=
        Set.ncard_le_ncard hsub ((A k n).finite_toSet.image _)
    _ ≤ (A k n : Set (Fin (n + 1) → Fin k × Bool)).ncard := Set.ncard_image_le (A k n).finite_toSet
    _ = (A k n).card := Set.ncard_coe_finset _
    _ ≤ _ := card_A k n

end OMA.SAW528Steps

open OMA.SAW528Steps OMA.S_erdos_528 in
theorem OMA.solution : OMA.R_erdos_528_R1.H2 := by
  unfold OMA.R_erdos_528_R1.H2
  intro k n hk
  constructor
  · exact_mod_cast lower n k
  · have h := upper n k
    have hc : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    calc (f (n + 1) k : ℝ) ≤ ((2 * k * (2 * k - 1) ^ n : ℕ) : ℝ) := by exact_mod_cast h
      _ = 2 * k * (2 * (k : ℝ) - 1) ^ n := by push_cast [hc]; rfl

