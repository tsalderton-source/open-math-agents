import OMAReductions.R_oeis_a373646_R1

-- Step oeis-a373646.R1.H1: hypothesis H1 of reduction oeis-a373646.R1
-- Credit: @tsalderton-source
-- H1 := 8541224 ∈ {n : ℕ | 0 < n ∧ ¬ IsRepresentable n}
-- For each k ≤ 1033, n = 8541224 - polygonal k has some m ≤ n, m ∤ n, whose smaller divisors
-- sum to less than m; such m is not a sum of distinct divisors, so n is not practical.

namespace LaneS373646

open OMA.S_oeis_a373646

/-- Sum of the divisors of `n` below `m`. -/
def S (n m : ℕ) : ℕ := ∑ d ∈ Finset.range m, if n % d = 0 then d else 0

theorem key (n m : ℕ) (hm : m ≤ n) (hnd : n % m ≠ 0) (hs : S n m < m) : ¬ IsPractical n := by
  rintro ⟨_, h⟩
  obtain ⟨s, hsub, hsum⟩ := h m hm
  have hS : S n m = ∑ d ∈ (Finset.range m).filter (fun d => n % d = 0), d := by
    rw [S, Finset.sum_filter]
  have hsub2 : s ⊆ (Finset.range m).filter (fun d => n % d = 0) := by
    intro i hi
    have hdiv : i ∣ n := Nat.dvd_of_mem_divisors (hsub hi)
    have hle : i ≤ m := by
      have := Finset.single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hi
      omega
    have hne : i ≠ m := by
      rintro rfl
      exact hnd (Nat.mod_eq_zero_of_dvd hdiv)
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_of_le_of_ne hle hne, Nat.mod_eq_zero_of_dvd hdiv⟩
  have := Finset.sum_le_sum_of_subset hsub2 (f := id)
  simp only [id] at this
  omega

def scan (n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, m, acc => (decide (m ≤ n) && n % m != 0 && decide (acc < m)) ||
      scan n f (m+1) (if n % m = 0 then acc + m else acc)

theorem scan_sound (n : ℕ) : ∀ f m acc, acc = S n m → scan n f m acc = true → ¬ IsPractical n := by
  intro f
  induction f with
  | zero => intro m acc _ h; simp [scan] at h
  | succ f ih =>
    intro m acc hacc h
    simp only [scan, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · exact key n m h1 h2 (hacc ▸ h3)
    · refine ih (m+1) _ ?_ h
      rw [S, Finset.sum_range_succ, ← S, ← hacc]
      split_ifs <;> simp

def ok (k : ℕ) : Bool := scan (8541224 - k * (16 * k - 14) / 2) 2100 1 0

def allOk : ℕ → Bool
  | 0 => true
  | k+1 => ok k && allOk k

theorem allOk_spec : ∀ K, allOk K = true → ∀ k < K, ok k = true := by
  intro K
  induction K with
  | zero => intro _ k hk; omega
  | succ K ih =>
    intro h k hk
    simp only [allOk, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact ih h.2 k hk
    · exact h.1

theorem allOk_1034 : allOk 1034 = true := by decide +kernel

end LaneS373646

open OMA.S_oeis_a373646 in
theorem OMA.solution : OMA.R_oeis_a373646_R1.H1 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨p, k, hp, hpk⟩
  have hk : k < 1034 := by
    by_contra hk
    rw [not_lt] at hk
    have h1 : 1034 * (16 * 1034 - 14) / 2 ≤ polygonal k := by
      unfold polygonal
      exact Nat.div_le_div_right (Nat.mul_le_mul hk (by omega))
    norm_num at h1
    omega
  have hok := LaneS373646.allOk_spec 1034 LaneS373646.allOk_1034 k hk
  have hp' : p = 8541224 - k * (16 * k - 14) / 2 := by
    unfold polygonal at hpk
    omega
  exact LaneS373646.scan_sound _ 2100 1 0 (by simp [LaneS373646.S]) hok (hp' ▸ hp)
