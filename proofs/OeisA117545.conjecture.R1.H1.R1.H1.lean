import OMAReductions.R_OeisA117545_conjecture_R1_H1_R1

-- Credit: @tsalderton-source
-- A cyclotomic-prime witness for every base from 1 through 100.
-- The larger primes use Pocklington certificates with recursively verified factors.

-- The modular exponentiation and Pocklington lemmas are adapted from project PR #64709.
private def powMod (a e m : ℕ) : ℕ :=
  if m = 0 then 0 else go (a % m) e 1
where
  go (base exp acc : ℕ) : ℕ :=
    if exp = 0 then acc
    else
      let acc' := if exp % 2 = 1 then (acc * base) % m else acc
      go ((base * base) % m) (exp / 2) acc'
  termination_by exp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private lemma powMod_go_modEq (m : ℕ) (base exp acc : ℕ) :
    powMod.go m base exp acc ≡ acc * base ^ exp [MOD m] := by
  induction exp using Nat.strong_induction_on generalizing base acc with
  | h e ih =>
    unfold powMod.go
    split_ifs with he0 hodd
    · subst he0
      simp [Nat.ModEq]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide)
      have h1 := ih (e / 2) hlt ((base * base) % m) ((acc * base) % m)
      have h2 : (acc * base) % m * ((base * base) % m) ^ (e / 2) ≡
          (acc * base) * (base * base) ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)
      have h3 : (acc * base) * (base * base) ^ (e / 2) = acc * base ^ e := by
        have hdecomp : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [hdecomp, pow_succ, pow_mul, sq]
        ring
      exact h1.trans (h3 ▸ h2)
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide)
      have h1 := ih (e / 2) hlt ((base * base) % m) acc
      have h2 : acc * ((base * base) % m) ^ (e / 2) ≡ acc * (base * base) ^ (e / 2) [MOD m] :=
        Nat.ModEq.mul_left acc ((Nat.mod_modEq _ _).pow _)
      have h3 : acc * (base * base) ^ (e / 2) = acc * base ^ e := by
        have hdecomp : e = 2 * (e / 2) := by omega
        conv_rhs => rw [hdecomp, pow_mul, sq]
      exact h1.trans (h3 ▸ h2)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private lemma powMod_go_lt (m : ℕ) (hm : 0 < m) (base exp acc : ℕ) (hacc : acc < m) :
    powMod.go m base exp acc < m := by
  induction exp using Nat.strong_induction_on generalizing base acc with
  | h e ih =>
    unfold powMod.go
    split_ifs with he0 hodd
    · exact hacc
    · exact ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide))
        ((base * base) % m) ((acc * base) % m) (Nat.mod_lt _ hm)
    · exact ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide))
        ((base * base) % m) acc hacc

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private lemma powMod_eq (a e m : ℕ) (hm : 1 < m) :
    powMod a e m = a ^ e % m := by
  have hm0 : m ≠ 0 := by omega
  have hmpos : 0 < m := by omega
  unfold powMod
  rw [if_neg hm0]
  have hlt : powMod.go m (a % m) e 1 < m := powMod_go_lt m hmpos (a % m) e 1 hm
  have hmeq : powMod.go m (a % m) e 1 ≡ a ^ e [MOD m] := by
    have h1 := powMod_go_modEq m (a % m) e 1
    rw [one_mul] at h1
    exact h1.trans ((Nat.mod_modEq a m).pow e)
  rw [← Nat.mod_eq_of_lt hlt]
  exact hmeq

private def facProd (L : List (ℕ × ℕ)) : ℕ :=
  L.foldr (fun qe acc => qe.1 ^ qe.2 * acc) 1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private lemma dvd_facProd_imp_mem (L : List (ℕ × ℕ)) (hL : ∀ qe ∈ L, qe.1.Prime)
    (r : ℕ) (hr : r.Prime) (hdvd : r ∣ facProd L) :
    ∃ qe ∈ L, qe.1 = r := by
  induction L with
  | nil =>
    simp [facProd] at hdvd
    exact absurd hdvd hr.ne_one
  | cons hd tl ih =>
    simp only [facProd, List.foldr_cons] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · have hhd : hd.1.Prime := hL hd (List.mem_cons_self ..)
      have hr1 : r ∣ hd.1 := hr.dvd_of_dvd_pow h1
      have heq : hd.1 = r := ((Nat.prime_dvd_prime_iff_eq hr hhd).mp hr1).symm
      exact ⟨hd, List.mem_cons_self .., heq⟩
    · obtain ⟨qe, hmem, heq⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) h2
      exact ⟨qe, List.mem_cons_of_mem _ hmem, heq⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private lemma prime_of_pocklington (N a : ℕ) (L : List (ℕ × ℕ))
    (hN : 1 < N)
    (hL : ∀ qe ∈ L, qe.1.Prime)
    (hFdvd : facProd L ∣ N - 1)
    (hF2 : N < facProd L * facProd L)
    (ha1 : powMod a (N - 1) N = 1)
    (hag : ∀ qe ∈ L, 1 < powMod a ((N - 1) / qe.1) N ∧
      Nat.gcd (powMod a ((N - 1) / qe.1) N - 1) N = 1) :
    N.Prime := by
  by_contra hnot
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hp2 : p * p ≤ N := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnot
  have hFlt : p < facProd L := by nlinarith
  have : Fact p.Prime := ⟨hp⟩
  set x : ZMod p := (a : ZMod p)
  have hpow1 : a ^ (N - 1) % N = 1 := by rwa [← powMod_eq a (N - 1) N hN]
  have hxpow : x ^ (N - 1) = 1 := by
    have hmod : a ^ (N - 1) % p = 1 := by
      have h1 : (a ^ (N - 1) % N) % p = a ^ (N - 1) % p := Nat.mod_mod_of_dvd _ hpN
      rw [hpow1, Nat.mod_eq_of_lt hp.one_lt] at h1
      exact h1.symm
    have hcast : ((a ^ (N - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', hmod, Nat.mod_eq_of_lt hp.one_lt]
    simpa [x] using hcast
  have hN1pos : 0 < N - 1 := Nat.sub_pos_of_lt hN
  have hxne : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow hN1pos.ne'] at hxpow
    exact zero_ne_one hxpow
  set d := orderOf x
  have hdpos : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨N - 1, hN1pos, hxpow⟩)
  have hdN1 : d ∣ N - 1 := orderOf_dvd_of_pow_eq_one hxpow
  have hdp1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hxne)
  have hFd : facProd L ∣ d := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro q k hq hqk
    by_cases hk0 : k = 0
    · simp [hk0]
    · have hqF : q ∣ facProd L := (dvd_pow_self q hk0).trans hqk
      obtain ⟨qe, hqemem, hqeq⟩ := dvd_facProd_imp_mem L hL q hq hqF
      have hqN1 : q ^ k ∣ N - 1 := hqk.trans hFdvd
      have hk_le : k ≤ (N - 1).factorization q :=
        (hq.pow_dvd_iff_le_factorization hN1pos.ne').mp hqN1
      suffices hle_d : (N - 1).factorization q ≤ d.factorization q by
        exact (hq.pow_dvd_iff_le_factorization hdpos.ne').mpr (hk_le.trans hle_d)
      by_contra hlt_d
      push Not at hlt_d
      have hd_dvd_div : d ∣ (N - 1) / q := by
        have hq_dvd_N1 : q ∣ N - 1 := hqF.trans hFdvd
        have hdiv0 : (N - 1) / q ≠ 0 :=
          (Nat.div_pos (Nat.le_of_dvd hN1pos hq_dvd_N1) hq.pos).ne'
        rw [← Nat.factorization_le_iff_dvd hdpos.ne' hdiv0]
        intro r
        have hfac_div : ((N - 1) / q).factorization r =
            (N - 1).factorization r - q.factorization r := by
          rw [Nat.factorization_div hq_dvd_N1]
          rfl
        rw [hfac_div]
        have hd_le_N1 : d.factorization r ≤ (N - 1).factorization r :=
          ((Nat.factorization_le_iff_dvd hdpos.ne' hN1pos.ne').mpr hdN1) r
        by_cases hrq : r = q
        · subst hrq
          rw [hq.factorization_self]
          omega
        · rw [hq.factorization, Finsupp.single_eq_of_ne hrq]
          omega
      have hxdiv : x ^ ((N - 1) / q) = 1 := by
        obtain ⟨t, ht⟩ := hd_dvd_div
        rw [ht, pow_mul, pow_orderOf_eq_one, one_pow]
      set r := powMod a ((N - 1) / q) N
      have hr_eq : r = a ^ ((N - 1) / q) % N := powMod_eq a ((N - 1) / q) N hN
      have hrg : 1 < r ∧ Nat.gcd (r - 1) N = 1 := by
        have := hag qe hqemem
        rwa [hqeq] at this
      have hr_mod_p : r ≡ 1 [MOD p] := by
        have h1 : r % p = a ^ ((N - 1) / q) % p := by
          rw [hr_eq]
          exact Nat.mod_mod_of_dvd _ hpN
        have h2 : ((a ^ ((N - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
          simpa [x] using hxdiv
        have h3 : a ^ ((N - 1) / q) % p = 1 % p := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h2
        exact h1.trans h3
      have hp_dvd_r1 : p ∣ r - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hr_mod_p.symm
      have hp_dvd_gcd : p ∣ Nat.gcd (r - 1) N := Nat.dvd_gcd hp_dvd_r1 hpN
      rw [hrg.2] at hp_dvd_gcd
      exact hp.ne_one (Nat.dvd_one.mp hp_dvd_gcd)
  have hFle : facProd L ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (hFd.trans hdp1)
  omega


private def factors_1136089 : List (ℕ × ℕ) := [(31, 1), (509, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_1136089 : Nat.Prime 1136089 := by
  refine prime_of_pocklington 1136089 2 factors_1136089 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_1136089, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · norm_num
  · intro qe h
    simp only [factors_1136089, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel

private def factors_1318831 : List (ℕ × ℕ) := [(43961, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_1318831 : Nat.Prime 1318831 := by
  refine prime_of_pocklington 1318831 2 factors_1318831 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_1318831, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    · norm_num
  · intro qe h
    simp only [factors_1318831, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl <;> decide +kernel

private def factors_1772893 : List (ℕ × ℕ) := [(11, 3), (37, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_1772893 : Nat.Prime 1772893 := by
  refine prime_of_pocklington 1772893 2 factors_1772893 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_1772893, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · norm_num
  · intro qe h
    simp only [factors_1772893, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel

private def factors_1824841 : List (ℕ × ℕ) := [(37, 1), (137, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_1824841 : Nat.Prime 1824841 := by
  refine prime_of_pocklington 1824841 2 factors_1824841 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_1824841, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · norm_num
  · intro qe h
    simp only [factors_1824841, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel

private def factors_3500201 : List (ℕ × ℕ) := [(5, 2), (37, 1), (43, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_3500201 : Nat.Prime 3500201 := by
  refine prime_of_pocklington 3500201 2 factors_3500201 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_3500201, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [factors_3500201, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def factors_4353691 : List (ℕ × ℕ) := [(79, 1), (167, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_4353691 : Nat.Prime 4353691 := by
  refine prime_of_pocklington 4353691 2 factors_4353691 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_4353691, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · norm_num
  · intro qe h
    simp only [factors_4353691, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel

private def factors_4778021 : List (ℕ × ℕ) := [(17, 1), (23, 1), (47, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_4778021 : Nat.Prime 4778021 := by
  refine prime_of_pocklington 4778021 2 factors_4778021 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_4778021, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [factors_4778021, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def factors_6700417 : List (ℕ × ℕ) := [(17449, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_6700417 : Nat.Prime 6700417 := by
  refine prime_of_pocklington 6700417 3 factors_6700417 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_6700417, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    · norm_num
  · intro qe h
    simp only [factors_6700417, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl <;> decide +kernel

private def factors_16007041 : List (ℕ × ℕ) := [(2, 7), (397, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_16007041 : Nat.Prime 16007041 := by
  refine prime_of_pocklington 16007041 11 factors_16007041 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_16007041, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · norm_num
  · intro qe h
    simp only [factors_16007041, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel

private def factors_17846401 : List (ℕ × ℕ) := [(2, 7), (13, 2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_17846401 : Nat.Prime 17846401 := by
  refine prime_of_pocklington 17846401 7 factors_17846401 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_17846401, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · norm_num
  · intro qe h
    simp only [factors_17846401, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel

private def factors_22253377 : List (ℕ × ℕ) := [(115903, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_22253377 : Nat.Prime 22253377 := by
  refine prime_of_pocklington 22253377 3 factors_22253377 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_22253377, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    · norm_num
  · intro qe h
    simp only [factors_22253377, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl <;> decide +kernel

private def factors_26830399 : List (ℕ × ℕ) := [(638819, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_26830399 : Nat.Prime 26830399 := by
  refine prime_of_pocklington 26830399 2 factors_26830399 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_26830399, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    · norm_num
  · intro qe h
    simp only [factors_26830399, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl <;> decide +kernel

private def factors_28792661 : List (ℕ × ℕ) := [(37, 1), (41, 1), (73, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_28792661 : Nat.Prime 28792661 := by
  refine prime_of_pocklington 28792661 2 factors_28792661 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_28792661, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [factors_28792661, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def factors_39449441 : List (ℕ × ℕ) := [(79, 1), (3121, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_39449441 : Nat.Prime 39449441 := by
  refine prime_of_pocklington 39449441 2 factors_39449441 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_39449441, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · norm_num
  · intro qe h
    simp only [factors_39449441, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel

private def factors_48037081 : List (ℕ × ℕ) := [(13, 1), (53, 1), (83, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_48037081 : Nat.Prime 48037081 := by
  refine prime_of_pocklington 48037081 2 factors_48037081 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_48037081, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [factors_48037081, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def factors_52822061 : List (ℕ × ℕ) := [(43, 1), (3613, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_52822061 : Nat.Prime 52822061 := by
  refine prime_of_pocklington 52822061 2 factors_52822061 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_52822061, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · norm_num
  · intro qe h
    simp only [factors_52822061, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel

private def factors_71630833 : List (ℕ × ℕ) := [(23, 2), (31, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_71630833 : Nat.Prime 71630833 := by
  refine prime_of_pocklington 71630833 2 factors_71630833 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_71630833, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · norm_num
  · intro qe h
    simp only [factors_71630833, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel

private def factors_590268779 : List (ℕ × ℕ) := [(26830399, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_590268779 : Nat.Prime 590268779 := by
  refine prime_of_pocklington 590268779 2 factors_590268779 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_590268779, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    · exact prime_26830399
  · intro qe h
    simp only [factors_590268779, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl <;> decide +kernel

private def factors_917087137 : List (ℕ × ℕ) := [(2, 5), (7, 2), (331, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_917087137 : Nat.Prime 917087137 := by
  refine prime_of_pocklington 917087137 5 factors_917087137 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_917087137, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [factors_917087137, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def factors_13564461457 : List (ℕ × ℕ) := [(7, 2), (43, 1), (181, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_13564461457 : Nat.Prime 13564461457 := by
  refine prime_of_pocklington 13564461457 2 factors_13564461457 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_13564461457, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [factors_13564461457, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def factors_52379047267 : List (ℕ × ℕ) := [(61, 1), (97, 1), (523, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_52379047267 : Nat.Prime 52379047267 := by
  refine prime_of_pocklington 52379047267 2 factors_52379047267 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_52379047267, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [factors_52379047267, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def factors_438668366137 : List (ℕ × ℕ) := [(29, 1), (31, 1), (1069, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_438668366137 : Nat.Prime 438668366137 := by
  refine prime_of_pocklington 438668366137 2 factors_438668366137 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_438668366137, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [factors_438668366137, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def factors_654022685443 : List (ℕ × ℕ) := [(47, 1), (199, 1), (1249, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_654022685443 : Nat.Prime 654022685443 := by
  refine prime_of_pocklington 654022685443 2 factors_654022685443 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_654022685443, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [factors_654022685443, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def factors_742912017121 : List (ℕ × ℕ) := [(2, 5), (229, 1), (1303, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_742912017121 : Nat.Prime 742912017121 := by
  refine prime_of_pocklington 742912017121 11 factors_742912017121 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_742912017121, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [factors_742912017121, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def factors_230512752775793 : List (ℕ × ℕ) := [(106747, 1), (4353691, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_230512752775793 : Nat.Prime 230512752775793 := by
  refine prime_of_pocklington 230512752775793 2 factors_230512752775793 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_230512752775793, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_4353691
  · intro qe h
    simp only [factors_230512752775793, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel

private def factors_178250690949465223 : List (ℕ × ℕ) := [(2011, 1), (3851, 1), (5581, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_178250690949465223 : Nat.Prime 178250690949465223 := by
  refine prime_of_pocklington 178250690949465223 2 factors_178250690949465223 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_178250690949465223, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [factors_178250690949465223, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def factors_3282747916283682841 : List (ℕ × ℕ) := [(397, 1), (590268779, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_3282747916283682841 : Nat.Prime 3282747916283682841 := by
  refine prime_of_pocklington 3282747916283682841 2 factors_3282747916283682841 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_3282747916283682841, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_590268779
  · intro qe h
    simp only [factors_3282747916283682841, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel

private def factors_18446744069414584321 : List (ℕ × ℕ) := [(2, 32)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_18446744069414584321 : Nat.Prime 18446744069414584321 := by
  refine prime_of_pocklington 18446744069414584321 7 factors_18446744069414584321 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_18446744069414584321, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    · norm_num
  · intro qe h
    simp only [factors_18446744069414584321, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl <;> decide +kernel

private def factors_22390512687494871811 : List (ℕ × ℕ) := [(281, 1), (3581, 1), (1318831, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_22390512687494871811 : Nat.Prime 22390512687494871811 := by
  refine prime_of_pocklington 22390512687494871811 2 factors_22390512687494871811 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_22390512687494871811, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1318831
  · intro qe h
    simp only [factors_22390512687494871811, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def factors_109912203092239643840221 : List (ℕ × ℕ) := [(523, 1), (29989, 1), (236377, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_109912203092239643840221 : Nat.Prime 109912203092239643840221 := by
  refine prime_of_pocklington 109912203092239643840221 2 factors_109912203092239643840221 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_109912203092239643840221, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [factors_109912203092239643840221, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def factors_585578449280908796570517800071 : List (ℕ × ℕ) := [(10009, 1), (829639, 1), (1136089, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_585578449280908796570517800071 : Nat.Prime 585578449280908796570517800071 := by
  refine prime_of_pocklington 585578449280908796570517800071 2 factors_585578449280908796570517800071 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_585578449280908796570517800071, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1136089
  · intro qe h
    simp only [factors_585578449280908796570517800071, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def factors_62065212901958868055012327674641 : List (ℕ × ℕ) := [(189977, 1), (230512752775793, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_62065212901958868055012327674641 : Nat.Prime 62065212901958868055012327674641 := by
  refine prime_of_pocklington 62065212901958868055012327674641 2 factors_62065212901958868055012327674641 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_62065212901958868055012327674641, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_230512752775793
  · intro qe h
    simp only [factors_62065212901958868055012327674641, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel

private def factors_39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 : List (ℕ × ℕ) := [(2, 12), (17, 1), (97, 1), (193, 1), (241, 1), (257, 1), (641, 1), (673, 1), (65537, 1), (6700417, 1), (22253377, 1), (18446744069414584321, 1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem prime_39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 : Nat.Prime 39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 := by
  refine prime_of_pocklington 39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 59 factors_39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [factors_39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_6700417
    · exact prime_22253377
    · exact prime_18446744069414584321
  · intro qe h
    simp only [factors_39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_at_1 :
    Polynomial.cyclotomic 1 ℤ = Polynomial.X - 1 := by
  symm
  apply (Polynomial.eq_cyclotomic_iff (by decide : 0 < 1) _).2
  rw [show (1 : ℕ).properDivisors = ∅ by decide +kernel]
  norm_num [Finset.prod_insert] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_at_2 :
    Polynomial.cyclotomic 2 ℤ = Polynomial.X + 1 := by
  symm
  apply (Polynomial.eq_cyclotomic_iff (by decide : 0 < 2) _).2
  rw [show (2 : ℕ).properDivisors = {1} by decide +kernel]
  norm_num [Finset.prod_insert, cyclo_at_1] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_at_3 :
    Polynomial.cyclotomic 3 ℤ = Polynomial.X ^ 2 + Polynomial.X + 1 := by
  symm
  apply (Polynomial.eq_cyclotomic_iff (by decide : 0 < 3) _).2
  rw [show (3 : ℕ).properDivisors = {1} by decide +kernel]
  norm_num [Finset.prod_insert, cyclo_at_1] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_at_4 :
    Polynomial.cyclotomic 4 ℤ = Polynomial.X ^ 2 + 1 := by
  symm
  apply (Polynomial.eq_cyclotomic_iff (by decide : 0 < 4) _).2
  rw [show (4 : ℕ).properDivisors = {1, 2} by decide +kernel]
  norm_num [Finset.prod_insert, cyclo_at_1, cyclo_at_2] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_at_5 :
    Polynomial.cyclotomic 5 ℤ = Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 := by
  symm
  apply (Polynomial.eq_cyclotomic_iff (by decide : 0 < 5) _).2
  rw [show (5 : ℕ).properDivisors = {1} by decide +kernel]
  norm_num [Finset.prod_insert, cyclo_at_1] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_at_6 :
    Polynomial.cyclotomic 6 ℤ = Polynomial.X ^ 2 - Polynomial.X + 1 := by
  symm
  apply (Polynomial.eq_cyclotomic_iff (by decide : 0 < 6) _).2
  rw [show (6 : ℕ).properDivisors = {1, 2, 3} by decide +kernel]
  norm_num [Finset.prod_insert, cyclo_at_1, cyclo_at_2, cyclo_at_3] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_at_7 :
    Polynomial.cyclotomic 7 ℤ = Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 := by
  symm
  apply (Polynomial.eq_cyclotomic_iff (by decide : 0 < 7) _).2
  rw [show (7 : ℕ).properDivisors = {1} by decide +kernel]
  norm_num [Finset.prod_insert, cyclo_at_1] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_at_9 :
    Polynomial.cyclotomic 9 ℤ = Polynomial.X ^ 6 + Polynomial.X ^ 3 + 1 := by
  symm
  apply (Polynomial.eq_cyclotomic_iff (by decide : 0 < 9) _).2
  rw [show (9 : ℕ).properDivisors = {1, 3} by decide +kernel]
  norm_num [Finset.prod_insert, cyclo_at_1, cyclo_at_3] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_at_10 :
    Polynomial.cyclotomic 10 ℤ = Polynomial.X ^ 4 - Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.X + 1 := by
  symm
  apply (Polynomial.eq_cyclotomic_iff (by decide : 0 < 10) _).2
  rw [show (10 : ℕ).properDivisors = {1, 2, 5} by decide +kernel]
  norm_num [Finset.prod_insert, cyclo_at_1, cyclo_at_2, cyclo_at_5] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_at_11 :
    Polynomial.cyclotomic 11 ℤ = Polynomial.X ^ 10 + Polynomial.X ^ 9 + Polynomial.X ^ 8 + Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 := by
  symm
  apply (Polynomial.eq_cyclotomic_iff (by decide : 0 < 11) _).2
  rw [show (11 : ℕ).properDivisors = {1} by decide +kernel]
  norm_num [Finset.prod_insert, cyclo_at_1] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_at_12 :
    Polynomial.cyclotomic 12 ℤ = Polynomial.X ^ 4 - Polynomial.X ^ 2 + 1 := by
  symm
  apply (Polynomial.eq_cyclotomic_iff (by decide : 0 < 12) _).2
  rw [show (12 : ℕ).properDivisors = {1, 2, 3, 4, 6} by decide +kernel]
  norm_num [Finset.prod_insert, cyclo_at_1, cyclo_at_2, cyclo_at_3, cyclo_at_4, cyclo_at_6] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_at_14 :
    Polynomial.cyclotomic 14 ℤ = Polynomial.X ^ 6 - Polynomial.X ^ 5 + Polynomial.X ^ 4 - Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.X + 1 := by
  symm
  apply (Polynomial.eq_cyclotomic_iff (by decide : 0 < 14) _).2
  rw [show (14 : ℕ).properDivisors = {1, 2, 7} by decide +kernel]
  norm_num [Finset.prod_insert, cyclo_at_1, cyclo_at_2, cyclo_at_7] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_at_17 :
    Polynomial.cyclotomic 17 ℤ = Polynomial.X ^ 16 + Polynomial.X ^ 15 + Polynomial.X ^ 14 + Polynomial.X ^ 13 + Polynomial.X ^ 12 + Polynomial.X ^ 11 + Polynomial.X ^ 10 + Polynomial.X ^ 9 + Polynomial.X ^ 8 + Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 := by
  symm
  apply (Polynomial.eq_cyclotomic_iff (by decide : 0 < 17) _).2
  rw [show (17 : ℕ).properDivisors = {1} by decide +kernel]
  norm_num [Finset.prod_insert, cyclo_at_1] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_at_19 :
    Polynomial.cyclotomic 19 ℤ = Polynomial.X ^ 18 + Polynomial.X ^ 17 + Polynomial.X ^ 16 + Polynomial.X ^ 15 + Polynomial.X ^ 14 + Polynomial.X ^ 13 + Polynomial.X ^ 12 + Polynomial.X ^ 11 + Polynomial.X ^ 10 + Polynomial.X ^ 9 + Polynomial.X ^ 8 + Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 := by
  symm
  apply (Polynomial.eq_cyclotomic_iff (by decide : 0 < 19) _).2
  rw [show (19 : ℕ).properDivisors = {1} by decide +kernel]
  norm_num [Finset.prod_insert, cyclo_at_1] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_at_21 :
    Polynomial.cyclotomic 21 ℤ = Polynomial.X ^ 12 - Polynomial.X ^ 11 + Polynomial.X ^ 9 - Polynomial.X ^ 8 + Polynomial.X ^ 6 - Polynomial.X ^ 4 + Polynomial.X ^ 3 - Polynomial.X + 1 := by
  symm
  apply (Polynomial.eq_cyclotomic_iff (by decide : 0 < 21) _).2
  rw [show (21 : ℕ).properDivisors = {1, 3, 7} by decide +kernel]
  norm_num [Finset.prod_insert, cyclo_at_1, cyclo_at_3, cyclo_at_7] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_at_34 :
    Polynomial.cyclotomic 34 ℤ = Polynomial.X ^ 16 - Polynomial.X ^ 15 + Polynomial.X ^ 14 - Polynomial.X ^ 13 + Polynomial.X ^ 12 - Polynomial.X ^ 11 + Polynomial.X ^ 10 - Polynomial.X ^ 9 + Polynomial.X ^ 8 - Polynomial.X ^ 7 + Polynomial.X ^ 6 - Polynomial.X ^ 5 + Polynomial.X ^ 4 - Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.X + 1 := by
  symm
  apply (Polynomial.eq_cyclotomic_iff (by decide : 0 < 34) _).2
  rw [show (34 : ℕ).properDivisors = {1, 2, 17} by decide +kernel]
  norm_num [Finset.prod_insert, cyclo_at_1, cyclo_at_2, cyclo_at_17] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_at_51 :
    Polynomial.cyclotomic 51 ℤ = Polynomial.X ^ 32 - Polynomial.X ^ 31 + Polynomial.X ^ 29 - Polynomial.X ^ 28 + Polynomial.X ^ 26 - Polynomial.X ^ 25 + Polynomial.X ^ 23 - Polynomial.X ^ 22 + Polynomial.X ^ 20 - Polynomial.X ^ 19 + Polynomial.X ^ 17 - Polynomial.X ^ 16 + Polynomial.X ^ 15 - Polynomial.X ^ 13 + Polynomial.X ^ 12 - Polynomial.X ^ 10 + Polynomial.X ^ 9 - Polynomial.X ^ 7 + Polynomial.X ^ 6 - Polynomial.X ^ 4 + Polynomial.X ^ 3 - Polynomial.X + 1 := by
  symm
  apply (Polynomial.eq_cyclotomic_iff (by decide : 0 < 51) _).2
  rw [show (51 : ℕ).properDivisors = {1, 3, 17} by decide +kernel]
  norm_num [Finset.prod_insert, cyclo_at_1, cyclo_at_3, cyclo_at_17] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_at_68 :
    Polynomial.cyclotomic 68 ℤ = Polynomial.X ^ 32 - Polynomial.X ^ 30 + Polynomial.X ^ 28 - Polynomial.X ^ 26 + Polynomial.X ^ 24 - Polynomial.X ^ 22 + Polynomial.X ^ 20 - Polynomial.X ^ 18 + Polynomial.X ^ 16 - Polynomial.X ^ 14 + Polynomial.X ^ 12 - Polynomial.X ^ 10 + Polynomial.X ^ 8 - Polynomial.X ^ 6 + Polynomial.X ^ 4 - Polynomial.X ^ 2 + 1 := by
  symm
  apply (Polynomial.eq_cyclotomic_iff (by decide : 0 < 68) _).2
  rw [show (68 : ℕ).properDivisors = {1, 2, 4, 17, 34} by decide +kernel]
  norm_num [Finset.prod_insert, cyclo_at_1, cyclo_at_2, cyclo_at_4, cyclo_at_17, cyclo_at_34] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_at_102 :
    Polynomial.cyclotomic 102 ℤ = Polynomial.X ^ 32 + Polynomial.X ^ 31 - Polynomial.X ^ 29 - Polynomial.X ^ 28 + Polynomial.X ^ 26 + Polynomial.X ^ 25 - Polynomial.X ^ 23 - Polynomial.X ^ 22 + Polynomial.X ^ 20 + Polynomial.X ^ 19 - Polynomial.X ^ 17 - Polynomial.X ^ 16 - Polynomial.X ^ 15 + Polynomial.X ^ 13 + Polynomial.X ^ 12 - Polynomial.X ^ 10 - Polynomial.X ^ 9 + Polynomial.X ^ 7 + Polynomial.X ^ 6 - Polynomial.X ^ 4 - Polynomial.X ^ 3 + Polynomial.X + 1 := by
  symm
  apply (Polynomial.eq_cyclotomic_iff (by decide : 0 < 102) _).2
  rw [show (102 : ℕ).properDivisors = {1, 2, 3, 6, 17, 34, 51} by decide +kernel]
  norm_num [Finset.prod_insert, cyclo_at_1, cyclo_at_2, cyclo_at_3, cyclo_at_6, cyclo_at_17, cyclo_at_34, cyclo_at_51] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_at_204 :
    Polynomial.cyclotomic 204 ℤ = Polynomial.X ^ 64 + Polynomial.X ^ 62 - Polynomial.X ^ 58 - Polynomial.X ^ 56 + Polynomial.X ^ 52 + Polynomial.X ^ 50 - Polynomial.X ^ 46 - Polynomial.X ^ 44 + Polynomial.X ^ 40 + Polynomial.X ^ 38 - Polynomial.X ^ 34 - Polynomial.X ^ 32 - Polynomial.X ^ 30 + Polynomial.X ^ 26 + Polynomial.X ^ 24 - Polynomial.X ^ 20 - Polynomial.X ^ 18 + Polynomial.X ^ 14 + Polynomial.X ^ 12 - Polynomial.X ^ 8 - Polynomial.X ^ 6 + Polynomial.X ^ 2 + 1 := by
  symm
  apply (Polynomial.eq_cyclotomic_iff (by decide : 0 < 204) _).2
  rw [show (204 : ℕ).properDivisors = {1, 2, 3, 4, 6, 12, 17, 34, 51, 68, 102} by decide +kernel]
  norm_num [Finset.prod_insert, cyclo_at_1, cyclo_at_2, cyclo_at_3, cyclo_at_4, cyclo_at_6, cyclo_at_12, cyclo_at_17, cyclo_at_34, cyclo_at_51, cyclo_at_68, cyclo_at_102] <;> ring

private def boundedCyclotomicWitness (n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (n : ℤ)).natAbs.Prime

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_1 : boundedCyclotomicWitness 1 := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 2 ℤ).eval (1 : ℤ) = 2 := by
    norm_num [cyclo_at_2, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 2
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_2 : boundedCyclotomicWitness 2 := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 2 ℤ).eval (2 : ℤ) = 3 := by
    norm_num [cyclo_at_2, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 3
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_3 : boundedCyclotomicWitness 3 := by
  refine ⟨1, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 1 ℤ).eval (3 : ℤ) = 2 := by
    norm_num [cyclo_at_1, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 2
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_4 : boundedCyclotomicWitness 4 := by
  refine ⟨1, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 1 ℤ).eval (4 : ℤ) = 3 := by
    norm_num [cyclo_at_1, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 3
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_5 : boundedCyclotomicWitness 5 := by
  refine ⟨3, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 3 ℤ).eval (5 : ℤ) = 31 := by
    norm_num [cyclo_at_3, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 31
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_6 : boundedCyclotomicWitness 6 := by
  refine ⟨1, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 1 ℤ).eval (6 : ℤ) = 5 := by
    norm_num [cyclo_at_1, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 5
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_7 : boundedCyclotomicWitness 7 := by
  refine ⟨5, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 5 ℤ).eval (7 : ℤ) = 2801 := by
    norm_num [cyclo_at_5, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 2801
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_8 : boundedCyclotomicWitness 8 := by
  refine ⟨1, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 1 ℤ).eval (8 : ℤ) = 7 := by
    norm_num [cyclo_at_1, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 7
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_9 : boundedCyclotomicWitness 9 := by
  refine ⟨6, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 6 ℤ).eval (9 : ℤ) = 73 := by
    norm_num [cyclo_at_6, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 73
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_10 : boundedCyclotomicWitness 10 := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 2 ℤ).eval (10 : ℤ) = 11 := by
    norm_num [cyclo_at_2, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 11
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_11 : boundedCyclotomicWitness 11 := by
  refine ⟨9, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 9 ℤ).eval (11 : ℤ) = 1772893 := by
    norm_num [cyclo_at_9, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 1772893
  exact prime_1772893

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_12 : boundedCyclotomicWitness 12 := by
  refine ⟨1, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 1 ℤ).eval (12 : ℤ) = 11 := by
    norm_num [cyclo_at_1, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 11
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_13 : boundedCyclotomicWitness 13 := by
  refine ⟨5, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 5 ℤ).eval (13 : ℤ) = 30941 := by
    norm_num [cyclo_at_5, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 30941
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_14 : boundedCyclotomicWitness 14 := by
  refine ⟨1, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 1 ℤ).eval (14 : ℤ) = 13 := by
    norm_num [cyclo_at_1, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 13
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_15 : boundedCyclotomicWitness 15 := by
  refine ⟨3, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 3 ℤ).eval (15 : ℤ) = 241 := by
    norm_num [cyclo_at_3, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 241
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_16 : boundedCyclotomicWitness 16 := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 2 ℤ).eval (16 : ℤ) = 17 := by
    norm_num [cyclo_at_2, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 17
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_17 : boundedCyclotomicWitness 17 := by
  refine ⟨3, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 3 ℤ).eval (17 : ℤ) = 307 := by
    norm_num [cyclo_at_3, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 307
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_18 : boundedCyclotomicWitness 18 := by
  refine ⟨1, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 1 ℤ).eval (18 : ℤ) = 17 := by
    norm_num [cyclo_at_1, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 17
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_19 : boundedCyclotomicWitness 19 := by
  refine ⟨19, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 19 ℤ).eval (19 : ℤ) = 109912203092239643840221 := by
    norm_num [cyclo_at_19, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 109912203092239643840221
  exact prime_109912203092239643840221

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_20 : boundedCyclotomicWitness 20 := by
  refine ⟨1, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 1 ℤ).eval (20 : ℤ) = 19 := by
    norm_num [cyclo_at_1, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 19
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_21 : boundedCyclotomicWitness 21 := by
  refine ⟨3, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 3 ℤ).eval (21 : ℤ) = 463 := by
    norm_num [cyclo_at_3, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 463
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_22 : boundedCyclotomicWitness 22 := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 2 ℤ).eval (22 : ℤ) = 23 := by
    norm_num [cyclo_at_2, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 23
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_23 : boundedCyclotomicWitness 23 := by
  refine ⟨5, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 5 ℤ).eval (23 : ℤ) = 292561 := by
    norm_num [cyclo_at_5, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 292561
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_24 : boundedCyclotomicWitness 24 := by
  refine ⟨1, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 1 ℤ).eval (24 : ℤ) = 23 := by
    norm_num [cyclo_at_1, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 23
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_25 : boundedCyclotomicWitness 25 := by
  refine ⟨6, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 6 ℤ).eval (25 : ℤ) = 601 := by
    norm_num [cyclo_at_6, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 601
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_26 : boundedCyclotomicWitness 26 := by
  refine ⟨4, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 4 ℤ).eval (26 : ℤ) = 677 := by
    norm_num [cyclo_at_4, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 677
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_27 : boundedCyclotomicWitness 27 := by
  refine ⟨3, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 3 ℤ).eval (27 : ℤ) = 757 := by
    norm_num [cyclo_at_3, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 757
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_28 : boundedCyclotomicWitness 28 := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 2 ℤ).eval (28 : ℤ) = 29 := by
    norm_num [cyclo_at_2, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 29
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_29 : boundedCyclotomicWitness 29 := by
  refine ⟨5, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 5 ℤ).eval (29 : ℤ) = 732541 := by
    norm_num [cyclo_at_5, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 732541
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_30 : boundedCyclotomicWitness 30 := by
  refine ⟨1, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 1 ℤ).eval (30 : ℤ) = 29 := by
    norm_num [cyclo_at_1, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 29
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_31 : boundedCyclotomicWitness 31 := by
  refine ⟨7, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 7 ℤ).eval (31 : ℤ) = 917087137 := by
    norm_num [cyclo_at_7, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 917087137
  exact prime_917087137

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_32 : boundedCyclotomicWitness 32 := by
  refine ⟨1, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 1 ℤ).eval (32 : ℤ) = 31 := by
    norm_num [cyclo_at_1, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 31
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_33 : boundedCyclotomicWitness 33 := by
  refine ⟨3, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 3 ℤ).eval (33 : ℤ) = 1123 := by
    norm_num [cyclo_at_3, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 1123
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_34 : boundedCyclotomicWitness 34 := by
  refine ⟨6, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 6 ℤ).eval (34 : ℤ) = 1123 := by
    norm_num [cyclo_at_6, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 1123
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_35 : boundedCyclotomicWitness 35 := by
  refine ⟨21, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 21 ℤ).eval (35 : ℤ) = 3282747916283682841 := by
    norm_num [cyclo_at_21, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 3282747916283682841
  exact prime_3282747916283682841

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_36 : boundedCyclotomicWitness 36 := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 2 ℤ).eval (36 : ℤ) = 37 := by
    norm_num [cyclo_at_2, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 37
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_37 : boundedCyclotomicWitness 37 := by
  refine ⟨10, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 10 ℤ).eval (37 : ℤ) = 1824841 := by
    norm_num [cyclo_at_10, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 1824841
  exact prime_1824841

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_38 : boundedCyclotomicWitness 38 := by
  refine ⟨1, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 1 ℤ).eval (38 : ℤ) = 37 := by
    norm_num [cyclo_at_1, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 37
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_39 : boundedCyclotomicWitness 39 := by
  refine ⟨6, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 6 ℤ).eval (39 : ℤ) = 1483 := by
    norm_num [cyclo_at_6, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 1483
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_40 : boundedCyclotomicWitness 40 := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 2 ℤ).eval (40 : ℤ) = 41 := by
    norm_num [cyclo_at_2, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 41
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_41 : boundedCyclotomicWitness 41 := by
  refine ⟨3, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 3 ℤ).eval (41 : ℤ) = 1723 := by
    norm_num [cyclo_at_3, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 1723
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_42 : boundedCyclotomicWitness 42 := by
  refine ⟨1, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 1 ℤ).eval (42 : ℤ) = 41 := by
    norm_num [cyclo_at_1, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 41
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_43 : boundedCyclotomicWitness 43 := by
  refine ⟨5, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 5 ℤ).eval (43 : ℤ) = 3500201 := by
    norm_num [cyclo_at_5, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 3500201
  exact prime_3500201

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_44 : boundedCyclotomicWitness 44 := by
  refine ⟨1, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 1 ℤ).eval (44 : ℤ) = 43 := by
    norm_num [cyclo_at_1, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 43
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_45 : boundedCyclotomicWitness 45 := by
  refine ⟨19, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 19 ℤ).eval (45 : ℤ) = 585578449280908796570517800071 := by
    norm_num [cyclo_at_19, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 585578449280908796570517800071
  exact prime_585578449280908796570517800071

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_46 : boundedCyclotomicWitness 46 := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 2 ℤ).eval (46 : ℤ) = 47 := by
    norm_num [cyclo_at_2, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 47
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_47 : boundedCyclotomicWitness 47 := by
  refine ⟨10, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 10 ℤ).eval (47 : ℤ) = 4778021 := by
    norm_num [cyclo_at_10, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 4778021
  exact prime_4778021

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_48 : boundedCyclotomicWitness 48 := by
  refine ⟨1, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 1 ℤ).eval (48 : ℤ) = 47 := by
    norm_num [cyclo_at_1, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 47
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_49 : boundedCyclotomicWitness 49 := by
  refine ⟨14, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 14 ℤ).eval (49 : ℤ) = 13564461457 := by
    norm_num [cyclo_at_14, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 13564461457
  exact prime_13564461457

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_50 : boundedCyclotomicWitness 50 := by
  refine ⟨3, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 3 ℤ).eval (50 : ℤ) = 2551 := by
    norm_num [cyclo_at_3, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 2551
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_51 : boundedCyclotomicWitness 51 := by
  refine ⟨6, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 6 ℤ).eval (51 : ℤ) = 2551 := by
    norm_num [cyclo_at_6, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 2551
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_52 : boundedCyclotomicWitness 52 := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 2 ℤ).eval (52 : ℤ) = 53 := by
    norm_num [cyclo_at_2, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 53
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_53 : boundedCyclotomicWitness 53 := by
  refine ⟨11, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 11 ℤ).eval (53 : ℤ) = 178250690949465223 := by
    norm_num [cyclo_at_11, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 178250690949465223
  exact prime_178250690949465223

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_54 : boundedCyclotomicWitness 54 := by
  refine ⟨1, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 1 ℤ).eval (54 : ℤ) = 53 := by
    norm_num [cyclo_at_1, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 53
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_55 : boundedCyclotomicWitness 55 := by
  refine ⟨6, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 6 ℤ).eval (55 : ℤ) = 2971 := by
    norm_num [cyclo_at_6, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 2971
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_56 : boundedCyclotomicWitness 56 := by
  refine ⟨4, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 4 ℤ).eval (56 : ℤ) = 3137 := by
    norm_num [cyclo_at_4, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 3137
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_57 : boundedCyclotomicWitness 57 := by
  refine ⟨3, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 3 ℤ).eval (57 : ℤ) = 3307 := by
    norm_num [cyclo_at_3, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 3307
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_58 : boundedCyclotomicWitness 58 := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 2 ℤ).eval (58 : ℤ) = 59 := by
    norm_num [cyclo_at_2, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 59
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_59 : boundedCyclotomicWitness 59 := by
  refine ⟨3, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 3 ℤ).eval (59 : ℤ) = 3541 := by
    norm_num [cyclo_at_3, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 3541
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_60 : boundedCyclotomicWitness 60 := by
  refine ⟨1, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 1 ℤ).eval (60 : ℤ) = 59 := by
    norm_num [cyclo_at_1, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 59
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_61 : boundedCyclotomicWitness 61 := by
  refine ⟨7, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 7 ℤ).eval (61 : ℤ) = 52379047267 := by
    norm_num [cyclo_at_7, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 52379047267
  exact prime_52379047267

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_62 : boundedCyclotomicWitness 62 := by
  refine ⟨1, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 1 ℤ).eval (62 : ℤ) = 61 := by
    norm_num [cyclo_at_1, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 61
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_63 : boundedCyclotomicWitness 63 := by
  refine ⟨5, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 5 ℤ).eval (63 : ℤ) = 16007041 := by
    norm_num [cyclo_at_5, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 16007041
  exact prime_16007041

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_64 : boundedCyclotomicWitness 64 := by
  refine ⟨204, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 204 ℤ).eval (64 : ℤ) = 39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 := by
    norm_num [cyclo_at_204, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721
  exact prime_39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_65 : boundedCyclotomicWitness 65 := by
  refine ⟨12, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 12 ℤ).eval (65 : ℤ) = 17846401 := by
    norm_num [cyclo_at_12, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 17846401
  exact prime_17846401

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_66 : boundedCyclotomicWitness 66 := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 2 ℤ).eval (66 : ℤ) = 67 := by
    norm_num [cyclo_at_2, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 67
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_67 : boundedCyclotomicWitness 67 := by
  refine ⟨6, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 6 ℤ).eval (67 : ℤ) = 4423 := by
    norm_num [cyclo_at_6, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 4423
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_68 : boundedCyclotomicWitness 68 := by
  refine ⟨1, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 1 ℤ).eval (68 : ℤ) = 67 := by
    norm_num [cyclo_at_1, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 67
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_69 : boundedCyclotomicWitness 69 := by
  refine ⟨3, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 3 ℤ).eval (69 : ℤ) = 4831 := by
    norm_num [cyclo_at_3, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 4831
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_70 : boundedCyclotomicWitness 70 := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 2 ℤ).eval (70 : ℤ) = 71 := by
    norm_num [cyclo_at_2, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 71
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_71 : boundedCyclotomicWitness 71 := by
  refine ⟨3, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 3 ℤ).eval (71 : ℤ) = 5113 := by
    norm_num [cyclo_at_3, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 5113
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_72 : boundedCyclotomicWitness 72 := by
  refine ⟨1, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 1 ℤ).eval (72 : ℤ) = 71 := by
    norm_num [cyclo_at_1, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 71
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_73 : boundedCyclotomicWitness 73 := by
  refine ⟨5, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 5 ℤ).eval (73 : ℤ) = 28792661 := by
    norm_num [cyclo_at_5, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 28792661
  exact prime_28792661

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_74 : boundedCyclotomicWitness 74 := by
  refine ⟨1, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 1 ℤ).eval (74 : ℤ) = 73 := by
    norm_num [cyclo_at_1, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 73
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_75 : boundedCyclotomicWitness 75 := by
  refine ⟨3, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 3 ℤ).eval (75 : ℤ) = 5701 := by
    norm_num [cyclo_at_3, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 5701
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_76 : boundedCyclotomicWitness 76 := by
  refine ⟨6, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 6 ℤ).eval (76 : ℤ) = 5701 := by
    norm_num [cyclo_at_6, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 5701
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_77 : boundedCyclotomicWitness 77 := by
  refine ⟨3, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 3 ℤ).eval (77 : ℤ) = 6007 := by
    norm_num [cyclo_at_3, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 6007
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_78 : boundedCyclotomicWitness 78 := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 2 ℤ).eval (78 : ℤ) = 79 := by
    norm_num [cyclo_at_2, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 79
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_79 : boundedCyclotomicWitness 79 := by
  refine ⟨5, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 5 ℤ).eval (79 : ℤ) = 39449441 := by
    norm_num [cyclo_at_5, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 39449441
  exact prime_39449441

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_80 : boundedCyclotomicWitness 80 := by
  refine ⟨1, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 1 ℤ).eval (80 : ℤ) = 79 := by
    norm_num [cyclo_at_1, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 79
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_81 : boundedCyclotomicWitness 81 := by
  refine ⟨6, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 6 ℤ).eval (81 : ℤ) = 6481 := by
    norm_num [cyclo_at_6, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 6481
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_82 : boundedCyclotomicWitness 82 := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 2 ℤ).eval (82 : ℤ) = 83 := by
    norm_num [cyclo_at_2, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 83
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_83 : boundedCyclotomicWitness 83 := by
  refine ⟨5, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 5 ℤ).eval (83 : ℤ) = 48037081 := by
    norm_num [cyclo_at_5, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 48037081
  exact prime_48037081

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_84 : boundedCyclotomicWitness 84 := by
  refine ⟨1, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 1 ℤ).eval (84 : ℤ) = 83 := by
    norm_num [cyclo_at_1, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 83
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_85 : boundedCyclotomicWitness 85 := by
  refine ⟨5, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 5 ℤ).eval (85 : ℤ) = 52822061 := by
    norm_num [cyclo_at_5, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 52822061
  exact prime_52822061

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_86 : boundedCyclotomicWitness 86 := by
  refine ⟨11, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 11 ℤ).eval (86 : ℤ) = 22390512687494871811 := by
    norm_num [cyclo_at_11, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 22390512687494871811
  exact prime_22390512687494871811

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_87 : boundedCyclotomicWitness 87 := by
  refine ⟨7, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 7 ℤ).eval (87 : ℤ) = 438668366137 := by
    norm_num [cyclo_at_7, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 438668366137
  exact prime_438668366137

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_88 : boundedCyclotomicWitness 88 := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 2 ℤ).eval (88 : ℤ) = 89 := by
    norm_num [cyclo_at_2, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 89
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_89 : boundedCyclotomicWitness 89 := by
  refine ⟨3, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 3 ℤ).eval (89 : ℤ) = 8011 := by
    norm_num [cyclo_at_3, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 8011
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_90 : boundedCyclotomicWitness 90 := by
  refine ⟨1, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 1 ℤ).eval (90 : ℤ) = 89 := by
    norm_num [cyclo_at_1, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 89
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_91 : boundedCyclotomicWitness 91 := by
  refine ⟨6, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 6 ℤ).eval (91 : ℤ) = 8191 := by
    norm_num [cyclo_at_6, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 8191
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_92 : boundedCyclotomicWitness 92 := by
  refine ⟨12, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 12 ℤ).eval (92 : ℤ) = 71630833 := by
    norm_num [cyclo_at_12, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 71630833
  exact prime_71630833

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_93 : boundedCyclotomicWitness 93 := by
  refine ⟨7, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 7 ℤ).eval (93 : ℤ) = 654022685443 := by
    norm_num [cyclo_at_7, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 654022685443
  exact prime_654022685443

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_94 : boundedCyclotomicWitness 94 := by
  refine ⟨4, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 4 ℤ).eval (94 : ℤ) = 8837 := by
    norm_num [cyclo_at_4, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 8837
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_95 : boundedCyclotomicWitness 95 := by
  refine ⟨7, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 7 ℤ).eval (95 : ℤ) = 742912017121 := by
    norm_num [cyclo_at_7, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 742912017121
  exact prime_742912017121

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_96 : boundedCyclotomicWitness 96 := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 2 ℤ).eval (96 : ℤ) = 97 := by
    norm_num [cyclo_at_2, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 97
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_97 : boundedCyclotomicWitness 97 := by
  refine ⟨17, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 17 ℤ).eval (97 : ℤ) = 62065212901958868055012327674641 := by
    norm_num [cyclo_at_17, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 62065212901958868055012327674641
  exact prime_62065212901958868055012327674641

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_98 : boundedCyclotomicWitness 98 := by
  refine ⟨1, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 1 ℤ).eval (98 : ℤ) = 97 := by
    norm_num [cyclo_at_1, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 97
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_99 : boundedCyclotomicWitness 99 := by
  refine ⟨3, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 3 ℤ).eval (99 : ℤ) = 9901 := by
    norm_num [cyclo_at_3, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 9901
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cyclo_witness_100 : boundedCyclotomicWitness 100 := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hval : (Polynomial.cyclotomic 2 ℤ).eval (100 : ℤ) = 101 := by
    norm_num [cyclo_at_2, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [hval]
  change Nat.Prime 101
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem OMA.solution : OMA.R_OeisA117545_conjecture_R1_H1_R1.H1 := by
  intro n hn hmax
  change boundedCyclotomicWitness n
  interval_cases n
  · exact cyclo_witness_1
  · exact cyclo_witness_2
  · exact cyclo_witness_3
  · exact cyclo_witness_4
  · exact cyclo_witness_5
  · exact cyclo_witness_6
  · exact cyclo_witness_7
  · exact cyclo_witness_8
  · exact cyclo_witness_9
  · exact cyclo_witness_10
  · exact cyclo_witness_11
  · exact cyclo_witness_12
  · exact cyclo_witness_13
  · exact cyclo_witness_14
  · exact cyclo_witness_15
  · exact cyclo_witness_16
  · exact cyclo_witness_17
  · exact cyclo_witness_18
  · exact cyclo_witness_19
  · exact cyclo_witness_20
  · exact cyclo_witness_21
  · exact cyclo_witness_22
  · exact cyclo_witness_23
  · exact cyclo_witness_24
  · exact cyclo_witness_25
  · exact cyclo_witness_26
  · exact cyclo_witness_27
  · exact cyclo_witness_28
  · exact cyclo_witness_29
  · exact cyclo_witness_30
  · exact cyclo_witness_31
  · exact cyclo_witness_32
  · exact cyclo_witness_33
  · exact cyclo_witness_34
  · exact cyclo_witness_35
  · exact cyclo_witness_36
  · exact cyclo_witness_37
  · exact cyclo_witness_38
  · exact cyclo_witness_39
  · exact cyclo_witness_40
  · exact cyclo_witness_41
  · exact cyclo_witness_42
  · exact cyclo_witness_43
  · exact cyclo_witness_44
  · exact cyclo_witness_45
  · exact cyclo_witness_46
  · exact cyclo_witness_47
  · exact cyclo_witness_48
  · exact cyclo_witness_49
  · exact cyclo_witness_50
  · exact cyclo_witness_51
  · exact cyclo_witness_52
  · exact cyclo_witness_53
  · exact cyclo_witness_54
  · exact cyclo_witness_55
  · exact cyclo_witness_56
  · exact cyclo_witness_57
  · exact cyclo_witness_58
  · exact cyclo_witness_59
  · exact cyclo_witness_60
  · exact cyclo_witness_61
  · exact cyclo_witness_62
  · exact cyclo_witness_63
  · exact cyclo_witness_64
  · exact cyclo_witness_65
  · exact cyclo_witness_66
  · exact cyclo_witness_67
  · exact cyclo_witness_68
  · exact cyclo_witness_69
  · exact cyclo_witness_70
  · exact cyclo_witness_71
  · exact cyclo_witness_72
  · exact cyclo_witness_73
  · exact cyclo_witness_74
  · exact cyclo_witness_75
  · exact cyclo_witness_76
  · exact cyclo_witness_77
  · exact cyclo_witness_78
  · exact cyclo_witness_79
  · exact cyclo_witness_80
  · exact cyclo_witness_81
  · exact cyclo_witness_82
  · exact cyclo_witness_83
  · exact cyclo_witness_84
  · exact cyclo_witness_85
  · exact cyclo_witness_86
  · exact cyclo_witness_87
  · exact cyclo_witness_88
  · exact cyclo_witness_89
  · exact cyclo_witness_90
  · exact cyclo_witness_91
  · exact cyclo_witness_92
  · exact cyclo_witness_93
  · exact cyclo_witness_94
  · exact cyclo_witness_95
  · exact cyclo_witness_96
  · exact cyclo_witness_97
  · exact cyclo_witness_98
  · exact cyclo_witness_99
  · exact cyclo_witness_100
