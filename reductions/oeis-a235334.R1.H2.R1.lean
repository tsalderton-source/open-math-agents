import OMAReductions.R_oeis_a235334_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complementary factors for A235334

Credit: @tsalderton-source. This refines @loopstudioapp's step H2 from #92351.

Put B = 2u²+1, L = 2u²-1. If de=B, both d+Le and e+Ld must be
squares. Their sum is 2u²(d+e). For w the full power of three in u, both
square roots are divisible by w, hence e=d modulo w². Equal factors are
impossible by the 2-adic valuation. Writing u=wv and e=d+jw² gives
d²-1 = w²(2v²-dj). Thus w² divides d-1 or d+1, and w² ≤ d+1 ≤ 2v².
This eliminates every case with w² > 2v², including all positive powers
of three. When 3 does not divide u, using d=3 gives the simultaneous
quartic and quadratic in H1. Neither remaining hypothesis is assumed true
by the candidate-classification theorem.
-/

namespace OMA.R_oeis_a235334_R1_H2_R1

/-- The two factor pairs obtained from 3 and (2u²+1)/3 force simultaneous squares. -/
def H1 : Prop := ∀ u x y : ℕ, 1 < u → ¬ 3 ∣ u →
    3*x^2 = 4*u^4+8 → 3*y^2+8 = 20*u^2 → False

/-- With u = 3^k v and 3 ∤ v, only complementary factors separated by a
multiple of 3^(2k) remain. For each v the smaller factor is bounded. -/
def H2 : Prop := ∀ k v d e : ℕ, 0 < k → 0 < v → ¬ 3 ∣ v →
    let u := 3^k*v
    1 < d → d < e → d*e = 2*u^2+1 → d < 2*v^2 →
    (3^k)^2 ≤ d+1 → ((3^k)^2 ∣ d-1 ∨ (3^k)^2 ∣ d+1) → (3^k)^2 ∣ e-d →
    (∀ a b : ℕ, 0 < a → 0 < b → a*b = (2*u^2-1)*(2*u^2+1) → IsSquare (a+b)) →
    (2*u^2-1).Prime → False

theorem descent (k x y : ℕ) (h : (3^k)^2 ∣ x^2+y^2) : 3^k ∣ x ∧ 3^k ∣ y := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    have ht : 3 ∣ x^2+y^2 := dvd_trans (by rw [pow_succ]; exact ⟨(3^k)^2*3, by ring⟩) h
    have hr := Nat.mod_eq_zero_of_dvd ht
    rw [Nat.add_mod, Nat.pow_mod x, Nat.pow_mod y] at hr
    have hx : x%3=0 := by
      have h1 := Nat.mod_lt x (by decide : 0<3)
      have h2 := Nat.mod_lt y (by decide : 0<3)
      interval_cases x%3 <;> interval_cases y%3 <;> norm_num at *
    have hy : y%3=0 := by
      rw [hx] at hr
      have h2 := Nat.mod_lt y (by decide : 0<3)
      interval_cases y%3 <;> norm_num at *
    obtain ⟨X,rfl⟩ := Nat.dvd_of_mod_eq_zero hx
    obtain ⟨Y,rfl⟩ := Nat.dvd_of_mod_eq_zero hy
    rw [show (3^(k+1))^2 = 9*(3^k)^2 by ring,
      show (3*X)^2+(3*Y)^2=9*(X^2+Y^2) by ring] at h
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := ih X Y (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<9) h)
    exact ⟨⟨a, by rw [ha]; ring⟩,⟨b, by rw [hb]; ring⟩⟩

theorem no_equal (u d x : ℕ) (hu : 0<u) (hd : d*d=2*u^2+1)
    (h : x^2=2*u^2*d) : False := by
  have hd0 : d≠0 := by rintro rfl; simp at hd
  have hodd : ¬ 2 ∣ d := by
    rintro ⟨t,rfl⟩
    have : 2*(2*t*t)=2*u^2+1 := by nlinarith
    omega
  have hf := congrArg (fun t : ℕ => t.factorization 2) h
  rw [Nat.factorization_pow, Nat.factorization_mul (by positivity) hd0,
    Nat.factorization_mul (by decide) (by positivity), Nat.factorization_pow] at hf
  simp [Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hodd] at hf
  omega

set_option maxHeartbeats 2000000 in
theorem candidates (u : ℕ) (hu : 1 ≤ u)
    (hall : ∀ a b : ℕ, 0<a → 0<b → a*b=(2*u^2-1)*(2*u^2+1) → IsSquare (a+b))
    (hp : (2*u^2-1).Prime) (np : ¬ (2*u^2+1).Prime) :
    (¬ 3 ∣ u ∧ 1<u ∧ ∃ x y : ℕ, 3*x^2=4*u^4+8 ∧ 3*y^2+8=20*u^2) ∨
    ∃ k v d e : ℕ, 0<k ∧ 0<v ∧ ¬ 3 ∣ v ∧ u=3^k*v ∧
      1<d ∧ d<e ∧ d*e=2*u^2+1 ∧ d<2*v^2 ∧
      (3^k)^2≤d+1 ∧ ((3^k)^2 ∣ d-1 ∨ (3^k)^2 ∣ d+1) ∧ (3^k)^2 ∣ e-d := by
  let L := 2*u^2-1
  let B := 2*u^2+1
  have hL : L+1 = 2*u^2 := by dsimp [L]; have := Nat.pow_pos hu (n:=2); omega
  have hpos : 0<L := by have := Nat.pow_pos hu (n:=2); omega
  have hB : 2 ≤ B := by dsimp [B]; have := Nat.pow_pos hu (n:=2); omega
  have splitpair (d e : ℕ) (hd : 0<d) (he : 0<e) (hde : d*e=B) :
      ∃ x y : ℕ, x^2=d+L*e ∧ y^2=e+L*d := by
    obtain ⟨x,hx⟩ := hall d (L*e) hd (Nat.mul_pos hpos he) (by
      change d*(L*e)=L*B; rw [←hde]; ring)
    obtain ⟨y,hy⟩ := hall e (L*d) he (Nat.mul_pos hpos hd) (by
      change e*(L*d)=L*B; rw [←hde]; ring)
    exact ⟨x,y,by simpa [pow_two] using hx.symm, by simpa [pow_two] using hy.symm⟩
  by_cases h3 : 3 ∣ u
  · right
    obtain ⟨k,v,hv3,huv⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : u≠0) 3 (by decide)
    let w := 3^k
    change u=w*v at huv
    have hw : 0<w := pow_pos (by decide) _
    have hv : 0<v := by
      by_contra! hn
      have hz : v=0 := by omega
      rw [hz, Nat.mul_zero] at huv
      omega
    have hk : 0<k := by
      by_contra! hn
      have : k=0 := by omega
      simp [w,this] at huv
      exact hv3 (huv ▸ h3)
    let d := B.minFac
    obtain ⟨e,heq⟩ := Nat.minFac_dvd B
    change B=d*e at heq
    have hd : 1<d := (Nat.minFac_prime (by omega : B≠1)).one_lt
    have hle : d≤e := by
      have hsq := Nat.minFac_sq_le_self (by omega : 0<B) np
      change d^2 ≤ B at hsq
      by_contra! hn
      nlinarith [Nat.mul_le_mul_left d (show e+1≤d by omega)]
    obtain ⟨x,y,hx,hy⟩ := splitpair d e (by omega) (by omega) heq.symm
    have hlt : d<e := by
      by_contra! hn
      have he : e=d := by omega
      apply no_equal u d x hu
      · simpa [he, B] using heq.symm
      · rw [hx,he]; nlinarith [congrArg (fun t => t*d) hL]
    have hsum : x^2+y^2 = 2*u^2*(d+e) := by
      rw [hx,hy,←hL]; ring
    have hdiv : w^2 ∣ x^2+y^2 := ⟨2*v^2*(d+e), by rw [hsum,huv]; ring⟩
    obtain ⟨⟨a,ha⟩,_⟩ := descent k x y hdiv
    change x=w*a at ha
    have hgap : e-d = 2*u^2*e-x^2 := by
      have he' := congrArg (fun t => t*e) hL
      nlinarith [Nat.sub_add_cancel hle, Nat.sub_add_cancel
        (show x^2≤2*u^2*e by nlinarith)]
    have hg : w^2 ∣ e-d := by
      rw [hgap,huv,ha]
      exact Nat.dvd_sub ⟨2*v^2*e,by ring⟩ ⟨a^2,by ring⟩
    obtain ⟨j,hj⟩ := (show w^2 ∣ e-d from hg)
    have hjp : 0<j := by
      by_contra! hn
      have hz : j=0 := by omega
      rw [hz,Nat.mul_zero] at hj
      omega
    have hE : e = d+w^2*j := by omega
    have bal : d^2 + w^2*(d*j) = w^2*(2*v^2)+1 := by
      have z := heq.symm
      change d*e=2*u^2+1 at z
      rw [huv,hE] at z
      nlinarith only [z]
    have hdv : d<2*v^2 := by
      by_contra! hn
      have hjge : 2*v^2 ≤ d*j := le_trans hn (Nat.le_mul_of_pos_right _ hjp)
      have hmul := Nat.mul_le_mul_left (w^2) hjge
      have hdd : 1<d^2 := by nlinarith only [hd, Nat.mul_self_le_mul_self (show 2≤d by omega)]
      omega
    have hdprod : w^2 ∣ (d-1)*(d+1) := by
      have eq : (d-1)*(d+1) = w^2*(2*v^2)-w^2*(d*j) := by
        have hd' := Nat.sub_add_cancel (show 1≤d by omega)
        have fac : (d-1)*(d+1)+1=d^2 := by
          nlinarith only [hd',congrArg (fun t => t*d) hd']
        omega
      rw [eq]; exact Nat.dvd_sub (dvd_mul_right ..) (dvd_mul_right ..)
    have sign : w^2 ∣ d-1 ∨ w^2 ∣ d+1 := by
      by_cases hminus : 3 ∣ d-1
      · have hp3 : ¬ 3 ∣ d+1 := by omega
        have hc := Nat.prime_three.coprime_iff_not_dvd.mpr hp3
        exact Or.inl (((hc.pow_left k).pow_left 2).dvd_of_dvd_mul_right hdprod)
      · have hc := Nat.prime_three.coprime_iff_not_dvd.mpr hminus
        exact Or.inr (((hc.pow_left k).pow_left 2).dvd_of_dvd_mul_left hdprod)
    have hdw : w^2 ≤ d+1 := by
      rcases sign with h | h
      · have := Nat.le_of_dvd (show 0<d-1 by omega) h
        omega
      · exact Nat.le_of_dvd (by omega) h
    exact ⟨k,v,d,e,hk,hv,hv3,huv,hd,hlt,heq.symm,hdv,hdw,sign,hg⟩
  · have hb3 : 3 ∣ B := by
      have h := Nat.mod_lt u (by decide : 0<3)
      have hn : u%3≠0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
      apply Nat.dvd_of_mod_eq_zero
      change (2*u^2+1)%3=0
      rw [Nat.add_mod,Nat.mul_mod, Nat.pow_mod u]
      interval_cases u%3 <;> norm_num at *
    obtain ⟨e,he⟩ := hb3
    obtain ⟨x,y,hx,hy⟩ := splitpair 3 e (by decide) (by omega) he.symm
    have he' : 3*e=2*u^2+1 := he.symm
    have hu' : 1<u := by
      by_contra! h
      have : u=1 := by omega
      exact Nat.not_prime_one (by simpa [this] using hp)
    refine Or.inl ⟨h3,hu',x,y,?_,?_⟩
    ·
      nlinarith only [congrArg (fun t => t*(3*e)) hL, congrArg (fun t => (2*u^2)*t) he', he',hx]
    · nlinarith only [he',hy,hL]

/-- The H2 conclusion holds for every u with (3^k)^2 > 2v², where u=3^k v
and v is coprime to three. In particular, v=1 works for every k>0. -/
theorem large_power_of_three (k v : ℕ) (hk : 0<k) (hv : 0<v) (hv3 : ¬ 3 ∣ v)
    (hsize : 2*v^2 < (3^k)^2) :
    let u := 3^k*v
    (∀ a b : ℕ, 0<a → 0<b → a*b=(2*u^2-1)*(2*u^2+1) → IsSquare (a+b)) →
    (2*u^2-1).Prime → (2*u^2+1).Prime := by
  dsimp only
  intro hall hp
  by_contra np
  have h3 : 3 ∣ 3^k*v :=
    dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : k≠0)) _
  rcases candidates (3^k*v) (Nat.mul_pos (pow_pos (by decide) _) hv) hall hp np with
    h | ⟨j,z,d,e,hj,hz,hz3,eqn,hd,he,hprod,hbd,hs,_⟩
  · exact h.1 h3
  · have ord (i a : ℕ) (ha : 0<a) (ha3 : ¬3 ∣ a) :
        (3^i*a).factorization 3 = i := by
      rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_pow]
      simp [Nat.prime_three.factorization_self, Nat.factorization_eq_zero_of_not_dvd ha3]
    have hij := congrArg (fun m : ℕ => m.factorization 3) eqn
    change (3^k*v).factorization 3 = (3^j*z).factorization 3 at hij
    rw [ord k v hv hv3,ord j z hz hz3] at hij
    subst j
    have hvz := Nat.eq_of_mul_eq_mul_left (show 0<3^k by positivity) eqn
    subst z
    omega

theorem main : H1 → H2 → OMA.R_oeis_a235334_R1.H2 := by
  intro hs hl u hu hall hp
  by_contra np
  rcases candidates u hu hall hp np with ⟨h3,hbig,x,y,hx,hy⟩ |
    ⟨k,v,d,e,hk,hv,hv3,rfl,hd,he,hprod,hbound,hsize,hsign,hgap⟩
  · exact hs u x y hbig h3 hx hy
  · exact hl k v d e hk hv hv3 hd he hprod hbound hsize hsign hgap hall hp

end OMA.R_oeis_a235334_R1_H2_R1
