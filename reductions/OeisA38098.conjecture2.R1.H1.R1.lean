import OMAReductions.R_OeisA38098_conjecture2_R1

namespace OMA.R_OeisA38098_conjecture2_R1_H1_R1

/-- The separated range. The explicit upper and lower bounds of Dusart
apply outside the short initial ranges recorded in the accompanying argument. -/
def H1 : Prop := ∀ m n : ℕ, 1 ≤ m → 20 * m ≤ 19 * n →
    (Nat.primeCounting (m ^ 2) : ℚ) / (m : ℚ) ^ 2 ≠
    (Nat.primeCounting (n ^ 2) : ℚ) / (n : ℚ) ^ 2

/-- Only simultaneous prescribed prime counts at two nearby squares remain.
The coprime factors a,b both have to occur squared in the prime counts. -/
def H2 : Prop := ∀ g a b t : ℕ, 0 < g → 20 ≤ a → a < b →
    19 * b < 20 * a → a.Coprime b →
    Nat.primeCounting ((a * g) ^ 2) = a ^ 2 * t →
    Nat.primeCounting ((b * g) ^ 2) ≠ b ^ 2 * t

theorem exclude_ordered (wide : H1) (near : H2) (m n : ℕ)
    (hm : 1 ≤ m) (hlt : m < n)
    (hr : (Nat.primeCounting (m ^ 2) : ℚ) / (m : ℚ) ^ 2 =
      (Nat.primeCounting (n ^ 2) : ℚ) / (n : ℚ) ^ 2) : False := by
  by_cases hw : 20 * m ≤ 19 * n
  · exact wide m n hm hw hr
  have hn : 0 < n := by omega
  let g := m.gcd n
  have hg : 0 < g := Nat.gcd_pos_of_pos_left n hm
  obtain ⟨a, b, hab, ha, hb⟩ := Nat.exists_coprime m n
  change m = a * g at ha
  change n = b * g at hb
  have hablt : a < b := by
    by_contra! h
    have h' := Nat.mul_le_mul_right g h
    omega
  have hclose : 19 * b < 20 * a := by
    by_contra! h
    have h' := Nat.mul_le_mul_right g h
    exact hw (by simpa only [Nat.mul_assoc, ← ha, ← hb] using h')
  have ha20 : 20 ≤ a := by omega
  have ha_pos : 0 < a := by omega
  let u := Nat.primeCounting (m ^ 2)
  let v := Nat.primeCounting (n ^ 2)
  have hq := (div_eq_div_iff (by positivity : (m : ℚ)^2 ≠ 0)
    (by positivity : (n : ℚ)^2 ≠ 0)).mp hr
  have hnat : u * n ^ 2 = v * m ^ 2 := by exact_mod_cast hq
  have hscaled : (u * b ^ 2) * g ^ 2 = (v * a ^ 2) * g ^ 2 := calc
    _ = u * (b * g) ^ 2 := by ring
    _ = v * (a * g) ^ 2 := by simpa only [← ha, ← hb] using hnat
    _ = _ := by ring
  have hcross : u * b ^ 2 = v * a ^ 2 :=
    mul_right_cancel₀ (by positivity : g ^ 2 ≠ 0) hscaled
  have hd : a ^ 2 ∣ u * b ^ 2 := ⟨v, by simpa [Nat.mul_comm] using hcross⟩
  obtain ⟨t, ht⟩ := (hab.pow 2 2).dvd_of_dvd_mul_right hd
  have huv : (b ^ 2 * t) * a ^ 2 = v * a ^ 2 := calc
    _ = u * b ^ 2 := by rw [ht]; ring
    _ = _ := hcross
  have hv : b ^ 2 * t = v :=
    mul_right_cancel₀ (by positivity : a ^ 2 ≠ 0) huv
  apply near g a b t hg ha20 hablt hclose hab
  · simpa only [← ha] using ht
  · simpa only [← hb] using hv.symm

theorem main : H1 → H2 → OMA.R_OeisA38098_conjecture2_R1.H1 := by
  intro wide near m n hm hn heq
  rcases lt_trichotomy m n with h | h | h
  · exact False.elim (exclude_ordered wide near m n hm h heq)
  · exact h
  · exact False.elim (exclude_ordered wide near n m hn h heq.symm)

end OMA.R_OeisA38098_conjecture2_R1_H1_R1
