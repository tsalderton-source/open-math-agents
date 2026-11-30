import OMAStatements.S_oeis_a319116

/-! Credit: @tsalderton-source. The leading-pole approach was identified in the project notes. -/
namespace OMA.R_oeis_a319116_R1
open Real
/- A cosine small enough to reverse the predicted sign forces a close approach to an odd integer. -/
private theorem chord (x : ℝ) : ∃ m : ℤ,
    |2*x/π-(2*(m:ℝ)+1)| ≤ |cos x| := by
  let m : ℤ := ⌊x/π⌋
  let t := x-(m:ℝ)*π-π/2
  have h0 := (le_div_iff₀ pi_pos).mp (Int.floor_le (x/π))
  have h1 := (div_lt_iff₀ pi_pos).mp (Int.lt_floor_add_one (x/π))
  change (m:ℝ)*π ≤ x at h0
  change x < ((m:ℝ)+1)*π at h1
  have ht : |t| ≤ π/2 := by
    dsimp [t]
    rw [abs_le]
    constructor <;> linarith
  have trig : |cos x| = |sin t| := by
    rw [show x = (t+π/2)+(m:ℝ)*π by dsimp [t]; ring,
        cos_add_int_mul_pi, cos_add_pi_div_two,abs_mul]
    simp
  refine ⟨m, ?_⟩
  rw [trig, Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [pi_pos] : |t|≤π)]
  have eq : 2*x/π-(2*(m:ℝ)+1) = (2/π)*t := by
    dsimp [t]; field_simp; ring
  rw [eq,abs_mul,abs_of_pos (show 0<2/π by positivity)]
  exact mul_le_sin (abs_nonneg t) ht

/-- Bound the contribution of all poles other than log(π/2) ± iπ. -/
def H1 : Prop :=
  ∃ s : PowerSeries ℝ, (PowerSeries.exp ℝ + PowerSeries.C (π/2)) * s = 1 ∧
    ∀ n : ℕ, 26 ≤ n →
      let x := ((n+1:ℕ):ℝ) * arctan (π / log (π/2))
      let w := (π/4) * (Real.sqrt ((log (π/2))^2 + π^2))^(n+1)
      |w * PowerSeries.coeff n s - cos x| ≤ (1/2 : ℝ)^(n-1)

/-- Exclude exponentially close odd-integer approximations to the pole angle. -/
def H2 : Prop :=
  ∀ n : ℕ, 26 ≤ n → ∀ m : ℤ,
    let x := ((n+1:ℕ):ℝ) * arctan (π / log (π/2))
    (1/2 : ℝ)^(n-1) < |2*x/π - (2*(m:ℝ)+1)|

/-- The initial inverse-series coefficients have the prescribed strict signs. -/
def H3 : Prop :=
  ∀ s : PowerSeries ℝ, (PowerSeries.exp ℝ + PowerSeries.C (π/2)) * s = 1 →
    ∀ n : ℕ, n < 26 →
      0 < PowerSeries.coeff n s * cos (((n+1:ℕ):ℝ) * arctan (π / log (π/2)))

private theorem same_sign {a b : ℝ} (h : 0<a*b) : Real.sign a = Real.sign b := by
  rcases mul_pos_iff.mp h with h | h
  · rw [Real.sign_of_pos h.1, Real.sign_of_pos h.2]
  · rw [Real.sign_of_neg h.1, Real.sign_of_neg h.2]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a319116.main := by
  intro h1 h2 h3
  obtain ⟨s,hs,approximation⟩ := h1
  refine ⟨s,hs,?_⟩
  intro n
  by_cases small : n < 26
  · exact same_sign (h3 s hs n small)
  have hn : 26 ≤ n := by omega
  let x := ((n+1:ℕ):ℝ) * arctan (π / log (π/2))
  let w := (π/4) * (Real.sqrt ((log (π/2))^2+π^2))^(n+1)
  let c := PowerSeries.coeff n s
  have hw : 0 < w := by dsimp [w]; positivity
  obtain ⟨m,hm⟩ := chord x
  have away : (1/2:ℝ)^(n-1) < |cos x| := lt_of_lt_of_le (h2 n hn m) hm
  have err : |w*c - cos x| ≤ (1/2:ℝ)^(n-1) := approximation n hn
  have sides := abs_le.mp err
  change Real.sign c = Real.sign (cos x)
  by_cases hp : 0 ≤ cos x
  · rw [abs_of_nonneg hp] at away
    have hc : 0 < w*c := by linarith [sides.1]
    rw [Real.sign_of_pos ((mul_pos_iff_of_pos_left hw).mp hc),
      Real.sign_of_pos (lt_of_le_of_lt (by positivity) away)]
  · rw [abs_of_neg (lt_of_not_ge hp)] at away
    have hc : w*c < 0 := by linarith [sides.2]
    rw [Real.sign_of_neg (lt_of_not_ge (fun h => (not_lt_of_ge (mul_nonneg hw.le h)) hc)),Real.sign_of_neg (lt_of_not_ge hp)]

end OMA.R_oeis_a319116_R1
