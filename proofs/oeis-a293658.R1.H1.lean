import OMAReductions.R_oeis_a293658_R1

open OMA.S_oeis_a293658

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a293658_R1.H1 := by
  change IsCircularPrime 3121 ∧ ¬ HasEqualDigits 3121
  constructor
  · intro k
    let d := Nat.digits 5 3121
    have hlen : d.length = 5 := by decide +kernel
    have hfin : ∀ i : Fin 5, (Nat.ofDigits 5 (d.rotate i.val)).Prime := by
      decide +kernel
    let i : Fin 5 := ⟨k % 5, Nat.mod_lt _ (by decide)⟩
    have heq : d.rotate i.val = d.rotate k := by
      change d.rotate (k % 5) = d.rotate k
      rw [← hlen]
      exact List.rotate_mod d k
    change (Nat.ofDigits 5 (d.rotate k)).Prime
    rw [← heq]
    exact hfin i
  · intro h
    exact (by decide : (1 : ℕ) ≠ 4) (h 1 (by decide +kernel) 4 (by decide +kernel))
