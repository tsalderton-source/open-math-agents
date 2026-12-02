import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H1.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H1.R2
-- Credit: @tsalderton-source
-- H1 := ∀ n p i : ℕ, i < p → i ≤ n → n % p = i → p ∣ n - i

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2.H1 := by
  show ∀ n p i : ℕ, i < p → i ≤ n → n % p = i → p ∣ n - i
  intro n p i _ _ h
  subst h
  exact Nat.dvd_sub_mod n

