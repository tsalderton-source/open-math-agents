import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R2.H2.R3.H3: hypothesis H3 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R2.H2.R3
-- Credit: @tsalderton-source
-- H3 := ∀ n p i : ℕ, i < p → i ≤ n → n % p = i → p ∣ n - i

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3.H3 := by
  show ∀ n p i : ℕ, i < p → i ≤ n → n % p = i → p ∣ n - i
  intro n p i _ _ h
  subst h
  exact Nat.dvd_sub_mod n

