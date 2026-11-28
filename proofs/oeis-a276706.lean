import OMAStatements.S_oeis_a276706

/-!
The record indices begin 1, 2, 4, 5, 6. A uniform application of
Nat.nth_count certifies the four terms needed at n = 5, where the
conjectured recurrence would give 6 = 5 + 4 - 2 = 7.
-/

open OMA.S_oeis_a276706 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a276706.main) := by
  intro h
  have e (n m : ℕ) (hm : IsRecord m := by decide)
      (hc : Nat.count IsRecord m = n - 1 := by decide) : a n = m := by
    simpa only [a, ← hc] using Nat.nth_count hm
  have hb := h.1 5 (by decide)
  norm_num [e 5 6, e 4 5, e 3 4, e 2 2] at hb
