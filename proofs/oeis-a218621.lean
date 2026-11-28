import OMAStatements.S_oeis_a218621

/-!
For n = 81, the divisor 9 minimises the expression even among all divisors,
so it also minimises it among the admissible divisors. The conjecture would
then require 9 to be prime. The finite minimum is checked by the kernel.
-/

open OMA.S_oeis_a218621 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a218621.main) := by
  intro h
  have hm : ∀ e ∈ (81 : ℕ).divisors, val 81 9 ≤ val 81 e := by decide
  have ha : IsA 81 9 :=
    ⟨⟨by decide, ⟨13, by norm_num [val]⟩⟩,
      fun e he => hm e (Nat.mem_divisors.mpr ⟨he.1, by decide⟩)⟩
  have hp := ((h 81 9 (by decide) ha).2.1 (by norm_num)).1.2.2
  norm_num at hp
