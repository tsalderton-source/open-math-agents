import FormalConjectures.OpenQuantumProblems.«23»

open OpenQuantumProblem23

theorem OMA.solution : type_of% @OpenQuantumProblem23.hasSICPOVM_two := by
  refine ⟨qubitSICFamily, qubitSICFamily_normalized, ?_⟩
  intro i j hij
  have ha : tetraA ^ 2 = (1 / 3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hb : tetraB ^ 2 = (2 / 3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hr2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have fourth (x : ℝ) : x ^ 4 = (x ^ 2) ^ 2 := pow_mul x 2 2
  have hw2 : ω ^ 2 = star ω := by
    apply Complex.ext <;>
      norm_num [ω, pow_two, Complex.mul_re, Complex.mul_im] <;>
      nlinarith [hr2]
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp only [overlapSq, qubitSICFamily, vec2, Fin.sum_univ_two, hw2];
  all_goals simp [Complex.normSq_apply, ω, sicOverlapSq] <;>
    ring_nf <;> norm_num [fourth, ha, hb, hr2]

