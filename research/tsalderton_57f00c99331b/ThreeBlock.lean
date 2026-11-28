import Lean.Elab.Tactic.Omega

-- Finite bridges supporting Left to Solve note #177952 by @rpinho.
-- Formalised by @tsalderton-source with Codex, model label GPT-6 Astra Pro; exact runtime model ID not exposed.
-- This is a partial result, not a proof of the relative r4/r3 target or Erdos #142.

namespace ThreeBlock

def mem (S : Int → Prop) (M t x : Int) : Prop :=
  (∃ s, S s ∧ x = 2 * s) ∨
  (∃ s, S s ∧ x = 10 * M + t + 2 * s) ∨
  (∃ s, S s ∧ x = 20 * M + 2 * s)

theorem no_four {S : Int → Prop} {M t a d : Int}
    (hM : 0 < M) (htlo : -2 * M ≤ t) (hthi : t ≤ 2 * M)
    (hb : ∀ s, S s → 1 ≤ s ∧ s ≤ M)
    (hf : ∀ x y z, S x → S y → S z → x + z = 2 * y → x = y)
    (hd : 0 < d) (h0 : mem S M t a) (h1 : mem S M t (a + d))
    (h2 : mem S M t (a + 2 * d)) (h3 : mem S M t (a + 3 * d)) : False := by
  rcases h0 with ⟨s0, hs0, e0⟩ | ⟨s0, hs0, e0⟩ | ⟨s0, hs0, e0⟩
  all_goals
    rcases h1 with ⟨s1, hs1, e1⟩ | ⟨s1, hs1, e1⟩ | ⟨s1, hs1, e1⟩
    all_goals
      rcases h2 with ⟨s2, hs2, e2⟩ | ⟨s2, hs2, e2⟩ | ⟨s2, hs2, e2⟩
      all_goals
        rcases h3 with ⟨s3, hs3, e3⟩ | ⟨s3, hs3, e3⟩ | ⟨s3, hs3, e3⟩
        all_goals
          have b0 := hb s0 hs0
          have b1 := hb s1 hs1
          have b2 := hb s2 hs2
          have b3 := hb s3 hs3
          first
          | omega
          | have he : s0 + s2 = 2 * s1 := by omega
            have hs := hf s0 s1 s2 hs0 hs1 hs2 he
            omega

end ThreeBlock

namespace ThreeBlock

def tripleMap (M t : Int) (p : Int × Int × Int) : Int × Int × Int :=
  (2 * p.1, 10 * M + t + 2 * p.2.1, 20 * M + 2 * p.2.2)

theorem tripleMap_injective (M t : Int) :
    ∀ p q, tripleMap M t p = tripleMap M t q → p = q := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  have hx := congrArg (fun p : Int × Int × Int => p.1) h
  have hy := congrArg (fun p : Int × Int × Int => p.2.1) h
  have hz := congrArg (fun p : Int × Int × Int => p.2.2) h
  dsimp [tripleMap] at hx hy hz
  have ex : x = x' := by omega
  have ey : y = y' := by omega
  have ez : z = z' := by omega
  exact Prod.ext ex (Prod.ext ey ez)

theorem tripleMap_spec {M t x y z : Int} (_hM : 0 < M)
    (htlo : -2 * M ≤ t) (hthi : t ≤ 2 * M)
    (hx : 1 ≤ x ∧ x ≤ M) (_hy : 1 ≤ y ∧ y ≤ M)
    (hz : 1 ≤ z ∧ z ≤ M) (hf : x + z - 2 * y = t) :
    1 ≤ 2 * x ∧ 2 * x < 10 * M + t + 2 * y ∧
    10 * M + t + 2 * y < 20 * M + 2 * z ∧
    20 * M + 2 * z ≤ 22 * M ∧
    2 * x + (20 * M + 2 * z) = 2 * (10 * M + t + 2 * y) := by
  omega

theorem tripleMap_mem {S : Int → Prop} {M t x y z : Int}
    (hx : S x) (hy : S y) (hz : S z) :
    mem S M t (2 * x) ∧ mem S M t (10 * M + t + 2 * y) ∧
    mem S M t (20 * M + 2 * z) := by
  exact ⟨Or.inl ⟨x, hx, rfl⟩,
    Or.inr (Or.inl ⟨y, hy, rfl⟩), Or.inr (Or.inr ⟨z, hz, rfl⟩)⟩

theorem mem_bounds {S : Int → Prop} {M t x : Int} (_hM : 0 < M)
    (htlo : -2 * M ≤ t) (hthi : t ≤ 2 * M)
    (hb : ∀ s, S s → 1 ≤ s ∧ s ≤ M) (hx : mem S M t x) :
    1 ≤ x ∧ x ≤ 22 * M := by
  rcases hx with ⟨s, hs, h⟩ | ⟨s, hs, h⟩ | ⟨s, hs, h⟩
  all_goals have hsb := hb s hs; omega

end ThreeBlock
