import OMAStatements.S_opg_generalized_path_connectedness_in_proximity_spaces

open OMA.S_opg_generalized_path_connectedness_in_proximity_spaces in
theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_generalized_path_connectedness_in_proximity_spaces.main) := by
  intro h
  -- A non-symmetric funcoid on `Bool`: `X` is related to `Y` iff `false ∈ X` and `true ∈ Y`.
  let μ : Funcoid Bool Bool :=
    { rel := fun X Y => false ∈ X ∧ true ∈ Y
      empty_left := by simp
      empty_right := by simp
      union_left := by intro I J Y; simp [or_and_right]
      union_right := by intro X I J; simp [and_or_left] }
  have hconn : ConnectedRegarding μ Set.univ := by
    rintro X Y ⟨x, hx⟩ ⟨y, hy⟩ _ hI
    cases x <;> cases y <;> first
    | exact Or.inl ⟨hx, hy⟩
    | exact Or.inr ⟨hy, hx⟩
    | exact False.elim ((Set.eq_empty_iff_forall_notMem.1 hI) _ ⟨hx, hy⟩)
  -- Going from `true` to `false` would need `{true}` related to `{false}`.
  obtain ⟨P, lt, -, -, haP, hbP, ha, -, hrel⟩ := (h Bool μ Set.univ).1 hconn true trivial false trivial
  have hlt : lt true false := ha false hbP (by decide)
  have hPU : ({true} : Set Bool) ∪ {false} = P := by
    apply Set.ext; intro x; cases x <;> simp [haP, hbP]
  have := hrel {true} {false} (Set.singleton_nonempty _) (Set.singleton_nonempty _) hPU
    (by apply Set.ext; intro x; cases x <;> simp) (by simp [hlt])
  simp [μ] at this
