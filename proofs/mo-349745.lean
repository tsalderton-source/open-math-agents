import OMAStatements.S_mo_349745
open OMA.S_mo_349745
open CategoryTheory
universe u
namespace OMAAux_S_mo_349745
open CategoryTheory
variable {V : Type u} [Quiver.{u} V]
theorem main_aux : ∀ (r : HomRel (Paths V)),
  (∃ (C : Type u) (_ : Category.{u} C) (i : V ⥤q C), Presents r i) ∧
  ∀ {C D : Type u} [Category.{u} C] [Category.{u} D] (i : V ⥤q C) (j : V ⥤q D), Presents r i → Presents r j → ∃ (F : C ⥤ D) (G : D ⥤ C), i ⋙q F.toPrefunctor = j ∧ j ⋙q G.toPrefunctor = i ∧ F ⋙ G = 𝟭 C ∧ G ⋙ F = 𝟭 D  := by
  intro r
  have hlift : ∀ {D : Type u} [Category.{u} D] (F : Paths V ⥤ D),
      Paths.lift (Paths.of V ⋙q F.toPrefunctor) = F :=
    fun F => (Paths.lift_unique _ F rfl).symm
  constructor
  · refine ⟨CategoryTheory.Quotient r, inferInstance,
      Paths.of V ⋙q (CategoryTheory.Quotient.functor r).toPrefunctor, ?_, ?_⟩
    · intro x y a b hab
      rw [hlift]
      exact CategoryTheory.Quotient.sound r hab
    · intro D _ p hp
      refine ⟨CategoryTheory.Quotient.lift r (Paths.lift p) (fun x y a b h => hp x y a b h), ?_, ?_⟩
      · change Paths.of V ⋙q (CategoryTheory.Quotient.functor r ⋙ CategoryTheory.Quotient.lift r
          (Paths.lift p) (fun x y a b h => hp x y a b h)).toPrefunctor = p
        rw [CategoryTheory.Quotient.lift_spec, Paths.lift_spec]
      · intro F hF
        apply CategoryTheory.Quotient.lift_unique
        exact Paths.lift_unique p _ hF
  · intro C D _ _ i j hi hj
    obtain ⟨F, hF, -⟩ := hi.2 D j hj.1
    obtain ⟨G, hG, -⟩ := hj.2 C i hi.1
    refine ⟨F, G, hF, hG, ?_, ?_⟩
    · refine (hi.2 C i hi.1).unique ?_ rfl
      change (i ⋙q F.toPrefunctor) ⋙q G.toPrefunctor = i
      rw [hF, hG]
    · refine (hj.2 D j hj.1).unique ?_ rfl
      change (j ⋙q G.toPrefunctor) ⋙q F.toPrefunctor = j
      rw [hG, hF]
end OMAAux_S_mo_349745

theorem OMA.solution : type_of% @OMA.S_mo_349745.main := by exact @OMAAux_S_mo_349745.main_aux
