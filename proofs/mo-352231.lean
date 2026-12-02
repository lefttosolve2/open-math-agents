import OMAStatements.S_mo_352231

open TopologicalSpace
open scoped Cardinal
open OMA.S_mo_352231

def OMA352231.toSig {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    Σ P : Opens Y → Opens X, ∀ x, profileFiber P x :=
  ⟨fun U => ⟨f ⁻¹' U, U.isOpen.preimage f.continuous⟩, fun x => ⟨f x, fun _ => Iff.rfl⟩⟩

theorem OMA352231.toSig_bij {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] :
    Function.Bijective (OMA352231.toSig (X := X) (Y := Y)) := by
  constructor
  · intro f g hfg
    ext x
    have h2 := (Sigma.mk.inj_iff.mp hfg).2
    have h1 := (Sigma.mk.inj_iff.mp hfg).1
    have := congr_arg_heq (fun s => (s.2 x).1) hfg
    simpa [OMA352231.toSig] using this
  · rintro ⟨P, ys⟩
    have hcont : Continuous fun x => (ys x).1 := by
      rw [continuous_def]
      intro U hU
      have : (fun x => (ys x).1) ⁻¹' U = (P ⟨U, hU⟩ : Set X) := by
        ext x
        exact (ys x).2 ⟨U, hU⟩
      rw [this]
      exact (P _).isOpen
    refine ⟨⟨fun x => (ys x).1, hcont⟩, ?_⟩
    have hP : (fun U : Opens Y => (⟨(fun x => (ys x).1) ⁻¹' U, U.isOpen.preimage hcont⟩ : Opens X)) = P := by
      funext U
      ext x
      exact (ys x).2 U
    refine Sigma.ext hP ?_
    apply Function.hfunext rfl
    intro x x' hx
    cases hx
    have key : ∀ (Q R : Opens Y → Opens X) (h : Q = R) (a : profileFiber Q x)
        (b : profileFiber R x), a.1 = b.1 → HEq a b := by
      intro Q R h a b hab
      subst h
      exact heq_of_eq (Subtype.ext hab)
    exact key _ _ hP _ _ rfl

theorem OMA.solution : type_of% @OMA.S_mo_352231.main := by
  intro X Y _ _
  rw [Cardinal.mk_congr (Equiv.ofBijective _ OMA352231.toSig_bij), Cardinal.mk_sigma]
  congr 1
  funext P
  rw [Cardinal.mk_pi]
