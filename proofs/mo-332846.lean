import OMAStatements.S_mo_332846

open CategoryTheory Limits ZeroObject Category MorphismProperty IsGrothendieckAbelian
open OMA.S_mo_332846

namespace ProEtResolution

noncomputable section

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A single functorial embedding, to be iterated on successive cokernels. -/
structure Step (C : Type u) [Category.{v} C] [Abelian C] where
  J : C ⥤ C
  e : 𝟭 C ⟶ J
  mono : ∀ X, Mono (e.app X)
  inj : ∀ X, Injective (J.obj X)

def start (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C] :
    Step C := by
  let A : C ⥤ Arrow C :=
    { obj := fun X => CategoryTheory.Arrow.mk (0 : X ⟶ 0)
      map := fun f => CategoryTheory.Arrow.homMk f (𝟙 _) (by simp)
      map_id := by intro X; ext <;> simp
      map_comp := by intros; ext <;> simp }
  let D := functorialFactorizationData (monomorphisms C) (monomorphisms C).rlp
  exact
    { J := A ⋙ D.Z
      e := { app := fun X => D.i.app (A.obj X)
             naturality := fun _ _ f => D.i.naturality (A.map f) }
      mono := fun X => inferInstanceAs (Mono (monoMapFactorizationDataRlp (0 : X ⟶ 0)).i)
      inj := fun X => inferInstanceAs (Injective (monoMapFactorizationDataRlp (0 : X ⟶ 0)).Z) }

namespace Step

variable (s : Step C)

def K : C ⥤ C where
  obj X := cokernel (s.e.app X)
  map f := cokernel.map _ _ f (s.J.map f) (s.e.naturality f).symm
  map_id X := by ext; simp
  map_comp f g := by ext; simp

def T : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | n + 1 => T n ⋙ s.K

def d (X : C) (n : ℕ) :
    s.J.obj ((s.T n).obj X) ⟶ s.J.obj ((s.T (n + 1)).obj X) :=
  cokernel.π (s.e.app ((s.T n).obj X)) ≫ s.e.app ((s.T (n + 1)).obj X)

def complex (X : C) : CochainComplex C ℕ :=
  CochainComplex.of (fun n => s.J.obj ((s.T n).obj X)) (s.d X)
    (by intro n; unfold d; erw [Category.assoc, cokernel.condition_assoc, zero_comp, comp_zero])

lemma differential (X : C) (n : ℕ) :
    (s.complex X).d n (n + 1) = s.d X n := by simp [complex]

lemma exactStep (X : C) (n : ℕ) :
    (ShortComplex.mk (s.e.app ((s.T n).obj X)) (s.d X n) (by unfold d; erw [cokernel.condition_assoc, zero_comp])).Exact := by
  let f := s.e.app ((s.T n).obj X)
  let a : ShortComplex.mk f (cokernel.π f) (by simp) ⟶
      ShortComplex.mk f (s.d X n) (by unfold f d; erw [cokernel.condition_assoc, zero_comp]) :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := s.e.app ((s.T (n + 1)).obj X)
      comm₂₃ := by simp [d, f] }
  have : Mono a.τ₃ := s.mono _
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono a).mp (ShortComplex.exact_cokernel f)

lemma positive (X : C) (n : ℕ) : (s.complex X).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
  let a : (s.complex X).sc' n (n + 1) (n + 1 + 1) ⟶
      ShortComplex.mk (s.e.app ((s.T (n + 1)).obj X)) (s.d X (n + 1)) (by unfold d; erw [cokernel.condition_assoc, zero_comp]) :=
    { τ₁ := cokernel.π (s.e.app ((s.T n).obj X))
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by erw [comp_id]; exact (s.differential X n).symm
      comm₂₃ := by erw [id_comp, comp_id]; exact (s.differential X (n + 1)).symm }
  have : Epi a.τ₁ := inferInstanceAs (Epi (cokernel.π (s.e.app ((s.T n).obj X))))
  have : IsIso a.τ₂ := inferInstanceAs (IsIso (𝟙 (s.J.obj ((s.T (n + 1)).obj X))))
  have : Mono a.τ₃ := inferInstanceAs (Mono (𝟙 (s.J.obj ((s.T (n + 1 + 1)).obj X))))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono a).mpr (s.exactStep X (n + 1))

def res (X : C) : InjectiveResolution X where
  cocomplex := s.complex X
  injective n := s.inj _
  ι := (CochainComplex.fromSingle₀Equiv _ _).symm ⟨s.e.app X, by
    rw [s.differential X 0]
    unfold d; erw [cokernel.condition_assoc, zero_comp]⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
          ⟨s.exactStep X 0, s.mono _⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by
            simp only [Iso.refl_hom]
            erw [id_comp, comp_id]
            exact (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero
              (C := s.complex X) (X := X) (s.e.app X) (by
                rw [s.differential X 0]
                unfold d
                erw [cokernel.condition_assoc, zero_comp])).symm)
          (by simp only [Iso.refl_hom]; erw [id_comp, comp_id]; exact (s.differential X 0).symm)
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · exact s.positive X n
      · apply CochainComplex.exactAt_succ_single_obj⟩

def lift {X Y : C} (f : X ⟶ Y) : (s.res X).cocomplex ⟶ (s.res Y).cocomplex :=
  CochainComplex.ofHom (fun n => s.J.map ((s.T n).map f)) (by
    intro n
    change _ ≫ (s.complex Y).d n (n + 1) = (s.complex X).d n (n + 1) ≫ _
    rw [differential, differential]
    unfold d
    erw [Category.assoc, ← s.e.naturality]
    simp [T, K]
    erw [cokernel.π_desc_assoc, Category.assoc]
    rfl)

theorem canonical : Canonical s.res := by
  refine ⟨fun {_ _} f => s.lift f, ?_, ?_, ?_, ?_⟩
  · intro X
    ext n
    change s.J.map ((s.T n).map (𝟙 X)) = 𝟙 _
    simp
  · intro X Y Z f g
    ext n
    change s.J.map ((s.T n).map (f ≫ g)) =
      s.J.map ((s.T n).map f) ≫ s.J.map ((s.T n).map g)
    simp
  · intro X Y f
    ext
    simp [res, lift, T]
    erw [CochainComplex.fromSingle₀Equiv_symm_apply_f_zero,
      CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
    exact (s.e.naturality f).symm
  · intro X Y f I
    refine ⟨InjectiveResolution.desc f I (s.res X),
      InjectiveResolution.desc_commutes f I (s.res X), ?_⟩
    intro b hb
    exact ⟨InjectiveResolution.descHomotopy f _ b
      (InjectiveResolution.desc_commutes f I (s.res X)) hb⟩

end Step
end
end ProEtResolution

theorem OMA.solution : type_of% @OMA.S_mo_332846.main := by
  intro X
  let s := ProEtResolution.start (Coeff X)
  refine ⟨s.res, s.canonical, ?_⟩
  intro ℓ h n
  exact ⟨⟨(s.res (integral X ℓ)).extAddEquivCohomologyClass⟩,
    ⟨(s.res (rational X ℓ)).extAddEquivCohomologyClass⟩⟩
