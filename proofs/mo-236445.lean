import OMAStatements.S_mo_236445
open OMA.S_mo_236445
open Filter
namespace OMAAux_S_mo_236445
open Filter
theorem main_aux :
    ∀ (m : ℕ) (G A : Type) [Group G] [Group A]
      (Gi : ℕ → Type) [∀ i, Group (Gi i)] (Ki : ∀ i, Subgroup (Gi i))
      (g : FreeGroup (Fin m) →* G) (a : FreeGroup (Fin m) →* A)
      (gi : ∀ i, FreeGroup (Fin m) →* Gi i),
      Function.Surjective g → Function.Surjective a →
      (∀ w, ∀ᶠ i in atTop, gi i w = 1 ↔ g w = 1) →
      (∀ w, ∀ᶠ i in atTop, gi i w ∈ Ki i ↔ a w = 1) →
      ∃ φ : G →* A, Function.Surjective φ ∧ φ.comp g = a ∧
        ∀ w, g w ∈ φ.ker ↔ ∀ᶠ i in atTop, gi i w ∈ Ki i  := by
  intro m G A _ _ Gi _ Ki g a gi hg ha h1 h2
  have key : ∀ w, a w = 1 ↔ ∀ᶠ i in atTop, gi i w ∈ Ki i := by
    intro w
    constructor
    · intro h
      exact (h2 w).mono fun i hi => hi.mpr h
    · intro h
      obtain ⟨i, hi, hi'⟩ := (h.and (h2 w)).exists
      exact hi'.mp hi
  have hker : g.ker ≤ a.ker := by
    intro w hw
    rw [MonoidHom.mem_ker] at hw ⊢
    rw [key]
    filter_upwards [h1 w] with i hi
    rw [hi.mpr hw]
    exact one_mem _
  set φ := g.liftOfSurjective hg ⟨a, hker⟩ with hφ
  have hcomp : φ.comp g = a := g.liftOfRightInverse_comp _ _ ⟨a, hker⟩
  have happ : ∀ w, φ (g w) = a w := fun w => DFunLike.congr_fun hcomp w
  refine ⟨φ, ?_, hcomp, fun w => ?_⟩
  · intro y
    obtain ⟨w, hw⟩ := ha y
    exact ⟨g w, (happ w).trans hw⟩
  · rw [MonoidHom.mem_ker, happ]
    exact key w
end OMAAux_S_mo_236445

theorem OMA.solution : type_of% @OMA.S_mo_236445.main := by exact @OMAAux_S_mo_236445.main_aux
