import OMAStatements.S_mo_236445

namespace OMA.P_mo_236445

open OMA.S_mo_236445 Filter

theorem solution : type_of% @OMA.S_mo_236445.main := by
  intro m G A _ _ Gi _ Ki g a gi hg ha hlimG hlimA
  have hker : g.ker ≤ a.ker := by
    intro w hw
    rw [MonoidHom.mem_ker] at hw ⊢
    have h1 : ∀ᶠ i in atTop, gi i w = 1 := (hlimG w).mono fun _ h => h.mpr hw
    have h2 : ∀ᶠ i in atTop, gi i w ∈ Ki i := h1.mono fun i hi => hi ▸ (Ki i).one_mem
    have h3 : ∀ᶠ i in atTop, a w = 1 := (hlimA w).and h2 |>.mono fun _ ⟨hA, hK⟩ => hA.mp hK
    exact h3.exists.choose_spec
  let qφ : FreeGroup (Fin m) ⧸ g.ker →* A := QuotientGroup.lift g.ker a hker
  let eqv : FreeGroup (Fin m) ⧸ g.ker ≃* G := QuotientGroup.quotientKerEquivOfSurjective g hg
  let φ : G →* A := qφ.comp eqv.symm.toMonoidHom
  have hcomp : φ.comp g = a := by
    apply MonoidHom.ext
    intro w
    change qφ (eqv.symm (g w)) = a w
    have hgw : eqv (QuotientGroup.mk w) = g w := rfl
    rw [← hgw, eqv.symm_apply_apply]
    rfl
  refine ⟨φ, ?_, hcomp, ?_⟩
  · intro y
    obtain ⟨w, rfl⟩ := ha y
    exact ⟨g w, by rw [← MonoidHom.comp_apply, hcomp]⟩
  · intro w
    rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, hcomp]
    constructor
    · intro haw
      exact (hlimA w).mono fun _ h => h.mpr haw
    · intro hK
      have h3 : ∀ᶠ i in atTop, a w = 1 := (hlimA w).and hK |>.mono fun _ ⟨hA, hKi⟩ => hA.mp hKi
      exact h3.exists.choose_spec

end OMA.P_mo_236445

theorem OMA.solution : type_of% @OMA.S_mo_236445.main :=
  OMA.P_mo_236445.solution
