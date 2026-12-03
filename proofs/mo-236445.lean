import OMAStatements.S_mo_236445

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_236445.main := by
  intro m G A _ _ Gi _ Ki g a gi hg ha h1 h2
  have hker : g.ker ≤ a.ker := by
    intro w hw
    rw [MonoidHom.mem_ker] at hw ⊢
    obtain ⟨i, hi1, hi2⟩ := ((h1 w).and (h2 w)).exists
    have hgi : gi i w = 1 := hi1.mpr hw
    have hmem : gi i w ∈ Ki i := by
      rw [hgi]
      exact (Ki i).one_mem
    exact hi2.mp hmem
  let e : FreeGroup (Fin m) ⧸ g.ker ≃* G :=
    QuotientGroup.quotientKerEquivOfSurjective g hg
  let ψ : FreeGroup (Fin m) ⧸ g.ker →* A :=
    QuotientGroup.lift g.ker a hker
  let φ : G →* A := ψ.comp e.symm.toMonoidHom
  have hcomp : φ.comp g = a := by
    apply MonoidHom.ext
    intro w
    change ψ (e.symm (g w)) = a w
    have hgw : e (QuotientGroup.mk w) = g w := rfl
    rw [← hgw, e.symm_apply_apply]
    rfl
  refine ⟨φ, ?_, hcomp, ?_⟩
  · intro y
    obtain ⟨w, rfl⟩ := ha y
    refine ⟨g w, ?_⟩
    simpa [MonoidHom.comp_apply] using congrArg (fun f : FreeGroup (Fin m) →* A => f w) hcomp
  · intro w
    rw [MonoidHom.mem_ker]
    have hfw : φ (g w) = a w :=
      congrArg (fun f : FreeGroup (Fin m) →* A => f w) hcomp
    rw [hfw]
    constructor
    · intro haw
      exact (h2 w).mono fun i hi => hi.mpr haw
    · intro hmem
      obtain ⟨i, hmi, hi2⟩ := (hmem.and (h2 w)).exists
      exact hi2.mp hmi
