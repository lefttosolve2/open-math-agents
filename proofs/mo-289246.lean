import OMAStatements.S_mo_289246

-- Problem: What are the analogs of a Levi/Parabolic/Borel/Bruhat over the field with 1 element?
-- Upstream: formal-conjectures statements/mo-289246.lean:0 (declaration OMA.S_mo_289246.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_289246

private lemma flagGroup_preserves {X : Type*} {k : ℕ} {label : X → Fin k}
    {w : Equiv.Perm X} (hw : w ∈ flagGroup label) (x : X) : label (w x) = label x :=
  le_antisymm ((hw (label x) x).mpr le_rfl) ((hw (label (w x)) x).mp le_rfl)

theorem OMA.solution : type_of% @OMA.S_mo_289246.main := by
  constructor
  · intro k _ d _
    let ι := Equiv.Perm.sigmaCongrRightHom (fun i : Fin k => Fin (d i))
    constructor
    · intro f g hfg
      funext i
      ext a
      have h := Equiv.congr_fun hfg ⟨i, a⟩
      simp only [Equiv.Perm.sigmaCongrRightHom, MonoidHom.coe_mk, OneHom.coe_mk,
        Equiv.sigmaCongrRight_apply] at h
      have heq := (Sigma.mk.inj_iff.mp h).2
      exact congrArg Fin.val (eq_of_heq heq)
    · ext w
      constructor
      · rintro ⟨f, rfl⟩ j ⟨i, a⟩
        simp [Equiv.Perm.sigmaCongrRightHom]
      · intro hw
        have h1 : ∀ x : (Σ i : Fin k, Fin (d i)), (w x).1 = x.1 :=
          flagGroup_preserves hw
        have h1s : ∀ x : (Σ i : Fin k, Fin (d i)), (w.symm x).1 = x.1 := by
          intro x
          have := h1 (w.symm x)
          simpa using this.symm
        let toF : ∀ i : Fin k, Fin (d i) → Fin (d i) := fun i a =>
          cast (congrArg (fun t => Fin (d t)) (h1 ⟨i, a⟩)) (w ⟨i, a⟩).2
        let invF : ∀ i : Fin k, Fin (d i) → Fin (d i) := fun i a =>
          cast (congrArg (fun t => Fin (d t)) (h1s ⟨i, a⟩)) (w.symm ⟨i, a⟩).2
        have hto : ∀ i a, (⟨i, toF i a⟩ : Σ j, Fin (d j)) = w ⟨i, a⟩ := fun i a =>
          Sigma.ext (h1 ⟨i, a⟩).symm (cast_heq _ _)
        have hinv : ∀ i a, (⟨i, invF i a⟩ : Σ j, Fin (d j)) = w.symm ⟨i, a⟩ := fun i a =>
          Sigma.ext (h1s ⟨i, a⟩).symm (cast_heq _ _)
        let f : ∀ i : Fin k, Equiv.Perm (Fin (d i)) := fun i =>
          { toFun := toF i
            invFun := invF i
            left_inv := fun a => by
              have h : (⟨i, invF i (toF i a)⟩ : Σ j, Fin (d j)) = ⟨i, a⟩ := by
                rw [hinv, hto, Equiv.symm_apply_apply]
              exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
            right_inv := fun a => by
              have h : (⟨i, toF i (invF i a)⟩ : Σ j, Fin (d j)) = ⟨i, a⟩ := by
                rw [hto, hinv, Equiv.apply_symm_apply]
              exact eq_of_heq (Sigma.mk.inj_iff.mp h).2 }
        refine ⟨f, ?_⟩
        exact Equiv.ext (fun ⟨i, a⟩ => hto i a)
  · intro n _
    have hborel : borel n = ⊥ := by
      rw [eq_bot_iff]
      intro w hw
      rw [Subgroup.mem_bot]
      ext x
      exact congrArg Fin.val (flagGroup_preserves hw x)
    have hcell : ∀ w, cell n w = {w} := by
      intro w
      ext g
      simp [cell, hborel]
    refine ⟨hborel, hcell, ?_⟩
    ext g
    simp [hcell]
