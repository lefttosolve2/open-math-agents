import OMAStatements.S_mo_418065
import Mathlib

open OMA.S_mo_418065

theorem OMA.finite_hom (G H : Type) [Group G] [Group.FG G] [Group H] [Finite H] :
    Finite (G →* H) := by
  obtain ⟨S, hS⟩ := (‹Group.FG G›).out
  apply Finite.of_injective (fun f : G →* H => fun s : (S : Set G) => f s)
  intro f g hfg
  apply MonoidHom.eq_of_eqOn_dense hS
  intro x hx
  exact congrFun hfg ⟨x, hx⟩

theorem OMA.solution : type_of% @OMA.S_mo_418065.main := by
  intro G _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold actionKernel
    exact le_antisymm le_top (le_iInf fun a => a.1.elim0)
  · intro n m h
    unfold actionKernel
    exact le_iInf fun a => iInf_le_of_le ⟨⟨a.1.val, lt_of_lt_of_le a.1.2 h⟩, a.2⟩ le_rfl
  · intro n
    have : ∀ k : Fin n, Finite (G →* Equiv.Perm (Fin k.val)) := fun k => OMA.finite_hom _ _
    constructor
    · exact Subgroup.normal_iInf_normal (fun a => a.2.normal_ker)
    · have : ∀ a : (k : Fin n) × (G →* Equiv.Perm (Fin k.val)), a.2.ker.FiniteIndex :=
        fun a => Subgroup.finiteIndex_ker a.2
      unfold actionKernel
      exact Subgroup.finiteIndex_iInf
        (f := fun a : (k : Fin n) × (G →* Equiv.Perm (Fin k.val)) => a.2.ker) this
  · rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    by_contra hne
    obtain ⟨H, hH⟩ := Group.exists_finiteIndexNormalSubgroup_notMem g hne
    have hHf : H.toSubgroup.FiniteIndex := inferInstance
    let Q := G ⧸ H.toSubgroup
    have : Finite Q := inferInstance
    let k := Nat.card Q
    let e : Q ≃ Fin k := Finite.equivFin Q
    let φ : G →* Equiv.Perm (Fin k) :=
      (Equiv.permCongrHom e).toMonoidHom.comp (MulAction.toPermHom G Q)
    have hgk := Subgroup.mem_iInf.mp hg (k+1)
    unfold actionKernel at hgk
    have h2 := Subgroup.mem_iInf.mp hgk ⟨⟨k, Nat.lt_succ_self k⟩, φ⟩
    rw [MonoidHom.mem_ker] at h2
    have h4 : (g • ((1 : G) : Q)) = ((1 : G) : Q) := by
      have := congrArg (fun p : Equiv.Perm (Fin k) => e.symm (p (e ((1 : G) : Q)))) h2
      simpa [φ, Equiv.permCongr_apply] using this
    apply hH
    have h5 : ((g : G) : Q) = ((1 : G) : Q) := by
      first
        | (rw [← MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at h4; exact h4)
        | (rw [← mul_one g]; exact h4)
    rw [QuotientGroup.eq] at h5
    have h6 : g ∈ H.toSubgroup := by simpa using h5
    first
      | exact h6
      | exact FiniteIndexNormalSubgroup.mem_toSubgroup_iff.mp h6
