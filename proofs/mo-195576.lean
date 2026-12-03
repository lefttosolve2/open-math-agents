import OMAStatements.S_mo_195576

namespace D8PGL
open Matrix
open scoped commutatorElement
abbrev G := GL (Fin 2) (ZMod 3)
abbrev Q := G ⧸ Subgroup.center G

lemma square_unit (u : (ZMod 3)ˣ) : u^2=1 := by
  have h : ∀ x : ZMod 3,x ≠ 0 → x^2=1 := by decide +kernel
  apply Units.ext
  exact h (u : ZMod 3) u.ne_zero

lemma scalar_det : GeneralLinearGroup.det.comp (GeneralLinearGroup.scalar (Fin 2))=
    (1 : (ZMod 3)ˣ →* (ZMod 3)ˣ) := by
  apply MonoidHom.ext
  intro u
  change GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 2) u)=1
  rw [GeneralLinearGroup.det_scalar]
  exact square_unit u

noncomputable def detQ : Q →* (ZMod 3)ˣ :=
  ProjGenLinGroup.lift GeneralLinearGroup.det scalar_det

noncomputable def g : G := GeneralLinearGroup.mkOfDetNeZero !![-1,0;0,1]
  (by norm_num [Matrix.det_fin_two])

lemma detQ_nontrivial : detQ (QuotientGroup.mk g) ≠ 1 := by
  intro h
  change GeneralLinearGroup.det g=1 at h
  have hh := congrArg (fun u : (ZMod 3)ˣ => (u : ZMod 3)) h
  change ((!![-1,0;0,1] : Matrix (Fin 2) (Fin 2) (ZMod 3)).det)=1 at hh
  norm_num [Matrix.det_fin_two] at hh
  exact (show (-1 : ZMod 3) ≠ 1 by decide +kernel) hh

lemma whole : commutator Q ≠ ⊤ := by
  have hk : commutator Q ≤ detQ.ker := by
    rw [commutator_def,Subgroup.commutator_le]
    intro x _ y _
    change detQ ⁅x,y⁆=1
    simp [map_commutatorElement,commutatorElement_def,mul_comm,mul_left_comm,mul_assoc]
  intro h
  have hm : QuotientGroup.mk g ∈ commutator Q := by rw [h];trivial
  exact detQ_nontrivial (hk hm)
end D8PGL
theorem OMA.solution : type_of% @OMA.S_mo_195576.main := D8PGL.whole
