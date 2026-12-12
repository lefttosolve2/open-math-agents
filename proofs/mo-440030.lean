-- Upstream: statements/mo-440030.lean (declaration OMA.S_mo_440030.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_440030
import Mathlib

namespace OMA.S_mo_440030
noncomputable section

variable (L : AddSubgroup (ℂ × ℂ))

theorem sb_add (a c : ℂ) :
    addition L ((a : ℂ ⧸ P L), (c : ℂ ⧸ Q L)) = ((a, c) : (ℂ × ℂ) ⧸ L) := by
  have h : addition L ((a : ℂ ⧸ P L), (c : ℂ ⧸ Q L)) =
      ((((a, 0) + (0, c)) : ℂ × ℂ) : (ℂ × ℂ) ⧸ L) := rfl
  rw [h]
  simp

def sbF : L →+ (ℂ ⧸ P L) × (ℂ ⧸ Q L) :=
  ((QuotientAddGroup.mk' (P L)).comp ((AddMonoidHom.fst ℂ ℂ).comp L.subtype)).prod
    ((QuotientAddGroup.mk' (Q L)).comp ((AddMonoidHom.snd ℂ ℂ).comp L.subtype))

theorem sbF_apply (l : L) : sbF L l = (((l : ℂ × ℂ).1 : ℂ ⧸ P L), ((l : ℂ × ℂ).2 : ℂ ⧸ Q L)) := rfl

def sbPhi : L →+ (addition L).ker :=
  (sbF L).codRestrict _ (fun l => by
    rw [AddMonoidHom.mem_ker, sbF_apply, sb_add]
    exact (QuotientAddGroup.eq_zero_iff _).2 l.2)

theorem sbPhi_surj : Function.Surjective (sbPhi L) := by
  rintro ⟨⟨y1, y2⟩, hy⟩
  induction y1 using QuotientAddGroup.induction_on with | H a => ?_
  induction y2 using QuotientAddGroup.induction_on with | H c => ?_
  rw [AddMonoidHom.mem_ker, sb_add, QuotientAddGroup.eq_zero_iff] at hy
  exact ⟨⟨(a, c), hy⟩, rfl⟩

theorem sbPhi_ker : (sbPhi L).ker = splitPeriods L := by
  ext l
  rw [AddMonoidHom.mem_ker, splitPeriods, AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  constructor
  · intro h
    have h' : sbF L l = 0 := congrArg Subtype.val h
    rw [sbF_apply, Prod.mk_eq_zero, QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_zero_iff] at h'
    exact h'
  · intro h
    apply Subtype.ext
    show sbF L l = 0
    rw [sbF_apply, Prod.mk_eq_zero, QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_zero_iff]
    exact h

theorem sb_main : type_of% @main := by
  intro L
  have e : (addition L).ker ≃+ (L ⧸ splitPeriods L) :=
    ((QuotientAddGroup.quotientKerEquivOfSurjective _ (sbPhi_surj L)).symm).trans
      (QuotientAddGroup.quotientAddEquivOfEq (sbPhi_ker L))
  refine ⟨?_, ⟨e⟩, fun d => ?_⟩
  · intro y
    induction y using QuotientAddGroup.induction_on with | H z => ?_
    exact ⟨((z.1 : ℂ ⧸ P L), (z.2 : ℂ ⧸ Q L)), sb_add L z.1 z.2⟩
  · rw [Nat.card_congr e.toEquiv, AddSubgroup.index]

end
end OMA.S_mo_440030

theorem OMA.solution : type_of% @OMA.S_mo_440030.main := OMA.S_mo_440030.sb_main
