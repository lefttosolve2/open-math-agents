import OMAStatements.S_mo_440030
import Mathlib

-- Problem: mo-440030
-- Upstream: https://mathoverflow.net/questions/440030
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_440030

open OMA.S_mo_440030

variable (L : AddSubgroup (ℂ × ℂ))

def coordinateQuotients : (ℂ × ℂ) →+ (ℂ ⧸ P L) × (ℂ ⧸ Q L) :=
  ((QuotientAddGroup.mk' (P L)).comp (AddMonoidHom.fst ℂ ℂ)).prod
    ((QuotientAddGroup.mk' (Q L)).comp (AddMonoidHom.snd ℂ ℂ))

theorem addition_coordinateQuotients (z : ℂ × ℂ) :
    addition L (coordinateQuotients L z) = QuotientAddGroup.mk' L z := by
  change QuotientAddGroup.mk' L (z.1, 0) + QuotientAddGroup.mk' L (0, z.2) = _
  rw [← map_add]
  congr 1
  simp

theorem coordinateQuotients_surjective : Function.Surjective (coordinateQuotients L) := by
  rintro ⟨x, y⟩
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective (P L) x
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk'_surjective (Q L) y
  exact ⟨(a, b), Prod.ext ha hb⟩

def periodsToKernel : L →+ (addition L).ker :=
  ((coordinateQuotients L).comp L.subtype).codRestrict (addition L).ker (fun z => by
    change addition L (coordinateQuotients L z.val) = 0
    rw [addition_coordinateQuotients]
    exact (QuotientAddGroup.eq_zero_iff (N := L) z.val).2 z.property)

theorem periodsToKernel_surjective : Function.Surjective (periodsToKernel L) := by
  intro k
  obtain ⟨z, hz⟩ := coordinateQuotients_surjective L k.val
  have hk : addition L k.val = 0 := k.property
  have hzL : z ∈ L := (QuotientAddGroup.eq_zero_iff (N := L) z).1 (by
    change QuotientAddGroup.mk' L z = 0
    rw [← addition_coordinateQuotients L z, hz, hk])
  exact ⟨⟨z, hzL⟩, Subtype.ext hz⟩

theorem splitPeriods_eq_ker : splitPeriods L = (periodsToKernel L).ker := by
  ext z
  change (z.val.1 ∈ P L ∧ z.val.2 ∈ Q L) ↔ periodsToKernel L z = 0
  rw [← QuotientAddGroup.eq_zero_iff (N := P L) z.val.1,
    ← QuotientAddGroup.eq_zero_iff (N := Q L) z.val.2]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact Subtype.ext (Prod.ext h₁ h₂)
  · intro h
    exact ⟨congrArg (fun k : (addition L).ker => k.val.1) h,
      congrArg (fun k : (addition L).ker => k.val.2) h⟩

end OMA.Aux_mo_440030

theorem OMA.solution : type_of% @OMA.S_mo_440030.main := by
  intro L
  open OMA.S_mo_440030 OMA.Aux_mo_440030 in
  have e : (addition L).ker ≃+ (L ⧸ splitPeriods L) :=
    (QuotientAddGroup.liftEquiv (splitPeriods L) (periodsToKernel_surjective L)
      (splitPeriods_eq_ker L)).symm
  refine ⟨?_, ⟨e⟩, ?_⟩
  · intro y
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective L y
    exact ⟨OMA.Aux_mo_440030.coordinateQuotients L z,
      OMA.Aux_mo_440030.addition_coordinateQuotients L z⟩
  · intro d
    rw [Nat.card_congr e.toEquiv]
    rfl
