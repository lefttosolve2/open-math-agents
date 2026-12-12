import OMAStatements.S_mo_440030
import Mathlib
open OMA.S_mo_440030 in
theorem OMA.S_mo_440030.addition_mk (L : AddSubgroup (ℂ × ℂ)) (a b : ℂ) :
    addition L ((a : ℂ ⧸ P L), (b : ℂ ⧸ Q L)) = ((a, b) : (ℂ × ℂ) ⧸ L) := by
  change ((QuotientAddGroup.mk' L) ((a, 0) : ℂ × ℂ) + (QuotientAddGroup.mk' L) ((0, b) : ℂ × ℂ)) = _
  rw [← map_add]
  simp

open OMA.S_mo_440030 in
/-- The map L → ker(addition) sending a period to its two coordinate classes is onto with kernel the split periods. -/
theorem OMA.solution : type_of% @OMA.S_mo_440030.main := by
  intro L
  let ψ : L →+ (ℂ ⧸ P L) × (ℂ ⧸ Q L) :=
    ((QuotientAddGroup.mk' (P L)).comp ((AddMonoidHom.fst ℂ ℂ).comp L.subtype)).prod
      ((QuotientAddGroup.mk' (Q L)).comp ((AddMonoidHom.snd ℂ ℂ).comp L.subtype))
  have hψ : ∀ l : L, ψ l ∈ (addition L).ker := by
    intro l
    rw [AddMonoidHom.mem_ker]
    change addition L (((l : ℂ × ℂ).1 : ℂ ⧸ P L), ((l : ℂ × ℂ).2 : ℂ ⧸ Q L)) = 0
    rw [addition_mk, QuotientAddGroup.eq_zero_iff]
    exact l.2
  let φ : L →+ (addition L).ker := ψ.codRestrict _ hψ
  have hφs : Function.Surjective φ := by
    rintro ⟨⟨u, v⟩, huv⟩
    induction u using QuotientAddGroup.induction_on with | H a => ?_
    induction v using QuotientAddGroup.induction_on with | H b => ?_
    rw [AddMonoidHom.mem_ker, addition_mk, QuotientAddGroup.eq_zero_iff] at huv
    exact ⟨⟨(a, b), huv⟩, rfl⟩
  have hker : φ.ker = splitPeriods L := by
    ext l
    simp only [AddMonoidHom.mem_ker, splitPeriods, AddSubgroup.mem_comap, AddSubgroup.mem_prod,
      AddSubgroup.coe_subtype]
    rw [← Subtype.coe_inj]
    change ψ l = 0 ↔ _
    simp only [ψ, AddMonoidHom.prod_apply, Prod.mk_eq_zero, AddMonoidHom.comp_apply,
      QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.coe_subtype,
      AddMonoidHom.coe_fst, AddMonoidHom.coe_snd]
  have e : (addition L).ker ≃+ (L ⧸ splitPeriods L) :=
    ((QuotientAddGroup.quotientAddEquivOfEq hker).symm.trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hφs)).symm
  refine ⟨?_, ⟨e⟩, ?_⟩
  · intro x
    induction x using QuotientAddGroup.induction_on with | H x => ?_
    exact ⟨((x.1 : ℂ ⧸ P L), (x.2 : ℂ ⧸ Q L)), by rw [addition_mk]⟩
  · intro d
    rw [AddSubgroup.index, Nat.card_congr e.toEquiv]
