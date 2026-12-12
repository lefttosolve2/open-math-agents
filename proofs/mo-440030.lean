import OMAStatements.S_mo_440030
import Mathlib
-- Credit: @pankajarm

namespace OMA.X178W3B
open OMA.S_mo_440030

theorem axis_mk (L : AddSubgroup (ℂ × ℂ)) (i : ℂ →+ ℂ × ℂ) (x : ℂ) :
    axis L i (x : ℂ ⧸ L.comap i) = ((i x : ℂ × ℂ) : (ℂ × ℂ) ⧸ L) := rfl

theorem addition_mk (L : AddSubgroup (ℂ × ℂ)) (a b : ℂ) :
    addition L ((a : ℂ ⧸ P L), (b : ℂ ⧸ Q L)) = ((a, b) : (ℂ × ℂ) ⧸ L) := by
  show axis L (AddMonoidHom.inl ℂ ℂ) (a : ℂ ⧸ L.comap (AddMonoidHom.inl ℂ ℂ)) +
    axis L (AddMonoidHom.inr ℂ ℂ) (b : ℂ ⧸ L.comap (AddMonoidHom.inr ℂ ℂ)) = _
  rw [axis_mk, axis_mk, ← QuotientAddGroup.mk_add]
  simp

noncomputable def gmap (L : AddSubgroup (ℂ × ℂ)) : L →+ (ℂ ⧸ P L) × (ℂ ⧸ Q L) :=
  ((QuotientAddGroup.mk' (P L)).comp ((AddMonoidHom.fst ℂ ℂ).comp L.subtype)).prod
    ((QuotientAddGroup.mk' (Q L)).comp ((AddMonoidHom.snd ℂ ℂ).comp L.subtype))

theorem gmap_mem (L : AddSubgroup (ℂ × ℂ)) (l : L) : gmap L l ∈ (addition L).ker := by
  rw [AddMonoidHom.mem_ker]
  have h := addition_mk L l.1.1 l.1.2
  simp only [gmap, AddMonoidHom.prod_apply, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
    AddMonoidHom.coe_fst, AddMonoidHom.coe_snd, AddSubgroup.coe_subtype]
  rw [h, QuotientAddGroup.eq_zero_iff]
  exact l.2

noncomputable def fmap (L : AddSubgroup (ℂ × ℂ)) : L →+ (addition L).ker :=
  (gmap L).codRestrict _ (gmap_mem L)

theorem fmap_surj (L : AddSubgroup (ℂ × ℂ)) : Function.Surjective (fmap L) := by
  rintro ⟨⟨x, y⟩, hxy⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [AddMonoidHom.mem_ker, addition_mk, QuotientAddGroup.eq_zero_iff] at hxy
  refine ⟨⟨(a, b), hxy⟩, ?_⟩
  rfl

theorem fmap_ker (L : AddSubgroup (ℂ × ℂ)) : (fmap L).ker = splitPeriods L := by
  ext l
  rw [AddMonoidHom.mem_ker]
  simp only [splitPeriods, AddSubgroup.mem_comap, AddSubgroup.mem_prod, AddSubgroup.coe_subtype]
  constructor
  · intro h
    have h0 : ((fmap L l : (addition L).ker) : (ℂ ⧸ P L) × (ℂ ⧸ Q L)) = 0 := by rw [h]; rfl
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    simp only [fmap, gmap, AddMonoidHom.codRestrict_apply, AddMonoidHom.prod_apply,
      AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply, AddMonoidHom.coe_fst,
      AddMonoidHom.coe_snd, AddSubgroup.coe_subtype, ZeroMemClass.coe_zero, Prod.fst_zero,
      Prod.snd_zero, QuotientAddGroup.eq_zero_iff] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    apply Subtype.ext
    simp only [fmap, gmap, AddMonoidHom.codRestrict_apply, AddMonoidHom.prod_apply,
      AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply, AddMonoidHom.coe_fst,
      AddMonoidHom.coe_snd, AddSubgroup.coe_subtype, ZeroMemClass.coe_zero]
    rw [(QuotientAddGroup.eq_zero_iff _).2 h1, (QuotientAddGroup.eq_zero_iff _).2 h2]
    rfl

noncomputable def kerEquiv (L : AddSubgroup (ℂ × ℂ)) : (addition L).ker ≃+ (L ⧸ splitPeriods L) :=
  ((QuotientAddGroup.quotientAddEquivOfEq (fmap_ker L)).symm.trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (fmap L) (fmap_surj L))).symm

theorem solution' (L : AddSubgroup (ℂ × ℂ)) :
    Function.Surjective (addition L) ∧
    Nonempty ((addition L).ker ≃+ (L ⧸ splitPeriods L)) ∧
    ∀ d : ℕ, Nat.card (addition L).ker = d ↔ (splitPeriods L).index = d := by
  refine ⟨?_, ⟨kerEquiv L⟩, ?_⟩
  · intro z
    obtain ⟨⟨a, b⟩, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact ⟨((a : ℂ ⧸ P L), (b : ℂ ⧸ Q L)), addition_mk L a b⟩
  · intro d
    rw [Nat.card_congr (kerEquiv L).toEquiv, AddSubgroup.index]

end OMA.X178W3B

theorem OMA.solution : type_of% @OMA.S_mo_440030.main := fun L => OMA.X178W3B.solution' L
