import OMAStatements.S_mo_428942
import Mathlib

-- Problem: mo-428942
-- Upstream: https://mathoverflow.net/questions/428942
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_428942

open Cardinal Order Set Ordinal
open OMA.S_mo_428942

universe u

/-- Close a cofinal sequence of successor ordinals under suprema. A bounded
initial segment has cardinality less than the cofinality of the whole ordinal. -/
theorem smallCofClub (o : Ordinal.{u}) (ho : ℵ₀ < o.cof) :
    ∃ C : Set (Iio o), IsClub C ∧ ∀ x ∈ C, x.val.cof < o.cof := by
  classical
  have hol : IsSuccLimit o := Ordinal.one_lt_cof_iff.mp (one_lt_aleph0.trans ho)
  obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq (o := o) rfl
  let g (i : Iio o.cof.ord) : Ordinal := (f i).val + 1
  have hg (i : Iio o.cof.ord) : g i < o := hol.add_one_lt (f i).property
  let C : Set (Iio o) := {x | ∀ y < x.val, ∃ i, y < g i ∧ g i ≤ x.val}
  refine ⟨C, ⟨?_, ?_⟩, ?_⟩
  · intro t ht _ _ x hx
    change ∀ y < x.val, ∃ i, y < g i ∧ g i ≤ x.val
    intro y hy
    have hy' : y < o := hy.trans x.property
    obtain ⟨z, hz, hyz⟩ : ∃ z ∈ t, (⟨y, hy'⟩ : Iio o) < z := by
      by_contra h
      apply (not_le.mpr hy)
      exact hx.2 (show (⟨y, hy'⟩ : Iio o) ∈ upperBounds t from
        fun z hz => le_of_not_gt fun hlt => h ⟨z, hz, hlt⟩)
    obtain ⟨i, hi, hiz⟩ := ht hz y hyz
    exact ⟨i, hi, hiz.trans (hx.1 hz)⟩
  · intro x
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hf.isCofinal_range x
    refine ⟨⟨g i, hg i⟩, ?_, ?_⟩
    · intro y hy
      exact ⟨i, hy, le_rfl⟩
    · exact hi.trans (show (f i).val ≤ g i from le_of_lt (lt_add_one _))
  · intro x hx
    by_contra h
    have hcof : o.cof ≤ x.val.cof := le_of_not_gt h
    have hxl : IsSuccLimit x.val := Ordinal.one_lt_cof_iff.mp
      ((one_lt_aleph0.trans ho).trans_le hcof)
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hf.isCofinal_range x
    let p (i : Iio j.val) : Ordinal :=
      let a := g ⟨i.val, (show i.val < j.val from i.property).trans j.property⟩
      if a < x.val then a else 0
    have hp (i : Iio j.val) : p i < x.val := by
      dsimp [p]
      split_ifs with hi
      · exact hi
      · exact bot_lt_iff_ne_bot.mpr hxl.ne_zero
    have hc : Cardinal.lift.{u} (#(Iio j.val)) < (Ordinal.lift.{u+1} x.val).cof := by
      rw [Cardinal.mk_Iio_ordinal, ← Ordinal.lift_cof, Cardinal.lift_lift, Cardinal.lift_lt]
      exact (Cardinal.lt_ord.mp j.property).trans_le hcof
    have hsup := Ordinal.lift_iSup_add_one_lt_of_lt_cof hc hp
    obtain ⟨i, hi, hix⟩ := hx (⨆ k, p k + 1) hsup
    have hix' : g i < x.val := by
      refine lt_of_le_of_ne hix ?_
      intro he
      have : (f i).val < x.val := (lt_add_one _).trans_le hix
      exact (hxl.add_one_lt this).ne he
    have hij : i < j := by
      apply hf.strictMono.lt_iff_lt.mp
      change (f i).val < (f j).val
      exact (lt_add_one _).trans (hix'.trans_le hj)
    let k : Iio j.val := ⟨i.val, hij⟩
    have hpk : p k = g i := by simp [p, k, hix']
    have hh : p k + 1 ≤ ⨆ k, p k + 1 := Ordinal.le_iSup _ k
    rw [hpk] at hh
    exact (hi.trans (lt_add_one _)).not_ge hh


theorem tailClub (o : Ordinal.{u}) (ho : IsSuccLimit o)
    (C : Set (Iio o)) (hC : IsClub C) (b : Iio o) :
    IsClub {x | x ∈ C ∧ b < x} := by
  constructor
  · intro t ht hne hd x hx
    obtain ⟨z, hz⟩ := hne
    exact ⟨hC.dirSupClosed (fun _ hy => (ht hy).1) ⟨z, hz⟩ hd hx,
      (ht hz).2.trans_le (hx.1 hz)⟩
  · intro x
    let b' : Iio o := ⟨b.val + 1, ho.add_one_lt b.property⟩
    obtain ⟨z, hz, hle⟩ := hC.isCofinal (max x b')
    exact ⟨z, ⟨hz, (show b.val < b'.val from lt_add_one _).trans_le
      ((le_max_right x b').trans hle)⟩, (le_max_left x b').trans hle⟩
theorem stage_add_one (κ : Cardinal.{u}) (ν : Ordinal.{u}) :
    mahloStage κ (ν + 1) = trace κ (mahloStage κ ν) := by
  unfold mahloStage
  rw [Ordinal.limitRecOn_add_one]

theorem stage_limit (κ : Cardinal.{u}) (ν : Ordinal.{u}) (hν : IsSuccLimit ν) :
    mahloStage κ ν = limitStage κ ν (fun β _ => mahloStage κ β) := by
  unfold mahloStage
  rw [Ordinal.limitRecOn_limit _ _ _ _ hν]

/-- Before the index κ, each trace step raises the lower bound on cofinality. -/
theorem smallStage (κ : Cardinal.{u}) (ν : Ordinal.{u}) :
    ν < κ.ord → ∀ α ∈ mahloStage κ ν, ν ≤ α.val.cof.ord := by
  classical
  induction ν using Ordinal.limitRecOn with
  | zero =>
    intro _ α _
    exact zero_le
  | add_one ν ih =>
    intro hν α hα
    rw [stage_add_one] at hα
    obtain ⟨hc, hs⟩ := hα
    obtain ⟨C, hC, hsmall⟩ := smallCofClub α.val hc
    obtain ⟨β, hβ, hβC⟩ := hs hC
    have hb := ih ((lt_add_one ν).trans hν)
      (Set.inclusion (Iio_subset_Iio (le_of_lt α.property)) β) hβ
    exact add_one_le_iff.mpr (hb.trans_lt (ord_lt_ord.mpr (hsmall β hβC)))
  | limit ν hν ih =>
    intro hlt α hα
    rw [stage_limit κ ν hν] at hα
    have hall : ∀ β (h : β < ν), α ∈ mahloStage κ β := by
      simpa [limitStage, hlt] using hα.2
    apply le_of_not_gt
    intro h
    have hb := hν.add_one_lt h
    exact (not_le_of_gt (lt_add_one α.val.cof.ord)) (ih _ hb (hb.trans hlt) α (hall _ hb))

/-- The diagonal intersection at κ forces cofinality equal to the ordinal. -/
theorem atKappa (κ : Cardinal.{u}) (hκ : ℵ₀ < κ) :
    ∀ α ∈ mahloStage κ κ.ord, α.val = α.val.cof.ord := by
  classical
  intro α hα
  rw [stage_limit κ κ.ord (isSuccLimit_ord hκ.le)] at hα
  have hlim : IsSuccLimit α.val := hα.1
  have hall : ∀ β (h : β < κ.ord), β < α.val → α ∈ mahloStage κ β := by
    simpa [limitStage] using hα.2
  apply le_antisymm _ (Ordinal.ord_cof_le _)
  apply le_of_not_gt
  intro h
  have hb := hlim.add_one_lt h
  have hκ' := hb.trans α.property
  exact (not_le_of_gt (lt_add_one α.val.cof.ord))
    (smallStage κ _ hκ' α (hall _ hκ' hb))

/-- At later stages the same property holds outside a bounded subset. -/
theorem largeStage (κ : Cardinal.{u}) (hκ : ℵ₀ < κ) (ν : Ordinal.{u}) :
    κ.ord ≤ ν → ∃ b : Iio κ.ord,
      ∀ α : Iio κ.ord, b < α → α ∈ mahloStage κ ν → α.val = α.val.cof.ord := by
  classical
  have hlim := isSuccLimit_ord hκ.le
  let z : Iio κ.ord := ⟨0, hlim.pos⟩
  induction ν using Ordinal.limitRecOn with
  | zero =>
    intro h
    exact (not_le_of_gt hlim.pos h).elim
  | add_one ν ih =>
    intro h
    have hν : κ.ord ≤ ν := le_of_not_gt fun hn => (not_le_of_gt (hlim.add_one_lt hn)) h
    obtain ⟨b, hb⟩ := ih hν
    refine ⟨b, ?_⟩
    intro α hba hα
    rw [stage_add_one] at hα
    obtain ⟨hc, hs⟩ := hα
    apply le_antisymm _ (Ordinal.ord_cof_le _)
    apply le_of_not_gt
    intro hlt
    let d : Iio α.val := ⟨max b.val α.val.cof.ord, max_lt (show b.val < α.val from hba) hlt⟩
    obtain ⟨C, hC, hsmall⟩ := smallCofClub α.val hc
    have hCa := tailClub α.val (Ordinal.one_lt_cof_iff.mp (one_lt_aleph0.trans hc)) C hC d
    obtain ⟨β, hβ, hβC⟩ := hs hCa
    have hdb : d < β := hβC.2
    have hbb : b.val < β.val := (le_max_left b.val α.val.cof.ord).trans_lt hdb
    have heq := hb (Set.inclusion (Iio_subset_Iio (le_of_lt α.property)) β) hbb hβ
    change β.val = β.val.cof.ord at heq
    have hcof : β.val.cof.ord < α.val.cof.ord := ord_lt_ord.mpr (hsmall β hβC.1)
    have hlt' : α.val.cof.ord < β.val := (le_max_right b.val α.val.cof.ord).trans_lt hdb
    exact (not_lt_of_ge (le_of_lt hlt')) (heq.symm ▸ hcof)
  | limit ν hν ih =>
    intro h
    by_cases heq : ν = κ.ord
    · subst ν
      exact ⟨z, fun α _ ha => atKappa κ hκ α ha⟩
    · have hlt : κ.ord < ν := lt_of_le_of_ne h (Ne.symm heq)
      rw [stage_limit κ ν hν]
      unfold limitStage
      rw [if_neg (not_lt_of_ge h), if_neg heq]
      split
      · rename_i hinj
        let β : Iio ν := ⟨κ.ord, hlt⟩
        refine ⟨Classical.choice hinj β, ?_⟩
        intro α hba hα
        exact atKappa κ hκ α (hα.2 β hba)
      · exact ⟨z, fun α _ ha => False.elim ha.2⟩

end OMA.Aux_mo_428942

open Cardinal Order Set

theorem OMA.solution : type_of% @OMA.S_mo_428942.main := by
  intro κ hk hκ ν hν _
  obtain ⟨b, hb⟩ := OMA.Aux_mo_428942.largeStage κ hκ ν hν
  let d : Iio κ.ord := ⟨max b.val (Cardinal.ord ℵ₀),
    max_lt b.property (Cardinal.ord_lt_ord.mpr hκ)⟩
  refine ⟨{x | x ∈ (Set.univ : Set (Iio κ.ord)) ∧ d < x},
    OMA.Aux_mo_428942.tailClub κ.ord (Cardinal.isSuccLimit_ord hκ.le) _ IsClub.univ d, ?_⟩
  intro α hα
  have hda : d < α := hα.2.2
  have hba : b < α := (le_max_left b.val (Cardinal.ord ℵ₀)).trans_lt hda
  have heq := hb α hba hα.1
  have hcard : α.val.card = α.val.cof := by
    simpa using congrArg Ordinal.card heq
  have hω : Cardinal.ord ℵ₀ < α.val := (le_max_right b.val (Cardinal.ord ℵ₀)).trans_lt hda
  have hc : ℵ₀ < α.val.cof := Cardinal.ord_lt_ord.mp (heq ▸ hω)
  refine ⟨?_, ?_⟩
  · rw [hcard]
    exact heq
  · rw [hcard]
    exact Cardinal.isRegular_cof (Ordinal.one_lt_cof_iff.mp (one_lt_aleph0.trans hc))
