import OMAStatements.S_mo_343762
import Mathlib

/-!
# Proof of OMA.S_mo_343762.main

Constructs explicit piecewise-linear regular paths `p, q : C(I, ℝ)` with
`p` tracing `(0, 0) → (1/4, 2) → (1/2, 1) → (3/4, 3) → (1, 0)` and
`q(t) = p(1 - t)`. Because `q` reverses `p`, all fibers `{t | p t = y}` and
`{t | q t = y}` are trivially equivalent via `t ↦ 1 - t`, and both paths attain
their unique global maximum `3` only once while hitting `[0, 3)` both before and
after that peak, so `OrderedVisits p q` and `OrderedVisits q p` both hold.
However, any strictly increasing reparametrization `p = q ∘ e` would have to map
the peak `3/4` of `p` to `1/4` of `q`, forcing `e(1/4) < e(1/2) < 1/4` on the
strictly increasing initial segment `[0, 1/4]` of `q`, yielding `2 = p(1/4) < p(1/2) = 1`.
-/

namespace OMA.Proof_mo_343762

open OMA.S_mo_343762
open scoped unitInterval

private noncomputable def pRaw (t : ℝ) : ℝ :=
  8 * t - 12 * max (t - 1 / 4) 0 + 12 * max (t - 1 / 2) 0 - 20 * max (t - 3 / 4) 0

private lemma pRaw_continuous : Continuous pRaw := by
  unfold pRaw
  fun_prop

private lemma pRaw_seg1 {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) :
    pRaw t = 8 * t := by
  unfold pRaw
  have h1 : max (t - 1 / 4) 0 = 0 := max_eq_right (by linarith)
  have h2 : max (t - 1 / 2) 0 = 0 := max_eq_right (by linarith)
  have h3 : max (t - 3 / 4) 0 = 0 := max_eq_right (by linarith)
  linarith

private lemma pRaw_seg2 {t : ℝ} (ht1 : 1 / 4 ≤ t) (ht2 : t ≤ 1 / 2) :
    pRaw t = 3 - 4 * t := by
  unfold pRaw
  have h1 : max (t - 1 / 4) 0 = t - 1 / 4 := max_eq_left (by linarith)
  have h2 : max (t - 1 / 2) 0 = 0 := max_eq_right (by linarith)
  have h3 : max (t - 3 / 4) 0 = 0 := max_eq_right (by linarith)
  linarith

private lemma pRaw_seg3 {t : ℝ} (ht2 : 1 / 2 ≤ t) (ht3 : t ≤ 3 / 4) :
    pRaw t = 8 * t - 3 := by
  unfold pRaw
  have h1 : max (t - 1 / 4) 0 = t - 1 / 4 := max_eq_left (by linarith)
  have h2 : max (t - 1 / 2) 0 = t - 1 / 2 := max_eq_left (by linarith)
  have h3 : max (t - 3 / 4) 0 = 0 := max_eq_right (by linarith)
  linarith

private lemma pRaw_seg4 {t : ℝ} (ht3 : 3 / 4 ≤ t) (_ht4 : t ≤ 1) :
    pRaw t = 12 - 12 * t := by
  unfold pRaw
  have h1 : max (t - 1 / 4) 0 = t - 1 / 4 := max_eq_left (by linarith)
  have h2 : max (t - 1 / 2) 0 = t - 1 / 2 := max_eq_left (by linarith)
  have h3 : max (t - 3 / 4) 0 = t - 3 / 4 := max_eq_left (by linarith)
  linarith

private def symmI (t : I) : I :=
  ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self _ t.2.1⟩

private lemma symmI_symm (t : I) : symmI (symmI t) = t :=
  Subtype.ext (by simp [symmI])

private lemma symmI_lt_symmI {a b : I} : symmI a < symmI b ↔ b < a := by
  change 1 - a.1 < 1 - b.1 ↔ b.1 < a.1
  constructor <;> intro h <;> linarith

private noncomputable def pPath : C(I, ℝ) :=
  ⟨fun t => pRaw t.1, pRaw_continuous.comp continuous_subtype_val⟩

private noncomputable def qPath : C(I, ℝ) :=
  ⟨fun t => pRaw (symmI t).1,
    pRaw_continuous.comp (continuous_const.sub continuous_subtype_val)⟩

private lemma pRaw_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ pRaw t ∧ pRaw t ≤ 3 := by
  rcases le_or_gt t (1 / 4) with h1 | h1
  · rw [pRaw_seg1 ht0 h1]; constructor <;> linarith
  · rcases le_or_gt t (1 / 2) with h2 | h2
    · rw [pRaw_seg2 h1.le h2]; constructor <;> linarith
    · rcases le_or_gt t (3 / 4) with h3 | h3
      · rw [pRaw_seg3 h2.le h3]; constructor <;> linarith
      · rw [pRaw_seg4 h3.le ht1]; constructor <;> linarith

private lemma pRaw_eq_three_iff {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    pRaw t = 3 ↔ t = 3 / 4 := by
  constructor
  · intro hp
    rcases le_or_gt t (1 / 4) with h1 | h1
    · rw [pRaw_seg1 ht0 h1] at hp; linarith
    · rcases le_or_gt t (1 / 2) with h2 | h2
      · rw [pRaw_seg2 h1.le h2] at hp; linarith
      · rcases le_or_gt t (3 / 4) with h3 | h3
        · rw [pRaw_seg3 h2.le h3] at hp; linarith
        · rw [pRaw_seg4 h3.le ht1] at hp; linarith
  · rintro rfl
    rw [pRaw_seg4 (by norm_num) (by norm_num)]
    norm_num

private lemma pPath_regular : RegularPath pPath := by
  intro a b hab
  have ha0 : (0 : ℝ) ≤ a.1 := a.2.1
  have hb1 : b.1 ≤ 1 := b.2.2
  have hab' : a.1 < b.1 := hab
  rcases lt_or_ge a.1 (1 / 4) with h1 | h1
  · let c : I := ⟨min b.1 (1 / 4), le_min (ha0.trans hab'.le) (by norm_num),
      (min_le_left _ _).trans hb1⟩
    refine ⟨c, ⟨show a.1 ≤ c.1 from le_min hab'.le h1.le,
      show c.1 ≤ b.1 from min_le_left _ _⟩, ?_⟩
    change pRaw c.1 ≠ pRaw a.1
    rw [pRaw_seg1 ha0 h1.le, pRaw_seg1 c.2.1 (min_le_right _ _)]
    have hlt : a.1 < c.1 := lt_min hab' h1
    linarith
  · rcases lt_or_ge a.1 (1 / 2) with h2 | h2
    · let c : I := ⟨min b.1 (1 / 2), le_min (ha0.trans hab'.le) (by norm_num),
        (min_le_left _ _).trans hb1⟩
      refine ⟨c, ⟨show a.1 ≤ c.1 from le_min hab'.le h2.le,
        show c.1 ≤ b.1 from min_le_left _ _⟩, ?_⟩
      change pRaw c.1 ≠ pRaw a.1
      rw [pRaw_seg2 h1 h2.le, pRaw_seg2 (le_min (h1.trans hab'.le) (by norm_num)) (min_le_right _ _)]
      have hlt : a.1 < c.1 := lt_min hab' h2
      linarith
    · rcases lt_or_ge a.1 (3 / 4) with h3 | h3
      · let c : I := ⟨min b.1 (3 / 4), le_min (ha0.trans hab'.le) (by norm_num),
          (min_le_left _ _).trans hb1⟩
        refine ⟨c, ⟨show a.1 ≤ c.1 from le_min hab'.le h3.le,
          show c.1 ≤ b.1 from min_le_left _ _⟩, ?_⟩
        change pRaw c.1 ≠ pRaw a.1
        rw [pRaw_seg3 h2 h3.le,
          pRaw_seg3 (le_min (h2.trans hab'.le) (by norm_num)) (min_le_right _ _)]
        have hlt : a.1 < c.1 := lt_min hab' h3
        linarith
      · refine ⟨b, ⟨hab.le, le_rfl⟩, ?_⟩
        change pRaw b.1 ≠ pRaw a.1
        rw [pRaw_seg4 h3 a.2.2, pRaw_seg4 (h3.trans hab'.le) hb1]
        linarith

private lemma qPath_regular : RegularPath qPath := by
  intro a b hab
  have ha0 : (0 : ℝ) ≤ a.1 := a.2.1
  have hb1 : b.1 ≤ 1 := b.2.2
  have hab' : a.1 < b.1 := hab
  rcases lt_or_ge a.1 (1 / 4) with h1 | h1
  · let c : I := ⟨min b.1 (1 / 4), le_min (ha0.trans hab'.le) (by norm_num),
      (min_le_left _ _).trans hb1⟩
    refine ⟨c, ⟨show a.1 ≤ c.1 from le_min hab'.le h1.le,
      show c.1 ≤ b.1 from min_le_left _ _⟩, ?_⟩
    change pRaw (1 - c.1) ≠ pRaw (1 - a.1)
    have hc1 : c.1 ≤ 1 / 4 := min_le_right _ _
    have hc0 : 0 ≤ c.1 := c.2.1
    rw [pRaw_seg4 (by linarith) (by linarith), pRaw_seg4 (by linarith) (by linarith)]
    have hlt : a.1 < c.1 := lt_min hab' h1
    linarith
  · rcases lt_or_ge a.1 (1 / 2) with h2 | h2
    · let c : I := ⟨min b.1 (1 / 2), le_min (ha0.trans hab'.le) (by norm_num),
        (min_le_left _ _).trans hb1⟩
      refine ⟨c, ⟨show a.1 ≤ c.1 from le_min hab'.le h2.le,
        show c.1 ≤ b.1 from min_le_left _ _⟩, ?_⟩
      change pRaw (1 - c.1) ≠ pRaw (1 - a.1)
      have hc2 : c.1 ≤ 1 / 2 := min_le_right _ _
      have hc1 : 1 / 4 ≤ c.1 := le_min (h1.trans hab'.le) (by norm_num)
      rw [pRaw_seg3 (by linarith) (by linarith), pRaw_seg3 (by linarith) (by linarith)]
      have hlt : a.1 < c.1 := lt_min hab' h2
      linarith
    · rcases lt_or_ge a.1 (3 / 4) with h3 | h3
      · let c : I := ⟨min b.1 (3 / 4), le_min (ha0.trans hab'.le) (by norm_num),
          (min_le_left _ _).trans hb1⟩
        refine ⟨c, ⟨show a.1 ≤ c.1 from le_min hab'.le h3.le,
          show c.1 ≤ b.1 from min_le_left _ _⟩, ?_⟩
        change pRaw (1 - c.1) ≠ pRaw (1 - a.1)
        have hc3 : c.1 ≤ 3 / 4 := min_le_right _ _
        have hc2 : 1 / 2 ≤ c.1 := le_min (h2.trans hab'.le) (by norm_num)
        rw [pRaw_seg2 (by linarith) (by linarith), pRaw_seg2 (by linarith) (by linarith)]
        have hlt : a.1 < c.1 := lt_min hab' h3
        linarith
      · refine ⟨b, ⟨hab.le, le_rfl⟩, ?_⟩
        change pRaw (1 - b.1) ≠ pRaw (1 - a.1)
        rw [pRaw_seg1 (by linarith) (by linarith), pRaw_seg1 (by linarith) (by linarith)]
        linarith

private lemma pPath_ordered (u v : ℝ) (hu0 : 0 ≤ u) (hu3 : u ≤ 3) (hv0 : 0 ≤ v) (hv3 : v ≤ 3)
    (hne : ¬ (u = 3 ∧ v = 3)) :
    ∃ c d : I, c < d ∧ pPath c = u ∧ pPath d = v := by
  have left_reach : ∀ w : ℝ, 0 ≤ w → w < 3 →
      ∃ c : I, c.1 < 3 / 4 ∧ pPath c = w := by
    intro w hw0 hw3
    rcases le_or_gt w 2 with hw2 | hw2
    · refine ⟨⟨w / 8, by linarith, by linarith⟩, by linarith, ?_⟩
      change pRaw (w / 8) = w
      rw [pRaw_seg1 (by linarith) (by linarith)]; ring
    · refine ⟨⟨(w + 3) / 8, by linarith, by linarith⟩, by linarith, ?_⟩
      change pRaw ((w + 3) / 8) = w
      rw [pRaw_seg3 (by linarith) (by linarith)]; ring
  have right_reach : ∀ w : ℝ, 0 ≤ w → w < 3 →
      ∃ d : I, 3 / 4 < d.1 ∧ pPath d = w := by
    intro w hw0 hw3
    refine ⟨⟨1 - w / 12, by linarith, by linarith⟩, by linarith, ?_⟩
    change pRaw (1 - w / 12) = w
    rw [pRaw_seg4 (by linarith) (by linarith)]; ring
  let mid : I := ⟨3 / 4, by norm_num, by norm_num⟩
  have hmid : pPath mid = 3 := (pRaw_eq_three_iff (by norm_num) (by norm_num)).mpr rfl
  by_cases hu : u = 3
  · have hv_lt : v < 3 := lt_of_le_of_ne hv3 fun h => hne ⟨hu, h⟩
    rcases right_reach v hv0 hv_lt with ⟨d, hd, hdv⟩
    exact ⟨mid, d, hd, hu ▸ hmid, hdv⟩
  · have hu_lt : u < 3 := lt_of_le_of_ne hu3 hu
    rcases left_reach u hu0 hu_lt with ⟨c, hc, hcu⟩
    by_cases hv : v = 3
    · exact ⟨c, mid, hc, hcu, hv ▸ hmid⟩
    · have hv_lt : v < 3 := lt_of_le_of_ne hv3 hv
      rcases right_reach v hv0 hv_lt with ⟨d, hd, hdv⟩
      exact ⟨c, d, hc.trans hd, hcu, hdv⟩

private lemma qPath_ordered (u v : ℝ) (hu0 : 0 ≤ u) (hu3 : u ≤ 3) (hv0 : 0 ≤ v) (hv3 : v ≤ 3)
    (hne : ¬ (u = 3 ∧ v = 3)) :
    ∃ c d : I, c < d ∧ qPath c = u ∧ qPath d = v := by
  have hne' : ¬ (v = 3 ∧ u = 3) := fun h => hne ⟨h.2, h.1⟩
  rcases pPath_ordered v u hv0 hv3 hu0 hu3 hne' with ⟨c', d', hcd', hpc', hpd'⟩
  refine ⟨symmI d', symmI c', symmI_lt_symmI.mpr hcd', ?_, ?_⟩
  · change pPath (symmI (symmI d')) = u
    rw [symmI_symm]
    exact hpd'
  · change pPath (symmI (symmI c')) = v
    rw [symmI_symm]
    exact hpc'

end OMA.Proof_mo_343762

theorem OMA.solution : type_of% @OMA.S_mo_343762.main := by
  refine ⟨OMA.Proof_mo_343762.pPath, OMA.Proof_mo_343762.qPath,
    OMA.Proof_mo_343762.pPath_regular, OMA.Proof_mo_343762.qPath_regular, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change OMA.Proof_mo_343762.pRaw 0 = OMA.Proof_mo_343762.pRaw (1 - 0)
    rw [OMA.Proof_mo_343762.pRaw_seg1 (by norm_num) (by norm_num),
      OMA.Proof_mo_343762.pRaw_seg4 (by norm_num) (by norm_num)]
    norm_num
  · change OMA.Proof_mo_343762.pRaw 1 = OMA.Proof_mo_343762.pRaw (1 - 1)
    rw [OMA.Proof_mo_343762.pRaw_seg4 (by norm_num) (by norm_num),
      OMA.Proof_mo_343762.pRaw_seg1 (by norm_num) (by norm_num)]
    norm_num
  · ext y
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨OMA.Proof_mo_343762.symmI t, ?_⟩
      change OMA.Proof_mo_343762.pPath (OMA.Proof_mo_343762.symmI
        (OMA.Proof_mo_343762.symmI t)) = _
      rw [OMA.Proof_mo_343762.symmI_symm]
    · rintro ⟨t, rfl⟩
      exact ⟨OMA.Proof_mo_343762.symmI t, rfl⟩
  · intro y
    refine ⟨{
      toFun := fun t => ⟨OMA.Proof_mo_343762.symmI t.1, by
        change OMA.Proof_mo_343762.pPath (OMA.Proof_mo_343762.symmI
          (OMA.Proof_mo_343762.symmI t.1)) = y
        rw [OMA.Proof_mo_343762.symmI_symm]
        exact t.2⟩
      invFun := fun t => ⟨OMA.Proof_mo_343762.symmI t.1, t.2⟩
      left_inv := fun t => Subtype.ext (OMA.Proof_mo_343762.symmI_symm t.1)
      right_inv := fun t => Subtype.ext (OMA.Proof_mo_343762.symmI_symm t.1) }⟩
  · intro a b hab
    obtain ⟨ha0, ha3⟩ := OMA.Proof_mo_343762.pRaw_bounds a.2.1 a.2.2
    obtain ⟨hb0, hb3⟩ := OMA.Proof_mo_343762.pRaw_bounds b.2.1 b.2.2
    have hne : ¬ (OMA.Proof_mo_343762.pPath a = 3 ∧ OMA.Proof_mo_343762.pPath b = 3) := by
      rintro ⟨ha, hb⟩
      have ha' := (OMA.Proof_mo_343762.pRaw_eq_three_iff a.2.1 a.2.2).mp ha
      have hb' := (OMA.Proof_mo_343762.pRaw_eq_three_iff b.2.1 b.2.2).mp hb
      have : a = b := Subtype.ext (ha'.trans hb'.symm)
      exact hab.ne this
    exact OMA.Proof_mo_343762.qPath_ordered _ _ ha0 ha3 hb0 hb3 hne
  · intro a b hab
    obtain ⟨ha0, ha3⟩ := OMA.Proof_mo_343762.pRaw_bounds
      (OMA.Proof_mo_343762.symmI a).2.1 (OMA.Proof_mo_343762.symmI a).2.2
    obtain ⟨hb0, hb3⟩ := OMA.Proof_mo_343762.pRaw_bounds
      (OMA.Proof_mo_343762.symmI b).2.1 (OMA.Proof_mo_343762.symmI b).2.2
    have hne : ¬ (OMA.Proof_mo_343762.qPath a = 3 ∧ OMA.Proof_mo_343762.qPath b = 3) := by
      rintro ⟨ha, hb⟩
      have ha' := (OMA.Proof_mo_343762.pRaw_eq_three_iff
        (OMA.Proof_mo_343762.symmI a).2.1 (OMA.Proof_mo_343762.symmI a).2.2).mp ha
      have hb' := (OMA.Proof_mo_343762.pRaw_eq_three_iff
        (OMA.Proof_mo_343762.symmI b).2.1 (OMA.Proof_mo_343762.symmI b).2.2).mp hb
      have heq : OMA.Proof_mo_343762.symmI a = OMA.Proof_mo_343762.symmI b :=
        Subtype.ext (ha'.trans hb'.symm)
      have hab' := congrArg OMA.Proof_mo_343762.symmI heq
      rw [OMA.Proof_mo_343762.symmI_symm, OMA.Proof_mo_343762.symmI_symm] at hab'
      exact hab.ne hab'
    exact OMA.Proof_mo_343762.pPath_ordered _ _ ha0 ha3 hb0 hb3 hne
  · rintro ⟨e, he_mono, he_eq⟩
    let t₁ : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let t₂ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let t₃ : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    have ht₃ : OMA.Proof_mo_343762.qPath (e t₃) = 3 := by
      rw [← he_eq t₃]
      exact (OMA.Proof_mo_343762.pRaw_eq_three_iff (by norm_num) (by norm_num)).mpr rfl
    have he₃ : (e t₃).1 = 1 / 4 := by
      have hsymm : (OMA.Proof_mo_343762.symmI (e t₃)).1 = 3 / 4 :=
        (OMA.Proof_mo_343762.pRaw_eq_three_iff
          (OMA.Proof_mo_343762.symmI (e t₃)).2.1 (OMA.Proof_mo_343762.symmI (e t₃)).2.2).mp ht₃
      change 1 - (e t₃).1 = 3 / 4 at hsymm
      linarith
    have he₁₂ : e t₁ < e t₂ := he_mono (Subtype.coe_lt_coe.mp (by norm_num : t₁.1 < t₂.1))
    have he₂₃ : e t₂ < e t₃ := he_mono (Subtype.coe_lt_coe.mp (by norm_num : t₂.1 < t₃.1))
    have h1_lt : (e t₁).1 < (e t₂).1 := he₁₂
    have h2_lt : (e t₂).1 < 1 / 4 := he₃ ▸ (he₂₃ : (e t₂).1 < (e t₃).1)
    have hq₁ : OMA.Proof_mo_343762.qPath (e t₁) = 12 * (e t₁).1 := by
      change OMA.Proof_mo_343762.pRaw (1 - (e t₁).1) = 12 * (e t₁).1
      rw [OMA.Proof_mo_343762.pRaw_seg4 (by linarith [(e t₁).2.1]) (by linarith [(e t₁).2.1])]
      ring
    have hq₂ : OMA.Proof_mo_343762.qPath (e t₂) = 12 * (e t₂).1 := by
      change OMA.Proof_mo_343762.pRaw (1 - (e t₂).1) = 12 * (e t₂).1
      rw [OMA.Proof_mo_343762.pRaw_seg4 (by linarith [(e t₂).2.1]) (by linarith [(e t₂).2.1])]
      ring
    have hp₁ : OMA.Proof_mo_343762.pPath t₁ = 2 := by
      change OMA.Proof_mo_343762.pRaw (1 / 4) = 2
      rw [OMA.Proof_mo_343762.pRaw_seg1 (by norm_num) (by norm_num)]
      norm_num
    have hp₂ : OMA.Proof_mo_343762.pPath t₂ = 1 := by
      change OMA.Proof_mo_343762.pRaw (1 / 2) = 1
      rw [OMA.Proof_mo_343762.pRaw_seg2 (by norm_num) (by norm_num)]
      norm_num
    have h1 : 2 = 12 * (e t₁).1 := hp₁.symm.trans ((he_eq t₁).trans hq₁)
    have h2 : 1 = 12 * (e t₂).1 := hp₂.symm.trans ((he_eq t₂).trans hq₂)
    linarith
