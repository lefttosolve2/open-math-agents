import OMAStatements.S_mo_283072

/-
Crux:
  ∀ (X : Type) [Fintype X] (linear : Bool) (u v : List (Piece (X := X) linear)),
    curves u = curves v → generators u = generators v.

Here curves concatenates the pieces and generators multiplies their images in
Presented X linear. Cutting the longer head leaves equal concatenated suffixes
with fewer pieces in total.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Set
open scoped NNReal BigOperators
open OMA.S_mo_283072

namespace ContinuousWordProof

variable {X : Type} [Fintype X] {linear : Bool}

private def Clamped (p : Curve X) : Prop :=
  (∀ t ≤ 0, p.path t = 0) ∧ ∀ t ≥ (p.time : ℝ), p.path t = p.path p.time

private theorem dur_nonneg (p : Curve X) : 0 ≤ (p.time : ℝ) := p.time.property

private theorem clamped_piece (p : Piece (X := X) linear) : Clamped p.val :=
  ⟨p.property.2.1, p.property.2.2.1⟩

private theorem clamped_word (p : Word X linear) : Clamped p.val :=
  ⟨p.property.2.1, p.property.2.2.1⟩

private theorem curve_ext {p q : Curve X} (hp : Clamped p) (hq : Clamped q)
    (ht : p.time = q.time)
    (he : ∀ t ∈ Icc 0 (p.time : ℝ), p.path t = q.path t) : p = q := by
  have htr : (p.time : ℝ) = q.time := congrArg NNReal.toReal ht
  have hpath : p.path = q.path := by
    funext t
    by_cases h₀ : t ≤ 0
    · rw [hp.1 t h₀, hq.1 t h₀]
    by_cases h₁ : t ≤ (p.time : ℝ)
    · exact he t ⟨le_of_not_ge h₀, h₁⟩
    rw [hp.2 t (le_of_not_ge h₁), hq.2 t (by linarith), ← htr]
    exact he _ ⟨dur_nonneg p, le_rfl⟩
  cases p
  cases q
  congr

private theorem empty_clamped : Clamped (Curve.empty X) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

private theorem zero_curve {p : Curve X} (hp : Clamped p) (ht : p.time = 0) :
    p = Curve.empty X := by
  apply curve_ext hp empty_clamped ht
  intro t ht'
  exact hp.1 _ (by simpa [ht] using ht'.2)

private theorem join_left (p q : Curve X) {t : ℝ} (h : t ≤ (p.time : ℝ)) :
    (p.join q).path t = p.path t := if_pos h

private theorem join_right (p q : Curve X) (hq : Clamped q) {t : ℝ}
    (h : (p.time : ℝ) ≤ t) :
    (p.join q).path t = p.path p.time + q.path (t - p.time) := by
  rcases h.eq_or_lt with rfl | hlt
  · rw [join_left _ _ le_rfl, sub_self, hq.1 0 le_rfl, add_zero]
  · exact if_neg hlt.not_ge

private theorem join_time (p q : Curve X) :
    ((p.join q).time : ℝ) = (p.time : ℝ) + q.time := rfl

private theorem join_clamped {p q : Curve X} (hp : Clamped p) (hq : Clamped q) :
    Clamped (p.join q) := by
  constructor
  · intro t ht
    rw [join_left _ _ (ht.trans (dur_nonneg p)), hp.1 t ht]
  intro t ht
  rw [join_time] at ht
  rw [join_right _ _ hq (by linarith [dur_nonneg q]),
    join_right _ _ hq (by rw [join_time]; linarith [dur_nonneg q]),
    hq.2 (t - p.time) (by linarith)]
  rw [join_time, add_sub_cancel_left]

private theorem empty_join (q : Curve X) (hq : Clamped q) : (Curve.empty X).join q = q := by
  apply curve_ext (join_clamped empty_clamped hq) hq (zero_add _)
  intro t ht
  rw [join_right _ _ hq ht.1]
  change 0 + q.path (t - 0) = q.path t
  rw [sub_zero, zero_add]

private theorem join_empty (p : Curve X) (hp : Clamped p) : p.join (Curve.empty X) = p := by
  apply curve_ext (join_clamped hp empty_clamped) hp (add_zero _)
  intro t ht
  exact join_left _ _ (by simpa [join_time, Curve.empty] using ht.2)

private theorem join_assoc (p q r : Curve X) (hp : Clamped p) (hq : Clamped q)
    (hr : Clamped r) : (p.join q).join r = p.join (q.join r) := by
  apply curve_ext (join_clamped (join_clamped hp hq) hr)
    (join_clamped hp (join_clamped hq hr)) (add_assoc _ _ _)
  intro t _
  by_cases h : t ≤ (p.time : ℝ)
  · rw [join_left _ _ (by rw [join_time]; linarith [dur_nonneg q]),
      join_left _ _ h, join_left _ _ h]
  rw [join_right p _ (join_clamped hq hr) (le_of_not_ge h)]
  by_cases h' : t ≤ ((p.join q).time : ℝ)
  · rw [join_left _ _ h', join_right _ _ hq (le_of_not_ge h),
      join_left _ _ (by rw [join_time] at h'; linarith)]
  rw [join_right _ _ hr (le_of_not_ge h'), join_right _ _ hr (by rw [join_time] at h'; linarith),
    join_right _ _ hq (by rw [join_time]; linarith [dur_nonneg q]), join_time,
    add_sub_cancel_left, add_assoc]
  congr 2
  ring

private theorem slice_time (f : ℝ → Space X) {a b : ℝ} (hab : a ≤ b) :
    ((slice f a b hab).time : ℝ) = b - a := rfl

private theorem slice_inside (f : ℝ → Space X) {a b : ℝ} (hab : a ≤ b)
    {t : ℝ} (ht : t ∈ Icc 0 (b - a)) :
    (slice f a b hab).path t = f (a + t) - f a := by
  change f (max a (min b (a + t))) - f a = _
  rw [min_eq_right (by linarith [ht.2]), max_eq_right (by linarith [ht.1])]

private theorem slice_end (f : ℝ → Space X) {a b : ℝ} (hab : a ≤ b) :
    (slice f a b hab).path (slice f a b hab).time = f b - f a := by
  rw [slice_time, slice_inside _ _ ⟨sub_nonneg.mpr hab, le_rfl⟩, add_sub_cancel]

private theorem slice_clamped (f : ℝ → Space X) {a b : ℝ} (hab : a ≤ b) :
    Clamped (slice f a b hab) := by
  constructor
  · intro t ht
    change f (max a (min b (a + t))) - f a = 0
    rw [min_eq_right (by linarith), max_eq_left (by linarith), sub_self]
  intro t ht
  rw [slice_time] at ht
  rw [slice_end]
  change f (max a (min b (a + t))) - f a = _
  rw [min_eq_left (by linarith), max_eq_right hab]

private theorem slice_cont {f : ℝ → Space X} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) :
    Continuous (slice f a b hab).path :=
  (hf.comp (continuous_const.max (continuous_const.min
    (continuous_const.add continuous_id)))).sub continuous_const

private theorem slice_full {p : Curve X} (hp : Clamped p) :
    slice p.path 0 p.time (dur_nonneg p) = p := by
  apply curve_ext (slice_clamped _ _) hp
  · apply NNReal.eq
    simp [slice_time]
  intro t ht
  rw [slice_time, sub_zero] at ht
  rw [slice_inside _ _ (by simpa using ht), zero_add, hp.1 0 le_rfl, sub_zero]

private theorem slice_join (f : ℝ → Space X) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (slice f a b hab).join (slice f b c hbc) = slice f a c (hab.trans hbc) := by
  apply curve_ext (join_clamped (slice_clamped _ _) (slice_clamped _ _)) (slice_clamped _ _)
  · apply NNReal.eq
    rw [join_time, slice_time, slice_time, slice_time]
    ring
  intro t ht
  have ht₀ := ht.1
  have ht₁ := ht.2
  rw [join_time, slice_time, slice_time] at ht₁
  rw [slice_inside _ _ ⟨ht₀, by linarith⟩]
  by_cases h : t ≤ b - a
  · rw [join_left _ _ (by rwa [slice_time]), slice_inside _ _ ⟨ht₀, h⟩]
  rw [join_right _ _ (slice_clamped _ _) (by rw [slice_time]; linarith),
    slice_end, slice_time, slice_inside _ _ ⟨by linarith, by linarith⟩]
  rw [show b + (t - (b - a)) = a + t by ring]
  abel

private theorem slice_good {f : ℝ → Space X} {a b : ℝ} (hab : a ≤ b)
    (hg : GoodOn linear f a b) : GoodOn linear (slice f a b hab).path 0 (b - a) := by
  constructor
  · intro t ht
    obtain ⟨v, hv, hd⟩ := hg.1 (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨v, hv, ?_⟩
    have hcomp := (HasDerivAt.comp_const_add a t hd).sub_const (f a)
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact slice_inside _ _ ⟨hs.1.le, hs.2.le⟩
  · intro hl
    obtain ⟨v, hv⟩ := hg.2 hl
    refine ⟨v, fun t ht => ?_⟩
    rw [slice_inside _ _ ht, slice_inside _ _ ⟨le_rfl, sub_nonneg.mpr hab⟩, add_zero,
      sub_self, zero_add, sub_zero, hv _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      add_sub_cancel_left, add_sub_cancel_left]

private noncomputable def slicedPiece {f : ℝ → Space X} (hf : Continuous f)
    {a b : ℝ} (hab : a ≤ b) (hg : GoodOn linear f a b) : Piece (X := X) linear :=
  ⟨slice f a b hab, slice_cont hf hab, (slice_clamped f hab).1,
    (slice_clamped f hab).2, slice_good hab hg⟩

private theorem good_restrict {f : ℝ → Space X} {a b c d : ℝ}
    (hg : GoodOn linear f a b) (hc : a ≤ c) (hd : d ≤ b) (hcd : c ≤ d) :
    GoodOn linear f c d := by
  constructor
  · intro t ht
    exact hg.1 t ⟨hc.trans_lt ht.1, ht.2.trans_le hd⟩
  intro hl
  obtain ⟨v, hv⟩ := hg.2 hl
  refine ⟨v, fun t ht => ?_⟩
  rw [hv _ ⟨hc.trans ht.1, ht.2.trans hd⟩, hv _ ⟨hc, hcd.trans hd⟩, add_assoc, ← add_smul]
  congr 2
  ring


private noncomputable def curves : List (Piece (X := X) linear) → Curve X
  | [] => Curve.empty X
  | p :: ps => p.val.join (curves ps)

private noncomputable def generators : List (Piece (X := X) linear) → Presented X linear
  | [] => 1
  | p :: ps => PresentedMonoid.of (CutRelation X linear) p * generators ps

private theorem curves_clamped (ps : List (Piece (X := X) linear)) : Clamped (curves ps) := by
  induction ps with
  | nil => exact empty_clamped
  | cons p ps ih => exact join_clamped (clamped_piece p) ih

private theorem curves_append (ps qs : List (Piece (X := X) linear)) :
    curves (ps ++ qs) = (curves ps).join (curves qs) := by
  induction ps with
  | nil => exact (empty_join _ (curves_clamped qs)).symm
  | cons p ps ih =>
    change p.val.join (curves (ps ++ qs)) = (p.val.join (curves ps)).join (curves qs)
    rw [ih, join_assoc _ _ _ (clamped_piece p) (curves_clamped ps) (curves_clamped qs)]

private theorem join_cancel {p q r : Curve X} (hq : Clamped q) (hr : Clamped r)
    (he : p.join q = p.join r) : q = r := by
  apply curve_ext hq hr
  · apply NNReal.eq
    have h := congrArg (fun c : Curve X => (c.time : ℝ)) he
    rw [join_time, join_time] at h
    linarith
  intro t ht
  have h := congrArg (fun c : Curve X => c.path ((p.time : ℝ) + t)) he
  change (p.join q).path _ = (p.join r).path _ at h
  rw [join_right _ _ hq (by linarith [ht.1]),
    join_right _ _ hr (by linarith [ht.1]), add_sub_cancel_left] at h
  exact add_left_cancel h

private theorem heads_eq {p q u v : Curve X} (hp : Clamped p) (hq : Clamped q)
    (ht : p.time = q.time) (he : p.join u = q.join v) : p = q := by
  apply curve_ext hp hq ht
  intro t ht'
  have h := congrArg (fun c : Curve X => c.path t) he
  change (p.join u).path t = (q.join v).path t at h
  rwa [join_left _ _ ht'.2, join_left _ _ (by simpa only [← ht] using ht'.2)] at h

private theorem split_piece (p : Piece (X := X) linear) {s : ℝ}
    (hs : 0 ≤ s) (ht : s ≤ (p.val.time : ℝ)) :
    ∃ l r : Piece (X := X) linear,
      l.val = slice p.val.path 0 s hs ∧ r.val = slice p.val.path s p.val.time ht ∧
      (l.val.time : ℝ) = s ∧ l.val.join r.val = p.val := by
  have hg := p.property.2.2.2
  let l := slicedPiece p.property.1 hs (good_restrict hg le_rfl ht hs)
  let r := slicedPiece p.property.1 ht (good_restrict hg hs le_rfl ht)
  exact ⟨l, r, rfl, rfl, sub_zero _, (slice_join _ hs ht).trans (slice_full (clamped_piece p))⟩

private theorem of_zero (p : Piece (X := X) linear) (h : p.val.time = 0) :
    PresentedMonoid.of (CutRelation X linear) p = 1 := by
  change PresentedMonoid.mk (CutRelation X linear) (FreeMonoid.of p) = 1
  rw [← map_one (PresentedMonoid.mk (CutRelation X linear))]
  exact (Con.eq _).2 (ConGen.Rel.of _ _ (CutRelation.zero p h))

private theorem of_cut (p l r : Piece (X := X) linear) (s : ℝ)
    (hs : 0 ≤ s) (ht : s ≤ (p.val.time : ℝ))
    (hl : l.val = slice p.val.path 0 s hs) (hr : r.val = slice p.val.path s p.val.time ht) :
    PresentedMonoid.of (CutRelation X linear) p =
      PresentedMonoid.of (CutRelation X linear) l * PresentedMonoid.of (CutRelation X linear) r := by
  change PresentedMonoid.mk (CutRelation X linear) (FreeMonoid.of p) =
    PresentedMonoid.mk (CutRelation X linear) (FreeMonoid.of l) *
      PresentedMonoid.mk (CutRelation X linear) (FreeMonoid.of r)
  rw [← map_mul]
  exact (Con.eq _).2 (ConGen.Rel.of _ _ (CutRelation.cut p l r s hs ht hl hr))

private theorem generators_zero (ps : List (Piece (X := X) linear))
    (h : (curves ps).time = 0) : generators ps = 1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h' : (p.val.time : ℝ) + (curves ps).time = 0 := by
      exact congrArg NNReal.toReal h
    have hp : p.val.time = 0 := by
      apply NNReal.eq
      change (p.val.time : ℝ) = 0
      linarith only [h', dur_nonneg p.val, dur_nonneg (curves ps)]
    have hps : (curves ps).time = 0 := by
      apply NNReal.eq
      change ((curves ps).time : ℝ) = 0
      linarith only [h', dur_nonneg p.val, dur_nonneg (curves ps)]
    simp [generators, of_zero p hp, ih hps]

private theorem align_heads {p q : Piece (X := X) linear}
    {ps qs : List (Piece (X := X) linear)}
    (ht : (p.val.time : ℝ) ≤ q.val.time) (he : curves (p :: ps) = curves (q :: qs)) :
    ∃ r : Piece (X := X) linear, curves ps = curves (r :: qs) ∧
      (generators ps = generators (r :: qs) → generators (p :: ps) = generators (q :: qs)) := by
  obtain ⟨l, r, hl, hr, hlt, hjoin⟩ := split_piece q (dur_nonneg p.val) ht
  change p.val.join (curves ps) = q.val.join (curves qs) at he
  rw [← hjoin, join_assoc _ _ _ (clamped_piece l) (clamped_piece r) (curves_clamped qs)] at he
  have hpl : p = l := Subtype.ext (heads_eq (clamped_piece p) (clamped_piece l)
    (NNReal.eq hlt.symm) he)
  subst l
  refine ⟨r, join_cancel (curves_clamped ps) (curves_clamped (r :: qs)) he, ?_⟩
  intro h
  simp only [generators] at h ⊢
  rw [h, of_cut q p r _ (dur_nonneg p.val) ht hl hr, mul_assoc]

private theorem common_refinement (u v : List (Piece (X := X) linear))
    (h : curves u = curves v) : generators u = generators v := by
  suffices ∀ n (ps qs : List (Piece (X := X) linear)),
      ps.length + qs.length = n → curves ps = curves qs → generators ps = generators qs by
    exact this _ u v rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v hn h
    cases u with
    | nil =>
      exact (generators_zero _ (congrArg Curve.time h.symm)).symm
    | cons p ps =>
      cases v with
      | nil => exact generators_zero _ (congrArg Curve.time h)
      | cons q qs =>
        rcases le_total (p.val.time : ℝ) q.val.time with ht | ht
        · obtain ⟨r, he, hgen⟩ := align_heads ht h
          exact hgen (ih _ (by simp only [List.length_cons] at hn ⊢; omega) ps (r :: qs) rfl he)
        · obtain ⟨r, he, hgen⟩ := align_heads ht h.symm
          exact (hgen (ih _ (by simp only [List.length_cons] at hn ⊢; omega) qs (r :: ps) rfl he)).symm



private theorem good_nonneg {p : Curve X} (hc : Continuous p.path) (hp : Clamped p)
    (hg : GoodOn linear p.path 0 p.time) : ∀ t x, 0 ≤ p.path t x := by
  intro t x
  have hzero := hp.1 0 le_rfl
  by_cases ht : t ≤ 0
  · simp [hp.1 t ht]
  let g : ℝ → ℝ := fun s => p.path s x
  have hderiv : ∀ s ∈ Ioo 0 (p.time : ℝ), ∃ w ≥ 0, HasDerivAt g w s := by
    intro s hs
    obtain ⟨v, hv, hd⟩ := hg.1 s hs
    let e : Space X →L[ℝ] ℝ := ContinuousLinearMap.proj x
    refine ⟨v x, hv.1 x, ?_⟩
    exact (e.hasFDerivAt.comp_hasDerivAt s hd)
  have hm : MonotoneOn g (Icc 0 (p.time : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) ((continuous_apply x).comp hc).continuousOn
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨w, _, hw⟩ := hderiv s hs
      exact hw.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨w, hw, h'w⟩ := hderiv s hs
      change 0 ≤ deriv g s
      rwa [h'w.deriv]
  have hpos (s : ℝ) (hs : s ∈ Icc 0 (p.time : ℝ)) : 0 ≤ p.path s x := by
    have hh := hm ⟨le_rfl, dur_nonneg p⟩ hs hs.1
    simpa [g, hzero] using hh
  by_cases ht' : t ≤ (p.time : ℝ)
  · exact hpos t ⟨le_of_not_ge ht, ht'⟩
  rw [hp.2 t (le_of_not_ge ht')]
  exact hpos _ ⟨dur_nonneg p, le_rfl⟩

private noncomputable def pieceWord (p : Piece (X := X) linear) : Word X linear := by
  have hg := p.property.2.2.2
  have hp := clamped_piece p
  refine ⟨p.val, p.property.1, hp.1, hp.2, good_nonneg p.property.1 hp hg, ?_⟩
  exact ⟨∅, fun t ht _ => hg.1 t ht,
    fun hl a b ha hab hb _ => (good_restrict hg ha hb hab.le).2 hl⟩

private theorem join_cont {p q : Curve X} (hp : Continuous p.path)
    (hq : Continuous q.path) (hqc : Clamped q) : Continuous (p.join q).path := by
  change Continuous (fun t : ℝ => if t ≤ (p.time : ℝ) then p.path t
    else p.path p.time + q.path (t - p.time))
  apply hp.if_le (continuous_const.add (hq.comp (continuous_id.sub continuous_const)))
    continuous_id continuous_const
  intro t h
  change t = (p.time : ℝ) at h
  change p.path t = p.path p.time + q.path (t - p.time)
  rw [h, sub_self, hqc.1 0 le_rfl, add_zero]

private theorem join_regular {p q : Curve X} (hp : Regular linear p)
    (hq : Regular linear q) (hqc : Clamped q) : Regular linear (p.join q) := by
  classical
  rcases hp with ⟨A, hAd, hAa⟩
  rcases hq with ⟨B, hBd, hBa⟩
  let P : ℝ := p.time
  let Q : ℝ := q.time
  let C := insert P (A ∪ B.image (fun s => P + s))
  refine ⟨C, ?_, ?_⟩
  · intro t ht hC
    have ht' : t ∈ Ioo 0 (P + Q) := ht
    have htP : t ≠ P := fun h => hC (by simp [C, h])
    rcases lt_or_gt_of_ne htP with htP | htP
    · have hAt : t ∉ A := fun h => hC (by simp [C, h])
      obtain ⟨v, hv, hd⟩ := hAd t ⟨ht'.1, htP⟩ hAt
      refine ⟨v, hv, hd.congr_of_eventuallyEq ?_⟩
      filter_upwards [Iio_mem_nhds htP] with s hs
      exact join_left _ _ (le_of_lt hs)
    · have hBt : t - P ∉ B := by
        intro h
        apply hC
        have hm : P + (t - P) ∈ B.image (fun s => P + s) := Finset.mem_image_of_mem _ h
        rw [show P + (t - P) = t by ring] at hm
        exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr hm))
      obtain ⟨v, hv, hd⟩ := hBd (t - P) ⟨by linarith, by linarith [ht'.2]⟩ hBt
      refine ⟨v, hv, ?_⟩
      apply ((HasDerivAt.comp_sub_const t P hd).const_add (p.path p.time)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds htP] with s hs
      exact join_right _ _ hqc (le_of_lt hs)
  · intro hl a b ha hab hb hcuts
    change b ≤ P + Q at hb
    have hP : P ∉ Ioo a b := hcuts P (by simp [C])
    by_cases hleft : b ≤ P
    · obtain ⟨v, hv⟩ := hAa hl a b ha hab hleft
        (fun c hc => hcuts c (by simp [C, hc]))
      refine ⟨v, fun t ht => ?_⟩
      rw [join_left _ _ (ht.2.trans hleft), join_left _ _ (hab.le.trans hleft)]
      exact hv t ht
    · have hright : P ≤ a := le_of_not_gt (fun h => hP ⟨h, lt_of_not_ge hleft⟩)
      obtain ⟨v, hv⟩ := hBa hl (a - P) (b - P) (by linarith) (by linarith) (by linarith) (by
        intro c hc hmem
        have hm := Finset.mem_image_of_mem (fun s => P + s) hc
        apply hcuts (P + c) (Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr hm)))
        exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)
      refine ⟨v, fun t ht => ?_⟩
      rw [join_right _ _ hqc (hright.trans ht.1), join_right _ _ hqc hright,
        hv (t - P) ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        add_assoc, show t - P - (a - P) = t - a by ring]

private noncomputable def wordMul (p q : Word X linear) : Word X linear := by
  have hp := clamped_word p
  have hq := clamped_word q
  refine ⟨p.val.join q.val, join_cont p.property.1 q.property.1 hq,
    (join_clamped hp hq).1, (join_clamped hp hq).2, ?_, ?_⟩
  · intro t x
    by_cases h : t ≤ (p.val.time : ℝ)
    · rw [join_left _ _ h]
      exact p.property.2.2.2.1 t x
    rw [join_right _ _ hq (le_of_not_ge h)]
    exact add_nonneg (p.property.2.2.2.1 _ x) (q.property.2.2.2.1 _ x)
  · exact join_regular p.property.2.2.2.2 q.property.2.2.2.2 hq

private def wordOne : Word X linear := by
  refine ⟨Curve.empty X, continuous_const, empty_clamped.1, empty_clamped.2,
    fun _ _ => le_rfl, ∅, ?_, ?_⟩
  · intro t ht _
    exact False.elim (lt_asymm ht.1 ht.2)
  · intro _ a b ha hab hb _
    exact False.elim (lt_irrefl (0 : ℝ) (ha.trans_lt (hab.trans_le hb)))

private noncomputable def wordMonoid : Monoid (Word X linear) where
  one := wordOne
  mul := wordMul
  one_mul p := Subtype.ext (empty_join p.val (clamped_word p))
  mul_one p := Subtype.ext (join_empty p.val (clamped_word p))
  mul_assoc p q r := Subtype.ext (join_assoc p.val q.val r.val
    (clamped_word p) (clamped_word q) (clamped_word r))

private theorem slice_decompose {f : ℝ → Space X} (hf : Continuous f) (C : Finset ℝ)
    {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ c d, a ≤ c → c < d → d ≤ b →
      (∀ z ∈ C, z ∉ Ioo c d) → GoodOn linear f c d) :
    ∃ ps : List (Piece (X := X) linear), curves ps = slice f a b hab := by
  classical
  induction C using Finset.induction_on generalizing a b with
  | empty =>
    rcases hab.eq_or_lt with rfl | hlt
    · exact ⟨[], (zero_curve (slice_clamped _ _) (NNReal.eq (sub_self _))).symm⟩
    · let p := slicedPiece hf hab (hg a b le_rfl hlt le_rfl (by simp))
      exact ⟨[p], join_empty p.val (clamped_piece p)⟩
  | @insert z C hz ih =>
    by_cases hz' : z ∈ Ioo a b
    · obtain ⟨ps, hps⟩ := ih hz'.1.le (by
        intro c d hac hcd hdz hc
        apply hg c d hac hcd (hdz.trans hz'.2.le)
        intro w hw hw'
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact (not_lt_of_ge hdz) hw'.2
        exact hc w hw hw')
      obtain ⟨qs, hqs⟩ := ih hz'.2.le (by
        intro c d hzc hcd hdb hc
        apply hg c d (hz'.1.le.trans hzc) hcd hdb
        intro w hw hw'
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact (not_lt_of_ge hzc) hw'.1
        exact hc w hw hw')
      exact ⟨ps ++ qs, by rw [curves_append, hps, hqs, slice_join]⟩
    · apply ih hab
      intro c d hac hcd hdb hc
      apply hg c d hac hcd hdb
      intro w hw hw'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hz' ⟨hac.trans_lt hw'.1, hw'.2.trans_le hdb⟩
      exact hc w hw hw'

private theorem word_decompose (p : Word X linear) :
    ∃ ps : List (Piece (X := X) linear), curves ps = p.val := by
  obtain ⟨C, hCd, hCa⟩ := p.property.2.2.2.2
  obtain ⟨ps, hp⟩ := slice_decompose (linear := linear) p.property.1 C (dur_nonneg p.val) (by
    intro a b ha hab hb hcuts
    exact ⟨fun t ht => hCd t ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
      (fun h => hcuts t h ht), fun h => hCa h a b ha hab hb hcuts⟩)
  exact ⟨ps, hp.trans (slice_full (clamped_word p))⟩

noncomputable local instance activeWordMonoid : Monoid (Word X linear) := wordMonoid

private theorem val_mul (p q : Word X linear) : (p * q).val = p.val.join q.val := rfl

private theorem val_one : (1 : Word X linear).val = Curve.empty X := rfl

private noncomputable def presentedToWord : Presented X linear →* Word X linear :=
  PresentedMonoid.lift pieceWord (by
    intro a b h
    apply Subtype.ext
    cases h with
    | zero p hp =>
      simp only [map_one, FreeMonoid.lift_eval_of, val_one]
      change p.val = Curve.empty X
      exact zero_curve (clamped_piece p) hp
    | cut p l r s hs ht hl hr =>
      simp only [map_mul, FreeMonoid.lift_eval_of, val_mul]
      change p.val = l.val.join r.val
      rw [hl, hr, slice_join, slice_full (clamped_piece p)])

private theorem presentedToWord_of (p : Piece (X := X) linear) :
    presentedToWord (PresentedMonoid.of (CutRelation X linear) p) = pieceWord p :=
  PresentedMonoid.lift_of _ _

private theorem generators_eval (ps : List (Piece (X := X) linear)) :
    (presentedToWord (generators ps)).val = curves ps := by
  induction ps with
  | nil => exact congrArg Subtype.val presentedToWord.map_one
  | cons p ps ih =>
    simp only [generators, curves, map_mul, val_mul, presentedToWord_of, ih]
    rfl

private theorem generators_mk (ps : List (Piece (X := X) linear)) :
    PresentedMonoid.mk (CutRelation X linear) (FreeMonoid.ofList ps) = generators ps := by
  induction ps with
  | nil => exact map_one _
  | cons p ps ih =>
    rw [FreeMonoid.ofList_cons, map_mul, ih]
    rfl

private theorem generators_surj : Function.Surjective (generators (X := X) (linear := linear)) := by
  intro p
  obtain ⟨a, rfl⟩ : ∃ a, PresentedMonoid.mk (CutRelation X linear) a = p :=
    Quotient.exists_rep p
  exact ⟨FreeMonoid.toList a, by rw [← generators_mk]; exact congrArg _ (FreeMonoid.ofList.apply_symm_apply a)⟩

private theorem presentedToWord_bij : Function.Bijective
    (presentedToWord (X := X) (linear := linear)) := by
  constructor
  · intro a b h
    obtain ⟨ps, rfl⟩ := generators_surj a
    obtain ⟨qs, rfl⟩ := generators_surj b
    apply common_refinement
    simpa only [generators_eval] using congrArg Subtype.val h
  · intro p
    obtain ⟨ps, hps⟩ := word_decompose p
    exact ⟨generators ps, Subtype.ext ((generators_eval ps).trans hps)⟩

private noncomputable def axisPiece (x : X) : Piece (X := X) linear := by
  classical
  refine slicedPiece (f := fun s : ℝ => s • axis x)
    (continuous_id.smul continuous_const) (show (0 : ℝ) ≤ 1 by norm_num)
    ⟨?_, ?_⟩
  · intro t _
    refine ⟨axis x, ⟨?_, ?_⟩, ?_⟩
    · intro y
      simp only [axis]
      split <;> norm_num
    · simp [axis, eq_comm]
    · have h := (hasDerivAt_id t).smul_const (axis x)
      rw [one_smul] at h
      exact h
  · intro _
    refine ⟨axis x, fun t _ => ?_⟩
    change t • axis x = (0 : ℝ) • axis x + (t - 0) • axis x
    rw [zero_smul, zero_add, sub_zero]

private theorem axisPiece_time (x : X) : (axisPiece (linear := linear) x).val.time = 1 := by
  apply NNReal.eq
  change (1 : ℝ) - 0 = 1
  exact sub_zero (1 : ℝ)

private theorem axisPiece_path (x : X) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (axisPiece (linear := linear) x).val.path t = t • axis x := by
  change (slice (fun s : ℝ => s • axis x) 0 1 zero_le_one).path t = _
  rw [slice_inside _ _ (by rwa [sub_zero])]
  change (0 + t) • axis x - (0 : ℝ) • axis x = t • axis x
  rw [zero_add, zero_smul, sub_zero]

private theorem axisPiece_injective : Function.Injective (axisPiece (X := X) (linear := linear)) := by
  classical
  intro x y h
  have ht : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h' := congrArg (fun p : Piece (X := X) linear => p.val.path 1) h
  change (axisPiece (linear := linear) x).val.path 1 =
    (axisPiece (linear := linear) y).val.path 1 at h'
  rw [axisPiece_path _ _ ht, axisPiece_path _ _ ht, one_smul, one_smul] at h'
  by_contra hxy
  have hh := congrFun h' x
  simp [axis, Ne.symm hxy] at hh

private noncomputable def axisHom : FreeMonoid X →* Word X linear :=
  FreeMonoid.lift (fun x => pieceWord (axisPiece x))

private theorem axisHom_of (x : X) :
    axisHom (linear := linear) (FreeMonoid.of x) = pieceWord (axisPiece x) :=
  FreeMonoid.lift_eval_of _ _

private theorem axisHom_eval (xs : List X) :
    (axisHom (linear := linear) (FreeMonoid.ofList xs)).val = curves (xs.map (axisPiece (linear := linear))) := by
  induction xs with
  | nil => rw [FreeMonoid.ofList_nil, map_one]; rfl
  | cons x xs ih => rw [FreeMonoid.ofList_cons, map_mul, axisHom_of, val_mul, ih]; rfl

private theorem axis_duration (x : X) (xs : List X) :
    1 ≤ ((curves ((x :: xs).map (axisPiece (linear := linear)))).time : ℝ) := by
  change 1 ≤ (((axisPiece (linear := linear) x).val.join (curves (xs.map (axisPiece (linear := linear))))).time : ℝ)
  rw [join_time, axisPiece_time]
  exact le_add_of_nonneg_right (dur_nonneg (curves (xs.map (axisPiece (linear := linear)))))

private theorem axis_lists (xs ys : List X)
    (h : curves (xs.map (axisPiece (linear := linear))) = curves (ys.map (axisPiece (linear := linear)))) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have ht := axis_duration (linear := linear) y ys
      rw [← h] at ht
      exact False.elim (by change (1 : ℝ) ≤ 0 at ht; linarith)
  | cons x xs ih =>
    cases ys with
    | nil =>
      have ht := axis_duration (linear := linear) x xs
      rw [h] at ht
      exact False.elim (by change (1 : ℝ) ≤ 0 at ht; linarith)
    | cons y ys =>
      change (axisPiece (linear := linear) x).val.join (curves (xs.map (axisPiece (linear := linear)))) =
        (axisPiece (linear := linear) y).val.join (curves (ys.map (axisPiece (linear := linear)))) at h
      have hh := heads_eq (clamped_piece (axisPiece (linear := linear) x))
        (clamped_piece (axisPiece (linear := linear) y))
        ((axisPiece_time x).trans (axisPiece_time y).symm) h
      have hxy := axisPiece_injective (Subtype.ext hh)
      subst y
      exact congrArg (List.cons x) (ih ys (join_cancel (curves_clamped _) (curves_clamped _) h))

private theorem axisHom_injective : Function.Injective (axisHom (X := X) (linear := linear)) := by
  intro u v h
  obtain ⟨xs, rfl⟩ := FreeMonoid.ofList.surjective u
  obtain ⟨ys, rfl⟩ := FreeMonoid.ofList.surjective v
  apply congrArg FreeMonoid.ofList
  apply axis_lists (linear := linear)
  simpa only [axisHom_eval] using congrArg Subtype.val h

private theorem word_ext_iff (p q : Word X linear) : p = q ↔
    p.val.time = q.val.time ∧ ∀ t ∈ Icc 0 (p.val.time : ℝ), p.val.path t = q.val.path t := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ _ => rfl⟩
  · rintro ⟨ht, h⟩
    exact Subtype.ext (curve_ext (clamped_word p) (clamped_word q) ht h)

private theorem extend_interval (p : Curve X) (hp : IntervalAdmissible linear p) :
    ∃ q : Word X linear, q.val.time = p.time ∧
      ∀ t ∈ Icc 0 (p.time : ℝ), q.val.path t = p.path t := by
  obtain ⟨hc, hz, hn, C, hd, ha⟩ := hp
  let q := slice p.path 0 p.time (dur_nonneg p)
  have htime : q.time = p.time := NNReal.eq (sub_zero _)
  have hcl := slice_clamped p.path (dur_nonneg p)
  have hpath (t : ℝ) (ht : t ∈ Icc 0 (p.time : ℝ)) : q.path t = p.path t := by
    dsimp [q]
    rw [slice_inside _ _ (by rwa [sub_zero]), zero_add, hz, sub_zero]
  let c : ℝ → ℝ := fun t => max 0 (min (p.time : ℝ) t)
  have hcc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hmem (t : ℝ) : c t ∈ Icc 0 (p.time : ℝ) :=
    ⟨le_max_left _ _, max_le (dur_nonneg p) (min_le_left _ _)⟩
  have hform (t : ℝ) : q.path t = p.path (c t) := by
    simp [q, slice, c, hz]
  have hqc : Continuous q.path := by
    rw [show q.path = p.path ∘ c from funext hform]
    exact hc.comp_continuous hcc hmem
  have hqn (t : ℝ) (x : X) : 0 ≤ q.path t x := by
    rw [hform]
    exact hn _ (hmem _) x
  have hqr : Regular linear q := by
    refine ⟨C, ?_, ?_⟩
    · intro t ht hC
      rw [htime] at ht
      obtain ⟨v, hv, hvd⟩ := hd t ht hC
      have hi := Ioo_mem_nhds ht.1 ht.2
      refine ⟨v, hv, (hvd.hasDerivAt (Filter.mem_of_superset hi Ioo_subset_Icc_self)).congr_of_eventuallyEq ?_⟩
      filter_upwards [hi] with s hs
      exact hpath s (Ioo_subset_Icc_self hs)
    · intro hl a b h₀ hab hb hc
      rw [htime] at hb
      obtain ⟨v, hv⟩ := ha hl a b h₀ hab hb hc
      refine ⟨v, fun t ht => ?_⟩
      rw [hpath t ⟨h₀.trans ht.1, ht.2.trans hb⟩, hpath a ⟨h₀, hab.le.trans hb⟩]
      exact hv t ht
  exact ⟨⟨q, hqc, hcl.1, hcl.2, hqn, hqr⟩, htime, hpath⟩

private theorem restrict_word (p : Word X linear) : IntervalAdmissible linear p.val := by
  obtain ⟨hc, h₀, _, hn, C, hd, ha⟩ := p.property
  refine ⟨hc.continuousOn, h₀ 0 le_rfl, fun t _ => hn t, C, ?_, ha⟩
  intro t ht hC
  obtain ⟨v, hv, hdv⟩ := hd t ht hC
  exact ⟨v, hv, hdv.hasDerivWithinAt⟩

noncomputable local instance modelsMonoidal : MonoidalCategory (PieceModels X linear) :=
  monoidalOfHasFiniteCoproducts _

private noncomputable def initialModel : Mon (PieceModels X linear) := Mon.trivial _

private theorem initial_structure_bij :
    Function.Bijective (initialModel (X := X) (linear := linear)).X.hom.hom := by
  let I := initialModel (X := X) (linear := linear)
  have hI : IsInitial I.X := initialIsInitial
  let e := hI.uniqueUpToIso (Under.mkIdInitial (X := MonCat.of (Presented X linear)))
  have hi : e.inv.right = I.X.hom := by
    have h := Under.w e.inv
    change 𝟙 _ ≫ e.inv.right = I.X.hom at h
    simpa only [Category.id_comp] using h
  have h₁ := Under.w e.hom
  change I.X.hom ≫ e.hom.right = 𝟙 _ at h₁
  have h₂ := congrArg (fun f : I.X ⟶ I.X => f.right) e.hom_inv_id
  change e.hom.right ≫ e.inv.right = 𝟙 _ at h₂
  rw [hi] at h₂
  have hl : Function.LeftInverse e.hom.right.hom I.X.hom.hom := by
    intro x
    exact congrArg (fun f : MonCat.of (Presented X linear) ⟶ _ => f.hom x) h₁
  have hr : Function.RightInverse e.hom.right.hom I.X.hom.hom := by
    intro x
    exact congrArg (fun f : I.X.right ⟶ I.X.right => f.hom x) h₂
  exact ⟨hl.injective, hr.surjective⟩

end ContinuousWordProof

open ContinuousWordProof in
theorem OMA.solution : type_of% @OMA.S_mo_283072.main := by
  intro X _ linear
  letI := modelsMonoidal (X := X) (linear := linear)
  letI := activeWordMonoid (X := X) (linear := linear)
  let I := initialModel (X := X) (linear := linear)
  let r : Presented X linear ≃* I.X.right := MulEquiv.ofBijective I.X.hom.hom initial_structure_bij
  let e : Presented X linear ≃* Word X linear :=
    MulEquiv.ofBijective presentedToWord presentedToWord_bij
  refine ⟨I, wordMonoid, ?_, fun _ _ => rfl, rfl, ?_, ?_, ?_, word_ext_iff,
    extend_interval, restrict_word⟩
  · intro M
    letI : Unique (I ⟶ M) := Mon.uniqueHomFromTrivial M
    exact ⟨default, trivial, fun _ _ => Subsingleton.elim _ _⟩
  · refine ⟨r.symm.trans e, fun p => ?_⟩
    change (e (r.symm (r (PresentedMonoid.of (CutRelation X linear) p)))).val = p.val
    rw [MulEquiv.symm_apply_apply]
    exact congrArg Subtype.val (presentedToWord_of p)
  · intro M f hf
    let l := PresentedMonoid.lift f hf
    refine ⟨l.comp r.symm.toMonoidHom, ?_, ?_⟩
    · intro p
      change l (r.symm (r (PresentedMonoid.of (CutRelation X linear) p))) = f p
      rw [MulEquiv.symm_apply_apply]
      exact PresentedMonoid.lift_of f hf
    · intro k hk
      have he : k.comp r.toMonoidHom = l := by
        apply PresentedMonoid.ext
        intro p
        exact (hk p).trans (PresentedMonoid.lift_of f hf).symm
      ext x
      have hh := DFunLike.congr_fun he (r.symm x)
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] using hh
  · refine ⟨axisHom, axisHom_injective, fun x => ?_⟩
    rw [axisHom_of]
    exact ⟨axisPiece_time (linear := linear) x, axisPiece_path (linear := linear) x⟩
