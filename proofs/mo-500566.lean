import OMAStatements.S_mo_500566
import Mathlib

/-!
The rank counter has an explicit invariant. It is the minimum of the
scan pointer and the cut before the first old character larger than
the input. Both quantities are ordinal indices. The invariant satisfies
the increment and limit rules, and gives the correct insertion index.

Swapping two unqueried input positions gives the lower bound. For the
clock, every strict initial segment ending during row i uses only the
input positions through i and finitely many labels. This cardinality
bound avoids any assumption of regularity.
-/

open Ordinal Cardinal OMA.S_mo_500566
noncomputable section
namespace Sorting
universe u
variable {A B : Type u} [LinearOrder A] [LinearOrder B] [WellFoundedLT A] [WellFoundedLT B]

variable {X : Type u} [LinearOrder X] [WellFoundedLT X]

private lemma pless {z w : WithTop X} : ptr z < ptr w ↔ z < w :=
  typein_lt_typein (α := WithTop X) LT.lt

private lemma ple {z w : WithTop X} : ptr z ≤ ptr w ↔ z ≤ w := by
  rw [← not_lt, pless, not_lt]

private lemma earlier {z : WithTop X} {o : Ordinal.{u}} (ho : o < ptr z) :
    ∃ j : X, (j : WithTop X) < z ∧ ptr (j : WithTop X) = o := by
  obtain ⟨w,hw⟩ := typein_surj (α := WithTop X) LT.lt (ho.trans (typein_lt_type LT.lt z))
  have hz : w < z := pless.mp (by rw [← hw] at ho; exact ho)
  obtain ⟨j,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hz)
  exact ⟨j,hz,hw⟩

private theorem index_rule (z : WithTop X) :
    IsLUB (writes z (fun p : X => Order.succ (ptr (p : WithTop X)))) (ptr z) := by
  constructor
  · rintro _ ⟨p,hp,rfl⟩
    exact Order.succ_le_iff.mpr (pless.mpr hp)
  · intro t ht
    apply le_of_not_gt
    intro h
    obtain ⟨p,hp,rfl⟩ := earlier h
    exact (Order.lt_succ _).not_ge (ht ⟨p,hp,rfl⟩)

omit [WellFoundedLT A] in
private lemma cut_exists (x : A ≃ B) (i : A) :
    ∃ r : WithTop (Row x i), ∀ p : Row x i, (p : WithTop (Row x i)) < r ↔ p.val < x i := by
  let s : Set (WithTop (Row x i)) := {z | ∀ p : Row x i, ↑p = z → x i ≤ p.val}
  have hs : s.Nonempty := ⟨⊤, fun p hp => (WithTop.coe_lt_top p).ne hp |>.elim⟩
  let r := wellFounded_lt.min s hs
  have hr : r ∈ s := wellFounded_lt.min_mem s hs
  refine ⟨r, fun p => ⟨?_,?_⟩⟩
  · intro hp
    by_contra! hh
    have hm : (p : WithTop (Row x i)) ∈ s := by
      intro q hq
      rw [WithTop.coe_injective hq]
      exact hh
    exact wellFounded_lt.not_lt_min s hm hp
  · intro hp
    apply lt_of_not_ge
    intro h
    obtain ⟨q,hq⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top
      (WithTop.coe_lt_top p).ne h)
    rw [← hq] at h
    exact hp.not_ge ((hr q hq).trans (WithTop.coe_le_coe.mp h : q ≤ p))

omit [WellFoundedLT A] in
private lemma scan_ok (x : A ≃ B) (i : A)
    {r : WithTop (Row x i)}
    (hcut : ∀ p : Row x i, (p : WithTop (Row x i)) < r ↔ p.val < x i) :
    Scan x i (fun z => min (ptr z) (ptr r)) := by
  refine ⟨fun _ _ h => min_le_min (ple.mpr h) le_rfl, fun z => ⟨index_rule z, ?_⟩⟩
  constructor
  · rintro _ ⟨p,hp,rfl⟩
    dsimp only
    split
    next h =>
      apply Order.succ_le_iff.mpr
      exact lt_of_le_of_lt (min_le_left _ _) (lt_min (pless.mpr hp) (pless.mpr ((hcut p).mpr h)))
    next =>
      exact min_le_min (pless.mpr hp).le le_rfl
  · intro t ht
    apply le_of_not_gt
    intro h
    obtain ⟨hz,hr⟩ := lt_min_iff.mp h
    obtain ⟨p,hp,rfl⟩ := earlier hz
    have hyes := (hcut p).mp (pless.mp hr)
    apply (Order.lt_succ (ptr (p : WithTop (Row x i)))).not_ge
    apply ht
    refine ⟨p,hp,?_⟩
    dsimp only
    rw [if_pos hyes, min_eq_left hr.le]

omit [WellFoundedLT A] in
private theorem rank_ex (x : A ≃ B) (i : A) :
    ∃ c : WithTop (Row x i) → Ordinal.{u}, Scan x i c ∧
      c ⊤ ≤ ptr (⊤ : WithTop (Row x i)) ∧
      ∀ b, leftOf x i (c ⊤) b ↔ x.symm b < i ∧ b < x i := by
  obtain ⟨r,hr⟩ := cut_exists x i
  refine ⟨_,scan_ok x i hr,min_le_left _ _,fun b => ?_⟩
  rw [min_eq_right (ple.mpr le_top)]
  constructor
  · rintro ⟨p,rfl,hp⟩
    exact ⟨p.property,(hr p).mp (pless.mp hp)⟩
  · rintro ⟨h,hb⟩
    exact ⟨⟨b,h⟩, rfl, pless.mpr ((hr ⟨b,h⟩).mpr hb)⟩

omit [WellFoundedLT A] in
private lemma has_place (x : A ≃ B) (i : A) (r : Ordinal.{u}) (b : B) :
    (place x i r).has b ↔ x.symm b ≤ i := by
  change ((x.symm b : WithTop A) < i ∨ b = x i) ↔ _
  rw [WithTop.coe_lt_coe, ← x.symm_apply_eq, le_iff_lt_or_eq]

omit [WellFoundedLT A] in
private lemma before_place (x : A ≃ B) (i : A) (r : Ordinal.{u})
    (hr : ∀ b, leftOf x i r b ↔ x.symm b < i ∧ b < x i) (b c : B) :
    (place x i r).before b c ↔ x.symm b ≤ i ∧ x.symm c ≤ i ∧ b < c := by
  simp only [place, initial, WithTop.coe_lt_coe, hr]
  constructor
  · rintro (⟨hb,hc,hbc⟩|⟨rfl,hb,hbc⟩|⟨rfl,hc,hbc⟩)
    · exact ⟨hb.le,hc.le,hbc⟩
    · exact ⟨hb.le,by simp,hbc⟩
    · have hne : c ≠ x i := fun h => hc.ne (x.symm_apply_eq.mpr h)
      exact ⟨by simp,hc.le,lt_of_le_of_ne (le_of_not_gt (fun h => hbc ⟨hc,h⟩)) hne.symm⟩
  · rintro ⟨hb,hc,hbc⟩
    rcases hb.eq_or_lt with h|h
    · have he := x.symm_apply_eq.mp h
      have hc' : x.symm c < i := lt_of_le_of_ne hc (fun ht =>
        hbc.ne (he.trans (x.symm_apply_eq.mp ht).symm))
      exact Or.inr (Or.inr ⟨he,hc',fun ht => hbc.not_gt (by rw [he]; exact ht.2)⟩)
    · rcases hc.eq_or_lt with h'|h'
      · have he := x.symm_apply_eq.mp h'
        exact Or.inr (Or.inl ⟨he,h,by rwa [← he]⟩)
      · exact Or.inl ⟨h,h',hbc⟩

theorem insertion (x : A ≃ B) : ∃ count, Trace x count := by
  choose count hc hbound hleft using rank_ex x
  refine ⟨count, fun i => ⟨hc i,hbound i⟩, fun z => ⟨index_rule z,?_,?_⟩, ?_, ?_⟩
  · intro b
    constructor
    · intro hb
      refine ⟨x.symm b,hb,?_⟩
      intro k hk _
      exact (has_place x k _ b).mpr hk
    · rintro ⟨j,hj,h⟩
      have he := (has_place x j _ b).mp (h j le_rfl hj)
      exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr he) hj
  · intro b c
    constructor
    · rintro ⟨hb,hc',hbc⟩
      have hm : (↑(max (x.symm b) (x.symm c)) : WithTop A) < z := by
        rcases le_total (x.symm b) (x.symm c) with h|h
        · rwa [max_eq_right h]
        · rwa [max_eq_left h]
      refine ⟨_,hm,?_⟩
      intro k hk _
      exact (before_place _ k _ (hleft k) b c).mpr
        ⟨(le_max_left _ _).trans hk,(le_max_right _ _).trans hk,hbc⟩
    · rintro ⟨j,hj,h⟩
      obtain ⟨hb,hc',hbc⟩ := (before_place _ j _ (hleft j) b c).mp (h j le_rfl hj)
      exact ⟨lt_of_le_of_lt (WithTop.coe_le_coe.mpr hb) hj,
        lt_of_le_of_lt (WithTop.coe_le_coe.mpr hc') hj,hbc⟩
  · exact fun b => WithTop.coe_lt_top _
  · exact fun b c => ⟨fun h => h.2.2, fun h => ⟨WithTop.coe_lt_top _,WithTop.coe_lt_top _,h⟩⟩

omit [WellFoundedLT A] [WellFoundedLT B] in
theorem full (x : A ≃ B) : Certifies x (query x) := by
  intro y hy
  have help (i j : A) (h : i < j) : x i < x j ↔ y i < y j := by
    let p : Pairs x := ⟨toLex (j,x i), by simpa using h⟩
    simpa [query,p] using hy p
  intro i j
  rcases lt_trichotomy i j with h|h|h
  · exact help i j h
  · simp [h]
  · have hx := x.injective.ne h.ne
    have hy' := y.injective.ne h.ne
    exact ⟨fun he => lt_of_le_of_ne (le_of_not_gt
      (fun ht => he.not_gt ((help j i h).mpr ht))) hy'.symm,
      fun he => lt_of_le_of_ne (le_of_not_gt
      (fun ht => he.not_gt ((help j i h).mp ht))) hx.symm⟩

theorem comparisons_emb (x : A ≃ B) (k : ℕ) (hk : 0 < k) :
    typeLT (Pairs x) ≤ typeLT (Clock x k) := by
  let f : Pairs x → Clock x k := fun p =>
    ⟨toLex ((ofLex p.val).1, toLex (↑(ofLex p.val).2,⟨0,hk⟩)), by
      intro b hb
      change (↑(ofLex p.val).2 : WithTop B) = ↑b at hb
      rw [← WithTop.coe_injective hb]
      exact p.property⟩
  have hf : StrictMono f := by
    intro i j h
    change (f i).val < (f j).val
    apply Prod.Lex.lt_iff.mpr
    rcases Prod.Lex.lt_iff.mp (show i.val < j.val from h) with he|⟨he,hg⟩
    · exact .inl he
    · exact .inr ⟨he,Prod.Lex.lt_iff.mpr (.inl (WithTop.coe_lt_coe.mpr hg))⟩
  exact (OrderEmbedding.ofStrictMono f hf).ltEmbedding.ordinal_type_le


variable [Infinite A]

omit [Infinite A] in
theorem low (x : A ≃ B) (k : ℕ) (hk : 0 < k) : typeLT A ≤ typeLT (Clock x k) := by
  let f : A → Clock x k := fun a =>
    ⟨toLex (a, toLex (⊤, ⟨0, hk⟩)), fun b h => by simp at h⟩
  have hf : StrictMono f := by
    intro i j hij
    exact (show (f i).val < (f j).val from Prod.Lex.lt_iff.mpr (.inl hij))
  exact (OrderEmbedding.ofStrictMono f hf).ltEmbedding.ordinal_type_le

omit [Infinite A] in
theorem high (x : A ≃ B) (k : ℕ) : typeLT (Clock x k) ≤ typeLT (Frame A B k) := by
  let f : Clock x k → Frame A B k := Subtype.val
  have hf : StrictMono f := fun _ _ h => h
  exact (OrderEmbedding.ofStrictMono f hf).ltEmbedding.ordinal_type_le

omit [LinearOrder B] [WellFoundedLT A] [WellFoundedLT B] in
theorem size_upper (x : A ≃ B) (k : ℕ) : #(Clock x k) ≤ #A := by
  have ha := aleph0_le_mk A
  apply (mk_subtype_le _).trans
  change #(A × (Option B × Fin k)) ≤ #A
  simp only [mk_prod, mk_option, mk_fin, Cardinal.lift_id, Cardinal.lift_natCast, Cardinal.lift_uzero, ← mk_congr x]
  rw [add_eq_left ha (one_lt_aleph0.le.trans ha)]
  exact (mul_le_mul' le_rfl ((mul_le_mul' le_rfl (natCast_lt_aleph0.le.trans ha)).trans
    (Cardinal.mul_eq_self ha).le)).trans (Cardinal.mul_eq_self ha).le

omit [WellFoundedLT B] in
theorem prefix_lt (x : A ≃ B) (k : ℕ) (h : (#A).ord = typeLT A) (z : Clock x k) :
    #{y : Clock x k // y < z} < #A := by
  let a := (ofLex z.val).1
  let D := {b : B // x.symm b < a}
  have ha := aleph0_le_mk A
  have ht := mk_Iio_lt a h
  have hs : #D < #A := by
    let f : D → Set.Iio a := fun b => ⟨x.symm b, b.property⟩
    exact (mk_le_of_injective (f := f) (by
      intro i j e
      exact Subtype.ext (x.symm.injective (congrArg Subtype.val e)))).trans_lt ht
  have hi : #(Set.Iic a) < #A := by
    rw [show Set.Iic a = insert a (Set.Iio a) by ext b; simp [le_iff_eq_or_lt]]
    exact mk_insert_le.trans_lt (Cardinal.add_lt_of_lt ha ht (one_lt_aleph0.trans_le ha))
  let f : Set.Iic a × (WithTop D × Fin k) → Frame A B k :=
    fun t => toLex (t.1.val, toLex (WithTop.map Subtype.val t.2.1, t.2.2))
  have mem : ∀ y : {y : Clock x k // y < z}, ∃ t, f t = y.val.val := by
    rintro ⟨⟨w, hw⟩, hy⟩
    have hwa : (ofLex w).1 ≤ a := Prod.Lex.monotone_fst w z.val (le_of_lt hy)
    let i : Set.Iic a := ⟨_, hwa⟩
    let j := (ofLex (ofLex w).2).2
    have : ∃ d : WithTop D, WithTop.map Subtype.val d = (ofLex (ofLex w).2).1 := by
      generalize he : (ofLex (ofLex w).2).1 = r
      induction r with
      | top => exact ⟨⊤, rfl⟩
      | coe b => exact ⟨↑(⟨b, (hw b he).trans_le hwa⟩ : D), rfl⟩
    obtain ⟨d, hd⟩ := this
    exact ⟨(i,d,j), by change toLex (_, toLex (WithTop.map Subtype.val d, j)) = w; rw [hd]; rfl⟩
  choose g hg using mem
  have inj : Function.Injective g := by
    intro i j he
    exact Subtype.ext (Subtype.ext ((hg i).symm.trans ((congrArg f he).trans (hg j))))
  apply (mk_le_of_injective inj).trans_lt
  change #(Set.Iic a × (Option D × Fin k)) < #A
  simp only [mk_prod, mk_option, mk_fin, Cardinal.lift_id, Cardinal.lift_natCast, Cardinal.lift_uzero]
  exact Cardinal.mul_lt_of_lt ha hi (Cardinal.mul_lt_of_lt ha
    (Cardinal.add_lt_of_lt ha hs (one_lt_aleph0.trans_le ha)) (natCast_lt_aleph0.trans_le ha))

theorem clock (x : A ≃ B) (k : ℕ) (hk : 0 < k) :
    typeLT A ≤ typeLT (Clock x k) ∧ typeLT (Clock x k) ≤ typeLT (Frame A B k) ∧
    #(Clock x k) = #A ∧ ((#A).ord = typeLT A → typeLT (Clock x k) = typeLT A) := by
  have hl := low x k hk
  refine ⟨hl, high x k, le_antisymm (size_upper x k) ?_, fun h => le_antisymm ?_ hl⟩
  · have u := Ordinal.card_le_card hl
    rw [card_type,card_type] at u
    exact u
  · by_contra! hu
    obtain ⟨z, hz⟩ := typein_surj _ hu
    have hp := prefix_lt x k h z
    rw [← card_typein z, hz, ← h, Cardinal.card_ord] at hp
    exact lt_irrefl _ hp

variable {T : Type u}

omit [WellFoundedLT A] [WellFoundedLT B] in
theorem comparisons {x : A ≃ B} {q : T → A × A} (h : Certifies x q) :
    Cardinal.mk A ≤ Cardinal.mk T := by
  classical
  by_contra! hsmall
  -- Even after adding one arbitrary position, the queried endpoints cannot
  -- exhaust A. Use that extra slot to exclude the first missing position.
  have hcard : Cardinal.mk (Option (T ⊕ T)) < Cardinal.mk A := by
    rw [Cardinal.mk_option, Cardinal.mk_sum, Cardinal.lift_id]
    have ha := Cardinal.aleph0_le_mk A
    exact Cardinal.add_lt_of_lt ha (Cardinal.add_lt_of_lt ha hsmall hsmall)
      (Cardinal.one_lt_aleph0.trans_le ha)
  let endpoint : T ⊕ T → A := Sum.elim (fun t => (q t).1) (fun t => (q t).2)
  have missing (p : A) : ∃ a, a ≠ p ∧ ∀ s, endpoint s ≠ a := by
    let f : Option (T ⊕ T) → A := fun o => o.elim p endpoint
    have hf : ¬ Function.Surjective f :=
      fun hs => hcard.not_ge (Cardinal.mk_le_of_surjective hs)
    obtain ⟨a, ha⟩ := not_forall.mp hf
    exact ⟨a, fun he => ha ⟨none, he.symm⟩, fun s he => ha ⟨some s, he⟩⟩
  obtain ⟨a, _, ha⟩ := missing (Classical.arbitrary A)
  obtain ⟨b, hba, hb⟩ := missing a
  let y := (Equiv.swap a b).trans x
  have same (s : T ⊕ T) : y (endpoint s) = x (endpoint s) := by
    exact congrArg x (Equiv.swap_apply_of_ne_of_ne (ha s) (hb s))
  have flip := h y (fun t => by
    rw [show y (q t).1 = x (q t).1 from same (.inl t),
        show y (q t).2 = x (q t).2 from same (.inr t)]) a b
  have bad : x a < x b ↔ x b < x a := by simpa [y] using flip
  rcases lt_or_gt_of_ne (x.injective.ne hba.symm) with hlt | hgt
  · exact (not_lt_of_ge hlt.le) (bad.mp hlt)
  · exact (not_lt_of_ge hgt.le) (bad.mpr hgt)



end Sorting

open Sorting

theorem OMA.solution : type_of% @OMA.S_mo_500566.main := by
  intro A B _ _ _ _ _ x
  have hlo := comparisons (full x)
  have hup := Ordinal.card_le_card (comparisons_emb x 1 (by decide))
  rw [card_type,card_type,(clock x 1 (by decide)).2.2.1] at hup
  have hn := le_antisymm hup hlo
  refine ⟨insertion x,full x,fun _ _ h => comparisons h,hn,?_⟩
  intro k hk
  obtain ⟨ha,hb,hc,hd⟩ := clock x k hk
  have he := comparisons_emb x k hk
  refine ⟨ha,hb,he,hc,fun hi => ⟨le_antisymm (he.trans (hd hi).le) ?_,hd hi⟩⟩
  rw [← hi, ← hn, ← card_type (α := Pairs x) LT.lt]
  exact Cardinal.ord_card_le _

end
