import OMAStatements.S_mo_434405
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.Logic.Encodable.Basic
import Mathlib.ModelTheory.Semantics
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Tactic.NormNum

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula Cardinal

namespace Mathoverflow434405

noncomputable section

/-! ## Section 1: Reverse-lex ordered free abelian groups `I →₀ ℤ` -/

private def revLexPos {I : Type} [LinearOrder I] (g : I →₀ ℤ) : Prop :=
  ∃ h : g.support.Nonempty, 0 < g (g.support.max' h)

private lemma revLexPos_zero_false {I : Type} [LinearOrder I] : ¬ revLexPos (0 : I →₀ ℤ) := by
  rintro ⟨⟨i, hi⟩, _⟩
  simp at hi

private lemma revLexPos_neg_false {I : Type} [LinearOrder I] {g : I →₀ ℤ}
    (hg : revLexPos g) : ¬ revLexPos (-g) := by
  rcases hg with ⟨hne, hpos⟩
  rintro ⟨hne', hpos'⟩
  have heq : (-g).support.max' hne' = g.support.max' hne := by
    congr 1
    exact Finsupp.support_neg g
  rw [heq, Finsupp.neg_apply] at hpos'
  omega

private lemma revLexPos_trichotomy {I : Type} [LinearOrder I] (g : I →₀ ℤ) :
    g = 0 ∨ revLexPos g ∨ revLexPos (-g) := by
  by_cases hg : g = 0
  · exact Or.inl hg
  · right
    have hne : g.support.Nonempty := Finsupp.support_nonempty_iff.mpr hg
    let m := g.support.max' hne
    have hm : g m ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem g.support hne)
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · right
      have hne' : (-g).support.Nonempty := by rwa [Finsupp.support_neg]
      refine ⟨hne', ?_⟩
      have heq : (-g).support.max' hne' = m := by
        simp only [m]
        congr 1
        exact Finsupp.support_neg g
      rw [heq, Finsupp.neg_apply]
      omega
    · exact Or.inl ⟨hne, hgt⟩

private lemma revLexPos_of_top {I : Type} [LinearOrder I] {g : I →₀ ℤ} {i : I}
    (hgi : 0 < g i) (htop : ∀ j : I, i < j → g j = 0) : revLexPos g := by
  have hi : i ∈ g.support := Finsupp.mem_support_iff.mpr (ne_of_gt hgi)
  have hne : g.support.Nonempty := ⟨i, hi⟩
  refine ⟨hne, ?_⟩
  let m := g.support.max' hne
  have him : i ≤ m := Finset.le_max' g.support i hi
  rcases eq_or_lt_of_le him with rfl | hlt
  · exact hgi
  · exact absurd (htop m hlt) (Finsupp.mem_support_iff.mp (Finset.max'_mem g.support hne))

private lemma revLexPos_add {I : Type} [LinearOrder I] {g₁ g₂ : I →₀ ℤ}
    (h₁ : revLexPos g₁) (h₂ : revLexPos g₂) : revLexPos (g₁ + g₂) := by
  rcases h₁ with ⟨hne₁, hp₁⟩
  rcases h₂ with ⟨hne₂, hp₂⟩
  let m₁ := g₁.support.max' hne₁
  let m₂ := g₂.support.max' hne₂
  have htop₁ : ∀ j, m₁ < j → g₁ j = 0 := fun j hj =>
    Finsupp.notMem_support_iff.mp fun h => not_lt_of_ge (Finset.le_max' _ j h) hj
  have htop₂ : ∀ j, m₂ < j → g₂ j = 0 := fun j hj =>
    Finsupp.notMem_support_iff.mp fun h => not_lt_of_ge (Finset.le_max' _ j h) hj
  rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
  · refine revLexPos_of_top (i := m₂) ?_ fun j hj => ?_
    · rw [Finsupp.add_apply, htop₁ m₂ hlt, zero_add]; exact hp₂
    · rw [Finsupp.add_apply, htop₁ j (lt_trans hlt hj), htop₂ j hj, add_zero]
  · refine revLexPos_of_top (i := m₁) ?_ fun j hj => ?_
    · change 0 < g₁ m₁ at hp₁
      change 0 < g₂ m₂ at hp₂
      rw [← heq] at hp₂
      rw [Finsupp.add_apply]; omega
    · rw [Finsupp.add_apply, htop₁ j hj, htop₂ j (heq ▸ hj), add_zero]
  · refine revLexPos_of_top (i := m₁) ?_ fun j hj => ?_
    · rw [Finsupp.add_apply, htop₂ m₁ hgt, add_zero]; exact hp₁
    · rw [Finsupp.add_apply, htop₁ j hj, htop₂ j (lt_trans hgt hj), add_zero]

private lemma revLexPos_single {I : Type} [LinearOrder I] (i : I) :
    revLexPos (Finsupp.single i (1 : ℤ)) :=
  revLexPos_of_top (i := i) (by simp) fun _ hj =>
    Finsupp.single_eq_of_ne (ne_of_gt hj)

private lemma revLex_border_trichotomy {I : Type} [LinearOrder I] {d : I →₀ ℤ}
    (hd : revLexPos d) {i : I}
    (hi : ∃ hne : d.support.Nonempty, i ≤ d.support.max' hne) :
    d = Finsupp.single i 1 ∨ revLexPos (d - Finsupp.single i 1) ∨
      ∃ hne' : (d - Finsupp.single i 1).support.Nonempty,
        (d - Finsupp.single i 1).support.max' hne' < i := by
  rcases hd with ⟨hne, hpos⟩
  rcases hi with ⟨_, him⟩
  let m := d.support.max' hne
  change i ≤ m at him
  have htop : ∀ j, m < j → d j = 0 := fun j hj =>
    Finsupp.notMem_support_iff.mp fun h => not_lt_of_ge (Finset.le_max' _ j h) hj
  rcases lt_or_eq_of_le him with hlt | heq
  · right; left
    refine revLexPos_of_top (i := m) ?_ fun j hj => ?_
    · change 0 < d m at hpos
      rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne (ne_of_gt hlt)]; omega
    · rw [Finsupp.sub_apply, htop j hj,
        Finsupp.single_eq_of_ne (ne_of_gt (lt_trans hlt hj)), sub_zero]
  · rw [heq]
    have hpos' : 0 < d m := hpos
    rcases lt_or_eq_of_le (show 1 ≤ d m from hpos') with hgt1 | heq1
    · right; left
      refine revLexPos_of_top (i := m) ?_ fun j hj => ?_
      · rw [Finsupp.sub_apply, Finsupp.single_eq_same]; omega
      · rw [Finsupp.sub_apply, htop j hj, Finsupp.single_eq_of_ne (ne_of_gt hj), sub_zero]
    · by_cases hzero : d - Finsupp.single m 1 = 0
      · exact Or.inl (sub_eq_zero.mp hzero)
      · right; right
        have hne' : (d - Finsupp.single m 1).support.Nonempty :=
          Finsupp.support_nonempty_iff.mpr hzero
        refine ⟨hne', ?_⟩
        let d' : I →₀ ℤ := d - Finsupp.single m 1
        let k := d'.support.max' hne'
        have hk : d' k ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hne')
        by_contra hni
        have hik : m ≤ k := le_of_not_gt hni
        rcases eq_or_lt_of_le hik with heqk | hlt
        · apply hk; rw [← heqk, Finsupp.sub_apply, Finsupp.single_eq_same]; omega
        · apply hk
          rw [Finsupp.sub_apply, htop k hlt, Finsupp.single_eq_of_ne (ne_of_gt hlt), sub_zero]

private lemma revLex_word_gen {I : Type} [LinearOrder I] (g : I →₀ ℤ) (b : I)
    (hb : ∀ j ∈ g.support, j < b) :
    ∃ l : List (I × Bool),
      (∀ p ∈ l, p.1 < b) ∧
      (l.foldl (fun acc p =>
        if p.2 then acc + Finsupp.single p.1 1 else acc - Finsupp.single p.1 1) 0) = g ∧
      ∀ k ≤ l.length, ∀ j ∈ ((l.take k).foldl (fun acc p =>
        if p.2 then acc + Finsupp.single p.1 1 else acc - Finsupp.single p.1 1)
          (0 : I →₀ ℤ)).support, j < b := by
  let step : (I →₀ ℤ) → I × Bool → (I →₀ ℤ) := fun acc p =>
    if p.2 then acc + Finsupp.single p.1 1 else acc - Finsupp.single p.1 1
  have hsupp : ∀ (l : List (I × Bool)) (acc : I →₀ ℤ),
      (∀ p ∈ l, p.1 < b) → (∀ j ∈ acc.support, j < b) →
      ∀ j ∈ (l.foldl step acc).support, j < b := by
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons p tl ih =>
      intro acc hl hacc
      apply ih (step acc p) (fun q hq => hl q (List.mem_cons_of_mem p hq))
      intro j hj
      have hp : p.1 < b := hl p List.mem_cons_self
      have hne : step acc p j ≠ 0 := Finsupp.mem_support_iff.mp hj
      by_cases hjp : j = p.1
      · exact hjp ▸ hp
      · apply hacc j (Finsupp.mem_support_iff.mpr ?_)
        cases hpb : p.2 <;>
          simpa [step, hpb, Finsupp.single_eq_of_ne hjp] using hne
  suffices hmain : ∀ f : I →₀ ℤ, (∀ j ∈ f.support, j < b) →
      ∃ l : List (I × Bool), (∀ p ∈ l, p.1 < b) ∧ l.foldl step 0 = f by
    rcases hmain g hb with ⟨l, hl, hfold⟩
    refine ⟨l, hl, hfold, fun k _ => hsupp (l.take k) 0
      (fun p hp => hl p (List.mem_of_mem_take hp)) (by simp)⟩
  classical
  intro g₀
  refine Finsupp.induction g₀ (fun _ => ⟨[], by simp, rfl⟩) ?_
  intro i c f hif hc ih hgf
  have hib : i < b := hgf i (Finsupp.mem_support_iff.mpr (by
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hif, add_zero]
    exact hc))
  have hfb : ∀ j ∈ f.support, j < b := fun j hj => by
    apply hgf j
    have hjf : f j ≠ 0 := Finsupp.mem_support_iff.mp hj
    have hji : j ≠ i := fun h => hif (h ▸ hj)
    exact Finsupp.mem_support_iff.mpr (by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, zero_add]; exact hjf)
  rcases ih hfb with ⟨lf, hlf, hfoldf⟩
  let li : List (I × Bool) :=
    if 0 ≤ c then List.replicate c.natAbs (i, true) else List.replicate c.natAbs (i, false)
  have hrep_true : ∀ (n : ℕ) (acc : I →₀ ℤ),
      (List.replicate n (i, true)).foldl step acc = acc + Finsupp.single i (n : ℤ) := by
    intro n
    induction n with
    | zero => intro acc; simp
    | succ n ihn =>
      intro acc
      rw [List.replicate_succ, List.foldl_cons, ihn]
      simp [step, add_assoc, ← Finsupp.single_add, add_comm (1 : ℤ)]
  have hrep_false : ∀ (n : ℕ) (acc : I →₀ ℤ),
      (List.replicate n (i, false)).foldl step acc = acc - Finsupp.single i (n : ℤ) := by
    intro n
    induction n with
    | zero => intro acc; simp
    | succ n ihn =>
      intro acc
      rw [List.replicate_succ, List.foldl_cons, ihn]
      simp [step, sub_eq_add_neg, add_assoc, ← Finsupp.single_neg, ← Finsupp.single_add,
        add_comm (-1 : ℤ)]
  refine ⟨lf ++ li, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact hlf p h1
    · by_cases h0 : 0 ≤ c
      · simp only [li, if_pos h0, List.mem_replicate] at h2; exact h2.2 ▸ hib
      · simp only [li, if_neg h0, List.mem_replicate] at h2; exact h2.2 ▸ hib
  · rw [List.foldl_append, hfoldf]
    by_cases h0 : 0 ≤ c
    · simp only [li, if_pos h0, hrep_true, Int.natCast_natAbs, abs_of_nonneg h0, add_comm f]
    · have hlt : c < 0 := lt_of_not_ge h0
      simp only [li, if_neg h0, hrep_false, Int.natCast_natAbs, abs_of_neg hlt,
        sub_eq_add_neg, ← Finsupp.single_neg, neg_neg, add_comm f]

/-! ## Section 2: Sparse-Easton product forcing poset `P` -/

private abbrev IioS (α : Ordinal.{0}) : Type := Shrink.{0} (Set.Iio α)

private def iioVal {α : Ordinal.{0}} (b : IioS α) : Set.Iio α :=
  (equivShrink.{0} (Set.Iio α)).symm b

private def iioMk {α : Ordinal.{0}} {β : Ordinal.{0}} (h : β < α) : IioS α :=
  equivShrink.{0} (Set.Iio α) ⟨β, h⟩

@[simp] private lemma iioVal_mk {α β : Ordinal.{0}} (h : β < α) :
    iioVal (iioMk h) = ⟨β, h⟩ :=
  (equivShrink.{0} (Set.Iio α)).symm_apply_apply ⟨β, h⟩

private lemma mk_iioS (α : Ordinal.{0}) : #(IioS α) = α.card := by
  apply Cardinal.lift_inj.{0, 1}.mp
  calc Cardinal.lift.{1, 0} #(IioS α)
      = #(Set.Iio α) :=
        Cardinal.mk_congr (Equiv.ulift.trans (equivShrink.{0} (Set.Iio α)).symm)
    _ = Cardinal.lift.{1, 0} α.card := Cardinal.mk_Iio_ordinal α

private def mu : Ordinal.{0} → Cardinal.{0} :=
  WellFounded.fix (wellFounded_lt : WellFounded ((· < ·) : Ordinal.{0} → Ordinal.{0} → Prop))
    fun α rec =>
      max Cardinal.aleph0
        ((2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^
          Cardinal.sum (fun b : IioS α =>
            (2 : Cardinal.{0}) ^ Order.succ (rec (iioVal b).1 (iioVal b).2))))

private lemma mu_eq (α : Ordinal.{0}) :
    mu α = max Cardinal.aleph0
      ((2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^
        Cardinal.sum (fun b : IioS α => (2 : Cardinal.{0}) ^ Order.succ (mu (iioVal b).1)))) :=
  WellFounded.fix_eq _ _ α

private def kap (α : Ordinal.{0}) : Cardinal.{0} :=
  Order.succ (mu α)

private lemma aleph0_le_mu (α : Ordinal.{0}) : Cardinal.aleph0 ≤ mu α := by
  rw [mu_eq]; exact le_max_left _ _

private lemma aleph0_lt_kap (α : Ordinal.{0}) : Cardinal.aleph0 < kap α :=
  Order.lt_succ_of_le (aleph0_le_mu α)

private lemma mu_mono {β α : Ordinal.{0}} (h : β ≤ α) : mu β ≤ mu α := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · rw [mu_eq α]
    refine le_trans ?_ (le_max_right _ _)
    let f : IioS α → Cardinal.{0} := fun b => (2 : Cardinal.{0}) ^ kap (iioVal b).1
    have h1 : (2 : Cardinal.{0}) ^ kap β ≤ Cardinal.sum f := by
      simpa [f] using Cardinal.le_sum f (iioMk hlt)
    have h2 : mu β ≤ (2 : Cardinal.{0}) ^ kap β :=
      le_trans (le_of_lt (Order.lt_succ (mu β))) (le_of_lt (Cardinal.cantor (kap β)))
    exact le_trans h2 (le_trans h1 (le_trans
      (le_of_lt (Cardinal.cantor _)) (le_of_lt (Cardinal.cantor _))))

private lemma kap_mono {β α : Ordinal.{0}} (h : β ≤ α) : kap β ≤ kap α :=
  Order.succ_le_succ (mu_mono h)

private lemma card_lt_kap_of_ord (c : Cardinal.{0}) :
    ∃ α : Ordinal.{0}, c < kap α := by
  induction c using Cardinal.inductionOn with
  | mk X =>
    refine ⟨(Order.succ (max Cardinal.aleph0 (#X))).ord, ?_⟩
    by_contra hge
    have hle : kap (Order.succ (max Cardinal.aleph0 (#X))).ord ≤ #X := le_of_not_gt hge
    have hstep : ∀ γ : Ordinal.{0}, γ.card ≤ mu γ := fun γ => by
      have hsum : γ.card ≤
          Cardinal.sum (fun b : IioS γ => (2 : Cardinal.{0}) ^ kap (iioVal b).1) := by
        have h1s : ∀ b : IioS γ, (1 : Cardinal.{0}) ≤ (2 : Cardinal.{0}) ^ kap (iioVal b).1 :=
          fun _ => Cardinal.one_le_iff_ne_zero.mpr (Cardinal.power_ne_zero _ (by norm_num))
        calc γ.card = #(IioS γ) := (mk_iioS γ).symm
          _ = Cardinal.sum (fun _ : IioS γ => (1 : Cardinal.{0})) := by simp
          _ ≤ Cardinal.sum (fun b : IioS γ => (2 : Cardinal.{0}) ^ kap (iioVal b).1) :=
            Cardinal.sum_le_sum _ _ h1s
      rw [mu_eq γ]
      exact le_trans hsum (le_trans (le_of_lt (Cardinal.cantor _))
        (le_trans (le_of_lt (Cardinal.cantor _)) (le_max_right _ _)))
    have hcard : (Order.succ (max Cardinal.aleph0 (#X))).ord.card =
        Order.succ (max Cardinal.aleph0 (#X)) := Cardinal.card_ord _
    have h1 := hstep (Order.succ (max Cardinal.aleph0 (#X))).ord
    rw [hcard] at h1
    have h2 : #X < Order.succ (max Cardinal.aleph0 (#X)) :=
      Order.lt_succ_of_le (le_max_right _ _)
    exact not_lt_of_ge hle (lt_of_lt_of_le h2 (le_trans h1 (le_of_lt (Order.lt_succ _))))

private lemma sum_lt_kap {α : Ordinal.{0}} {J : Type} (hJ : #J < kap α)
    (f : J → Cardinal.{0}) (hf : ∀ j, f j < kap α) :
    Cardinal.sum f < kap α := by
  have hJ' : #J ≤ mu α := Order.lt_succ_iff.mp hJ
  have hf' : ∀ j, f j ≤ mu α := fun j => Order.lt_succ_iff.mp (hf j)
  refine Order.lt_succ_iff.mpr ?_
  calc Cardinal.sum f ≤ Cardinal.sum (fun _ : J => mu α) := Cardinal.sum_le_sum _ _ hf'
    _ = #J * mu α := Cardinal.sum_const' J (mu α)
    _ ≤ mu α * mu α := mul_le_mul_of_nonneg_right hJ' (OrderBot.bot_le _)
    _ = mu α := Cardinal.mul_eq_self (aleph0_le_mu α)

private lemma iUnion_lt_kap {α : Ordinal.{0}} {X J : Type} (hJ : #J < kap α)
    (S : J → Set X) (hS : ∀ j, #(S j) < kap α) :
    #(⋃ j, S j) < kap α :=
  lt_of_le_of_lt (Cardinal.mk_iUnion_le_sum_mk) (sum_lt_kap hJ (fun j => #(S j)) hS)

private def Idx (α : Ordinal.{0}) : Type :=
  { x : (kap α).out //
    Ordinal.typein (WellOrderingRel : (kap α).out → (kap α).out → Prop) x < (kap α).ord }

private def idxToOrd {α : Ordinal.{0}} (i : Idx α) : Ordinal.{0} :=
  Ordinal.typein (WellOrderingRel : (kap α).out → (kap α).out → Prop) i.1

private lemma idxToOrd_inj {α : Ordinal.{0}} : Function.Injective (idxToOrd (α := α)) :=
  fun _ _ h => Subtype.ext ((Ordinal.typein_inj _).mp h)

private instance (α : Ordinal.{0}) : LinearOrder (Idx α) :=
  LinearOrder.lift' idxToOrd idxToOrd_inj

private lemma idx_lt_iff {α : Ordinal.{0}} (i j : Idx α) : i < j ↔ idxToOrd i < idxToOrd j :=
  Iff.rfl

private instance (α : Ordinal.{0}) : WellFoundedLT (Idx α) :=
  ⟨InvImage.wf idxToOrd wellFounded_lt⟩

private def idxIso (α : Ordinal.{0}) : Idx α ≃o Set.Iio (kap α).ord where
  toFun i := ⟨idxToOrd i, i.2⟩
  invFun β :=
    have hle : (kap α).ord ≤
        Ordinal.type (WellOrderingRel : (kap α).out → (kap α).out → Prop) := by
      simpa [Cardinal.mk_out] using
        Cardinal.ord_le_type (WellOrderingRel : (kap α).out → (kap α).out → Prop)
    ⟨Ordinal.enum (WellOrderingRel : (kap α).out → (kap α).out → Prop)
      ⟨β.1, lt_of_lt_of_le β.2 hle⟩, by
      rw [Ordinal.typein_enum]; exact β.2⟩
  left_inv i := idxToOrd_inj (by simp [idxToOrd])
  right_inv β := Subtype.ext (Ordinal.typein_enum _ _)
  map_rel_iff' := Iff.rfl

private lemma mk_idx (α : Ordinal.{0}) : #(Idx α) = kap α := by
  apply Cardinal.lift_inj.{0, 1}.mp
  calc Cardinal.lift.{1, 0} #(Idx α)
      = #(Set.Iio (kap α).ord) := Cardinal.mk_congr (Equiv.ulift.trans (idxIso α).toEquiv)
    _ = Cardinal.lift.{1, 0} (kap α).ord.card := Cardinal.mk_Iio_ordinal (kap α).ord
    _ = Cardinal.lift.{1, 0} (kap α) := by rw [Cardinal.card_ord]

private instance idx_nonempty (α : Ordinal.{0}) : Nonempty (Idx α) := by
  rw [← Cardinal.mk_ne_zero_iff, mk_idx]
  exact ne_of_gt (lt_trans Cardinal.aleph0_pos (aleph0_lt_kap α))

private abbrev Grp (α : Ordinal.{0}) : Type := Idx α →₀ ℤ

private lemma mk_grp (α : Ordinal.{0}) : #(Grp α) = kap α := by
  have hle : kap α ≤ #(Grp α) := by
    rw [← mk_idx α]
    exact Cardinal.mk_le_of_injective (f := fun i : Idx α => Finsupp.single i (1 : ℤ))
      fun i j hij => by
        by_contra hne
        have := congrArg (fun g : Grp α => g i) hij
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at this
        exact one_ne_zero this
  have hge : #(Grp α) ≤ kap α := by
    have hinf : Infinite (Idx α) := by
      rw [← Cardinal.aleph0_le_mk_iff, mk_idx]; exact le_of_lt (aleph0_lt_kap α)
    have hZ : #ℤ = Cardinal.aleph0 := Cardinal.mk_denumerable ℤ
    let emb : Grp α → Σ s : Finset (Idx α), (s → ℤ) :=
      fun g => ⟨g.support, fun x => g x.1⟩
    have hsig : ∀ {s₁ s₂ : Finset (Idx α)} {f₁ : s₁ → ℤ} {f₂ : s₂ → ℤ},
        (⟨s₁, f₁⟩ : Σ s : Finset (Idx α), (s → ℤ)) = ⟨s₂, f₂⟩ →
        ∀ (i : Idx α) (h₁ : i ∈ s₁) (h₂ : i ∈ s₂), f₁ ⟨i, h₁⟩ = f₂ ⟨i, h₂⟩ := by
      rintro s _ f₁ _ h; cases h; intro _ _ _; rfl
    have hinj : Function.Injective emb := fun g₁ g₂ h => by
      have hs : g₁.support = g₂.support := congrArg Sigma.fst h
      ext i
      by_cases hi : i ∈ g₁.support
      · exact hsig h i hi (hs ▸ hi)
      · have hi2 : i ∉ g₂.support := hs ▸ hi
        rw [Finsupp.notMem_support_iff.mp hi, Finsupp.notMem_support_iff.mp hi2]
    have hfs : #(Finset (Idx α)) = kap α := by
      rw [Cardinal.mk_finset_of_infinite, mk_idx]
    calc #(Grp α) ≤ #(Σ s : Finset (Idx α), (s → ℤ)) := Cardinal.mk_le_of_injective hinj
      _ = Cardinal.sum (fun s : Finset (Idx α) => #(s → ℤ)) := Cardinal.mk_sigma _
      _ ≤ Cardinal.sum (fun _ : Finset (Idx α) => Cardinal.aleph0) := by
        refine Cardinal.sum_le_sum _ _ fun s => ?_
        rw [Cardinal.mk_pi, Cardinal.prod_const', hZ, Cardinal.mk_coe_finset]
        exact Cardinal.power_nat_le (le_refl Cardinal.aleph0)
      _ = #(Finset (Idx α)) * Cardinal.aleph0 := Cardinal.sum_const' _ _
      _ = kap α * Cardinal.aleph0 := by rw [hfs]
      _ = kap α := Cardinal.mul_eq_left (le_of_lt (aleph0_lt_kap α))
          (le_of_lt (aleph0_lt_kap α)) (ne_of_gt Cardinal.aleph0_pos)
  exact le_antisymm hge hle

/-- Coordinate forcing poset `Q α` of `< kap α`-sized partial functions `Grp α ⇀ Bool`, ordered by
reverse extension (`q₁ ≤ q₂` means `q₁` extends `q₂`). -/
private def Q (α : Ordinal.{0}) : Type :=
  { f : Grp α → Option Bool // #{ g : Grp α | (f g).isSome } < kap α }

private def qDom {α : Ordinal.{0}} (q : Q α) : Set (Grp α) :=
  { g : Grp α | (q.1 g).isSome }

private instance (α : Ordinal.{0}) : PartialOrder (Q α) where
  le q₁ q₂ := ∀ g b, q₂.1 g = some b → q₁.1 g = some b
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ g b h := h₁ g b (h₂ g b h)
  le_antisymm q₁ q₂ h₁ h₂ := Subtype.ext <| funext fun g => by
    cases hq₁ : q₁.1 g with
    | none =>
      cases hq₂ : q₂.1 g with
      | none => rfl
      | some b => exact absurd (h₁ g b hq₂) (by rw [hq₁]; intro h; cases h)
    | some b => exact (h₂ g b hq₁).symm

private instance (α : Ordinal.{0}) : OrderTop (Q α) where
  top := ⟨fun _ => none, by simp [lt_trans Cardinal.aleph0_pos (aleph0_lt_kap α)]⟩
  le_top _ _ _ h := by cases h

private def QCompat {α : Ordinal.{0}} (q₁ q₂ : Q α) : Prop :=
  ∀ g b₁ b₂, q₁.1 g = some b₁ → q₂.1 g = some b₂ → b₁ = b₂

private def qGlb {α : Ordinal.{0}} {J : Type} (hJ : #J < kap α)
    (qs : J → Q α) (_hcomp : ∀ i j, QCompat (qs i) (qs j)) : Q α := by
  classical
  refine ⟨fun g => if h : ∃ j b, (qs j).1 g = some b then some h.choose_spec.choose else none, ?_⟩
  have hsub : { g : Grp α |
      (dite (∃ j b, (qs j).1 g = some b) (fun h => some h.choose_spec.choose)
        (fun _ => none)).isSome } ⊆ ⋃ j : J, qDom (qs j) := by
    intro g hg
    by_cases h : ∃ j b, (qs j).1 g = some b
    · rcases h with ⟨j, b, hjb⟩
      exact Set.mem_iUnion.mpr ⟨j, by simp [qDom, hjb]⟩
    · have hnone : (dite (∃ j b, (qs j).1 g = some b)
          (fun h => some h.choose_spec.choose) (fun _ => none)) = none := dif_neg h
      change (dite (∃ j b, (qs j).1 g = some b)
        (fun h => some h.choose_spec.choose) (fun _ => none)).isSome = true at hg
      rw [hnone] at hg; cases hg
  exact lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub)
    (iUnion_lt_kap hJ (fun j => qDom (qs j)) (fun j => (qs j).2))

private lemma qGlb_le {α : Ordinal.{0}} {J : Type} (hJ : #J < kap α)
    (qs : J → Q α) (hcomp : ∀ i j, QCompat (qs i) (qs j)) (j : J) :
    qGlb hJ qs hcomp ≤ qs j := by
  intro g b hjb
  have hex : ∃ i b', (qs i).1 g = some b' := ⟨j, b, hjb⟩
  dsimp only [qGlb]
  rw [dif_pos hex, Option.some.injEq]
  exact hcomp _ j g hex.choose_spec.choose b hex.choose_spec.choose_spec hjb

private def shiftQ {α : Ordinal.{0}} (d : Grp α) (q : Q α) : Q α :=
  ⟨fun h => q.1 (h - d), by
    have heq : #{ h : Grp α | (q.1 (h - d)).isSome } = #(qDom q) :=
      Cardinal.mk_congr
        { toFun := fun x => ⟨x.1 - d, x.2⟩
          invFun := fun y => ⟨y.1 + d, by simpa [qDom] using y.2⟩
          left_inv := fun x => Subtype.ext (sub_add_cancel x.1 d)
          right_inv := fun y => Subtype.ext (add_sub_cancel_right y.1 d) }
    rw [heq]; exact q.2⟩

private lemma shiftQ_zero {α : Ordinal.{0}} (q : Q α) : shiftQ 0 q = q :=
  Subtype.ext <| funext fun h => by simp [shiftQ]

private lemma shiftQ_add {α : Ordinal.{0}} (d₁ d₂ : Grp α) (q : Q α) :
    shiftQ (d₁ + d₂) q = shiftQ d₁ (shiftQ d₂ q) :=
  Subtype.ext <| funext fun h => by simp [shiftQ, sub_sub]

private lemma shiftQ_top {α : Ordinal.{0}} (d : Grp α) : shiftQ d (⊤ : Q α) = ⊤ := rfl

private lemma shiftQ_le_iff {α : Ordinal.{0}} (d : Grp α) (q₁ q₂ : Q α) :
    shiftQ d q₁ ≤ shiftQ d q₂ ↔ q₁ ≤ q₂ :=
  ⟨fun h g b hgb => by simpa [shiftQ] using h (g + d) b (by simpa [shiftQ] using hgb),
   fun h g b hgb => h (g - d) b hgb⟩

private lemma exists_disjoint_coord {α : Ordinal.{0}} (q₁ q₂ : Q α) :
    ∃ i : Idx α, QCompat (shiftQ (Finsupp.single i 1) q₁) q₂ := by
  let D : Set (Grp α) := qDom q₁ ∪ qDom q₂
  have hD : #D < kap α := by
    have h2 : #Bool < kap α := by
      simp [lt_trans (by norm_num : (2 : Cardinal.{0}) < Cardinal.aleph0) (aleph0_lt_kap α)]
    have : D = ⋃ b : Bool, (if b then qDom q₁ else qDom q₂) := by
      ext g; simp [D, Bool.exists_bool, or_comm]
    rw [this]
    exact iUnion_lt_kap h2 _ fun b => by cases b <;> [exact q₂.2; exact q₁.2]
  let U : Set (Idx α) := ⋃ x : D, (x.1.support : Set (Idx α))
  have hU : #U < kap α :=
    iUnion_lt_kap hD _ fun x => by
      have hc : #((x.1.support : Set (Idx α))) = (x.1.support.card : Cardinal.{0}) :=
        Cardinal.mk_coe_finset
      rw [hc]
      exact lt_trans (Cardinal.natCast_lt_aleph0) (aleph0_lt_kap α)
  have hne : (Set.univ \ U).Nonempty := by
    by_contra hemp
    have huniv : U = Set.univ := Set.eq_univ_of_forall fun i => by
      by_contra hi; exact hemp ⟨i, Set.mem_univ i, hi⟩
    have : #(Idx α) < kap α := by simpa [huniv] using hU
    rw [mk_idx] at this
    exact lt_irrefl _ this
  rcases hne with ⟨i, _, hiU⟩
  refine ⟨i, fun g b₁ b₂ h₁ h₂ => ?_⟩
  exfalso
  let g' : Grp α := g - Finsupp.single i 1
  have hm₁ : g' ∈ D := Or.inl (by
    change (q₁.1 g').isSome = true
    change q₁.1 g' = some b₁ at h₁
    rw [h₁]; rfl)
  have hm₂ : g ∈ D := Or.inr (by simp [qDom, h₂])
  have hc₁ : g' i = 0 :=
    Finsupp.notMem_support_iff.mp fun hs => hiU (Set.mem_iUnion.mpr ⟨⟨_, hm₁⟩, hs⟩)
  have hc₂ : g i = 0 :=
    Finsupp.notMem_support_iff.mp fun hs => hiU (Set.mem_iUnion.mpr ⟨⟨_, hm₂⟩, hs⟩)
  have hsub_i : g' i = g i - (Finsupp.single i (1 : ℤ)) i := Finsupp.sub_apply _ _ i
  rw [hc₁, hc₂, Finsupp.single_eq_same] at hsub_i
  omega

private abbrev PLt (α : Ordinal.{0}) : Type := ∀ b : IioS α, Q (iioVal b).1

private lemma mk_plt_lt_kap (α : Ordinal.{0}) : #(PLt α) < kap α := by
  have hQ : ∀ β : Ordinal.{0}, #(Q β) ≤ (2 : Cardinal.{0}) ^ kap β := fun β => by
    have hinj : Function.Injective (Subtype.val : Q β → Grp β → Option Bool) :=
      Subtype.val_injective
    have hopt : #(Option Bool) = 3 := by simp
    have h34 : (3 : Cardinal.{0}) ≤ (2 : Cardinal.{0}) ^ (2 : Cardinal.{0}) := by
      have : (2 : Cardinal.{0}) ^ (2 : Cardinal.{0}) = 4 := by
        rw [show (2 : Cardinal.{0}) ^ (2 : Cardinal.{0}) = (2 : Cardinal.{0}) * 2 from sq 2]
        norm_num
      rw [this]; norm_num
    calc #(Q β) ≤ #(Grp β → Option Bool) := Cardinal.mk_le_of_injective hinj
      _ = #(Option Bool) ^ #(Grp β) := by rw [Cardinal.mk_pi, Cardinal.prod_const']
      _ = (3 : Cardinal.{0}) ^ kap β := by rw [hopt, mk_grp]
      _ ≤ ((2 : Cardinal.{0}) ^ (2 : Cardinal.{0})) ^ kap β :=
        Cardinal.power_le_power_right h34
      _ = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) * kap β) := (Cardinal.power_mul).symm
      _ = (2 : Cardinal.{0}) ^ kap β := by
        rw [Cardinal.mul_eq_right (le_of_lt (aleph0_lt_kap β))
          (le_trans (by norm_num : (2 : Cardinal.{0}) ≤ Cardinal.aleph0)
            (le_of_lt (aleph0_lt_kap β))) (by norm_num)]
  have hle : #(PLt α) ≤ mu α := by
    rw [mu_eq α]
    refine le_trans ?_ (le_max_right _ _)
    let S : Cardinal.{0} :=
      Cardinal.sum (fun c : IioS α => (2 : Cardinal.{0}) ^ kap (iioVal c).1)
    calc #(PLt α) = Cardinal.prod (fun b : IioS α => #(Q (iioVal b).1)) := Cardinal.mk_pi _
      _ ≤ Cardinal.prod (fun b : IioS α => (2 : Cardinal.{0}) ^ kap (iioVal b).1) :=
        Cardinal.prod_le_prod _ _ fun b => hQ (iioVal b).1
      _ ≤ Cardinal.prod (fun _ : IioS α => S) :=
        Cardinal.prod_le_prod _ _ fun b =>
          Cardinal.le_sum (fun c : IioS α => (2 : Cardinal.{0}) ^ kap (iioVal c).1) b
      _ = S ^ #(IioS α) := Cardinal.prod_const' _ _
      _ ≤ ((2 : Cardinal.{0}) ^ S) ^ S := by
        have hI : #(IioS α) ≤ S := by
          calc #(IioS α) = Cardinal.sum (fun _ : IioS α => (1 : Cardinal.{0})) := by simp
            _ ≤ S := Cardinal.sum_le_sum _ _ fun _ =>
              Cardinal.one_le_iff_ne_zero.mpr (Cardinal.power_ne_zero _ (by norm_num))
        exact le_trans (Cardinal.power_le_power_right (le_of_lt (Cardinal.cantor S)))
          (Cardinal.power_le_power_left (Cardinal.power_ne_zero _ (by norm_num)) hI)
      _ = (2 : Cardinal.{0}) ^ (S * S) := (Cardinal.power_mul).symm
      _ ≤ (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ S) := by
        refine Cardinal.power_le_power_left (by norm_num) ?_
        by_cases hS : Cardinal.aleph0 ≤ S
        · rw [Cardinal.mul_eq_self hS]; exact le_of_lt (Cardinal.cantor S)
        · have hemp : IsEmpty (IioS α) := ⟨fun c => hS <| le_trans
            (le_of_lt (lt_trans (aleph0_lt_kap (iioVal c).1) (Cardinal.cantor _)))
            (Cardinal.le_sum (fun d : IioS α => (2 : Cardinal.{0}) ^ kap (iioVal d).1) c)⟩
          have hS0 : S = 0 := le_antisymm
            (le_trans (Cardinal.sum_le_sum _ (fun _ => 0) fun c => hemp.elim c) (by simp))
            (OrderBot.bot_le _)
          simp [hS0]
  exact Order.lt_succ_iff.mpr hle

/-- Bounded-support Sparse-Easton product forcing poset `P : Type 1`. -/
private def P : Type 1 :=
  { f : ∀ α : Ordinal.{0}, Q α // ∃ B : Ordinal.{0}, ∀ α, B ≤ α → f α = ⊤ }

private instance : PartialOrder P where
  le p₁ p₂ := ∀ α, p₁.1 α ≤ p₂.1 α
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ α := le_trans (h₁ α) (h₂ α)
  le_antisymm _ _ h₁ h₂ := Subtype.ext <| funext fun α => le_antisymm (h₁ α) (h₂ α)

private instance : OrderTop P where
  top := ⟨fun _ => ⊤, 0, fun _ _ => rfl⟩
  le_top _ _ := le_top

private def pBound (p : P) : Ordinal.{0} :=
  WellFounded.min wellFounded_lt { B : Ordinal.{0} | ∀ α, B ≤ α → p.1 α = ⊤ } p.2

private lemma pBound_spec (p : P) {α : Ordinal.{0}} (h : pBound p ≤ α) : p.1 α = ⊤ :=
  WellFounded.min_mem wellFounded_lt { B : Ordinal.{0} | ∀ α, B ≤ α → p.1 α = ⊤ } p.2 α h

private lemma pBound_le_of {p : P} {B : Ordinal.{0}} (h : ∀ α, B ≤ α → p.1 α = ⊤) :
    pBound p ≤ B :=
  not_lt.mp (WellFounded.not_lt_min wellFounded_lt
    { B' : Ordinal.{0} | ∀ α, B' ≤ α → p.1 α = ⊤ } h)

private def PCompat (p₁ p₂ : P) : Prop := ∀ α, QCompat (p₁.1 α) (p₂.1 α)

private lemma qGlb_greatest {α : Ordinal.{0}} {J : Type} (hJ : #J < kap α)
    (qs : J → Q α) (hcomp : ∀ i j, QCompat (qs i) (qs j)) {r : Q α}
    (hr : ∀ j, r ≤ qs j) : r ≤ qGlb hJ qs hcomp := by
  intro g b hgb
  dsimp only [qGlb] at hgb
  by_cases hex : ∃ j b, (qs j).1 g = some b
  · rw [dif_pos hex] at hgb
    cases hgb
    exact hr hex.choose g _ hex.choose_spec.choose_spec
  · rw [dif_neg hex] at hgb; cases hgb

private def qUnion {α : Ordinal.{0}} (q₁ q₂ : Q α) : Q α :=
  ⟨fun g => (q₁.1 g).or (q₂.1 g), by
    have h2 : #Bool < kap α := by
      rw [Cardinal.mk_bool]
      exact lt_trans (by norm_num : (2 : Cardinal.{0}) < Cardinal.aleph0) (aleph0_lt_kap α)
    have hsub : { g : Grp α | ((q₁.1 g).or (q₂.1 g)).isSome } ⊆
        ⋃ b : Bool, (if b then qDom q₁ else qDom q₂) := by
      intro g hg
      cases h1 : q₁.1 g
      · exact Set.mem_iUnion.mpr ⟨false, by simpa [qDom, h1] using hg⟩
      · exact Set.mem_iUnion.mpr ⟨true, by simp [qDom, h1]⟩
    exact lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub)
      (iUnion_lt_kap h2 _ fun b => by cases b <;> [exact q₂.2; exact q₁.2])⟩

private noncomputable def infCompat (p₁ p₂ : P) : P :=
  ⟨fun α => qUnion (p₁.1 α) (p₂.1 α), max (pBound p₁) (pBound p₂), fun α hα =>
    Subtype.ext <| funext fun g => by
      change ((p₁.1 α).1 g).or ((p₂.1 α).1 g) = none
      rw [pBound_spec p₁ (le_trans (le_max_left _ _) hα),
        pBound_spec p₂ (le_trans (le_max_right _ _) hα)]
      rfl⟩

private lemma infCompat_le_left {p₁ p₂ : P} (_ : PCompat p₁ p₂) : infCompat p₁ p₂ ≤ p₁ := by
  intro α g b h1
  change ((p₁.1 α).1 g).or ((p₂.1 α).1 g) = some b
  rw [h1]; rfl

private lemma infCompat_le_right {p₁ p₂ : P} (hc : PCompat p₁ p₂) : infCompat p₁ p₂ ≤ p₂ := by
  intro α g b h2
  change ((p₁.1 α).1 g).or ((p₂.1 α).1 g) = some b
  cases h1 : (p₁.1 α).1 g with
  | none => exact h2
  | some b₁ => exact congrArg some (hc α g b₁ b h1 h2)

private lemma le_infCompat {r p₁ p₂ : P} (h₁ : r ≤ p₁) (h₂ : r ≤ p₂) :
    r ≤ infCompat p₁ p₂ := by
  intro α g b h
  change ((p₁.1 α).1 g).or ((p₂.1 α).1 g) = some b at h
  cases hp : (p₁.1 α).1 g with
  | none => rw [hp] at h; exact h₂ α g b h
  | some b₁ => rw [hp] at h; cases h; exact h₁ α g b hp

private lemma pcompat_of_le {r p₁ p₂ : P} (h₁ : r ≤ p₁) (h₂ : r ≤ p₂) : PCompat p₁ p₂ :=
  fun α g b₁ b₂ hb₁ hb₂ => Option.some.inj ((h₁ α g b₁ hb₁).symm.trans (h₂ α g b₂ hb₂))

private abbrev PGe (α : Ordinal.{0}) : Type 1 := { p : P // ∀ β < α, p.1 β = ⊤ }

private instance (α : Ordinal.{0}) : PartialOrder (PGe α) := Subtype.partialOrder _

private instance (α : Ordinal.{0}) : OrderTop (PGe α) where
  top := ⟨⊤, fun _ _ => rfl⟩
  le_top u := show u.1 ≤ ⊤ from le_top

private def splitLt (α : Ordinal.{0}) (p : P) : PLt α := fun b => p.1 (iioVal b).1

private def qCast {β₁ β₂ : Ordinal.{0}} (he : β₁ = β₂) (q : Q β₁) : Q β₂ :=
  he ▸ q

private lemma qCast_le_iff {β₁ β₂ : Ordinal.{0}} (he : β₁ = β₂) (q₁ q₂ : Q β₁) :
    qCast he q₁ ≤ qCast he q₂ ↔ q₁ ≤ q₂ := by
  cases he; rfl

private lemma qCast_apply (f : ∀ γ : Ordinal.{0}, Q γ) {β₁ β₂ : Ordinal.{0}} (he : β₁ = β₂) :
    qCast he (f β₁) = f β₂ := by
  cases he; rfl

private def splitGe (α : Ordinal.{0}) (p : P) : PGe α := by
  classical
  exact ⟨⟨fun β => if β < α then ⊤ else p.1 β, pBound p, fun β hβ => by
    dsimp only
    by_cases h : β < α
    · exact if_pos h
    · rw [if_neg h]; exact pBound_spec p hβ⟩,
   fun β hβ => if_pos hβ⟩

private def merge (α : Ordinal.{0}) (r : PLt α) (u : PGe α) : P := by
  classical
  exact ⟨fun β => if h : β < α then
      qCast (congrArg Subtype.val (iioVal_mk h)) (r (iioMk h)) else u.1.1 β,
   max α (pBound u.1), fun β hβ => by
    dsimp only
    rw [dif_neg (not_lt_of_ge (le_trans (le_max_left _ _) hβ))]
    exact pBound_spec u.1 (le_trans (le_max_right _ _) hβ)⟩

private lemma merge_apply_lt {α β : Ordinal.{0}} (r : PLt α) (u : PGe α) (h : β < α) :
    (merge α r u).1 β = qCast (congrArg Subtype.val (iioVal_mk h)) (r (iioMk h)) := by
  dsimp only [merge]; exact dif_pos h

private lemma merge_apply_ge {α β : Ordinal.{0}} (r : PLt α) (u : PGe α) (h : ¬ β < α) :
    (merge α r u).1 β = u.1.1 β := by
  dsimp only [merge]; exact dif_neg h

private lemma merge_split (α : Ordinal.{0}) (p : P) :
    merge α (splitLt α p) (splitGe α p) = p :=
  Subtype.ext <| funext fun β => by
    by_cases h : β < α
    · rw [merge_apply_lt _ _ h]; exact qCast_apply p.1 _
    · rw [merge_apply_ge _ _ h]; dsimp only [splitGe]; exact if_neg h

private lemma merge_le_merge {α : Ordinal.{0}} {r₁ r₂ : PLt α} {u₁ u₂ : PGe α} :
    merge α r₁ u₁ ≤ merge α r₂ u₂ ↔ (∀ b, r₁ b ≤ r₂ b) ∧ u₁ ≤ u₂ := by
  have hr_congr : ∀ {b₁ b₂ : IioS α}, b₁ = b₂ → (r₁ b₁ ≤ r₂ b₁ ↔ r₁ b₂ ≤ r₂ b₂) := by
    rintro b _ rfl; rfl
  constructor
  · intro h
    refine ⟨fun b => ?_, fun β => ?_⟩
    · have hb := h (iioVal b).1
      rw [merge_apply_lt _ _ (iioVal b).2, merge_apply_lt _ _ (iioVal b).2, qCast_le_iff] at hb
      exact (hr_congr ((equivShrink.{0} (Set.Iio α)).apply_symm_apply b)).mp hb
    · by_cases hβ : β < α
      · rw [u₂.2 β hβ]; exact le_top
      · have hb := h β; rwa [merge_apply_ge _ _ hβ, merge_apply_ge _ _ hβ] at hb
  · rintro ⟨hr, hu⟩ β
    by_cases hβ : β < α
    · rw [merge_apply_lt _ _ hβ, merge_apply_lt _ _ hβ, qCast_le_iff]; exact hr _
    · rw [merge_apply_ge _ _ hβ, merge_apply_ge _ _ hβ]; exact hu β

private def pgeGlb {α : Ordinal.{0}} {J : Type} (hJ : #J < kap α)
    (us : J → PGe α) (hcomp : ∀ i j, PCompat (us i).1 (us j).1) : PGe α := by
  classical
  exact ⟨⟨fun β =>
      if hβ : β < α then ⊤
      else qGlb (lt_of_lt_of_le hJ (kap_mono (le_of_not_gt hβ)))
        (fun j => (us j).1.1 β) (fun i j => hcomp i j β),
    ⨆ j : J, pBound (us j).1, fun β hβ => by
      dsimp only
      by_cases hlt : β < α
      · exact dif_pos hlt
      · rw [dif_neg hlt]
        refine le_antisymm le_top fun g b hgb => ?_
        dsimp only [qGlb] at hgb
        by_cases hex : ∃ j b', ((us j).1.1 β).1 g = some b'
        · rcases hex with ⟨j, b', hjb⟩
          have hbj : pBound (us j).1 ≤ β :=
            le_trans (le_ciSup Ordinal.bddAbove_of_small j) hβ
          rw [pBound_spec (us j).1 hbj] at hjb; cases hjb
        · rw [dif_neg hex] at hgb; cases hgb⟩,
   fun β hβ => dif_pos hβ⟩

private lemma pgeGlb_le {α : Ordinal.{0}} {J : Type} (hJ : #J < kap α)
    (us : J → PGe α) (hcomp : ∀ i j, PCompat (us i).1 (us j).1) (j : J) :
    pgeGlb hJ us hcomp ≤ us j := by
  intro β
  by_cases hβ : β < α
  · rw [(us j).2 β hβ]; exact le_top
  · dsimp only [pgeGlb]; rw [dif_neg hβ]
    exact qGlb_le _ (fun i => (us i).1.1 β) _ j

/-! ## Shift automorphisms and weak homogeneity of `PGe α` -/

private def Shift : Type 1 :=
  { s : ∀ α : Ordinal.{0}, Grp α // ∃ B : Ordinal.{0}, ∀ α, B ≤ α → s α = 0 }

private instance : Neg Shift where
  neg σ := ⟨fun α => -σ.1 α, let ⟨B, hB⟩ := σ.2; ⟨B, fun α hα => by simp [hB α hα]⟩⟩

private def shiftP (σ : Shift) (p : P) : P :=
  ⟨fun α => shiftQ (σ.1 α) (p.1 α),
   pBound p, fun α hα => show shiftQ (σ.1 α) (p.1 α) = ⊤ by
    rw [pBound_spec p hα, shiftQ_top]⟩

private lemma shiftP_neg_cancel (σ : Shift) (p : P) : shiftP (-σ) (shiftP σ p) = p :=
  Subtype.ext <| funext fun α => by
    change shiftQ (-σ.1 α) (shiftQ (σ.1 α) (p.1 α)) = p.1 α
    rw [← shiftQ_add, neg_add_cancel, shiftQ_zero]

private lemma shiftP_cancel_neg (σ : Shift) (p : P) : shiftP σ (shiftP (-σ) p) = p :=
  Subtype.ext <| funext fun α => by
    change shiftQ (σ.1 α) (shiftQ (-σ.1 α) (p.1 α)) = p.1 α
    rw [← shiftQ_add, add_neg_cancel, shiftQ_zero]

private lemma shiftP_le_iff (σ : Shift) (p₁ p₂ : P) :
    shiftP σ p₁ ≤ shiftP σ p₂ ↔ p₁ ≤ p₂ :=
  ⟨fun h α => (shiftQ_le_iff _ _ _).mp (h α), fun h α => (shiftQ_le_iff _ _ _).mpr (h α)⟩

private lemma shiftP_top (σ : Shift) : shiftP σ ⊤ = ⊤ := rfl

private lemma shiftP_fix_of_bound {σ : Shift} {p : P}
    (h : ∀ β < pBound p, σ.1 β = 0) : shiftP σ p = p :=
  Subtype.ext <| funext fun β => by
    by_cases hβ : β < pBound p
    · change shiftQ (σ.1 β) (p.1 β) = p.1 β; rw [h β hβ, shiftQ_zero]
    · change shiftQ (σ.1 β) (p.1 β) = p.1 β
      rw [pBound_spec p (le_of_not_gt hβ), shiftQ_top]

private def shiftAlpha (α : Ordinal.{0}) (d : Grp α) : Shift := by
  classical
  exact ⟨fun β => if h : β = α then h ▸ d else 0,
   Order.succ α, fun _ hβ => dif_neg (ne_of_gt (lt_of_lt_of_le (Order.lt_succ α) hβ))⟩

private lemma exists_weak_homog (α : Ordinal.{0}) (u₁ u₂ : PGe α) :
    ∃ σ : Shift, (∀ β < α, σ.1 β = 0) ∧ PCompat (shiftP σ u₁.1) u₂.1 := by
  classical
  let B := max (pBound u₁.1) (pBound u₂.1)
  let σ : Shift :=
    ⟨fun β =>
        if α ≤ β ∧ β < B then
          Finsupp.single (exists_disjoint_coord (u₁.1.1 β) (u₂.1.1 β)).choose 1
        else 0,
     B, fun β hβ => if_neg fun h => not_lt_of_ge hβ h.2⟩
  refine ⟨σ, fun β hβ => if_neg fun h => not_lt_of_ge h.1 hβ, fun β => ?_⟩
  by_cases hα : β < α
  · change QCompat (shiftQ (σ.1 β) (u₁.1.1 β)) (u₂.1.1 β)
    rw [u₁.2 β hα, shiftQ_top]; intro _ _ _ h; cases h
  · by_cases hB : β < B
    · have hcond : α ≤ β ∧ β < B := ⟨le_of_not_gt hα, hB⟩
      change QCompat (shiftQ (σ.1 β) (u₁.1.1 β)) (u₂.1.1 β)
      simp only [σ, if_pos hcond]
      exact (exists_disjoint_coord (u₁.1.1 β) (u₂.1.1 β)).choose_spec
    · have hge : B ≤ β := le_of_not_gt hB
      change QCompat (shiftQ (σ.1 β) (u₁.1.1 β)) (u₂.1.1 β)
      rw [pBound_spec u₂.1 (le_trans (le_max_right _ _) hge)]; intro _ _ _ _ h; cases h

open OMA.S_mo_434405

/-! ## Section 3: Names, Kripke-Joyal forcing, `ZFC`, and Rasiowa-Sikorski models -/

private lemma mk_option_lt_kap {α : Ordinal.{0}} {X : Type} (hX : #X < kap α) :
    #(Option X) < kap α := by
  have h1 : (1 : Cardinal.{0}) < kap α :=
    lt_trans (by norm_num : (1 : Cardinal.{0}) < Cardinal.aleph0) (aleph0_lt_kap α)
  have hsum : #(Option X) = #X + 1 := by simp
  rw [hsum]
  by_cases hinf : Cardinal.aleph0 ≤ #X
  · rwa [Cardinal.add_eq_left hinf (le_trans (by norm_num) hinf)]
  · exact lt_trans (Cardinal.add_lt_aleph0 (lt_of_not_ge hinf) (by norm_num)) (aleph0_lt_kap α)

private lemma mk_prod_lt_kap {α : Ordinal.{0}} {X Y : Type}
    (hX : #X < kap α) (hY : #Y < kap α) : #(X × Y) < kap α := by
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  refine Order.lt_succ_iff.mpr ?_
  calc #X * #Y ≤ mu α * mu α :=
        mul_le_mul' (Order.lt_succ_iff.mp hX) (Order.lt_succ_iff.mp hY)
    _ = mu α := Cardinal.mul_eq_self (aleph0_le_mu α)

/-- `< kap α`-closure diagonalizer on `PGe α`: simultaneously decides any `< kap α`-indexed family
of downward-closed predicates below `u₀`. -/
private lemma pge_decide {α : Ordinal.{0}} {J : Type} (hJ : #J < kap α)
    (u₀ : PGe α) (D : J → PGe α → Prop)
    (hmono : ∀ j {u₁ u₂ : PGe α}, u₂ ≤ u₁ → D j u₁ → D j u₂) :
    ∃ u : PGe α, u ≤ u₀ ∧ ∀ j : J, D j u ∨ ∀ u' ≤ u, ¬ D j u' := by
  classical
  let r : J → J → Prop := WellOrderingRel
  have hwf : WellFounded r := IsWellFounded.wf
  have hsub_lt : ∀ j : J, #(Option { k : J // r k j }) < kap α := fun j =>
    mk_option_lt_kap (lt_of_le_of_lt (Cardinal.mk_subtype_le _) hJ)
  let step : ∀ j : J, (∀ k : J, r k j → PGe α) → PGe α := fun j rec =>
    let fam : Option { k : J // r k j } → PGe α
      | none => u₀
      | some k => rec k.1 k.2
    if hc : ∀ a b, PCompat (fam a).1 (fam b).1 then
      let v := pgeGlb (hsub_lt j) fam hc
      if hd : ∃ w : PGe α, w ≤ v ∧ D j w then hd.choose else v
    else u₀
  let us : J → PGe α := WellFounded.fix hwf step
  have hus_eq : ∀ j, us j = step j (fun k _ => us k) := WellFounded.fix_eq hwf step
  have hprop : ∀ j : J, us j ≤ u₀ ∧ (∀ k : J, r k j → us j ≤ us k) ∧
      ((∃ w : PGe α, w ≤ us j ∧ D j w) → D j (us j)) := by
    intro j
    induction j using hwf.induction with
    | h j ih =>
      let fam : Option { k : J // r k j } → PGe α
        | none => u₀
        | some k => us k.1
      have hc : ∀ a b, PCompat (fam a).1 (fam b).1 := by
        intro a b
        cases a with
        | none =>
          cases b with
          | none => exact pcompat_of_le le_rfl le_rfl
          | some k => exact pcompat_of_le (ih k.1 k.2).1 le_rfl
        | some k₁ =>
          cases b with
          | none => exact pcompat_of_le le_rfl (ih k₁.1 k₁.2).1
          | some k₂ =>
            rcases trichotomous_of r k₁.1 k₂.1 with hlt | heq | hgt
            · exact pcompat_of_le ((ih k₂.1 k₂.2).2.1 k₁.1 hlt) le_rfl
            · cases Subtype.ext heq; exact pcompat_of_le le_rfl le_rfl
            · exact pcompat_of_le le_rfl ((ih k₁.1 k₁.2).2.1 k₂.1 hgt)
      let v : PGe α := pgeGlb (hsub_lt j) fam hc
      have hv0 : v ≤ u₀ := pgeGlb_le (hsub_lt j) fam hc none
      have hvk : ∀ k : J, r k j → v ≤ us k := fun k hk =>
        pgeGlb_le (hsub_lt j) fam hc (some ⟨k, hk⟩)
      have heq : us j = if hd : ∃ w : PGe α, w ≤ v ∧ D j w then hd.choose else v := by
        rw [hus_eq j]; dsimp only [step]; exact dif_pos hc
      by_cases hd : ∃ w : PGe α, w ≤ v ∧ D j w
      · rw [dif_pos hd] at heq
        have hw : hd.choose ≤ v ∧ D j hd.choose := hd.choose_spec
        refine ⟨heq.symm ▸ le_trans hw.1 hv0,
          fun k hk => heq.symm ▸ le_trans hw.1 (hvk k hk),
          fun _ => heq.symm ▸ hw.2⟩
      · rw [dif_neg hd] at heq
        refine ⟨heq.symm ▸ hv0, fun k hk => heq.symm ▸ hvk k hk, ?_⟩
        rintro ⟨w, hw, hdw⟩
        exact False.elim (hd ⟨w, heq ▸ hw, hdw⟩)
  let allFam : Option J → PGe α
    | none => u₀
    | some j => us j
  have hallC : ∀ a b, PCompat (allFam a).1 (allFam b).1 := by
    intro a b
    cases a with
    | none =>
      cases b with
      | none => exact pcompat_of_le le_rfl le_rfl
      | some j => exact pcompat_of_le (hprop j).1 le_rfl
    | some j₁ =>
      cases b with
      | none => exact pcompat_of_le le_rfl (hprop j₁).1
      | some j₂ =>
        rcases trichotomous_of r j₁ j₂ with hlt | rfl | hgt
        · exact pcompat_of_le ((hprop j₂).2.1 j₁ hlt) le_rfl
        · exact pcompat_of_le le_rfl le_rfl
        · exact pcompat_of_le le_rfl ((hprop j₁).2.1 j₂ hgt)
  let u := pgeGlb (mk_option_lt_kap hJ) allFam hallC
  refine ⟨u, pgeGlb_le _ allFam hallC none, fun j => ?_⟩
  have huj : u ≤ us j := pgeGlb_le _ allFam hallC (some j)
  by_cases hex : ∃ u' ≤ u, D j u'
  · rcases hex with ⟨u', hu', hdu'⟩
    exact Or.inl (hmono j huj ((hprop j).2.2 ⟨u', le_trans hu' huj, hdu'⟩))
  · exact Or.inr fun u' hu' hdu' => hex ⟨u', hu', hdu'⟩

private lemma shiftP_merge {α : Ordinal.{0}} {σ : Shift} (hσ : ∀ β < α, σ.1 β = 0)
    (r : PLt α) (u : PGe α) :
    shiftP σ (merge α r u) =
      merge α r ⟨shiftP σ u.1, fun β hβ => by
        change shiftQ (σ.1 β) (u.1.1 β) = ⊤; rw [u.2 β hβ, shiftQ_top]⟩ :=
  Subtype.ext <| funext fun β => by
    by_cases hβ : β < α
    · rw [merge_apply_lt _ _ hβ]
      change shiftQ (σ.1 β) ((merge α r u).1 β) = _
      rw [hσ β hβ, shiftQ_zero, merge_apply_lt _ _ hβ]
    · rw [merge_apply_ge _ _ hβ]
      change shiftQ (σ.1 β) ((merge α r u).1 β) = shiftQ (σ.1 β) (u.1.1 β)
      rw [merge_apply_ge _ _ hβ]

private lemma merge_le_of_bound {α : Ordinal.{0}} {p q : P} {u : PGe α}
    (hp : pBound p ≤ α) (hq : q ≤ p) : merge α (splitLt α q) u ≤ p := by
  intro β
  by_cases hβ : β < α
  · rw [merge_apply_lt _ _ hβ]
    have h1 : qCast (congrArg Subtype.val (iioVal_mk hβ)) (splitLt α q (iioMk hβ)) = q.1 β :=
      qCast_apply q.1 _
    rw [h1]; exact hq β
  · rw [pBound_spec p (le_trans hp (le_of_not_gt hβ))]; exact le_top

/-- Small-indexed `P`-names forming a `Type 1` forcing universe. -/
private inductive PName : Type 1 where
  | mk (ι : Type) (elem : ι → PName) (cond : ι → P) : PName

private def pRank : PName → Ordinal.{0}
  | .mk ι elem _ => ⨆ i : ι, Order.succ (pRank (elem i))

private lemma pRank_elem {ι : Type} (elem : ι → PName) (cond : ι → P) (i : ι) :
    pRank (elem i) < pRank (.mk ι elem cond) :=
  lt_of_lt_of_le (Order.lt_succ _)
    (le_ciSup (f := fun j : ι => Order.succ (pRank (elem j))) Ordinal.bddAbove_of_small i)

private def suppBound : PName → Ordinal.{0}
  | .mk ι elem cond => ⨆ i : ι, max (suppBound (elem i)) (pBound (cond i))

private lemma suppBound_elem {ι : Type} (elem : ι → PName) (cond : ι → P) (i : ι) :
    suppBound (elem i) ≤ suppBound (.mk ι elem cond) :=
  le_trans (le_max_left _ _)
    (le_ciSup (f := fun j : ι => max (suppBound (elem j)) (pBound (cond j)))
      Ordinal.bddAbove_of_small i)

private lemma pBound_cond {ι : Type} (elem : ι → PName) (cond : ι → P) (i : ι) :
    pBound (cond i) ≤ suppBound (.mk ι elem cond) :=
  le_trans (le_max_right _ _)
    (le_ciSup (f := fun j : ι => max (suppBound (elem j)) (pBound (cond j)))
      Ordinal.bddAbove_of_small i)

private def shiftName (σ : Shift) : PName → PName
  | .mk ι elem cond => .mk ι (fun i => shiftName σ (elem i)) (fun i => shiftP σ (cond i))

private lemma shiftName_neg_cancel (σ : Shift) : ∀ x : PName, shiftName (-σ) (shiftName σ x) = x
  | .mk ι elem cond => by
    simp only [shiftName, shiftName_neg_cancel σ, shiftP_neg_cancel]

private lemma shiftName_cancel_neg (σ : Shift) : ∀ x : PName, shiftName σ (shiftName (-σ) x) = x
  | .mk ι elem cond => by
    simp only [shiftName, shiftName_cancel_neg σ, shiftP_cancel_neg]

private lemma shiftName_fix {σ : Shift} :
    ∀ {x : PName}, (∀ β < suppBound x, σ.1 β = 0) → shiftName σ x = x
  | .mk ι elem cond, h => by
    simp only [shiftName, PName.mk.injEq, heq_eq_eq, true_and]
    refine ⟨funext fun i => shiftName_fix fun β hβ =>
        h β (lt_of_lt_of_le hβ (suppBound_elem elem cond i)),
      funext fun i => shiftP_fix_of_bound fun β hβ =>
        h β (lt_of_lt_of_le hβ (pBound_cond elem cond i))⟩

private def forcesEq (p : P) : PName → PName → Prop
  | .mk ι₁ e₁ c₁, .mk ι₂ e₂ c₂ =>
    (∀ i₁ : ι₁, ∀ q ≤ p, q ≤ c₁ i₁ →
      ∀ r ≤ q, ∃ s ≤ r, ∃ i₂ : ι₂, s ≤ c₂ i₂ ∧ forcesEq s (e₁ i₁) (e₂ i₂)) ∧
    (∀ i₂ : ι₂, ∀ q ≤ p, q ≤ c₂ i₂ →
      ∀ r ≤ q, ∃ s ≤ r, ∃ i₁ : ι₁, s ≤ c₁ i₁ ∧ forcesEq s (e₁ i₁) (e₂ i₂))
termination_by x _ => pRank x
decreasing_by
  all_goals exact pRank_elem e₁ c₁ i₁

private def forcesMem (p : P) (x : PName) : PName → Prop
  | .mk ι e c => ∀ q ≤ p, ∃ r ≤ q, ∃ i : ι, r ≤ c i ∧ forcesEq r x (e i)

private lemma forcesEq_mono {p q : P} (hq : q ≤ p) {x y : PName} (h : forcesEq p x y) :
    forcesEq q x y := by
  cases x with
  | mk ι₁ e₁ c₁ =>
    cases y with
    | mk ι₂ e₂ c₂ =>
      rw [forcesEq] at h ⊢
      exact ⟨fun i₁ q' hq' hc r hr => h.1 i₁ q' (le_trans hq' hq) hc r hr,
        fun i₂ q' hq' hc r hr => h.2 i₂ q' (le_trans hq' hq) hc r hr⟩

private lemma forcesEq_dense {p : P} {x y : PName}
    (h : ∀ q ≤ p, ∃ r ≤ q, forcesEq r x y) : forcesEq p x y := by
  cases x with
  | mk ι₁ e₁ c₁ =>
    cases y with
    | mk ι₂ e₂ c₂ =>
      rw [forcesEq]
      refine ⟨fun i₁ q hq hc r hr => ?_, fun i₂ q hq hc r hr => ?_⟩
      · rcases h r (le_trans hr hq) with ⟨r', hr', hfr⟩
        rw [forcesEq] at hfr
        rcases hfr.1 i₁ r' le_rfl (le_trans hr' (le_trans hr hc)) r' le_rfl with
          ⟨s, hs, i₂, hsc, heq⟩
        exact ⟨s, le_trans hs hr', i₂, hsc, heq⟩
      · rcases h r (le_trans hr hq) with ⟨r', hr', hfr⟩
        rw [forcesEq] at hfr
        rcases hfr.2 i₂ r' le_rfl (le_trans hr' (le_trans hr hc)) r' le_rfl with
          ⟨s, hs, i₁, hsc, heq⟩
        exact ⟨s, le_trans hs hr', i₁, hsc, heq⟩

private lemma forcesEq_refl : ∀ (x : PName) (p : P), forcesEq p x x
  | .mk ι e c, p => by
    rw [forcesEq]
    exact ⟨fun i _ _ hc r hr => ⟨r, le_rfl, i, le_trans hr hc, forcesEq_refl (e i) r⟩,
      fun i _ _ hc r hr => ⟨r, le_rfl, i, le_trans hr hc, forcesEq_refl (e i) r⟩⟩

private lemma forcesEq_symm : ∀ {x y : PName} {p : P}, forcesEq p x y → forcesEq p y x
  | .mk ι₁ e₁ c₁, .mk ι₂ e₂ c₂, p, h => by
    rw [forcesEq] at h ⊢
    refine ⟨fun i₂ q hq hc r hr => ?_, fun i₁ q hq hc r hr => ?_⟩
    · rcases h.2 i₂ q hq hc r hr with ⟨s, hs, i₁, hsc, heq⟩
      exact ⟨s, hs, i₁, hsc, forcesEq_symm heq⟩
    · rcases h.1 i₁ q hq hc r hr with ⟨s, hs, i₂, hsc, heq⟩
      exact ⟨s, hs, i₂, hsc, forcesEq_symm heq⟩
termination_by x _ _ _ => pRank x
decreasing_by
  all_goals exact pRank_elem e₁ c₁ i₁

private lemma forcesEq_trans_aux (rk : Ordinal.{0}) :
    ∀ {x y z : PName} {p : P}, pRank x = rk →
      forcesEq p x y → forcesEq p y z → forcesEq p x z := by
  induction rk using WellFoundedLT.induction with
  | ind rk ih =>
    rintro ⟨ι₁, e₁, c₁⟩ ⟨ι₂, e₂, c₂⟩ ⟨ι₃, e₃, c₃⟩ p rfl hxy hyz
    rw [forcesEq] at hxy hyz ⊢
    refine ⟨fun i₁ q hq hc₁ r hr => ?_, fun i₃ q hq hc₃ r hr => ?_⟩
    · rcases hxy.1 i₁ q hq hc₁ r hr with ⟨s₁, hs₁, i₂, hsc₂, he₁₂⟩
      rcases hyz.1 i₂ s₁ (le_trans hs₁ (le_trans hr hq)) hsc₂ s₁ le_rfl with
        ⟨s₂, hs₂, i₃, hsc₃, he₂₃⟩
      exact ⟨s₂, le_trans hs₂ hs₁, i₃, hsc₃,
        ih _ (pRank_elem e₁ c₁ i₁) rfl (forcesEq_mono hs₂ he₁₂) he₂₃⟩
    · rcases hyz.2 i₃ q hq hc₃ r hr with ⟨s₁, hs₁, i₂, hsc₂, he₂₃⟩
      rcases hxy.2 i₂ s₁ (le_trans hs₁ (le_trans hr hq)) hsc₂ s₁ le_rfl with
        ⟨s₂, hs₂, i₁, hsc₁, he₁₂⟩
      exact ⟨s₂, le_trans hs₂ hs₁, i₁, hsc₁,
        ih _ (pRank_elem e₁ c₁ i₁) rfl he₁₂ (forcesEq_mono hs₂ he₂₃)⟩

private lemma forcesEq_trans {x y z : PName} {p : P}
    (hxy : forcesEq p x y) (hyz : forcesEq p y z) : forcesEq p x z :=
  forcesEq_trans_aux (pRank x) rfl hxy hyz

private lemma forcesMem_mono {p q : P} (hq : q ≤ p) {x y : PName} (h : forcesMem p x y) :
    forcesMem q x y := by
  cases y with
  | mk ι e c => exact fun r hr => h r (le_trans hr hq)

private lemma forcesMem_dense {p : P} {x y : PName}
    (h : ∀ q ≤ p, ∃ r ≤ q, forcesMem r x y) : forcesMem p x y := by
  cases y with
  | mk ι e c =>
    intro q hq
    rcases h q hq with ⟨r, hr, hfr⟩
    rcases hfr r le_rfl with ⟨s, hs, i, hsc, heq⟩
    exact ⟨s, le_trans hs hr, i, hsc, heq⟩

private lemma forcesMem_of_elem {p : P} {x : PName} {ι : Type} {e : ι → PName} {c : ι → P}
    (i : ι) (hc : p ≤ c i) (hx : forcesEq p x (e i)) :
    forcesMem p x (.mk ι e c) :=
  fun q hq => ⟨q, le_rfl, i, le_trans hq hc, forcesEq_mono hq hx⟩

private lemma forcesMem_congr {p : P} {x₁ x₂ y₁ y₂ : PName}
    (hx : forcesEq p x₁ x₂) (hy : forcesEq p y₁ y₂) (hm : forcesMem p x₁ y₁) :
    forcesMem p x₂ y₂ := by
  cases y₁ with
  | mk ι₁ e₁ c₁ =>
    cases y₂ with
    | mk ι₂ e₂ c₂ =>
      intro q hq
      rcases hm q hq with ⟨r, hr, i₁, hrc₁, hxe₁⟩
      rw [forcesEq] at hy
      rcases hy.1 i₁ r (le_trans hr hq) hrc₁ r le_rfl with ⟨s, hs, i₂, hsc₂, he₁₂⟩
      have hsp : s ≤ p := le_trans hs (le_trans hr hq)
      exact ⟨s, le_trans hs hr, i₂, hsc₂,
        forcesEq_trans (forcesEq_symm (forcesEq_mono hsp hx))
          (forcesEq_trans (forcesEq_mono hs hxe₁) he₁₂)⟩

private lemma forcesEq_iff_mem {p : P} {x y : PName} :
    forcesEq p x y ↔ ∀ q ≤ p, ∀ z : PName, (forcesMem q z x ↔ forcesMem q z y) := by
  refine ⟨fun h q hq z =>
    ⟨forcesMem_congr (forcesEq_refl z q) (forcesEq_mono hq h),
     forcesMem_congr (forcesEq_refl z q) (forcesEq_symm (forcesEq_mono hq h))⟩, fun h => ?_⟩
  cases x with
  | mk ι₁ e₁ c₁ =>
    cases y with
    | mk ι₂ e₂ c₂ =>
      rw [forcesEq]
      refine ⟨fun i₁ q hq hc₁ r hr => ?_, fun i₂ q hq hc₂ r hr => ?_⟩
      · have hm : forcesMem q (e₁ i₁) (.mk ι₁ e₁ c₁) :=
          forcesMem_of_elem i₁ hc₁ (forcesEq_refl _ q)
        exact ((h q hq (e₁ i₁)).mp hm) r hr
      · have hm : forcesMem q (e₂ i₂) (.mk ι₂ e₂ c₂) :=
          forcesMem_of_elem i₂ hc₂ (forcesEq_refl _ q)
        rcases ((h q hq (e₂ i₂)).mpr hm) r hr with ⟨s, hs, i₁, hsc₁, heq⟩
        exact ⟨s, hs, i₁, hsc₁, forcesEq_symm heq⟩

private lemma forcesEq_shift_imp (σ : Shift) :
    ∀ {x y : PName} {p : P},
      forcesEq p x y → forcesEq (shiftP σ p) (shiftName σ x) (shiftName σ y)
  | .mk ι₁ e₁ c₁, .mk ι₂ e₂ c₂, p, h => by
    rw [forcesEq] at h
    dsimp only [shiftName]
    rw [forcesEq]
    refine ⟨fun i₁ q hq hc₁ r hr => ?_, fun i₂ q hq hc₂ r hr => ?_⟩
    · have hq' : shiftP (-σ) q ≤ p := by
        rw [← shiftP_le_iff σ, shiftP_cancel_neg]; exact hq
      have hc₁' : shiftP (-σ) q ≤ c₁ i₁ := by
        rw [← shiftP_le_iff σ, shiftP_cancel_neg]; exact hc₁
      have hr' : shiftP (-σ) r ≤ shiftP (-σ) q := (shiftP_le_iff (-σ) r q).mpr hr
      rcases h.1 i₁ _ hq' hc₁' _ hr' with ⟨s, hs, i₂, hsc₂, heq⟩
      refine ⟨shiftP σ s, ?_, i₂, (shiftP_le_iff σ _ _).mpr hsc₂, forcesEq_shift_imp σ heq⟩
      have := (shiftP_le_iff σ s (shiftP (-σ) r)).mpr hs
      rwa [shiftP_cancel_neg] at this
    · have hq' : shiftP (-σ) q ≤ p := by
        rw [← shiftP_le_iff σ, shiftP_cancel_neg]; exact hq
      have hc₂' : shiftP (-σ) q ≤ c₂ i₂ := by
        rw [← shiftP_le_iff σ, shiftP_cancel_neg]; exact hc₂
      have hr' : shiftP (-σ) r ≤ shiftP (-σ) q := (shiftP_le_iff (-σ) r q).mpr hr
      rcases h.2 i₂ _ hq' hc₂' _ hr' with ⟨s, hs, i₁, hsc₁, heq⟩
      refine ⟨shiftP σ s, ?_, i₁, (shiftP_le_iff σ _ _).mpr hsc₁, forcesEq_shift_imp σ heq⟩
      have := (shiftP_le_iff σ s (shiftP (-σ) r)).mpr hs
      rwa [shiftP_cancel_neg] at this
termination_by x _ _ _ => pRank x
decreasing_by
  all_goals exact pRank_elem e₁ c₁ i₁

private lemma forcesEq_shift (σ : Shift) {p : P} {x y : PName} :
    forcesEq (shiftP σ p) (shiftName σ x) (shiftName σ y) ↔ forcesEq p x y :=
  ⟨fun h => by
    simpa only [shiftP_neg_cancel, shiftName_neg_cancel] using forcesEq_shift_imp (-σ) h,
   forcesEq_shift_imp σ⟩

private lemma forcesMem_shift (σ : Shift) {p : P} {x y : PName} :
    forcesMem (shiftP σ p) (shiftName σ x) (shiftName σ y) ↔ forcesMem p x y := by
  have himp : ∀ (τ : Shift) {q : P} {a b : PName},
      forcesMem q a b → forcesMem (shiftP τ q) (shiftName τ a) (shiftName τ b) := by
    rintro τ q a ⟨ι, e, c⟩ h r hr
    have hr' : shiftP (-τ) r ≤ q := by rw [← shiftP_le_iff τ, shiftP_cancel_neg]; exact hr
    rcases h _ hr' with ⟨s, hs, i, hsc, heq⟩
    refine ⟨shiftP τ s, ?_, i, (shiftP_le_iff τ _ _).mpr hsc, (forcesEq_shift τ).mpr heq⟩
    have := (shiftP_le_iff τ s (shiftP (-τ) r)).mpr hs
    rwa [shiftP_cancel_neg] at this
  exact ⟨fun h => by
      simpa only [shiftP_neg_cancel, shiftName_neg_cancel] using himp (-σ) h,
    himp σ⟩

private def evalTerm {n : ℕ} (xs : Fin n → PName) : LSet.Term (Empty ⊕ Fin n) → PName
  | .var (Sum.inl e) => e.elim
  | .var (Sum.inr i) => xs i
  | .func f _ => f.elim

private lemma evalTerm_relabel {m n : ℕ} (g : Fin m → Fin n) (xs : Fin n → PName) :
    ∀ t : LSet.Term (Empty ⊕ Fin m),
      evalTerm xs (Term.relabel (Sum.map id g) t) = evalTerm (xs ∘ g) t
  | .var (Sum.inl e) => e.elim
  | .var (Sum.inr _) => rfl
  | .func f _ => f.elim

private lemma evalTerm_shift {n : ℕ} (σ : Shift) (xs : Fin n → PName) :
    ∀ t : LSet.Term (Empty ⊕ Fin n),
      evalTerm (fun i => shiftName σ (xs i)) t = shiftName σ (evalTerm xs t)
  | .var (Sum.inl e) => e.elim
  | .var (Sum.inr _) => rfl
  | .func f _ => f.elim

private def forces : {n : ℕ} → P → LSet.BoundedFormula Empty n → (Fin n → PName) → Prop
  | _, _, .falsum, _ => False
  | _, p, .equal t₁ t₂, xs => forcesEq p (evalTerm xs t₁) (evalTerm xs t₂)
  | _, p, .rel (l := 2) _ ts, xs => forcesMem p (evalTerm xs (ts 0)) (evalTerm xs (ts 1))
  | _, _, .rel (l := 0) R _, _ => R.elim
  | _, _, .rel (l := 1) R _, _ => R.elim
  | _, _, .rel (l := _ + 3) R _, _ => R.elim
  | _, p, .imp φ₁ φ₂, xs => ∀ q ≤ p, forces q φ₁ xs → forces q φ₂ xs
  | _, p, .all φ, xs => ∀ a : PName, forces p φ (Fin.snoc xs a)

private lemma forces_mono :
    ∀ {n : ℕ} {φ : LSet.BoundedFormula Empty n} {p q : P} {xs : Fin n → PName},
      q ≤ p → forces p φ xs → forces q φ xs
  | _, .falsum, _, _, _, _, h => h
  | _, .equal _ _, _, _, _, hq, h => forcesEq_mono hq h
  | _, .rel (l := 2) _ _, _, _, _, hq, h => forcesMem_mono hq h
  | _, .rel (l := 0) R _, _, _, _, _, _ => R.elim
  | _, .rel (l := 1) R _, _, _, _, _, _ => R.elim
  | _, .rel (l := _ + 3) R _, _, _, _, _, _ => R.elim
  | _, .imp _ _, _, _, _, hq, h => fun r hr => h r (le_trans hr hq)
  | _, .all _, _, _, _, hq, h => fun a => forces_mono hq (h a)

private lemma forces_dense :
    ∀ {n : ℕ} {φ : LSet.BoundedFormula Empty n} {p : P} {xs : Fin n → PName},
      (∀ q ≤ p, ∃ r ≤ q, forces r φ xs) → forces p φ xs
  | _, .falsum, p, _, h => by rcases h p le_rfl with ⟨_, _, hf⟩; exact hf
  | _, .equal _ _, _, _, h => forcesEq_dense h
  | _, .rel (l := 2) _ _, _, _, h => forcesMem_dense h
  | _, .rel (l := 0) R _, _, _, _ => R.elim
  | _, .rel (l := 1) R _, _, _, _ => R.elim
  | _, .rel (l := _ + 3) R _, _, _, _ => R.elim
  | _, .imp _ _, _, _, h => fun q hq h₁ =>
    forces_dense fun q' hq' => by
      rcases h q' (le_trans hq' hq) with ⟨r, hr, hfr⟩
      exact ⟨r, hr, hfr r le_rfl (forces_mono (le_trans hr hq') h₁)⟩
  | _, .all _, _, _, h => fun a =>
    forces_dense fun q hq => by
      rcases h q hq with ⟨r, hr, hfr⟩
      exact ⟨r, hr, hfr a⟩

private lemma forces_not {n : ℕ} {p : P} {φ : LSet.BoundedFormula Empty n}
    {xs : Fin n → PName} :
    forces p (∼φ) xs ↔ ∀ q ≤ p, ¬ forces q φ xs := Iff.rfl

private lemma forces_and {n : ℕ} {p : P} {φ₁ φ₂ : LSet.BoundedFormula Empty n}
    {xs : Fin n → PName} :
    forces p (φ₁ ⊓ φ₂) xs ↔ forces p φ₁ xs ∧ forces p φ₂ xs := by
  change (∀ q ≤ p, (∀ r ≤ q, forces r φ₁ xs → ∀ s ≤ r, ¬ forces s φ₂ xs) → False) ↔ _
  refine ⟨fun h => ⟨forces_dense fun q hq => ?_, forces_dense fun q hq => ?_⟩,
    fun ⟨h₁, h₂⟩ q hq hn => hn q le_rfl (forces_mono hq h₁) q le_rfl (forces_mono hq h₂)⟩
  · by_contra hno
    exact h q hq fun r hr h₁ => False.elim (hno ⟨r, hr, h₁⟩)
  · by_contra hno
    exact h q hq fun r hr _ s hs h₂ => hno ⟨s, le_trans hs hr, h₂⟩

private lemma forces_iff {n : ℕ} {p : P} {φ₁ φ₂ : LSet.BoundedFormula Empty n}
    {xs : Fin n → PName} :
    forces p (φ₁ ⇔ φ₂) xs ↔ ∀ q ≤ p, (forces q φ₁ xs ↔ forces q φ₂ xs) := by
  change forces p ((φ₁ ⟹ φ₂) ⊓ (φ₂ ⟹ φ₁)) xs ↔ _
  rw [forces_and]
  exact ⟨fun ⟨h₁, h₂⟩ q hq => ⟨h₁ q hq, h₂ q hq⟩,
    fun h => ⟨fun q hq => (h q hq).mp, fun q hq => (h q hq).mpr⟩⟩

private lemma forces_or {n : ℕ} {p : P} {φ₁ φ₂ : LSet.BoundedFormula Empty n}
    {xs : Fin n → PName} :
    forces p (φ₁ ⊔ φ₂) xs ↔ ∀ q ≤ p, ∃ r ≤ q, forces r φ₁ xs ∨ forces r φ₂ xs := by
  change (∀ q ≤ p, (∀ r ≤ q, ¬ forces r φ₁ xs) → forces q φ₂ xs) ↔ _
  refine ⟨fun h q hq => ?_, fun h q hq hn₁ => forces_dense fun r hr => ?_⟩
  · by_cases hex : ∃ r ≤ q, forces r φ₁ xs
    · rcases hex with ⟨r, hr, h₁⟩; exact ⟨r, hr, Or.inl h₁⟩
    · exact ⟨q, le_rfl, Or.inr (h q hq fun r hr h₁ => hex ⟨r, hr, h₁⟩)⟩
  · rcases h r (le_trans hr hq) with ⟨s, hs, h₁ | h₂⟩
    · exact False.elim (hn₁ s (le_trans hs hr) h₁)
    · exact ⟨s, hs, h₂⟩

private lemma forces_ex {n : ℕ} {p : P} {φ : LSet.BoundedFormula Empty (n + 1)}
    {xs : Fin n → PName} :
    forces p (∃' φ) xs ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ a : PName, forces r φ (Fin.snoc xs a) := by
  change (∀ q ≤ p, (∀ a : PName, ∀ r ≤ q, ¬ forces r φ (Fin.snoc xs a)) → False) ↔ _
  refine ⟨fun h q hq => ?_, fun h q hq hall => ?_⟩
  · by_contra hno
    exact h q hq fun a r hr hfr => hno ⟨r, hr, a, hfr⟩
  · rcases h q hq with ⟨r, hr, a, hfr⟩
    exact hall a r hr hfr

private lemma forces_reindex :
    ∀ {m n : ℕ} (φ : LSet.BoundedFormula Empty m) (g : Fin m → Fin n)
      (p : P) (xs : Fin n → PName),
      forces p (reindex g φ) xs ↔ forces p φ (xs ∘ g)
  | _, _, .falsum, _, _, _ => Iff.rfl
  | _, _, .equal t₁ t₂, g, p, xs => by
    simp only [reindex, forces, evalTerm_relabel]
  | _, _, .rel (l := 2) _ ts, g, p, xs => by
    simp only [reindex, forces, evalTerm_relabel]
  | _, _, .rel (l := 0) R _, _, _, _ => R.elim
  | _, _, .rel (l := 1) R _, _, _, _ => R.elim
  | _, _, .rel (l := _ + 3) R _, _, _, _ => R.elim
  | _, _, .imp φ₁ φ₂, g, p, xs => by
    simp only [reindex, forces, forces_reindex φ₁ g, forces_reindex φ₂ g]
  | _, _, .all φ, g, p, xs => by
    simp only [reindex, forces, forces_reindex φ]
    refine forall_congr' fun a => ?_
    have heq : (Fin.snoc xs a ∘ Fin.lastCases (Fin.last _) (fun i => (g i).castSucc)) =
        Fin.snoc (xs ∘ g) a := by
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    rw [heq]

private lemma forces_congr :
    ∀ {n : ℕ} (φ : LSet.BoundedFormula Empty n) {p : P} {xs ys : Fin n → PName},
      (∀ i, forcesEq p (xs i) (ys i)) → (forces p φ xs ↔ forces p φ ys)
  | _, .falsum, _, _, _, _ => Iff.rfl
  | _, .equal t₁ t₂, p, xs, ys, h => by
    have ht : ∀ t, forcesEq p (evalTerm xs t) (evalTerm ys t)
      | .var (Sum.inl e) => e.elim
      | .var (Sum.inr i) => h i
      | .func f _ => f.elim
    exact ⟨fun h12 => forcesEq_trans (forcesEq_symm (ht t₁)) (forcesEq_trans h12 (ht t₂)),
      fun h12 => forcesEq_trans (ht t₁) (forcesEq_trans h12 (forcesEq_symm (ht t₂)))⟩
  | _, .rel (l := 2) _ ts, p, xs, ys, h => by
    have ht : ∀ t, forcesEq p (evalTerm xs t) (evalTerm ys t)
      | .var (Sum.inl e) => e.elim
      | .var (Sum.inr i) => h i
      | .func f _ => f.elim
    exact ⟨forcesMem_congr (ht (ts 0)) (ht (ts 1)),
      forcesMem_congr (forcesEq_symm (ht (ts 0))) (forcesEq_symm (ht (ts 1)))⟩
  | _, .rel (l := 0) R _, _, _, _, _ => R.elim
  | _, .rel (l := 1) R _, _, _, _, _ => R.elim
  | _, .rel (l := _ + 3) R _, _, _, _, _ => R.elim
  | _, .imp φ₁ φ₂, p, xs, ys, h => by
    refine forall_congr' fun q => imp_congr_right fun hq => ?_
    have hq' : ∀ i, forcesEq q (xs i) (ys i) := fun i => forcesEq_mono hq (h i)
    rw [forces_congr φ₁ hq', forces_congr φ₂ hq']
  | _, .all φ, p, xs, ys, h => by
    refine forall_congr' fun a => forces_congr φ fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [forcesEq_refl]
    · simpa using h j

private lemma forces_shift :
    ∀ {n : ℕ} (φ : LSet.BoundedFormula Empty n) (σ : Shift) (p : P) (xs : Fin n → PName),
      forces (shiftP σ p) φ (fun i => shiftName σ (xs i)) ↔ forces p φ xs
  | _, .falsum, _, _, _ => Iff.rfl
  | _, .equal t₁ t₂, σ, p, xs => by
    simp only [forces, evalTerm_shift, forcesEq_shift]
  | _, .rel (l := 2) _ ts, σ, p, xs => by
    simp only [forces, evalTerm_shift, forcesMem_shift]
  | _, .rel (l := 0) R _, _, _, _ => R.elim
  | _, .rel (l := 1) R _, _, _, _ => R.elim
  | _, .rel (l := _ + 3) R _, _, _, _ => R.elim
  | _, .imp φ₁ φ₂, σ, p, xs => by
    constructor
    · intro h q hq h₁
      have hsq : shiftP σ q ≤ shiftP σ p := (shiftP_le_iff σ q p).mpr hq
      exact (forces_shift φ₂ σ q xs).mp (h _ hsq ((forces_shift φ₁ σ q xs).mpr h₁))
    · intro h q hq h₁
      have hq' : shiftP (-σ) q ≤ p := by rw [← shiftP_le_iff σ, shiftP_cancel_neg]; exact hq
      have hxs : (fun i => shiftName (-σ) (shiftName σ (xs i))) = xs :=
        funext fun i => shiftName_neg_cancel σ (xs i)
      have h₁' : forces (shiftP (-σ) q) φ₁ xs := by
        rw [← hxs]; exact (forces_shift φ₁ (-σ) q _).mpr h₁
      have h₂' := (forces_shift φ₂ σ (shiftP (-σ) q) xs).mpr (h _ hq' h₁')
      rwa [shiftP_cancel_neg] at h₂'
  | _, .all φ, σ, p, xs => by
    constructor
    · intro h a
      have hsn : (fun i => shiftName σ ((Fin.snoc xs a : Fin _ → PName) i)) =
          Fin.snoc (fun i => shiftName σ (xs i)) (shiftName σ a) := by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      exact (forces_shift φ σ p (Fin.snoc xs a)).mp (hsn ▸ h (shiftName σ a))
    · intro h a
      have hsn : Fin.snoc (fun i => shiftName σ (xs i)) a =
          fun i => shiftName σ ((Fin.snoc xs (shiftName (-σ) a) : Fin _ → PName) i) := by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [shiftName_cancel_neg]
      rw [hsn]
      exact (forces_shift φ σ p _).mpr (h (shiftName (-σ) a))

/-- Weak homogeneity of the tail forcing `PGe α`: formulas with parameters supported below `α`
depend only on the `< α` part of a condition. -/
private lemma forces_weak_homog {n : ℕ} {α : Ordinal.{0}} {r : PLt α} {u₁ u₂ : PGe α}
    {φ : LSet.BoundedFormula Empty n} {xs : Fin n → PName}
    (hxs : ∀ i, suppBound (xs i) ≤ α)
    (h : forces (merge α r u₁) φ xs) :
    forces (merge α r u₂) φ xs := by
  refine forces_dense fun q hq => ?_
  have hqs : merge α (splitLt α q) (splitGe α q) ≤ merge α r u₂ := by
    rwa [merge_split]
  have hr' : ∀ b, splitLt α q b ≤ r b := (merge_le_merge.mp hqs).1
  rcases exists_weak_homog α u₁ (splitGe α q) with ⟨σ, hσ, hcomp⟩
  have hle₁ : merge α (splitLt α q) u₁ ≤ merge α r u₁ := merge_le_merge.mpr ⟨hr', le_rfl⟩
  have hf₁ : forces (shiftP σ (merge α (splitLt α q) u₁)) φ (fun i => shiftName σ (xs i)) :=
    (forces_shift φ σ _ xs).mpr (forces_mono hle₁ h)
  have hfix : (fun i => shiftName σ (xs i)) = xs :=
    funext fun i => shiftName_fix fun β hβ => hσ β (lt_of_lt_of_le hβ (hxs i))
  rw [hfix, shiftP_merge hσ] at hf₁
  let u₁s : PGe α := ⟨shiftP σ u₁.1, fun β hβ => by
    change shiftQ (σ.1 β) (u₁.1.1 β) = ⊤; rw [u₁.2 β hβ, shiftQ_top]⟩
  have hpc : PCompat (merge α (splitLt α q) u₁s) q := by
    intro β
    by_cases hβ : β < α
    · rw [merge_apply_lt _ _ hβ]
      have he : qCast (congrArg Subtype.val (iioVal_mk hβ)) (splitLt α q (iioMk hβ)) = q.1 β :=
        qCast_apply q.1 _
      rw [he]; exact fun _ _ _ h1 h2 => Option.some.inj (h1.symm.trans h2)
    · rw [merge_apply_ge _ _ hβ]
      have hge : (splitGe α q).1.1 β = q.1 β := if_neg hβ
      simpa only [hge] using hcomp β
  exact ⟨infCompat (merge α (splitLt α q) u₁s) q, infCompat_le_right hpc,
    forces_mono (infCompat_le_left hpc) hf₁⟩

/-! ## Ground check-names and forcing of all `ZFC` axioms -/

private def cSet {ι : Type} (f : ι → PName) : PName :=
  .mk ι f (fun _ => ⊤)

private lemma suppBound_cSet {ι : Type} (f : ι → PName) (h : ∀ i, suppBound (f i) = 0) :
    suppBound (cSet f) = 0 := by
  have hp0 : pBound (⊤ : P) = 0 :=
    le_antisymm (pBound_le_of fun _ _ => rfl) (OrderBot.bot_le _)
  refine le_antisymm ?_ (OrderBot.bot_le _)
  exact ciSup_le' fun i => by rw [h i, hp0, max_self]

private lemma forcesMem_cSet {p : P} {x : PName} {ι : Type} {f : ι → PName} :
    forcesMem p x (cSet f) ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ i : ι, forcesEq r x (f i) := by
  simp only [forcesMem, cSet, le_top, true_and]

private def cEmpty : PName := cSet (PEmpty.elim : PEmpty → PName)

private def cUPair (a b : PName) : PName := cSet (fun t : Bool => if t then a else b)

private def cSucc (a : PName) : PName :=
  match a with
  | .mk ι e c => .mk (Option ι) (fun o => Option.casesOn o a e) (fun o => Option.casesOn o ⊤ c)

private def cNat : ℕ → PName
  | 0 => cEmpty
  | n + 1 => cSucc (cNat n)

private def cOmega : PName := cSet cNat

private lemma forces_foralls :
    ∀ (k : ℕ) (φ : LSet.BoundedFormula Empty k) (p : P),
      forces p (foralls k φ) Fin.elim0 ↔ ∀ xs : Fin k → PName, forces p φ xs
  | 0, φ, p =>
    ⟨fun h xs => (Subsingleton.elim Fin.elim0 xs) ▸ h, fun h => h Fin.elim0⟩
  | k + 1, φ, p => by
    simp only [foralls, forces_foralls k, forces]
    exact ⟨fun h xs => by simpa using h (Fin.init xs) (xs (Fin.last k)),
      fun h ys a => h (Fin.snoc ys a)⟩

private lemma forces_axExtensionality : forces ⊤ axExtensionality Fin.elim0 := by
  intro x y q _ h
  refine forcesEq_iff_mem.mpr fun r hr z => ?_
  exact forces_iff.mp (h z) r hr

private lemma forces_axEmpty : forces ⊤ axEmpty Fin.elim0 := by
  refine forces_ex.mpr fun q _ => ⟨q, le_rfl, cEmpty, fun z r _ hm => ?_⟩
  rcases hm r le_rfl with ⟨_, _, i, _⟩
  exact i.elim

private lemma forces_axPairing : forces ⊤ axPairing Fin.elim0 := by
  intro a b
  refine forces_ex.mpr fun q _ => ⟨q, le_rfl, cUPair a b, fun z => forces_iff.mpr fun r _ => ?_⟩
  change forcesMem r z (cSet (fun t : Bool => if t then a else b)) ↔
    forces r (Term.bdEqual &3 &0 ⊔ Term.bdEqual &3 &1) _
  rw [forces_or, forcesMem_cSet]
  refine ⟨fun h s hs => ?_, fun h s hs => ?_⟩
  · rcases h s hs with ⟨t, ht, (_ | _), heq⟩
    · exact ⟨t, ht, Or.inr heq⟩
    · exact ⟨t, ht, Or.inl heq⟩
  · rcases h s hs with ⟨t, ht, ha | hb⟩
    · exact ⟨t, ht, true, ha⟩
    · exact ⟨t, ht, false, hb⟩

private def pSubIdx : PName → Type
  | .mk κ _ _ => κ

private def pSubElem : (y : PName) → pSubIdx y → PName
  | .mk _ ey _ => ey

private def pSubCond : (y : PName) → pSubIdx y → P
  | .mk _ _ cy => cy

private lemma forces_axUnion : forces ⊤ axUnion Fin.elim0 := by
  rintro ⟨ι, e, c⟩
  let u : PName := .mk (Σ i : ι, { j : pSubIdx (e i) // PCompat (c i) (pSubCond (e i) j) })
    (fun s => pSubElem (e s.1) s.2.1) (fun s => infCompat (c s.1) (pSubCond (e s.1) s.2.1))
  refine forces_ex.mpr fun q _ => ⟨q, le_rfl, u, fun z => forces_iff.mpr fun r _ => ?_⟩
  change forcesMem r z u ↔ forces r (∃' (memF &3 &0 ⊓ memF &2 &3)) _
  rw [forces_ex]
  have hmem_sub : ∀ (y : PName) (t : P) (w : PName) (j : pSubIdx y),
      t ≤ pSubCond y j → forcesEq t w (pSubElem y j) → forcesMem t w y := by
    rintro ⟨κ, ey, cy⟩ t w j htj hw; exact forcesMem_of_elem j htj hw
  have hunpack_sub : ∀ (y : PName) (t : P) (w : PName),
      forcesMem t w y → ∃ t' ≤ t, ∃ j : pSubIdx y,
        t' ≤ pSubCond y j ∧ forcesEq t' w (pSubElem y j) := by
    rintro ⟨κ, ey, cy⟩ t w hm; exact hm t le_rfl
  refine ⟨fun h s hs => ?_, fun h s hs => ?_⟩
  · rcases h s hs with ⟨t, ht, ⟨i, ⟨j, hpc⟩⟩, htp, hze⟩
    refine ⟨t, ht, e i, forces_and.mpr ⟨?_, ?_⟩⟩
    · exact forcesMem_of_elem i (le_trans htp (infCompat_le_left hpc)) (forcesEq_refl _ t)
    · exact hmem_sub (e i) t z j (le_trans htp (infCompat_le_right hpc)) hze
  · rcases h s hs with ⟨t₁, ht₁, y, hyz⟩
    rcases forces_and.mp hyz with ⟨hym, hzm⟩
    rcases hym t₁ le_rfl with ⟨t₂, ht₂, i, htc, hye⟩
    have hze : forcesMem t₂ z (e i) :=
      forcesMem_congr (forcesEq_refl z t₂) hye (forcesMem_mono ht₂ hzm)
    rcases hunpack_sub (e i) t₂ z hze with ⟨t₃, ht₃, j, htj, hzej⟩
    have h1 : t₃ ≤ c i := le_trans ht₃ htc
    exact ⟨t₃, le_trans ht₃ (le_trans ht₂ ht₁),
      ⟨i, ⟨j, pcompat_of_le h1 htj⟩⟩, le_infCompat h1 htj, hzej⟩

private lemma forces_axPower : forces ⊤ axPower Fin.elim0 := by
  rintro ⟨ι, e, c⟩
  rcases card_lt_kap_of_ord #ι with ⟨α₀, hα₀⟩
  let α : Ordinal.{0} := max α₀ (suppBound (.mk ι e c))
  have hι : #ι < kap α := lt_of_lt_of_le hα₀ (kap_mono (le_max_left _ _))
  have hsb : suppBound (.mk ι e c) ≤ α := le_max_right _ _
  let J : Type := ι × PLt α
  have hJ : #J < kap α := mk_prod_lt_kap hι (mk_plt_lt_kap α)
  let Good : Set J := { s : J | merge α s.2 ⊤ ≤ c s.1 }
  let subName : Set Good → PName := fun S =>
    .mk S (fun s => e s.1.1.1) (fun s => merge α s.1.1.2 ⊤)
  let pw : PName := cSet subName
  refine forces_ex.mpr fun q _ => ⟨q, le_rfl, pw, fun y => forces_iff.mpr fun p _ => ?_⟩
  change forcesMem p y pw ↔ forces p (∀' (memF &3 &2 ⟹ memF &3 &0)) _
  refine ⟨fun h z p₁ hp₁ hzy => forcesMem_dense fun p₂ hp₂ => ?_,
    fun h => forcesMem_cSet.mpr fun p₁ hp₁ => ?_⟩
  · rcases forcesMem_cSet.mp h p₂ (le_trans hp₂ hp₁) with ⟨p₃, hp₃, S, hyeq⟩
    have hzs : forcesMem p₃ z (subName S) :=
      forcesMem_congr (forcesEq_refl z p₃) hyeq (forcesMem_mono (le_trans hp₃ hp₂) hzy)
    rcases hzs p₃ le_rfl with ⟨p₄, hp₄, s, hpm, hze⟩
    exact ⟨p₄, le_trans hp₄ hp₃,
      forcesMem_of_elem s.1.1.1 (le_trans hpm s.1.2) hze⟩
  · let r₀ := splitLt α p₁
    let u₀ := splitGe α p₁
    let D : J → PGe α → Prop := fun s u =>
      (∀ b, s.2 b ≤ r₀ b) ∧ merge α s.2 ⊤ ≤ c s.1 ∧ forcesMem (merge α s.2 u) (e s.1) y
    rcases pge_decide hJ u₀ D (fun s {u₁ u₂} hu ⟨h1, h2, h3⟩ =>
      ⟨h1, h2, forcesMem_mono (merge_le_merge.mpr ⟨fun _ => le_rfl, hu⟩) h3⟩) with
      ⟨u, hu, hdec⟩
    let S : Set Good := { s : Good | D s.1 u }
    let p₂ := merge α r₀ u
    have hp₂ : p₂ ≤ p₁ := by
      rw [← merge_split α p₁]; exact merge_le_merge.mpr ⟨fun _ => le_rfl, hu⟩
    refine ⟨p₂, hp₂, S, ?_⟩
    cases y with
    | mk ιy ey cy =>
      rw [forcesEq]
      refine ⟨fun jy q₁ hq₁ hcy q₂ hq₂ => ?_, fun s q₁ hq₁ hcs q₂ hq₂ => ?_⟩
      · have hq₂p : q₂ ≤ p := le_trans hq₂ (le_trans hq₁ (le_trans hp₂ hp₁))
        have hmemy : forcesMem q₂ (ey jy) (.mk ιy ey cy) :=
          forcesMem_of_elem jy (le_trans hq₂ hcy) (forcesEq_refl _ q₂)
        have hmemx : forcesMem q₂ (ey jy) (.mk ι e c) := h (ey jy) q₂ hq₂p hmemy
        rcases hmemx q₂ le_rfl with ⟨q₃, hq₃, i, hq₃c, heq⟩
        have hq₃p₂ : merge α (splitLt α q₃) (splitGe α q₃) ≤ merge α r₀ u := by
          rw [merge_split]; exact le_trans hq₃ (le_trans hq₂ hq₁)
        rcases merge_le_merge.mp hq₃p₂ with ⟨hr₃, hu₃⟩
        have hmc : merge α (splitLt α q₃) ⊤ ≤ c i :=
          merge_le_of_bound (le_trans (pBound_cond e c i) hsb) hq₃c
        have hmem3 : forcesMem (merge α (splitLt α q₃) (splitGe α q₃)) (e i) (.mk ιy ey cy) := by
          rw [merge_split]
          exact forcesMem_congr heq (forcesEq_refl _ q₃) (forcesMem_mono hq₃ hmemy)
        have hd3 : D (i, splitLt α q₃) (splitGe α q₃) := ⟨hr₃, hmc, hmem3⟩
        have hdu : D (i, splitLt α q₃) u :=
          (hdec (i, splitLt α q₃)).resolve_right fun hno => hno _ hu₃ hd3
        have hq₃m : q₃ ≤ merge α (splitLt α q₃) ⊤ := by
          conv_lhs => rw [← merge_split α q₃]
          exact merge_le_merge.mpr ⟨fun _ => le_rfl, le_top⟩
        exact ⟨q₃, hq₃, ⟨⟨(i, splitLt α q₃), hmc⟩, hdu⟩, hq₃m, heq⟩
      · have hq₂p₂ : merge α (splitLt α q₂) (splitGe α q₂) ≤ merge α r₀ u := by
          rw [merge_split]; exact le_trans hq₂ hq₁
        have hq₂cs : merge α (splitLt α q₂) (splitGe α q₂) ≤ merge α s.1.1.2 ⊤ := by
          rw [merge_split]; exact le_trans hq₂ hcs
        have hq₂m : q₂ ≤ merge α s.1.1.2 u := by
          conv_lhs => rw [← merge_split α q₂]
          exact merge_le_merge.mpr ⟨(merge_le_merge.mp hq₂cs).1, (merge_le_merge.mp hq₂p₂).2⟩
        rcases forcesMem_mono hq₂m s.2.2.2 q₂ le_rfl with ⟨q₃, hq₃, jy, hq₃c, heq⟩
        exact ⟨q₃, hq₃, jy, hq₃c, forcesEq_symm heq⟩

private lemma forces_axInfinity : forces ⊤ axInfinity Fin.elim0 := by
  refine forces_ex.mpr fun q _ => ⟨q, le_rfl, cOmega, forces_and.mpr ⟨?_, ?_⟩⟩
  · refine forces_ex.mpr fun r _ => ⟨r, le_rfl, cEmpty, forces_and.mpr ⟨?_, ?_⟩⟩
    · exact forcesMem_of_elem (0 : ℕ) le_top (forcesEq_refl _ r)
    · intro z s _ hm
      rcases hm s le_rfl with ⟨_, _, i, _⟩; exact i.elim
  · intro x r _ hxm
    refine forces_ex.mpr fun r₁ hr₁ => ?_
    rcases hxm r₁ hr₁ with ⟨r₂, hr₂, n, _, hxn⟩
    refine ⟨r₂, hr₂, cSucc (cNat n), forces_and.mpr ⟨?_, ?_⟩⟩
    · exact forcesMem_of_elem (n + 1) le_top (forcesEq_refl _ r₂)
    · intro z
      refine forces_iff.mpr fun s hs => ?_
      change forcesMem s z (cSucc (cNat n)) ↔
        forces s (memF &3 &1 ⊔ Term.bdEqual &3 &1) _
      rw [forces_or]
      have hxn' : forcesEq s x (cNat n) := forcesEq_mono hs hxn
      cases hcn : cNat n with
      | mk ι e c =>
        rw [hcn] at hxn'
        change forcesMem s z (cSucc (.mk ι e c)) ↔
          ∀ q ≤ s, ∃ r ≤ q, forcesMem r z x ∨ forcesEq r z x
        refine ⟨fun hm t ht => ?_, fun hor t ht => ?_⟩
        · rcases hm t ht with ⟨t', ht', (_ | i), htc, hze⟩
          · exact ⟨t', ht', Or.inr (forcesEq_trans hze
              (forcesEq_symm (forcesEq_mono (le_trans ht' ht) hxn')))⟩
          · refine ⟨t', ht', Or.inl (forcesMem_congr (forcesEq_refl _ t')
              (forcesEq_symm (forcesEq_mono (le_trans ht' ht) hxn'))
              (forcesMem_of_elem i htc hze))⟩
        · rcases hor t ht with ⟨t', ht', hmem | heq⟩
          · have hm' : forcesMem t' z (.mk ι e c) :=
              forcesMem_congr (forcesEq_refl _ t')
                (forcesEq_mono (le_trans ht' ht) hxn') hmem
            rcases hm' t' le_rfl with ⟨t'', ht'', i, htc, hze⟩
            exact ⟨t'', le_trans ht'' ht', some i, htc, hze⟩
          · exact ⟨t', ht', none, le_top,
              forcesEq_trans heq (forcesEq_mono (le_trans ht' ht) hxn')⟩

private lemma forces_axRegularity : forces ⊤ axRegularity Fin.elim0 := by
  intro x p _ hne
  refine forces_ex.mpr fun q hq => ?_
  have hex : ∃ rk : Ordinal.{0}, ∃ r ≤ q, ∃ y : PName, pRank y = rk ∧ forcesMem r y x := by
    rcases (forces_ex.mp hne) q hq with ⟨r, hr, y, hy⟩
    exact ⟨pRank y, r, hr, y, rfl, hy⟩
  classical
  let P_ord : Set Ordinal.{0} :=
    { rk | ∃ r ≤ q, ∃ y : PName, pRank y = rk ∧ forcesMem r y x }
  rcases WellFounded.min_mem wellFounded_lt P_ord hex with ⟨r, hr, y, hyrk, hym⟩
  refine ⟨r, hr, y, forces_and.mpr ⟨hym, fun z s hs hzy t ht hzx => ?_⟩⟩
  cases y with
  | mk ι e c =>
    rcases hzy t ht with ⟨t', ht', i, _, hze⟩
    have heix : forcesMem t' (e i) x :=
      forcesMem_congr hze (forcesEq_refl x t') (forcesMem_mono ht' hzx)
    have hmem : pRank (e i) ∈ P_ord :=
      ⟨t', le_trans ht' (le_trans ht (le_trans hs hr)), e i, rfl, heix⟩
    exact WellFounded.not_lt_min wellFounded_lt P_ord hmem (hyrk ▸ pRank_elem e c i)

private lemma forces_memF_bd {n : ℕ} (p : P) (i j : Fin n) (xs : Fin n → PName) :
    forces p (memF &i &j) xs ↔ forcesMem p (xs i) (xs j) := Iff.rfl

private lemma forces_axChoice : forces ⊤ axChoice Fin.elim0 := by
  rintro ⟨ι, e, c⟩ p₀ _ hfam
  refine forces_ex.mpr fun p₁ hp₁ => ?_
  rcases card_lt_kap_of_ord #ι with ⟨α₀, hα₀⟩
  let α : Ordinal.{0} := max α₀ (max (suppBound (.mk ι e c)) (pBound p₁))
  have hι : #ι < kap α := lt_of_lt_of_le hα₀ (kap_mono (le_max_left _ _))
  have hsb : suppBound (.mk ι e c) ≤ α := le_trans (le_max_left _ _) (le_max_right _ _)
  have hpb : pBound p₁ ≤ α := le_trans (le_max_right _ _) (le_max_right _ _)
  let J : Type := ι × PLt α
  have hJ : #J < kap α := mk_prod_lt_kap hι (mk_plt_lt_kap α)
  classical
  let wo : ι → ι → Prop := WellOrderingRel
  have hwf : WellFounded wo := IsWellFounded.wf
  let D : J → PGe α → Prop := fun s u =>
    merge α s.2 ⊤ ≤ p₁ ∧ merge α s.2 ⊤ ≤ c s.1 ∧
    (∀ k : ι, wo k s.1 → ∀ q' ≤ merge α s.2 u, q' ≤ c k → ¬ forcesEq q' (e s.1) (e k)) ∧
    ∃ z : PName, forcesMem (merge α s.2 u) z (e s.1)
  rcases pge_decide hJ (splitGe α p₁) D (fun s {u₁ u₂} hu ⟨h1, h2, h3, z, hz⟩ => by
    have hm : merge α s.2 u₂ ≤ merge α s.2 u₁ := merge_le_merge.mpr ⟨fun _ => le_rfl, hu⟩
    exact ⟨h1, h2, fun k hk q' hq' => h3 k hk q' (le_trans hq' hm),
      z, forcesMem_mono hm hz⟩) with ⟨u, hu, hdec⟩
  let pltCompat : PLt α → PLt α → Prop := fun r₁ r₂ =>
    ∀ b : IioS α, QCompat (r₁ b) (r₂ b)
  let E : ι → Set (PLt α) := fun i => { r : PLt α | D (i, r) u }
  have hmax : ∀ i : ι, ∃ A : Set (PLt α), A ⊆ E i ∧
      (∀ r₁ ∈ A, ∀ r₂ ∈ A, pltCompat r₁ r₂ → r₁ = r₂) ∧
      (∀ r ∈ E i, ∃ ra ∈ A, pltCompat r ra) := fun i => by
    let C : Set (Set (PLt α)) :=
      { A | A ⊆ E i ∧ ∀ r₁ ∈ A, ∀ r₂ ∈ A, pltCompat r₁ r₂ → r₁ = r₂ }
    have hzorn : ∀ K ⊆ C, IsChain (· ⊆ ·) K → ∃ ub ∈ C, ∀ A ∈ K, A ⊆ ub := by
      intro K hK hch
      refine ⟨⋃₀ K, ⟨fun r ⟨A, hAK, hrA⟩ => (hK hAK).1 hrA, ?_⟩,
        fun A hAK => Set.subset_sUnion_of_mem hAK⟩
      rintro r₁ ⟨A₁, hA₁, hr₁⟩ r₂ ⟨A₂, hA₂, hr₂⟩ hc'
      rcases hch.total hA₁ hA₂ with h12 | h21
      · exact (hK hA₂).2 r₁ (h12 hr₁) r₂ hr₂ hc'
      · exact (hK hA₁).2 r₁ hr₁ r₂ (h21 hr₂) hc'
    rcases zorn_subset C hzorn with ⟨A, hAmem, hAmax⟩
    refine ⟨A, hAmem.1, hAmem.2, fun r hr => ?_⟩
    by_contra hno
    have hins : insert r A ∈ C := by
      refine ⟨Set.insert_subset hr hAmem.1, ?_⟩
      rintro r₁ (rfl | hr₁) r₂ (rfl | hr₂) hc'
      · rfl
      · exact False.elim (hno ⟨r₂, hr₂, hc'⟩)
      · exact False.elim (hno ⟨r₁, hr₁, fun b g b₁ b₂ h1 h2 => (hc' b g b₂ b₁ h2 h1).symm⟩)
      · exact hAmem.2 r₁ hr₁ r₂ hr₂ hc'
    have hsub : insert r A ⊆ A := hAmax hins (Set.subset_insert r A)
    exact hno ⟨r, hsub (Set.mem_insert r A),
      fun b g b₁ b₂ h1 h2 => Option.some.inj (h1.symm.trans h2)⟩
  let A : ι → Set (PLt α) := fun i => (hmax i).choose
  let wit : (i : ι) → (r : A i) → PName := fun i r => ((hmax i).choose_spec.1 r.2).2.2.2.choose
  have hwit : ∀ (i : ι) (r : A i), forcesMem (merge α r.1 u) (wit i r) (e i) :=
    fun i r => ((hmax i).choose_spec.1 r.2).2.2.2.choose_spec
  have huniq_idx : ∀ {i₁ i₂ : ι} {r₁ : A i₁} {r₂ : A i₂} {w : P},
      w ≤ merge α r₁.1 u → w ≤ merge α r₂.1 u → forcesEq w (e i₁) (e i₂) →
      Sigma.mk i₁ r₁ = (Sigma.mk i₂ r₂ : Σ i, A i) := by
    intro i₁ i₂ r₁ r₂ w hw₁ hw₂ heq
    have hd₁ : D (i₁, r₁.1) u := (hmax i₁).choose_spec.1 r₁.2
    have hd₂ : D (i₂, r₂.1) u := (hmax i₂).choose_spec.1 r₂.2
    have hwc₂ : w ≤ c i₂ :=
      le_trans hw₂ (le_trans (merge_le_merge.mpr ⟨fun _ => le_rfl, le_top⟩) hd₂.2.1)
    have hwc₁ : w ≤ c i₁ :=
      le_trans hw₁ (le_trans (merge_le_merge.mpr ⟨fun _ => le_rfl, le_top⟩) hd₁.2.1)
    rcases trichotomous_of wo i₁ i₂ with hlt | rfl | hgt
    · exact False.elim (hd₂.2.2.1 i₁ hlt w hw₂ hwc₁ (forcesEq_symm heq))
    · have hrw₁ : ∀ b, splitLt α w b ≤ r₁.1 b := by
        rw [← merge_split α w] at hw₁; exact (merge_le_merge.mp hw₁).1
      have hrw₂ : ∀ b, splitLt α w b ≤ r₂.1 b := by
        rw [← merge_split α w] at hw₂; exact (merge_le_merge.mp hw₂).1
      have hpc : pltCompat r₁.1 r₂.1 := fun b g b₁ b₂ h1 h2 =>
        Option.some.inj ((hrw₁ b g b₁ h1).symm.trans (hrw₂ b g b₂ h2))
      have hreq : r₁ = r₂ := Subtype.ext ((hmax i₁).choose_spec.2.1 r₁.1 r₁.2 r₂.1 r₂.2 hpc)
      rw [hreq]
    · exact False.elim (hd₁.2.2.1 i₂ hgt w hw₁ hwc₂ heq)
  let ch : PName := .mk (Σ i : ι, A i) (fun s => wit s.1 s.2) (fun s => merge α s.2.1 u)
  let p₂ : P := merge α (splitLt α p₁) u
  have hp₂ : p₂ ≤ p₁ := by
    rw [← merge_split α p₁]; exact merge_le_merge.mpr ⟨fun _ => le_rfl, hu⟩
  refine ⟨p₂, hp₂, ch, fun y q hq hyx => forces_ex.mpr fun q₁ hq₁ => ?_⟩
  let S_idx : Set ι := { i : ι | ∃ q' ≤ q₁, q' ≤ c i ∧ forcesEq q' y (e i) }
  have hSne : S_idx.Nonempty := by
    rcases forcesMem_mono hq₁ hyx q₁ le_rfl with ⟨q', hq', i, hqc, heq⟩
    exact ⟨i, q', hq', hqc, heq⟩
  let i : ι := hwf.min S_idx hSne
  rcases hwf.min_mem S_idx hSne with ⟨q₂, hq₂, hq₂c, hyei⟩
  have hq₂p₁ : q₂ ≤ p₁ := le_trans hq₂ (le_trans hq₁ (le_trans hq hp₂))
  have heix : forcesMem q₂ (e i) (.mk ι e c) :=
    forcesMem_of_elem i hq₂c (forcesEq_refl _ q₂)
  have hfami := forces_and.mp (hfam (e i) q₂ (le_trans hq₂p₁ hp₁) heix)
  rcases (forces_ex.mp hfami.1) q₂ le_rfl with ⟨q₃, hq₃, z₀, hz₀⟩
  have hq₃p₁ : q₃ ≤ p₁ := le_trans hq₃ hq₂p₁
  have hq₃c : q₃ ≤ c i := le_trans hq₃ hq₂c
  have hq₃u : splitGe α q₃ ≤ u := by
    have : merge α (splitLt α q₃) (splitGe α q₃) ≤ merge α (splitLt α p₁) u := by
      rw [merge_split]; exact le_trans hq₃ (le_trans hq₂ (le_trans hq₁ hq))
    exact (merge_le_merge.mp this).2
  have hd3 : D (i, splitLt α q₃) (splitGe α q₃) := by
    refine ⟨merge_le_of_bound hpb hq₃p₁,
      merge_le_of_bound (le_trans (pBound_cond e c i) hsb) hq₃c,
      fun k hk q' hq' hq'c heq => ?_, z₀, by rwa [merge_split]⟩
    rw [merge_split] at hq'
    have hkmem : k ∈ S_idx :=
      ⟨q', le_trans hq' (le_trans hq₃ hq₂), hq'c,
        forcesEq_trans (forcesEq_mono (le_trans hq' hq₃) hyei) heq⟩
    exact hwf.not_lt_min S_idx hkmem hk
  have hdu : splitLt α q₃ ∈ E i :=
    (hdec (i, splitLt α q₃)).resolve_right fun hno => hno _ hq₃u hd3
  rcases (hmax i).choose_spec.2.2 (splitLt α q₃) hdu with ⟨ra, hra, hpc⟩
  let r₄ : PLt α := fun b => qUnion (splitLt α q₃ b) (ra b)
  have hr₄_left : ∀ b, r₄ b ≤ splitLt α q₃ b := fun b g bv h1 => by
    change ((splitLt α q₃ b).1 g).or ((ra b).1 g) = some bv; rw [h1]; rfl
  have hr₄_right : ∀ b, r₄ b ≤ ra b := fun b g bv h2 => by
    change ((splitLt α q₃ b).1 g).or ((ra b).1 g) = some bv
    cases h1 : (splitLt α q₃ b).1 g with
    | none => exact h2
    | some b₁ => exact congrArg some (hpc b g b₁ bv h1 h2)
  let q₄ : P := merge α r₄ (splitGe α q₃)
  have hq₄_q₃ : q₄ ≤ q₃ := by
    conv_rhs => rw [← merge_split α q₃]
    exact merge_le_merge.mpr ⟨hr₄_left, le_rfl⟩
  have hq₄_ra : q₄ ≤ merge α ra u := merge_le_merge.mpr ⟨hr₄_right, hq₃u⟩
  let z : PName := wit i ⟨ra, hra⟩
  have hyei₄ : forcesEq q₄ y (e i) := forcesEq_mono (le_trans hq₄_q₃ hq₃) hyei
  refine ⟨q₄, le_trans hq₄_q₃ (le_trans hq₃ hq₂), z, forces_and.mpr ⟨forces_and.mpr ⟨?_, ?_⟩, ?_⟩⟩
  · refine (forces_memF_bd q₄ 3 2 _).mpr ?_
    simpa [Fin.snoc] using forcesMem_congr (forcesEq_refl z q₄) (forcesEq_symm hyei₄)
      (forcesMem_mono hq₄_ra (hwit i ⟨ra, hra⟩))
  · refine (forces_memF_bd q₄ 3 1 _).mpr ?_
    simpa [Fin.snoc] using
      forcesMem_of_elem (⟨i, ⟨ra, hra⟩⟩ : Σ j, A j) hq₄_ra (forcesEq_refl z q₄)
  · intro z' q₅ hq₅ hboth
    rcases forces_and.mp hboth with ⟨hz'y, hz'ch⟩
    have hz'ch' : forcesMem q₅ z' ch := by
      simpa [Fin.snoc] using (forces_memF_bd q₅ 4 1 _).mp hz'ch
    have hz'y' : forcesMem q₅ z' y := by
      simpa [Fin.snoc] using (forces_memF_bd q₅ 4 2 _).mp hz'y
    refine forcesEq_dense fun q₆ hq₆ => ?_
    rcases forcesMem_mono hq₆ hz'ch' q₆ le_rfl with ⟨q₇, hq₇, ⟨i', ra'⟩, hq₇m, hz'w⟩
    have hq₇_q₄ : q₇ ≤ q₄ := le_trans hq₇ (le_trans hq₆ hq₅)
    have hdi' : D (i', ra'.1) u := (hmax i').choose_spec.1 ra'.2
    have hq₇_ci' : q₇ ≤ c i' :=
      le_trans hq₇m (le_trans (merge_le_merge.mpr ⟨fun _ => le_rfl, le_top⟩) hdi'.2.1)
    have hei'x : forces q₇ (memF &2 &0)
        (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 (.mk ι e c)) (e i)) (e i')) := by
      refine (forces_memF_bd q₇ 2 0 _).mpr ?_
      simpa [Fin.snoc] using forcesMem_of_elem i' hq₇_ci' (forcesEq_refl (e i') q₇)
    have hw_ei : forcesMem q₇ (wit i' ra') (e i) :=
      forcesMem_congr hz'w (forcesEq_mono hq₇_q₄ hyei₄)
        (forcesMem_mono (le_trans hq₇ hq₆) hz'y')
    have hw_ei' : forcesMem q₇ (wit i' ra') (e i') :=
      forcesMem_mono hq₇m (hwit i' ra')
    have hmeet : forces q₇ (∃' (memF &3 &1 ⊓ memF &3 &2))
        (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 (.mk ι e c)) (e i)) (e i')) :=
      forces_ex.mpr fun s hs => ⟨s, le_rfl, wit i' ra',
        forces_and.mpr
          ⟨(forces_memF_bd s 3 1 _).mpr (by simpa [Fin.snoc] using forcesMem_mono hs hw_ei),
           (forces_memF_bd s 3 2 _).mpr (by simpa [Fin.snoc] using forcesMem_mono hs hw_ei')⟩⟩
    have hdisj : forcesEq q₇ (e i) (e i') :=
      (forces_mono (le_trans hq₇_q₄ (le_trans hq₄_q₃ hq₃)) hfami.2)
        (e i') q₇ le_rfl hei'x q₇ le_rfl hmeet
    have hsig : Sigma.mk i ⟨ra, hra⟩ = (Sigma.mk i' ra' : Σ j, A j) :=
      huniq_idx (le_trans hq₇_q₄ hq₄_ra) hq₇m hdisj
    have hweq : wit i' ra' = z := by
      change (fun s : Σ j, A j => wit s.1 s.2) ⟨i', ra'⟩ =
        (fun s : Σ j, A j => wit s.1 s.2) ⟨i, ⟨ra, hra⟩⟩
      rw [hsig]
    exact ⟨q₇, hq₇, hweq ▸ hz'w⟩

private lemma forces_ap {k r m : ℕ} (ψ : LSet.BoundedFormula Empty (k + r))
    (args : Fin r → Fin (k + m)) (p : P) (xs : Fin (k + m) → PName) :
    forces p (ap ψ args) xs ↔
      forces p ψ (Fin.addCases (fun i : Fin k => xs (Fin.castAdd m i)) (fun j => xs (args j))) := by
  rw [ap, forces_reindex]
  have heq : (xs ∘ Fin.addCases (Fin.castAdd m) args) =
      Fin.addCases (fun i : Fin k => xs (Fin.castAdd m i)) (fun j => xs (args j)) := by
    ext i; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) i
  rw [heq]

private lemma snoc_get_lt {α : Type*} {n : ℕ} (xs : Fin n → α) (a : α) (i : Fin (n + 1))
    (h : i.1 < n) : (Fin.snoc xs a : Fin (n + 1) → α) i = xs ⟨i.1, h⟩ := by
  simp [Fin.snoc, h]; rfl

private lemma snoc_get_eq {α : Type*} {n : ℕ} (xs : Fin n → α) (a : α) (i : Fin (n + 1))
    (h : i.1 = n) : (Fin.snoc xs a : Fin (n + 1) → α) i = a := by
  have : i = Fin.last n := Fin.ext h
  rw [this]; simp

private lemma forces_memF {n : ℕ} (p : P) (i j : Fin n) (xs : Fin n → PName) :
    forces p (memF (Term.var (Sum.inr i)) (Term.var (Sum.inr j))) xs ↔
      forcesMem p (xs i) (xs j) := Iff.rfl

private lemma forces_axSeparation (k : ℕ) (ψ : LSet.BoundedFormula Empty (k + 1)) :
    forces ⊤ (axSeparation k ψ) Fin.elim0 := by
  rw [axSeparation, forces_foralls]
  rintro ps ⟨ι, e, c⟩
  let α : Ordinal.{0} := max (suppBound (.mk ι e c)) (⨆ j : Fin k, suppBound (ps j))
  have hsb : suppBound (.mk ι e c) ≤ α := le_max_left _ _
  have hps : ∀ j : Fin k, suppBound (ps j) ≤ α := fun j =>
    le_trans (le_ciSup (f := fun i : Fin k => suppBound (ps i)) Ordinal.bddAbove_of_small j)
      (le_max_right _ _)
  let env1 : PName → Fin (k + 1) → PName := fun z =>
    Fin.addCases ps (fun _ : Fin 1 => z)
  let IdxSep : Type :=
    Σ i : ι, { r : PLt α // merge α r ⊤ ≤ c i ∧ forces (merge α r ⊤) ψ (env1 (e i)) }
  let y : PName := .mk IdxSep (fun s => e s.1) (fun s => merge α s.2.1 ⊤)
  refine forces_ex.mpr fun q _ => ⟨q, le_rfl, y, fun z => forces_iff.mpr fun p _ => ?_⟩
  let xs3 : Fin (k + 3) → PName := Fin.snoc (Fin.snoc (Fin.snoc ps (.mk ι e c)) y) z
  have h0 : xs3 (lv 0) = .mk ι e c := by
    dsimp only [xs3]
    rw [snoc_get_lt _ _ _ (by simp [lv, Fin.natAdd]),
      snoc_get_lt _ _ _ (by simp [lv, Fin.natAdd]),
      snoc_get_eq _ _ _ (by simp [lv, Fin.natAdd])]
  have h1 : xs3 (lv 1) = y := by
    dsimp only [xs3]
    rw [snoc_get_lt _ _ _ (by simp [lv, Fin.natAdd]),
      snoc_get_eq _ _ _ (by simp [lv, Fin.natAdd])]
  have h2 : xs3 (lv 2) = z := snoc_get_eq _ _ _ (by simp [lv, Fin.natAdd])
  have hparam3 : ∀ j : Fin k, xs3 (Fin.castAdd 3 j) = ps j := fun j => by
    dsimp only [xs3]
    rw [snoc_get_lt _ _ _ (lt_trans j.2 (by omega)), snoc_get_lt _ _ _ (lt_trans j.2 (by omega)),
      snoc_get_lt _ _ _ (show j.1 < k + 0 from j.2)]
    exact congrArg ps (Fin.ext rfl)
  have hap : ∀ q' : P, forces q' (ap ψ ![lv 2]) xs3 ↔ forces q' ψ (env1 z) := fun q' => by
    rw [forces_ap]
    have he : Fin.addCases (fun i : Fin k => xs3 (Fin.castAdd 3 i))
        (fun j : Fin 1 => xs3 (![lv 2] j)) = env1 z := by
      ext i; refine Fin.addCases (fun j => by simp [env1, hparam3])
        (fun j => by cases Subsingleton.elim j 0; simp [env1, h2]) i
    rw [he]
  have hcongr_env : ∀ {q' : P} {a b : PName}, forcesEq q' a b →
      (forces q' ψ (env1 a) ↔ forces q' ψ (env1 b)) := fun heq =>
    forces_congr ψ fun i =>
      Fin.addCases (fun j => by simp [env1, forcesEq_refl]) (fun _ => by simpa [env1] using heq) i
  change forcesMem p (xs3 (lv 2)) (xs3 (lv 1)) ↔
    forces p (memF (bv (lv 2)) (bv (lv 0)) ⊓ ap ψ ![lv 2]) xs3
  rw [forces_and, hap]
  change forcesMem p (xs3 (lv 2)) (xs3 (lv 1)) ↔
    forcesMem p (xs3 (lv 2)) (xs3 (lv 0)) ∧ forces p ψ (env1 z)
  rw [h0, h1, h2]
  refine ⟨fun hm => ⟨forcesMem_dense fun p₁ hp₁ => ?_, forces_dense fun p₁ hp₁ => ?_⟩,
    fun ⟨hm, hψ⟩ p₁ hp₁ => ?_⟩
  · rcases hm p₁ hp₁ with ⟨p₂, hp₂, s, hpm, hze⟩
    exact ⟨p₂, hp₂, forcesMem_of_elem s.1 (le_trans hpm s.2.2.1) hze⟩
  · rcases hm p₁ hp₁ with ⟨p₂, hp₂, s, hpm, hze⟩
    exact ⟨p₂, hp₂, (hcongr_env (forcesEq_symm hze)).mp (forces_mono hpm s.2.2.2)⟩
  · rcases hm p₁ hp₁ with ⟨p₂, hp₂, i, hp₂c, hze⟩
    have hψe : forces (merge α (splitLt α p₂) (splitGe α p₂)) ψ (env1 (e i)) := by
      rw [merge_split]
      exact (hcongr_env hze).mp (forces_mono (le_trans hp₂ hp₁) hψ)
    have hsb_env : ∀ j : Fin (k + 1), suppBound (env1 (e i) j) ≤ α := fun j =>
      Fin.addCases (fun l => by simpa [env1] using hps l)
        (fun _ => by simpa [env1] using le_trans (suppBound_elem e c i) hsb) j
    have htop : forces (merge α (splitLt α p₂) ⊤) ψ (env1 (e i)) :=
      forces_weak_homog hsb_env hψe
    have hmc : merge α (splitLt α p₂) ⊤ ≤ c i :=
      merge_le_of_bound (le_trans (pBound_cond e c i) hsb) hp₂c
    have hp₂m : p₂ ≤ merge α (splitLt α p₂) ⊤ := by
      conv_lhs => rw [← merge_split α p₂]
      exact merge_le_merge.mpr ⟨fun _ => le_rfl, le_top⟩
    exact ⟨p₂, hp₂, ⟨i, ⟨splitLt α p₂, hmc, htop⟩⟩, hp₂m, hze⟩

private lemma forces_axReplacement (k : ℕ) (ψ : LSet.BoundedFormula Empty (k + 2)) :
    forces ⊤ (axReplacement k ψ) Fin.elim0 := by
  rw [axReplacement, forces_foralls]
  rintro ps ⟨ι, e, c⟩ p₀ _ hfunc
  let env2 : PName → PName → Fin (k + 2) → PName := fun u v =>
    Fin.addCases ps ![u, v]
  have hcongr2 : ∀ {q : P} {u₁ u₂ v₁ v₂ : PName},
      forcesEq q u₁ u₂ → forcesEq q v₁ v₂ →
      (forces q ψ (env2 u₁ v₁) ↔ forces q ψ (env2 u₂ v₂)) := fun hu hv =>
    forces_congr ψ fun i => Fin.addCases (fun _ => by simp [env2, forcesEq_refl])
      (fun j => by
        rcases j with ⟨_ | _ | n, hj⟩
        · simpa [env2] using hu
        · simpa [env2] using hv
        · omega) i
  have hfunc' : ∀ q ≤ p₀, ∀ u v₁ v₂ : PName,
      forcesMem q u (.mk ι e c) → forces q ψ (env2 u v₁) → forces q ψ (env2 u v₂) →
      forcesEq q v₁ v₂ := by
    intro q hq u v₁ v₂ hum h1 h2
    have hum' : forces q (memF (bv (lv (m := 2) 1)) (bv (lv (m := 2) 0)))
        (Fin.snoc (Fin.snoc ps (.mk ι e c)) u) := by
      refine (forces_memF q (lv (m := 2) 1) (lv (m := 2) 0) _).mpr ?_
      have ha : (Fin.snoc (Fin.snoc ps (.mk ι e c)) u : Fin (k + 2) → PName) (lv (m := 2) 1) = u :=
        snoc_get_eq _ _ _ (by simp [lv, Fin.natAdd])
      have hb : (Fin.snoc (Fin.snoc ps (.mk ι e c)) u : Fin (k + 2) → PName) (lv (m := 2) 0) =
          .mk ι e c := by
        rw [snoc_get_lt _ _ _ (by simp [lv, Fin.natAdd]),
          snoc_get_eq _ _ _ (by simp [lv, Fin.natAdd])]
      rwa [ha, hb]
    have hstep := hfunc u q hq hum' v₁ v₂ q le_rfl
    let xs4 : Fin (k + 4) → PName :=
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps (.mk ι e c)) u) v₁) v₂
    have hp4 : ∀ j : Fin k, xs4 (Fin.castAdd 4 j) = ps j := fun j => by
      dsimp only [xs4]
      rw [snoc_get_lt _ _ _ (lt_trans j.2 (by omega)),
        snoc_get_lt _ _ _ (lt_trans j.2 (by omega)),
        snoc_get_lt _ _ _ (lt_trans j.2 (by omega)),
        snoc_get_lt _ _ _ (show j.1 < k + 0 from j.2)]
      exact congrArg ps (Fin.ext rfl)
    have hu4 : xs4 (lv 1) = u := by
      dsimp only [xs4]
      rw [snoc_get_lt _ _ _ (by simp [lv, Fin.natAdd]),
        snoc_get_lt _ _ _ (by simp [lv, Fin.natAdd]),
        snoc_get_eq _ _ _ (by simp [lv, Fin.natAdd])]
    have hv1 : xs4 (lv 2) = v₁ := by
      dsimp only [xs4]
      rw [snoc_get_lt _ _ _ (by simp [lv, Fin.natAdd]),
        snoc_get_eq _ _ _ (by simp [lv, Fin.natAdd])]
    have hv2 : xs4 (lv 3) = v₂ := snoc_get_eq _ _ _ (by simp [lv, Fin.natAdd])
    have he1 : Fin.addCases (fun i : Fin k => xs4 (Fin.castAdd 4 i))
        (fun j : Fin 2 => xs4 (![lv 1, lv 2] j)) = env2 u v₁ := by
      ext i; refine Fin.addCases (fun j => by simp [env2, hp4])
        (fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ <;> [simp [env2, hu4]; simp [env2, hv1]; omega]) i
    have he2 : Fin.addCases (fun i : Fin k => xs4 (Fin.castAdd 4 i))
        (fun j : Fin 2 => xs4 (![lv 1, lv 3] j)) = env2 u v₂ := by
      ext i; refine Fin.addCases (fun j => by simp [env2, hp4])
        (fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ <;> [simp [env2, hu4]; simp [env2, hv2]; omega]) i
    have hf1 : forces q (ap ψ ![lv 1, lv 2]) xs4 := (forces_ap ψ ![lv 1, lv 2] q xs4).mpr (he1 ▸ h1)
    have hf2 : forces q (ap ψ ![lv 1, lv 3]) xs4 := (forces_ap ψ ![lv 1, lv 3] q xs4).mpr (he2 ▸ h2)
    have hres : forcesEq q (xs4 (lv 2)) (xs4 (lv 3)) := hstep hf1 q le_rfl hf2
    rwa [hv1, hv2] at hres
  refine forces_ex.mpr fun p₁ hp₁ => ?_
  rcases card_lt_kap_of_ord #ι with ⟨α₀, hα₀⟩
  let α : Ordinal.{0} := max α₀ (max (suppBound (.mk ι e c)) (pBound p₁))
  have hι : #ι < kap α := lt_of_lt_of_le hα₀ (kap_mono (le_max_left _ _))
  have hsb : suppBound (.mk ι e c) ≤ α := le_trans (le_max_left _ _) (le_max_right _ _)
  have hpb : pBound p₁ ≤ α := le_trans (le_max_right _ _) (le_max_right _ _)
  let J : Type := ι × PLt α
  have hJ : #J < kap α := mk_prod_lt_kap hι (mk_plt_lt_kap α)
  let D : J → PGe α → Prop := fun s u =>
    merge α s.2 ⊤ ≤ p₁ ∧ merge α s.2 ⊤ ≤ c s.1 ∧
    ∃ v : PName, forces (merge α s.2 u) ψ (env2 (e s.1) v)
  rcases pge_decide hJ (splitGe α p₁) D (fun s {u₁ u₂} hu ⟨h1, h2, v, hv⟩ =>
    ⟨h1, h2, v, forces_mono (merge_le_merge.mpr ⟨fun _ => le_rfl, hu⟩) hv⟩) with ⟨u, hu, hdec⟩
  classical
  let Sub : Type := { s : J // D s u }
  let wit : Sub → PName := fun s => s.2.2.2.choose
  have hwit : ∀ s : Sub, forces (merge α s.1.2 u) ψ (env2 (e s.1.1) (wit s)) :=
    fun s => s.2.2.2.choose_spec
  let y : PName := .mk Sub wit (fun s => merge α s.1.2 u)
  let p₂ : P := merge α (splitLt α p₁) u
  have hp₂ : p₂ ≤ p₁ := by
    rw [← merge_split α p₁]; exact merge_le_merge.mpr ⟨fun _ => le_rfl, hu⟩
  refine ⟨p₂, hp₂, y, fun v => forces_iff.mpr fun q hq => ?_⟩
  let xs3 : Fin (k + 3) → PName := Fin.snoc (Fin.snoc (Fin.snoc ps (.mk ι e c)) y) v
  have hrhs : ∀ q' : P,
      forces q' (exN 1 (memF (bv (lv 3)) (bv (lv 0)) ⊓ ap ψ ![lv 3, lv 2])) xs3 ↔
      ∀ r ≤ q', ∃ s ≤ r, ∃ a : PName,
        forcesMem s a (.mk ι e c) ∧ forces s ψ (env2 a v) := fun q' => by
    dsimp only [exN]
    rw [forces_ex]
    refine forall_congr' fun r => imp_congr_right fun _ =>
      exists_congr fun s => and_congr_right fun _ => exists_congr fun a => ?_
    rw [forces_and, forces_ap]
    let xs4 : Fin (k + 4) → PName := Fin.snoc xs3 a
    have h3 : xs4 (lv 3) = a := snoc_get_eq _ _ _ (by simp [lv, Fin.natAdd])
    have h2' : xs4 (lv 2) = v := by
      dsimp only [xs4, xs3]
      rw [snoc_get_lt _ _ _ (by simp [lv, Fin.natAdd]),
        snoc_get_eq _ _ _ (by simp [lv, Fin.natAdd])]
    have h0 : xs4 (lv 0) = .mk ι e c := by
      dsimp only [xs4, xs3]
      rw [snoc_get_lt _ _ _ (by simp [lv, Fin.natAdd]),
        snoc_get_lt _ _ _ (by simp [lv, Fin.natAdd]),
        snoc_get_lt _ _ _ (by simp [lv, Fin.natAdd]),
        snoc_get_eq _ _ _ (by simp [lv, Fin.natAdd])]
    have hp4 : ∀ j : Fin k, xs4 (Fin.castAdd 4 j) = ps j := fun j => by
      dsimp only [xs4, xs3]
      rw [snoc_get_lt _ _ _ (lt_trans j.2 (by omega)),
        snoc_get_lt _ _ _ (lt_trans j.2 (by omega)),
        snoc_get_lt _ _ _ (lt_trans j.2 (by omega)),
        snoc_get_lt _ _ _ (show j.1 < k + 0 from j.2)]
      exact congrArg ps (Fin.ext rfl)
    have he : Fin.addCases (fun i : Fin k => xs4 (Fin.castAdd 4 i))
        (fun j : Fin 2 => xs4 (![lv 3, lv 2] j)) = env2 a v := by
      ext i; refine Fin.addCases (fun j => by simp [env2, hp4])
        (fun ⟨m, hm⟩ => by rcases m with _ | _ | _ <;> [simp [env2, h3]; simp [env2, h2']; omega]) i
    change forcesMem s (xs4 (lv 3)) (xs4 (lv 0)) ∧ _ ↔ _
    rw [h3, h0, he]
  have hlhs : forces q (memF (bv (lv 2)) (bv (lv 1))) xs3 ↔ forcesMem q v y := by
    change forcesMem q (xs3 (lv 2)) (xs3 (lv 1)) ↔ _
    have h2 : xs3 (lv 2) = v := snoc_get_eq _ _ _ (by simp [lv, Fin.natAdd])
    have h1 : xs3 (lv 1) = y := by
      dsimp only [xs3]
      rw [snoc_get_lt _ _ _ (by simp [lv, Fin.natAdd]),
        snoc_get_eq _ _ _ (by simp [lv, Fin.natAdd])]
    rw [h2, h1]
  rw [hlhs, hrhs]
  refine ⟨fun hm r hr => ?_, fun hex r hr => ?_⟩
  · rcases hm r hr with ⟨s, hs, t, hsm, hvw⟩
    have hsc : s ≤ c t.1.1 :=
      le_trans hsm (le_trans (merge_le_merge.mpr ⟨fun _ => le_rfl, le_top⟩) t.2.2.1)
    exact ⟨s, hs, e t.1.1, forcesMem_of_elem t.1.1 hsc (forcesEq_refl _ s),
      (hcongr2 (forcesEq_refl _ s) (forcesEq_symm hvw)).mp (forces_mono hsm (hwit t))⟩
  · rcases hex r hr with ⟨s₁, hs₁, a, ham, hψa⟩
    rcases ham s₁ le_rfl with ⟨s₂, hs₂, i, hs₂c, hae⟩
    have hψe : forces s₂ ψ (env2 (e i) v) :=
      (hcongr2 hae (forcesEq_refl _ s₂)).mp (forces_mono hs₂ hψa)
    have hs₂p₂ : s₂ ≤ p₂ := le_trans hs₂ (le_trans hs₁ (le_trans hr hq))
    have hs₂p₁ : s₂ ≤ p₁ := le_trans hs₂p₂ hp₂
    have hs₂u : splitGe α s₂ ≤ u := by
      have : merge α (splitLt α s₂) (splitGe α s₂) ≤ merge α (splitLt α p₁) u := by
        rw [merge_split]; exact hs₂p₂
      exact (merge_le_merge.mp this).2
    have hd2 : D (i, splitLt α s₂) (splitGe α s₂) :=
      ⟨merge_le_of_bound hpb hs₂p₁,
       merge_le_of_bound (le_trans (pBound_cond e c i) hsb) hs₂c,
       v, by rwa [merge_split]⟩
    have hdu : D (i, splitLt α s₂) u :=
      (hdec (i, splitLt α s₂)).resolve_right fun hno => hno _ hs₂u hd2
    let t : Sub := ⟨(i, splitLt α s₂), hdu⟩
    have hs₂m : s₂ ≤ merge α (splitLt α s₂) u := by
      conv_lhs => rw [← merge_split α s₂]
      exact merge_le_merge.mpr ⟨fun _ => le_rfl, hs₂u⟩
    have hvw : forcesEq s₂ v (wit t) :=
      hfunc' s₂ (le_trans hs₂p₁ hp₁) (e i) v (wit t)
        (forcesMem_of_elem i hs₂c (forcesEq_refl (e i) s₂))
        hψe (forces_mono hs₂m (hwit t))
    exact ⟨s₂, le_trans hs₂ hs₁, t, hs₂m, hvw⟩

private lemma forces_zfc {σ : LSet.Sentence} (hσ : σ ∈ ZFC) : forces ⊤ σ Fin.elim0 := by
  rcases hσ with (hbase | ⟨k, ψ, rfl⟩) | ⟨k, ψ, rfl⟩
  · rcases hbase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact forces_axExtensionality
    · exact forces_axEmpty
    · exact forces_axPairing
    · exact forces_axUnion
    · exact forces_axPower
    · exact forces_axInfinity
    · exact forces_axRegularity
    · exact forces_axChoice
  · exact forces_axSeparation k ψ
  · exact forces_axReplacement k ψ

/-! ## Countable Henkin-Rasiowa-Sikorski model realization -/

private def termIdx {m : ℕ} : LSet.Term (Empty ⊕ Fin m) → Fin m
  | .var (Sum.inl e) => e.elim
  | .var (Sum.inr i) => i
  | .func f _ => f.elim

private lemma termIdx_eq {m : ℕ} (t : LSet.Term (Empty ⊕ Fin m)) :
    t = Term.var (Sum.inr (termIdx t)) := by
  cases t with
  | var v =>
    rcases v with e | _
    · exact e.elim
    · rfl
  | func f _ => exact f.elim

private def encodeBF : {m : ℕ} → LSet.BoundedFormula Empty m → List ℕ
  | _, .falsum => [0]
  | _, .equal t₁ t₂ => [1, (termIdx t₁).1, (termIdx t₂).1]
  | _, .rel (l := 2) () ts => [2, (termIdx (ts 0)).1, (termIdx (ts 1)).1]
  | _, .rel (l := 0) R _ => R.elim
  | _, .rel (l := 1) R _ => R.elim
  | _, .rel (l := _ + 3) R _ => R.elim
  | _, .imp φ₁ φ₂ =>
    let l₁ := encodeBF φ₁
    3 :: l₁.length :: (l₁ ++ encodeBF φ₂)
  | _, .all φ => 4 :: encodeBF φ

private lemma list_append_inj_of_len {a₁ b₁ a₂ b₂ : List ℕ}
    (hlen : a₁.length = a₂.length) (h : a₁ ++ b₁ = a₂ ++ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil => exact ⟨rfl, h⟩
    | cons _ _ => cases hlen
  | cons x xs ih =>
    cases a₂ with
    | nil => cases hlen
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases ih (Nat.succ.inj hlen) h.2 with ⟨rfl, rfl⟩
      exact ⟨h.1 ▸ rfl, rfl⟩

private lemma encodeBF_inj :
    ∀ {m : ℕ} (φ₁ φ₂ : LSet.BoundedFormula Empty m), encodeBF φ₁ = encodeBF φ₂ → φ₁ = φ₂
  | _, .falsum, .falsum, _ => rfl
  | _, .equal t₁ t₂, .equal s₁ s₂, h => by
    simp only [encodeBF, List.cons.injEq, and_true, true_and] at h
    rw [termIdx_eq t₁, termIdx_eq s₁, termIdx_eq t₂, termIdx_eq s₂,
      Fin.ext h.1, Fin.ext h.2]
  | _, .rel (l := 2) () ts₁, .rel (l := 2) () ts₂, h => by
    simp only [encodeBF, List.cons.injEq, and_true, true_and] at h
    congr 1; ext ⟨i, hi⟩
    rcases i with _ | _ | _
    · change ts₁ 0 = ts₂ 0
      rw [termIdx_eq (ts₁ 0), termIdx_eq (ts₂ 0), Fin.ext h.1]
    · change ts₁ 1 = ts₂ 1
      rw [termIdx_eq (ts₁ 1), termIdx_eq (ts₂ 1), Fin.ext h.2]
    · omega
  | _, .imp a₁ b₁, .imp a₂ b₂, h => by
    simp only [encodeBF, List.cons.injEq] at h
    rcases list_append_inj_of_len h.2.1 h.2.2 with ⟨ha, hb⟩
    rw [encodeBF_inj a₁ a₂ ha, encodeBF_inj b₁ b₂ hb]
  | _, .all a₁, .all a₂, h => by
    simp only [encodeBF, List.cons.injEq] at h
    rw [encodeBF_inj a₁ a₂ h.2]
  | _, .rel (l := 0) R _, _, _ => R.elim
  | _, .rel (l := 1) R _, _, _ => R.elim
  | _, .rel (l := _ + 3) R _, _, _ => R.elim
  | _, _, .rel (l := 0) R _, _ => R.elim
  | _, _, .rel (l := 1) R _, _ => R.elim
  | _, _, .rel (l := _ + 3) R _, _ => R.elim
  | _, .falsum, .equal _ _, h => by simp [encodeBF] at h
  | _, .falsum, .rel (l := 2) () _, h => by simp [encodeBF] at h
  | _, .falsum, .imp _ _, h => by simp [encodeBF] at h
  | _, .falsum, .all _, h => by simp [encodeBF] at h
  | _, .equal _ _, .falsum, h => by simp [encodeBF] at h
  | _, .equal _ _, .rel (l := 2) () _, h => by simp [encodeBF] at h
  | _, .equal _ _, .imp _ _, h => by simp [encodeBF] at h
  | _, .equal _ _, .all _, h => by simp [encodeBF] at h
  | _, .rel (l := 2) () _, .falsum, h => by simp [encodeBF] at h
  | _, .rel (l := 2) () _, .equal _ _, h => by simp [encodeBF] at h
  | _, .rel (l := 2) () _, .imp _ _, h => by simp [encodeBF] at h
  | _, .rel (l := 2) () _, .all _, h => by simp [encodeBF] at h
  | _, .imp _ _, .falsum, h => by simp [encodeBF] at h
  | _, .imp _ _, .equal _ _, h => by simp [encodeBF] at h
  | _, .imp _ _, .rel (l := 2) () _, h => by simp [encodeBF] at h
  | _, .imp _ _, .all _, h => by simp [encodeBF] at h
  | _, .all _, .falsum, h => by simp [encodeBF] at h
  | _, .all _, .equal _ _, h => by simp [encodeBF] at h
  | _, .all _, .rel (l := 2) () _, h => by simp [encodeBF] at h
  | _, .all _, .imp _ _, h => by simp [encodeBF] at h

private instance countable_boundedFormula (m : ℕ) : Countable (LSet.BoundedFormula Empty m) :=
  Function.Injective.countable fun _ _ => encodeBF_inj _ _

private abbrev HenkinTask : Type :=
  Σ m : ℕ, LSet.BoundedFormula Empty m × (Fin m → ℕ)

private instance : Countable HenkinTask := inferInstance

private instance : Nonempty HenkinTask := ⟨⟨0, .falsum, Fin.elim0⟩⟩

private structure HenkinState where
  cond : P
  names : List PName

/-- Countable Henkin-Rasiowa-Sikorski theorem: every formula forced by `p₀` with finitely many
`PName` parameters is realized in a countable `Type 0` model of `ZFC`. -/
private lemma sentence_realize_iff {M : Type} [LSet.Structure M]
    (σ : LSet.Sentence) (f : Fin 0 → M) :
    (M ⊨ σ) ↔ BoundedFormula.Realize σ Empty.elim f := by
  unfold Sentence.Realize Formula.Realize
  rw [Subsingleton.elim (default : Empty → M) Empty.elim,
    Subsingleton.elim (default : Fin 0 → M) f]

private lemma exists_countable_model {n : ℕ} (p₀ : P)
    (φ : LSet.BoundedFormula Empty n) (xs : Fin n → PName)
    (hφ : forces p₀ φ xs) :
    ∃ (M : Type) (str : LSet.Structure M) (_ : Nonempty M) (vs : Fin n → M),
      @Theory.Model LSet M str ZFC ∧
        @BoundedFormula.Realize LSet M str Empty n φ Empty.elim vs := by
  classical
  rcases exists_surjective_nat HenkinTask with ⟨enumTask, hsurj⟩
  let stepBody : (st : HenkinState) → (tk : HenkinTask) →
      (∀ j : Fin tk.1, tk.2.2 j < st.names.length) → HenkinState := fun st tk hbound =>
    let ys : Fin tk.1 → PName := fun j => st.names[tk.2.2 j]'(hbound j)
    let p₁ : P :=
      if hd : ∃ q ≤ st.cond, forces q tk.2.1 ys then hd.choose else st.cond
    match tk.2.1 with
    | .all θ =>
      if hw : ∃ q ≤ p₁, ∃ a : PName, forces q (∼θ) (Fin.snoc ys a) then
        ⟨hw.choose, st.names ++ [hw.choose_spec.2.choose]⟩
      else ⟨p₁, st.names ++ [cEmpty]⟩
    | _ => ⟨p₁, st.names ++ [cEmpty]⟩
  let step : ℕ → HenkinState → HenkinState := fun t st =>
    let tk := enumTask (Nat.unpair t).1
    if hbound : ∀ j : Fin tk.1, tk.2.2 j < st.names.length then
      stepBody st tk hbound
    else
      ⟨st.cond, st.names ++ [cEmpty]⟩
  let initNames : List PName := List.ofFn xs ++ [cEmpty]
  let st : ℕ → HenkinState := fun t => Nat.rec ⟨p₀, initNames⟩ step t
  have hst_succ : ∀ t, st (t + 1) = step t (st t) := fun _ => rfl
  have hbody_sub : ∀ (s : HenkinState) (tk : HenkinTask)
      (hb : ∀ j : Fin tk.1, tk.2.2 j < s.names.length),
      (stepBody s tk hb).cond ≤ s.cond ∧
        ∃ a : PName, (stepBody s tk hb).names = s.names ++ [a] := by
    intro s ⟨m, ψ, idx⟩ hb
    dsimp only [stepBody]
    let ys : Fin m → PName := fun j => s.names[idx j]'(hb j)
    let p₁ : P := if hd : ∃ q ≤ s.cond, forces q ψ ys then hd.choose else s.cond
    have hp₁ : p₁ ≤ s.cond := by
      dsimp only [p₁]
      by_cases hd : ∃ q ≤ s.cond, forces q ψ ys
      · rw [dif_pos hd]; exact hd.choose_spec.1
      · rw [dif_neg hd]
    cases ψ with
    | all θ =>
      change (if hw : ∃ q ≤ p₁, ∃ a, forces q (∼θ) (Fin.snoc ys a) then
          (⟨hw.choose, s.names ++ [hw.choose_spec.2.choose]⟩ : HenkinState)
        else ⟨p₁, s.names ++ [cEmpty]⟩).cond ≤ s.cond ∧
        ∃ a, (if hw : ∃ q ≤ p₁, ∃ a, forces q (∼θ) (Fin.snoc ys a) then
          (⟨hw.choose, s.names ++ [hw.choose_spec.2.choose]⟩ : HenkinState)
        else ⟨p₁, s.names ++ [cEmpty]⟩).names = s.names ++ [a]
      by_cases hw : ∃ q ≤ p₁, ∃ a, forces q (∼θ) (Fin.snoc ys a)
      · rw [dif_pos hw]; exact ⟨le_trans hw.choose_spec.1 hp₁, _, rfl⟩
      · rw [dif_neg hw]; exact ⟨hp₁, cEmpty, rfl⟩
    | _ => exact ⟨hp₁, cEmpty, rfl⟩
  have hcond_step : ∀ t, (st (t + 1)).cond ≤ (st t).cond := fun t => by
    rw [hst_succ]; dsimp only [step]
    by_cases hb : ∀ j : Fin (enumTask (Nat.unpair t).1).1,
        (enumTask (Nat.unpair t).1).2.2 j < (st t).names.length
    · rw [dif_pos hb]; exact (hbody_sub (st t) _ hb).1
    · rw [dif_neg hb]
  have hcond_anti : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → (st t₂).cond ≤ (st t₁).cond := by
    intro t₁ t₂ h
    induction h with
    | refl => exact le_rfl
    | @step m _ ih => exact le_trans (hcond_step m) ih
  have happend : ∀ t, ∃ a : PName, (st (t + 1)).names = (st t).names ++ [a] := fun t => by
    rw [hst_succ]; dsimp only [step]
    by_cases hb : ∀ j : Fin (enumTask (Nat.unpair t).1).1,
        (enumTask (Nat.unpair t).1).2.2 j < (st t).names.length
    · rw [dif_pos hb]; exact (hbody_sub (st t) _ hb).2
    · rw [dif_neg hb]; exact ⟨cEmpty, rfl⟩
  have hlen : ∀ t, (st t).names.length = n + 1 + t := by
    intro t; induction t with
    | zero => simp [st, initNames]
    | succ t ih =>
      rcases happend t with ⟨a, ha⟩
      rw [ha, List.length_append, ih, List.length_singleton]
      omega
  have hprefix : ∀ {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (k : ℕ) (hk : k < (st t₁).names.length),
      (st t₂).names[k]'(by have := hlen t₁; have := hlen t₂; omega) = (st t₁).names[k]'hk := by
    intro t₁ t₂ ht
    induction ht with
    | refl => intro _ _; rfl
    | @step m hm ih =>
      intro k hk
      rcases happend m with ⟨a, ha⟩
      have hkm : k < (st m).names.length := by
        have hltm : t₁ ≤ m := hm
        have := hlen t₁; have := hlen m; omega
      have hkm1 : k < (st (m + 1)).names.length := by
        have := hlen (m + 1); have := hlen m; omega
      have hget : (st (m + 1)).names[k]'hkm1 = (st m).names[k]'hkm := by
        simp only [ha]; exact List.getElem_append_left hkm
      exact hget.trans (ih k hk)
  let nm : ℕ → PName := fun k => (st k).names[k]'(by rw [hlen]; omega)
  have hnm_eq : ∀ t k (hk : k < (st t).names.length), (st t).names[k]'hk = nm k := fun t k hk => by
    rcases le_total k t with hkt | htk
    · exact hprefix hkt k (by rw [hlen]; omega)
    · exact (hprefix htk k hk).symm
  have hnm_init : ∀ j : Fin n, nm j.1 = xs j := fun j => by
    have hk : j.1 < (st 0).names.length := by rw [hlen]; omega
    rw [← hnm_eq 0 j.1 hk]
    change (List.ofFn xs ++ [cEmpty])[j.1]'hk = xs j
    rw [List.getElem_append_left (by simp [j.2]), List.getElem_ofFn]
  have hsched : ∀ (tk : HenkinTask),
      ∃ t : ℕ, enumTask (Nat.unpair t).1 = tk ∧
        (∀ j : Fin tk.1, tk.2.2 j < (st t).names.length) := by
    intro tk
    rcases hsurj tk with ⟨c, hc⟩
    let B : ℕ := Finset.univ.sup fun j : Fin tk.1 => tk.2.2 j
    let t := Nat.pair c B
    have hBt : B ≤ t := Nat.right_le_pair c B
    refine ⟨t, by simpa [t] using hc, fun j => ?_⟩
    have hjB : tk.2.2 j ≤ B := Finset.le_sup (f := fun i : Fin tk.1 => tk.2.2 i) (Finset.mem_univ j)
    rw [hlen]; omega
  have hstep_at : ∀ (t : ℕ) (tk : HenkinTask),
      enumTask (Nat.unpair t).1 = tk →
      ∀ (hb : ∀ j : Fin tk.1, tk.2.2 j < (st t).names.length),
      st (t + 1) = stepBody (st t) tk hb := by
    intro t tk htk hb
    subst htk
    change step t (st t) = _
    dsimp only [step]
    exact dif_pos hb
  have hdecide : ∀ {m : ℕ} (ψ : LSet.BoundedFormula Empty m) (idx : Fin m → ℕ),
      (∃ t, forces (st t).cond ψ (fun j => nm (idx j))) ∨
      (∃ t, forces (st t).cond (∼ψ) (fun j => nm (idx j))) := by
    intro m ψ idx
    rcases hsched ⟨m, ψ, idx⟩ with ⟨t, htk, hb⟩
    have hstep := hstep_at t ⟨m, ψ, idx⟩ htk hb
    dsimp only [stepBody] at hstep
    have hye : (fun j : Fin m => (st t).names[idx j]'(hb j)) = fun j => nm (idx j) :=
      funext fun j => hnm_eq t (idx j) (hb j)
    let ys0 : Fin m → PName := fun j => (st t).names[idx j]'(hb j)
    let p₁ : P := if hd : ∃ q ≤ (st t).cond, forces q ψ ys0 then hd.choose else (st t).cond
    have hle_p₁ : (st (t + 1)).cond ≤ p₁ := by
      cases ψ with
      | all θ =>
        change st (t + 1) = (if hw : ∃ q ≤ p₁, ∃ a, forces q (∼θ) (Fin.snoc ys0 a) then
          ⟨hw.choose, (st t).names ++ [hw.choose_spec.2.choose]⟩
          else ⟨p₁, (st t).names ++ [cEmpty]⟩) at hstep
        by_cases hw : ∃ q ≤ p₁, ∃ a, forces q (∼θ) (Fin.snoc ys0 a)
        · rw [dif_pos hw] at hstep; rw [hstep]; exact hw.choose_spec.1
        · rw [dif_neg hw] at hstep; rw [hstep]
      | _ =>
        have hcond : (st (t + 1)).cond = p₁ := congrArg HenkinState.cond hstep
        rw [hcond]
    by_cases hd : ∃ q ≤ (st t).cond, forces q ψ ys0
    · have hp₁f : forces p₁ ψ (fun j => nm (idx j)) := by
        dsimp only [p₁]; rw [dif_pos hd, ← hye]; exact hd.choose_spec.2
      exact Or.inl ⟨t + 1, forces_mono hle_p₁ hp₁f⟩
    · have hp₁f : forces p₁ (∼ψ) (fun j => nm (idx j)) := by
        dsimp only [p₁]; rw [dif_neg hd, ← hye]; exact fun q hq hfq => hd ⟨q, hq, hfq⟩
      exact Or.inr ⟨t + 1, forces_mono hle_p₁ hp₁f⟩
  have hhenkin : ∀ {m : ℕ} (θ : LSet.BoundedFormula Empty (m + 1)) (idx : Fin m → ℕ),
      (∃ t, forces (st t).cond (∀' θ) (fun j => nm (idx j))) ∨
      (∃ t k, forces (st t).cond (∼θ) (Fin.snoc (fun j => nm (idx j)) (nm k))) := by
    intro m θ idx
    rcases hsched ⟨m, ∀' θ, idx⟩ with ⟨t, htk, hb⟩
    have hstep := hstep_at t ⟨m, ∀' θ, idx⟩ htk hb
    dsimp only [stepBody] at hstep
    have hye : (fun j : Fin m => (st t).names[idx j]'(hb j)) = fun j => nm (idx j) :=
      funext fun j => hnm_eq t (idx j) (hb j)
    let ys0 : Fin m → PName := fun j => (st t).names[idx j]'(hb j)
    let p₁ : P := if hd : ∃ q ≤ (st t).cond, forces q (∀' θ) ys0 then hd.choose else (st t).cond
    by_cases hd : ∃ q ≤ (st t).cond, forces q (∀' θ) ys0
    · have hp₁f : forces p₁ (∀' θ) (fun j => nm (idx j)) := by
        dsimp only [p₁]; rw [dif_pos hd]; rw [← hye]; exact hd.choose_spec.2
      have hle : (st (t + 1)).cond ≤ p₁ := by
        change st (t + 1) = (if hw : ∃ q ≤ p₁, ∃ a, forces q (∼θ) (Fin.snoc ys0 a) then
          ⟨hw.choose, (st t).names ++ [hw.choose_spec.2.choose]⟩
          else ⟨p₁, (st t).names ++ [cEmpty]⟩) at hstep
        by_cases hw : ∃ q ≤ p₁, ∃ a, forces q (∼θ) (Fin.snoc ys0 a)
        · rw [dif_pos hw] at hstep; rw [hstep]; exact hw.choose_spec.1
        · rw [dif_neg hw] at hstep; rw [hstep]
      exact Or.inl ⟨t + 1, forces_mono hle hp₁f⟩
    · have hnot : ∀ q ≤ p₁, ¬ forces q (∀' θ) ys0 := by
        dsimp only [p₁]; rw [dif_neg hd]; exact fun q hq hfq => hd ⟨q, hq, hfq⟩
      have hw : ∃ q ≤ p₁, ∃ a : PName, forces q (∼θ) (Fin.snoc ys0 a) := by
        by_contra hno
        refine hnot p₁ le_rfl fun a => forces_dense fun q hq => ?_
        by_contra hna
        exact hno ⟨q, hq, a, fun r hr hfr => hna ⟨r, hr, hfr⟩⟩
      change st (t + 1) = (if hw' : ∃ q ≤ p₁, ∃ a, forces q (∼θ) (Fin.snoc ys0 a) then
        ⟨hw'.choose, (st t).names ++ [hw'.choose_spec.2.choose]⟩
        else ⟨p₁, (st t).names ++ [cEmpty]⟩) at hstep
      rw [dif_pos hw] at hstep
      let k := (st t).names.length
      have hkl : k < (st (t + 1)).names.length := by
        have := hlen t; have := hlen (t + 1); dsimp only [k]; omega
      have hnmk : nm k = hw.choose_spec.2.choose := by
        rw [← hnm_eq (t + 1) k hkl]
        have hnames : (st (t + 1)).names = (st t).names ++ [hw.choose_spec.2.choose] :=
          congrArg HenkinState.names hstep
        simp [hnames, k]
      have hcond : (st (t + 1)).cond = hw.choose := congrArg HenkinState.cond hstep
      refine Or.inr ⟨t + 1, k, ?_⟩
      rw [hcond, hnmk, ← hye]
      exact hw.choose_spec.2.choose_spec
  let setoid : Setoid ℕ :=
    { r := fun i j => ∃ t, forcesEq (st t).cond (nm i) (nm j)
      iseqv :=
        ⟨fun i => ⟨0, forcesEq_refl (nm i) _⟩,
         fun ⟨t, ht⟩ => ⟨t, forcesEq_symm ht⟩,
         fun ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ =>
          ⟨max t₁ t₂, forcesEq_trans
            (forcesEq_mono (hcond_anti (le_max_left _ _)) h₁)
            (forcesEq_mono (hcond_anti (le_max_right _ _)) h₂)⟩⟩ }
  let M : Type := Quotient setoid
  let str : LSet.Structure M :=
    { funMap := fun {k} f => f.elim
      RelMap := fun {k} R vs =>
        match k, R with
        | 2, () => Quotient.liftOn₂ (vs 0) (vs 1)
            (fun i j => ∃ t, forcesMem (st t).cond (nm i) (nm j))
            (fun i₁ j₁ i₂ j₂ ⟨t₁, hi⟩ ⟨t₂, hj⟩ => propext
              ⟨fun ⟨t₃, hm⟩ =>
                let T := max t₁ (max t₂ t₃)
                ⟨T, forcesMem_congr
                  (forcesEq_mono (hcond_anti (le_max_left _ _)) hi)
                  (forcesEq_mono (hcond_anti (le_trans (le_max_left _ _) (le_max_right _ _))) hj)
                  (forcesMem_mono
                    (hcond_anti (le_trans (le_max_right _ _) (le_max_right _ _))) hm)⟩,
               fun ⟨t₃, hm⟩ =>
                let T := max t₁ (max t₂ t₃)
                ⟨T, forcesMem_congr
                  (forcesEq_symm (forcesEq_mono (hcond_anti (le_max_left _ _)) hi))
                  (forcesEq_symm (forcesEq_mono
                    (hcond_anti (le_trans (le_max_left _ _) (le_max_right _ _))) hj))
                  (forcesMem_mono
                    (hcond_anti (le_trans (le_max_right _ _) (le_max_right _ _))) hm)⟩⟩)
        | 0, R => R.elim
        | 1, R => R.elim
        | _ + 3, R => R.elim }
  have htruth : ∀ {m : ℕ} (ψ : LSet.BoundedFormula Empty m) (idx : Fin m → ℕ),
      @BoundedFormula.Realize LSet M str Empty m ψ Empty.elim
        (fun j => Quotient.mk setoid (idx j)) ↔
        ∃ t, forces (st t).cond ψ (fun j => nm (idx j)) := by
    intro m ψ
    have hterm : ∀ {r : ℕ} (id' : Fin r → ℕ) (tm : LSet.Term (Empty ⊕ Fin r)),
        ∃ k : ℕ, @Term.realize LSet M str _ (Sum.elim Empty.elim
            (fun j => Quotient.mk setoid (id' j))) tm = Quotient.mk setoid k ∧
          evalTerm (fun j => nm (id' j)) tm = nm k := by
      intro r id' tm
      rw [termIdx_eq tm]; exact ⟨id' (termIdx tm), rfl, rfl⟩
    induction ψ with
    | falsum => intro _; exact ⟨False.elim, fun ⟨_, h⟩ => h⟩
    | equal tm₁ tm₂ =>
      intro idx
      rcases hterm idx tm₁ with ⟨k₁, hr₁, he₁⟩
      rcases hterm idx tm₂ with ⟨k₂, hr₂, he₂⟩
      change @Term.realize LSet M str _ _ tm₁ = @Term.realize LSet M str _ _ tm₂ ↔
        ∃ t, forcesEq (st t).cond (evalTerm _ tm₁) (evalTerm _ tm₂)
      rw [hr₁, hr₂, he₁, he₂]; exact Quotient.eq
    | @rel _ l R ts =>
      intro idx
      rcases l with _ | _ | _ | l
      · exact R.elim
      · exact R.elim
      · cases R
        rcases hterm idx (ts 0) with ⟨k₁, hr₁, he₁⟩
        rcases hterm idx (ts 1) with ⟨k₂, hr₂, he₂⟩
        change @Language.Structure.RelMap LSet M str 2 ()
          (fun a => @Term.realize LSet M str _ (Sum.elim Empty.elim
            (fun j => Quotient.mk setoid (idx j))) (ts a)) ↔
          ∃ t, forcesMem (st t).cond (evalTerm _ (ts 0)) (evalTerm _ (ts 1))
        have hts : (fun a : Fin 2 => @Term.realize LSet M str _ (Sum.elim Empty.elim
            (fun j => Quotient.mk setoid (idx j))) (ts a)) =
            ![Quotient.mk setoid k₁, Quotient.mk setoid k₂] := by
          ext ⟨a, ha⟩; rcases a with _ | _ | _
          · exact hr₁
          · exact hr₂
          · omega
        rw [hts, he₁, he₂]; rfl
      · exact R.elim
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
      intro idx
      change (@BoundedFormula.Realize LSet M str Empty _ ψ₁ Empty.elim _ →
        @BoundedFormula.Realize LSet M str Empty _ ψ₂ Empty.elim _) ↔ _
      rw [ih₁, ih₂]
      refine ⟨fun himp => ?_, fun ⟨t, hft⟩ ⟨t₁, hf₁⟩ =>
        ⟨max t t₁, hft _ (hcond_anti (le_max_left _ _))
          (forces_mono (hcond_anti (le_max_right _ _)) hf₁)⟩⟩
      rcases hdecide (ψ₁.imp ψ₂) idx with ⟨t, hft⟩ | ⟨t, hnt⟩
      · exact ⟨t, hft⟩
      · exfalso
        have hf₁ : forces (st t).cond ψ₁ (fun j => nm (idx j)) :=
          forces_dense fun q hq => by
            by_contra hno
            exact hnt q hq fun r hr h₁ => False.elim (hno ⟨r, hr, h₁⟩)
        rcases himp ⟨t, hf₁⟩ with ⟨t₂, hf₂⟩
        let T := max t t₂
        exact hnt (st T).cond (hcond_anti (le_max_left _ _)) fun r hr _ =>
          forces_mono (le_trans hr (hcond_anti (le_max_right _ _))) hf₂
    | all θ ih =>
      intro idx
      change (∀ a : M, @BoundedFormula.Realize LSet M str Empty _ θ Empty.elim
        (Fin.snoc (fun j => Quotient.mk setoid (idx j)) a)) ↔ _
      refine ⟨fun hall => ?_, fun ⟨t, hft⟩ a => ?_⟩
      · rcases hhenkin θ idx with ⟨t, hft⟩ | ⟨t, k, hnk⟩
        · exact ⟨t, hft⟩
        · exfalso
          have hsn : Fin.snoc (fun j => Quotient.mk setoid (idx j)) (Quotient.mk setoid k) =
              fun j => Quotient.mk setoid ((Fin.snoc idx k : Fin _ → ℕ) j) := by
            ext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
          have hsn' : (fun j => nm ((Fin.snoc idx k : Fin _ → ℕ) j)) =
              Fin.snoc (fun j => nm (idx j)) (nm k) := by
            ext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
          have hreal := hall (Quotient.mk setoid k)
          rw [hsn, ih, hsn'] at hreal
          rcases hreal with ⟨t₂, hf₂⟩
          let T := max t t₂
          exact hnk (st T).cond (hcond_anti (le_max_left _ _))
            (forces_mono (hcond_anti (le_max_right _ _)) hf₂)
      · refine Quotient.inductionOn a fun k => ?_
        have hsn : Fin.snoc (fun j => Quotient.mk setoid (idx j)) (Quotient.mk setoid k) =
            fun j => Quotient.mk setoid ((Fin.snoc idx k : Fin _ → ℕ) j) := by
          ext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
        have hsn' : (fun j => nm ((Fin.snoc idx k : Fin _ → ℕ) j)) =
            Fin.snoc (fun j => nm (idx j)) (nm k) := by
          ext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
        rw [hsn, ih, hsn']
        exact ⟨t, hft (nm k)⟩
  refine ⟨M, str, ⟨Quotient.mk setoid 0⟩, fun j => Quotient.mk setoid j.1, ?_, ?_⟩
  · refine (@Theory.model_iff LSet M str ZFC).mpr fun σ hσ => ?_
    have hf0 : forces (st 0).cond σ (fun j : Fin 0 => nm (Fin.elim0 j)) := by
      have he : (fun j : Fin 0 => nm (Fin.elim0 j)) = Fin.elim0 := Subsingleton.elim _ _
      rw [he]; exact forces_mono le_top (forces_zfc hσ)
    have h0 := (htruth σ Fin.elim0).mpr ⟨0, hf0⟩
    exact (@sentence_realize_iff M str σ _).mpr h0
  · refine (htruth φ (fun j => j.1)).mpr ⟨0, ?_⟩
    have hxs : (fun j : Fin n => nm j.1) = xs := funext hnm_init
    rw [hxs]; exact hφ

/-- Reflection from 2-valued models of `ZFC` to Kripke-Joyal forcing over `P`. -/
private lemma forces_of_zfc_valid {n : ℕ} (p : P)
    (φ : LSet.BoundedFormula Empty n) (xs : Fin n → PName)
    (hvalid : ∀ (M : Type) [LSet.Structure M] [Nonempty M],
      M ⊨ ZFC → ∀ vs : Fin n → M, φ.Realize Empty.elim vs) :
    forces p φ xs := by
  refine forces_dense fun q hq => ?_
  by_contra hno
  have hnot : forces q (∼φ) xs := fun r hr hfr => hno ⟨r, hr, hfr⟩
  rcases exists_countable_model q (∼φ) xs hnot with ⟨M, str, hne, vs, hzfc, hnφ⟩
  exact hnφ (@hvalid M str hne hzfc vs)

/-! ## Section 4: Definable Surreal Torsor Choice Theorem in `ZFC` -/

private def fIsSucc : LSet.BoundedFormula Empty 2 :=
  ∀' (memF &2 &0 ⇔ (memF &2 &1 ⊔ Term.bdEqual &2 &1))

private def fIsInd : LSet.BoundedFormula Empty 1 :=
  (∃' (memF &1 &0 ⊓ call fIsZero ![1])) ⊓
    ∀' (memF &1 &0 ⟹ ∃' (memF &2 &0 ⊓ call fIsSucc ![2, 1]))

private def fIsOmega : LSet.BoundedFormula Empty 1 :=
  call fIsInd ![0] ⊓ ∀' (call fIsInd ![1] ⟹ ∀' (memF &2 &0 ⟹ memF &2 &1))

private def fHasDom : LSet.BoundedFormula Empty 2 :=
  call fIsOrd ![1] ⊓ ∀' (memF &2 &1 ⇔ ∃' (call fMemRel ![0, 2, 3]))

private def fMemBin : LSet.BoundedFormula Empty 4 :=
  ∃' (call fOPair ![4, 0, 1] ⊓ call fMemRel ![3, 4, 2])

/-! Deterministic coset-shrinking step `fShrink` and unique element selector `fSelect`.
Leading `k` variables are parameters `p₀..p_{k-1}`, then `lv 0..5 = θ, delta, T, act, R, ℓ`. -/

private def fShiftBy (k : ℕ) : LSet.BoundedFormula Empty (k + 9) :=
  exN 1 (call fMemRel ![lv 1, lv 6, lv 9] ⊓ call fMemBin ![lv 9, lv 7, lv 8, lv 3])

private def fMinBday (k : ℕ) (φ_iso : LSet.BoundedFormula Empty (k + 3)) :
    LSet.BoundedFormula Empty (k + 8) :=
  memF (bv (lv 7)) (bv (lv 6)) ⊓
    allN 1 (memF (bv (lv 8)) (bv (lv 6)) ⟹
      exN 4 (ap φ_iso ![lv 5, lv 7, lv 9] ⊓ ap φ_iso ![lv 5, lv 8, lv 10] ⊓
        call fHasDom ![lv 9, lv 11] ⊓ call fHasDom ![lv 10, lv 12] ⊓
        (Term.bdEqual (bv (lv 11)) (bv (lv 12)) ⊔ memF (bv (lv 11)) (bv (lv 12)))))

private def fSingCase (k : ℕ) (φ_iso : LSet.BoundedFormula Empty (k + 3)) :
    LSet.BoundedFormula Empty (k + 7) :=
  allN 2 (ap (fMinBday k φ_iso) ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 6, lv 7] ⟹
    ap (fMinBday k φ_iso) ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 6, lv 8] ⟹
    Term.bdEqual (bv (lv 7)) (bv (lv 8)))

private def fDisagree (k : ℕ) (φ_iso : LSet.BoundedFormula Empty (k + 3)) :
    LSet.BoundedFormula Empty (k + 8) :=
  exN 6
    (ap (fMinBday k φ_iso) ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 6, lv 8] ⊓
      ap (fMinBday k φ_iso) ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 6, lv 9] ⊓
      ap φ_iso ![lv 5, lv 8, lv 10] ⊓ ap φ_iso ![lv 5, lv 9, lv 11] ⊓
      call fIsZero ![lv 12] ⊓ call fIsOne ![lv 13] ⊓
      call fMemRel ![lv 10, lv 7, lv 12] ⊓ call fMemRel ![lv 11, lv 7, lv 13])

private def fLeastDis (k : ℕ) (φ_iso : LSet.BoundedFormula Empty (k + 3)) :
    LSet.BoundedFormula Empty (k + 8) :=
  ap (fDisagree k φ_iso) ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 6, lv 7] ⊓
    allN 1 (memF (bv (lv 8)) (bv (lv 7)) ⟹
      ∼(ap (fDisagree k φ_iso) ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 6, lv 8]))

private def fInL (k : ℕ) (φ_iso : LSet.BoundedFormula Empty (k + 3)) :
    LSet.BoundedFormula Empty (k + 8) :=
  memF (bv (lv 7)) (bv (lv 6)) ⊓
    exN 4
      (ap (fLeastDis k φ_iso) ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 6, lv 8] ⊓
        ap (fMinBday k φ_iso) ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 6, lv 9] ⊓
        ap φ_iso ![lv 5, lv 9, lv 10] ⊓ call fIsZero ![lv 11] ⊓
        call fMemRel ![lv 10, lv 8, lv 11] ⊓ call fMemRel ![lv 4, lv 7, lv 9])

private def fBad (k : ℕ) (φ_iso : LSet.BoundedFormula Empty (k + 3)) :
    LSet.BoundedFormula Empty (k + 9) :=
  memF (bv (lv 8)) (bv (lv 6)) ⊓
    exN 2
      (ap (fInL k φ_iso) ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 7, lv 9] ⊓
        ap (fShiftBy k) ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 8, lv 9, lv 10] ⊓
        ∼(ap (fInL k φ_iso) ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 7, lv 10]))

private def fLeastBad (k : ℕ) (φ_iso : LSet.BoundedFormula Empty (k + 3)) :
    LSet.BoundedFormula Empty (k + 9) :=
  ap (fBad k φ_iso) ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 6, lv 7, lv 8] ⊓
    allN 1 (memF (bv (lv 9)) (bv (lv 8)) ⟹
      ∼(ap (fBad k φ_iso) ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 6, lv 7, lv 9]))

private def fShrink (k : ℕ) (φ_iso : LSet.BoundedFormula Empty (k + 3)) :
    LSet.BoundedFormula Empty (k + 10) :=
  (∼(call fIsZero ![lv 6])) ⊓
    ((ap (fSingCase k φ_iso) ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 7] ⊓
        call fIsZero ![lv 8] ⊓
        allN 1 (memF (bv (lv 10)) (bv (lv 9)) ⇔
          ap (fMinBday k φ_iso) ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 7, lv 10])) ⊔
      (∼(ap (fSingCase k φ_iso) ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 7]) ⊓
        ap (fLeastBad k φ_iso) ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 6, lv 7, lv 8] ⊓
        allN 1 (memF (bv (lv 10)) (bv (lv 9)) ⇔
          (ap (fInL k φ_iso) ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 7, lv 10] ⊓
            exN 1 (ap (fShiftBy k) ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 8, lv 10, lv 11] ⊓
              ∼(ap (fInL k φ_iso) ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 7, lv 11]))))))

private def fSelect (k : ℕ) (φ_iso : LSet.BoundedFormula Empty (k + 3)) :
    LSet.BoundedFormula Empty (k + 7) :=
  exN 3
    (call fIsOmega ![lv 7] ⊓ memF (bv (lv 8)) (bv (lv 7)) ⊓
      (allN 1 ((memF (bv (lv 10)) (bv (lv 8)) ⊔ Term.bdEqual (bv (lv 10)) (bv (lv 8))) ⟹
        exN 1 (call fMemRel ![lv 9, lv 10, lv 11] ⊓
          allN 1 (call fMemRel ![lv 9, lv 10, lv 12] ⟹
            Term.bdEqual (bv (lv 12)) (bv (lv 11)))))) ⊓
      (exN 2 (call fIsZero ![lv 10] ⊓ call fOPair ![lv 11, lv 0, lv 2] ⊓
        call fMemRel ![lv 9, lv 10, lv 11])) ⊓
      (allN 2 (memF (bv (lv 10)) (bv (lv 8)) ⟹ call fIsSucc ![lv 11, lv 10] ⟹
        exN 6 (call fOPair ![lv 12, lv 14, lv 15] ⊓ call fOPair ![lv 13, lv 16, lv 17] ⊓
          call fMemRel ![lv 9, lv 10, lv 12] ⊓ call fMemRel ![lv 9, lv 11, lv 13] ⊓
          ap (fShrink k φ_iso)
            ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 14, lv 15, lv 16, lv 17]))) ⊓
      (exN 3 (call fIsZero ![lv 10] ⊓ call fOPair ![lv 11, lv 10, lv 12] ⊓
        call fMemRel ![lv 9, lv 8, lv 11] ⊓ memF (bv (lv 6)) (bv (lv 12)))))

/-- Closed 10-variable first-order axiomatization of a reverse-lex free abelian group torsor
`0 = θ, 1 = G, 2 = zG, 3 = addG, 4 = posG, 5 = delta, 6 = suppMax, 7 = T, 8 = act, 9 = R`. -/
private def fTorsorSetup : LSet.BoundedFormula Empty 10 :=
  (call fIsOrd ![0] ⊓ ∃' (memF &10 &0 ⊓ call fIsZero ![10])) ⊓
  (memF &2 &1 ⊓
    (∀' (memF &10 &1 ⟹ ∀' (memF &11 &1 ⟹ ∃' (memF &12 &1 ⊓ call fMemBin ![10, 11, 12, 3] ⊓
      ∀' (call fMemBin ![10, 11, 13, 3] ⟹ Term.bdEqual &13 &12))))) ⊓
    (∀' (memF &10 &1 ⟹ call fMemBin ![2, 10, 10, 3])) ⊓
    (∀' (memF &10 &1 ⟹ ∀' (memF &11 &1 ⟹ ∀' (memF &12 &1 ⟹
      call fMemBin ![10, 11, 12, 3] ⟹ call fMemBin ![11, 10, 12, 3])))) ⊓
    (∀' (memF &10 &1 ⟹ ∀' (memF &11 &1 ⟹ ∀' (memF &12 &1 ⟹
      ∀' (memF &13 &1 ⟹ ∀' (memF &14 &1 ⟹ ∀' (memF &15 &1 ⟹
        call fMemBin ![10, 11, 13, 3] ⟹ call fMemBin ![11, 12, 14, 3] ⟹
        call fMemBin ![13, 12, 15, 3] ⟹ call fMemBin ![10, 14, 15, 3]))))))) ⊓
    (∀' (memF &10 &1 ⟹ ∃' (memF &11 &1 ⊓ call fMemBin ![10, 11, 2, 3])))) ⊓
  ((∀' (memF &10 &4 ⟹ memF &10 &1)) ⊓
    (∼(memF &2 &4)) ⊓
    (∀' (memF &10 &4 ⟹ ∀' (memF &11 &4 ⟹ ∀' (memF &12 &1 ⟹
      call fMemBin ![10, 11, 12, 3] ⟹ memF &12 &4)))) ⊓
    (∀' (memF &10 &1 ⟹ (Term.bdEqual &10 &2 ⊔
      (memF &10 &4 ⊔ ∃' (memF &11 &4 ⊓ call fMemBin ![10, 11, 2, 3])))))) ⊓
  ((∀' (memF &10 &0 ⟹ ∃' (memF &11 &4 ⊓ call fMemRel ![5, 10, 11] ⊓
      call fMemRel ![6, 11, 10] ⊓
      ∀' (call fMemRel ![5, 10, 12] ⟹ Term.bdEqual &12 &11)))) ⊓
    (∀' (memF &10 &1 ⟹ (∼(Term.bdEqual &10 &2)) ⟹
      ∃' (memF &11 &0 ⊓ call fMemRel ![6, 10, 11] ⊓
        ∀' (call fMemRel ![6, 10, 12] ⟹ Term.bdEqual &12 &11)))) ⊓
    (∀' (memF &10 &1 ⟹ (∼(Term.bdEqual &10 &2)) ⟹ ∀' (memF &11 &1 ⟹
      call fMemBin ![10, 11, 2, 3] ⟹ ∀' (memF &12 &0 ⟹
        call fMemRel ![6, 10, 12] ⟹ call fMemRel ![6, 11, 12]))))) ⊓
  (∀' (memF &10 &4 ⟹ ∀' (memF &11 &0 ⟹ ∀' (memF &12 &0 ⟹
    call fMemRel ![6, 10, 12] ⟹ (Term.bdEqual &11 &12 ⊔ memF &11 &12) ⟹
    ∀' (call fMemRel ![5, 11, 13] ⟹ ∀' (memF &14 &1 ⟹
      call fMemBin ![14, 13, 10, 3] ⟹
      (Term.bdEqual &10 &13 ⊔ (memF &14 &4 ⊔
        ((∼(Term.bdEqual &14 &2)) ⊓ ∃' (memF &15 &11 ⊓ call fMemRel ![6, 14, 15])))))))))) ⊓
  (∀' ((memF &10 &0 ⊔ Term.bdEqual &10 &0) ⟹
    ∀' (memF &11 &1 ⟹
      (Term.bdEqual &11 &2 ⊔ ∃' (memF &12 &10 ⊓ call fMemRel ![6, 11, 12])) ⟹
      ∀' (call fIsOmega ![12] ⟹
        ∃' (memF &13 &12 ⊓ ∃' (
          (∀' ((memF &15 &13 ⊔ Term.bdEqual &15 &13) ⟹
            ∃' (memF &16 &1 ⊓ call fMemRel ![14, 15, 16] ⊓
              (Term.bdEqual &16 &2 ⊔ ∃' (memF &17 &10 ⊓ call fMemRel ![6, 16, 17])) ⊓
              ∀' (call fMemRel ![14, 15, 17] ⟹ Term.bdEqual &17 &16)))) ⊓
          (∃' (call fIsZero ![15] ⊓ call fMemRel ![14, 15, 2])) ⊓
          call fMemRel ![14, 13, 11] ⊓
          (∀' (memF &15 &13 ⟹ ∀' (call fIsSucc ![16, 15] ⟹
            ∀' (call fMemRel ![14, 15, 17] ⟹ ∀' (call fMemRel ![14, 16, 18] ⟹
              ∃' (memF &19 &10 ⊓ ∃' (call fMemRel ![5, 19, 20] ⊓
                (call fMemBin ![17, 20, 18, 3] ⊔ call fMemBin ![18, 20, 17, 3])))))))))))))) ⊓
  ((∃' (memF &10 &7)) ⊓
    (∀' (memF &10 &1 ⟹ ∀' (memF &11 &7 ⟹ ∃' (memF &12 &7 ⊓ call fMemBin ![10, 11, 12, 8] ⊓
      ∀' (call fMemBin ![10, 11, 13, 8] ⟹ Term.bdEqual &13 &12))))) ⊓
    (∀' (memF &10 &7 ⟹ call fMemBin ![2, 10, 10, 8])) ⊓
    (∀' (memF &10 &1 ⟹ ∀' (memF &11 &1 ⟹ ∀' (memF &12 &1 ⟹
      call fMemBin ![10, 11, 12, 3] ⟹
      ∀' (memF &13 &7 ⟹ ∀' (memF &14 &7 ⟹ ∀' (memF &15 &7 ⟹
        call fMemBin ![11, 13, 14, 8] ⟹ call fMemBin ![10, 14, 15, 8] ⟹
        call fMemBin ![12, 13, 15, 8]))))))) ⊓
    (∀' (memF &10 &7 ⟹ ∀' (memF &11 &7 ⟹ ∃' (memF &12 &1 ⊓ call fMemBin ![12, 10, 11, 8])))) ⊓
    call fIsLinOrdPair ![7, 9] ⊓
    (∀' (memF &10 &7 ⟹ ∀' (memF &11 &7 ⟹
      (call fMemRel ![9, 10, 11] ⇔
        ∃' (memF &12 &1 ⊓ (Term.bdEqual &12 &2 ⊔ memF &12 &4) ⊓
          call fMemBin ![12, 10, 11, 8]))))))

private def fDirLimBody (k : ℕ)
    (φ_le : LSet.BoundedFormula Empty (k + 2))
    (φ_sys : LSet.BoundedFormula Empty (k + 3))
    (φ_iso : LSet.BoundedFormula Empty (k + 3)) :
    LSet.BoundedFormula Empty (k + 0) :=
  (allN 1 (call fIsLinOrd ![lv 0] ⟹ ap φ_le ![lv 0, lv 0])) ⊓
  (allN 2 (call fIsLinOrd ![lv 0] ⟹ call fIsLinOrd ![lv 1] ⟹
    ap φ_le ![lv 0, lv 1] ⟹ ap φ_le ![lv 1, lv 0] ⟹
    Term.bdEqual (bv (lv 0)) (bv (lv 1)))) ⊓
  (allN 3 (call fIsLinOrd ![lv 0] ⟹ call fIsLinOrd ![lv 1] ⟹
    call fIsLinOrd ![lv 2] ⟹ ap φ_le ![lv 0, lv 1] ⟹
    ap φ_le ![lv 1, lv 2] ⟹ ap φ_le ![lv 0, lv 2])) ⊓
  (allN 2 (call fIsLinOrd ![lv 0] ⟹ call fIsLinOrd ![lv 1] ⟹
    exN 1 (call fIsLinOrd ![lv 2] ⊓ ap φ_le ![lv 0, lv 2] ⊓ ap φ_le ![lv 1, lv 2]))) ⊓
  (allN 2 (call fIsLinOrd ![lv 0] ⟹ call fIsLinOrd ![lv 1] ⟹
    ap φ_le ![lv 0, lv 1] ⟹
    exN 1 (call fIsOrderEmb ![lv 0, lv 1, lv 2] ⊓ ap φ_sys ![lv 0, lv 1, lv 2] ⊓
      allN 1 (ap φ_sys ![lv 0, lv 1, lv 3] ⟹ Term.bdEqual (bv (lv 3)) (bv (lv 2)))))) ⊓
  (allN 1 (call fIsLinOrd ![lv 0] ⟹ allN 1 (call fIsIdEmb ![lv 0, lv 1] ⟹
    ap φ_sys ![lv 0, lv 0, lv 1]))) ⊓
  (allN 3 (call fIsLinOrd ![lv 0] ⟹ call fIsLinOrd ![lv 1] ⟹
    call fIsLinOrd ![lv 2] ⟹ ap φ_le ![lv 0, lv 1] ⟹ ap φ_le ![lv 1, lv 2] ⟹
    allN 3 (ap φ_sys ![lv 0, lv 1, lv 3] ⟹ ap φ_sys ![lv 1, lv 2, lv 4] ⟹
      call fIsComp ![lv 3, lv 4, lv 5] ⟹ ap φ_sys ![lv 0, lv 2, lv 5]))) ⊓
  (allN 3 (call fOPair ![lv 0, lv 1, lv 2] ⟹ call fIsLinOrdPair ![lv 1, lv 2] ⟹
    allN 1 (memF (bv (lv 3)) (bv (lv 1)) ⟹
      exN 1 (call fIsSurreal ![lv 4] ⊓ ap φ_iso ![lv 0, lv 3, lv 4] ⊓
        allN 1 (ap φ_iso ![lv 0, lv 3, lv 5] ⟹ Term.bdEqual (bv (lv 5)) (bv (lv 4))))))) ⊓
  (allN 6 <|
    (call fOPair ![lv 0, lv 1, lv 2] ⟹ call fIsLinOrdPair ![lv 1, lv 2] ⟹
      call fOPair ![lv 3, lv 4, lv 5] ⟹ call fIsLinOrdPair ![lv 4, lv 5] ⟹
      allN 1 (memF (bv (lv 6)) (bv (lv 1)) ⟹
        allN 1 (memF (bv (lv 7)) (bv (lv 4)) ⟹
          allN 2 (ap φ_iso ![lv 0, lv 6, lv 8] ⟹ ap φ_iso ![lv 3, lv 7, lv 9] ⟹
            (ap (fDirLimLe k φ_le φ_sys) ![lv 0, lv 6, lv 3, lv 7] ⇔
              call fSurrealLe ![lv 8, lv 9])))))) ⊓
  (allN 1 (call fIsSurreal ![lv 0] ⟹
    exN 3 (call fOPair ![lv 1, lv 2, lv 3] ⊓ call fIsLinOrdPair ![lv 2, lv 3] ⊓
      exN 1 (memF (bv (lv 4)) (bv (lv 2)) ⊓ ap φ_iso ![lv 1, lv 4, lv 0]))))

private lemma definesSurrealDirectLimit_eq (k : ℕ)
    (φ_le : LSet.BoundedFormula Empty (k + 2))
    (φ_sys : LSet.BoundedFormula Empty (k + 3))
    (φ_iso : LSet.BoundedFormula Empty (k + 3)) :
    definesSurrealDirectLimit k φ_le φ_sys φ_iso =
      existss (k + 0) (fDirLimBody k φ_le φ_sys φ_iso) := rfl

/-! ### Semantics & basic `ZFC` toolkit inside an arbitrary model `M ⊨ ZFC` -/

private def mMem {M : Type} [str : LSet.Structure M] (a b : M) : Prop :=
  @Language.Structure.RelMap LSet M str 2 () ![a, b]

@[simp] private lemma snoc_at {α : Type*} {n : ℕ} (vs : Fin n → α) (a : α) (i : Fin (n + 1)) :
    (Fin.snoc vs a : Fin (n + 1) → α) i = if h : i.1 < n then vs ⟨i.1, h⟩ else a := by
  by_cases h : i.1 < n
  · rw [dif_pos h]; exact snoc_get_lt vs a i h
  · rw [dif_neg h]; exact snoc_get_eq vs a i (by omega)

@[simp] private lemma vec1_comp {α : Type*} {n : ℕ} (v : Fin n → α) (a : Fin n) :
    v ∘ ![a] = ![v a] := by ext ⟨m, hm⟩; rcases m with _ | _ <;> [simp; omega]

@[simp] private lemma vec2_comp {α : Type*} {n : ℕ} (v : Fin n → α) (a b : Fin n) :
    v ∘ ![a, b] = ![v a, v b] := by ext ⟨m, hm⟩; rcases m with _ | _ | _ <;> [simp; simp; omega]

@[simp] private lemma vec3_comp {α : Type*} {n : ℕ} (v : Fin n → α) (a b c : Fin n) :
    v ∘ ![a, b, c] = ![v a, v b, v c] := by
  ext ⟨m, hm⟩; rcases m with _ | _ | _ | _ <;> [simp; simp; simp; omega]

@[simp] private lemma vec4_comp {α : Type*} {n : ℕ} (v : Fin n → α) (a b c d : Fin n) :
    v ∘ ![a, b, c, d] = ![v a, v b, v c, v d] := by
  ext ⟨m, hm⟩; rcases m with _ | _ | _ | _ | _ <;> [simp; simp; simp; simp; omega]

private lemma term_realize_relabel {M : Type} [LSet.Structure M] {m n : ℕ}
    (g : Fin m → Fin n) (vs : Fin n → M) (t : LSet.Term (Empty ⊕ Fin m)) :
    Term.realize (Sum.elim Empty.elim vs) (Term.relabel (Sum.map id g) t) =
      Term.realize (Sum.elim Empty.elim (vs ∘ g)) t := by
  rw [termIdx_eq t]; rfl

private lemma realize_reindex {M : Type} [LSet.Structure M] :
    ∀ {m n : ℕ} (φ : LSet.BoundedFormula Empty m) (g : Fin m → Fin n) (vs : Fin n → M),
      (reindex g φ).Realize Empty.elim vs ↔ φ.Realize Empty.elim (vs ∘ g)
  | _, _, .falsum, _, _ => Iff.rfl
  | _, _, .equal _ _, g, vs => by simp only [reindex, BoundedFormula.Realize, term_realize_relabel]
  | _, _, .rel _ _, g, vs => by simp only [reindex, BoundedFormula.Realize, term_realize_relabel]
  | _, _, .imp φ₁ φ₂, g, vs => by
    simp only [reindex, BoundedFormula.Realize, realize_reindex φ₁ g, realize_reindex φ₂ g]
  | _, _, .all φ, g, vs => by
    simp only [reindex, BoundedFormula.Realize, realize_reindex φ]
    refine forall_congr' fun a => iff_of_eq (congrArg _ ?_)
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

@[simp] private lemma realize_call {M : Type} [LSet.Structure M] {r n : ℕ}
    (θ : LSet.BoundedFormula Empty r) (args : Fin r → Fin n) (vs : Fin n → M) :
    (call θ args).Realize Empty.elim vs ↔ θ.Realize Empty.elim (vs ∘ args) :=
  realize_reindex θ args vs

private lemma realize_ap {M : Type} [LSet.Structure M] {k r m : ℕ}
    (ψ : LSet.BoundedFormula Empty (k + r)) (args : Fin r → Fin (k + m))
    (ps : Fin k → M) (ys : Fin m → M) :
    (ap ψ args).Realize Empty.elim (Fin.addCases ps ys) ↔
      ψ.Realize Empty.elim
        (Fin.addCases ps (fun j => (Fin.addCases ps ys : Fin (k + m) → M) (args j))) := by
  rw [ap, realize_reindex]
  refine iff_of_eq (congrArg _ ?_)
  ext i; refine Fin.addCases (fun j => by simp) (fun j => by simp) i

@[simp] private lemma realize_memF {M : Type} [str : LSet.Structure M] {n : ℕ} {v : Empty → M}
    (t₁ t₂ : LSet.Term (Empty ⊕ Fin n)) (vs : Fin n → M) :
    (memF t₁ t₂).Realize v vs ↔ mMem (vs (termIdx t₁)) (vs (termIdx t₂)) := by
  rw [termIdx_eq t₁, termIdx_eq t₂]
  have hfn : (fun i : Fin 2 =>
      @Term.realize LSet M str _ (Sum.elim v vs)
        (![Term.var (Sum.inr (termIdx t₁)), Term.var (Sum.inr (termIdx t₂))] i)) =
      ![vs (termIdx t₁), vs (termIdx t₂)] := by
    ext ⟨i, hi⟩; rcases i with _ | _ | _ <;> [simp; simp; omega]
  exact iff_of_eq (congrArg (@Language.Structure.RelMap LSet M str 2 ()) hfn)

@[simp] private lemma realize_bdEq {M : Type} [LSet.Structure M] {n : ℕ} {v : Empty → M}
    (t₁ t₂ : LSet.Term (Empty ⊕ Fin n)) (vs : Fin n → M) :
    (Term.bdEqual t₁ t₂).Realize v vs ↔ vs (termIdx t₁) = vs (termIdx t₂) := by
  rw [termIdx_eq t₁, termIdx_eq t₂]; rfl

@[simp] private lemma termIdx_var {n : ℕ} (i : Fin n) :
    termIdx (Term.var (Sum.inr i) : LSet.Term (Empty ⊕ Fin n)) = i := rfl

@[simp] private lemma termIdx_bd {n : ℕ} (i : Fin n) :
    termIdx ((Term.var ∘ Sum.inr) i : LSet.Term (Empty ⊕ Fin n)) = i := rfl

@[simp] private lemma termIdx_bv {n : ℕ} (i : Fin n) : termIdx (bv i) = i := rfl

@[simp] private lemma realize_bv {M : Type} [LSet.Structure M] {n : ℕ}
    (v : Empty → M) (vs : Fin n → M) (i : Fin n) :
    Term.realize (Sum.elim v vs) (bv i) = vs i := rfl

@[simp] private lemma addCases_zero_left {α : Type*} {m : ℕ}
    (ys : Fin m → α) (j : Fin (0 + m)) :
    (Fin.addCases (Fin.elim0 : Fin 0 → α) ys : Fin (0 + m) → α) j = ys ⟨j.1, by omega⟩ := by
  let j' : Fin m := ⟨j.1, by omega⟩
  have hj : j = Fin.natAdd 0 j' := Fin.ext (Nat.zero_add j'.1).symm
  exact (congrArg (Fin.addCases (Fin.elim0 : Fin 0 → α) ys) hj).trans (Fin.addCases_right j')

private lemma addCases_at {α : Type*} {m n : ℕ}
    (xs : Fin m → α) (ys : Fin n → α) (i : Fin (m + n)) :
    (Fin.addCases xs ys : Fin (m + n) → α) i =
      if h : i.1 < m then xs ⟨i.1, h⟩ else ys ⟨i.1 - m, by omega⟩ := by
  by_cases h : i.1 < m
  · rw [dif_pos h]
    exact (congrArg (Fin.addCases xs ys) (Fin.ext rfl : i = Fin.castAdd n ⟨i.1, h⟩)).trans
      (Fin.addCases_left _)
  · rw [dif_neg h]
    exact (congrArg (Fin.addCases xs ys)
      (Fin.ext (by dsimp; omega) : i = Fin.natAdd m ⟨i.1 - m, by omega⟩)).trans
      (Fin.addCases_right _)

@[simp] private lemma realize_allN_zero {M : Type} [LSet.Structure M] {k m : ℕ}
    (φ : LSet.BoundedFormula Empty (k + (m + 0))) (vs : Fin (k + m) → M) :
    (allN 0 φ).Realize Empty.elim vs ↔ φ.Realize Empty.elim vs := Iff.rfl

@[simp] private lemma realize_allN_succ {M : Type} [LSet.Structure M] (d : ℕ) {k m : ℕ}
    (φ : LSet.BoundedFormula Empty (k + (m + (d + 1)))) (vs : Fin (k + m) → M) :
    (allN (d + 1) φ).Realize Empty.elim vs ↔
      (allN d (∀' φ)).Realize Empty.elim vs := Iff.rfl

@[simp] private lemma realize_exN_zero {M : Type} [LSet.Structure M] {k m : ℕ}
    (φ : LSet.BoundedFormula Empty (k + (m + 0))) (vs : Fin (k + m) → M) :
    (exN 0 φ).Realize Empty.elim vs ↔ φ.Realize Empty.elim vs := Iff.rfl

@[simp] private lemma realize_exN_succ {M : Type} [LSet.Structure M] (d : ℕ) {k m : ℕ}
    (φ : LSet.BoundedFormula Empty (k + (m + (d + 1)))) (vs : Fin (k + m) → M) :
    (exN (d + 1) φ).Realize Empty.elim vs ↔
      (exN d (∃' φ)).Realize Empty.elim vs := Iff.rfl

private lemma realize_foralls {M : Type} [LSet.Structure M] :
    ∀ (k : ℕ) (φ : LSet.BoundedFormula Empty k),
      BoundedFormula.Realize (foralls k φ) (Empty.elim : Empty → M) (Fin.elim0 : Fin 0 → M) ↔
        ∀ vs : Fin k → M, φ.Realize Empty.elim vs
  | 0, φ => ⟨fun h vs => (Subsingleton.elim Fin.elim0 vs) ▸ h, fun h => h Fin.elim0⟩
  | k + 1, φ => by
    simp only [foralls, realize_foralls k, BoundedFormula.Realize]
    exact ⟨fun h vs => by simpa using h (Fin.init vs) (vs (Fin.last k)),
      fun h ys a => h (Fin.snoc ys a)⟩

private lemma snoc_addCases {α : Type*} {k m : ℕ} (ps : Fin k → α) (ys : Fin m → α) (a : α) :
    (Fin.snoc (Fin.addCases ps ys : Fin (k + m) → α) a : Fin (k + (m + 1)) → α) =
      Fin.addCases (m := k) (n := m + 1) ps (Fin.snoc ys a : Fin (m + 1) → α) := by
  ext ⟨i, hi⟩
  by_cases him : i < k + m
  · rw [snoc_get_lt _ _ ⟨i, hi⟩ him]
    by_cases hk : i < k
    · have h1 : (⟨i, him⟩ : Fin (k + m)) = Fin.castAdd m ⟨i, hk⟩ := Fin.ext rfl
      have h2 : (⟨i, hi⟩ : Fin (k + (m + 1))) = Fin.castAdd (m + 1) ⟨i, hk⟩ := Fin.ext rfl
      rw [h1, h2, Fin.addCases_left, Fin.addCases_left]
    · let j : Fin m := ⟨i - k, by omega⟩
      have h1 : (⟨i, him⟩ : Fin (k + m)) = Fin.natAdd k j := Fin.ext (by dsimp [j]; omega)
      have h2 : (⟨i, hi⟩ : Fin (k + (m + 1))) = Fin.natAdd k j.castSucc :=
        Fin.ext (by dsimp [j]; omega)
      rw [h1, h2, Fin.addCases_right, Fin.addCases_right]
      exact (@Fin.snoc_castSucc m (fun _ => α) a ys j).symm
  · have heq : i = k + m := by have : i < k + (m + 1) := hi; omega
    rw [snoc_get_eq _ _ ⟨i, hi⟩ heq]
    have h2 : (⟨i, hi⟩ : Fin (k + (m + 1))) = Fin.natAdd k (Fin.last m) := Fin.ext heq
    rw [h2, Fin.addCases_right]
    exact (@Fin.snoc_last m (fun _ => α) a ys).symm

@[simp] private lemma addCases_castAdd {α : Type*} {k m : ℕ}
    (ps : Fin k → α) (ys : Fin m → α) (i : Fin k) :
    (Fin.addCases ps ys : Fin (k + m) → α) (Fin.castAdd m i) = ps i :=
  Fin.addCases_left i

@[simp] private lemma addCases_lv {α : Type*} {k m : ℕ}
    (ps : Fin k → α) (ys : Fin m → α) (j : Fin m) :
    (Fin.addCases ps ys : Fin (k + m) → α) (lv j) = ys j :=
  Fin.addCases_right j

private lemma addCases_append1 {α : Type*} {k m : ℕ}
    (ps : Fin k → α) (ys : Fin m → α) (a : α) :
    (Fin.addCases (m := k + m) (n := 1) (Fin.addCases ps ys) ![a] : Fin ((k + m) + 1) → α) =
      (Fin.addCases (m := k) (n := m + 1) ps (Fin.snoc ys a : Fin (m + 1) → α)) := by
  ext ⟨i, hi⟩
  by_cases him : i < k + m
  · have h1 : (⟨i, hi⟩ : Fin ((k + m) + 1)) = Fin.castAdd 1 ⟨i, him⟩ := Fin.ext rfl
    rw [h1, Fin.addCases_left]
    symm; exact (congrFun (snoc_addCases ps ys a).symm ⟨i, hi⟩).trans (snoc_get_lt _ _ _ him)
  · have heq : i = k + m := by omega
    have h1 : (⟨i, hi⟩ : Fin ((k + m) + 1)) = Fin.natAdd (k + m) 0 := Fin.ext (by simp [heq])
    have hL : (Fin.addCases (m := k + m) (n := 1) (Fin.addCases ps ys) ![a] :
        Fin ((k + m) + 1) → α) ⟨i, hi⟩ = a :=
      (congrArg (Fin.addCases (Fin.addCases ps ys) ![a]) h1).trans
        (Fin.addCases_right (0 : Fin 1))
    have hR : (Fin.addCases (m := k) (n := m + 1) ps
        (Fin.snoc ys a : Fin (m + 1) → α) : Fin (k + (m + 1)) → α) ⟨i, hi⟩ = a :=
      (congrFun (snoc_addCases ps ys a).symm ⟨i, hi⟩).trans (snoc_get_eq _ _ _ heq)
    exact hL.trans hR.symm

private lemma ap_eval {M : Type} [LSet.Structure M] {k r m : ℕ}
    (ψ : LSet.BoundedFormula Empty (k + r)) (args : Fin r → Fin (k + m))
    (ps : Fin k → M) (ys : Fin m → M) (zs : Fin r → M)
    (h : ∀ j : Fin r, (Fin.addCases ps ys : Fin (k + m) → M) (args j) = zs j) :
    (ap ψ args).Realize Empty.elim (Fin.addCases ps ys) ↔
      ψ.Realize Empty.elim (Fin.addCases ps zs) := by
  rw [realize_ap,
    show (fun j => (Fin.addCases ps ys : Fin (k + m) → M) (args j)) = zs from funext h]

private lemma mZfc {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) {σ : LSet.Sentence}
    (hσ : σ ∈ ZFC) :
    BoundedFormula.Realize σ (Empty.elim : Empty → M) (Fin.elim0 : Fin 0 → M) := by
  have h : M ⊨ σ := @Theory.Model.realize_of_mem LSet M _ ZFC hz σ hσ
  change BoundedFormula.Realize σ default default at h
  rwa [Subsingleton.elim (default : Empty → M) Empty.elim,
    Subsingleton.elim (default : Fin 0 → M) Fin.elim0] at h

private lemma mExt {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) {x y : M}
    (h : ∀ z, mMem z x ↔ mMem z y) : x = y := by
  have hax := mZfc hz (σ := axExtensionality) (by simp [ZFC])
  have h' : ∀ a b : M, (∀ z, mMem z a ↔ mMem z b) → a = b := by simpa [axExtensionality] using hax
  exact h' x y h

private lemma mEmpty_exists {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) :
    ∃ e : M, ∀ z, ¬ mMem z e := by
  have hax := mZfc hz (σ := axEmpty) (by simp [ZFC])
  simpa [axEmpty] using hax

private def mZero {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) : M :=
  (mEmpty_exists hz).choose

private lemma mZero_spec {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (z : M) :
    ¬ mMem z (mZero hz) :=
  (mEmpty_exists hz).choose_spec z

@[simp] private lemma realize_fIsZero {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (x : M) :
    fIsZero.Realize Empty.elim ![x] ↔ x = mZero hz := by
  have h : fIsZero.Realize Empty.elim ![x] ↔ ∀ z, ¬ mMem z x := by simp [fIsZero]
  rw [h]
  exact ⟨fun h => mExt hz fun z => ⟨fun hz' => False.elim (h z hz'),
      fun hz' => False.elim (mZero_spec hz z hz')⟩,
    fun h => h ▸ mZero_spec hz⟩

private lemma mUPair_exists {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (a b : M) :
    ∃ p : M, ∀ z, mMem z p ↔ z = a ∨ z = b := by
  have hax := mZfc hz (σ := axPairing) (by simp [ZFC])
  simp only [axPairing, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_sup, realize_memF, realize_bdEq,
    termIdx_bd] at hax
  simpa using hax a b

private def mUPair {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (a b : M) : M :=
  (mUPair_exists hz a b).choose

@[simp] private lemma mem_mUPair {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (a b z : M) :
    mMem z (mUPair hz a b) ↔ z = a ∨ z = b :=
  (mUPair_exists hz a b).choose_spec z

@[simp] private lemma realize_fUPair {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (s a b : M) :
    fUPair.Realize Empty.elim ![s, a, b] ↔ s = mUPair hz a b := by
  have h : fUPair.Realize Empty.elim ![s, a, b] ↔ ∀ z, mMem z s ↔ z = a ∨ z = b := by
    simp only [fUPair, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_sup, realize_memF, realize_bdEq, termIdx_bd]
    simp
  rw [h]
  exact ⟨fun hs => mExt hz fun z => (hs z).trans (mem_mUPair hz a b z).symm,
    fun hs => hs ▸ mem_mUPair hz a b⟩

private def mOne {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) : M :=
  mUPair hz (mZero hz) (mZero hz)

private lemma mZero_ne_mOne {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) :
    mZero hz ≠ mOne hz := fun h =>
  mZero_spec hz (mZero hz) (by
    have hm : mMem (mZero hz) (mOne hz) := (mem_mUPair hz _ _ _).mpr (Or.inl rfl)
    rwa [← h] at hm)

@[simp] private lemma realize_fIsOne {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (x : M) :
    fIsOne.Realize Empty.elim ![x] ↔ x = mOne hz := by
  have h : fIsOne.Realize Empty.elim ![x] ↔ ∀ z, mMem z x ↔ z = mZero hz := by
    simp only [fIsOne, BoundedFormula.realize_all, BoundedFormula.realize_iff, realize_memF,
      realize_call, termIdx_bd, vec1_comp, realize_fIsZero hz]
    simp
  rw [h]
  exact ⟨fun hx => mExt hz fun z => by simp [mOne, hx z], fun hx => by subst hx; simp [mOne]⟩

@[simp] private lemma realize_fIsSign {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (x : M) :
    fIsSign.Realize Empty.elim ![x] ↔ x = mZero hz ∨ x = mOne hz := by
  simp [fIsSign, realize_fIsZero hz, realize_fIsOne hz]

private def mOPair {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (a b : M) : M :=
  mUPair hz (mUPair hz a a) (mUPair hz a b)

private lemma mOPair_inj {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) {a₁ b₁ a₂ b₂ : M}
    (h : mOPair hz a₁ b₁ = mOPair hz a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hmem : ∀ z, z = mUPair hz a₁ a₁ ∨ z = mUPair hz a₁ b₁ ↔
      z = mUPair hz a₂ a₂ ∨ z = mUPair hz a₂ b₂ := fun z => by
    rw [← mem_mUPair hz, ← mem_mUPair hz]; exact iff_of_eq (congrArg (mMem z) h)
  have ha : a₁ = a₂ := by
    rcases (hmem (mUPair hz a₁ a₁)).mp (Or.inl rfl) with h1 | h1
    · exact ((mem_mUPair hz a₂ a₂ a₁).mp (by rw [← h1]; simp)).elim id id
    · exact (((mem_mUPair hz a₁ a₁ a₂).mp (by rw [h1]; simp)).elim id id).symm
  subst ha
  by_cases hab : a₁ = b₁
  · subst hab
    rcases (hmem (mUPair hz a₁ b₂)).mpr (Or.inr rfl) with h1 | h1 <;>
      exact ⟨rfl, (((mem_mUPair hz a₁ a₁ b₂).mp (by rw [← h1]; simp)).elim id id).symm⟩
  · rcases (hmem (mUPair hz a₁ b₁)).mp (Or.inr rfl) with h1 | h1
    · exact False.elim (hab (((mem_mUPair hz a₁ a₁ b₁).mp (by rw [← h1]; simp)).elim id id).symm)
    · exact ⟨rfl, ((mem_mUPair hz a₁ b₂ b₁).mp (by rw [← h1]; simp)).resolve_left (Ne.symm hab)⟩

@[simp] private lemma realize_fOPair {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (p a b : M) :
    fOPair.Realize Empty.elim ![p, a, b] ↔ p = mOPair hz a b := by
  have h : fOPair.Realize Empty.elim ![p, a, b] ↔
      ∃ u v, (u = mUPair hz a a ∧ v = mUPair hz a b) ∧ p = mUPair hz u v := by
    simp [fOPair, realize_fUPair hz]
  rw [h]
  exact ⟨fun ⟨u, v, ⟨hu, hv⟩, hp⟩ => by rw [hp, hu, hv]; rfl,
    fun hp => ⟨_, _, ⟨rfl, rfl⟩, hp⟩⟩

@[simp] private lemma realize_fMemRel {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (r a b : M) :
    fMemRel.Realize Empty.elim ![r, a, b] ↔ mMem (mOPair hz a b) r := by
  simp only [fMemRel, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_call,
    vec3_comp, realize_fOPair hz, realize_memF, termIdx_bd]
  exact ⟨fun ⟨_, hp, hm⟩ => hp ▸ hm, fun hm => ⟨_, rfl, hm⟩⟩

@[simp] private lemma realize_fMemBin {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC)
    (a b c op : M) :
    fMemBin.Realize Empty.elim ![a, b, c, op] ↔ mMem (mOPair hz (mOPair hz a b) c) op := by
  simp only [fMemBin, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_call,
    vec3_comp, realize_fOPair hz, realize_fMemRel hz]
  exact ⟨fun ⟨_, hp, hm⟩ => hp ▸ hm, fun hm => ⟨_, rfl, hm⟩⟩

private lemma mUnion_exists {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (x : M) :
    ∃ u : M, ∀ z, mMem z u ↔ ∃ y, mMem y x ∧ mMem z y := by
  have hax := mZfc hz (σ := axUnion) (by simp [ZFC])
  simp only [axUnion, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_memF, termIdx_bd] at hax
  simpa using hax x

private def mUnion {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (x : M) : M :=
  (mUnion_exists hz x).choose

@[simp] private lemma mem_mUnion {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (x z : M) :
    mMem z (mUnion hz x) ↔ ∃ y, mMem y x ∧ mMem z y :=
  (mUnion_exists hz x).choose_spec z

private def mSucc {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (x : M) : M :=
  mUnion hz (mUPair hz x (mUPair hz x x))

@[simp] private lemma mem_mSucc {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (x z : M) :
    mMem z (mSucc hz x) ↔ mMem z x ∨ z = x := by
  simp only [mSucc, mem_mUnion, mem_mUPair]
  exact ⟨fun ⟨y, hy, hzy⟩ => hy.elim (fun h => Or.inl (h ▸ hzy))
      (fun h => Or.inr (((mem_mUPair hz x x z).mp (h ▸ hzy)).elim id id)),
    fun h => h.elim (fun hzx => ⟨x, Or.inl rfl, hzx⟩)
      (fun hzx => ⟨mUPair hz x x, Or.inr rfl, by simp [hzx]⟩)⟩

@[simp] private lemma realize_fIsSucc {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (s x : M) :
    fIsSucc.Realize Empty.elim ![s, x] ↔ s = mSucc hz x := by
  have h : fIsSucc.Realize Empty.elim ![s, x] ↔ ∀ z, mMem z s ↔ mMem z x ∨ z = x := by
    simp only [fIsSucc, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_sup, realize_memF, realize_bdEq, termIdx_bd]
    simp
  rw [h]
  exact ⟨fun hs => mExt hz fun z => (hs z).trans (mem_mSucc hz x z).symm,
    fun hs => hs ▸ mem_mSucc hz x⟩

private lemma mPower_exists {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (x : M) :
    ∃ p : M, ∀ y, mMem y p ↔ ∀ z, mMem z y → mMem z x := by
  have hax := mZfc hz (σ := axPower) (by simp [ZFC])
  simp only [axPower, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_imp, realize_memF, termIdx_bd] at hax
  simpa using hax x

private def mPower {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (x : M) : M :=
  (mPower_exists hz x).choose

@[simp] private lemma mem_mPower {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (x y : M) :
    mMem y (mPower hz x) ↔ ∀ z, mMem z y → mMem z x :=
  (mPower_exists hz x).choose_spec y

private lemma mReg {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (x : M)
    (hne : ∃ y, mMem y x) : ∃ y, mMem y x ∧ ∀ z, mMem z y → ¬ mMem z x := by
  have hax := mZfc hz (σ := axRegularity) (by simp [ZFC])
  simp only [axRegularity, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    realize_memF, termIdx_bd] at hax
  simpa using hax x (by simpa using hne)

private lemma mSep {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) {k : ℕ}
    (ψ : LSet.BoundedFormula Empty (k + 1)) (ps : Fin k → M) (x : M) :
    ∃ y : M, ∀ z, mMem z y ↔
      mMem z x ∧ ψ.Realize Empty.elim (Fin.addCases ps ![z]) := by
  have hax : BoundedFormula.Realize (axSeparation k ψ) Empty.elim Fin.elim0 :=
    mZfc hz (Or.inl (Or.inr ⟨k, ψ, rfl⟩))
  have h1 := ((realize_foralls (k + 0) _).mp hax) (Fin.addCases ps Fin.elim0) x
  rcases BoundedFormula.realize_ex.mp h1 with ⟨y, hy⟩
  refine ⟨y, fun z => ?_⟩
  have hz' := hy z
  rw [snoc_addCases, snoc_addCases, snoc_addCases] at hz'
  simp only [BoundedFormula.realize_iff, BoundedFormula.realize_inf,
    realize_memF, termIdx_bv, addCases_lv] at hz'
  rw [ap_eval ψ ![lv 2] ps _ ![z] (fun j => by cases Subsingleton.elim j 0; simp )] at hz'
  simpa  using hz'

private lemma mRepl {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) {k : ℕ}
    (ψ : LSet.BoundedFormula Empty (k + 2)) (ps : Fin k → M) (x : M)
    (hfunc : ∀ u, mMem u x → ∀ v₁ v₂,
      ψ.Realize Empty.elim (Fin.addCases ps ![u, v₁]) →
      ψ.Realize Empty.elim (Fin.addCases ps ![u, v₂]) → v₁ = v₂) :
    ∃ y : M, ∀ v, mMem v y ↔
      ∃ u, mMem u x ∧ ψ.Realize Empty.elim (Fin.addCases ps ![u, v]) := by
  have hax : BoundedFormula.Realize (axReplacement k ψ) Empty.elim Fin.elim0 :=
    mZfc hz (Or.inr ⟨k, ψ, rfl⟩)
  have h1 := ((realize_foralls (k + 0) _).mp hax) (Fin.addCases ps Fin.elim0) x
  have hhyp := h1 fun u hu v₁ v₂ h₁ h₂ => by
    rw [snoc_addCases, snoc_addCases] at hu
    have hux : mMem u x := by simpa  using hu
    iterate 4 rw [snoc_addCases] at h₁ h₂ ⊢
    rw [ap_eval ψ ![lv 1, lv 2] ps _ ![u, v₁]
      (fun ⟨m, hm⟩ => by rcases m with _ | _ | _ <;> [simp ; simp ; omega])] at h₁
    rw [ap_eval ψ ![lv 1, lv 3] ps _ ![u, v₂]
      (fun ⟨m, hm⟩ => by rcases m with _ | _ | _ <;> [simp ; simp ; omega])] at h₂
    simpa  using hfunc u hux v₁ v₂ h₁ h₂
  rcases BoundedFormula.realize_ex.mp hhyp with ⟨y, hy⟩
  refine ⟨y, fun v => ?_⟩
  have hv := hy v
  iterate 3 rw [snoc_addCases] at hv
  simp only [BoundedFormula.realize_iff, realize_memF, termIdx_bv,
    addCases_lv, realize_exN_succ, realize_exN_zero, BoundedFormula.realize_ex] at hv
  refine hv.trans (exists_congr fun u => ?_)
  rw [snoc_addCases, BoundedFormula.realize_inf,
    ap_eval ψ ![lv 3, lv 2] ps _ ![u, v]
      (fun ⟨m, hm⟩ => by rcases m with _ | _ | _ <;> [simp ; simp ; omega])]
  simp

/-! ### Ordinals and `ω` in `M ⊨ ZFC` -/

private def mIsTrans {M : Type} [LSet.Structure M] (x : M) : Prop :=
  ∀ y, mMem y x → ∀ z, mMem z y → mMem z x

private def mIsOrd {M : Type} [LSet.Structure M] (α : M) : Prop :=
  mIsTrans α ∧ ∀ y, mMem y α → mIsTrans y

@[simp] private lemma realize_fIsOrd {M : Type} [LSet.Structure M] (α : M) :
    fIsOrd.Realize Empty.elim ![α] ↔ mIsOrd α := by
  have htr : ∀ x : M, fIsTrans.Realize Empty.elim ![x] ↔ mIsTrans x := fun x => by
    simp [fIsTrans, mIsTrans]
  simp [fIsOrd, htr, mIsOrd]

private lemma mOrd_zero {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) : mIsOrd (mZero hz) :=
  ⟨fun _ h => False.elim (mZero_spec hz _ h), fun _ h => False.elim (mZero_spec hz _ h)⟩

private lemma mOrd_elem {M : Type} [LSet.Structure M] {α β : M}
    (hα : mIsOrd α) (hβ : mMem β α) : mIsOrd β :=
  ⟨hα.2 β hβ, fun γ hγ => hα.2 γ (hα.1 β hβ γ hγ)⟩

private lemma mOrd_succ {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) {α : M}
    (hα : mIsOrd α) : mIsOrd (mSucc hz α) :=
  ⟨fun y hy z hzy => (mem_mSucc hz α z).mpr <| Or.inl <|
      ((mem_mSucc hz α y).mp hy).elim (fun h => hα.1 y h z hzy) (fun h => h ▸ hzy),
   fun y hy => ((mem_mSucc hz α y).mp hy).elim (hα.2 y) (fun h => h ▸ hα.1)⟩

private lemma mOrd_irrefl {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) {α : M}
    (h : mMem α α) : False := by
  rcases mReg hz (mUPair hz α α) ⟨α, by simp⟩ with ⟨y, hy, hd⟩
  rcases (mem_mUPair hz α α y).mp hy with rfl | rfl <;> exact hd y h (by simp)

private lemma mMem_asymm {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) {a b : M}
    (h₁ : mMem a b) (h₂ : mMem b a) : False := by
  rcases mReg hz (mUPair hz a b) ⟨a, by simp⟩ with ⟨y, hy, hd⟩
  rcases (mem_mUPair hz a b y).mp hy with rfl | rfl
  · exact hd b h₂ (by simp)
  · exact hd a h₁ (by simp)

private lemma mOrd_trichotomy {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) {α β : M}
    (hα : mIsOrd α) (hβ : mIsOrd β) : mMem α β ∨ α = β ∨ mMem β α := by
  by_contra hno
  let fNtri : LSet.BoundedFormula Empty 2 := ∼(memF &0 &1 ⊔ (Term.bdEqual &0 &1 ⊔ memF &1 &0))
  have hntri : ∀ x y : M, fNtri.Realize Empty.elim ![x, y] ↔ ¬ (mMem x y ∨ x = y ∨ mMem y x) :=
    fun x y => by simp [fNtri]
  rcases mSep hz (∃' (memF &2 &0 ⊓ call fNtri ![1, 2])) ![mSucc hz β] (mSucc hz α) with
    ⟨badA, hbadA⟩
  have hmemA : ∀ x, mMem x badA ↔ mMem x (mSucc hz α) ∧
      ∃ y, mMem y (mSucc hz β) ∧ ¬ (mMem x y ∨ x = y ∨ mMem y x) := fun x => by
    rw [hbadA]; simp [hntri, addCases_at]
  rcases mReg hz badA ⟨α, (hmemA α).mpr ⟨by simp, β, by simp, hno⟩⟩ with ⟨α₀, hα₀, hminA⟩
  rcases (hmemA α₀).mp hα₀ with ⟨hα₀s, y₀, hy₀s, hy₀n⟩
  have hα₀o : mIsOrd α₀ := mOrd_elem (mOrd_succ hz hα) hα₀s
  rcases mSep hz (call fNtri ![0, 1]) ![α₀] (mSucc hz β) with ⟨badB, hbadB⟩
  have hmemB : ∀ y, mMem y badB ↔ mMem y (mSucc hz β) ∧ ¬ (mMem α₀ y ∨ α₀ = y ∨ mMem y α₀) :=
    fun y => by rw [hbadB]; simp [hntri, addCases_at]
  rcases mReg hz badB ⟨y₀, (hmemB y₀).mpr ⟨hy₀s, hy₀n⟩⟩ with ⟨β₀, hβ₀, hminB⟩
  rcases (hmemB β₀).mp hβ₀ with ⟨hβ₀s, hβ₀n⟩
  have hβ₀o : mIsOrd β₀ := mOrd_elem (mOrd_succ hz hβ) hβ₀s
  refine hβ₀n (Or.inr (Or.inl (mExt hz fun z => ⟨fun hza => ?_, fun hzb => ?_⟩)))
  · have htri : mMem z β₀ ∨ z = β₀ ∨ mMem β₀ z := by
      by_contra hn
      exact hminA z hza ((hmemA z).mpr ⟨(mOrd_succ hz hα).1 α₀ hα₀s z hza, β₀, hβ₀s, hn⟩)
    exact htri.elim id fun h => False.elim <| hβ₀n <| Or.inr <| Or.inr <|
      h.elim (fun e => e ▸ hza) (hα₀o.1 z hza β₀)
  · have htri : mMem α₀ z ∨ α₀ = z ∨ mMem z α₀ := by
      by_contra hn
      exact hminB z hzb ((hmemB z).mpr ⟨(mOrd_succ hz hβ).1 β₀ hβ₀s z hzb, hn⟩)
    rcases htri with h1 | rfl | h3
    · exact False.elim (hβ₀n (Or.inl (hβ₀o.1 z hzb α₀ h1)))
    · exact False.elim (hβ₀n (Or.inl hzb))
    · exact h3

private lemma mOrd_least {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) {s : M}
    (hord : ∀ x, mMem x s → mIsOrd x) (hne : ∃ x, mMem x s) :
    ∃ μ, mMem μ s ∧ ∀ x, mMem x s → μ = x ∨ mMem μ x := by
  rcases mReg hz s hne with ⟨μ, hμ, hmin⟩
  refine ⟨μ, hμ, fun x hx => ?_⟩
  rcases mOrd_trichotomy hz (hord μ hμ) (hord x hx) with hlt | heq | hgt
  · exact Or.inr hlt
  · exact Or.inl heq
  · exact False.elim (hmin x hgt hx)

private lemma mIsInd_iff {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (w : M) :
    fIsInd.Realize Empty.elim ![w] ↔
      mMem (mZero hz) w ∧ ∀ x, mMem x w → mMem (mSucc hz x) w := by
  simp [fIsInd, realize_fIsZero hz, realize_fIsSucc hz]

private lemma mOmega_exists {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) :
    ∃ om : M, fIsOmega.Realize Empty.elim ![om] := by
  have hax := mZfc hz (σ := axInfinity) (by simp [ZFC])
  rcases BoundedFormula.realize_ex.mp hax with ⟨w₀, hw₀⟩
  rcases BoundedFormula.realize_inf.mp hw₀ with ⟨hw₀0, hw₀s⟩
  have h0w : mMem (mZero hz) w₀ := by
    rcases BoundedFormula.realize_ex.mp hw₀0 with ⟨e, he⟩
    rcases BoundedFormula.realize_inf.mp he with ⟨hew, he0⟩
    have hez : e = mZero hz := (realize_fIsZero hz e).mp fun z => by simpa  using he0 z
    subst hez; simpa  using hew
  have hsw : ∀ x, mMem x w₀ → mMem (mSucc hz x) w₀ := fun x hx => by
    rcases BoundedFormula.realize_ex.mp (hw₀s x (by simpa  using hx)) with ⟨s, hs⟩
    rcases BoundedFormula.realize_inf.mp hs with ⟨hsw', hsx⟩
    have hse : s = mSucc hz x := (realize_fIsSucc hz s x).mp fun z => by
      simpa [BoundedFormula.realize_iff, BoundedFormula.realize_sup] using hsx z
    subst hse; simpa  using hsw'
  rcases mSep hz (∀' (call fIsInd ![1] ⟹ memF &0 &1)) Fin.elim0 w₀ with ⟨om, hom⟩
  have hmem : ∀ z, mMem z om ↔ mMem z w₀ ∧
      ∀ w, mMem (mZero hz) w → (∀ x, mMem x w → mMem (mSucc hz x) w) → mMem z w := fun z => by
    rw [hom]; simp [mIsInd_iff hz]
  have hom0 : mMem (mZero hz) om := (hmem _).mpr ⟨h0w, fun _ h0 _ => h0⟩
  have homs : ∀ x, mMem x om → mMem (mSucc hz x) om := fun x hx =>
    (hmem _).mpr ⟨hsw x ((hmem x).mp hx).1, fun w h0 hs => hs x (((hmem x).mp hx).2 w h0 hs)⟩
  refine ⟨om, ?_⟩
  simp only [fIsOmega, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_call, realize_memF, termIdx_bd, vec1_comp,
    mIsInd_iff hz]
  exact ⟨by simpa using And.intro hom0 homs, fun w hw z hz' => by
    have hw' : mMem (mZero hz) w ∧ ∀ x, mMem x w → mMem (mSucc hz x) w := by simpa using hw
    simpa using ((hmem z).mp (by simpa using hz')).2 w hw'.1 hw'.2⟩

private def mOmega {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) : M :=
  (mOmega_exists hz).choose

private lemma mOmega_realize {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) :
    fIsOmega.Realize Empty.elim ![mOmega hz] :=
  (mOmega_exists hz).choose_spec

private lemma mOmega_zero {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) :
    mMem (mZero hz) (mOmega hz) := by
  have h := (BoundedFormula.realize_inf.mp (mOmega_realize hz)).1
  exact ((mIsInd_iff hz _).mp (by simpa using h)).1

private lemma mOmega_succ {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) {n : M}
    (hn : mMem n (mOmega hz)) : mMem (mSucc hz n) (mOmega hz) := by
  have h := (BoundedFormula.realize_inf.mp (mOmega_realize hz)).1
  exact ((mIsInd_iff hz _).mp (by simpa using h)).2 n hn

private lemma mOmega_sub_of_ind {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) {w : M}
    (h0 : mMem (mZero hz) w) (hs : ∀ n, mMem n w → mMem (mSucc hz n) w)
    {n : M} (hn : mMem n (mOmega hz)) : mMem n w := by
  have h := (BoundedFormula.realize_inf.mp (mOmega_realize hz)).2 w
    (by simpa [mIsInd_iff hz] using And.intro h0 hs) n (by simpa  using hn)
  simpa  using h

@[simp] private lemma realize_fIsOmega {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (w : M) :
    fIsOmega.Realize Empty.elim ![w] ↔ w = mOmega hz := by
  refine ⟨fun hw => ?_, fun h => h ▸ mOmega_realize hz⟩
  rcases BoundedFormula.realize_inf.mp hw with ⟨hwi, hwmin⟩
  rcases (mIsInd_iff hz w).mp (by simpa using hwi) with ⟨hw0, hws⟩
  refine mExt hz fun z => ⟨fun hzw => ?_, mOmega_sub_of_ind hz hw0 hws⟩
  have h := hwmin (mOmega hz)
    (by simpa [mIsInd_iff hz] using
      And.intro (mOmega_zero hz) (fun _ h => mOmega_succ hz h))
    z (by simpa  using hzw)
  simpa  using h

private lemma mOmega_ind {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) {k : ℕ}
    (ψ : LSet.BoundedFormula Empty (k + 1)) (ps : Fin k → M)
    (h0 : ψ.Realize Empty.elim (Fin.addCases ps ![mZero hz]))
    (hs : ∀ m, mMem m (mOmega hz) → ψ.Realize Empty.elim (Fin.addCases ps ![m]) →
      ψ.Realize Empty.elim (Fin.addCases ps ![mSucc hz m]))
    {n : M} (hn : mMem n (mOmega hz)) :
    ψ.Realize Empty.elim (Fin.addCases ps ![n]) := by
  rcases mSep hz ψ ps (mOmega hz) with ⟨s, hs'⟩
  exact ((hs' n).mp (mOmega_sub_of_ind hz ((hs' _).mpr ⟨mOmega_zero hz, h0⟩)
    (fun m hm => (hs' _).mpr ⟨mOmega_succ hz ((hs' m).mp hm).1,
      hs m ((hs' m).mp hm).1 ((hs' m).mp hm).2⟩) hn)).2

private lemma mOmega_ord {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) {n : M}
    (hn : mMem n (mOmega hz)) : mIsOrd n := by
  have h := mOmega_ind hz (k := 0) (call fIsOrd ![0]) Fin.elim0
    (by simpa using mOrd_zero hz)
    (fun m _ ihm => by simpa using mOrd_succ hz (by simpa using ihm)) hn
  simpa using h

private lemma mOmega_cases {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) {n : M}
    (hn : mMem n (mOmega hz)) :
    n = mZero hz ∨ ∃ m, mMem m (mOmega hz) ∧ n = mSucc hz m := by
  let ψ : LSet.BoundedFormula Empty (1 + 1) :=
    call fIsZero ![1] ⊔ ∃' (memF &2 &0 ⊓ call fIsSucc ![1, 2])
  have hiff : ∀ x, ψ.Realize Empty.elim (Fin.addCases (m := 1) (n := 1) ![mOmega hz] ![x]) ↔
      x = mZero hz ∨ ∃ m, mMem m (mOmega hz) ∧ x = mSucc hz m := fun x => by
    simp [ψ, realize_fIsZero hz, realize_fIsSucc hz, addCases_at]
  exact (hiff n).mp (mOmega_ind hz ψ ![mOmega hz] ((hiff _).mpr (Or.inl rfl))
    (fun m hm _ => (hiff _).mpr (Or.inr ⟨m, hm, rfl⟩)) hn)

private lemma mSucc_mem_mSucc_imp {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) {m n : M}
    (hn : mIsOrd n) (h : mMem (mSucc hz m) (mSucc hz n)) : mMem m n := by
  rcases (mem_mSucc hz n (mSucc hz m)).mp h with hlt | heq
  · exact hn.1 _ hlt m ((mem_mSucc hz m m).mpr (Or.inr rfl))
  · exact heq ▸ (mem_mSucc hz m m).mpr (Or.inr rfl)

private lemma mSucc_inj {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) {a b : M}
    (h : mSucc hz a = mSucc hz b) : a = b := by
  have ha := (mem_mSucc hz b a).mp (h ▸ (mem_mSucc hz a a).mpr (Or.inr rfl))
  have hb := (mem_mSucc hz a b).mp (h.symm ▸ (mem_mSucc hz b b).mpr (Or.inr rfl))
  exact ha.elim (fun h1 => hb.elim (fun h2 => False.elim (mMem_asymm hz h1 h2)) Eq.symm) id

private lemma mSucc_ne_zero {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (x : M) :
    mSucc hz x ≠ mZero hz := fun h =>
  mZero_spec hz x (h ▸ (mem_mSucc hz x x).mpr (Or.inr rfl))

/-! ### Surreals and induced order-embeddings `ℓ ↪ ⟨No, ≤⟩` in `M ⊨ ZFC` -/

private lemma surreal_props {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) {s : M}
    (hs : fIsSurreal.Realize Empty.elim ![s]) :
    ∃ α : M, mIsOrd α ∧
      (∀ p, mMem p s → ∃ ξ b, mMem ξ α ∧ (b = mZero hz ∨ b = mOne hz) ∧ p = mOPair hz ξ b) ∧
      (∀ ξ, mMem ξ α → ∃ b, (b = mZero hz ∨ b = mOne hz) ∧ mMem (mOPair hz ξ b) s ∧
        ∀ b', mMem (mOPair hz ξ b') s → b' = b) := by
  simp only [fIsSurreal, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_call, realize_memF,
    realize_bdEq, termIdx_bd, vec1_comp, vec3_comp, realize_fIsOrd, realize_fIsSign hz,
    realize_fOPair hz, realize_fMemRel hz] at hs
  simpa [and_assoc] using hs

private def sDom {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) {s : M}
    (hs : fIsSurreal.Realize Empty.elim ![s]) : M :=
  (surreal_props hz hs).choose

private lemma sDom_ord {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) {s : M}
    (hs : fIsSurreal.Realize Empty.elim ![s]) : mIsOrd (sDom hz hs) :=
  (surreal_props hz hs).choose_spec.1

private lemma realize_fHasDom_iff {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) {s : M}
    (hs : fIsSurreal.Realize Empty.elim ![s]) (α : M) :
    fHasDom.Realize Empty.elim ![s, α] ↔ α = sDom hz hs := by
  have hsp := (surreal_props hz hs).choose_spec
  have hmd : ∀ ξ, mMem ξ (sDom hz hs) ↔ ∃ b, mMem (mOPair hz ξ b) s := fun ξ =>
    ⟨fun h => let ⟨b, _, hm, _⟩ := hsp.2.2 ξ h; ⟨b, hm⟩,
     fun ⟨_, hm⟩ => let ⟨_, _, hξ, _, he⟩ := hsp.2.1 _ hm; (mOPair_inj hz he).1 ▸ hξ⟩
  have hf : fHasDom.Realize Empty.elim ![s, α] ↔
      mIsOrd α ∧ ∀ ξ, mMem ξ α ↔ ∃ b, mMem (mOPair hz ξ b) s := by
    simp only [fHasDom, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_iff, BoundedFormula.realize_ex, realize_call, realize_memF,
      termIdx_bd, vec1_comp, vec3_comp, realize_fIsOrd, realize_fMemRel hz]
    simp
  rw [hf]
  exact ⟨fun ⟨_, h⟩ => mExt hz fun ξ => (h ξ).trans (hmd ξ).symm,
    fun h => ⟨h ▸ hsp.1, fun ξ => h ▸ hmd ξ⟩⟩

private lemma realize_fSurrealLt_iff {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (s₁ s₂ : M) :
    fSurrealLt.Realize Empty.elim ![s₁, s₂] ↔
      ∃ ξ, mIsOrd ξ ∧
        (∀ ζ, mMem ζ ξ → ∀ b, mMem (mOPair hz ζ b) s₁ ↔ mMem (mOPair hz ζ b) s₂) ∧
        ((mMem (mOPair hz ξ (mZero hz)) s₁ ∧ mMem (mOPair hz ξ (mOne hz)) s₂) ∨
         ((¬ ∃ b, mMem (mOPair hz ξ b) s₁) ∧ mMem (mOPair hz ξ (mOne hz)) s₂) ∨
         (mMem (mOPair hz ξ (mZero hz)) s₁ ∧ ¬ ∃ b, mMem (mOPair hz ξ b) s₂)) := by
  simp only [fSurrealLt, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_not, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_iff, realize_call, realize_memF,
    termIdx_bd, vec1_comp, vec3_comp, realize_fIsOrd, realize_fMemRel hz,
    realize_fIsZero hz, realize_fIsOne hz]
  simp [and_assoc]

private lemma surrealLt_not_le {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) {s₁ s₂ : M}
    (hs₁ : fIsSurreal.Realize Empty.elim ![s₁])
    (hs₂ : fIsSurreal.Realize Empty.elim ![s₂])
    (hlt : fSurrealLt.Realize Empty.elim ![s₁, s₂]) :
    ¬ fSurrealLe.Realize Empty.elim ![s₂, s₁] := by
  have hno01 : ∀ {s : M}, fIsSurreal.Realize Empty.elim ![s] →
      ∀ ξ, mMem (mOPair hz ξ (mZero hz)) s → mMem (mOPair hz ξ (mOne hz)) s → False :=
    fun hs ξ h0 h1 => by
      have hsp := (surreal_props hz hs).choose_spec
      rcases hsp.2.1 _ h0 with ⟨_, _, hξ, _, he⟩
      rcases hsp.2.2 ξ ((mOPair_inj hz he).1 ▸ hξ) with ⟨_, _, _, hu⟩
      exact mZero_ne_mOne hz ((hu _ h0).trans (hu _ h1).symm)
  rcases (realize_fSurrealLt_iff hz s₁ s₂).mp hlt with ⟨ξ₁, ho₁, hag₁, hd₁⟩
  have hne_ag : ∀ {a : M},
      ((mMem (mOPair hz a (mZero hz)) s₁ ∧ mMem (mOPair hz a (mOne hz)) s₂) ∨
       ((¬ ∃ c, mMem (mOPair hz a c) s₁) ∧ mMem (mOPair hz a (mOne hz)) s₂) ∨
       (mMem (mOPair hz a (mZero hz)) s₁ ∧ ¬ ∃ c, mMem (mOPair hz a c) s₂)) →
      ¬ (∀ c, mMem (mOPair hz a c) s₁ ↔ mMem (mOPair hz a c) s₂) := by
    rintro a (⟨h0, h1⟩ | ⟨hn, h1⟩ | ⟨h0, hn⟩) hall
    · exact hno01 hs₁ a h0 ((hall _).mpr h1)
    · exact hn ⟨_, (hall _).mpr h1⟩
    · exact hn ⟨_, (hall _).mp h0⟩
  intro hle
  rcases BoundedFormula.realize_sup.mp hle with heq | hgt
  · have hs : s₂ = s₁ := by simpa using heq
    subst hs; exact hne_ag hd₁ fun _ => Iff.rfl
  · rcases (realize_fSurrealLt_iff hz s₂ s₁).mp (by simpa using hgt) with ⟨ξ₂, ho₂, hag₂, hd₂⟩
    rcases mOrd_trichotomy hz ho₁ ho₂ with h12 | rfl | h21
    · exact hne_ag hd₁ fun c => (hag₂ ξ₁ h12 c).symm
    · rcases hd₁ with ⟨h0₁, h1₂⟩ | ⟨hn₁, h1₂⟩ | ⟨h0₁, hn₂⟩ <;>
      rcases hd₂ with ⟨h0₂, h1₁⟩ | ⟨hn₂', h1₁⟩ | ⟨h0₂, hn₁'⟩
      · exact hno01 hs₁ ξ₁ h0₁ h1₁
      · exact hn₂' ⟨_, h1₂⟩
      · exact hn₁' ⟨_, h0₁⟩
      · exact hn₁ ⟨_, h1₁⟩
      · exact hn₂' ⟨_, h1₂⟩
      · exact hno01 hs₂ ξ₁ h0₂ h1₂
      · exact hn₂ ⟨_, h0₂⟩
      · exact hno01 hs₁ ξ₁ h0₁ h1₁
      · exact hn₂ ⟨_, h0₂⟩
    · rcases hd₂ with ⟨h0, h1⟩ | ⟨hn, h1⟩ | ⟨h0, hn⟩
      · exact hno01 hs₁ ξ₂ ((hag₁ ξ₂ h21 _).mpr h0) h1
      · exact hn ⟨_, (hag₁ ξ₂ h21 _).mp h1⟩
      · exact hn ⟨_, (hag₁ ξ₂ h21 _).mpr h0⟩

private lemma linOrdPair_props {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) {X R : M}
    (h : fIsLinOrdPair.Realize Empty.elim ![X, R]) :
    (∀ x, mMem x X → mMem (mOPair hz x x) R) ∧
    (∀ x y, mMem x X → mMem y X → mMem (mOPair hz x y) R → mMem (mOPair hz y x) R → x = y) ∧
    (∀ x y z, mMem x X → mMem y X → mMem z X →
      mMem (mOPair hz x y) R → mMem (mOPair hz y z) R → mMem (mOPair hz x z) R) ∧
    (∀ x y, mMem x X → mMem y X → mMem (mOPair hz x y) R ∨ mMem (mOPair hz y x) R) := by
  simp only [fIsLinOrdPair, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_sup, realize_memF, realize_bdEq,
    realize_call, termIdx_bd, vec3_comp, realize_fMemRel hz] at h
  rcases h with ⟨⟨⟨⟨_, hrefl⟩, hanti⟩, htrans⟩, htot⟩
  exact ⟨by simpa using hrefl, fun x y hx hy => by simpa using hanti x hx y hy,
    fun x y z hx hy hz' => by simpa using htrans x hx y hy z hz',
    fun x y hx hy => by simpa using htot x hx y hy⟩

private lemma mIdRel_exists {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (X : M) :
    ∃ f : M, ∀ p, mMem p f ↔ ∃ x, mMem x X ∧ p = mOPair hz x x := by
  rcases mSep hz (∃' (memF &2 &0 ⊓ call fOPair ![1, 2, 2])) ![X]
    (mPower hz (mPower hz X)) with ⟨f, hf⟩
  have hpow : ∀ x, mMem x X → mMem (mOPair hz x x) (mPower hz (mPower hz X)) := fun x hx =>
    (mem_mPower hz _ _).mpr fun u hu => by
      rcases (mem_mUPair hz _ _ u).mp hu with rfl | rfl <;>
        exact (mem_mPower hz _ _).mpr fun z hz' => by
          rcases (mem_mUPair hz x x z).mp hz' with rfl | rfl <;> exact hx
  refine ⟨f, fun p => ?_⟩
  have hfp : mMem p f ↔ mMem p (mPower hz (mPower hz X)) ∧ ∃ x, mMem x X ∧ p = mOPair hz x x := by
    rw [hf]; simp [realize_fOPair hz, addCases_at]
  rw [hfp]
  exact ⟨fun h => h.2, fun ⟨x, hx, hp⟩ => ⟨hp ▸ hpow x hx, x, hx, hp⟩⟩

private structure SurrealEmb {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) {k : ℕ}
    (φ_iso : LSet.BoundedFormula Empty (k + 3)) (ps : Fin k → M) (X R ℓ : M) where
  emb : M → M
  isSur : ∀ {x}, mMem x X → fIsSurreal.Realize Empty.elim ![emb x]
  iso : ∀ {x}, mMem x X → φ_iso.Realize Empty.elim (Fin.addCases ps ![ℓ, x, emb x])
  uniq : ∀ {x s}, mMem x X → φ_iso.Realize Empty.elim (Fin.addCases ps ![ℓ, x, s]) → s = emb x
  ord : ∀ {x₁ x₂}, mMem x₁ X → mMem x₂ X →
    (mMem (mOPair hz x₁ x₂) R ↔ fSurrealLe.Realize Empty.elim ![emb x₁, emb x₂])

private lemma dirlim_induces_emb {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) (k : ℕ)
    (φ_le : LSet.BoundedFormula Empty (k + 2))
    (φ_sys : LSet.BoundedFormula Empty (k + 3))
    (φ_iso : LSet.BoundedFormula Empty (k + 3))
    (ps : Fin k → M)
    (hbody : (fDirLimBody k φ_le φ_sys φ_iso).Realize Empty.elim (Fin.addCases ps Fin.elim0))
    {X R ℓ : M} (hlo : fIsLinOrdPair.Realize Empty.elim ![X, R]) (hℓ : ℓ = mOPair hz X R) :
    Nonempty (SurrealEmb hz φ_iso ps X R ℓ) := by
  classical
  simp only [fDirLimBody, BoundedFormula.realize_inf] at hbody
  rcases hbody with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrefl, _⟩, _⟩, _⟩, hsys_u⟩, hsys_id⟩, _⟩, hiso_u⟩, hiso_ord⟩, _⟩
  have hislo : fIsLinOrd.Realize Empty.elim ![ℓ] := by
    simp only [fIsLinOrd, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_call,
      vec3_comp, vec2_comp, realize_fOPair hz]
    exact ⟨X, R, by simpa using hℓ, by simpa using hlo⟩
  have hle_self : φ_le.Realize Empty.elim (Fin.addCases ps ![ℓ, ℓ]) := by
    have h1 := hrefl ℓ
    rw [snoc_addCases, BoundedFormula.realize_imp,
      ap_eval φ_le ![lv 0, lv 0] ps _ ![ℓ, ℓ]
        (fun ⟨m, hm⟩ => by rcases m with _ | _ | _ <;> [simp ; simp ; omega])] at h1
    exact h1 (by simpa  using hislo)
  have hex : ∀ x, mMem x X → ∃ s, fIsSurreal.Realize Empty.elim ![s] ∧
      φ_iso.Realize Empty.elim (Fin.addCases ps ![ℓ, x, s]) ∧
      ∀ s', φ_iso.Realize Empty.elim (Fin.addCases ps ![ℓ, x, s']) → s' = s := fun x hx => by
    have h1 := hiso_u ℓ X R
    iterate 3 rw [snoc_addCases] at h1
    have h2 := h1 (by simpa [realize_fOPair hz] using hℓ)
      (by simpa  using hlo) x
    rw [snoc_addCases] at h2
    rcases BoundedFormula.realize_ex.mp (h2 (by simpa  using hx)) with ⟨s, hs⟩
    rw [snoc_addCases] at hs
    rcases BoundedFormula.realize_inf.mp hs with ⟨hs12, hsu⟩
    rcases BoundedFormula.realize_inf.mp hs12 with ⟨hsur, hiso⟩
    rw [ap_eval φ_iso ![lv 0, lv 3, lv 4] ps _ ![ℓ, x, s]
      (fun ⟨m, hm⟩ => by
        rcases m with _ | _ | _ | _ <;> [simp ; simp ; simp ; omega])]
      at hiso
    refine ⟨s, by simpa  using hsur, hiso, fun s' hs' => ?_⟩
    have hu := hsu s'
    rw [snoc_addCases, BoundedFormula.realize_imp,
      ap_eval φ_iso ![lv 0, lv 3, lv 5] ps _ ![ℓ, x, s']
        (fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ <;>
            [simp ; simp ; simp ; omega])] at hu
    simpa  using hu hs'
  let emb : M → M := fun x => if h : mMem x X then (hex x h).choose else mZero hz
  have hisSur : ∀ {x}, mMem x X → fIsSurreal.Realize Empty.elim ![emb x] := fun {x} hx => by
    dsimp only [emb]; rw [dif_pos hx]; exact (hex x hx).choose_spec.1
  have hiso : ∀ {x}, mMem x X → φ_iso.Realize Empty.elim (Fin.addCases ps ![ℓ, x, emb x]) :=
    fun {x} hx => by dsimp only [emb]; rw [dif_pos hx]; exact (hex x hx).choose_spec.2.1
  have huniq : ∀ {x s}, mMem x X →
      φ_iso.Realize Empty.elim (Fin.addCases ps ![ℓ, x, s]) → s = emb x := fun {x s} hx hs => by
    dsimp only [emb]; rw [dif_pos hx]; exact (hex x hx).choose_spec.2.2 s hs
  refine ⟨{ emb := emb, isSur := hisSur, iso := hiso, uniq := huniq, ord := ?_ }⟩
  intro x₁ x₂ hx₁ hx₂
  have ho := hiso_ord ℓ X R ℓ X R
  iterate 6 rw [snoc_addCases] at ho
  have ho1 := ho (by simpa [realize_fOPair hz] using hℓ)
    (by simpa  using hlo)
    (by simpa [realize_fOPair hz] using hℓ)
    (by simpa  using hlo) x₁
  rw [snoc_addCases] at ho1
  have ho2 := ho1 (by simpa  using hx₁) x₂
  rw [snoc_addCases] at ho2
  have ho3 := ho2 (by simpa  using hx₂) (emb x₁) (emb x₂)
  rw [snoc_addCases, snoc_addCases] at ho3
  let ys10 : Fin 10 → M :=
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
      (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 ℓ) X) R) ℓ) X) R) x₁) x₂) (emb x₁)) (emb x₂)
  have hi₁ : (ap φ_iso ![lv 0, lv 6, lv 8]).Realize Empty.elim (Fin.addCases ps ys10) :=
    (ap_eval φ_iso ![lv 0, lv 6, lv 8] ps ys10 ![ℓ, x₁, emb x₁] (fun ⟨m, hm⟩ => by
      rcases m with _ | _ | _ | _ <;>
        [simp [ys10]; simp [ys10]; simp [ys10]; omega])).mpr (hiso hx₁)
  have hi₂ : (ap φ_iso ![lv 3, lv 7, lv 9]).Realize Empty.elim (Fin.addCases ps ys10) :=
    (ap_eval φ_iso ![lv 3, lv 7, lv 9] ps ys10 ![ℓ, x₂, emb x₂] (fun ⟨m, hm⟩ => by
      rcases m with _ | _ | _ | _ <;>
        [simp [ys10]; simp [ys10]; simp [ys10]; omega])).mpr (hiso hx₂)
  have hiff := BoundedFormula.realize_iff.mp (ho3 hi₁ hi₂)
  rw [ap_eval (fDirLimLe k φ_le φ_sys) ![lv 0, lv 6, lv 3, lv 7] ps _ ![ℓ, x₁, ℓ, x₂]
    (fun ⟨m, hm⟩ => by
      rcases m with _ | _ | _ | _ | _ <;>
        [simp ; simp ; simp ; simp ; omega])] at hiff
  have hiff' : (fDirLimLe k φ_le φ_sys).Realize Empty.elim (Fin.addCases ps ![ℓ, x₁, ℓ, x₂]) ↔
      fSurrealLe.Realize Empty.elim ![emb x₁, emb x₂] := by simpa  using hiff
  rw [← hiff']
  refine ⟨fun hR => ?_, fun hdir => ?_⟩
  · rcases mIdRel_exists hz X with ⟨fid, hfid⟩
    have hid : fIsIdEmb.Realize Empty.elim ![ℓ, fid] := by
      simp only [fIsIdEmb, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        BoundedFormula.realize_all, BoundedFormula.realize_iff, realize_call, realize_memF,
        termIdx_bd, vec3_comp, realize_fOPair hz]
      exact ⟨X, R, by simpa using hℓ, fun p => by simpa using hfid p⟩
    have hsf : φ_sys.Realize Empty.elim (Fin.addCases ps ![ℓ, ℓ, fid]) := by
      have h1 := hsys_id ℓ; rw [snoc_addCases] at h1
      have h2 := h1 (by simpa  using hislo) fid
      rw [snoc_addCases, BoundedFormula.realize_imp,
        ap_eval φ_sys ![lv 0, lv 0, lv 1] ps _ ![ℓ, ℓ, fid] (fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ <;>
            [simp ; simp ; simp ; omega])] at h2
      exact h2 (by simpa  using hid)
    simp only [fDirLimLe, realize_exN_succ, realize_exN_zero, BoundedFormula.realize_ex]
    refine ⟨ℓ, X, R, ?_⟩
    iterate 3 rw [snoc_addCases]
    simp only [BoundedFormula.realize_inf, realize_exN_succ, realize_exN_zero,
      BoundedFormula.realize_ex]
    refine ⟨⟨⟨⟨by simpa [realize_fOPair hz] using hℓ, by simpa  using hlo⟩,
      (ap_eval φ_le ![lv 0, lv 4] ps _ ![ℓ, ℓ] (fun ⟨m, hm⟩ => by
        rcases m with _ | _ | _ <;> [simp ; simp ; omega])).mpr hle_self⟩,
      (ap_eval φ_le ![lv 2, lv 4] ps _ ![ℓ, ℓ] (fun ⟨m, hm⟩ => by
        rcases m with _ | _ | _ <;> [simp ; simp ; omega])).mpr hle_self⟩,
      fid, fid, x₁, x₂, ?_⟩
    iterate 4 rw [snoc_addCases]
    refine ⟨⟨⟨⟨(ap_eval φ_sys ![lv 0, lv 4, lv 7] ps _ ![ℓ, ℓ, fid] (fun ⟨m, hm⟩ => by
        rcases m with _ | _ | _ | _ <;>
          [simp ; simp ; simp ; omega])).mpr hsf,
      (ap_eval φ_sys ![lv 2, lv 4, lv 8] ps _ ![ℓ, ℓ, fid] (fun ⟨m, hm⟩ => by
        rcases m with _ | _ | _ | _ <;>
          [simp ; simp ; simp ; omega])).mpr hsf⟩,
      by simpa [realize_fMemRel hz] using (hfid _).mpr ⟨x₁, hx₁, rfl⟩⟩,
      by simpa [realize_fMemRel hz] using (hfid _).mpr ⟨x₂, hx₂, rfl⟩⟩,
      by simpa [realize_fMemRel hz] using hR⟩
  · simp only [fDirLimLe, realize_exN_succ, realize_exN_zero, BoundedFormula.realize_ex] at hdir
    rcases hdir with ⟨ℓ₃, X₃, R₃, hd3⟩
    iterate 3 rw [snoc_addCases] at hd3
    simp only [BoundedFormula.realize_inf, realize_exN_succ, realize_exN_zero,
      BoundedFormula.realize_ex] at hd3
    rcases hd3 with ⟨⟨⟨⟨hℓ₃, hlo₃⟩, hle₃⟩, _⟩, f₁, f₂, y₁, y₂, hf4⟩
    iterate 4 rw [snoc_addCases] at hf4
    rcases hf4 with ⟨⟨⟨⟨hs₁, hs₂⟩, hm₁⟩, hm₂⟩, hR₃⟩
    have hℓ₃' : ℓ₃ = mOPair hz X₃ R₃ := by simpa [realize_fOPair hz] using hℓ₃
    have hlo₃' : fIsLinOrdPair.Realize Empty.elim ![X₃, R₃] := by simpa  using hlo₃
    have hislo₃ : fIsLinOrd.Realize Empty.elim ![ℓ₃] := by
      simp only [fIsLinOrd, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_call,
        vec3_comp, vec2_comp, realize_fOPair hz]
      exact ⟨X₃, R₃, by simpa using hℓ₃', by simpa using hlo₃'⟩
    rw [ap_eval φ_le ![lv 0, lv 4] ps _ ![ℓ, ℓ₃] (fun ⟨m, hm⟩ => by
      rcases m with _ | _ | _ <;> [simp ; simp ; omega])] at hle₃
    rw [ap_eval φ_sys ![lv 0, lv 4, lv 7] ps _ ![ℓ, ℓ₃, f₁] (fun ⟨m, hm⟩ => by
      rcases m with _ | _ | _ | _ <;>
        [simp ; simp ; simp ; omega])] at hs₁
    rw [ap_eval φ_sys ![lv 2, lv 4, lv 8] ps _ ![ℓ, ℓ₃, f₂] (fun ⟨m, hm⟩ => by
      rcases m with _ | _ | _ | _ <;>
        [simp ; simp ; simp ; omega])] at hs₂
    have hu := hsys_u ℓ ℓ₃; rw [snoc_addCases, snoc_addCases] at hu
    rcases BoundedFormula.realize_ex.mp (hu (by simpa  using hislo)
      (by simpa  using hislo₃)
      ((ap_eval φ_le ![lv 0, lv 1] ps _ ![ℓ, ℓ₃] (fun ⟨m, hm⟩ => by
        rcases m with _ | _ | _ <;> [simp ; simp ; omega])).mpr hle₃))
      with ⟨f, hf⟩
    rw [snoc_addCases] at hf
    rcases BoundedFormula.realize_inf.mp hf with ⟨hf12, hfu⟩
    have hemb : fIsOrderEmb.Realize Empty.elim ![ℓ, ℓ₃, f] := by
      simpa  using (BoundedFormula.realize_inf.mp hf12).1
    have hfeq : ∀ g, φ_sys.Realize Empty.elim (Fin.addCases ps ![ℓ, ℓ₃, g]) → g = f :=
      fun g hg => by
      have h1 := hfu g
      rw [snoc_addCases, BoundedFormula.realize_imp,
        ap_eval φ_sys ![lv 0, lv 1, lv 3] ps _ ![ℓ, ℓ₃, g] (fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ <;>
            [simp ; simp ; simp ; omega])] at h1
      simpa  using h1 hg
    cases hfeq f₁ hs₁; cases hfeq f₂ hs₂
    simp only [fIsOrderEmb, BoundedFormula.realize_ex, BoundedFormula.realize_inf] at hemb
    rcases hemb with ⟨X₁', R₁', X₃', R₃', ⟨⟨⟨hp₁, hp₃⟩, _⟩, hord'⟩⟩
    rcases mOPair_inj hz (((by simpa [realize_fOPair hz] using hp₁ : ℓ = _)).symm.trans hℓ)
      with ⟨rfl, rfl⟩
    rcases mOPair_inj hz (((by simpa [realize_fOPair hz] using hp₃ : ℓ₃ = _)).symm.trans hℓ₃')
      with ⟨rfl, rfl⟩
    have h12 := BoundedFormula.realize_iff.mp
      (hord' x₁ (by simpa  using hx₁) x₂ (by simpa  using hx₂))
    have hrhs : (∃' ∃' (call fMemRel ![2, 7, 9] ⊓ call fMemRel ![2, 8, 10] ⊓
        call fMemRel ![6, 9, 10])).Realize Empty.elim
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.snoc ![ℓ, ℓ₃, f₁] X₁') R₁') X₃') R₃') x₁) x₂) := by
      simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf]
      exact ⟨y₁, y₂, ⟨by simpa [realize_fMemRel hz] using hm₁,
        by simpa [realize_fMemRel hz] using hm₂⟩,
        by simpa [realize_fMemRel hz] using hR₃⟩
    simpa [realize_fMemRel hz] using h12.mpr hrhs

/-! ### Unpacked reverse-lex torsor structure `TorsorCtx` in `M ⊨ ZFC` -/

private structure TorsorCtx {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC) where
  θ : M
  G : M
  zG : M
  addG : M
  posG : M
  delta : M
  suppMax : M
  T : M
  act : M
  R : M
  ℓ : M
  hℓ : ℓ = mOPair hz T R
  ordθ : mIsOrd θ
  zero_mem_θ : mMem (mZero hz) θ
  zG_mem : mMem zG G
  gAdd : M → M → M
  add_mem : ∀ {a b}, mMem a G → mMem b G → mMem (gAdd a b) G
  add_rel : ∀ {a b}, mMem a G → mMem b G → mMem (mOPair hz (mOPair hz a b) (gAdd a b)) addG
  add_eq : ∀ {a b c}, mMem a G → mMem b G → mMem (mOPair hz (mOPair hz a b) c) addG → c = gAdd a b
  add_zero : ∀ {a}, mMem a G → gAdd zG a = a
  add_comm : ∀ {a b}, mMem a G → mMem b G → gAdd a b = gAdd b a
  add_assoc : ∀ {a b c}, mMem a G → mMem b G → mMem c G → gAdd (gAdd a b) c = gAdd a (gAdd b c)
  gNeg : M → M
  neg_mem : ∀ {a}, mMem a G → mMem (gNeg a) G
  neg_add : ∀ {a}, mMem a G → gAdd (gNeg a) a = zG
  pos_sub : ∀ {a}, mMem a posG → mMem a G
  zG_npos : ¬ mMem zG posG
  pos_tri : ∀ {a}, mMem a G → a = zG ∨ mMem a posG ∨ mMem (gNeg a) posG
  gDel : M → M
  del_pos : ∀ {i}, mMem i θ → mMem (gDel i) posG
  del_rel : ∀ {i}, mMem i θ → mMem (mOPair hz i (gDel i)) delta
  del_sm : ∀ {i}, mMem i θ → mMem (mOPair hz (gDel i) i) suppMax
  del_eq : ∀ {i d}, mMem i θ → mMem (mOPair hz i d) delta → d = gDel i
  sm_ex : ∀ {g}, mMem g G → g ≠ zG → ∃ m, mMem m θ ∧ mMem (mOPair hz g m) suppMax
  sm_neg : ∀ {g m}, mMem g G → g ≠ zG → mMem m θ →
    mMem (mOPair hz g m) suppMax → mMem (mOPair hz (gNeg g) m) suppMax
  border : ∀ {d i m h}, mMem d posG → mMem i θ → mMem m θ →
    mMem (mOPair hz d m) suppMax → (i = m ∨ mMem i m) →
    mMem h G → gAdd h (gDel i) = d →
    d = gDel i ∨ mMem h posG ∨ (h ≠ zG ∧ ∃ mh, mMem mh i ∧ mMem (mOPair hz h mh) suppMax)
  word_gen : ∀ {β g}, (mMem β θ ∨ β = θ) → mMem g G →
    (g = zG ∨ ∃ m, mMem m β ∧ mMem (mOPair hz g m) suppMax) →
    ∃ n w, mMem n (mOmega hz) ∧
      (∀ m, mMem m (mSucc hz n) → ∃ v, mMem v G ∧ mMem (mOPair hz m v) w ∧
        (v = zG ∨ ∃ i, mMem i β ∧ mMem (mOPair hz v i) suppMax) ∧
        ∀ v', mMem (mOPair hz m v') w → v' = v) ∧
      mMem (mOPair hz (mZero hz) zG) w ∧
      mMem (mOPair hz n g) w ∧
      (∀ m vm vs, mMem m n → mMem (mOPair hz m vm) w → mMem (mOPair hz (mSucc hz m) vs) w →
        ∃ j, mMem j β ∧ (vs = gAdd (gDel j) vm ∨ vm = gAdd (gDel j) vs))
  T_ne : ∃ t, mMem t T
  gAct : M → M → M
  act_mem : ∀ {g t}, mMem g G → mMem t T → mMem (gAct g t) T
  act_rel : ∀ {g t}, mMem g G → mMem t T → mMem (mOPair hz (mOPair hz g t) (gAct g t)) act
  act_eq : ∀ {g t t'}, mMem g G → mMem t T → mMem (mOPair hz (mOPair hz g t) t') act → t' = gAct g t
  act_zero : ∀ {t}, mMem t T → gAct zG t = t
  act_add : ∀ {g₁ g₂ t}, mMem g₁ G → mMem g₂ G → mMem t T →
    gAct (gAdd g₁ g₂) t = gAct g₁ (gAct g₂ t)
  act_trans : ∀ {t₁ t₂}, mMem t₁ T → mMem t₂ T → ∃ g, mMem g G ∧ gAct g t₁ = t₂
  lo : fIsLinOrdPair.Realize Empty.elim ![T, R]
  act_le : ∀ {g t}, mMem g posG → mMem t T → mMem (mOPair hz t (gAct g t)) R

private lemma unpack_torsorSetup {M : Type} [LSet.Structure M] (hz : M ⊨ ZFC)
    {θ G zG addG posG delta suppMax T act R ℓ : M}
    (htor : fTorsorSetup.Realize Empty.elim ![θ, G, zG, addG, posG, delta, suppMax, T, act, R])
    (hℓ : ℓ = mOPair hz T R) :
    ∃ C : TorsorCtx hz, C.θ = θ ∧ C.G = G ∧ C.zG = zG ∧ C.suppMax = suppMax ∧
      C.delta = delta ∧ C.T = T ∧ C.act = act ∧ C.R = R ∧ C.ℓ = ℓ := by
  classical
  simp only [fTorsorSetup, BoundedFormula.realize_inf] at htor
  rcases htor with ⟨⟨⟨⟨⟨⟨⟨hs1a, hs1b⟩, ⟨⟨⟨⟨⟨hs2a, hs2b⟩, hs2c⟩, hs2d⟩, hs2e⟩, hs2f⟩⟩,
    ⟨⟨⟨hs3a, hs3b⟩, _⟩, hs3d⟩⟩, ⟨⟨hs4a, hs4b⟩, hs4c⟩⟩, hs5⟩, hs6⟩,
    ⟨⟨⟨⟨⟨⟨hs7a, hs7b⟩, hs7c⟩, hs7d⟩, hs7e⟩, hs7f⟩, hs7g⟩⟩
  let vs0 : Fin 10 → M := ![θ, G, zG, addG, posG, delta, suppMax, T, act, R]
  have hordθ : mIsOrd θ := by simpa using hs1a
  have h0θ : mMem (mZero hz) θ := by
    rcases BoundedFormula.realize_ex.mp hs1b with ⟨e, he⟩
    rcases BoundedFormula.realize_inf.mp he with ⟨he1, he2⟩
    have : e = mZero hz := by simpa [realize_fIsZero hz] using he2
    subst this; simpa  using he1
  have hzG : mMem zG G := by simpa using hs2a
  have hadd_ex : ∀ a b, mMem a G → mMem b G →
      ∃ c, mMem c G ∧ mMem (mOPair hz (mOPair hz a b) c) addG ∧
        ∀ c', mMem (mOPair hz (mOPair hz a b) c') addG → c' = c := fun a b ha hb => by
    rcases BoundedFormula.realize_ex.mp
      (hs2b a (by simpa  using ha) b (by simpa  using hb)) with ⟨c, hc⟩
    rcases BoundedFormula.realize_inf.mp hc with ⟨hc12, hcu⟩
    rcases BoundedFormula.realize_inf.mp hc12 with ⟨hcG, hcr⟩
    exact ⟨c, by simpa  using hcG, by simpa [realize_fMemBin hz] using hcr,
      fun c' hc' => by
        simpa  using hcu c' (by simpa [realize_fMemBin hz] using hc')⟩
  let gAdd : M → M → M := fun a b =>
    if h : mMem a G ∧ mMem b G then (hadd_ex a b h.1 h.2).choose else zG
  have hadd_m : ∀ {a b}, mMem a G → mMem b G → mMem (gAdd a b) G := fun {a b} ha hb => by
    dsimp only [gAdd]; rw [dif_pos ⟨ha, hb⟩]; exact (hadd_ex a b ha hb).choose_spec.1
  have hadd_r : ∀ {a b}, mMem a G → mMem b G →
      mMem (mOPair hz (mOPair hz a b) (gAdd a b)) addG := fun {a b} ha hb => by
    dsimp only [gAdd]; rw [dif_pos ⟨ha, hb⟩]; exact (hadd_ex a b ha hb).choose_spec.2.1
  have hadd_e : ∀ {a b c}, mMem a G → mMem b G →
      mMem (mOPair hz (mOPair hz a b) c) addG → c = gAdd a b := fun {a b c} ha hb hc => by
    dsimp only [gAdd]; rw [dif_pos ⟨ha, hb⟩]; exact (hadd_ex a b ha hb).choose_spec.2.2 c hc
  have hadd_z : ∀ {a}, mMem a G → gAdd zG a = a := fun {a} ha =>
    (hadd_e hzG ha (by
      simpa [realize_fMemBin hz] using hs2c a (by simpa  using ha))).symm
  have hadd_c : ∀ {a b}, mMem a G → mMem b G → gAdd a b = gAdd b a := fun {a b} ha hb =>
    hadd_e hb ha (by
      simpa [realize_fMemBin hz] using hs2d a (by simpa  using ha)
        b (by simpa  using hb) (gAdd a b) (by simpa  using hadd_m ha hb)
        (by simpa [realize_fMemBin hz] using hadd_r ha hb))
  have hadd_a : ∀ {a b c}, mMem a G → mMem b G → mMem c G →
      gAdd (gAdd a b) c = gAdd a (gAdd b c) := fun {a b c} ha hb hc =>
    hadd_e ha (hadd_m hb hc) (by
      simpa [realize_fMemBin hz] using hs2e a (by simpa  using ha)
        b (by simpa  using hb) c (by simpa  using hc)
        (gAdd a b) (by simpa  using hadd_m ha hb)
        (gAdd b c) (by simpa  using hadd_m hb hc)
        (gAdd (gAdd a b) c) (by simpa  using hadd_m (hadd_m ha hb) hc)
        (by simpa [realize_fMemBin hz] using hadd_r ha hb)
        (by simpa [realize_fMemBin hz] using hadd_r hb hc)
        (by simpa [realize_fMemBin hz] using hadd_r (hadd_m ha hb) hc))
  have hneg_ex : ∀ a, mMem a G → ∃ b, mMem b G ∧ gAdd a b = zG := fun a ha => by
    rcases BoundedFormula.realize_ex.mp (hs2f a (by simpa  using ha)) with ⟨b, hb⟩
    rcases BoundedFormula.realize_inf.mp hb with ⟨hbG, hbr⟩
    have hbG' : mMem b G := by simpa  using hbG
    exact ⟨b, hbG',
      (hadd_e ha hbG' (by simpa [realize_fMemBin hz] using hbr)).symm⟩
  let gNeg : M → M := fun a => if h : mMem a G then (hneg_ex a h).choose else zG
  have hneg_m : ∀ {a}, mMem a G → mMem (gNeg a) G := fun {a} ha => by
    dsimp only [gNeg]; rw [dif_pos ha]; exact (hneg_ex a ha).choose_spec.1
  have hadd_n : ∀ {a}, mMem a G → gAdd a (gNeg a) = zG := fun {a} ha => by
    dsimp only [gNeg]; rw [dif_pos ha]; exact (hneg_ex a ha).choose_spec.2
  have hneg_a : ∀ {a}, mMem a G → gAdd (gNeg a) a = zG := fun ha =>
    (hadd_c (hneg_m ha) ha).trans (hadd_n ha)
  have hpos_s : ∀ {a}, mMem a posG → mMem a G := fun {a} ha => by
    simpa  using hs3a a (by simpa  using ha)
  have hzG_np : ¬ mMem zG posG := by simpa using hs3b
  have hpos_t : ∀ {a}, mMem a G → a = zG ∨ mMem a posG ∨ mMem (gNeg a) posG := fun {a} ha => by
    have ht := hs3d a (by simpa  using ha)
    rcases BoundedFormula.realize_sup.mp ht with h0 | hrest
    · exact Or.inl (by simpa  using h0)
    · rcases BoundedFormula.realize_sup.mp hrest with hp | hn
      · exact Or.inr (Or.inl (by simpa  using hp))
      · rcases BoundedFormula.realize_ex.mp hn with ⟨b, hb⟩
        rcases BoundedFormula.realize_inf.mp hb with ⟨hbp, hbr⟩
        have hbp' : mMem b posG := by simpa  using hbp
        have hbG : mMem b G := hpos_s hbp'
        have hab : gAdd a b = zG :=
          (hadd_e ha hbG (by simpa [realize_fMemBin hz] using hbr)).symm
        have hbe : b = gNeg a := by
          calc b = gAdd zG b := (hadd_z hbG).symm
            _ = gAdd (gAdd (gNeg a) a) b := by rw [hneg_a ha]
            _ = gAdd (gNeg a) (gAdd a b) := hadd_a (hneg_m ha) ha hbG
            _ = gAdd (gNeg a) zG := by rw [hab]
            _ = gNeg a := (hadd_c (hneg_m ha) hzG).trans (hadd_z (hneg_m ha))
        exact Or.inr (Or.inr (hbe ▸ hbp'))
  have hdel_ex : ∀ i, mMem i θ → ∃ d, mMem d posG ∧ mMem (mOPair hz i d) delta ∧
      mMem (mOPair hz d i) suppMax ∧ ∀ d', mMem (mOPair hz i d') delta → d' = d := fun i hi => by
    rcases BoundedFormula.realize_ex.mp (hs4a i (by simpa  using hi)) with ⟨d, hd⟩
    simp only [BoundedFormula.realize_inf] at hd
    rcases hd with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨d, by simpa  using h1, by simpa [realize_fMemRel hz] using h2,
      by simpa [realize_fMemRel hz] using h3,
      fun d' hd' => by
        simpa  using h4 d' (by simpa [realize_fMemRel hz] using hd')⟩
  let gDel : M → M := fun i => if h : mMem i θ then (hdel_ex i h).choose else zG
  have hdel_p : ∀ {i}, mMem i θ → mMem (gDel i) posG := fun {i} hi => by
    dsimp only [gDel]; rw [dif_pos hi]; exact (hdel_ex i hi).choose_spec.1
  have hdel_r : ∀ {i}, mMem i θ → mMem (mOPair hz i (gDel i)) delta := fun {i} hi => by
    dsimp only [gDel]; rw [dif_pos hi]; exact (hdel_ex i hi).choose_spec.2.1
  have hdel_s : ∀ {i}, mMem i θ → mMem (mOPair hz (gDel i) i) suppMax := fun {i} hi => by
    dsimp only [gDel]; rw [dif_pos hi]; exact (hdel_ex i hi).choose_spec.2.2.1
  have hdel_e : ∀ {i d}, mMem i θ → mMem (mOPair hz i d) delta → d = gDel i :=
    fun {i d} hi hd => by
      dsimp only [gDel]; rw [dif_pos hi]; exact (hdel_ex i hi).choose_spec.2.2.2 d hd
  have hsm_ex : ∀ {g}, mMem g G → g ≠ zG → ∃ m, mMem m θ ∧ mMem (mOPair hz g m) suppMax :=
    fun {g} hg hnz => by
      rcases BoundedFormula.realize_ex.mp
        (hs4b g (by simpa  using hg) (by simpa  using hnz)) with ⟨m, hm⟩
      simp only [BoundedFormula.realize_inf] at hm
      exact ⟨m, by simpa  using hm.1.1,
        by simpa [realize_fMemRel hz] using hm.1.2⟩
  have hsm_neg : ∀ {g m}, mMem g G → g ≠ zG → mMem m θ →
      mMem (mOPair hz g m) suppMax → mMem (mOPair hz (gNeg g) m) suppMax :=
    fun {g m} hg hnz hm hgm => by
      have h := hs4c g (by simpa  using hg) (by simpa  using hnz)
        (gNeg g) (by simpa  using hneg_m hg)
        (by simpa [realize_fMemBin hz] using (hadd_n hg) ▸ hadd_r hg (hneg_m hg))
        m (by simpa  using hm) (by simpa [realize_fMemRel hz] using hgm)
      simpa [realize_fMemRel hz] using h
  have hborder : ∀ {d i m h}, mMem d posG → mMem i θ → mMem m θ →
      mMem (mOPair hz d m) suppMax → (i = m ∨ mMem i m) → mMem h G → gAdd h (gDel i) = d →
      d = gDel i ∨ mMem h posG ∨ (h ≠ zG ∧ ∃ mh, mMem mh i ∧ mMem (mOPair hz h mh) suppMax) :=
    fun {d i m h} hdp hi hm hdm him hhG hhd => by
      have hr := hs5 d (by simpa  using hdp) i (by simpa  using hi)
        m (by simpa  using hm) (by simpa [realize_fMemRel hz] using hdm)
        (BoundedFormula.realize_sup.mpr <| him.imp
          (fun e => by simpa  using e) (fun e => by simpa  using e))
        (gDel i) (by simpa [realize_fMemRel hz] using hdel_r hi)
        h (by simpa  using hhG)
        (by simpa [realize_fMemBin hz] using hhd ▸ hadd_r hhG (hpos_s (hdel_p hi)))
      rcases BoundedFormula.realize_sup.mp hr with h1 | h23
      · exact Or.inl (by simpa  using h1)
      · rcases BoundedFormula.realize_sup.mp h23 with h2 | h3
        · exact Or.inr (Or.inl (by simpa  using h2))
        · rcases BoundedFormula.realize_inf.mp h3 with ⟨hnz, hexm⟩
          rcases BoundedFormula.realize_ex.mp hexm with ⟨mh, hmh⟩
          rcases BoundedFormula.realize_inf.mp hmh with ⟨hmhi, hmhs⟩
          exact Or.inr (Or.inr ⟨by simpa  using hnz, mh,
            by simpa  using hmhi, by simpa [realize_fMemRel hz] using hmhs⟩)
  have hword : ∀ {β g}, (mMem β θ ∨ β = θ) → mMem g G →
      (g = zG ∨ ∃ m, mMem m β ∧ mMem (mOPair hz g m) suppMax) →
      ∃ n w, mMem n (mOmega hz) ∧
        (∀ m, mMem m (mSucc hz n) → ∃ v, mMem v G ∧ mMem (mOPair hz m v) w ∧
          (v = zG ∨ ∃ i, mMem i β ∧ mMem (mOPair hz v i) suppMax) ∧
          ∀ v', mMem (mOPair hz m v') w → v' = v) ∧
        mMem (mOPair hz (mZero hz) zG) w ∧ mMem (mOPair hz n g) w ∧
        (∀ m vm vs, mMem m n → mMem (mOPair hz m vm) w → mMem (mOPair hz (mSucc hz m) vs) w →
          ∃ j, mMem j β ∧ (vs = gAdd (gDel j) vm ∨ vm = gAdd (gDel j) vs)) :=
    fun {β g} hβ hg hgH => by
      have hβ_sub : ∀ j, mMem j β → mMem j θ := fun j hj =>
        hβ.elim (fun hlt => hordθ.1 β hlt j hj) (fun e => e ▸ hj)
      have hr := hs6 β (BoundedFormula.realize_sup.mpr <| hβ.imp
          (fun e => by simpa  using e) (fun e => by simpa  using e))
        g (by simpa  using hg)
        (BoundedFormula.realize_sup.mpr <| hgH.imp (fun e => by simpa  using e)
          fun ⟨m, hm, hgm⟩ => BoundedFormula.realize_ex.mpr ⟨m, BoundedFormula.realize_inf.mpr
            ⟨by simpa  using hm, by simpa [realize_fMemRel hz] using hgm⟩⟩)
        (mOmega hz) (by simp [realize_fIsOmega hz])
      rcases BoundedFormula.realize_ex.mp hr with ⟨n, hn⟩
      rcases BoundedFormula.realize_inf.mp hn with ⟨hnom, hwex⟩
      rcases BoundedFormula.realize_ex.mp hwex with ⟨w, hw⟩
      simp only [BoundedFormula.realize_inf] at hw
      rcases hw with ⟨⟨⟨hw_fn, hw_0⟩, hw_n⟩, hw_st⟩
      refine ⟨n, w, by simpa  using hnom, fun m hm => ?_, ?_,
        by simpa [realize_fMemRel hz] using hw_n, fun m vm vs hm hvm hvs => ?_⟩
      · rcases BoundedFormula.realize_ex.mp (hw_fn m (BoundedFormula.realize_sup.mpr <|
          ((mem_mSucc hz n m).mp hm).imp (fun e => by simpa  using e)
            (fun e => by simpa  using e))) with ⟨v, hv⟩
        simp only [BoundedFormula.realize_inf] at hv
        rcases hv with ⟨⟨⟨hvG, hvw⟩, hvH⟩, hvu⟩
        refine ⟨v, by simpa  using hvG,
          by simpa [realize_fMemRel hz] using hvw, ?_, fun v' hv' => by
            simpa  using hvu v' (by simpa [realize_fMemRel hz] using hv')⟩
        rcases BoundedFormula.realize_sup.mp hvH with h0 | hexm
        · exact Or.inl (by simpa  using h0)
        · rcases BoundedFormula.realize_ex.mp hexm with ⟨i, hi⟩
          rcases BoundedFormula.realize_inf.mp hi with ⟨hiβ, hiv⟩
          exact Or.inr ⟨i, by simpa  using hiβ,
            by simpa [realize_fMemRel hz] using hiv⟩
      · rcases BoundedFormula.realize_ex.mp hw_0 with ⟨e, he⟩
        rcases BoundedFormula.realize_inf.mp he with ⟨he0, hew⟩
        have : e = mZero hz := by simpa [realize_fIsZero hz] using he0
        subst this; simpa [realize_fMemRel hz] using hew
      · have hvmG : mMem vm G := by
          rcases BoundedFormula.realize_ex.mp (hw_fn m (BoundedFormula.realize_sup.mpr <|
            Or.inl (by simpa  using hm))) with ⟨v, hv⟩
          simp only [BoundedFormula.realize_inf] at hv
          have he : vm = v := by
            simpa  using hv.2 vm (by simpa [realize_fMemRel hz] using hvm)
          subst he; simpa  using hv.1.1.1
        have hsm_le : mMem (mSucc hz m) n ∨ mSucc hz m = n := by
          have hno : mIsOrd n := mOmega_ord hz (by simpa  using hnom)
          rcases mOrd_trichotomy hz (mOrd_succ hz (mOrd_elem hno hm)) hno with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr h2
          · rcases (mem_mSucc hz m n).mp h3 with hnm | rfl
            · exact False.elim (mMem_asymm hz hm hnm)
            · exact False.elim (mOrd_irrefl hz hm)
        have hvsG : mMem vs G := by
          rcases BoundedFormula.realize_ex.mp (hw_fn (mSucc hz m) (BoundedFormula.realize_sup.mpr <|
            hsm_le.imp (fun e => by simpa  using e) (fun e => by simpa  using e)))
            with ⟨v, hv⟩
          simp only [BoundedFormula.realize_inf] at hv
          have he : vs = v := by
            simpa  using hv.2 vs (by simpa [realize_fMemRel hz] using hvs)
          subst he; simpa  using hv.1.1.1
        have hst := hw_st m (by simpa  using hm) (mSucc hz m)
          (by simp [realize_fIsSucc hz])
          vm (by simpa [realize_fMemRel hz] using hvm)
          vs (by simpa [realize_fMemRel hz] using hvs)
        rcases BoundedFormula.realize_ex.mp hst with ⟨j, hj⟩
        rcases BoundedFormula.realize_inf.mp hj with ⟨hjβ, hdjex⟩
        have hjβ' : mMem j β := by simpa  using hjβ
        have hjθ : mMem j θ := hβ_sub j hjβ'
        rcases BoundedFormula.realize_ex.mp hdjex with ⟨dj, hdj⟩
        rcases BoundedFormula.realize_inf.mp hdj with ⟨hdjr, hpm⟩
        have hdje : dj = gDel j :=
          hdel_e hjθ (by simpa [realize_fMemRel hz] using hdjr)
        subst hdje
        have hdjG : mMem (gDel j) G := hpos_s (hdel_p hjθ)
        refine ⟨j, hjβ', ?_⟩
        rcases BoundedFormula.realize_sup.mp hpm with hp | hm'
        · left
          exact (hadd_e hvmG hdjG (by simpa [realize_fMemBin hz] using hp)).trans
            (hadd_c hvmG hdjG)
        · right
          exact (hadd_e hvsG hdjG (by simpa [realize_fMemBin hz] using hm')).trans
            (hadd_c hvsG hdjG)
  have hTne : ∃ t, mMem t T := by
    rcases BoundedFormula.realize_ex.mp hs7a with ⟨t, ht⟩
    exact ⟨t, by simpa  using ht⟩
  have hact_ex : ∀ g t, mMem g G → mMem t T →
      ∃ t', mMem t' T ∧ mMem (mOPair hz (mOPair hz g t) t') act ∧
        ∀ t'', mMem (mOPair hz (mOPair hz g t) t'') act → t'' = t' := fun g t hg ht => by
    rcases BoundedFormula.realize_ex.mp
      (hs7b g (by simpa  using hg) t (by simpa  using ht)) with ⟨t', ht'⟩
    simp only [BoundedFormula.realize_inf] at ht'
    exact ⟨t', by simpa  using ht'.1.1,
      by simpa [realize_fMemBin hz] using ht'.1.2,
      fun t'' ht'' => by
        simpa  using ht'.2 t'' (by simpa [realize_fMemBin hz] using ht'')⟩
  let gAct : M → M → M := fun g t =>
    if h : mMem g G ∧ mMem t T then (hact_ex g t h.1 h.2).choose else t
  have hact_m : ∀ {g t}, mMem g G → mMem t T → mMem (gAct g t) T := fun {g t} hg ht => by
    dsimp only [gAct]; rw [dif_pos ⟨hg, ht⟩]; exact (hact_ex g t hg ht).choose_spec.1
  have hact_r : ∀ {g t}, mMem g G → mMem t T →
      mMem (mOPair hz (mOPair hz g t) (gAct g t)) act := fun {g t} hg ht => by
    dsimp only [gAct]; rw [dif_pos ⟨hg, ht⟩]; exact (hact_ex g t hg ht).choose_spec.2.1
  have hact_e : ∀ {g t t'}, mMem g G → mMem t T →
      mMem (mOPair hz (mOPair hz g t) t') act → t' = gAct g t := fun {g t t'} hg ht h => by
    dsimp only [gAct]; rw [dif_pos ⟨hg, ht⟩]; exact (hact_ex g t hg ht).choose_spec.2.2 t' h
  have hact_z : ∀ {t}, mMem t T → gAct zG t = t := fun {t} ht =>
    (hact_e hzG ht (by
      simpa [realize_fMemBin hz] using hs7c t (by simpa  using ht))).symm
  have hact_a : ∀ {g₁ g₂ t}, mMem g₁ G → mMem g₂ G → mMem t T →
      gAct (gAdd g₁ g₂) t = gAct g₁ (gAct g₂ t) := fun {g₁ g₂ t} hg₁ hg₂ ht =>
    (hact_e (hadd_m hg₁ hg₂) ht (by
      simpa [realize_fMemBin hz] using hs7d g₁ (by simpa  using hg₁)
        g₂ (by simpa  using hg₂) (gAdd g₁ g₂) (by simpa  using hadd_m hg₁ hg₂)
        (by simpa [realize_fMemBin hz] using hadd_r hg₁ hg₂)
        t (by simpa  using ht) (gAct g₂ t) (by simpa  using hact_m hg₂ ht)
        (gAct g₁ (gAct g₂ t)) (by simpa  using hact_m hg₁ (hact_m hg₂ ht))
        (by simpa [realize_fMemBin hz] using hact_r hg₂ ht)
        (by simpa [realize_fMemBin hz] using hact_r hg₁ (hact_m hg₂ ht)))).symm
  have hact_tr : ∀ {t₁ t₂}, mMem t₁ T → mMem t₂ T → ∃ g, mMem g G ∧ gAct g t₁ = t₂ :=
    fun {t₁ t₂} ht₁ ht₂ => by
      rcases BoundedFormula.realize_ex.mp
        (hs7e t₁ (by simpa  using ht₁) t₂ (by simpa  using ht₂)) with ⟨g, hg⟩
      rcases BoundedFormula.realize_inf.mp hg with ⟨hgG, hgr⟩
      have hgG' : mMem g G := by simpa  using hgG
      exact ⟨g, hgG',
        (hact_e hgG' ht₁ (by simpa [realize_fMemBin hz] using hgr)).symm⟩
  have hact_le : ∀ {g t}, mMem g posG → mMem t T → mMem (mOPair hz t (gAct g t)) R :=
    fun {g t} hgp ht => by
      have hgG : mMem g G := hpos_s hgp
      have hiff := BoundedFormula.realize_iff.mp (hs7g t (by simpa  using ht)
        (gAct g t) (by simpa  using hact_m hgG ht))
      have hr := hiff.mpr <| BoundedFormula.realize_ex.mpr ⟨g, BoundedFormula.realize_inf.mpr
        ⟨BoundedFormula.realize_inf.mpr ⟨by simpa  using hgG,
          BoundedFormula.realize_sup.mpr (Or.inr (by simpa  using hgp))⟩,
         by simpa [realize_fMemBin hz] using hact_r hgG ht⟩⟩
      simpa [realize_fMemRel hz] using hr
  exact ⟨{ θ := θ, G := G, zG := zG, addG := addG, posG := posG, delta := delta,
           suppMax := suppMax, T := T, act := act, R := R, ℓ := ℓ, hℓ := hℓ, ordθ := hordθ,
           zero_mem_θ := h0θ, zG_mem := hzG, gAdd := gAdd, add_mem := hadd_m, add_rel := hadd_r,
           add_eq := hadd_e, add_zero := hadd_z, add_comm := hadd_c, add_assoc := hadd_a,
           gNeg := gNeg, neg_mem := hneg_m, neg_add := hneg_a, pos_sub := hpos_s,
           zG_npos := hzG_np, pos_tri := hpos_t, gDel := gDel, del_pos := hdel_p,
           del_rel := hdel_r, del_sm := hdel_s, del_eq := hdel_e, sm_ex := hsm_ex,
           sm_neg := hsm_neg, border := hborder, word_gen := hword, T_ne := hTne, gAct := gAct,
           act_mem := hact_m, act_rel := hact_r, act_eq := hact_e, act_zero := hact_z,
           act_add := hact_a, act_trans := hact_tr, lo := by simpa using hs7f,
           act_le := hact_le },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def TorsorCtx.inH {M : Type} [LSet.Structure M] {hz : M ⊨ ZFC}
    (C : TorsorCtx hz) (β g : M) : Prop :=
  mMem g C.G ∧ (g = C.zG ∨ ∃ m, mMem m β ∧ mMem (mOPair hz g m) C.suppMax)

private def TorsorCtx.isCoset {M : Type} [LSet.Structure M] {hz : M ⊨ ZFC}
    (C : TorsorCtx hz) (β S : M) : Prop :=
  (∀ t, mMem t S → mMem t C.T) ∧ (∃ t, mMem t S) ∧
  (∀ t g, mMem t S → C.inH β g → mMem (C.gAct g t) S) ∧
  (∀ t₁ t₂, mMem t₁ S → mMem t₂ S → ∃ g, C.inH β g ∧ C.gAct g t₁ = t₂)

private lemma TorsorCtx.inH_neg {M : Type} [LSet.Structure M] {hz : M ⊨ ZFC}
    (C : TorsorCtx hz) {β g : M} (hβ : mMem β (mSucc hz C.θ)) (hg : C.inH β g) :
    C.inH β (C.gNeg g) := by
  refine ⟨C.neg_mem hg.1, ?_⟩
  by_cases h0 : g = C.zG
  · subst h0; exact Or.inl ((C.add_comm (C.neg_mem C.zG_mem) C.zG_mem).trans
      (C.add_zero (C.neg_mem C.zG_mem)) |>.symm.trans (C.neg_add C.zG_mem))
  · rcases hg.2 with h | ⟨m, hm, hgm⟩
    · exact False.elim (h0 h)
    · have hmθ : mMem m C.θ :=
        ((mem_mSucc hz C.θ β).mp hβ).elim (fun h => C.ordθ.1 β h m hm) (fun e => e ▸ hm)
      exact Or.inr ⟨m, hm, C.sm_neg hg.1 h0 hmθ hgm⟩

private lemma TorsorCtx.word_inv {M : Type} [LSet.Structure M] {hz : M ⊨ ZFC}
    (C : TorsorCtx hz) {β γ S L : M}
    (hβ : mMem β (mSucc hz C.θ)) (hγβ : mMem γ β ∨ γ = β) (hcos : C.isCoset β S)
    (hLS : ∀ t, mMem t L → mMem t S)
    (hLdown : ∀ t₁ t₂, mMem t₁ S → mMem t₂ L → mMem (mOPair hz t₁ t₂) C.R → mMem t₁ L)
    (hLplus : ∀ j t, mMem j γ → mMem t L → mMem (C.gAct (C.gDel j) t) L)
    {u g : M} (huL : mMem u L) (hgγ : C.inH γ g) :
    mMem (C.gAct g u) L := by
  have hβo : mIsOrd β := mOrd_elem (mOrd_succ hz C.ordθ) hβ
  have hγs : mMem γ (mSucc hz C.θ) :=
    hγβ.elim (fun h => (mOrd_succ hz C.ordθ).1 β hβ γ h) (fun e => e ▸ hβ)
  have hγ_sub : ∀ j, mMem j γ → mMem j C.θ := fun j hj =>
    ((mem_mSucc hz C.θ γ).mp hγs).elim (fun h => C.ordθ.1 γ h j hj) (fun e => e ▸ hj)
  have hγβ_H : ∀ {h}, C.inH γ h → C.inH β h := fun hh =>
    ⟨hh.1, hh.2.imp id fun ⟨m, hm, hgm⟩ =>
      ⟨m, hγβ.elim (fun hlt => hβo.1 γ hlt m hm) (fun e => e ▸ hm), hgm⟩⟩
  rcases C.word_gen ((mem_mSucc hz C.θ γ).mp hγs) hgγ.1 hgγ.2 with
    ⟨n, w, hn, hw_fn, hw_0, hw_n, hw_st⟩
  have hno : mIsOrd n := mOmega_ord hz hn
  have huS : mMem u S := hLS u huL
  have huT : mMem u C.T := hcos.1 u huS
  let ψ : LSet.BoundedFormula Empty (5 + 1) :=
    memF &5 &0 ⟹ ∃' (call fMemRel ![1, 5, 6] ⊓ ∃' (memF &7 &4 ⊓ call fMemBin ![6, 2, 7, 3]))
  have hψ : ∀ m, ψ.Realize Empty.elim
        (Fin.addCases (m := 5) (n := 1) ![mSucc hz n, w, u, C.act, L] ![m]) ↔
      (mMem m (mSucc hz n) → ∃ v, mMem (mOPair hz m v) w ∧
        ∃ t, mMem t L ∧ mMem (mOPair hz (mOPair hz v u) t) C.act) := fun m => by
    simp [ψ, realize_fMemRel hz, realize_fMemBin hz, addCases_at]
  have hfin := (hψ n).mp (mOmega_ind hz ψ _
    ((hψ _).mpr fun _ =>
      ⟨C.zG, hw_0, u, huL, by simpa only [C.act_zero huT] using C.act_rel C.zG_mem huT⟩)
    (fun m _ ihm => (hψ _).mpr fun hsm => by
      have hmn : mMem m n := mSucc_mem_mSucc_imp hz hno hsm
      have hms : mMem m (mSucc hz n) := (mem_mSucc hz n m).mpr (Or.inl hmn)
      rcases (hψ m).mp ihm hms with ⟨vm, hvmw, tm, htmL, htma⟩
      rcases hw_fn m hms with ⟨vm', hvmG, _, _, hvmu⟩
      cases hvmu vm hvmw
      rcases hw_fn (mSucc hz m) hsm with ⟨vs, hvsG, hvsw, hvsH, _⟩
      cases C.act_eq hvmG huT htma
      rcases hw_st m vm vs hmn hvmw hvsw with ⟨j, hjγ, hvs_eq | hvm_eq⟩
      · have hjG : mMem (C.gDel j) C.G := C.pos_sub (C.del_pos (hγ_sub j hjγ))
        refine ⟨vs, hvsw, C.gAct vs u, ?_, C.act_rel hvsG huT⟩
        rw [hvs_eq, C.act_add hjG hvmG huT]; exact hLplus j _ hjγ htmL
      · have hjθ : mMem j C.θ := hγ_sub j hjγ
        have htsS : mMem (C.gAct vs u) S := hcos.2.2.1 u vs huS (hγβ_H ⟨hvsG, hvsH⟩)
        refine ⟨vs, hvsw, C.gAct vs u, hLdown _ _ htsS htmL ?_, C.act_rel hvsG huT⟩
        rw [hvm_eq, C.act_add (C.pos_sub (C.del_pos hjθ)) hvsG huT]
        exact C.act_le (C.del_pos hjθ) (hcos.1 _ htsS)) hn)
    ((mem_mSucc hz n n).mpr (Or.inr rfl))
  rcases hfin with ⟨vn, hvnw, tn, htnL, htna⟩
  rcases hw_fn n ((mem_mSucc hz n n).mpr (Or.inr rfl)) with ⟨_, _, _, _, hvnu⟩
  have hve : vn = g := (hvnu vn hvnw).trans (hvnu g hw_n).symm
  subst hve; rwa [← C.act_eq hgγ.1 huT htna]

private def TorsorCtx.shrinkRel {M : Type} [LSet.Structure M] {hz : M ⊨ ZFC}
    (C : TorsorCtx hz) {k : ℕ} (φ_iso : LSet.BoundedFormula Empty (k + 3))
    (ps : Fin k → M) (β S γ S' : M) : Prop :=
  (fShrink k φ_iso).Realize Empty.elim
    (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, β, S, γ, S'])

private lemma TorsorCtx.shiftBy_iff {M : Type} [LSet.Structure M] {hz : M ⊨ ZFC}
    (C : TorsorCtx hz) (k : ℕ) (ps : Fin k → M) {γ t : M} (t' : M)
    (hγ : mMem γ C.θ) (ht : mMem t C.T) :
    (fShiftBy k).Realize Empty.elim
      (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, γ, t, t']) ↔
      t' = C.gAct (C.gDel γ) t := by
  simp only [fShiftBy, realize_exN_succ, realize_exN_zero, BoundedFormula.realize_ex]
  refine ⟨fun ⟨g, hg⟩ => ?_, fun h => ⟨C.gDel γ, ?_⟩⟩
  · rw [snoc_addCases] at hg; rw [BoundedFormula.realize_inf] at hg
    have hgd : mMem (mOPair hz γ g) C.delta := by simpa [realize_fMemRel hz] using hg.1
    have hga : mMem (mOPair hz (mOPair hz g t) t') C.act := by
      simpa [realize_fMemBin hz] using hg.2
    rw [C.del_eq hγ hgd] at hga
    exact C.act_eq (C.pos_sub (C.del_pos hγ)) ht hga
  · subst h; rw [snoc_addCases, BoundedFormula.realize_inf]
    exact ⟨by simpa [realize_fMemRel hz] using C.del_rel hγ,
      by simpa [realize_fMemBin hz] using C.act_rel (C.pos_sub (C.del_pos hγ)) ht⟩

private lemma TorsorCtx.shrink_uniq {M : Type} [LSet.Structure M] {hz : M ⊨ ZFC}
    (C : TorsorCtx hz) {k : ℕ} (φ_iso : LSet.BoundedFormula Empty (k + 3)) (ps : Fin k → M)
    {β S γ₁ S₁ γ₂ S₂ : M} (hβo : mIsOrd β)
    (h₁ : C.shrinkRel φ_iso ps β S γ₁ S₁) (h₂ : C.shrinkRel φ_iso ps β S γ₂ S₂) :
    γ₁ = γ₂ ∧ S₁ = S₂ ∧ mIsOrd γ₁ := by
  rcases BoundedFormula.realize_inf.mp h₁ with ⟨_, hc₁⟩
  rcases BoundedFormula.realize_inf.mp h₂ with ⟨_, hc₂⟩
  have hsc : ∀ c d : M,
      (ap (fSingCase k φ_iso) ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 7]).Realize Empty.elim
        (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, β, S, c, d]) ↔
      (fSingCase k φ_iso).Realize Empty.elim
        (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, S]) := fun c d =>
    ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
      rcases m with _ | _ | _ | _ | _ | _ | _ | _ <;>
        [simp; simp; simp; simp; simp; simp; simp; omega]
  have hlb : ∀ c d : M,
      (ap (fLeastBad k φ_iso) ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 6, lv 7, lv 8]).Realize
        Empty.elim (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, β, S, c, d]) →
      mMem c β ∧ (fBad k φ_iso).Realize Empty.elim
          (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, β, S, c]) ∧
        ∀ η, mMem η c → ¬ (fBad k φ_iso).Realize Empty.elim
          (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, β, S, η]) := fun c d h => by
    rw [ap_eval _ _ ps _ ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, β, S, c] (fun ⟨m, hm⟩ => by
      rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        [simp; simp; simp; simp; simp; simp; simp; simp; simp; omega])] at h
    rcases BoundedFormula.realize_inf.mp h with ⟨hb, hn⟩
    rw [ap_eval _ _ ps _ ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, β, S, c] (fun ⟨m, hm⟩ => by
      rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        [simp; simp; simp; simp; simp; simp; simp; simp; simp; omega])] at hb
    refine ⟨by simpa using (BoundedFormula.realize_inf.mp hb).1, hb, fun η hη hbη => ?_⟩
    have h1 := hn η; rw [snoc_addCases] at h1
    exact h1 (by simpa  using hη)
      ((ap_eval _ _ ps _ _ (fun ⟨m, hm⟩ => by
        rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          [simp ; simp ; simp ; simp ; simp ;
           simp ; simp ; simp ; simp ; omega])).mpr hbη)
  rcases BoundedFormula.realize_sup.mp hc₁ with ha₁ | hb₁ <;>
  rcases BoundedFormula.realize_sup.mp hc₂ with ha₂ | hb₂
  · simp only [BoundedFormula.realize_inf] at ha₁ ha₂
    have hg₁ : γ₁ = mZero hz := by simpa [realize_fIsZero hz] using ha₁.1.2
    have hg₂ : γ₂ = mZero hz := by simpa [realize_fIsZero hz] using ha₂.1.2
    subst hg₁; subst hg₂
    refine ⟨rfl, mExt hz fun t => ?_, mOrd_zero hz⟩
    have ht₁ := ha₁.2 t; have ht₂ := ha₂.2 t
    rw [snoc_addCases, BoundedFormula.realize_iff,
      ap_eval _ _ ps _ ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, S, t] (fun ⟨m, hm⟩ => by
        rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          [simp ; simp ; simp ; simp ; simp ;
           simp ; simp ; simp ; omega])] at ht₁ ht₂
    exact ((by simpa  using ht₁ : mMem t S₁ ↔ _)).trans
      ((by simpa  using ht₂ : mMem t S₂ ↔ _)).symm
  · simp only [BoundedFormula.realize_inf, BoundedFormula.realize_not] at ha₁ hb₂
    exact False.elim (hb₂.1.1 ((hsc _ _).mpr ((hsc _ _).mp ha₁.1.1)))
  · simp only [BoundedFormula.realize_inf, BoundedFormula.realize_not] at hb₁ ha₂
    exact False.elim (hb₁.1.1 ((hsc _ _).mpr ((hsc _ _).mp ha₂.1.1)))
  · simp only [BoundedFormula.realize_inf] at hb₁ hb₂
    rcases hlb γ₁ S₁ hb₁.1.2 with ⟨hγ₁β, hbd₁, hn₁⟩
    rcases hlb γ₂ S₂ hb₂.1.2 with ⟨hγ₂β, hbd₂, hn₂⟩
    have hγe : γ₁ = γ₂ := by
      rcases mOrd_trichotomy hz (mOrd_elem hβo hγ₁β) (mOrd_elem hβo hγ₂β) with hlt | he | hgt
      · exact False.elim (hn₂ γ₁ hlt hbd₁)
      · exact he
      · exact False.elim (hn₁ γ₂ hgt hbd₂)
    subst hγe
    refine ⟨rfl, mExt hz fun t => ?_, mOrd_elem hβo hγ₁β⟩
    have ht₁ := hb₁.2 t; have ht₂ := hb₂.2 t
    rw [snoc_addCases, BoundedFormula.realize_iff] at ht₁ ht₂
    have hrhs : ∀ d : M,
        (ap (fInL k φ_iso) ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 7, lv 10] ⊓
          exN 1 (ap (fShiftBy k) ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 8, lv 10, lv 11] ⊓
            ∼(ap (fInL k φ_iso) ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 7, lv 11]))).Realize
          Empty.elim (Fin.addCases ps
            (Fin.snoc ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, β, S, γ₁, d] t)) ↔
        (fInL k φ_iso).Realize Empty.elim
            (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, S, t]) ∧
          ∃ t', (fShiftBy k).Realize Empty.elim
              (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, γ₁, t, t']) ∧
            ¬ (fInL k φ_iso).Realize Empty.elim
              (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, S, t']) := fun d => by
      simp only [BoundedFormula.realize_inf, realize_exN_succ, realize_exN_zero,
        BoundedFormula.realize_ex, BoundedFormula.realize_not]
      refine and_congr (ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            [simp ; simp ; simp ; simp ; simp ;
             simp ; simp ; simp ; omega])
        (exists_congr fun t' => ?_)
      rw [snoc_addCases]; change ((ap _ _).Realize _ _ ∧ ¬ (ap _ _).Realize _ _) ↔ _
      exact and_congr (ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            [simp ; simp ; simp ; simp ; simp ;
             simp ; simp ; simp ; simp ; omega])
        (not_congr (ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            [simp ; simp ; simp ; simp ; simp ;
             simp ; simp ; simp ; omega]))
    rw [hrhs S₁] at ht₁; rw [hrhs S₂] at ht₂
    exact ((by simpa  using ht₁ : mMem t S₁ ↔ _)).trans
      ((by simpa  using ht₂ : mMem t S₂ ↔ _)).symm

/-- Deterministic coset-shrinking step: every `H_β`-coset `S ⊆ T` with `0 ≠ β ∈ succ(θ)` shrinks
via `fShrink` to a unique `H_γ`-coset `S' ⊆ S` with `γ ∈ β`. -/
private lemma TorsorCtx.shrink_step {M : Type} [LSet.Structure M] {hz : M ⊨ ZFC}
    (C : TorsorCtx hz) {k : ℕ} (φ_iso : LSet.BoundedFormula Empty (k + 3)) (ps : Fin k → M)
    (E : SurrealEmb hz φ_iso ps C.T C.R C.ℓ)
    {β S : M} (hβ : mMem β (mSucc hz C.θ)) (hβnz : β ≠ mZero hz) (hcos : C.isCoset β S) :
    ∃ γ S', mMem γ β ∧ C.isCoset γ S' ∧ C.shrinkRel φ_iso ps β S γ S' := by
  rcases linOrdPair_props hz C.lo with ⟨hR_refl, hR_anti, hR_trans, _⟩
  have hβo : mIsOrd β := mOrd_elem (mOrd_succ hz C.ordθ) hβ
  have h0β : mMem (mZero hz) β := by
    rcases mOrd_trichotomy hz (mOrd_zero hz) hβo with h | e | h
    · exact h
    · exact False.elim (hβnz e.symm)
    · exact False.elim (mZero_spec hz _ h)
  have hβ_sub : ∀ j, mMem j β → mMem j C.θ := fun j hj =>
    ((mem_mSucc hz C.θ β).mp hβ).elim (fun h => C.ordθ.1 β h j hj) (fun e => e ▸ hj)
  have hemb_inj : ∀ {x₁ x₂}, mMem x₁ C.T → mMem x₂ C.T → E.emb x₁ = E.emb x₂ → x₁ = x₂ :=
    fun hx₁ hx₂ he => hR_anti _ _ hx₁ hx₂
      ((E.ord hx₁ hx₂).mpr (BoundedFormula.realize_sup.mpr (Or.inl (by simpa using he))))
      ((E.ord hx₂ hx₁).mpr (BoundedFormula.realize_sup.mpr (Or.inl (by simpa using he.symm))))
  let bday : (x : M) → mMem x C.T → M := fun x hx => sDom hz (E.isSur hx)
  -- Set of birthdays {bday u | u ∈ S} via Replacement
  let i3 : Fin ((k + 1) + 2 + 1) := Fin.last ((k + 1) + 2)
  let i2 : Fin ((k + 1) + 2 + 1) := (Fin.natAdd (k + 1) (1 : Fin 2)).castSucc
  let i1 : Fin ((k + 1) + 2 + 1) := (Fin.natAdd (k + 1) (0 : Fin 2)).castSucc
  let i0 : Fin ((k + 1) + 2 + 1) := ((Fin.natAdd k (0 : Fin 1)).castAdd 2).castSucc
  let ψ_bd : LSet.BoundedFormula Empty ((k + 1) + 2) :=
    ∃' (reindex (Fin.addCases (fun j : Fin k => (((j.castAdd 1).castAdd 2).castSucc)) ![i0, i1, i3])
        φ_iso ⊓ call fHasDom ![i3, i2])
  have hψ_bd : ∀ (u d : M) (huS : mMem u S),
      (ψ_bd.Realize Empty.elim
        (Fin.addCases (m := k + 1) (n := 2) (Fin.addCases ps ![C.ℓ]) ![u, d]) ↔
        d = bday u (hcos.1 u huS)) := fun u d huS => by
    have huT : mMem u C.T := hcos.1 u huS
    simp only [ψ_bd, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex,
      realize_call, vec2_comp]
    have harg : ∀ s : M,
        ((Fin.snoc (Fin.addCases (m := k + 1) (n := 2) (Fin.addCases ps ![C.ℓ]) ![u, d]) s :
          Fin ((k + 1) + 2 + 1) → M) ∘
          Fin.addCases (fun j : Fin k => ((j.castAdd 1).castAdd 2).castSucc) ![i0, i1, i3]) =
        Fin.addCases ps ![C.ℓ, u, s] := fun s => by
      ext idx; refine Fin.addCases (fun j => by
          simp only [Function.comp_apply, Fin.addCases_left, Fin.snoc_castSucc])
        (fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _
          · have h : (Fin.snoc (Fin.addCases (m := k + 1) (n := 2)
                (Fin.addCases ps ![C.ℓ]) ![u, d]) s : Fin ((k + 1) + 2 + 1) → M) i0 = C.ℓ := by
              simp only [i0, Fin.snoc_castSucc, Fin.addCases_left, Fin.addCases_right]; rfl
            simp only [Function.comp_apply, Fin.addCases_right]; exact h
          · have h : (Fin.snoc (Fin.addCases (m := k + 1) (n := 2)
                (Fin.addCases ps ![C.ℓ]) ![u, d]) s : Fin ((k + 1) + 2 + 1) → M) i1 = u := by
              simp only [i1, Fin.snoc_castSucc, Fin.addCases_right]; rfl
            simp only [Function.comp_apply, Fin.addCases_right]; exact h
          · have h : (Fin.snoc (Fin.addCases (m := k + 1) (n := 2)
                (Fin.addCases ps ![C.ℓ]) ![u, d]) s : Fin ((k + 1) + 2 + 1) → M) i3 = s := by
              simp only [i3, Fin.snoc_last]
            simp only [Function.comp_apply, Fin.addCases_right]; exact h
          · omega) idx
    have hdom : ∀ s : M,
        ![(Fin.snoc (Fin.addCases (m := k + 1) (n := 2) (Fin.addCases ps ![C.ℓ]) ![u, d]) s :
            Fin ((k + 1) + 2 + 1) → M) i3,
          (Fin.snoc (Fin.addCases (m := k + 1) (n := 2) (Fin.addCases ps ![C.ℓ]) ![u, d]) s :
            Fin ((k + 1) + 2 + 1) → M) i2] = ![s, d] := fun s => by
      ext ⟨m, hm⟩; rcases m with _ | _ | _
      · change (Fin.snoc _ s : Fin ((k + 1) + 2 + 1) → M) i3 = s; simp only [i3, Fin.snoc_last]
      · change (Fin.snoc _ s : Fin ((k + 1) + 2 + 1) → M) i2 = d
        simp only [i2, Fin.snoc_castSucc, Fin.addCases_right]; rfl
      · omega
    refine ⟨fun ⟨s, h1, h2⟩ => ?_, fun hd => ⟨E.emb u, ?_, ?_⟩⟩
    · rw [harg s] at h1; rw [hdom s] at h2
      cases E.uniq huT h1
      exact (realize_fHasDom_iff hz (E.isSur huT) d).mp h2
    · rw [harg]; exact E.iso huT
    · rw [hdom, hd]; exact (realize_fHasDom_iff hz (E.isSur huT) _).mpr rfl
  rcases mRepl hz ψ_bd (Fin.addCases ps ![C.ℓ]) S (fun u hu d₁ d₂ h₁ h₂ =>
    ((hψ_bd u d₁ hu).mp h₁).trans ((hψ_bd u d₂ hu).mp h₂).symm) with ⟨bset, hbset⟩
  rcases hcos.2.1 with ⟨t₀, ht₀S⟩
  rcases mOrd_least hz (fun d hd => by
      rcases (hbset d).mp hd with ⟨u, hu, hdu⟩
      exact ((hψ_bd u d hu).mp hdu) ▸ sDom_ord hz (E.isSur (hcos.1 u hu)))
    ⟨bday t₀ (hcos.1 t₀ ht₀S), (hbset _).mpr ⟨t₀, ht₀S, (hψ_bd t₀ _ ht₀S).mpr rfl⟩⟩
    with ⟨δ₀, hδ₀, hδ₀_min⟩
  rcases (hbset δ₀).mp hδ₀ with ⟨u_min, hu_minS, hδ₀_raw⟩
  have hδ₀_eq : δ₀ = bday u_min (hcos.1 u_min hu_minS) := (hψ_bd _ _ hu_minS).mp hδ₀_raw
  have hδ₀o : mIsOrd δ₀ := hδ₀_eq ▸ sDom_ord hz (E.isSur (hcos.1 u_min hu_minS))
  have hmin_iff : ∀ u, (fMinBday k φ_iso).Realize Empty.elim
      (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, S, u]) ↔
      ∃ hu : mMem u S, bday u (hcos.1 u hu) = δ₀ := fun u => by
    simp only [fMinBday, BoundedFormula.realize_inf, realize_memF, termIdx_bv, addCases_lv,
      realize_allN_succ, realize_allN_zero, BoundedFormula.realize_all,
      BoundedFormula.realize_imp]
    refine ⟨fun ⟨hu, hall⟩ => ?_, fun ⟨hu, heq⟩ => ⟨by simpa using hu, fun v => ?_⟩⟩
    · have huS : mMem u S := by simpa using hu
      refine ⟨huS, ?_⟩
      have h1 := hall u_min; rw [snoc_addCases] at h1
      have h2 := h1 (by simpa  using hu_minS)
      simp only [realize_exN_succ, realize_exN_zero, BoundedFormula.realize_ex] at h2
      rcases h2 with ⟨su, sv, du, dv, h4⟩
      iterate 4 rw [snoc_addCases] at h4
      simp only [BoundedFormula.realize_inf] at h4
      rcases h4 with ⟨⟨⟨⟨hiu, hiv⟩, hdu⟩, hdv⟩, hcmp⟩
      rw [ap_eval φ_iso ![lv 5, lv 7, lv 9] ps _ ![C.ℓ, u, su] (fun ⟨m, hm⟩ => by
        rcases m with _ | _ | _ | _ <;>
          [simp ; simp ; simp ; omega])] at hiu
      rw [ap_eval φ_iso ![lv 5, lv 8, lv 10] ps _ ![C.ℓ, u_min, sv] (fun ⟨m, hm⟩ => by
        rcases m with _ | _ | _ | _ <;>
          [simp ; simp ; simp ; omega])] at hiv
      cases E.uniq (hcos.1 u huS) hiu; cases E.uniq (hcos.1 u_min hu_minS) hiv
      have hdu' : du = bday u (hcos.1 u huS) :=
        (realize_fHasDom_iff hz (E.isSur (hcos.1 u huS)) du).mp (by simpa  using hdu)
      have hdv' : dv = δ₀ := ((realize_fHasDom_iff hz (E.isSur (hcos.1 u_min hu_minS)) dv).mp
        (by simpa  using hdv)).trans hδ₀_eq.symm
      subst hdu'; subst hdv'
      rcases BoundedFormula.realize_sup.mp hcmp with he | hlt
      · simpa  using he
      · rcases hδ₀_min _ ((hbset _).mpr ⟨u, huS, (hψ_bd u _ huS).mpr rfl⟩) with he | hgt
        · exact he.symm
        · exact False.elim (mMem_asymm hz (by simpa  using hlt) hgt)
    · rw [snoc_addCases]; intro hv
      have hvS : mMem v S := by simpa  using hv
      simp only [realize_exN_succ, realize_exN_zero, BoundedFormula.realize_ex]
      refine ⟨E.emb u, E.emb v, δ₀, bday v (hcos.1 v hvS), ?_⟩
      iterate 4 rw [snoc_addCases]
      simp only [BoundedFormula.realize_inf]
      refine ⟨⟨⟨⟨(ap_eval φ_iso ![lv 5, lv 7, lv 9] ps _ ![C.ℓ, u, E.emb u] (fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ <;>
            [simp ; simp ; simp ; omega])).mpr (E.iso (hcos.1 u hu)),
        (ap_eval φ_iso ![lv 5, lv 8, lv 10] ps _ ![C.ℓ, v, E.emb v] (fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ <;>
            [simp ; simp ; simp ; omega])).mpr (E.iso (hcos.1 v hvS))⟩,
        by simpa  using
          (realize_fHasDom_iff hz (E.isSur (hcos.1 u hu)) δ₀).mpr heq.symm⟩,
        by simpa  using
          (realize_fHasDom_iff hz (E.isSur (hcos.1 v hvS)) _).mpr rfl⟩,
        BoundedFormula.realize_sup.mpr <|
          (hδ₀_min _ ((hbset _).mpr ⟨v, hvS, (hψ_bd v _ hvS).mpr rfl⟩)).imp
            (fun e => by simpa  using e) (fun e => by simpa  using e)⟩
  by_cases hsing : (fSingCase k φ_iso).Realize Empty.elim
      (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, S])
  · -- Singleton case: γ = 0, S' = {u_min}
    have hu_eq : ∀ u, (fMinBday k φ_iso).Realize Empty.elim
        (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, S, u]) ↔ u = u_min := fun u => by
      refine ⟨fun hu => ?_, fun h => h ▸ (hmin_iff u_min).mpr ⟨hu_minS, hδ₀_eq.symm⟩⟩
      have h1 := hsing u u_min; rw [snoc_addCases, snoc_addCases] at h1
      simpa  using h1
        ((ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            [simp ; simp ; simp ; simp ; simp ;
             simp ; simp ; simp ; omega]).mpr hu)
        ((ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            [simp ; simp ; simp ; simp ; simp ;
             simp ; simp ; simp ; omega]).mpr
          ((hmin_iff u_min).mpr ⟨hu_minS, hδ₀_eq.symm⟩))
    let S' := mUPair hz u_min u_min
    have huT : mMem u_min C.T := hcos.1 u_min hu_minS
    refine ⟨mZero hz, S', h0β,
      ⟨fun t ht => ((mem_mUPair hz _ _ t).mp ht).elim (· ▸ huT) (· ▸ huT),
       ⟨u_min, by simp [S']⟩,
       fun t g ht ⟨_, hg⟩ => by
        have hgz : g = C.zG := hg.elim id fun ⟨m, hm, _⟩ => False.elim (mZero_spec hz m hm)
        rcases (mem_mUPair hz _ _ t).mp ht with rfl | rfl <;> simp [S', hgz, C.act_zero huT],
       fun t₁ t₂ ht₁ ht₂ => by
        rcases (mem_mUPair hz _ _ t₁).mp ht₁ with rfl | rfl <;>
        rcases (mem_mUPair hz _ _ t₂).mp ht₂ with rfl | rfl <;>
          exact ⟨C.zG, ⟨C.zG_mem, Or.inl rfl⟩, C.act_zero huT⟩⟩,
      BoundedFormula.realize_inf.mpr ⟨by simpa [realize_fIsZero hz] using hβnz,
        BoundedFormula.realize_sup.mpr <| Or.inl <| BoundedFormula.realize_inf.mpr
          ⟨BoundedFormula.realize_inf.mpr
            ⟨(ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
              rcases m with _ | _ | _ | _ | _ | _ | _ | _ <;>
                [simp; simp; simp; simp; simp; simp; simp; omega]).mpr hsing,
             by simp [realize_fIsZero hz]⟩,
           fun t => by
            rw [snoc_addCases, BoundedFormula.realize_iff,
              ap_eval _ _ ps _ ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, S, t] (fun ⟨m, hm⟩ => by
                rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
                  [simp ; simp ; simp ; simp ; simp ;
                   simp ; simp ; simp ; omega]), hu_eq]
            simp [S']⟩⟩⟩
  · -- Non-singleton case: least disagreement ξ₀, cut L, least bad γ ∈ β, border S'
    have hdis_iff : ∀ ξ, (fDisagree k φ_iso).Realize Empty.elim
        (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, S, ξ]) ↔
        ∃ (u₀ u₁ : M) (h₀ : mMem u₀ S) (h₁ : mMem u₁ S),
          bday u₀ (hcos.1 u₀ h₀) = δ₀ ∧ bday u₁ (hcos.1 u₁ h₁) = δ₀ ∧
          mMem (mOPair hz ξ (mZero hz)) (E.emb u₀) ∧ mMem (mOPair hz ξ (mOne hz)) (E.emb u₁) := by
      intro ξ
      simp only [fDisagree, realize_exN_succ, realize_exN_zero, BoundedFormula.realize_ex]
      constructor
      · rintro ⟨u₀, u₁, s₀, s₁, z₀, z₁, hh⟩
        iterate 6 rw [snoc_addCases] at hh
        simp only [BoundedFormula.realize_inf] at hh
        rcases hh with ⟨⟨⟨⟨⟨⟨⟨hm₀, hm₁⟩, hi₀⟩, hi₁⟩, hz₀⟩, hz₁⟩, hr₀⟩, hr₁⟩
        rcases (hmin_iff u₀).mp ((ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            [simp ; simp ; simp ; simp ; simp ;
             simp ; simp ; simp ; omega]).mp hm₀) with ⟨hu₀, hd₀⟩
        rcases (hmin_iff u₁).mp ((ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            [simp ; simp ; simp ; simp ; simp ;
             simp ; simp ; simp ; omega]).mp hm₁) with ⟨hu₁, hd₁⟩
        rw [ap_eval φ_iso ![lv 5, lv 8, lv 10] ps _ ![C.ℓ, u₀, s₀] (fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ <;>
            [simp ; simp ; simp ; omega])] at hi₀
        rw [ap_eval φ_iso ![lv 5, lv 9, lv 11] ps _ ![C.ℓ, u₁, s₁] (fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ <;>
            [simp ; simp ; simp ; omega])] at hi₁
        cases E.uniq (hcos.1 u₀ hu₀) hi₀; cases E.uniq (hcos.1 u₁ hu₁) hi₁
        have hz₀' : z₀ = mZero hz := by simpa [realize_fIsZero hz] using hz₀
        have hz₁' : z₁ = mOne hz := by simpa [realize_fIsOne hz] using hz₁
        subst hz₀'; subst hz₁'
        exact ⟨u₀, u₁, hu₀, hu₁, hd₀, hd₁,
          by simpa [realize_fMemRel hz] using hr₀,
          by simpa [realize_fMemRel hz] using hr₁⟩
      · rintro ⟨u₀, u₁, hu₀, hu₁, hd₀, hd₁, hr₀, hr₁⟩
        refine ⟨u₀, u₁, E.emb u₀, E.emb u₁, mZero hz, mOne hz, ?_⟩
        iterate 6 rw [snoc_addCases]
        simp only [BoundedFormula.realize_inf]
        exact ⟨⟨⟨⟨⟨⟨⟨(ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
            rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
              [simp ; simp ; simp ; simp ; simp ;
               simp ; simp ; simp ; omega]).mpr
              ((hmin_iff u₀).mpr ⟨hu₀, hd₀⟩),
          (ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
            rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
              [simp ; simp ; simp ; simp ; simp ;
               simp ; simp ; simp ; omega]).mpr
              ((hmin_iff u₁).mpr ⟨hu₁, hd₁⟩)⟩,
          (ap_eval φ_iso ![lv 5, lv 8, lv 10] ps _ ![C.ℓ, u₀, E.emb u₀] fun ⟨m, hm⟩ => by
            rcases m with _ | _ | _ | _ <;>
              [simp ; simp ; simp ; omega]).mpr (E.iso (hcos.1 u₀ hu₀))⟩,
          (ap_eval φ_iso ![lv 5, lv 9, lv 11] ps _ ![C.ℓ, u₁, E.emb u₁] fun ⟨m, hm⟩ => by
            rcases m with _ | _ | _ | _ <;>
              [simp ; simp ; simp ; omega]).mpr (E.iso (hcos.1 u₁ hu₁))⟩,
          by simp [realize_fIsZero hz]⟩,
          by simp [realize_fIsOne hz]⟩,
          by simpa [realize_fMemRel hz] using hr₀⟩,
          by simpa [realize_fMemRel hz] using hr₁⟩
    rcases mSep hz (k := k + 7) (fDisagree k φ_iso)
      (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, S]) δ₀ with ⟨dset, hdset⟩
    have hdset_m : ∀ ξ, mMem ξ dset ↔ mMem ξ δ₀ ∧
        (fDisagree k φ_iso).Realize Empty.elim
          (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, S, ξ]) := fun ξ => by
      rw [hdset, addCases_append1]
      have hsn : (Fin.snoc ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, S] ξ : Fin 8 → M) =
          ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, S, ξ] := by
        ext ⟨m, hm⟩; rcases m with _ | _ | _ | _ | _ | _ | _ | _ <;> simp
      rw [hsn]
    have hdset_ne : ∃ ξ, mMem ξ dset := by
      by_contra hno; apply hsing; intro v₁ v₂; rw [snoc_addCases, snoc_addCases]; intro h₁ h₂
      rcases (hmin_iff v₁).mp ((ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
        rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          [simp ; simp ; simp ; simp ; simp ;
           simp ; simp ; simp ; omega]).mp h₁) with ⟨hv₁, hd₁⟩
      rcases (hmin_iff v₂).mp ((ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
        rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          [simp ; simp ; simp ; simp ; simp ;
           simp ; simp ; simp ; omega]).mp h₂) with ⟨hv₂, hd₂⟩
      have hsp₁ := (surreal_props hz (E.isSur (hcos.1 v₁ hv₁))).choose_spec
      have hsp₂ := (surreal_props hz (E.isSur (hcos.1 v₂ hv₂))).choose_spec
      have hag : ∀ ξ, mMem ξ δ₀ → ∀ b,
          mMem (mOPair hz ξ b) (E.emb v₁) ↔ mMem (mOPair hz ξ b) (E.emb v₂) := fun ξ hξ => by
        rcases hsp₁.2.2 ξ (by
          rwa [show (surreal_props hz (E.isSur (hcos.1 v₁ hv₁))).choose =
            bday v₁ (hcos.1 v₁ hv₁) from rfl, hd₁]) with ⟨b₁, hb₁, hm₁, hu₁⟩
        rcases hsp₂.2.2 ξ (by
          rwa [show (surreal_props hz (E.isSur (hcos.1 v₂ hv₂))).choose =
            bday v₂ (hcos.1 v₂ hv₂) from rfl, hd₂]) with ⟨b₂, hb₂, hm₂, hu₂⟩
        have hbe : b₁ = b₂ := by
          rcases hb₁ with rfl | rfl <;> rcases hb₂ with rfl | rfl
          · rfl
          · exact False.elim (hno ⟨ξ, (hdset_m ξ).mpr
              ⟨hξ, (hdis_iff ξ).mpr ⟨v₁, v₂, hv₁, hv₂, hd₁, hd₂, hm₁, hm₂⟩⟩⟩)
          · exact False.elim (hno ⟨ξ, (hdset_m ξ).mpr
              ⟨hξ, (hdis_iff ξ).mpr ⟨v₂, v₁, hv₂, hv₁, hd₂, hd₁, hm₂, hm₁⟩⟩⟩)
          · rfl
        subst hbe; exact fun b => ⟨fun h => (hu₁ b h) ▸ hm₂, fun h => (hu₂ b h) ▸ hm₁⟩
      have hse : E.emb v₁ = E.emb v₂ := mExt hz fun p =>
        ⟨fun hp => let ⟨ξ, b, hξ, _, he⟩ := hsp₁.2.1 p hp; he ▸ (hag ξ (hd₁ ▸ hξ) b).mp (he ▸ hp),
         fun hp => let ⟨ξ, b, hξ, _, he⟩ := hsp₂.2.1 p hp; he ▸ (hag ξ (hd₂ ▸ hξ) b).mpr (he ▸ hp)⟩
      simpa  using hemb_inj (hcos.1 v₁ hv₁) (hcos.1 v₂ hv₂) hse
    rcases mOrd_least hz (fun ξ hξ => mOrd_elem hδ₀o ((hdset_m ξ).mp hξ).1) hdset_ne
      with ⟨ξ₀, hξ₀, hξ₀_min⟩
    rcases (hdset_m ξ₀).mp hξ₀ with ⟨hξ₀_δ, hξ₀_dis⟩
    have hldis_iff : ∀ ξ, (fLeastDis k φ_iso).Realize Empty.elim
        (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, S, ξ]) ↔ ξ = ξ₀ := fun ξ => by
      simp only [fLeastDis, BoundedFormula.realize_inf]
      refine ⟨fun ⟨hd, hmn⟩ => ?_, fun h => ?_⟩
      · rw [ap_eval _ _ ps _ ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, S, ξ] (fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            [simp; simp; simp; simp; simp; simp; simp; simp; omega])] at hd
        have hξδ : mMem ξ δ₀ := by
          rcases (hdis_iff ξ).mp hd with ⟨u₀, _, hu₀, _, hd₀, _, hr₀, _⟩
          rcases (surreal_props hz (E.isSur (hcos.1 u₀ hu₀))).choose_spec.2.1 _ hr₀ with
            ⟨_, _, hξ', _, he⟩
          exact hd₀ ▸ ((mOPair_inj hz he).1 ▸ hξ')
        rcases hξ₀_min ξ ((hdset_m ξ).mpr ⟨hξδ, hd⟩) with he | hlt
        · exact he.symm
        · exfalso; have h1 := hmn ξ₀; rw [snoc_addCases] at h1
          exact h1 (by simpa  using hlt)
            ((ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
              rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
                [simp ; simp ; simp ; simp ; simp ;
                 simp ; simp ; simp ; omega]).mpr hξ₀_dis)
      · subst h
        refine ⟨(ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
            rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
              [simp; simp; simp; simp; simp; simp; simp; simp; omega]).mpr hξ₀_dis, fun ζ => ?_⟩
        rw [snoc_addCases]; intro hζ hdζ
        have hζ' : mMem ζ ξ := by simpa using hζ
        rw [ap_eval _ _ ps _ ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, S, ζ] (fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            [simp; simp; simp; simp; simp; simp; simp; simp; omega])] at hdζ
        rcases hξ₀_min ζ ((hdset_m ζ).mpr ⟨hδ₀o.1 ξ hξ₀_δ ζ hζ', hdζ⟩) with rfl | hlt
        · exact mOrd_irrefl hz hζ'
        · exact mMem_asymm hz hζ' hlt
    -- Cut L = {t ∈ S | fInL(S, t)}
    rcases mSep hz (k := k + 7) (fInL k φ_iso)
      (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, S]) S with ⟨L, hL⟩
    have hL_f : ∀ t, mMem t L ↔ (fInL k φ_iso).Realize Empty.elim
        (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, S, t]) := fun t => by
      rw [hL]
      rw [addCases_append1]
      have hsn : (Fin.snoc ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, S] t : Fin 8 → M) =
          ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, S, t] := by
        ext ⟨m, hm⟩; rcases m with _ | _ | _ | _ | _ | _ | _ | _ <;> simp
      rw [hsn]
      exact ⟨fun h => h.2, fun h => ⟨by simpa using (BoundedFormula.realize_inf.mp h).1, h⟩⟩
    have hL_iff : ∀ t, mMem t L ↔ mMem t S ∧
        ∃ (u : M) (hu : mMem u S), bday u (hcos.1 u hu) = δ₀ ∧
          mMem (mOPair hz ξ₀ (mZero hz)) (E.emb u) ∧ mMem (mOPair hz t u) C.R := fun t => by
      rw [hL_f]
      simp only [fInL, BoundedFormula.realize_inf, realize_memF, termIdx_bv, addCases_lv,
        realize_exN_succ, realize_exN_zero, BoundedFormula.realize_ex]
      constructor
      · rintro ⟨htS, ξ, u, su, z₀, h4⟩
        iterate 4 rw [snoc_addCases] at h4
        rcases h4 with ⟨⟨⟨⟨⟨hξ, hu⟩, hsu⟩, hz₀⟩, hr₀⟩, htu⟩
        have hξe : ξ = ξ₀ := (hldis_iff ξ).mp ((ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            [simp ; simp ; simp ; simp ; simp ;
             simp ; simp ; simp ; omega]).mp hξ)
        rcases (hmin_iff u).mp ((ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            [simp ; simp ; simp ; simp ; simp ;
             simp ; simp ; simp ; omega]).mp hu) with ⟨huS, hdu⟩
        rw [ap_eval φ_iso ![lv 5, lv 9, lv 10] ps _ ![C.ℓ, u, su] (fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ <;>
            [simp ; simp ; simp ; omega])] at hsu
        cases E.uniq (hcos.1 u huS) hsu
        have hz₀' : z₀ = mZero hz := by simpa [realize_fIsZero hz] using hz₀
        subst hξe; subst hz₀'
        exact ⟨htS, u, huS, hdu, by simpa [realize_fMemRel hz] using hr₀,
          by simpa [realize_fMemRel hz] using htu⟩
      · rintro ⟨htS, u, huS, hdu, hr₀, htu⟩
        refine ⟨htS, ξ₀, u, E.emb u, mZero hz, ?_⟩
        iterate 4 rw [snoc_addCases]
        exact ⟨⟨⟨⟨⟨(ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
            rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
              [simp ; simp ; simp ; simp ; simp ;
               simp ; simp ; simp ; omega]).mpr ((hldis_iff ξ₀).mpr rfl),
          (ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
            rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
              [simp ; simp ; simp ; simp ; simp ;
               simp ; simp ; simp ; omega]).mpr
            ((hmin_iff u).mpr ⟨huS, hdu⟩)⟩,
          (ap_eval φ_iso ![lv 5, lv 9, lv 10] ps _ ![C.ℓ, u, E.emb u] fun ⟨m, hm⟩ => by
            rcases m with _ | _ | _ | _ <;>
              [simp ; simp ; simp ; omega]).mpr (E.iso (hcos.1 u huS))⟩,
          by simp [realize_fIsZero hz]⟩,
          by simpa [realize_fMemRel hz] using hr₀⟩,
          by simpa [realize_fMemRel hz] using htu⟩
    have hLS : ∀ t, mMem t L → mMem t S := fun t ht => ((hL_iff t).mp ht).1
    have hLdown : ∀ t₁ t₂, mMem t₁ S → mMem t₂ L → mMem (mOPair hz t₁ t₂) C.R → mMem t₁ L :=
      fun t₁ t₂ ht₁ ht₂ h12 => by
        rcases (hL_iff t₂).mp ht₂ with ⟨ht₂S, u, huS, hdu, hr₀, h2u⟩
        exact (hL_iff t₁).mpr ⟨ht₁, u, huS, hdu, hr₀,
          hR_trans _ _ _ (hcos.1 t₁ ht₁) (hcos.1 t₂ ht₂S) (hcos.1 u huS) h12 h2u⟩
    rcases (hdis_iff ξ₀).mp hξ₀_dis with ⟨u₀, u₁, hu₀S, hu₁S, hd₀, hd₁, hu₀_0, hu₁_1⟩
    have hu₀L : mMem u₀ L :=
      (hL_iff u₀).mpr ⟨hu₀S, u₀, hu₀S, hd₀, hu₀_0, hR_refl u₀ (hcos.1 u₀ hu₀S)⟩
    have hu₁_nL : ¬ mMem u₁ L := fun hu₁L => by
      rcases (hL_iff u₁).mp hu₁L with ⟨_, u, huS, hdu, hu_0, h1u⟩
      refine surrealLt_not_le hz (E.isSur (hcos.1 u huS)) (E.isSur (hcos.1 u₁ hu₁S))
        ((realize_fSurrealLt_iff hz _ _).mpr ⟨ξ₀, mOrd_elem hδ₀o hξ₀_δ, fun ζ hζ b => ?_,
          Or.inl ⟨hu_0, hu₁_1⟩⟩)
        ((E.ord (hcos.1 u₁ hu₁S) (hcos.1 u huS)).mp h1u)
      have hζδ : mMem ζ δ₀ := hδ₀o.1 ξ₀ hξ₀_δ ζ hζ
      rcases (surreal_props hz (E.isSur (hcos.1 u huS))).choose_spec.2.2 ζ (by
        rwa [show (surreal_props hz (E.isSur (hcos.1 u huS))).choose =
          bday u (hcos.1 u huS) from rfl, hdu])
        with ⟨ba, hba, hma, hua⟩
      rcases (surreal_props hz (E.isSur (hcos.1 u₁ hu₁S))).choose_spec.2.2 ζ (by
        rwa [show (surreal_props hz (E.isSur (hcos.1 u₁ hu₁S))).choose =
          bday u₁ (hcos.1 u₁ hu₁S) from rfl, hd₁])
        with ⟨bb, hbb, hmb, hub⟩
      have hnotd : ¬ mMem ζ dset := fun hd =>
        (hξ₀_min ζ hd).elim (fun e => mOrd_irrefl hz (e ▸ hζ)) (mMem_asymm hz hζ)
      have hbe : ba = bb := by
        rcases hba with rfl | rfl <;> rcases hbb with rfl | rfl
        · rfl
        · exact False.elim (hnotd ((hdset_m ζ).mpr
            ⟨hζδ, (hdis_iff ζ).mpr ⟨u, u₁, huS, hu₁S, hdu, hd₁, hma, hmb⟩⟩))
        · exact False.elim (hnotd ((hdset_m ζ).mpr
            ⟨hζδ, (hdis_iff ζ).mpr ⟨u₁, u, hu₁S, huS, hd₁, hdu, hmb, hma⟩⟩))
        · rfl
      subst hbe; exact ⟨fun h => (hua b h) ▸ hmb, fun h => (hub b h) ▸ hma⟩
    -- Bad indices below β and least bad γ ∈ β
    have hbad_iff : ∀ γ, (fBad k φ_iso).Realize Empty.elim
        (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, β, S, γ]) ↔
        mMem γ β ∧ ∃ t, mMem t L ∧ ¬ mMem (C.gAct (C.gDel γ) t) L := fun γ => by
      simp only [fBad, BoundedFormula.realize_inf, realize_memF, termIdx_bv, addCases_lv,
        realize_exN_succ, realize_exN_zero, BoundedFormula.realize_ex]
      refine and_congr_right fun hγβ =>
        ⟨fun ⟨t, t', hh⟩ => ?_, fun ⟨t, htL, hnt⟩ => ⟨t, C.gAct (C.gDel γ) t, ?_⟩⟩
      · rw [snoc_addCases, snoc_addCases] at hh
        rw [BoundedFormula.realize_not] at hh
        have htL : mMem t L := (hL_f t).mpr ((ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            [simp ; simp ; simp ; simp ; simp ;
             simp ; simp ; simp ; omega]).mp hh.1.1)
        have ht' : t' = C.gAct (C.gDel γ) t :=
          (C.shiftBy_iff k ps t' (hβ_sub γ hγβ) (hcos.1 t (hLS t htL))).mp
            ((ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
              rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
                [simp ; simp ; simp ; simp ; simp ;
                 simp ; simp ; simp ; simp ; omega]).mp hh.1.2)
        subst ht'
        exact ⟨t, htL, fun hm => hh.2 ((ap_eval _ _ ps _ _ fun ⟨m, hm'⟩ => by
          rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            [simp ; simp ; simp ; simp ; simp ;
             simp ; simp ; simp ; omega]).mpr ((hL_f _).mp hm))⟩
      · rw [snoc_addCases, snoc_addCases]
        simp only [BoundedFormula.realize_not]
        exact ⟨⟨(ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
            rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
              [simp ; simp ; simp ; simp ; simp ;
               simp ; simp ; simp ; omega]).mpr ((hL_f t).mp htL),
          (ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
            rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
              [simp ; simp ; simp ; simp ; simp ;
               simp ; simp ; simp ; simp ; omega]).mpr
            ((C.shiftBy_iff k ps _ (hβ_sub γ hγβ) (hcos.1 t (hLS t htL))).mpr rfl)⟩,
          fun hm => hnt ((hL_f _).mpr ((ap_eval _ _ ps _ _ fun ⟨m, hm'⟩ => by
            rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
              [simp ; simp ; simp ; simp ; simp ;
               simp ; simp ; simp ; omega]).mp hm))⟩
    rcases mSep hz (k := k + 8) (fBad k φ_iso)
      (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, β, S]) β with ⟨badS, hbadS⟩
    have hbadS_m : ∀ γ, mMem γ badS ↔
        mMem γ β ∧ ∃ t, mMem t L ∧ ¬ mMem (C.gAct (C.gDel γ) t) L := fun γ => by
      rw [hbadS]
      rw [addCases_append1]
      have hsn : (Fin.snoc ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, β, S] γ : Fin 9 → M) =
          ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, β, S, γ] := by
        ext ⟨m, hm⟩; rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp
      rw [hsn, hbad_iff]; exact and_self_left
    have hbadS_ne : ∃ γ, mMem γ badS := by
      by_contra hno
      rcases hcos.2.2.2 u₀ u₁ hu₀S hu₁S with ⟨g, hgβ, hgu⟩
      refine hu₁_nL (hgu ▸ C.word_inv hβ (Or.inr rfl) hcos hLS hLdown
        (fun j t hj ht => ?_) hu₀L hgβ)
      by_contra hnt; exact hno ⟨j, (hbadS_m j).mpr ⟨hj, t, ht, hnt⟩⟩
    rcases mOrd_least hz (fun γ hγ => mOrd_elem hβo ((hbadS_m γ).mp hγ).1) hbadS_ne
      with ⟨γ, hγb, hγ_min⟩
    rcases (hbadS_m γ).mp hγb with ⟨hγβ, t_w, htwL, htwN⟩
    have hγθ : mMem γ C.θ := hβ_sub γ hγβ
    have hγo : mIsOrd γ := mOrd_elem C.ordθ hγθ
    have hγs : mMem γ (mSucc hz C.θ) := (mem_mSucc hz C.θ γ).mpr (Or.inl hγθ)
    have hL_Hγ : ∀ {t g}, mMem t L → C.inH γ g → mMem (C.gAct g t) L :=
      C.word_inv hβ (Or.inl hγβ) hcos hLS hLdown fun j t hjγ htL => by
        by_contra hnt
        rcases hγ_min j ((hbadS_m j).mpr ⟨hβo.1 γ hγβ j hjγ, t, htL, hnt⟩) with rfl | hlt
        · exact mOrd_irrefl hz hjγ
        · exact mMem_asymm hz hjγ hlt
    -- Border S' = {t ∈ L | gAct (gDel γ) t ∉ L}
    rcases mSep hz (k := 4) (∼(∃' (call fMemBin ![0, 4, 5, 1] ⊓ memF &5 &2)))
      ![C.gDel γ, C.act, L, C.T] L with ⟨S', hS'⟩
    have hdjG : mMem (C.gDel γ) C.G := C.pos_sub (C.del_pos hγθ)
    have hS'_m : ∀ t, mMem t S' ↔ mMem t L ∧ ¬ mMem (C.gAct (C.gDel γ) t) L := fun t => by
      rw [hS']; refine and_congr_right fun htL => ?_
      have htT : mMem t C.T := hcos.1 t (hLS t htL)
      simp only [BoundedFormula.realize_not, BoundedFormula.realize_ex,
        BoundedFormula.realize_inf, realize_call, realize_memF, termIdx_bd, vec4_comp,
        realize_fMemBin hz]
      exact not_congr ⟨fun ⟨t', ha, hm⟩ => by
          have ha' : mMem (mOPair hz (mOPair hz (C.gDel γ) t) t') C.act :=
            by simpa [addCases_at] using ha
          rw [← C.act_eq hdjG htT ha']; simpa [addCases_at] using hm,
        fun hm => ⟨C.gAct (C.gDel γ) t,
          by simpa [addCases_at] using C.act_rel hdjG htT, by simpa [addCases_at] using hm⟩⟩
    have hpos_Hγ : ∀ {t₁ t₂ d}, mMem t₁ S' → mMem t₂ S' →
        mMem d C.posG → C.gAct d t₁ = t₂ → C.inH γ d := fun {t₁ t₂ d} ht₁ ht₂ hdp hdt => by
      rcases (hS'_m t₁).mp ht₁ with ⟨ht₁L, hnt₁⟩
      have ht₂L : mMem t₂ L := ((hS'_m t₂).mp ht₂).1
      have ht₁T : mMem t₁ C.T := hcos.1 t₁ (hLS t₁ ht₁L)
      have hdG : mMem d C.G := C.pos_sub hdp
      rcases C.sm_ex hdG (fun h => C.zG_npos (h ▸ hdp)) with ⟨md, hmdθ, hdsm⟩
      have hkill : γ = md ∨ mMem γ md → False := fun hge => by
        let h := C.gAdd d (C.gNeg (C.gDel γ))
        have hhG : mMem h C.G := C.add_mem hdG (C.neg_mem hdjG)
        have hhd : C.gAdd h (C.gDel γ) = d := by
          dsimp only [h]
          rw [C.add_assoc hdG (C.neg_mem hdjG) hdjG, C.neg_add hdjG,
            C.add_comm hdG C.zG_mem, C.add_zero hdG]
        rcases C.border hdp hγθ hmdθ hdsm hge hhG hhd with hde | hhp | ⟨_, mh, hmh, hhsm⟩
        · exact hnt₁ (by rw [← hde, hdt]; exact ht₂L)
        · have hshS : mMem (C.gAct (C.gDel γ) t₁) S :=
            hcos.2.2.1 t₁ _ (hLS t₁ ht₁L) ⟨hdjG, Or.inr ⟨γ, hγβ, C.del_sm hγθ⟩⟩
          have hact : C.gAct h (C.gAct (C.gDel γ) t₁) = t₂ := by
            rw [← C.act_add hhG hdjG ht₁T, hhd, hdt]
          exact hnt₁ (hLdown _ _ hshS ht₂L (hact ▸ C.act_le hhp (hcos.1 _ hshS)))
        · have hback : C.gAct (C.gNeg h) t₂ = C.gAct (C.gDel γ) t₁ := by
            rw [← hdt, ← hhd, C.act_add hhG hdjG ht₁T,
              ← C.act_add (C.neg_mem hhG) hhG (C.act_mem hdjG ht₁T),
              C.neg_add hhG, C.act_zero (C.act_mem hdjG ht₁T)]
          exact hnt₁ (hback ▸ hL_Hγ ht₂L (C.inH_neg hγs ⟨hhG, Or.inr ⟨mh, hmh, hhsm⟩⟩))
      rcases mOrd_trichotomy hz hγo (mOrd_elem C.ordθ hmdθ) with hgt | he | hlt
      · exact False.elim (hkill (Or.inr hgt))
      · exact False.elim (hkill (Or.inl he))
      · exact ⟨hdG, Or.inr ⟨md, hlt, hdsm⟩⟩
    have hcos' : C.isCoset γ S' :=
      ⟨fun t ht => hcos.1 t (hLS t ((hS'_m t).mp ht).1),
       ⟨t_w, (hS'_m t_w).mpr ⟨htwL, htwN⟩⟩,
       fun t g ht hg => by
        rcases (hS'_m t).mp ht with ⟨htL, hnt⟩
        have htT : mMem t C.T := hcos.1 t (hLS t htL)
        refine (hS'_m _).mpr ⟨hL_Hγ htL hg, fun hbad => hnt ?_⟩
        rw [← C.act_add hdjG hg.1 htT, C.add_comm hdjG hg.1, C.act_add hg.1 hdjG htT] at hbad
        have hb := hL_Hγ hbad (C.inH_neg hγs hg)
        rwa [← C.act_add (C.neg_mem hg.1) hg.1 (C.act_mem hdjG htT),
          C.neg_add hg.1, C.act_zero (C.act_mem hdjG htT)] at hb,
       fun t₁ t₂ ht₁ ht₂ => by
        have ht₁T : mMem t₁ C.T := hcos.1 t₁ (hLS t₁ ((hS'_m t₁).mp ht₁).1)
        have ht₂T : mMem t₂ C.T := hcos.1 t₂ (hLS t₂ ((hS'_m t₂).mp ht₂).1)
        rcases C.act_trans ht₁T ht₂T with ⟨d, hdG, hdt⟩
        rcases C.pos_tri hdG with rfl | hdp | hdnp
        · exact ⟨C.zG, ⟨C.zG_mem, Or.inl rfl⟩, hdt⟩
        · exact ⟨d, hpos_Hγ ht₁ ht₂ hdp hdt, hdt⟩
        · have hrev : C.gAct (C.gNeg d) t₂ = t₁ := by
            rw [← hdt, ← C.act_add (C.neg_mem hdG) hdG ht₁T, C.neg_add hdG, C.act_zero ht₁T]
          have hnn : C.gNeg (C.gNeg d) = d := by
            have hnG := C.neg_mem hdG; have hnnG := C.neg_mem hnG
            calc C.gNeg (C.gNeg d) = C.gAdd (C.gNeg (C.gNeg d)) C.zG :=
                  ((C.add_comm hnnG C.zG_mem).trans (C.add_zero hnnG)).symm
              _ = C.gAdd (C.gNeg (C.gNeg d)) (C.gAdd (C.gNeg d) d) := by rw [C.neg_add hdG]
              _ = C.gAdd (C.gAdd (C.gNeg (C.gNeg d)) (C.gNeg d)) d :=
                  (C.add_assoc hnnG hnG hdG).symm
              _ = d := by rw [C.neg_add hnG, C.add_zero hdG]
          exact ⟨d, hnn ▸ C.inH_neg hγs (hpos_Hγ ht₂ ht₁ hdnp hrev), hdt⟩⟩
    have hlb_γ : (fLeastBad k φ_iso).Realize Empty.elim
        (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, β, S, γ]) :=
      BoundedFormula.realize_inf.mpr
        ⟨(ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            [simp; simp; simp; simp; simp; simp; simp; simp; simp; omega]).mpr
          ((hbad_iff γ).mpr ⟨hγβ, t_w, htwL, htwN⟩),
         fun η => by
          rw [snoc_addCases]; intro hη hbη
          have hη' : mMem η γ := by simpa  using hη
          rw [ap_eval _ _ ps _ ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, β, S, η] (fun ⟨m, hm⟩ => by
            rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
              [simp ; simp ; simp ; simp ; simp ;
               simp ; simp ; simp ; simp ; omega])] at hbη
          rcases hγ_min η ((hbadS_m η).mpr ((hbad_iff η).mp hbη)) with rfl | hlt
          · exact mOrd_irrefl hz hη'
          · exact mMem_asymm hz hη' hlt⟩
    refine ⟨γ, S', hγβ, hcos', BoundedFormula.realize_inf.mpr
      ⟨by simpa [realize_fIsZero hz] using hβnz,
       BoundedFormula.realize_sup.mpr <| Or.inr <| BoundedFormula.realize_inf.mpr
        ⟨BoundedFormula.realize_inf.mpr
          ⟨fun hs => hsing ((ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
            rcases m with _ | _ | _ | _ | _ | _ | _ | _ <;>
              [simp; simp; simp; simp; simp; simp; simp; omega]).mp hs),
           (ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
            rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
              [simp; simp; simp; simp; simp; simp; simp; simp; simp; omega]).mpr hlb_γ⟩,
         fun t => ?_⟩⟩⟩
    rw [snoc_addCases, BoundedFormula.realize_iff]
    simp only [BoundedFormula.realize_inf, realize_memF, termIdx_bv, addCases_lv,
      realize_exN_succ, realize_exN_zero, BoundedFormula.realize_ex]
    have hlhs : mMem t S' ↔ mMem t L ∧ ¬ mMem (C.gAct (C.gDel γ) t) L := hS'_m t
    refine ((by simp : mMem t _ ↔ mMem t S').trans hlhs).trans
      ⟨fun ⟨htL, hnt⟩ => ⟨(ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            [simp ; simp ; simp ; simp ; simp ;
             simp ; simp ; simp ; omega]).mpr ((hL_f t).mp htL),
        C.gAct (C.gDel γ) t, ?_⟩,
       fun ⟨htL, t', hsh⟩ => ?_⟩
    · rw [snoc_addCases]
      exact ⟨(ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            [simp ; simp ; simp ; simp ; simp ;
             simp ; simp ; simp ; simp ; omega]).mpr
          ((C.shiftBy_iff k ps _ hγθ (hcos.1 t (hLS t htL))).mpr rfl),
        fun hm => hnt ((hL_f _).mpr ((ap_eval _ _ ps _ _ fun ⟨m, hm'⟩ => by
          rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            [simp ; simp ; simp ; simp ; simp ;
             simp ; simp ; simp ; omega]).mp hm))⟩
    · have htL' : mMem t L := (hL_f t).mpr ((ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
        rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          [simp ; simp ; simp ; simp ; simp ;
           simp ; simp ; simp ; omega]).mp htL)
      rw [snoc_addCases] at hsh
      have ht' : t' = C.gAct (C.gDel γ) t :=
        (C.shiftBy_iff k ps t' hγθ (hcos.1 t (hLS t htL'))).mp
          ((ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
            rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
              [simp ; simp ; simp ; simp ; simp ;
               simp ; simp ; simp ; simp ; omega]).mp hsh.1)
      subst ht'
      exact ⟨htL', fun hm => hsh.2 ((ap_eval _ _ ps _ _ fun ⟨m, hm'⟩ => by
        rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          [simp ; simp ; simp ; simp ; simp ;
           simp ; simp ; simp ; omega]).mpr ((hL_f _).mp hm))⟩

private def TorsorCtx.isChain {M : Type} [LSet.Structure M] {hz : M ⊨ ZFC}
    (C : TorsorCtx hz) {k : ℕ} (φ_iso : LSet.BoundedFormula Empty (k + 3)) (ps : Fin k → M)
    (β₀ S₀ n c Send : M) : Prop :=
  mMem n (mOmega hz) ∧
  (∀ j, mMem j (mSucc hz n) → ∃ v, mMem (mOPair hz j v) c ∧
    ∀ v', mMem (mOPair hz j v') c → v' = v) ∧
  mMem (mOPair hz (mZero hz) (mOPair hz β₀ S₀)) c ∧
  (∀ j, mMem j n → ∃ b₁ s₁ b₂ s₂,
    mMem (mOPair hz j (mOPair hz b₁ s₁)) c ∧
    mMem (mOPair hz (mSucc hz j) (mOPair hz b₂ s₂)) c ∧
    C.shrinkRel φ_iso ps b₁ s₁ b₂ s₂) ∧
  mMem (mOPair hz n (mOPair hz (mZero hz) Send)) c

private lemma TorsorCtx.select_iff {M : Type} [LSet.Structure M] {hz : M ⊨ ZFC}
    (C : TorsorCtx hz) {k : ℕ} (φ_iso : LSet.BoundedFormula Empty (k + 3)) (ps : Fin k → M)
    (y : M) :
    (fSelect k φ_iso).Realize Empty.elim
      (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, y]) ↔
      ∃ n c Send, C.isChain φ_iso ps C.θ C.T n c Send ∧ mMem y Send := by
  simp only [fSelect, realize_exN_succ, realize_exN_zero, BoundedFormula.realize_ex]
  constructor
  · rintro ⟨om, n, c, hh⟩
    iterate 3 rw [snoc_addCases] at hh
    simp only [BoundedFormula.realize_inf] at hh
    rcases hh with ⟨⟨⟨⟨⟨hom, hn⟩, hfn⟩, h0⟩, hst⟩, hend⟩
    have home : om = mOmega hz := by simpa [realize_fIsOmega hz] using hom
    subst home
    simp only [realize_exN_succ, realize_exN_zero, BoundedFormula.realize_ex] at h0 hend
    rcases hend with ⟨e, p, Send, he3⟩
    iterate 3 rw [snoc_addCases] at he3
    simp only [BoundedFormula.realize_inf] at he3
    have hee : e = mZero hz := by simpa [realize_fIsZero hz] using he3.1.1.1
    subst hee
    have hpe : p = mOPair hz (mZero hz) Send := by
      simpa [realize_fOPair hz] using he3.1.1.2
    subst hpe
    refine ⟨n, c, Send, ⟨by simpa  using hn, fun j hj => ?_, ?_, fun j hj => ?_,
      by simpa [realize_fMemRel hz] using he3.1.2⟩, by simpa  using he3.2⟩
    · have h1 := hfn j; rw [snoc_addCases] at h1
      rcases BoundedFormula.realize_ex.mp (h1 (BoundedFormula.realize_sup.mpr <|
        ((mem_mSucc hz n j).mp hj).imp (fun d => by simpa  using d)
          (fun d => by simpa  using d))) with ⟨v, hv⟩
      rw [snoc_addCases, BoundedFormula.realize_inf] at hv
      exact ⟨v, by simpa [realize_fMemRel hz] using hv.1, fun v' hv' => by
        have hu := hv.2 v'; rw [snoc_addCases] at hu
        simpa  using hu (by simpa [realize_fMemRel hz] using hv')⟩
    · rcases h0 with ⟨e₀, p₀, hp₀⟩; rw [snoc_addCases, snoc_addCases] at hp₀
      simp only [BoundedFormula.realize_inf] at hp₀
      have he₀ : e₀ = mZero hz := by simpa [realize_fIsZero hz] using hp₀.1.1
      have hp₀' : p₀ = mOPair hz C.θ C.T := by simpa [realize_fOPair hz] using hp₀.1.2
      subst he₀; subst hp₀'; simpa [realize_fMemRel hz] using hp₀.2
    · have h1 := hst j (mSucc hz j); rw [snoc_addCases, snoc_addCases] at h1
      have h2 := h1 (by simpa  using hj) (by simp [realize_fIsSucc hz])
      simp only [realize_exN_succ, realize_exN_zero, BoundedFormula.realize_ex] at h2
      rcases h2 with ⟨p₁, p₂, b₁, s₁, b₂, s₂, h6⟩
      iterate 6 rw [snoc_addCases] at h6
      simp only [BoundedFormula.realize_inf] at h6
      have hp₁ : p₁ = mOPair hz b₁ s₁ := by simpa [realize_fOPair hz] using h6.1.1.1.1
      have hp₂ : p₂ = mOPair hz b₂ s₂ := by simpa [realize_fOPair hz] using h6.1.1.1.2
      subst hp₁; subst hp₂
      exact ⟨b₁, s₁, b₂, s₂, by simpa [realize_fMemRel hz] using h6.1.1.2,
        by simpa [realize_fMemRel hz] using h6.1.2,
        (ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            [simp ; simp ; simp ; simp ; simp ;
             simp ; simp ; simp ; simp ; simp ;
             omega]).mp h6.2⟩
  · rintro ⟨n, c, Send, ⟨hn, hfn, h0, hst, hend⟩, hyS⟩
    refine ⟨mOmega hz, n, c, ?_⟩
    iterate 3 rw [snoc_addCases]
    simp only [BoundedFormula.realize_inf, realize_exN_succ, realize_exN_zero,
      BoundedFormula.realize_ex]
    refine ⟨⟨⟨⟨⟨by simp [realize_fIsOmega hz], by simpa  using hn⟩,
      fun j => ?_⟩, ⟨mZero hz, mOPair hz C.θ C.T, ?_⟩⟩, fun j sj => ?_⟩,
      ⟨mZero hz, mOPair hz (mZero hz) Send, Send, ?_⟩⟩
    · rw [snoc_addCases]; intro hj
      have hj' : mMem j (mSucc hz n) := (mem_mSucc hz n j).mpr <|
        (BoundedFormula.realize_sup.mp hj).imp (fun d => by simpa  using d)
          (fun d => by simpa  using d)
      rcases hfn j hj' with ⟨v, hvm, hvu⟩
      refine BoundedFormula.realize_ex.mpr ⟨v, ?_⟩
      rw [snoc_addCases, BoundedFormula.realize_inf]
      exact ⟨by simpa [realize_fMemRel hz] using hvm, fun v' => by
        rw [snoc_addCases]; intro hv'
        simpa  using hvu v' (by simpa [realize_fMemRel hz] using hv')⟩
    · rw [snoc_addCases, snoc_addCases]
      exact ⟨⟨by simp [realize_fIsZero hz], by simp [realize_fOPair hz]⟩,
        by simpa [realize_fMemRel hz] using h0⟩
    · rw [snoc_addCases, snoc_addCases]; intro hj hsj
      have hsj' : sj = mSucc hz j := by simpa [realize_fIsSucc hz] using hsj
      subst hsj'
      rcases hst j (by simpa  using hj) with ⟨b₁, s₁, b₂, s₂, hm₁, hm₂, hsh⟩
      simp only [realize_exN_succ, realize_exN_zero, BoundedFormula.realize_ex]
      refine ⟨mOPair hz b₁ s₁, mOPair hz b₂ s₂, b₁, s₁, b₂, s₂, ?_⟩
      iterate 6 rw [snoc_addCases]; repeat rw [BoundedFormula.realize_inf]
      exact ⟨⟨⟨⟨by simp [realize_fOPair hz], by simp [realize_fOPair hz]⟩,
        by simpa [realize_fMemRel hz] using hm₁⟩,
        by simpa [realize_fMemRel hz] using hm₂⟩,
        (ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            [simp ; simp ; simp ; simp ; simp ;
             simp ; simp ; simp ; simp ; simp ;
             omega]).mpr hsh⟩
    · iterate 3 rw [snoc_addCases]
      exact ⟨⟨⟨by simp [realize_fIsZero hz], by simp [realize_fOPair hz]⟩,
        by simpa [realize_fMemRel hz] using hend⟩, by simpa  using hyS⟩

private lemma TorsorCtx.chain_prepend {M : Type} [LSet.Structure M] {hz : M ⊨ ZFC}
    (C : TorsorCtx hz) {k : ℕ} (φ_iso : LSet.BoundedFormula Empty (k + 3)) (ps : Fin k → M)
    {β S γ S' m c' Send : M} (hsh : C.shrinkRel φ_iso ps β S γ S')
    (hch : C.isChain φ_iso ps γ S' m c' Send) :
    ∃ c, C.isChain φ_iso ps β S (mSucc hz m) c Send := by
  rcases hch with ⟨hm, hfn', h0', hst', hend'⟩
  let ψ_sh : LSet.BoundedFormula Empty (0 + 2) :=
    ∃' ∃' ∃' (call fOPair ![0, 2, 3] ⊓ call fIsSucc ![4, 2] ⊓ call fOPair ![1, 4, 3])
  have hψ : ∀ u v : M, ψ_sh.Realize Empty.elim (Fin.addCases (m := 0) (n := 2) Fin.elim0 ![u, v]) ↔
      ∃ j val, u = mOPair hz j val ∧ v = mOPair hz (mSucc hz j) val := fun u v => by
    simp only [ψ_sh, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_call,
      vec3_comp, vec2_comp, realize_fOPair hz, realize_fIsSucc hz]
    exact ⟨fun ⟨j, val, sj, ⟨hu, hsj⟩, hv⟩ =>
        ⟨j, val, by simpa using hu, (by simpa using hsj : sj = _) ▸ by simpa using hv⟩,
      fun ⟨j, val, hu, hv⟩ =>
        ⟨j, val, mSucc hz j, ⟨by simpa using hu, by simp⟩, by simpa using hv⟩⟩
  rcases mRepl hz (k := 0) ψ_sh Fin.elim0 c' (fun u _ v₁ v₂ h1 h2 => by
    rcases (hψ u v₁).mp h1 with ⟨j₁, w₁, hu₁, rfl⟩
    rcases (hψ u v₂).mp h2 with ⟨j₂, w₂, hu₂, rfl⟩
    rcases mOPair_inj hz (hu₁.symm.trans hu₂) with ⟨rfl, rfl⟩; rfl) with ⟨csh, hcsh⟩
  let hd := mOPair hz (mZero hz) (mOPair hz β S)
  let c := mUnion hz (mUPair hz (mUPair hz hd hd) csh)
  have hcm : ∀ j val, mMem (mOPair hz j val) c ↔
      (j = mZero hz ∧ val = mOPair hz β S) ∨
        ∃ j₀, j = mSucc hz j₀ ∧ mMem (mOPair hz j₀ val) c' := fun j val => by
    simp only [c, mem_mUnion, mem_mUPair]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl | rfl, hmy⟩
      · exact Or.inl (mOPair_inj hz (((mem_mUPair hz _ _ _).mp hmy).elim id id))
      · rcases (hcsh _).mp hmy with ⟨u, huc, huv⟩
        rcases (hψ u _).mp huv with ⟨j₀, w₀, rfl, he⟩
        rcases mOPair_inj hz he with ⟨rfl, rfl⟩
        exact Or.inr ⟨j₀, rfl, huc⟩
    · rintro (⟨rfl, rfl⟩ | ⟨j₀, rfl, hmc⟩)
      · exact ⟨mUPair hz hd hd, Or.inl rfl, by simp [hd]⟩
      · exact ⟨csh, Or.inr rfl, (hcsh _).mpr ⟨_, hmc, (hψ _ _).mpr ⟨j₀, val, rfl, rfl⟩⟩⟩
  have hmo : mIsOrd m := mOmega_ord hz hm
  refine ⟨c, mOmega_succ hz hm, fun j hj => ?_, (hcm _ _).mpr (Or.inl ⟨rfl, rfl⟩),
    fun j hj => ?_, (hcm _ _).mpr (Or.inr ⟨m, rfl, hend'⟩)⟩
  · have hom_tr : ∀ a, mMem a (mOmega hz) → ∀ b, mMem b a → mMem b (mOmega hz) := fun a ha => by
      exact fun b hb => by
        let ψt : LSet.BoundedFormula Empty (1 + 1) := ∀' (memF &2 &1 ⟹ memF &2 &0)
        have ht : ∀ x, ψt.Realize Empty.elim (Fin.addCases (m := 1) (n := 1) ![mOmega hz] ![x]) ↔
            ∀ z, mMem z x → mMem z (mOmega hz) := fun x => by simp [ψt, addCases_at]
        exact (ht a).mp (mOmega_ind hz ψt ![mOmega hz]
          ((ht _).mpr fun z hz0 => False.elim (mZero_spec hz z hz0))
          (fun x hx ih => (ht _).mpr fun z hzx =>
            ((mem_mSucc hz x z).mp hzx).elim ((ht x).mp ih z) fun e => e ▸ hx) ha) b hb
    have hjom : mMem j (mOmega hz) := hom_tr _ (mOmega_succ hz (mOmega_succ hz hm)) j hj
    rcases mOmega_cases hz hjom with rfl | ⟨j₀, _, rfl⟩
    · refine ⟨mOPair hz β S, (hcm _ _).mpr (Or.inl ⟨rfl, rfl⟩), fun v' hv' => ?_⟩
      exact ((hcm _ _).mp hv').elim And.right fun ⟨j₀, h, _⟩ =>
        False.elim (mSucc_ne_zero hz j₀ h.symm)
    · rcases hfn' j₀ (mSucc_mem_mSucc_imp hz (mOrd_succ hz hmo) hj) with ⟨v, hvm, hvu⟩
      refine ⟨v, (hcm _ _).mpr (Or.inr ⟨j₀, rfl, hvm⟩), fun v' hv' => ?_⟩
      exact ((hcm _ _).mp hv').elim (fun ⟨h, _⟩ => False.elim (mSucc_ne_zero hz j₀ h))
        fun ⟨_, hsj, hvm'⟩ => hvu v' (mSucc_inj hz hsj ▸ hvm')
  · have hjom : mMem j (mOmega hz) := by
      let ψt : LSet.BoundedFormula Empty (1 + 1) := ∀' (memF &2 &1 ⟹ memF &2 &0)
      have ht : ∀ x, ψt.Realize Empty.elim (Fin.addCases (m := 1) (n := 1) ![mOmega hz] ![x]) ↔
          ∀ z, mMem z x → mMem z (mOmega hz) := fun x => by simp [ψt, addCases_at]
      exact (ht _).mp (mOmega_ind hz ψt ![mOmega hz]
        ((ht _).mpr fun z hz0 => False.elim (mZero_spec hz z hz0))
        (fun x hx ih => (ht _).mpr fun z hzx =>
          ((mem_mSucc hz x z).mp hzx).elim ((ht x).mp ih z) fun e => e ▸ hx)
        (mOmega_succ hz hm)) j hj
    rcases mOmega_cases hz hjom with rfl | ⟨j₀, _, rfl⟩
    · exact ⟨β, S, γ, S', (hcm _ _).mpr (Or.inl ⟨rfl, rfl⟩),
        (hcm _ _).mpr (Or.inr ⟨mZero hz, rfl, h0'⟩), hsh⟩
    · rcases hst' j₀ (mSucc_mem_mSucc_imp hz hmo hj) with ⟨b₁, s₁, b₂, s₂, hm₁, hm₂, hsh'⟩
      exact ⟨b₁, s₁, b₂, s₂, (hcm _ _).mpr (Or.inr ⟨j₀, rfl, hm₁⟩),
        (hcm _ _).mpr (Or.inr ⟨mSucc hz j₀, rfl, hm₂⟩), hsh'⟩

private lemma TorsorCtx.chain_exists {M : Type} [LSet.Structure M] {hz : M ⊨ ZFC}
    (C : TorsorCtx hz) {k : ℕ} (φ_iso : LSet.BoundedFormula Empty (k + 3)) (ps : Fin k → M)
    (E : SurrealEmb hz φ_iso ps C.T C.R C.ℓ) :
    ∃ x₀ n₀ c₀ Send₀, mMem x₀ C.T ∧ (∀ t, mMem t Send₀ ↔ t = x₀) ∧
      C.isChain φ_iso ps C.θ C.T n₀ c₀ Send₀ := by
  -- Use first-order fSelect restricted to starting pair (β, S) and Regularity on mSucc θ
  let fGood : LSet.BoundedFormula Empty (k + 11) :=
    allN 1 (memF (bv (lv 11)) (bv (lv 9)) ⟹
      ((exN 1 (memF (bv (lv 12)) (bv (lv 11)))) ⊓
        (allN 2 (memF (bv (lv 12)) (bv (lv 11)) ⟹ memF (bv (lv 13)) (bv (lv 6)) ⟹
          (Term.bdEqual (bv (lv 13)) (bv (lv 7)) ⊔
            exN 1 (memF (bv (lv 14)) (bv (lv 10)) ⊓ call fMemRel ![lv 8, lv 13, lv 14])) ⟹
          allN 1 (call fMemBin ![lv 13, lv 12, lv 14, lv 3] ⟹
            memF (bv (lv 14)) (bv (lv 11))))) ⊓
        (allN 2 (memF (bv (lv 12)) (bv (lv 11)) ⟹ memF (bv (lv 13)) (bv (lv 11)) ⟹
          exN 1 (memF (bv (lv 14)) (bv (lv 6)) ⊓
            (Term.bdEqual (bv (lv 14)) (bv (lv 7)) ⊔
              exN 1 (memF (bv (lv 15)) (bv (lv 10)) ⊓ call fMemRel ![lv 8, lv 14, lv 15])) ⊓
            call fMemBin ![lv 14, lv 12, lv 13, lv 3])))) ⟹
      exN 2 (memF (bv (lv 12)) (bv (lv 2)) ⊓
        (allN 1 (memF (bv (lv 14)) (bv (lv 13)) ⇔ Term.bdEqual (bv (lv 14)) (bv (lv 12)))) ⊓
        ap (fSelect k φ_iso) ![lv 10, lv 1, lv 11, lv 3, lv 4, lv 5, lv 12] ⊓
        -- Note: fSelect uses lv 0 = β₀, lv 2 = S₀ ONLY in c(0) = (lv 0, lv 2)!
        Term.bdEqual (bv (lv 12)) (bv (lv 12))))
  -- Wait: keep lv 0 = θ and lv 2 = T untouched in fShrink by passing β₀, S₀ explicitly:
  let fSelFrom : LSet.BoundedFormula Empty (k + 10) :=
    -- 0..5 = θ,delta,T,act,R,ℓ; 6 = β₀, 7 = S₀, 8 = x₀, 9 = Send
    exN 3
      (call fIsOmega ![lv 10] ⊓ memF (bv (lv 11)) (bv (lv 10)) ⊓
        (allN 1 ((memF (bv (lv 13)) (bv (lv 11)) ⊔ Term.bdEqual (bv (lv 13)) (bv (lv 11))) ⟹
          exN 1 (call fMemRel ![lv 12, lv 13, lv 14] ⊓
            allN 1 (call fMemRel ![lv 12, lv 13, lv 15] ⟹
              Term.bdEqual (bv (lv 15)) (bv (lv 14)))))) ⊓
        (exN 2 (call fIsZero ![lv 13] ⊓ call fOPair ![lv 14, lv 6, lv 7] ⊓
          call fMemRel ![lv 12, lv 13, lv 14])) ⊓
        (allN 2 (memF (bv (lv 13)) (bv (lv 11)) ⟹ call fIsSucc ![lv 14, lv 13] ⟹
          exN 6 (call fOPair ![lv 15, lv 17, lv 18] ⊓ call fOPair ![lv 16, lv 19, lv 20] ⊓
            call fMemRel ![lv 12, lv 13, lv 15] ⊓ call fMemRel ![lv 12, lv 14, lv 16] ⊓
            ap (fShrink k φ_iso)
              ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 17, lv 18, lv 19, lv 20]))) ⊓
        (exN 2 (call fIsZero ![lv 13] ⊓ call fOPair ![lv 14, lv 13, lv 9] ⊓
          call fMemRel ![lv 12, lv 11, lv 14])))
  clear fGood
  have hsf_iff : ∀ β₀ S₀ x₀ Send,
      fSelFrom.Realize Empty.elim
        (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, β₀, S₀, x₀, Send]) ↔
        ∃ n c, C.isChain φ_iso ps β₀ S₀ n c Send := by
    intro β₀ S₀ x₀ Send
    simp only [fSelFrom, realize_exN_succ, realize_exN_zero, BoundedFormula.realize_ex]
    constructor
    · rintro ⟨om, n, c, hh⟩
      iterate 3 rw [snoc_addCases] at hh; repeat rw [BoundedFormula.realize_inf] at hh
      rcases hh with ⟨⟨⟨⟨⟨hom, hn⟩, hfn⟩, h0⟩, hst⟩, hend⟩
      have home : om = mOmega hz := by simpa [realize_fIsOmega hz] using hom
      subst home
      simp only [realize_exN_succ, realize_exN_zero, BoundedFormula.realize_ex] at h0 hend
      refine ⟨n, c, by simpa  using hn, fun j hj => ?_, ?_, fun j hj => ?_, ?_⟩
      · have h1 := hfn j; rw [snoc_addCases] at h1
        rcases BoundedFormula.realize_ex.mp (h1 (BoundedFormula.realize_sup.mpr <|
          ((mem_mSucc hz n j).mp hj).imp (fun d => by simpa  using d)
            (fun d => by simpa  using d))) with ⟨v, hv⟩
        rw [snoc_addCases, BoundedFormula.realize_inf] at hv
        exact ⟨v, by simpa [realize_fMemRel hz] using hv.1, fun v' hv' => by
          have hu := hv.2 v'; rw [snoc_addCases] at hu
          simpa  using hu (by simpa [realize_fMemRel hz] using hv')⟩
      · rcases h0 with ⟨e, p, hp⟩; rw [snoc_addCases, snoc_addCases] at hp
        simp only [BoundedFormula.realize_inf] at hp
        have he : e = mZero hz := by simpa [realize_fIsZero hz] using hp.1.1
        have hpe : p = mOPair hz β₀ S₀ := by simpa [realize_fOPair hz] using hp.1.2
        subst he; subst hpe; simpa [realize_fMemRel hz] using hp.2
      · have h1 := hst j (mSucc hz j); rw [snoc_addCases, snoc_addCases] at h1
        have h2 := h1 (by simpa  using hj) (by simp [realize_fIsSucc hz])
        simp only [realize_exN_succ, realize_exN_zero, BoundedFormula.realize_ex] at h2
        rcases h2 with ⟨p₁, p₂, b₁, s₁, b₂, s₂, h6⟩
        iterate 6 rw [snoc_addCases] at h6; repeat rw [BoundedFormula.realize_inf] at h6
        have hp₁ : p₁ = mOPair hz b₁ s₁ := by simpa [realize_fOPair hz] using h6.1.1.1.1
        have hp₂ : p₂ = mOPair hz b₂ s₂ := by simpa [realize_fOPair hz] using h6.1.1.1.2
        subst hp₁; subst hp₂
        exact ⟨b₁, s₁, b₂, s₂, by simpa [realize_fMemRel hz] using h6.1.1.2,
          by simpa [realize_fMemRel hz] using h6.1.2,
          (ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
            rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
              [simp ; simp ; simp ; simp ; simp ;
               simp ; simp ; simp ; simp ; simp ;
               omega]).mp h6.2⟩
      · rcases hend with ⟨e, p, hp⟩; rw [snoc_addCases, snoc_addCases] at hp
        simp only [BoundedFormula.realize_inf] at hp
        have he : e = mZero hz := by simpa [realize_fIsZero hz] using hp.1.1
        subst he
        have hpe : p = mOPair hz (mZero hz) Send := by
          simpa [realize_fOPair hz] using hp.1.2
        subst hpe; simpa [realize_fMemRel hz] using hp.2
    · rintro ⟨n, c, hn, hfn, h0, hst, hend⟩
      refine ⟨mOmega hz, n, c, ?_⟩
      iterate 3 rw [snoc_addCases]
      simp only [BoundedFormula.realize_inf, realize_exN_succ, realize_exN_zero,
        BoundedFormula.realize_ex]
      refine ⟨⟨⟨⟨⟨by simp [realize_fIsOmega hz], by simpa  using hn⟩,
        fun j => ?_⟩, ⟨mZero hz, mOPair hz β₀ S₀, ?_⟩⟩, fun j sj => ?_⟩,
        ⟨mZero hz, mOPair hz (mZero hz) Send, ?_⟩⟩
      · rw [snoc_addCases]; intro hj
        rcases hfn j ((mem_mSucc hz n j).mpr <|
          (BoundedFormula.realize_sup.mp hj).imp (fun d => by simpa  using d)
            (fun d => by simpa  using d)) with ⟨v, hvm, hvu⟩
        refine BoundedFormula.realize_ex.mpr ⟨v, ?_⟩
        rw [snoc_addCases, BoundedFormula.realize_inf]
        exact ⟨by simpa [realize_fMemRel hz] using hvm, fun v' => by
          rw [snoc_addCases]; intro hv'
          simpa  using hvu v' (by simpa [realize_fMemRel hz] using hv')⟩
      · rw [snoc_addCases, snoc_addCases]
        exact ⟨⟨by simp [realize_fIsZero hz], by simp [realize_fOPair hz]⟩,
          by simpa [realize_fMemRel hz] using h0⟩
      · rw [snoc_addCases, snoc_addCases]; intro hj hsj
        have hsj' : sj = mSucc hz j := by simpa [realize_fIsSucc hz] using hsj
        subst hsj'
        rcases hst j (by simpa  using hj) with ⟨b₁, s₁, b₂, s₂, hm₁, hm₂, hsh⟩
        simp only [realize_exN_succ, realize_exN_zero, BoundedFormula.realize_ex]
        refine ⟨mOPair hz b₁ s₁, mOPair hz b₂ s₂, b₁, s₁, b₂, s₂, ?_⟩
        iterate 6 rw [snoc_addCases]; repeat rw [BoundedFormula.realize_inf]
        exact ⟨⟨⟨⟨by simp [realize_fOPair hz], by simp [realize_fOPair hz]⟩,
          by simpa [realize_fMemRel hz] using hm₁⟩,
          by simpa [realize_fMemRel hz] using hm₂⟩,
          (ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
            rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
              [simp ; simp ; simp ; simp ; simp ;
               simp ; simp ; simp ; simp ; simp ;
               omega]).mpr hsh⟩
      · rw [snoc_addCases, snoc_addCases]
        exact ⟨⟨by simp [realize_fIsZero hz], by simp [realize_fOPair hz]⟩,
          by simpa [realize_fMemRel hz] using hend⟩
  let fIsCos : LSet.BoundedFormula Empty 7 :=
    -- 0=T, 1=act, 2=G, 3=zG, 4=suppMax, 5=β, 6=S
    (∃' (memF &7 &6)) ⊓
      (∀' (memF &7 &6 ⟹ ∀' (memF &8 &2 ⟹
        (Term.bdEqual &8 &3 ⊔ ∃' (memF &9 &5 ⊓ call fMemRel ![4, 8, 9])) ⟹
        ∀' (call fMemBin ![8, 7, 9, 1] ⟹ memF &9 &6)))) ⊓
      (∀' (memF &7 &6 ⟹ ∀' (memF &8 &6 ⟹
        ∃' (memF &9 &2 ⊓ (Term.bdEqual &9 &3 ⊔ ∃' (memF &10 &5 ⊓ call fMemRel ![4, 9, 10])) ⊓
          call fMemBin ![9, 7, 8, 1]))))
  have hcos_f : ∀ β S, (∀ t, mMem t S → mMem t C.T) →
      (fIsCos.Realize Empty.elim ![C.T, C.act, C.G, C.zG, C.suppMax, β, S] ↔ C.isCoset β S) := by
    intro β S hST
    simp only [fIsCos, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
      realize_memF, realize_bdEq, realize_call, termIdx_bd, vec3_comp, vec4_comp,
      realize_fMemRel hz, realize_fMemBin hz]
    constructor
    · rintro ⟨⟨hne, hcl⟩, horb⟩
      refine ⟨hST, by simpa using hne, fun t g ht ⟨hgG, hH⟩ => ?_, fun t₁ t₂ ht₁ ht₂ => ?_⟩
      · have h := hcl t (by simpa using ht) g (by simpa using hgG)
          (hH.imp (fun e => by simpa using e) fun ⟨m, hm, hgm⟩ =>
            ⟨m, by simpa using hm, by simpa using hgm⟩)
          (C.gAct g t) (by simpa using C.act_rel hgG (hST t ht))
        simpa using h
      · rcases horb t₁ (by simpa using ht₁) t₂ (by simpa using ht₂) with ⟨g, ⟨hgG, hH⟩, ha⟩
        have hgG' : mMem g C.G := by simpa using hgG
        exact ⟨g, ⟨hgG', hH.imp (fun e => by simpa using e) fun ⟨m, hm, hgm⟩ =>
            ⟨m, by simpa using hm, by simpa using hgm⟩⟩,
          (C.act_eq hgG' (hST t₁ ht₁) (by simpa using ha)).symm⟩
    · rintro ⟨_, hne, hcl, horb⟩
      refine ⟨⟨by simpa using hne, fun t ht g hgG hH t' ha => ?_⟩, fun t₁ ht₁ t₂ ht₂ => ?_⟩
      · have ht' : mMem t S := by simpa using ht
        have hgG' : mMem g C.G := by simpa using hgG
        have he : t' = C.gAct g t := C.act_eq hgG' (hST t ht') (by simpa using ha)
        subst he
        simpa using hcl t g ht' ⟨hgG', hH.imp (fun e => by simpa using e) fun ⟨m, hm, hgm⟩ =>
          ⟨m, by simpa using hm, by simpa using hgm⟩⟩
      · have ht₁' : mMem t₁ S := by simpa using ht₁
        rcases horb t₁ t₂ ht₁' (by simpa using ht₂) with ⟨g, ⟨hgG, hH⟩, hgt⟩
        exact ⟨g, ⟨by simpa using hgG, hH.imp (fun e => by simpa using e) fun ⟨m, hm, hgm⟩ =>
            ⟨m, by simpa using hm, by simpa using hgm⟩⟩,
          by simpa using hgt ▸ C.act_rel hgG (hST t₁ ht₁')⟩
  let fGood : LSet.BoundedFormula Empty (k + 11) :=
    -- 0..5 = θ,delta,T,act,R,ℓ; 6=G, 7=zG, 8=suppMax, 9=pT, 10=β
    allN 1 (memF (bv (lv 11)) (bv (lv 9)) ⟹
      call fIsCos ![lv 2, lv 3, lv 6, lv 7, lv 8, lv 10, lv 11] ⟹
      exN 2 (memF (bv (lv 12)) (bv (lv 2)) ⊓
        (allN 1 (memF (bv (lv 14)) (bv (lv 13)) ⇔ Term.bdEqual (bv (lv 14)) (bv (lv 12)))) ⊓
        ap fSelFrom ![lv 0, lv 1, lv 2, lv 3, lv 4, lv 5, lv 10, lv 11, lv 12, lv 13]))
  let pT := mPower hz C.T
  let goodP : M → Prop := fun β => ∀ S, C.isCoset β S →
    ∃ x₀ n c Send, mMem x₀ C.T ∧ (∀ t, mMem t Send ↔ t = x₀) ∧ C.isChain φ_iso ps β S n c Send
  have hgood_iff : ∀ β, fGood.Realize Empty.elim
      (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, C.G, C.zG, C.suppMax, pT, β]) ↔
      goodP β := fun β => by
    constructor
    · intro hg S hcos
      have h1 := hg S; rw [snoc_addCases] at h1
      have hcf : (call fIsCos ![lv 2, lv 3, lv 6, lv 7, lv 8, lv 10, lv 11]).Realize Empty.elim
          (Fin.addCases ps (Fin.snoc ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, C.G, C.zG, C.suppMax,
            pT, β] S : Fin 12 → M)) := by
        rw [realize_call]
        have hv : (Fin.addCases ps (Fin.snoc ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, C.G, C.zG,
            C.suppMax, pT, β] S : Fin 12 → M)) ∘ ![lv 2, lv 3, lv 6, lv 7, lv 8, lv 10, lv 11] =
            ![C.T, C.act, C.G, C.zG, C.suppMax, β, S] := by
          ext ⟨m, hm⟩
          rcases m with _ | _ | _ | _ | _ | _ | _ | _ <;>
            [simp ; simp ; simp ; simp ;
             simp ; simp ; simp ; omega]
        rw [hv]; exact (hcos_f β S hcos.1).mpr hcos
      have h2 := h1 (by simpa [pT] using hcos.1) hcf
      simp only [realize_exN_succ, realize_exN_zero, BoundedFormula.realize_ex] at h2
      rcases h2 with ⟨x₀, Send, hx⟩
      rw [snoc_addCases, snoc_addCases] at hx; repeat rw [BoundedFormula.realize_inf] at hx
      rcases (hsf_iff β S x₀ Send).mp ((ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
        rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          [simp ; simp ; simp ; simp ; simp ;
           simp ; simp ; simp ; simp ; simp ;
           omega]).mp hx.2) with ⟨n, c, hnc⟩
      exact ⟨x₀, n, c, Send, by simpa  using hx.1.1, fun t => by
        have ht := hx.1.2 t; rw [snoc_addCases, BoundedFormula.realize_iff] at ht
        simpa  using ht, hnc⟩
    · intro hg S; rw [snoc_addCases]; intro hSpT hcf
      have hSpT' : mMem S pT := by simpa [realize_memF, termIdx_bv, addCases_lv] using hSpT
      have hST : ∀ t, mMem t S → mMem t C.T := (mem_mPower hz C.T S).mp hSpT'
      rw [realize_call] at hcf
      have hv : (Fin.addCases ps (Fin.snoc ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, C.G, C.zG,
          C.suppMax, pT, β] S : Fin 12 → M)) ∘ ![lv 2, lv 3, lv 6, lv 7, lv 8, lv 10, lv 11] =
          ![C.T, C.act, C.G, C.zG, C.suppMax, β, S] := by
        ext ⟨m, hm⟩
        rcases m with _ | _ | _ | _ | _ | _ | _ | _ <;>
          [simp ; simp ; simp ; simp ;
           simp ; simp ; simp ; omega]
      rw [hv] at hcf
      rcases hg S ((hcos_f β S hST).mp hcf) with ⟨x₀, n, c, Send, hxT, hxS, hnc⟩
      simp only [realize_exN_succ, realize_exN_zero, BoundedFormula.realize_ex]
      refine ⟨x₀, Send, ?_⟩
      rw [snoc_addCases, snoc_addCases]; repeat rw [BoundedFormula.realize_inf]
      exact ⟨⟨by simpa  using hxT, fun t => by
          rw [snoc_addCases, BoundedFormula.realize_iff]
          simpa  using hxS t⟩,
        (ap_eval _ _ ps _ _ fun ⟨m, hm⟩ => by
          rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            [simp ; simp ; simp ; simp ; simp ;
             simp ; simp ; simp ; simp ; simp ;
             omega]).mpr ((hsf_iff β S x₀ Send).mpr ⟨n, c, hnc⟩)⟩
  have hcos_θ : C.isCoset C.θ C.T :=
    ⟨fun _ h => h, C.T_ne, fun _ _ ht hg => C.act_mem hg.1 ht,
     fun t₁ t₂ ht₁ ht₂ => by
      rcases C.act_trans ht₁ ht₂ with ⟨g, hgG, hgt⟩
      refine ⟨g, ⟨hgG, ?_⟩, hgt⟩
      by_cases h0 : g = C.zG
      · exact Or.inl h0
      · exact Or.inr (C.sm_ex hgG h0)⟩
  by_contra hno
  rcases mSep hz (k := k + 10) (∼fGood)
    (Fin.addCases ps ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, C.G, C.zG, C.suppMax, pT])
    (mSucc hz C.θ) with ⟨badO, hbadO⟩
  have hbadO_m : ∀ β, mMem β badO ↔ mMem β (mSucc hz C.θ) ∧ ¬ goodP β := fun β => by
    rw [hbadO, BoundedFormula.realize_not]
    rw [addCases_append1]
    have hsn : (Fin.snoc ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, C.G, C.zG, C.suppMax, pT] β :
        Fin 11 → M) = ![C.θ, C.delta, C.T, C.act, C.R, C.ℓ, C.G, C.zG, C.suppMax, pT, β] := by
      ext ⟨m, hm⟩; rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp
    rw [hsn, hgood_iff]
  rcases mReg hz badO ⟨C.θ, (hbadO_m C.θ).mpr
    ⟨(mem_mSucc hz _ _).mpr (Or.inr rfl), fun hg => hno (hg C.T hcos_θ)⟩⟩ with ⟨β, hβb, hβ_min⟩
  rcases (hbadO_m β).mp hβb with ⟨hβs, hβng⟩
  apply hβng; intro S hcos
  by_cases hβ0 : β = mZero hz
  · subst hβ0
    rcases hcos.2.1 with ⟨x₀, hx₀⟩
    have hx₀T : mMem x₀ C.T := hcos.1 x₀ hx₀
    have hxS : ∀ t, mMem t S ↔ t = x₀ := fun t =>
      ⟨fun ht => by
        rcases hcos.2.2.2 x₀ t hx₀ ht with ⟨g, ⟨_, hg⟩, hgt⟩
        have hgz : g = C.zG := hg.elim id fun ⟨m, hm, _⟩ => False.elim (mZero_spec hz m hm)
        rw [hgz, C.act_zero hx₀T] at hgt; exact hgt.symm,
       fun h => h ▸ hx₀⟩
    let p0 := mOPair hz (mZero hz) (mOPair hz (mZero hz) S)
    refine ⟨x₀, mZero hz, mUPair hz p0 p0, S, hx₀T, hxS,
      mOmega_zero hz, fun j hj => ?_, by simp [p0],
      fun j hj => False.elim (mZero_spec hz j hj), by simp [p0]⟩
    have hj0 : j = mZero hz := ((mem_mSucc hz _ j).mp hj).resolve_left (mZero_spec hz j)
    subst hj0
    exact ⟨mOPair hz (mZero hz) S, by simp [p0], fun v' hv' =>
      (mOPair_inj hz (((mem_mUPair hz p0 p0 _).mp hv').elim id id)).2⟩
  · rcases C.shrink_step φ_iso ps E hβs hβ0 hcos with ⟨γ, S', hγβ, hcos', hsh⟩
    have hγg : goodP γ := by
      by_contra hng
      exact hβ_min γ hγβ ((hbadO_m γ).mpr ⟨(mOrd_succ hz C.ordθ).1 β hβs γ hγβ, hng⟩)
    rcases hγg S' hcos' with ⟨x₀, m, c', Send, hxT, hxS, hch'⟩
    rcases C.chain_prepend φ_iso ps hsh hch' with ⟨c, hch⟩
    exact ⟨x₀, mSucc hz m, c, Send, hxT, hxS, hch⟩

/-- Main 2-valued ZFC theorem: any definable direct-limit realization of `⟨No, ≤⟩` makes `fSelect`
select a unique element from every reverse-lex group torsor `(T, act, R)`. -/
private lemma zfc_surreal_torsor_choice (k : ℕ)
    (φ_le : LSet.BoundedFormula Empty (k + 2))
    (φ_sys : LSet.BoundedFormula Empty (k + 3))
    (φ_iso : LSet.BoundedFormula Empty (k + 3))
    (M : Type) [LSet.Structure M] (hz : M ⊨ ZFC) (ps : Fin k → M)
    (hbody : (fDirLimBody k φ_le φ_sys φ_iso).Realize Empty.elim (Fin.addCases ps Fin.elim0))
    (θ G zG addG posG delta suppMax T act R ℓ : M)
    (htor : fTorsorSetup.Realize Empty.elim ![θ, G, zG, addG, posG, delta, suppMax, T, act, R])
    (hℓ : ℓ = mOPair hz T R) :
    ∃ x : M, mMem x T ∧
      (fSelect k φ_iso).Realize Empty.elim (Fin.addCases ps ![θ, delta, T, act, R, ℓ, x]) ∧
      ∀ y : M,
        (fSelect k φ_iso).Realize Empty.elim (Fin.addCases ps ![θ, delta, T, act, R, ℓ, y]) →
        y = x := by
  rcases unpack_torsorSetup hz htor hℓ with
    ⟨C, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases dirlim_induces_emb hz k φ_le φ_sys φ_iso ps hbody C.lo C.hℓ with ⟨E⟩
  rcases C.chain_exists φ_iso ps E with ⟨x₀, n₀, c₀, Send₀, hx₀T, hx₀S, hch₀⟩
  refine ⟨x₀, hx₀T, (C.select_iff φ_iso ps x₀).mpr ⟨n₀, c₀, Send₀, hch₀, (hx₀S x₀).mpr rfl⟩,
    fun y hy => ?_⟩
  rcases (C.select_iff φ_iso ps y).mp hy with ⟨n₁, c₁, Send₁, hch₁, hyS₁⟩
  rcases hch₀ with ⟨hn₀, hfn₀, h0₀, hst₀, hend₀⟩
  rcases hch₁ with ⟨hn₁, hfn₁, h0₁, hst₁, hend₁⟩
  have hn₀o : mIsOrd n₀ := mOmega_ord hz hn₀
  have hn₁o : mIsOrd n₁ := mOmega_ord hz hn₁
  have hsh_nz : ∀ S γ S', ¬ C.shrinkRel φ_iso ps (mZero hz) S γ S' := fun _ _ _ h =>
    (BoundedFormula.realize_inf.mp h).1 (by simp [realize_fIsZero hz])
  let ψ_eq : LSet.BoundedFormula Empty (4 + 1) :=
    memF &4 &0 ⟹ memF &4 &1 ⟹
      ∃' ∃' ∃' (call fIsOrd ![5] ⊓ call fOPair ![7, 5, 6] ⊓
        call fMemRel ![2, 4, 7] ⊓ call fMemRel ![3, 4, 7])
  have hψ : ∀ j, ψ_eq.Realize Empty.elim
      (Fin.addCases (m := 4) (n := 1) ![mSucc hz n₀, mSucc hz n₁, c₀, c₁] ![j]) ↔
      (mMem j (mSucc hz n₀) → mMem j (mSucc hz n₁) →
        ∃ b s, mIsOrd b ∧ mMem (mOPair hz j (mOPair hz b s)) c₀ ∧
          mMem (mOPair hz j (mOPair hz b s)) c₁) := fun j => by
    simp only [ψ_eq, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, realize_memF, realize_call, termIdx_bd, vec1_comp, vec3_comp,
      realize_fIsOrd, realize_fOPair hz, realize_fMemRel hz, snoc_at, addCases_at]
    exact forall_congr' fun _ => forall_congr' fun _ =>
      ⟨fun ⟨b, s, p, ⟨⟨ho, hp⟩, h1⟩, h2⟩ =>
        let hpe : p = mOPair hz b s := by simpa using hp
        ⟨b, s, by simpa using ho, hpe ▸ by simpa using h1, hpe ▸ by simpa using h2⟩,
       fun ⟨b, s, ho, h1, h2⟩ =>
        ⟨b, s, mOPair hz b s, ⟨⟨by simpa using ho, by simp⟩, by simpa using h1⟩, by simpa using h2⟩⟩
  have hag : ∀ j, mMem j (mOmega hz) → mMem j (mSucc hz n₀) → mMem j (mSucc hz n₁) →
      ∃ b s, mIsOrd b ∧ mMem (mOPair hz j (mOPair hz b s)) c₀ ∧
        mMem (mOPair hz j (mOPair hz b s)) c₁ := fun j hj =>
    (hψ j).mp <| mOmega_ind hz ψ_eq _ ((hψ _).mpr fun _ _ => ⟨C.θ, C.T, C.ordθ, h0₀, h0₁⟩)
      (fun m _ ihm => (hψ _).mpr fun hs₀ hs₁ => by
        have hm₀ : mMem m n₀ := mSucc_mem_mSucc_imp hz hn₀o hs₀
        have hm₁ : mMem m n₁ := mSucc_mem_mSucc_imp hz hn₁o hs₁
        have hms₀ := (mem_mSucc hz n₀ m).mpr (Or.inl hm₀)
        have hms₁ := (mem_mSucc hz n₁ m).mpr (Or.inl hm₁)
        rcases (hψ m).mp ihm hms₀ hms₁ with ⟨b, s, hbo, hc₀, hc₁⟩
        rcases hst₀ m hm₀ with ⟨b₁₀, s₁₀, b₂₀, s₂₀, ha₀, hb₀, hsh₀⟩
        rcases hst₁ m hm₁ with ⟨b₁₁, s₁₁, b₂₁, s₂₁, ha₁, hb₁, hsh₁⟩
        rcases hfn₀ m hms₀ with ⟨_, _, hu₀⟩; rcases hfn₁ m hms₁ with ⟨_, _, hu₁⟩
        rcases mOPair_inj hz ((hu₀ _ ha₀).trans (hu₀ _ hc₀).symm) with ⟨rfl, rfl⟩
        rcases mOPair_inj hz ((hu₁ _ ha₁).trans (hu₁ _ hc₁).symm) with ⟨rfl, rfl⟩
        rcases C.shrink_uniq φ_iso ps hbo hsh₀ hsh₁ with ⟨rfl, rfl, hb₂o⟩
        exact ⟨b₂₀, s₂₀, hb₂o, hb₀, hb₁⟩) hj
  have hne : n₀ = n₁ := by
    rcases mOrd_trichotomy hz hn₀o hn₁o with hlt | he | hgt
    · exfalso
      rcases hag n₀ hn₀ ((mem_mSucc hz _ _).mpr (Or.inr rfl)) ((mem_mSucc hz _ _).mpr (Or.inl hlt))
        with ⟨b, s, _, hc₀, hc₁⟩
      rcases hfn₀ n₀ ((mem_mSucc hz _ _).mpr (Or.inr rfl)) with ⟨_, _, hu₀⟩
      rcases mOPair_inj hz ((hu₀ _ hc₀).trans (hu₀ _ hend₀).symm) with ⟨rfl, rfl⟩
      rcases hst₁ n₀ hlt with ⟨b₁, s₁, _, _, ha₁, _, hsh₁⟩
      rcases hfn₁ n₀ ((mem_mSucc hz _ _).mpr (Or.inl hlt)) with ⟨_, _, hu₁⟩
      rcases mOPair_inj hz ((hu₁ _ ha₁).trans (hu₁ _ hc₁).symm) with ⟨rfl, rfl⟩
      exact hsh_nz _ _ _ hsh₁
    · exact he
    · exfalso
      rcases hag n₁ hn₁ ((mem_mSucc hz _ _).mpr (Or.inl hgt)) ((mem_mSucc hz _ _).mpr (Or.inr rfl))
        with ⟨b, s, _, hc₀, hc₁⟩
      rcases hfn₁ n₁ ((mem_mSucc hz _ _).mpr (Or.inr rfl)) with ⟨_, _, hu₁⟩
      rcases mOPair_inj hz ((hu₁ _ hc₁).trans (hu₁ _ hend₁).symm) with ⟨rfl, rfl⟩
      rcases hst₀ n₁ hgt with ⟨b₁, s₁, _, _, ha₀, _, hsh₀⟩
      rcases hfn₀ n₁ ((mem_mSucc hz _ _).mpr (Or.inl hgt)) with ⟨_, _, hu₀⟩
      rcases mOPair_inj hz ((hu₀ _ ha₀).trans (hu₀ _ hc₀).symm) with ⟨rfl, rfl⟩
      exact hsh_nz _ _ _ hsh₀
  subst hne
  have hns := (mem_mSucc hz n₀ n₀).mpr (Or.inr rfl)
  rcases hag n₀ hn₀ hns hns with ⟨b, s, _, hc₀, hc₁⟩
  rcases hfn₀ n₀ hns with ⟨_, _, hu₀⟩; rcases hfn₁ n₀ hns with ⟨_, _, hu₁⟩
  rcases mOPair_inj hz ((hu₀ _ hend₀).trans (hu₀ _ hc₀).symm) with ⟨_, rfl⟩
  rcases mOPair_inj hz ((hu₁ _ hend₁).trans (hu₁ _ hc₁).symm) with ⟨_, rfl⟩
  exact (hx₀S y).mp hyS₁

/-! ## Section 5: Check-Names, Stage-`α` Generic Torsors, and `OMA.disproof` -/

private lemma forcesMem_congr_left {p : P} {x₁ x₂ y : PName}
    (hx : forcesEq p x₁ x₂) (h : forcesMem p x₁ y) : forcesMem p x₂ y :=
  forcesMem_congr hx (forcesEq_refl y p) h

private lemma forcesMem_congr_right {p : P} {x y₁ y₂ : PName}
    (hy : forcesEq p y₁ y₂) (h : forcesMem p x y₁) : forcesMem p x y₂ :=
  forcesMem_congr (forcesEq_refl x p) hy h

private lemma forcesEq_of_ext {p : P} {x y : PName}
    (h : ∀ z : PName, ∀ q ≤ p, forcesMem q z x ↔ forcesMem q z y) : forcesEq p x y :=
  forcesEq_iff_mem.mpr fun q hq z => h z q hq

private lemma forces_call1 {n : ℕ} {p : P} (ψ : LSet.BoundedFormula Empty 1)
    (a : Fin n) (xs : Fin n → PName) :
    forces p (call ψ ![a]) xs ↔ forces p ψ ![xs a] := by
  rw [call, forces_reindex]
  exact iff_of_eq (congrArg (forces p ψ) (funext fun ⟨i, hi⟩ => by
    rcases i with _ | _ <;> [rfl; omega]))

private lemma forces_call2 {n : ℕ} {p : P} (ψ : LSet.BoundedFormula Empty 2)
    (a b : Fin n) (xs : Fin n → PName) :
    forces p (call ψ ![a, b]) xs ↔ forces p ψ ![xs a, xs b] := by
  rw [call, forces_reindex]
  exact iff_of_eq (congrArg (forces p ψ) (funext fun ⟨i, hi⟩ => by
    rcases i with _ | _ | _ <;> [rfl; rfl; omega]))

private lemma forces_call3 {n : ℕ} {p : P} (ψ : LSet.BoundedFormula Empty 3)
    (a b c : Fin n) (xs : Fin n → PName) :
    forces p (call ψ ![a, b, c]) xs ↔ forces p ψ ![xs a, xs b, xs c] := by
  rw [call, forces_reindex]
  exact iff_of_eq (congrArg (forces p ψ) (funext fun ⟨i, hi⟩ => by
    rcases i with _ | _ | _ | _ <;> [rfl; rfl; rfl; omega]))

private lemma forces_call4 {n : ℕ} {p : P} (ψ : LSet.BoundedFormula Empty 4)
    (a b c d : Fin n) (xs : Fin n → PName) :
    forces p (call ψ ![a, b, c, d]) xs ↔ forces p ψ ![xs a, xs b, xs c, xs d] := by
  rw [call, forces_reindex]
  exact iff_of_eq (congrArg (forces p ψ) (funext fun ⟨i, hi⟩ => by
    rcases i with _ | _ | _ | _ | _ <;> [rfl; rfl; rfl; rfl; omega]))

private lemma shiftName_cSet {ι : Type} (σ : Shift) (f : ι → PName) :
    shiftName σ (cSet f) = cSet (fun i => shiftName σ (f i)) := by
  simp only [cSet, shiftName, shiftP_top]

private lemma shiftName_eq_of_zero {x : PName} (hx : suppBound x = 0) (σ : Shift) :
    shiftName σ x = x :=
  shiftName_fix fun _ hβ => by rw [hx] at hβ; exact False.elim (not_lt_bot hβ)

private lemma forcesEq_cSet_ext {ι₁ ι₂ : Type} {p : P} {f : ι₁ → PName} {g : ι₂ → PName}
    (h₁ : ∀ i, ∃ j, forcesEq p (f i) (g j))
    (h₂ : ∀ j, ∃ i, forcesEq p (f i) (g j)) :
    forcesEq p (cSet f) (cSet g) := by
  rw [cSet, cSet, forcesEq]
  refine ⟨fun i q hq _ r hr => ?_, fun j q hq _ r hr => ?_⟩
  · rcases h₁ i with ⟨j, hij⟩
    exact ⟨r, le_rfl, j, le_top, forcesEq_mono (le_trans hr hq) hij⟩
  · rcases h₂ j with ⟨i, hij⟩
    exact ⟨r, le_rfl, i, le_top, forcesEq_mono (le_trans hr hq) hij⟩

private lemma forcesMem_cSet_of_eq {ι : Type} {p : P} {x : PName} {f : ι → PName}
    (i : ι) (h : forcesEq p x (f i)) : forcesMem p x (cSet f) :=
  forcesMem_cSet.mpr fun q hq => ⟨q, le_rfl, i, forcesEq_mono hq h⟩

private lemma forcesMem_cSet_self {ι : Type} {f : ι → PName} (p : P) (i : ι) :
    forcesMem p (f i) (cSet f) :=
  forcesMem_cSet_of_eq i (forcesEq_refl _ p)

private lemma forall_mem_cSet {ι : Type} {p : P} {f : ι → PName}
    {n : ℕ} {φ : LSet.BoundedFormula Empty (n + 1)} {xs : Fin n → PName}
    (h : ∀ i : ι, ∀ q ≤ p, forces q φ (Fin.snoc xs (f i))) :
    ∀ x : PName, ∀ q ≤ p, forcesMem q x (cSet f) → forces q φ (Fin.snoc xs x) := by
  intro x q hq hmem
  refine forces_dense fun r hr => ?_
  rcases forcesMem_cSet.mp hmem r hr with ⟨s, hs, i, hxi⟩
  refine ⟨s, hs, (forces_congr φ (p := s) fun j => ?_).mp (h i s (le_trans hs (le_trans hr hq)))⟩
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · simp only [Fin.snoc_last]; exact forcesEq_symm hxi
  · simp only [Fin.snoc_castSucc]; exact forcesEq_refl _ s

private lemma suppBound_cEmpty : suppBound cEmpty = 0 :=
  suppBound_cSet _ fun e => e.elim

private lemma suppBound_cUPair {a b : PName} (ha : suppBound a = 0) (hb : suppBound b = 0) :
    suppBound (cUPair a b) = 0 :=
  suppBound_cSet _ fun t => by cases t <;> assumption

private def cOPair (a b : PName) : PName :=
  cUPair (cUPair a a) (cUPair a b)

private lemma suppBound_cOPair {a b : PName} (ha : suppBound a = 0) (hb : suppBound b = 0) :
    suppBound (cOPair a b) = 0 :=
  suppBound_cUPair (suppBound_cUPair ha ha) (suppBound_cUPair ha hb)

private lemma shiftName_cUPair (σ : Shift) (a b : PName) :
    shiftName σ (cUPair a b) = cUPair (shiftName σ a) (shiftName σ b) := by
  rw [cUPair, shiftName_cSet, cUPair]
  congr 1; ext t; cases t <;> rfl

private lemma shiftName_cOPair (σ : Shift) (a b : PName) :
    shiftName σ (cOPair a b) = cOPair (shiftName σ a) (shiftName σ b) := by
  simp only [cOPair, shiftName_cUPair]

private lemma suppBound_cSucc {a : PName} (ha : suppBound a = 0) :
    suppBound (cSucc a) = 0 := by
  cases a with
  | mk ι e c =>
    have hp0 : pBound (⊤ : P) = 0 :=
      le_antisymm (pBound_le_of fun _ _ => rfl) (OrderBot.bot_le _)
    refine le_antisymm (ciSup_le' fun o => ?_) (OrderBot.bot_le _)
    cases o with
    | none => change max (suppBound (PName.mk ι e c)) (pBound ⊤) ≤ 0; rw [ha, hp0, max_self]
    | some i =>
      change max (suppBound (e i)) (pBound (c i)) ≤ 0
      exact le_trans (max_le (suppBound_elem e c i) (pBound_cond e c i)) (le_of_eq ha)

private lemma suppBound_cNat : ∀ n : ℕ, suppBound (cNat n) = 0
  | 0 => suppBound_cEmpty
  | n + 1 => suppBound_cSucc (suppBound_cNat n)

private lemma forcesEq_cUPair_congr {p : P} {a₁ b₁ a₂ b₂ : PName}
    (ha : forcesEq p a₁ a₂) (hb : forcesEq p b₁ b₂) :
    forcesEq p (cUPair a₁ b₁) (cUPair a₂ b₂) :=
  forcesEq_cSet_ext
    (fun t => ⟨t, by cases t <;> assumption⟩)
    (fun t => ⟨t, by cases t <;> assumption⟩)

private lemma forcesEq_cOPair_congr {p : P} {a₁ b₁ a₂ b₂ : PName}
    (ha : forcesEq p a₁ a₂) (hb : forcesEq p b₁ b₂) :
    forcesEq p (cOPair a₁ b₁) (cOPair a₂ b₂) :=
  forcesEq_cUPair_congr (forcesEq_cUPair_congr ha ha) (forcesEq_cUPair_congr ha hb)

private lemma forces_fIsZero_cEmpty (p : P) : forces p fIsZero ![cEmpty] := by
  intro z q _ hmem
  rcases forcesMem_cSet.mp hmem q le_rfl with ⟨_, _, e, _⟩
  exact e.elim

private lemma forces_fUPair_cUPair (p : P) (a b : PName) :
    forces p fUPair ![cUPair a b, a, b] := by
  intro z q _
  let xs : Fin 4 → PName := Fin.snoc ![cUPair a b, a, b] z
  have hL : forces q (memF &3 &0 ⟹ (Term.bdEqual &3 &1 ⊔ Term.bdEqual &3 &2)) xs := by
    intro r _ hmem
    refine (@forces_or _ r (Term.bdEqual &3 &1) (Term.bdEqual &3 &2) xs).mpr fun s hs => ?_
    rcases forcesMem_cSet.mp (show forcesMem r z (cUPair a b) from hmem) s hs with ⟨t, ht, b₀, he⟩
    cases b₀
    · exact ⟨t, ht, Or.inr (show forcesEq t z b from he)⟩
    · exact ⟨t, ht, Or.inl (show forcesEq t z a from he)⟩
  have hR : forces q ((Term.bdEqual &3 &1 ⊔ Term.bdEqual &3 &2) ⟹ memF &3 &0) xs := by
    intro r _ hor
    change forcesMem r z (cUPair a b)
    refine forcesMem_dense fun s hs => ?_
    rcases (@forces_or _ r (Term.bdEqual &3 &1) (Term.bdEqual &3 &2) xs).mp hor s hs with
      ⟨t, ht, h | h⟩
    · exact ⟨t, ht, forcesMem_cSet_of_eq true (show forcesEq t z a from h)⟩
    · exact ⟨t, ht, forcesMem_cSet_of_eq false (show forcesEq t z b from h)⟩
  exact fun h => h q le_rfl hL q le_rfl hR

private lemma forces_fOPair_cOPair (p : P) (a b : PName) :
    forces p fOPair ![cOPair a b, a, b] := by
  refine forces_ex.mpr fun q _ => ⟨q, le_rfl, cUPair a a, forces_ex.mpr fun r _ =>
    ⟨r, le_rfl, cUPair a b, forces_and.mpr ⟨forces_and.mpr ⟨?_, ?_⟩, ?_⟩⟩⟩
  · exact (forces_call3 fUPair _ _ _ _).mpr (forces_fUPair_cUPair r a a)
  · exact (forces_call3 fUPair _ _ _ _).mpr (forces_fUPair_cUPair r a b)
  · exact (forces_call3 fUPair _ _ _ _).mpr (forces_fUPair_cUPair r (cUPair a a) (cUPair a b))

private lemma forces_fOPair_iff {p : P} {w a b : PName} :
    forces p fOPair ![w, a, b] ↔ forcesEq p w (cOPair a b) := by
  have huniq : forces p
      (call fOPair ![0, 1, 2] ⟹ call fOPair ![3, 1, 2] ⟹ Term.bdEqual &0 &3)
      ![w, a, b, cOPair a b] :=
    forces_of_zfc_valid p _ _ fun M _ _ hz vs => by
      simp only [BoundedFormula.realize_imp, realize_call, vec3_comp, realize_fOPair hz]
      intro h₁ h₂; exact h₁.trans h₂.symm
  refine ⟨fun h => ?_, fun heq =>
    (forces_congr fOPair (p := p) fun ⟨i, hi⟩ => by
      rcases i with _ | _ | _ | _ <;>
        [exact forcesEq_symm heq; exact forcesEq_refl _ p; exact forcesEq_refl _ p; omega]).mp
      (forces_fOPair_cOPair p a b)⟩
  have h1 := huniq p le_rfl ((forces_call3 fOPair _ _ _ _).mpr h) p le_rfl
    ((forces_call3 fOPair _ _ _ _).mpr <| forces_fOPair_cOPair p a b)
  exact h1

private lemma forcesEq_cOPair_inj {p : P} {a₁ b₁ a₂ b₂ : PName}
    (h : forcesEq p (cOPair a₁ b₁) (cOPair a₂ b₂)) :
    forcesEq p a₁ a₂ ∧ forcesEq p b₁ b₂ := by
  have hinj : forces p
      (call fOPair ![0, 1, 2] ⟹ call fOPair ![0, 3, 4] ⟹
        (Term.bdEqual &1 &3 ⊓ Term.bdEqual &2 &4))
      ![cOPair a₁ b₁, a₁, b₁, a₂, b₂] :=
    forces_of_zfc_valid p _ _ fun M _ _ hz vs => by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_call,
        vec3_comp, realize_fOPair hz]
      intro h₁ h₂; exact mOPair_inj hz (h₁.symm.trans h₂)
  exact forces_and.mp <| hinj p le_rfl
    ((forces_call3 fOPair _ _ _ _).mpr <| forces_fOPair_cOPair p a₁ b₁) p le_rfl
    ((forces_call3 fOPair _ _ _ _).mpr (forces_fOPair_iff.mpr h))

private lemma forces_fMemRel_iff {p : P} {rel a b : PName} :
    forces p fMemRel ![rel, a, b] ↔ forcesMem p (cOPair a b) rel := by
  refine ⟨fun h => forcesMem_dense fun q hq => ?_, fun h =>
    forces_ex.mpr fun q hq => ⟨q, le_rfl, cOPair a b, forces_and.mpr
      ⟨(forces_call3 fOPair _ _ _ _).mpr <| forces_fOPair_cOPair q a b,
       forcesMem_mono hq h⟩⟩⟩
  rcases forces_ex.mp h q hq with ⟨r, hr, w, hw⟩
  rcases forces_and.mp hw with ⟨hop, hwm⟩
  rw [forces_call3] at hop
  have hop' : forces r fOPair ![w, a, b] := hop
  have hwm' : forcesMem r w rel := hwm
  exact ⟨r, hr, forcesMem_congr_left (forces_fOPair_iff.mp hop') hwm'⟩

private lemma forces_fMemBin_iff {p : P} {a b c op : PName} :
    forces p fMemBin ![a, b, c, op] ↔ forcesMem p (cOPair (cOPair a b) c) op := by
  refine ⟨fun h => forcesMem_dense fun q hq => ?_, fun h =>
    forces_ex.mpr fun q hq => ⟨q, le_rfl, cOPair a b, forces_and.mpr
      ⟨(forces_call3 fOPair _ _ _ _).mpr <| forces_fOPair_cOPair q a b,
       (forces_call3 fMemRel _ _ _ _).mpr (forces_fMemRel_iff.mpr (forcesMem_mono hq h))⟩⟩⟩
  rcases forces_ex.mp h q hq with ⟨r, hr, u, hu⟩
  rcases forces_and.mp hu with ⟨huo, hum⟩
  rw [forces_call3] at huo hum
  have heu : forcesEq r u (cOPair a b) := forces_fOPair_iff.mp huo
  exact ⟨r, hr, forcesMem_congr_left
    (forcesEq_cOPair_congr heu (forcesEq_refl c r))
    (forces_fMemRel_iff.mp hum)⟩

private lemma forcesMem_cSucc_iff {p : P} {z a : PName} :
    forcesMem p z (cSucc a) ↔
      ∀ q ≤ p, ∃ r ≤ q, forcesMem r z a ∨ forcesEq r z a := by
  cases a with
  | mk ι e c =>
    refine ⟨fun h q hq => ?_, fun h q hq => ?_⟩
    · rcases h q hq with ⟨r, hr, o, hrc, heq⟩
      cases o with
      | none => exact ⟨r, hr, Or.inr heq⟩
      | some i => exact ⟨r, hr, Or.inl fun s hs => ⟨s, le_rfl, i, le_trans hs hrc,
          forcesEq_mono hs heq⟩⟩
    · rcases h q hq with ⟨r, hr, hm | he⟩
      · rcases hm r le_rfl with ⟨s, hs, i, hsc, hse⟩
        exact ⟨s, le_trans hs hr, some i, hsc, hse⟩
      · exact ⟨r, hr, none, le_top, he⟩

private lemma forces_fIsSucc_cSucc (p : P) (a : PName) :
    forces p fIsSucc ![cSucc a, a] := by
  intro z q _
  let xs : Fin 3 → PName := Fin.snoc ![cSucc a, a] z
  have hL : forces q (memF &2 &0 ⟹ (memF &2 &1 ⊔ Term.bdEqual &2 &1)) xs := by
    intro r _ hm
    refine (@forces_or _ r (memF &2 &1) (Term.bdEqual &2 &1) xs).mpr fun s hs => ?_
    rcases forcesMem_cSucc_iff.mp (show forcesMem r z (cSucc a) from hm) s hs with
      ⟨t, ht, h1 | h2⟩
    · exact ⟨t, ht, Or.inl (show forcesMem t z a from h1)⟩
    · exact ⟨t, ht, Or.inr (show forcesEq t z a from h2)⟩
  have hR : forces q ((memF &2 &1 ⊔ Term.bdEqual &2 &1) ⟹ memF &2 &0) xs := by
    intro r _ hor
    change forcesMem r z (cSucc a)
    refine forcesMem_cSucc_iff.mpr fun s hs => ?_
    rcases (@forces_or _ r (memF &2 &1) (Term.bdEqual &2 &1) xs).mp hor s hs with
      ⟨t, ht, h1 | h2⟩
    · exact ⟨t, ht, Or.inl (show forcesMem t z a from h1)⟩
    · exact ⟨t, ht, Or.inr (show forcesEq t z a from h2)⟩
  exact fun h => h q le_rfl hL q le_rfl hR

private lemma forces_fIsSucc_iff {p : P} {s a : PName} :
    forces p fIsSucc ![s, a] ↔ forcesEq p s (cSucc a) := by
  have hu : forces p (call fIsSucc ![0, 1] ⟹ call fIsSucc ![2, 1] ⟹ Term.bdEqual &0 &2)
      ![s, a, cSucc a] :=
    forces_of_zfc_valid p _ _ fun M _ _ hz vs => by
      simp only [BoundedFormula.realize_imp, realize_call, vec2_comp, realize_fIsSucc hz]
      intro h₁ h₂; exact h₁.trans h₂.symm
  refine ⟨fun h => hu p le_rfl ((forces_call2 fIsSucc _ _ _).mpr h) p le_rfl
      ((forces_call2 fIsSucc _ _ _).mpr <| forces_fIsSucc_cSucc p a),
    fun heq => (forces_congr fIsSucc (p := p) fun ⟨i, hi⟩ => by
      rcases i with _ | _ | _ <;>
        [exact forcesEq_symm heq; exact forcesEq_refl _ p; omega]).mp
      (forces_fIsSucc_cSucc p a)⟩

private lemma forces_fIsOmega_cOmega (p : P) : forces p fIsOmega ![cOmega] := by
  have hind_om : forces p fIsInd ![cOmega] := by
    refine forces_and.mpr ⟨forces_ex.mpr fun q _ => ⟨q, le_rfl, cEmpty,
      forces_and.mpr ⟨forcesMem_cSet_self (f := cNat) q 0,
        (forces_call1 fIsZero _ _).mpr <| forces_fIsZero_cEmpty q⟩⟩, ?_⟩
    refine forall_mem_cSet fun n q _ => ?_
    exact forces_ex.mpr fun r _ => ⟨r, le_rfl, cNat (n + 1), forces_and.mpr
      ⟨forcesMem_cSet_self (f := cNat) r (n + 1),
       (forces_call2 fIsSucc _ _ _).mpr <| forces_fIsSucc_cSucc r (cNat n)⟩⟩
  refine forces_and.mpr ⟨(forces_call1 fIsInd _ _).mpr hind_om, ?_⟩
  intro w q _ hw
  rw [forces_call1] at hw
  rcases forces_and.mp hw with ⟨h0ex, hstep⟩
  have hmem_nat : ∀ n : ℕ, forcesMem q (cNat n) w := by
    intro n; induction n with
    | zero =>
      refine forcesMem_dense fun r hr => ?_
      rcases forces_ex.mp h0ex r hr with ⟨s, hs, z, hz⟩
      rcases forces_and.mp hz with ⟨hzw, hz0⟩
      rw [forces_call1] at hz0
      have hze : forcesEq s z cEmpty :=
        forcesEq_of_ext fun u t ht =>
          ⟨fun hu => False.elim (hz0 u t ht hu),
           fun hu => by rcases forcesMem_cSet.mp hu t le_rfl with ⟨_, _, e, _⟩; exact e.elim⟩
      exact ⟨s, hs, forcesMem_congr_left hze hzw⟩
    | succ n ih =>
      refine forcesMem_dense fun r hr => ?_
      rcases forces_ex.mp (hstep (cNat n) r hr (forcesMem_mono hr ih)) r le_rfl with
        ⟨s, hs, u, hu⟩
      rcases forces_and.mp hu with ⟨huw, hus⟩
      rw [forces_call2] at hus
      exact ⟨s, hs, forcesMem_congr_left (forces_fIsSucc_iff.mp hus) huw⟩
  refine forall_mem_cSet fun n r hr => forcesMem_mono hr (hmem_nat n)

private lemma forces_fIsOmega_eq {p : P} {w : PName} (h : forces p fIsOmega ![w]) :
    forcesEq p w cOmega := by
  have hu : forces p (call fIsOmega ![0] ⟹ call fIsOmega ![1] ⟹ Term.bdEqual &0 &1)
      ![w, cOmega] :=
    forces_of_zfc_valid p _ _ fun M _ _ hz vs => by
      simp only [BoundedFormula.realize_imp, realize_call, vec1_comp, realize_fIsOmega hz]
      intro h₁ h₂; exact h₁.trans h₂.symm
  exact hu p le_rfl ((forces_call1 fIsOmega _ _).mpr h) p le_rfl
    ((forces_call1 fIsOmega _ _).mpr <| forces_fIsOmega_cOmega p)

private lemma cNat_mem_of_lt {m n : ℕ} (h : m < n) (p : P) :
    forcesMem p (cNat m) (cNat n) := by
  induction n generalizing m p with
  | zero => omega
  | succ n ih =>
    refine forcesMem_cSucc_iff.mpr fun q _ => ⟨q, le_rfl, ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact Or.inl (ih hlt q)
    · exact Or.inr (forcesEq_refl _ q)

private lemma cNat_not_mem_self : ∀ (n : ℕ) (p : P), ¬ forcesMem p (cNat n) (cNat n)
  | 0, p, h => by
    rcases forcesMem_cSet.mp h p le_rfl with ⟨_, _, e, _⟩; exact e.elim
  | n + 1, p, h => by
    have htr : ∀ (k : ℕ) {z : PName} {q : P},
        forcesMem q z (cNat k) → ∀ u, ∀ r ≤ q, forcesMem r u z → forcesMem r u (cNat k) := by
      intro k; induction k with
      | zero =>
        intro z q hm _ _ _ _
        rcases forcesMem_cSet.mp hm q le_rfl with ⟨_, _, e, _⟩; exact e.elim
      | succ k ihk =>
        intro z q hm u r hr huz
        refine forcesMem_cSucc_iff.mpr fun s hs => ?_
        rcases forcesMem_cSucc_iff.mp hm s (le_trans hs hr) with ⟨t, ht, h1 | h2⟩
        · exact ⟨t, ht, Or.inl (ihk h1 u t le_rfl (forcesMem_mono (le_trans ht hs) huz))⟩
        · exact ⟨t, ht, Or.inl (forcesMem_congr_right h2
            (forcesMem_mono (le_trans ht hs) huz))⟩
    rcases forcesMem_cSucc_iff.mp h p le_rfl with ⟨r, _, h1 | h2⟩
    · exact cNat_not_mem_self n r
        (htr n h1 (cNat n) r le_rfl (cNat_mem_of_lt (Nat.lt_succ_self n) r))
    · exact cNat_not_mem_self n r
        (forcesMem_congr_right h2 (cNat_mem_of_lt (Nat.lt_succ_self n) r))

private lemma cNat_eq_iff {p : P} {m n : ℕ} :
    forcesEq p (cNat m) (cNat n) ↔ m = n := by
  refine ⟨fun h => ?_, fun h => h ▸ forcesEq_refl _ p⟩
  rcases lt_trichotomy m n with hlt | heq | hgt
  · exact False.elim (cNat_not_mem_self m p
      (forcesMem_congr_right (forcesEq_symm h) (cNat_mem_of_lt hlt p)))
  · exact heq
  · exact False.elim (cNat_not_mem_self n p
      (forcesMem_congr_right h (cNat_mem_of_lt hgt p)))

private lemma cNat_mem_iff {p : P} {m n : ℕ} :
    forcesMem p (cNat m) (cNat n) ↔ m < n := by
  refine ⟨fun h => ?_, fun h => cNat_mem_of_lt h p⟩
  induction n generalizing p with
  | zero =>
    rcases forcesMem_cSet.mp h p le_rfl with ⟨_, _, e, _⟩; exact e.elim
  | succ n ih =>
    rcases forcesMem_cSucc_iff.mp h p le_rfl with ⟨r, _, h1 | h2⟩
    · exact Nat.lt_succ_of_lt (ih h1)
    · exact (cNat_eq_iff.mp h2) ▸ Nat.lt_succ_self m

/-! ### Ground check-names for `Idx α` and the reverse-lex group `Grp α` -/

private def cIdx (α : Ordinal.{0}) : Idx α → PName :=
  WellFounded.fix (wellFounded_lt : WellFounded ((· < ·) : Idx α → Idx α → Prop))
    fun i rec => cSet (fun j : { k : Idx α // k < i } => rec j.1 j.2)

private lemma cIdx_eq (α : Ordinal.{0}) (i : Idx α) :
    cIdx α i = cSet (fun j : { k : Idx α // k < i } => cIdx α j.1) :=
  WellFounded.fix_eq (wellFounded_lt : WellFounded ((· < ·) : Idx α → Idx α → Prop)) _ i

private lemma suppBound_cIdx (α : Ordinal.{0}) (i : Idx α) : suppBound (cIdx α i) = 0 := by
  induction i using WellFoundedLT.induction with
  | ind i ih => rw [cIdx_eq]; exact suppBound_cSet _ fun j => ih j.1 j.2

private def cTheta (α : Ordinal.{0}) : PName :=
  cSet (cIdx α)

private lemma suppBound_cTheta (α : Ordinal.{0}) : suppBound (cTheta α) = 0 :=
  suppBound_cSet _ (suppBound_cIdx α)

private lemma cIdx_mem_of_lt {α : Ordinal.{0}} {j i : Idx α} (h : j < i) (p : P) :
    forcesMem p (cIdx α j) (cIdx α i) := by
  rw [cIdx_eq α i]; exact forcesMem_cSet_of_eq ⟨j, h⟩ (forcesEq_refl _ p)

private lemma cIdx_not_mem_self {α : Ordinal.{0}} (i : Idx α) :
    ∀ p : P, ¬ forcesMem p (cIdx α i) (cIdx α i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro p hm
    rw [cIdx_eq α i] at hm
    rcases forcesMem_cSet.mp hm p le_rfl with ⟨r, _, ⟨j, hji⟩, heq⟩
    rw [← cIdx_eq α i] at heq
    exact ih j hji r (forcesMem_congr_right heq (cIdx_mem_of_lt hji r))

private lemma cIdx_eq_iff {α : Ordinal.{0}} {p : P} {i j : Idx α} :
    forcesEq p (cIdx α i) (cIdx α j) ↔ i = j := by
  refine ⟨fun h => ?_, fun h => h ▸ forcesEq_refl _ p⟩
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact False.elim (cIdx_not_mem_self i p
      (forcesMem_congr_right (forcesEq_symm h) (cIdx_mem_of_lt hlt p)))
  · exact heq
  · exact False.elim (cIdx_not_mem_self j p
      (forcesMem_congr_right h (cIdx_mem_of_lt hgt p)))

private lemma cIdx_mem_iff {α : Ordinal.{0}} {p : P} {j i : Idx α} :
    forcesMem p (cIdx α j) (cIdx α i) ↔ j < i := by
  refine ⟨fun h => ?_, fun h => cIdx_mem_of_lt h p⟩
  rw [cIdx_eq α i] at h
  rcases forcesMem_cSet.mp h p le_rfl with ⟨_, _, ⟨k, hki⟩, heq⟩
  exact (cIdx_eq_iff.mp heq) ▸ hki

private lemma forces_fIsTrans_cIdx {α : Ordinal.{0}} (i : Idx α) (p : P) :
    forces p fIsTrans ![cIdx α i] := by
  rw [cIdx_eq α i]
  refine forall_mem_cSet fun ⟨j, hji⟩ q _ => ?_
  rw [cIdx_eq α j]
  refine forall_mem_cSet fun ⟨k, hkj⟩ r _ => ?_
  rw [← cIdx_eq α i]
  exact cIdx_mem_of_lt (lt_trans hkj hji) r

private lemma forces_fIsOrd_cTheta (α : Ordinal.{0}) (p : P) :
    forces p fIsOrd ![cTheta α] := by
  refine forces_and.mpr ⟨?_, ?_⟩
  · rw [forces_call1]
    refine forall_mem_cSet fun i q _ => ?_
    rw [cIdx_eq α i]
    refine forall_mem_cSet fun ⟨j, _⟩ r _ => forcesMem_cSet_self (f := cIdx α) r j
  · refine forall_mem_cSet fun i q _ => ?_
    exact (forces_call1 fIsTrans _ _).mpr <| forces_fIsTrans_cIdx i q

private lemma zero_lt_kap_ord (α : Ordinal.{0}) : (0 : Ordinal.{0}) < (kap α).ord := by
  rw [pos_iff_ne_zero]
  intro h
  have hc : kap α = 0 := by simpa [Cardinal.card_ord] using congrArg Ordinal.card h
  exact ne_of_gt (lt_trans Cardinal.aleph0_pos (aleph0_lt_kap α)) hc

private def zeroIdx (α : Ordinal.{0}) : Idx α :=
  (idxIso α).symm ⟨0, zero_lt_kap_ord α⟩

private lemma forcesEq_zeroIdx_cEmpty (α : Ordinal.{0}) (p : P) :
    forcesEq p (cIdx α (zeroIdx α)) cEmpty := by
  rw [cIdx_eq, cEmpty]
  refine forcesEq_cSet_ext (fun ⟨j, hj⟩ => False.elim ?_) (fun e => e.elim)
  have hj' : ((idxIso α) j).1 < ((idxIso α) (zeroIdx α)).1 := (idxIso α).lt_iff_lt.mpr hj
  simp only [zeroIdx, OrderIso.apply_symm_apply] at hj'
  exact not_lt_bot hj'

private lemma exists_gt_idx {α : Ordinal.{0}} (i : Idx α) : ∃ i' : Idx α, i < i' := by
  let β : Ordinal.{0} := ((idxIso α) i).1
  have hβ : β < (kap α).ord := ((idxIso α) i).2
  have hcard : β.card < kap α := Cardinal.lt_ord.mp hβ
  have hsucc_card : (Order.succ β).card < kap α := by
    rw [Order.succ_eq_add_one, Ordinal.card_add, Ordinal.card_one]
    by_cases hinf : Cardinal.aleph0 ≤ β.card
    · have h1le : (1 : Cardinal.{0}) ≤ β.card :=
        le_trans (le_of_lt (by norm_num : (1 : Cardinal.{0}) < Cardinal.aleph0)) hinf
      rwa [Cardinal.add_eq_left hinf h1le]
    · exact lt_trans (Cardinal.add_lt_aleph0 (lt_of_not_ge hinf) (by norm_num)) (aleph0_lt_kap α)
  have hsucc_lt : Order.succ β < (kap α).ord := by
    by_contra hge
    have hle := Ordinal.card_le_card (le_of_not_gt hge)
    rw [Cardinal.card_ord] at hle
    exact not_lt_of_ge hle hsucc_card
  refine ⟨(idxIso α).symm ⟨Order.succ β, hsucc_lt⟩, ?_⟩
  rw [← (idxIso α).lt_iff_lt, OrderIso.apply_symm_apply]
  exact Order.lt_succ β

private def encInt (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * z.natAbs else 2 * z.natAbs + 1

private lemma encInt_inj {z₁ z₂ : ℤ} (h : encInt z₁ = encInt z₂) : z₁ = z₂ := by
  unfold encInt at h
  split_ifs at h with h₁ h₂ h₂ <;> omega

private def cGrpElem (α : Ordinal.{0}) (g : Grp α) : PName :=
  cSet (fun x : g.support => cOPair (cIdx α x.1) (cNat (encInt (g x.1))))

private lemma suppBound_cGrpElem (α : Ordinal.{0}) (g : Grp α) :
    suppBound (cGrpElem α g) = 0 :=
  suppBound_cSet _ fun x => suppBound_cOPair (suppBound_cIdx α x.1) (suppBound_cNat _)

private lemma cGrpElem_eq_iff {α : Ordinal.{0}} {p : P} {g₁ g₂ : Grp α} :
    forcesEq p (cGrpElem α g₁) (cGrpElem α g₂) ↔ g₁ = g₂ := by
  refine ⟨fun h => Finsupp.ext fun i => ?_, fun h => h ▸ forcesEq_refl _ p⟩
  by_cases h₁ : i ∈ g₁.support
  · have hm : forcesMem p (cOPair (cIdx α i) (cNat (encInt (g₁ i)))) (cGrpElem α g₂) :=
      forcesMem_congr_right h (forcesMem_cSet_of_eq ⟨i, h₁⟩ (forcesEq_refl _ p))
    rcases forcesMem_cSet.mp hm p le_rfl with ⟨r, _, ⟨j, _⟩, heq⟩
    rcases forcesEq_cOPair_inj heq with ⟨hij, hval⟩
    cases cIdx_eq_iff.mp hij
    exact encInt_inj (cNat_eq_iff.mp hval)
  · by_cases h₂ : i ∈ g₂.support
    · have hm : forcesMem p (cOPair (cIdx α i) (cNat (encInt (g₂ i)))) (cGrpElem α g₁) :=
        forcesMem_congr_right (forcesEq_symm h) (forcesMem_cSet_of_eq ⟨i, h₂⟩ (forcesEq_refl _ p))
      rcases forcesMem_cSet.mp hm p le_rfl with ⟨r, _, ⟨j, _⟩, heq⟩
      rcases forcesEq_cOPair_inj heq with ⟨hij, hval⟩
      cases cIdx_eq_iff.mp hij
      exact (encInt_inj (cNat_eq_iff.mp hval)).symm
    · rw [Finsupp.notMem_support_iff.mp h₁, Finsupp.notMem_support_iff.mp h₂]

private def cGrp (α : Ordinal.{0}) : PName := cSet (cGrpElem α)
private def cZeroG (α : Ordinal.{0}) : PName := cGrpElem α 0

private def cAdd (α : Ordinal.{0}) : PName :=
  cSet (fun s : Grp α × Grp α =>
    cOPair (cOPair (cGrpElem α s.1) (cGrpElem α s.2)) (cGrpElem α (s.1 + s.2)))

private def cPos (α : Ordinal.{0}) : PName :=
  cSet (fun s : { g : Grp α // revLexPos g } => cGrpElem α s.1)

private def cDelta (α : Ordinal.{0}) : PName :=
  cSet (fun i : Idx α => cOPair (cIdx α i) (cGrpElem α (Finsupp.single i 1)))

private def gMax {α : Ordinal.{0}} (g : Grp α) (hg : g ≠ 0) : Idx α :=
  g.support.max' (Finsupp.support_nonempty_iff.mpr hg)

private def cSuppMax (α : Ordinal.{0}) : PName :=
  cSet (fun s : { g : Grp α // g ≠ 0 } => cOPair (cGrpElem α s.1) (cIdx α (gMax s.1 s.2)))

private lemma suppBound_cDelta (α : Ordinal.{0}) : suppBound (cDelta α) = 0 :=
  suppBound_cSet _ fun i => suppBound_cOPair (suppBound_cIdx α i) (suppBound_cGrpElem α _)

private lemma forces_cAdd_iff {α : Ordinal.{0}} {p : P} {a b c : Grp α} :
    forcesMem p (cOPair (cOPair (cGrpElem α a) (cGrpElem α b)) (cGrpElem α c)) (cAdd α) ↔
      a + b = c := by
  refine ⟨fun h => ?_, fun h => h ▸ forcesMem_cSet_of_eq (a, b) (forcesEq_refl _ p)⟩
  rcases forcesMem_cSet.mp h p le_rfl with ⟨_, _, ⟨a', b'⟩, heq⟩
  rcases forcesEq_cOPair_inj heq with ⟨hab, hc⟩
  rcases forcesEq_cOPair_inj hab with ⟨ha, hb⟩
  rw [cGrpElem_eq_iff.mp ha, cGrpElem_eq_iff.mp hb, cGrpElem_eq_iff.mp hc]

private lemma forces_cPos_iff {α : Ordinal.{0}} {p : P} {g : Grp α} :
    forcesMem p (cGrpElem α g) (cPos α) ↔ revLexPos g := by
  refine ⟨fun h => ?_, fun h => forcesMem_cSet_of_eq ⟨g, h⟩ (forcesEq_refl _ p)⟩
  rcases forcesMem_cSet.mp h p le_rfl with ⟨_, _, ⟨g', hg'⟩, heq⟩
  rwa [cGrpElem_eq_iff.mp heq]

private lemma forces_cDelta_eq {α : Ordinal.{0}} {p : P} {i : Idx α} {y : PName}
    (h : forcesMem p (cOPair (cIdx α i) y) (cDelta α)) :
    forcesEq p y (cGrpElem α (Finsupp.single i 1)) := by
  refine forcesEq_dense fun q hq => ?_
  rcases forcesMem_cSet.mp h q hq with ⟨r, hr, j, heq⟩
  rcases forcesEq_cOPair_inj heq with ⟨hij, hy⟩
  cases cIdx_eq_iff.mp hij
  exact ⟨r, hr, hy⟩

private lemma forces_cSuppMax_eq {α : Ordinal.{0}} {p : P} {g : Grp α} {y : PName}
    (h : forcesMem p (cOPair (cGrpElem α g) y) (cSuppMax α)) :
    ∃ hg : g ≠ 0, forcesEq p y (cIdx α (gMax g hg)) := by
  rcases forcesMem_cSet.mp h p le_rfl with ⟨_, _, ⟨g', hg'⟩, heq₀⟩
  have hgg : g = g' := cGrpElem_eq_iff.mp (forcesEq_cOPair_inj heq₀).1
  have hg : g ≠ 0 := hgg ▸ hg'
  refine ⟨hg, forcesEq_dense fun q hq => ?_⟩
  rcases forcesMem_cSet.mp h q hq with ⟨r, hr, ⟨g'', hg''⟩, heq⟩
  rcases forcesEq_cOPair_inj heq with ⟨hg1, hy⟩
  cases cGrpElem_eq_iff.mp hg1
  exact ⟨r, hr, hy⟩

private lemma gMax_single {α : Ordinal.{0}} (i : Idx α) :
    gMax (Finsupp.single i (1 : ℤ))
      (Finsupp.single_ne_zero.mpr one_ne_zero) = i := by
  have hne : Finsupp.single i (1 : ℤ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  apply le_antisymm
  · exact Finset.max'_le _ _ _ fun j hj =>
      le_of_eq (Finset.mem_singleton.mp (Finsupp.support_single_subset hj))
  · exact Finset.le_max' _ i (Finsupp.mem_support_iff.mpr (by simp))

private def wordStep {α : Ordinal.{0}} (acc : Grp α) (s : Idx α × Bool) : Grp α :=
  if s.2 then acc + Finsupp.single s.1 1 else acc - Finsupp.single s.1 1

private lemma wordPartial_exists {α : Ordinal.{0}} (g : Grp α) (b : Idx α)
    (hb : ∀ j ∈ g.support, j < b) :
    ∃ (n : ℕ) (w : Fin (n + 1) → Grp α),
      w 0 = 0 ∧ w (Fin.last n) = g ∧
      (∀ m : Fin (n + 1), ∀ j ∈ (w m).support, j < b) ∧
      (∀ m : ℕ, (hm : m < n) →
        ∃ j : Idx α, j < b ∧
          (w ⟨m, Nat.lt_succ_of_lt hm⟩ + Finsupp.single j 1 = w ⟨m + 1, Nat.succ_lt_succ hm⟩ ∨
           w ⟨m + 1, Nat.succ_lt_succ hm⟩ + Finsupp.single j 1 = w ⟨m, Nat.lt_succ_of_lt hm⟩)) := by
  rcases revLex_word_gen g b hb with ⟨l, hl_lt, hl_eq, _⟩
  let pref : ℕ → Grp α := fun m => (l.take m).foldl wordStep 0
  have hfold_eq : ∀ (xs : List (Idx α × Bool)) (a : Grp α),
      xs.foldl wordStep a =
        xs.foldl (fun acc s =>
          if s.2 then acc + Finsupp.single s.1 1 else acc - Finsupp.single s.1 1) a :=
    fun _ _ => rfl
  have hsupp : ∀ (xs : List (Idx α × Bool)) (a : Grp α),
      (∀ s ∈ xs, s.1 < b) → (∀ j ∈ a.support, j < b) →
      ∀ j ∈ (xs.foldl wordStep a).support, j < b := by
    intro xs; induction xs with
    | nil => intro a _ ha; exact ha
    | cons s xs ih =>
      intro a hxs ha
      refine ih (wordStep a s) (fun t ht => hxs t (List.mem_cons_of_mem _ ht)) fun j hj => ?_
      have hs : s.1 < b := hxs s List.mem_cons_self
      have hsub : j ∈ a.support ∪ (Finsupp.single s.1 (1 : ℤ)).support := by
        unfold wordStep at hj
        split_ifs at hj
        · exact Finsupp.support_add hj
        · exact Finsupp.support_sub hj
      rcases Finset.mem_union.mp hsub with hja | hjs
      · exact ha j hja
      · exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hjs)) ▸ hs
  refine ⟨l.length, fun m => pref m.1, rfl, ?_, ?_, ?_⟩
  · change (l.take l.length).foldl wordStep 0 = g
    rw [List.take_length, hfold_eq]; exact hl_eq
  · intro m j hj
    exact hsupp (l.take m.1) 0 (fun s hs => hl_lt s (List.mem_of_mem_take hs))
      (fun _ h0 => by simp at h0) j hj
  · intro m hm
    let s : Idx α × Bool := l[m]
    have htake : l.take (m + 1) = l.take m ++ [s] := List.take_succ_eq_append_getElem hm
    have hstep : pref (m + 1) = wordStep (pref m) s := by
      change (l.take (m + 1)).foldl wordStep 0 = _
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨s.1, hl_lt s (List.getElem_mem hm), ?_⟩
    change pref m + Finsupp.single s.1 1 = pref (m + 1) ∨
      pref (m + 1) + Finsupp.single s.1 1 = pref m
    rw [hstep]; unfold wordStep
    cases s.2
    · exact Or.inr (sub_add_cancel _ _)
    · exact Or.inl rfl

/-! ### Stage-`α` generic `Grp α`-torsor names and disjoint-shift invariance -/

private def singleQ (α : Ordinal.{0}) (g : Grp α) (b : Bool) : Q α := by
  classical
  refine ⟨fun h => if h = g then some b else none, ?_⟩
  have hsub : { h : Grp α | (if h = g then some b else none).isSome } ⊆ ({g} : Set (Grp α)) := by
    intro h hh
    by_cases he : h = g
    · exact he
    · change (if h = g then some b else none).isSome = true at hh
      rw [if_neg he] at hh; cases hh
  refine lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) ?_
  rw [Cardinal.mk_singleton]
  exact lt_trans (by norm_num : (1 : Cardinal.{0}) < Cardinal.aleph0) (aleph0_lt_kap α)

private lemma shiftQ_singleQ (α : Ordinal.{0}) (d g : Grp α) (b : Bool) :
    shiftQ d (singleQ α g b) = singleQ α (g + d) b := by
  classical
  refine Subtype.ext (funext fun h => ?_)
  change (if h - d = g then some b else none) = if h = g + d then some b else none
  by_cases he : h = g + d
  · rw [if_pos he, if_pos (by rw [he, add_sub_cancel_right])]
  · rw [if_neg he, if_neg (fun h' => he (by rw [← h', sub_add_cancel]))]

private def singleCond (α : Ordinal.{0}) (g : Grp α) (b : Bool) : P := by
  classical
  exact ⟨fun β => if h : β = α then h ▸ singleQ α g b else ⊤,
    Order.succ α,
    fun _ hβ => dif_neg (ne_of_gt (lt_of_lt_of_le (Order.lt_succ α) hβ))⟩

private lemma singleCond_at (α : Ordinal.{0}) (g : Grp α) (b : Bool) :
    (singleCond α g b).1 α = singleQ α g b := by
  classical
  change (if h : α = α then h ▸ singleQ α g b else ⊤) = singleQ α g b
  simp

private lemma singleCond_ne (α : Ordinal.{0}) (g : Grp α) (b : Bool)
    {β : Ordinal.{0}} (hβ : β ≠ α) :
    (singleCond α g b).1 β = ⊤ := by
  classical
  change (if h : β = α then h ▸ singleQ α g b else ⊤) = ⊤
  exact dif_neg hβ

private lemma shiftAlpha_at (α : Ordinal.{0}) (d : Grp α) :
    (shiftAlpha α d).1 α = d := by
  classical
  change (if h : α = α then h ▸ d else 0) = d
  simp

private lemma shiftAlpha_ne (α : Ordinal.{0}) (d : Grp α) {β : Ordinal.{0}} (hβ : β ≠ α) :
    (shiftAlpha α d).1 β = 0 := by
  classical
  change (if h : β = α then h ▸ d else 0) = 0
  exact dif_neg hβ

private lemma shiftP_singleCond (α : Ordinal.{0}) (d g : Grp α) (b : Bool) :
    shiftP (shiftAlpha α d) (singleCond α g b) = singleCond α (g + d) b := by
  refine Subtype.ext (funext fun β => ?_)
  by_cases hβ : β = α
  · subst hβ
    change shiftQ ((shiftAlpha β d).1 β) ((singleCond β g b).1 β) = (singleCond β (g + d) b).1 β
    rw [shiftAlpha_at, singleCond_at, singleCond_at, shiftQ_singleQ]
  · change shiftQ ((shiftAlpha α d).1 β) ((singleCond α g b).1 β) = (singleCond α (g + d) b).1 β
    rw [shiftAlpha_ne α d hβ, singleCond_ne α g b hβ, singleCond_ne α (g + d) b hβ, shiftQ_zero]

private def cBool (b : Bool) : PName :=
  if b then cNat 1 else cNat 0

private lemma suppBound_cBool (b : Bool) : suppBound (cBool b) = 0 := by
  cases b <;> exact suppBound_cNat _

private lemma cBool_eq_iff {p : P} {b₁ b₂ : Bool} :
    forcesEq p (cBool b₁) (cBool b₂) ↔ b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp [cBool, cNat_eq_iff]

private def tauName (α : Ordinal.{0}) (a : Grp α) : PName :=
  .mk (Grp α × Bool)
    (fun s => cOPair (cGrpElem α s.1) (cBool s.2))
    (fun s => singleCond α (s.1 + a) s.2)

private lemma shiftName_tauName (α : Ordinal.{0}) (d a : Grp α) :
    shiftName (shiftAlpha α d) (tauName α a) = tauName α (a + d) := by
  simp only [tauName, shiftName, PName.mk.injEq, heq_eq_eq, true_and]
  refine ⟨funext fun s => shiftName_eq_of_zero
      (suppBound_cOPair (suppBound_cGrpElem α s.1) (suppBound_cBool s.2)) _,
    funext fun s => by rw [shiftP_singleCond, add_assoc]⟩

private lemma pCompat_singleCond {α : Ordinal.{0}} {p : P} {g : Grp α} (b : Bool)
    (hnone : (p.1 α).1 g = none) : PCompat p (singleCond α g b) := by
  classical
  intro β
  by_cases hβ : β = α
  · subst hβ; rw [singleCond_at]
    intro h b₁ b₂ h₁ h₂
    change (if h = g then some b else none) = some b₂ at h₂
    by_cases he : h = g
    · subst he; rw [hnone] at h₁; cases h₁
    · rw [if_neg he] at h₂; cases h₂
  · rw [singleCond_ne α g b hβ]; intro _ _ _ _ h₂; cases h₂

private lemma tauName_free {α : Ordinal.{0}} {p : P} {a₁ a₂ : Grp α}
    (hne : a₁ ≠ a₂) : ¬ forcesEq p (tauName α a₁) (tauName α a₂) := by
  classical
  intro heq
  let D₁ : Set (Grp α) := { h : Grp α | h + a₁ ∈ qDom (p.1 α) }
  let D₂ : Set (Grp α) := { h : Grp α | h + a₂ ∈ qDom (p.1 α) }
  have hcard : ∀ a : Grp α, #{ h : Grp α | h + a ∈ qDom (p.1 α) } < kap α := fun a => by
    have he : #{ h : Grp α | h + a ∈ qDom (p.1 α) } = #(qDom (p.1 α)) :=
      Cardinal.mk_congr
        { toFun := fun x => ⟨x.1 + a, x.2⟩
          invFun := fun y => ⟨y.1 - a, by simp [y.2]⟩
          left_inv := fun x => Subtype.ext (add_sub_cancel_right x.1 a)
          right_inv := fun y => Subtype.ext (sub_add_cancel y.1 a) }
    rw [he]; exact (p.1 α).2
  have hD : #(D₁ ∪ D₂ : Set (Grp α)) < #(Grp α) := by
    rw [mk_grp α]
    exact lt_of_le_of_lt (Cardinal.mk_union_le D₁ D₂)
      (Cardinal.add_lt_of_lt (le_of_lt (aleph0_lt_kap α)) (hcard a₁) (hcard a₂))
  have hex : ∃ h : Grp α, h ∉ D₁ ∪ D₂ := by
    by_contra hall
    have hall' : ∀ h, h ∈ D₁ ∪ D₂ := fun h => by_contra fun hn => hall ⟨h, hn⟩
    have hle : #(Grp α) ≤ #(D₁ ∪ D₂ : Set (Grp α)) :=
      ⟨⟨fun h => ⟨h, hall' h⟩, fun _ _ e => congrArg Subtype.val e⟩⟩
    exact not_lt_of_ge hle hD
  rcases hex with ⟨h, hh⟩
  have hn₁ : (p.1 α).1 (h + a₁) = none := by
    cases hv : (p.1 α).1 (h + a₁) with
    | none => rfl
    | some v => exact False.elim (hh (Or.inl (by simp [D₁, qDom, hv])))
  have hn₂ : (p.1 α).1 (h + a₂) = none := by
    cases hv : (p.1 α).1 (h + a₂) with
    | none => rfl
    | some v => exact False.elim (hh (Or.inr (by simp [D₂, qDom, hv])))
  have hne_add : h + a₁ ≠ h + a₂ := fun e => hne (add_left_cancel e)
  let q₁ : P := infCompat p (singleCond α (h + a₁) true)
  have hc₁ : PCompat p (singleCond α (h + a₁) true) := pCompat_singleCond true hn₁
  have hq₁n : (q₁.1 α).1 (h + a₂) = none := by
    change ((p.1 α).1 (h + a₂)).or (((singleCond α (h + a₁) true).1 α).1 (h + a₂)) = none
    rw [hn₂, singleCond_at]
    change Option.or none (if h + a₂ = h + a₁ then some true else none) = none
    rw [if_neg (Ne.symm hne_add)]; rfl
  have hc₂ : PCompat q₁ (singleCond α (h + a₂) false) := pCompat_singleCond false hq₁n
  let q : P := infCompat q₁ (singleCond α (h + a₂) false)
  have hqp : q ≤ p := le_trans (infCompat_le_left hc₂) (infCompat_le_left hc₁)
  have hqt : q ≤ singleCond α (h + a₁) true :=
    le_trans (infCompat_le_left hc₂) (infCompat_le_right hc₁)
  have hqf : q ≤ singleCond α (h + a₂) false := infCompat_le_right hc₂
  rw [tauName, tauName, forcesEq] at heq
  rcases heq.1 (h, true) q hqp hqt q le_rfl with ⟨r, hr, ⟨h', b'⟩, hrc, hpair⟩
  rcases forcesEq_cOPair_inj hpair with ⟨hhh, hbb⟩
  cases cGrpElem_eq_iff.mp hhh
  cases cBool_eq_iff.mp hbb
  have hrt : (r.1 α).1 (h + a₂) = some true := by
    have h1 := hrc α (h + a₂) true
    rw [singleCond_at] at h1
    exact h1 (by change (if h + a₂ = h + a₂ then some true else none) = some true; simp)
  have hrf : (r.1 α).1 (h + a₂) = some false := by
    have h1 := (le_trans hr hqf) α (h + a₂) false
    rw [singleCond_at] at h1
    exact h1 (by change (if h + a₂ = h + a₂ then some false else none) = some false; simp)
  rw [hrt] at hrf; cases hrf

private lemma tauName_eq_iff {α : Ordinal.{0}} {p : P} {a₁ a₂ : Grp α} :
    forcesEq p (tauName α a₁) (tauName α a₂) ↔ a₁ = a₂ :=
  ⟨fun h => by_contra fun hne => tauName_free hne h, fun h => h ▸ forcesEq_refl _ p⟩

private def torsorName (α : Ordinal.{0}) : PName :=
  cSet (tauName α)

private def actName (α : Ordinal.{0}) : PName :=
  cSet (fun s : Grp α × Grp α =>
    cOPair (cOPair (cGrpElem α s.1) (tauName α s.2)) (tauName α (s.1 + s.2)))

private def relName (α : Ordinal.{0}) : PName :=
  cSet (fun s : { q : Grp α × Grp α // q.1 = q.2 ∨ revLexPos (q.2 - q.1) } =>
    cOPair (tauName α s.1.1) (tauName α s.1.2))

private def linOrdName (α : Ordinal.{0}) : PName :=
  cOPair (torsorName α) (relName α)

private lemma shift_torsorName (α : Ordinal.{0}) (d : Grp α) :
    forcesEq ⊤ (shiftName (shiftAlpha α d) (torsorName α)) (torsorName α) := by
  rw [torsorName, shiftName_cSet]
  exact forcesEq_cSet_ext
    (fun a => ⟨a + d, by rw [shiftName_tauName]; exact forcesEq_refl _ ⊤⟩)
    (fun b => ⟨b - d, by rw [shiftName_tauName, sub_add_cancel]; exact forcesEq_refl _ ⊤⟩)

private lemma shift_actName (α : Ordinal.{0}) (d : Grp α) :
    forcesEq ⊤ (shiftName (shiftAlpha α d) (actName α)) (actName α) := by
  rw [actName, shiftName_cSet]
  refine forcesEq_cSet_ext (fun ⟨g, a⟩ => ⟨(g, a + d), ?_⟩) (fun ⟨g, b⟩ => ⟨(g, b - d), ?_⟩)
  · simp only [shiftName_cOPair, shiftName_tauName,
      shiftName_eq_of_zero (suppBound_cGrpElem α g), add_assoc]
    exact forcesEq_refl _ ⊤
  · simp only [shiftName_cOPair, shiftName_tauName,
      shiftName_eq_of_zero (suppBound_cGrpElem α g), add_assoc, sub_add_cancel]
    exact forcesEq_refl _ ⊤

private lemma shift_relName (α : Ordinal.{0}) (d : Grp α) :
    forcesEq ⊤ (shiftName (shiftAlpha α d) (relName α)) (relName α) := by
  rw [relName, shiftName_cSet]
  refine forcesEq_cSet_ext
    (fun ⟨⟨a, b⟩, hab⟩ => ⟨⟨(a + d, b + d), ?_⟩, ?_⟩)
    (fun ⟨⟨a, b⟩, hab⟩ => ⟨⟨(a - d, b - d), ?_⟩, ?_⟩)
  · rcases hab with he | hpos
    · exact Or.inl (by dsimp at he ⊢; rw [he])
    · exact Or.inr (by rwa [add_sub_add_right_eq_sub])
  · simp only [shiftName_cOPair, shiftName_tauName]; exact forcesEq_refl _ ⊤
  · rcases hab with he | hpos
    · exact Or.inl (by dsimp at he ⊢; rw [he])
    · exact Or.inr (by rwa [sub_sub_sub_cancel_right])
  · simp only [shiftName_cOPair, shiftName_tauName, sub_add_cancel]; exact forcesEq_refl _ ⊤

private lemma shift_linOrdName (α : Ordinal.{0}) (d : Grp α) :
    forcesEq ⊤ (shiftName (shiftAlpha α d) (linOrdName α)) (linOrdName α) := by
  rw [linOrdName, shiftName_cOPair]
  exact forcesEq_cOPair_congr (shift_torsorName α d) (shift_relName α d)

private lemma forces_actName_iff {α : Ordinal.{0}} {p : P} {g a b : Grp α} :
    forcesMem p (cOPair (cOPair (cGrpElem α g) (tauName α a)) (tauName α b)) (actName α) ↔
      g + a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ forcesMem_cSet_of_eq (g, a) (forcesEq_refl _ p)⟩
  rcases forcesMem_cSet.mp h p le_rfl with ⟨_, _, ⟨g', a'⟩, heq⟩
  rcases forcesEq_cOPair_inj heq with ⟨hga, hb⟩
  rcases forcesEq_cOPair_inj hga with ⟨hg, ha⟩
  rw [cGrpElem_eq_iff.mp hg, tauName_eq_iff.mp ha, tauName_eq_iff.mp hb]

private lemma forces_relName_iff {α : Ordinal.{0}} {p : P} {a b : Grp α} :
    forcesMem p (cOPair (tauName α a) (tauName α b)) (relName α) ↔
      a = b ∨ revLexPos (b - a) := by
  refine ⟨fun h => ?_, fun h => forcesMem_cSet_of_eq ⟨(a, b), h⟩ (forcesEq_refl _ p)⟩
  rcases forcesMem_cSet.mp h p le_rfl with ⟨_, _, ⟨⟨a', b'⟩, hab⟩, heq⟩
  rcases forcesEq_cOPair_inj heq with ⟨ha, hb⟩
  rwa [tauName_eq_iff.mp ha, tauName_eq_iff.mp hb]

/-- `⊤` forces `fTorsorSetup` for the stage-`α` reverse-lex group `Grp α` and its generic torsor. -/
private lemma forces_fIsLinOrdPair_torsor (α : Ordinal.{0}) (p : P) :
    forces p fIsLinOrdPair ![torsorName α, relName α] := by
  have hmr : ∀ {n : ℕ} {q : P} (r a b : Fin n) (xs : Fin n → PName),
      forces q (call fMemRel ![r, a, b]) xs ↔
        forcesMem q (cOPair (xs a) (xs b)) (xs r) := fun r a b xs =>
    (forces_call3 fMemRel r a b xs).trans forces_fMemRel_iff
  refine forces_and.mpr ⟨forces_and.mpr ⟨forces_and.mpr ⟨forces_and.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact forall_mem_cSet fun s q _ => forces_ex.mpr fun r _ =>
      ⟨r, le_rfl, tauName α s.1.1, forces_and.mpr
        ⟨show forcesMem r (tauName α s.1.1) (torsorName α) from
          forcesMem_cSet_of_eq s.1.1 (forcesEq_refl _ r),
         forces_ex.mpr fun t _ => ⟨t, le_rfl, tauName α s.1.2, forces_and.mpr
           ⟨show forcesMem t (tauName α s.1.2) (torsorName α) from
             forcesMem_cSet_of_eq s.1.2 (forcesEq_refl _ t),
            (forces_call3 fOPair 2 3 4 _).mpr
             (forces_fOPair_cOPair t (tauName α s.1.1) (tauName α s.1.2))⟩⟩⟩⟩
  · exact forall_mem_cSet fun a q _ =>
      (hmr 1 2 2 _).mpr (forces_relName_iff.mpr (Or.inl rfl))
  · exact forall_mem_cSet fun a q _ => forall_mem_cSet fun b r _ =>
      fun s _ hab t _ hba => tauName_eq_iff.mpr <| by
        rcases forces_relName_iff.mp ((hmr _ _ _ _).mp hab) with rfl | h₁
        · rfl
        · rcases forces_relName_iff.mp ((hmr _ _ _ _).mp hba) with h₂ | h₂
          · exact h₂.symm
          · exact False.elim (revLexPos_neg_false h₁ (by simpa only [neg_sub] using h₂))
  · exact forall_mem_cSet fun a q _ => forall_mem_cSet fun b r _ =>
      forall_mem_cSet fun c s _ => fun t _ hab u _ hbc =>
        (hmr _ _ _ _).mpr <| forces_relName_iff.mpr <| by
          rcases forces_relName_iff.mp ((hmr _ _ _ _).mp hab) with rfl | h₁
          · exact forces_relName_iff.mp ((hmr _ _ _ _).mp hbc)
          · rcases forces_relName_iff.mp ((hmr _ _ _ _).mp hbc) with rfl | h₂
            · exact Or.inr h₁
            · exact Or.inr (by simpa only [sub_add_sub_cancel] using revLexPos_add h₂ h₁)
  · refine forall_mem_cSet fun a q _ => forall_mem_cSet fun b r _ =>
      forces_or.mpr fun s _ => ⟨s, le_rfl, ?_⟩
    rcases revLexPos_trichotomy (b - a) with h0 | hp | hn
    · exact Or.inl ((hmr _ _ _ _).mpr
        (forces_relName_iff.mpr (Or.inl (sub_eq_zero.mp h0).symm)))
    · exact Or.inl ((hmr _ _ _ _).mpr (forces_relName_iff.mpr (Or.inr hp)))
    · exact Or.inr ((hmr _ _ _ _).mpr (forces_relName_iff.mpr
        (Or.inr (by simpa only [neg_sub] using hn))))

private lemma forces_torsorSetup (α : Ordinal.{0}) :
    forces ⊤ fTorsorSetup
      ![cTheta α, cGrp α, cZeroG α, cAdd α, cPos α, cDelta α, cSuppMax α,
        torsorName α, actName α, relName α] := by
  have hcall : ∀ {r n : ℕ} {q : P} (ψ : LSet.BoundedFormula Empty r)
      (args : Fin r → Fin n) (xs : Fin n → PName),
      forces q (call ψ args) xs ↔ forces q ψ (xs ∘ args) :=
    fun {r n q} ψ args xs => forces_reindex ψ args q xs
  have hmb : ∀ {n : ℕ} {q : P} (a b c d : Fin n) (xs : Fin n → PName),
      forces q (call fMemBin ![a, b, c, d]) xs ↔
        forcesMem q (cOPair (cOPair (xs a) (xs b)) (xs c)) (xs d) := fun a b c d xs => by
    rw [hcall]
    have he : xs ∘ ![a, b, c, d] = ![xs a, xs b, xs c, xs d] := by
      ext ⟨i, hi⟩; rcases i with _ | _ | _ | _ | _ <;> [rfl; rfl; rfl; rfl; omega]
    rw [he]; exact forces_fMemBin_iff
  have hmr : ∀ {n : ℕ} {q : P} (r a b : Fin n) (xs : Fin n → PName),
      forces q (call fMemRel ![r, a, b]) xs ↔
        forcesMem q (cOPair (xs a) (xs b)) (xs r) := fun r a b xs => by
    rw [hcall]
    have he : xs ∘ ![r, a, b] = ![xs r, xs a, xs b] := by
      ext ⟨i, hi⟩; rcases i with _ | _ | _ | _ <;> [rfl; rfl; rfl; omega]
    rw [he]; exact forces_fMemRel_iff
  simp only [fTorsorSetup]
  refine forces_and.mpr ⟨forces_and.mpr ⟨forces_and.mpr ⟨forces_and.mpr
    ⟨forces_and.mpr ⟨forces_and.mpr ⟨?c1, ?c2⟩, ?c3⟩, ?c4⟩, ?c5⟩, ?c6⟩, ?c7⟩
  case c1 =>
    refine forces_and.mpr ⟨?_, forces_ex.mpr fun q _ => ⟨q, le_rfl, cEmpty, forces_and.mpr
      ⟨forcesMem_cSet_of_eq (zeroIdx α) (forcesEq_symm (forcesEq_zeroIdx_cEmpty α q)),
       by exact (forces_call1 fIsZero _ _).mpr <| forces_fIsZero_cEmpty q⟩⟩⟩
    exact (forces_call1 fIsOrd _ _).mpr <| forces_fIsOrd_cTheta α ⊤
  case c2 =>
    refine forces_and.mpr ⟨forces_and.mpr ⟨forces_and.mpr ⟨forces_and.mpr
      ⟨forces_and.mpr ⟨forcesMem_cSet_of_eq (0 : Grp α) (forcesEq_refl _ ⊤), ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · refine forall_mem_cSet fun a q _ => forall_mem_cSet fun b r _ =>
        forces_ex.mpr fun s _ => ⟨s, le_rfl, cGrpElem α (a + b), forces_and.mpr
          ⟨forces_and.mpr ⟨forcesMem_cSet_self (f := cGrpElem α) s (a + b),
            (hmb _ _ _ _ _).mpr (forces_cAdd_iff.mpr rfl)⟩, ?_⟩⟩
      intro d t _ hd
      have hmem := (hmb _ _ _ _ _).mp hd
      refine forcesEq_dense fun u hu => ?_
      rcases forcesMem_cSet.mp hmem u hu with ⟨v, hv, ⟨a', b'⟩, heq⟩
      rcases forcesEq_cOPair_inj heq with ⟨hab, hd'⟩
      rcases forcesEq_cOPair_inj hab with ⟨ha, hb⟩
      cases cGrpElem_eq_iff.mp ha; cases cGrpElem_eq_iff.mp hb
      exact ⟨v, hv, hd'⟩
    · refine forall_mem_cSet fun a q _ => (hmb _ _ _ _ _).mpr (forces_cAdd_iff.mpr (zero_add a))
    · refine forall_mem_cSet fun a q _ => forall_mem_cSet fun b r _ =>
        forall_mem_cSet fun c s _ => fun t _ h =>
          (hmb _ _ _ _ _).mpr (forces_cAdd_iff.mpr ((add_comm b a).trans (forces_cAdd_iff.mp
            ((hmb _ _ _ _ _).mp h))))
    · refine forall_mem_cSet fun a q _ => forall_mem_cSet fun b r _ =>
        forall_mem_cSet fun c s _ => forall_mem_cSet fun ab t _ =>
          forall_mem_cSet fun bc u _ => forall_mem_cSet fun abc v _ =>
            fun w₁ _ h₁ w₂ _ h₂ w₃ _ h₃ => by
              have e₁ : a + b = ab := forces_cAdd_iff.mp ((hmb _ _ _ _ _).mp h₁)
              have e₂ : b + c = bc := forces_cAdd_iff.mp ((hmb _ _ _ _ _).mp h₂)
              have e₃ : ab + c = abc := forces_cAdd_iff.mp ((hmb _ _ _ _ _).mp h₃)
              exact (hmb _ _ _ _ _).mpr (forces_cAdd_iff.mpr (by rw [← e₂, ← add_assoc, e₁, e₃]))
    · refine forall_mem_cSet fun a q _ => forces_ex.mpr fun r _ =>
        ⟨r, le_rfl, cGrpElem α (-a), forces_and.mpr
          ⟨forcesMem_cSet_self (f := cGrpElem α) r (-a),
           (hmb _ _ _ _ _).mpr (forces_cAdd_iff.mpr (add_neg_cancel a))⟩⟩
  case c3 =>
    refine forces_and.mpr ⟨forces_and.mpr ⟨forces_and.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact forall_mem_cSet fun s q _ => forcesMem_cSet_self (f := cGrpElem α) q s.1
    · intro q _ h0; exact revLexPos_zero_false (forces_cPos_iff.mp h0)
    · exact forall_mem_cSet fun a q _ => forall_mem_cSet fun b r _ =>
        forall_mem_cSet fun c s _ => fun t _ h => by
          have e : a.1 + b.1 = c := forces_cAdd_iff.mp ((hmb _ _ _ _ _).mp h)
          exact forces_cPos_iff.mpr (e ▸ revLexPos_add a.2 b.2)
    · refine forall_mem_cSet fun a q _ => forces_or.mpr fun r _ => ⟨r, le_rfl, ?_⟩
      rcases revLexPos_trichotomy a with rfl | hp | hn
      · exact Or.inl (forcesEq_refl _ r)
      · exact Or.inr (forces_or.mpr fun s _ => ⟨s, le_rfl, Or.inl (forces_cPos_iff.mpr hp)⟩)
      · exact Or.inr (forces_or.mpr fun s _ => ⟨s, le_rfl, Or.inr (forces_ex.mpr fun t _ =>
          ⟨t, le_rfl, cGrpElem α (-a), forces_and.mpr
            ⟨forces_cPos_iff.mpr hn,
             (hmb _ _ _ _ _).mpr (forces_cAdd_iff.mpr (add_neg_cancel a))⟩⟩)⟩)
  case c4 =>
    refine forces_and.mpr ⟨forces_and.mpr ⟨?_, ?_⟩, ?_⟩
    · refine forall_mem_cSet fun i q _ => forces_ex.mpr fun r _ =>
        ⟨r, le_rfl, cGrpElem α (Finsupp.single i 1), forces_and.mpr
          ⟨forces_and.mpr ⟨forces_and.mpr
            ⟨forces_cPos_iff.mpr (revLexPos_single i),
             (hmr _ _ _ _).mpr (forcesMem_cSet_of_eq i (forcesEq_refl _ r))⟩,
            (hmr _ _ _ _).mpr ?_⟩,
           fun y s _ hy => forces_cDelta_eq ((hmr _ _ _ _).mp hy)⟩⟩
      have hne : Finsupp.single i (1 : ℤ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
      exact forcesMem_cSet_of_eq ⟨Finsupp.single i 1, hne⟩
        (by simp only [gMax_single i]; exact forcesEq_refl _ r)
    · refine forall_mem_cSet fun g q _ => fun r _ hnz => ?_
      have hg : g ≠ 0 := fun e => hnz r le_rfl (e ▸ forcesEq_refl _ r)
      refine forces_ex.mpr fun s _ => ⟨s, le_rfl, cIdx α (gMax g hg), forces_and.mpr
        ⟨forces_and.mpr ⟨forcesMem_cSet_self (f := cIdx α) s (gMax g hg),
          (hmr _ _ _ _).mpr (forcesMem_cSet_of_eq ⟨g, hg⟩ (forcesEq_refl _ s))⟩,
         fun y t _ hy => (forces_cSuppMax_eq ((hmr _ _ _ _).mp hy)).2⟩⟩
    · refine forall_mem_cSet fun g q _ => fun r _ hnz => ?_
      have hg : g ≠ 0 := fun e => hnz r le_rfl (e ▸ forcesEq_refl _ r)
      refine forall_mem_cSet fun ng s _ => fun t _ hsum => ?_
      have hng : ng = -g :=
        eq_neg_of_add_eq_zero_right (forces_cAdd_iff.mp ((hmb _ _ _ _ _).mp hsum))
      subst hng
      refine forall_mem_cSet fun i u _ => fun v _ hgm => ?_
      have hi : i = gMax g hg :=
        cIdx_eq_iff.mp (forces_cSuppMax_eq ((hmr _ _ _ _).mp hgm)).2
      subst hi
      have hneg : -g ≠ 0 := neg_ne_zero.mpr hg
      have hmeq : gMax (-g) hneg = gMax g hg := by simp only [gMax, Finsupp.support_neg]
      exact (hmr _ _ _ _).mpr
        (forcesMem_cSet_of_eq ⟨-g, hneg⟩ (by rw [hmeq]; exact forcesEq_refl _ v))
  case c5 =>
    refine forall_mem_cSet fun g q _ => forall_mem_cSet fun j r _ =>
      forall_mem_cSet fun m s _ => fun t _ hgm u _ hjm d v _ hd => ?_
    have hg : g.1 ≠ 0 := fun e => revLexPos_zero_false (e ▸ g.2)
    have hm : m = gMax g.1 hg := cIdx_eq_iff.mp (forces_cSuppMax_eq ((hmr _ _ _ _).mp hgm)).2
    have hdeq : forcesEq v d (cGrpElem α (Finsupp.single j 1)) :=
      forces_cDelta_eq ((hmr _ _ _ _).mp hd)
    refine forall_mem_cSet fun diff w _ => fun x _ hdiff => ?_
    have hmem_add : forcesMem x
        (cOPair (cOPair (cGrpElem α diff) (cGrpElem α (Finsupp.single j 1))) (cGrpElem α g.1))
        (cAdd α) :=
      forcesMem_congr_left
        (forcesEq_cOPair_congr (forcesEq_cOPair_congr (forcesEq_refl _ x)
            (forcesEq_mono (le_trans ‹x ≤ w› ‹w ≤ v›) hdeq))
          (forcesEq_refl _ x))
        ((hmb _ _ _ _ _).mp hdiff)
    have hde : diff = g.1 - Finsupp.single j 1 :=
      eq_sub_of_add_eq (forces_cAdd_iff.mp hmem_add)
    refine forces_dense fun y hy => ?_
    rcases forces_or.mp hjm y (le_trans hy (le_trans ‹x ≤ w› (le_trans ‹w ≤ v› ‹v ≤ u›))) with
      ⟨z, hz, heq | hlt⟩
    · have hjle : j ≤ gMax g.1 hg := hm ▸ le_of_eq (cIdx_eq_iff.mp heq)
      rcases revLex_border_trichotomy g.2 ⟨Finsupp.support_nonempty_iff.mpr hg, hjle⟩ with
        h1 | h2 | ⟨h3, h3lt⟩
      · exact ⟨z, hz, forces_or.mpr fun z' _ => ⟨z', le_rfl,
          Or.inl (h1 ▸ forcesEq_symm (forcesEq_mono
            (le_trans ‹z' ≤ z› (le_trans hz (le_trans hy (le_trans ‹x ≤ w› ‹w ≤ v›)))) hdeq))⟩⟩
      · exact ⟨z, hz, forces_or.mpr fun z' _ => ⟨z', le_rfl, Or.inr (forces_or.mpr fun z'' _ =>
          ⟨z'', le_rfl, Or.inl (forces_cPos_iff.mpr (hde ▸ h2))⟩)⟩⟩
      · have hdnz : diff ≠ 0 := hde ▸ Finsupp.support_nonempty_iff.mp h3
        exact ⟨z, hz, forces_or.mpr fun z' _ => ⟨z', le_rfl, Or.inr (forces_or.mpr fun z'' _ =>
          ⟨z'', le_rfl, Or.inr (forces_and.mpr
            ⟨fun q' _ h0 => hdnz (cGrpElem_eq_iff.mp h0),
             forces_ex.mpr fun q' _ => ⟨q', le_rfl, cIdx α (gMax diff hdnz), forces_and.mpr
               ⟨cIdx_mem_of_lt (by simpa only [gMax, hde] using h3lt) q',
                (hmr _ _ _ _).mpr (forcesMem_cSet_of_eq ⟨diff, hdnz⟩ (forcesEq_refl _ q'))⟩⟩⟩)⟩)⟩⟩
    · have hjle : j ≤ gMax g.1 hg := hm ▸ le_of_lt (cIdx_mem_iff.mp hlt)
      rcases revLex_border_trichotomy g.2 ⟨Finsupp.support_nonempty_iff.mpr hg, hjle⟩ with
        h1 | h2 | ⟨h3, h3lt⟩
      · exact ⟨z, hz, forces_or.mpr fun z' _ => ⟨z', le_rfl,
          Or.inl (h1 ▸ forcesEq_symm (forcesEq_mono
            (le_trans ‹z' ≤ z› (le_trans hz (le_trans hy (le_trans ‹x ≤ w› ‹w ≤ v›)))) hdeq))⟩⟩
      · exact ⟨z, hz, forces_or.mpr fun z' _ => ⟨z', le_rfl, Or.inr (forces_or.mpr fun z'' _ =>
          ⟨z'', le_rfl, Or.inl (forces_cPos_iff.mpr (hde ▸ h2))⟩)⟩⟩
      · have hdnz : diff ≠ 0 := hde ▸ Finsupp.support_nonempty_iff.mp h3
        exact ⟨z, hz, forces_or.mpr fun z' _ => ⟨z', le_rfl, Or.inr (forces_or.mpr fun z'' _ =>
          ⟨z'', le_rfl, Or.inr (forces_and.mpr
            ⟨fun q' _ h0 => hdnz (cGrpElem_eq_iff.mp h0),
             forces_ex.mpr fun q' _ => ⟨q', le_rfl, cIdx α (gMax diff hdnz), forces_and.mpr
               ⟨cIdx_mem_of_lt (by simpa only [gMax, hde] using h3lt) q',
                (hmr _ _ _ _).mpr (forcesMem_cSet_of_eq ⟨diff, hdnz⟩ (forcesEq_refl _ q'))⟩⟩⟩)⟩)⟩⟩
  case c6 =>
    intro β q _ hβ
    refine forall_mem_cSet fun g r hr => fun s hs hgH om t ht hom => ?_
    rw [forces_call1] at hom
    have hom_eq : forcesEq t om cOmega := forces_fIsOmega_eq hom
    refine forces_dense fun u hu => ?_
    have hbound : ∃ (v : P) (hv : v ≤ u) (b : Idx α),
        (∀ j ∈ g.support, j < b) ∧ (∀ j : Idx α, j < b → forcesMem v (cIdx α j) β) := by
      rcases forces_or.mp hβ u
          (le_trans hu (le_trans ht (le_trans hs hr))) with ⟨v₁, hv₁, hβm | hβe⟩
      · rcases forcesMem_cSet.mp hβm v₁ le_rfl with ⟨v₂, hv₂, b, hβb⟩
        rcases forces_or.mp hgH v₂ (le_trans hv₂ (le_trans hv₁ (le_trans hu ht))) with
          ⟨v₃, hv₃, hg0 | hgm⟩
        · cases cGrpElem_eq_iff.mp hg0
          exact ⟨v₃, le_trans hv₃ (le_trans hv₂ hv₁), b, fun _ h0 => by simp at h0,
            fun j hjb => forcesMem_congr_right (forcesEq_symm (forcesEq_mono hv₃ hβb))
              (cIdx_mem_of_lt hjb v₃)⟩
        · rcases forces_ex.mp hgm v₃ le_rfl with ⟨v₄, hv₄, mx, hmx⟩
          rcases forces_and.mp hmx with ⟨hmxb, hmxg⟩
          rcases forces_cSuppMax_eq ((hmr _ _ _ _).mp hmxg) with ⟨hg, hmx_eq⟩
          have hlt : gMax g hg < b := cIdx_mem_iff.mp
            (forcesMem_congr_right (forcesEq_mono (le_trans hv₄ hv₃) hβb)
              (forcesMem_congr_left hmx_eq hmxb))
          exact ⟨v₄, le_trans hv₄ (le_trans hv₃ (le_trans hv₂ hv₁)), b,
            fun j hj => lt_of_le_of_lt (Finset.le_max' _ j hj) hlt,
            fun j hjb => forcesMem_congr_right
              (forcesEq_symm (forcesEq_mono (le_trans hv₄ hv₃) hβb))
              (cIdx_mem_of_lt hjb v₄)⟩
      · have htop : ∃ b : Idx α, ∀ j ∈ g.support, j < b := by
          by_cases hg : g = 0
          · subst hg; exact ⟨zeroIdx α, fun _ h0 => by simp at h0⟩
          · rcases exists_gt_idx (gMax g hg) with ⟨b, hb⟩
            exact ⟨b, fun j hj => lt_of_le_of_lt (Finset.le_max' _ j hj) hb⟩
        rcases htop with ⟨b, hb⟩
        exact ⟨v₁, hv₁, b, hb, fun j _ =>
          forcesMem_congr_right (forcesEq_symm hβe) (forcesMem_cSet_self (f := cIdx α) v₁ j)⟩
    rcases hbound with ⟨v, hv, b, hgb, hjb_mem⟩
    rcases wordPartial_exists g b hgb with ⟨n, w, hw0, hwn, hwsupp, hwstep⟩
    let wName : PName :=
      cSet (fun m : Fin (n + 1) => cOPair (cNat m.1) (cGrpElem α (w m)))
    have hw_eq : ∀ {q' : P} {m : Fin (n + 1)} {y : PName},
        forcesMem q' (cOPair (cNat m.1) y) wName → forcesEq q' y (cGrpElem α (w m)) := by
      intro q' m y hy
      refine forcesEq_dense fun r' hr' => ?_
      rcases forcesMem_cSet.mp hy r' hr' with ⟨s', hs', m', heq⟩
      rcases forcesEq_cOPair_inj heq with ⟨hmm, hy'⟩
      have hme : m = m' := Fin.ext (cNat_eq_iff.mp hmm)
      subst hme; exact ⟨s', hs', hy'⟩
    refine ⟨v, hv, forces_ex.mpr fun q₁ hq₁ => ⟨q₁, le_rfl, cNat n, forces_and.mpr
      ⟨forcesMem_congr_right
        (forcesEq_symm (forcesEq_mono (le_trans hq₁ (le_trans hv hu)) hom_eq))
        (forcesMem_cSet_self (f := cNat) q₁ n),
       forces_ex.mpr fun q₂ hq₂ => ⟨q₂, le_rfl, wName, forces_and.mpr
         ⟨forces_and.mpr ⟨forces_and.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩⟩⟩⟩⟩
    · intro x q₃ hq₃ hx
      refine forces_dense fun q₄' hq₄' => ?_
      have hmem_sn : forcesMem q₄' x (cNat (n + 1)) :=
        forcesMem_cSucc_iff.mpr fun q₅' hq₅' => forces_or.mp hx q₅' (le_trans hq₅' hq₄')
      have hnat_mem : ∀ (k : ℕ) {q' : P}, forcesMem q' x (cNat k) →
          ∃ r' ≤ q', ∃ m : Fin k, forcesEq r' x (cNat m.1) := by
        intro k; induction k with
        | zero =>
          intro q' hm
          rcases forcesMem_cSet.mp hm q' le_rfl with ⟨_, _, e, _⟩; exact e.elim
        | succ k ihk =>
          intro q' hm
          rcases forcesMem_cSucc_iff.mp hm q' le_rfl with ⟨r', hr', h1 | h2⟩
          · rcases ihk h1 with ⟨s', hs', m, hm'⟩
            exact ⟨s', le_trans hs' hr', m.castSucc, hm'⟩
          · exact ⟨r', hr', Fin.last k, h2⟩
      rcases hnat_mem (n + 1) hmem_sn with ⟨q₄, hq₄₀, m, hxm⟩
      have hq₄ : q₄ ≤ q₃ := le_trans hq₄₀ hq₄'
      refine ⟨q₄, hq₄₀, forces_ex.mpr fun q₅ hq₅ => ⟨q₅, le_rfl, cGrpElem α (w m),
        forces_and.mpr ⟨forces_and.mpr ⟨forces_and.mpr
          ⟨forcesMem_cSet_self (f := cGrpElem α) q₅ (w m),
           (hmr _ _ _ _).mpr (forcesMem_congr_left
             (forcesEq_cOPair_congr (forcesEq_symm (forcesEq_mono hq₅ hxm)) (forcesEq_refl _ q₅))
             (forcesMem_cSet_self (f := fun m : Fin (n + 1) =>
               cOPair (cNat m.1) (cGrpElem α (w m))) q₅ m))⟩,
          forces_or.mpr fun q₆ hq₆ => ⟨q₆, le_rfl, by
            by_cases hwm : w m = 0
            · exact Or.inl (by simp only [hwm, cZeroG]; exact forcesEq_refl _ q₆)
            · have hlt : gMax (w m) hwm < b :=
                hwsupp m _ (Finset.max'_mem (w m).support _)
              exact Or.inr (forces_ex.mpr fun q₇ hq₇ =>
                ⟨q₇, le_rfl, cIdx α (gMax (w m) hwm), forces_and.mpr
                  ⟨forcesMem_mono
                    (le_trans hq₇ (le_trans hq₆ (le_trans hq₅
                      (le_trans hq₄ (le_trans hq₃ (le_trans hq₂ hq₁))))))
                    (hjb_mem _ hlt),
                   (hmr _ _ _ _).mpr (forcesMem_cSet_of_eq ⟨w m, hwm⟩ (forcesEq_refl _ q₇))⟩⟩)⟩⟩,
         fun y q₆ hq₆ hy => hw_eq (forcesMem_congr_left
           (forcesEq_cOPair_congr (forcesEq_mono (le_trans hq₆ hq₅) hxm) (forcesEq_refl _ q₆))
           ((hmr _ _ _ _).mp hy))⟩⟩⟩
    · exact forces_ex.mpr fun q₃ _ => ⟨q₃, le_rfl, cEmpty, forces_and.mpr
        ⟨by exact (forces_call1 fIsZero _ _).mpr <| forces_fIsZero_cEmpty q₃,
         (hmr _ _ _ _).mpr (forcesMem_cSet_of_eq (0 : Fin (n + 1))
           (by simp only [Fin.val_zero, cNat, hw0, cZeroG]; exact forcesEq_refl _ q₃))⟩⟩
    · exact (hmr _ _ _ _).mpr (forcesMem_cSet_of_eq (Fin.last n)
        (by simp only [Fin.val_last, hwn]; exact forcesEq_refl _ q₂))
    · intro x q₃ hq₃ hxn sx q₄ hq₄ hsx vm q₅ hq₅ hvm vs q₆ hq₆ hvs
      refine forces_dense fun q₇ hq₇ => ?_
      have hnat_mem : ∀ (k : ℕ) {q' : P}, forcesMem q' x (cNat k) →
          ∃ r' ≤ q', ∃ m : ℕ, m < k ∧ forcesEq r' x (cNat m) := by
        intro k; induction k with
        | zero =>
          intro q' hm
          rcases forcesMem_cSet.mp hm q' le_rfl with ⟨_, _, e, _⟩; exact e.elim
        | succ k ihk =>
          intro q' hm
          rcases forcesMem_cSucc_iff.mp hm q' le_rfl with ⟨r', hr', h1 | h2⟩
          · rcases ihk h1 with ⟨s', hs', m, hmk, hm'⟩
            exact ⟨s', le_trans hs' hr', m, Nat.lt_succ_of_lt hmk, hm'⟩
          · exact ⟨r', hr', k, Nat.lt_succ_self k, h2⟩
      rcases hnat_mem n (forcesMem_mono
        (le_trans hq₇ (le_trans hq₆ (le_trans hq₅ hq₄))) hxn) with ⟨q₈, hq₈, m, hmn, hxm⟩
      rw [forces_call2] at hsx
      have hsx_eq : forcesEq q₈ sx (cNat (m + 1)) := by
        have h1 : forces q₈ fIsSucc ![sx, cNat m] :=
          (forces_congr fIsSucc (p := q₈) fun ⟨i, hi⟩ => by
            rcases i with _ | _ | _ <;>
              [exact forcesEq_refl _ q₈; exact hxm; omega]).mp
            (forces_mono (le_trans hq₈ (le_trans hq₇ (le_trans hq₆ hq₅))) hsx)
        exact forces_fIsSucc_iff.mp h1
      let fm : Fin (n + 1) := ⟨m, Nat.lt_succ_of_lt hmn⟩
      let fs : Fin (n + 1) := ⟨m + 1, Nat.succ_lt_succ hmn⟩
      have hvm_eq : forcesEq q₈ vm (cGrpElem α (w fm)) :=
        hw_eq (forcesMem_congr_left (forcesEq_cOPair_congr hxm (forcesEq_refl _ q₈))
          (forcesMem_mono (le_trans hq₈ (le_trans hq₇ hq₆)) ((hmr _ _ _ _).mp hvm)))
      have hvs_eq : forcesEq q₈ vs (cGrpElem α (w fs)) :=
        hw_eq (forcesMem_congr_left (forcesEq_cOPair_congr hsx_eq (forcesEq_refl _ q₈))
          (forcesMem_mono (le_trans hq₈ hq₇) ((hmr _ _ _ _).mp hvs)))
      rcases hwstep m hmn with ⟨j, hjb, hpl | hmi⟩
      · exact ⟨q₈, hq₈, forces_ex.mpr fun q₉ hq₉ => ⟨q₉, le_rfl, cIdx α j, forces_and.mpr
          ⟨forcesMem_mono
            (le_trans hq₉ (le_trans hq₈ (le_trans hq₇ (le_trans hq₆ (le_trans hq₅
              (le_trans hq₄ (le_trans hq₃ (le_trans hq₂ hq₁))))))))
            (hjb_mem j hjb),
           forces_ex.mpr fun q₁₀ hq₁₀ => ⟨q₁₀, le_rfl, cGrpElem α (Finsupp.single j 1),
             forces_and.mpr ⟨(hmr _ _ _ _).mpr (forcesMem_cSet_of_eq j (forcesEq_refl _ q₁₀)),
               forces_or.mpr fun q₁₁ hq₁₁ => ⟨q₁₁, le_rfl, Or.inl <| (hmb _ _ _ _ _).mpr <|
                 forcesMem_congr_left
                   (forcesEq_cOPair_congr
                     (forcesEq_cOPair_congr
                       (forcesEq_symm (forcesEq_mono (le_trans hq₁₁ (le_trans hq₁₀ hq₉)) hvm_eq))
                       (forcesEq_refl _ q₁₁))
                     (forcesEq_symm (forcesEq_mono (le_trans hq₁₁ (le_trans hq₁₀ hq₉)) hvs_eq)))
                   (forces_cAdd_iff.mpr hpl)⟩⟩⟩⟩⟩⟩
      · exact ⟨q₈, hq₈, forces_ex.mpr fun q₉ hq₉ => ⟨q₉, le_rfl, cIdx α j, forces_and.mpr
          ⟨forcesMem_mono
            (le_trans hq₉ (le_trans hq₈ (le_trans hq₇ (le_trans hq₆ (le_trans hq₅
              (le_trans hq₄ (le_trans hq₃ (le_trans hq₂ hq₁))))))))
            (hjb_mem j hjb),
           forces_ex.mpr fun q₁₀ hq₁₀ => ⟨q₁₀, le_rfl, cGrpElem α (Finsupp.single j 1),
             forces_and.mpr ⟨(hmr _ _ _ _).mpr (forcesMem_cSet_of_eq j (forcesEq_refl _ q₁₀)),
               forces_or.mpr fun q₁₁ hq₁₁ => ⟨q₁₁, le_rfl, Or.inr <| (hmb _ _ _ _ _).mpr <|
                 forcesMem_congr_left
                   (forcesEq_cOPair_congr
                     (forcesEq_cOPair_congr
                       (forcesEq_symm (forcesEq_mono (le_trans hq₁₁ (le_trans hq₁₀ hq₉)) hvs_eq))
                       (forcesEq_refl _ q₁₁))
                     (forcesEq_symm (forcesEq_mono (le_trans hq₁₁ (le_trans hq₁₀ hq₉)) hvm_eq)))
                   (forces_cAdd_iff.mpr hmi)⟩⟩⟩⟩⟩⟩
  case c7 =>
    refine forces_and.mpr ⟨forces_and.mpr ⟨forces_and.mpr ⟨forces_and.mpr
      ⟨forces_and.mpr ⟨forces_and.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact forces_ex.mpr fun q _ =>
        ⟨q, le_rfl, tauName α 0, forcesMem_cSet_self (f := tauName α) q 0⟩
    · refine forall_mem_cSet fun g q _ => forall_mem_cSet fun a r _ =>
        forces_ex.mpr fun s _ => ⟨s, le_rfl, tauName α (g + a), forces_and.mpr
          ⟨forces_and.mpr ⟨forcesMem_cSet_self (f := tauName α) s (g + a),
            (hmb _ _ _ _ _).mpr (forces_actName_iff.mpr rfl)⟩,
           fun y t _ hy => forcesEq_dense fun u hu => by
             rcases forcesMem_cSet.mp ((hmb _ _ _ _ _).mp hy) u hu with ⟨v, hv, ⟨g', a'⟩, heq⟩
             rcases forcesEq_cOPair_inj heq with ⟨hga, hy'⟩
             rcases forcesEq_cOPair_inj hga with ⟨hg, ha⟩
             cases cGrpElem_eq_iff.mp hg; cases tauName_eq_iff.mp ha
             exact ⟨v, hv, hy'⟩⟩⟩
    · exact forall_mem_cSet fun a q _ =>
        (hmb _ _ _ _ _).mpr (forces_actName_iff.mpr (zero_add a))
    · exact forall_mem_cSet fun g₁ q _ => forall_mem_cSet fun g₂ r _ =>
        forall_mem_cSet fun g₁₂ s _ => fun t _ hg =>
          forall_mem_cSet fun a u _ => forall_mem_cSet fun b v _ =>
            forall_mem_cSet fun c w _ => fun x _ h₁ y _ h₂ => by
              have eg : g₁ + g₂ = g₁₂ := forces_cAdd_iff.mp ((hmb _ _ _ _ _).mp hg)
              have e₁ : g₂ + a = b := forces_actName_iff.mp ((hmb _ _ _ _ _).mp h₁)
              have e₂ : g₁ + b = c := forces_actName_iff.mp ((hmb _ _ _ _ _).mp h₂)
              exact (hmb _ _ _ _ _).mpr (forces_actName_iff.mpr (by rw [← eg, add_assoc, e₁, e₂]))
    · exact forall_mem_cSet fun a q _ => forall_mem_cSet fun b r _ =>
        forces_ex.mpr fun s _ => ⟨s, le_rfl, cGrpElem α (b - a), forces_and.mpr
          ⟨forcesMem_cSet_self (f := cGrpElem α) s (b - a),
           (hmb _ _ _ _ _).mpr (forces_actName_iff.mpr (sub_add_cancel b a))⟩⟩
    · exact (forces_call2 fIsLinOrdPair _ _ _).mpr (forces_fIsLinOrdPair_torsor α ⊤)
    · refine forall_mem_cSet fun a q _ => forall_mem_cSet fun b r _ =>
        forces_and.mpr ⟨fun s _ hab => ?_, fun s _ hex => ?_⟩
      · refine forces_ex.mpr fun t _ => ⟨t, le_rfl, cGrpElem α (b - a), forces_and.mpr
          ⟨forces_and.mpr ⟨forcesMem_cSet_self (f := cGrpElem α) t (b - a),
            forces_or.mpr fun u _ => ⟨u, le_rfl, ?_⟩⟩,
           (hmb _ _ _ _ _).mpr (forces_actName_iff.mpr (sub_add_cancel b a))⟩⟩
        rcases forces_relName_iff.mp ((hmr _ _ _ _).mp hab) with rfl | hp
        · exact Or.inl (by simp only [sub_self, cZeroG]; exact forcesEq_refl _ u)
        · exact Or.inr (forces_cPos_iff.mpr hp)
      · refine forces_dense fun t ht => ?_
        rcases forces_ex.mp hex t ht with ⟨u, hu, gx, hgx⟩
        rcases forces_and.mp hgx with ⟨hgmp, hga⟩
        rcases forces_and.mp hgmp with ⟨hgm, hgp⟩
        rcases forcesMem_cSet.mp hgm u le_rfl with ⟨v, hv, g, hgg⟩
        have hga' : g + a = b := forces_actName_iff.mp <| forcesMem_congr_left
          (forcesEq_cOPair_congr (forcesEq_cOPair_congr hgg (forcesEq_refl _ v))
            (forcesEq_refl _ v))
          (forcesMem_mono hv ((hmb _ _ _ _ _).mp hga))
        have hgb : g = b - a := eq_sub_of_add_eq hga'
        rcases forces_or.mp hgp v hv with ⟨w, hw, h0 | hp⟩
        · have hg0 : g = 0 := cGrpElem_eq_iff.mp (forcesEq_trans
            (forcesEq_symm (forcesEq_mono hw hgg)) h0)
          exact ⟨w, le_trans hw (le_trans hv hu),
            (hmr _ _ _ _).mpr (forces_relName_iff.mpr (Or.inl (sub_eq_zero.mp (hgb ▸ hg0)).symm))⟩
        · have hpos : revLexPos g := forces_cPos_iff.mp
            (forcesMem_congr_left (forcesEq_mono hw hgg) hp)
          exact ⟨w, le_trans hw (le_trans hv hu),
            (hmr _ _ _ _).mpr (forces_relName_iff.mpr (Or.inr (hgb ▸ hpos)))⟩

/-! ### Disjoint-shift contradiction and main disproof -/

private lemma forces_existss :
    ∀ (k : ℕ) (φ : LSet.BoundedFormula Empty k) (p : P),
      forces p (existss k φ) Fin.elim0 ↔
        ∀ q ≤ p, ∃ r ≤ q, ∃ xs : Fin k → PName, forces r φ xs
  | 0, φ, p =>
    ⟨fun h q hq => ⟨q, le_rfl, Fin.elim0, forces_mono hq h⟩,
     fun h => forces_dense fun q hq => by
       rcases h q hq with ⟨r, hr, xs, hφ⟩
       exact ⟨r, hr, (Subsingleton.elim xs Fin.elim0) ▸ hφ⟩⟩
  | k + 1, φ, p => by
    simp only [existss, forces_existss k]
    refine ⟨fun h q hq => ?_, fun h q hq => ?_⟩
    · rcases h q hq with ⟨r, hr, ys, hys⟩
      rcases forces_ex.mp hys r le_rfl with ⟨s, hs, a, ha⟩
      exact ⟨s, le_trans hs hr, Fin.snoc ys a, ha⟩
    · rcases h q hq with ⟨r, hr, xs, hxs⟩
      exact ⟨r, hr, Fin.init xs, forces_ex.mpr fun s hs =>
        ⟨s, le_rfl, xs (Fin.last k), by simpa only [Fin.snoc_init_self] using forces_mono hs hxs⟩⟩

private lemma forces_of_zfc_imp3 {n : ℕ} {p : P}
    {φ₁ φ₂ φ₃ ψ : LSet.BoundedFormula Empty n} {xs : Fin n → PName}
    (hvalid : ∀ (M : Type) [LSet.Structure M] [Nonempty M], M ⊨ ZFC →
      ∀ vs : Fin n → M,
        φ₁.Realize Empty.elim vs → φ₂.Realize Empty.elim vs →
        φ₃.Realize Empty.elim vs → ψ.Realize Empty.elim vs)
    (h₁ : forces p φ₁ xs) (h₂ : forces p φ₂ xs) (h₃ : forces p φ₃ xs) :
    forces p ψ xs :=
  (forces_of_zfc_valid p (φ₁ ⟹ φ₂ ⟹ φ₃ ⟹ ψ) xs hvalid) p le_rfl h₁ p le_rfl h₂ p le_rfl h₃

private lemma forces_call_of_eq {r n : ℕ} {p : P} {ψ : LSet.BoundedFormula Empty r}
    (args : Fin r → Fin n) (xs : Fin n → PName) {zs : Fin r → PName}
    (heq : xs ∘ args = zs) (h : forces p ψ zs) : forces p (call ψ args) xs :=
  (forces_reindex ψ args p xs).mpr (heq.symm ▸ h)

private lemma forces_eq_env {n : ℕ} {p : P} {φ : LSet.BoundedFormula Empty n}
    {xs ys : Fin n → PName} (h : xs = ys) : forces p φ xs ↔ forces p φ ys :=
  h ▸ Iff.rfl

private lemma realize_eq_env {M : Type} [LSet.Structure M] {n : ℕ}
    {φ : LSet.BoundedFormula Empty n} {xs ys : Fin n → M} (h : xs = ys) :
    φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim ys :=
  h ▸ Iff.rfl

private lemma snoc_at_castAdd {X : Type*} {k m : ℕ} (w : Fin (k + m) → X) (x : X) (j : Fin k) :
    (Fin.snoc w x : Fin (k + (m + 1)) → X) (Fin.castAdd (m + 1) j) = w (Fin.castAdd m j) := by
  have he : (Fin.castAdd (m + 1) j : Fin (k + (m + 1))) = (Fin.castAdd m j).castSucc := by
    ext; rfl
  rw [he]; exact Fin.snoc_castSucc (α := fun _ => X) x w (Fin.castAdd m j)

private lemma snoc_at_lv_lt {X : Type*} {k m : ℕ} (w : Fin (k + m) → X) (x : X)
    (j : ℕ) (hj : j < m) (hj' : j < m + 1) :
    (Fin.snoc w x : Fin (k + (m + 1)) → X) (Fin.natAdd k ⟨j, hj'⟩) =
      w (Fin.natAdd k ⟨j, hj⟩) := by
  have he : (Fin.natAdd k (⟨j, hj'⟩ : Fin (m + 1)) : Fin (k + (m + 1))) =
      (Fin.natAdd k (⟨j, hj⟩ : Fin m)).castSucc := by
    ext; rfl
  rw [he]; exact Fin.snoc_castSucc (α := fun _ => X) x w (Fin.natAdd k ⟨j, hj⟩)

private lemma snoc_at_lv_last {X : Type*} {k m : ℕ} (w : Fin (k + m) → X) (x : X)
    (hm : m < m + 1) :
    (Fin.snoc w x : Fin (k + (m + 1)) → X) (Fin.natAdd k ⟨m, hm⟩) = x := by
  have he : (Fin.natAdd k (⟨m, hm⟩ : Fin (m + 1)) : Fin (k + (m + 1))) =
      Fin.last (k + m) := by
    ext; rfl
  rw [he]; exact Fin.snoc_last (α := fun _ => X) x w

private lemma addCases_natAdd {X : Type*} {k m : ℕ} (a : Fin k → X) (b : Fin m → X)
    (j : ℕ) (hj : j < m) :
    Fin.addCases (motive := fun _ => X) a b (Fin.natAdd k ⟨j, hj⟩) = b ⟨j, hj⟩ :=
  Fin.addCases_right (motive := fun _ => X) (⟨j, hj⟩ : Fin m)

private lemma split_addCases {X : Type*} {k m : ℕ} (w : Fin (k + m) → X) :
    w = Fin.addCases (fun j : Fin k => w (Fin.castAdd m j))
      (fun j : Fin m => w (Fin.natAdd k j)) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.addCases_left]
  · simp only [Fin.addCases_right]

private lemma forces_ap_to {k m r : ℕ} {p : P} {φ : LSet.BoundedFormula Empty (k + r)}
    {idx : Fin r → Fin (k + m)} {w : Fin (k + m) → PName}
    {a : Fin k → PName} {b : Fin r → PName}
    (ha : ∀ j : Fin k, w (Fin.castAdd m j) = a j)
    (hb : ∀ j : Fin r, w (idx j) = b j) :
    forces p (ap φ idx) w ↔ forces p φ (Fin.addCases a b) := by
  rw [forces_ap]
  refine forces_eq_env (funext fun i => ?_)
  exact Fin.addCases (fun j => by simp only [Fin.addCases_left, ha j])
    (fun j => by simp only [Fin.addCases_right, hb j]) i

private lemma realize_ap_to {M : Type} [LSet.Structure M] {k m r : ℕ}
    {φ : LSet.BoundedFormula Empty (k + r)}
    {idx : Fin r → Fin (k + m)} {w : Fin (k + m) → M}
    {a : Fin k → M} {b : Fin r → M}
    (ha : ∀ j : Fin k, w (Fin.castAdd m j) = a j)
    (hb : ∀ j : Fin r, w (idx j) = b j) :
    (ap φ idx).Realize Empty.elim w ↔ φ.Realize Empty.elim (Fin.addCases a b) := by
  have hw := split_addCases w
  have ha' : (fun j : Fin k => w (Fin.castAdd m j)) = a := funext ha
  rw [realize_eq_env hw, ha']
  exact ap_eval φ idx a (fun j : Fin m => w (Fin.natAdd k j)) b fun j => by
    rw [← hb j, congrFun hw (idx j), ha']

private lemma forces_memF_bv {n : ℕ} (p : P) (i j : Fin n) (xs : Fin n → PName) :
    forces p (memF (bv i) (bv j)) xs ↔ forcesMem p (xs i) (xs j) := Iff.rfl

private lemma forces_bdEqual_bv {n : ℕ} (p : P) (i j : Fin n) (xs : Fin n → PName) :
    forces p (Term.bdEqual (bv i) (bv j)) xs ↔ forcesEq p (xs i) (xs j) := Iff.rfl

private lemma vecCons_eq_of_ne {X : Type*} {n : ℕ} (z : X) {f g : Fin (n + 1) → X}
    (h : ∀ i : Fin (n + 1), i.1 ≠ n → f i = g i) :
    ∀ j : Fin (n + 2), j.1 ≠ n + 1 → Matrix.vecCons z f j = Matrix.vecCons z g j :=
  Fin.cases (fun _ => rfl) fun i hi => by
    simp only [Matrix.cons_val_succ]
    exact h i fun e => hi (congrArg Nat.succ e)

private lemma vec7_eq_except_last {X : Type*} (z₀ z₁ z₂ z₃ z₄ z₅ u v : X) :
    ∀ (j : Fin 7), j.1 ≠ 6 → ![z₀, z₁, z₂, z₃, z₄, z₅, u] j = ![z₀, z₁, z₂, z₃, z₄, z₅, v] j :=
  vecCons_eq_of_ne z₀ <| vecCons_eq_of_ne z₁ <| vecCons_eq_of_ne z₂ <|
    vecCons_eq_of_ne z₃ <| vecCons_eq_of_ne z₄ <| vecCons_eq_of_ne z₅ <|
      fun i hi => absurd (Nat.lt_one_iff.mp i.2) hi

private lemma addCases7_eq_except_last {X : Type*} {k : ℕ} (ps : Fin k → X)
    (z₀ z₁ z₂ z₃ z₄ z₅ u v : X) (i : Fin (k + 7)) (hi : i ≠ Fin.natAdd k (6 : Fin 7)) :
    Fin.addCases (motive := fun _ => X) ps ![z₀, z₁, z₂, z₃, z₄, z₅, u] i =
      Fin.addCases (motive := fun _ => X) ps ![z₀, z₁, z₂, z₃, z₄, z₅, v] i := by
  revert hi
  refine Fin.addCases (fun _ _ => by simp only [Fin.addCases_left]) (fun j hij => ?_) i
  simp only [Fin.addCases_right]
  exact vec7_eq_except_last z₀ z₁ z₂ z₃ z₄ z₅ u v j fun hj =>
    hij (congrArg (Fin.natAdd k) (Fin.ext hj))

private lemma forces_congr_sel7 {k : ℕ} {p : P} (φ_sel : LSet.BoundedFormula Empty (k + 7))
    (ps : Fin k → PName) (z₀ z₁ z₂ z₃ z₄ z₅ u v : PName) (huv : forcesEq p u v)
    (h : forces p φ_sel (Fin.addCases ps ![z₀, z₁, z₂, z₃, z₄, z₅, u])) :
    forces p φ_sel (Fin.addCases ps ![z₀, z₁, z₂, z₃, z₄, z₅, v]) := by
  refine (forces_congr φ_sel (p := p) fun i => ?_).mp h
  by_cases hi : i = Fin.natAdd k (6 : Fin 7)
  · rw [hi, Fin.addCases_right (motive := fun _ => PName) (6 : Fin 7),
      Fin.addCases_right (motive := fun _ => PName) (6 : Fin 7)]
    exact huv
  · rw [addCases7_eq_except_last ps z₀ z₁ z₂ z₃ z₄ z₅ u v i hi]
    exact forcesEq_refl _ p

private def idxTor (k : ℕ) : Fin 10 → Fin (k + 11) :=
  fun j => Fin.natAdd k ⟨j.1, Nat.lt_succ_of_lt j.2⟩

private def idxOp (k : ℕ) : Fin 3 → Fin (k + 11) :=
  ![Fin.natAdd k ⟨10, by omega⟩, Fin.natAdd k ⟨7, by omega⟩, Fin.natAdd k ⟨9, by omega⟩]

private def idxSel1 (k : ℕ) : Fin 7 → Fin (k + 12) :=
  ![Fin.natAdd k ⟨0, by omega⟩, Fin.natAdd k ⟨5, by omega⟩, Fin.natAdd k ⟨7, by omega⟩,
    Fin.natAdd k ⟨8, by omega⟩, Fin.natAdd k ⟨9, by omega⟩, Fin.natAdd k ⟨10, by omega⟩,
    Fin.natAdd k ⟨11, by omega⟩]

private def idxSel2 (k : ℕ) : Fin 7 → Fin (k + 13) :=
  ![Fin.natAdd k ⟨0, by omega⟩, Fin.natAdd k ⟨5, by omega⟩, Fin.natAdd k ⟨7, by omega⟩,
    Fin.natAdd k ⟨8, by omega⟩, Fin.natAdd k ⟨9, by omega⟩, Fin.natAdd k ⟨10, by omega⟩,
    Fin.natAdd k ⟨12, by omega⟩]

private lemma eval_idxTor {X : Type*} {k : ℕ} (ps : Fin k → X) (ys : Fin 11 → X) :
    (Fin.addCases ps ys : Fin (k + 11) → X) ∘ idxTor k =
      ![ys 0, ys 1, ys 2, ys 3, ys 4, ys 5, ys 6, ys 7, ys 8, ys 9] := by
  funext j
  change Fin.addCases (motive := fun _ => X) ps ys
    (Fin.natAdd k ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = _
  rw [addCases_natAdd]
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ => rfl
  | ⟨_ + 10, h⟩ => exact absurd h (by omega)

private lemma eval_idxOp {X : Type*} {k : ℕ} (ps : Fin k → X) (ys : Fin 11 → X) :
    (Fin.addCases ps ys : Fin (k + 11) → X) ∘ idxOp k = ![ys 10, ys 7, ys 9] := by
  funext j
  match j with
  | ⟨0, _⟩ => exact addCases_natAdd ps ys 10 (by omega)
  | ⟨1, _⟩ => exact addCases_natAdd ps ys 7 (by omega)
  | ⟨2, _⟩ => exact addCases_natAdd ps ys 9 (by omega)
  | ⟨_ + 3, h⟩ => exact absurd h (by omega)

private lemma eval_idxSel1 {X : Type*} {k : ℕ} (ps : Fin k → X) (ys : Fin 11 → X) (x : X) :
    ∀ j : Fin 7,
      (Fin.snoc (Fin.addCases ps ys : Fin (k + 11) → X) x : Fin (k + 12) → X) (idxSel1 k j) =
        ![ys 0, ys 5, ys 7, ys 8, ys 9, ys 10, x] j
  | ⟨0, _⟩ => (snoc_at_lv_lt _ x 0 (by omega) _).trans (addCases_natAdd ps ys 0 (by omega))
  | ⟨1, _⟩ => (snoc_at_lv_lt _ x 5 (by omega) _).trans (addCases_natAdd ps ys 5 (by omega))
  | ⟨2, _⟩ => (snoc_at_lv_lt _ x 7 (by omega) _).trans (addCases_natAdd ps ys 7 (by omega))
  | ⟨3, _⟩ => (snoc_at_lv_lt _ x 8 (by omega) _).trans (addCases_natAdd ps ys 8 (by omega))
  | ⟨4, _⟩ => (snoc_at_lv_lt _ x 9 (by omega) _).trans (addCases_natAdd ps ys 9 (by omega))
  | ⟨5, _⟩ => (snoc_at_lv_lt _ x 10 (by omega) _).trans (addCases_natAdd ps ys 10 (by omega))
  | ⟨6, _⟩ => snoc_at_lv_last (m := 11) _ x (by omega)
  | ⟨_ + 7, h⟩ => absurd h (by omega)

private lemma eval_idxSel2 {X : Type*} {k : ℕ} (ps : Fin k → X) (ys : Fin 11 → X) (x y : X) :
    ∀ j : Fin 7,
      (Fin.snoc (Fin.snoc (Fin.addCases ps ys : Fin (k + 11) → X) x : Fin (k + 12) → X) y :
        Fin (k + 13) → X) (idxSel2 k j) =
        ![ys 0, ys 5, ys 7, ys 8, ys 9, ys 10, y] j
  | ⟨0, _⟩ => (snoc_at_lv_lt _ y 0 (by omega) _).trans
      ((snoc_at_lv_lt _ x 0 (by omega) _).trans (addCases_natAdd ps ys 0 (by omega)))
  | ⟨1, _⟩ => (snoc_at_lv_lt _ y 5 (by omega) _).trans
      ((snoc_at_lv_lt _ x 5 (by omega) _).trans (addCases_natAdd ps ys 5 (by omega)))
  | ⟨2, _⟩ => (snoc_at_lv_lt _ y 7 (by omega) _).trans
      ((snoc_at_lv_lt _ x 7 (by omega) _).trans (addCases_natAdd ps ys 7 (by omega)))
  | ⟨3, _⟩ => (snoc_at_lv_lt _ y 8 (by omega) _).trans
      ((snoc_at_lv_lt _ x 8 (by omega) _).trans (addCases_natAdd ps ys 8 (by omega)))
  | ⟨4, _⟩ => (snoc_at_lv_lt _ y 9 (by omega) _).trans
      ((snoc_at_lv_lt _ x 9 (by omega) _).trans (addCases_natAdd ps ys 9 (by omega)))
  | ⟨5, _⟩ => (snoc_at_lv_lt _ y 10 (by omega) _).trans
      ((snoc_at_lv_lt _ x 10 (by omega) _).trans (addCases_natAdd ps ys 10 (by omega)))
  | ⟨6, _⟩ => snoc_at_lv_last (m := 12) _ y (by omega)
  | ⟨_ + 7, h⟩ => absurd h (by omega)

private def fChoiceGoal (k : ℕ) (φ_sel : LSet.BoundedFormula Empty (k + 7)) :
    LSet.BoundedFormula Empty (k + 11) :=
  ∃' (memF (bv (Fin.natAdd k (⟨11, by omega⟩ : Fin 12)))
        (bv (Fin.natAdd k (⟨7, by omega⟩ : Fin 12))) ⊓
    ap (m := 12) φ_sel (idxSel1 k) ⊓
    ∀' (ap (m := 13) φ_sel (idxSel2 k) ⟹
      Term.bdEqual (bv (Fin.natAdd k (⟨12, by omega⟩ : Fin 13)))
        (bv (Fin.natAdd k (⟨11, by omega⟩ : Fin 13)))))

private lemma zfc_choice_reflect_aux (k : ℕ)
    (φ_body : LSet.BoundedFormula Empty (k + 0))
    (φ_tor : LSet.BoundedFormula Empty 10)
    (φ_op : LSet.BoundedFormula Empty 3)
    (φ_sel : LSet.BoundedFormula Empty (k + 7))
    (M : Type) [LSet.Structure M] (hz : M ⊨ ZFC)
    (hmain : ∀ (mps : Fin k → M),
      φ_body.Realize Empty.elim (Fin.addCases mps Fin.elim0) →
      ∀ (y₀ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉ y₁₀ : M),
        φ_tor.Realize Empty.elim ![y₀, y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈, y₉] →
        y₁₀ = mOPair hz y₇ y₉ →
        ∃ x : M, mMem x y₇ ∧
          φ_sel.Realize Empty.elim (Fin.addCases mps ![y₀, y₅, y₇, y₈, y₉, y₁₀, x]) ∧
          ∀ y : M,
            φ_sel.Realize Empty.elim (Fin.addCases mps ![y₀, y₅, y₇, y₈, y₉, y₁₀, y]) → y = x)
    (hop_iff : ∀ a b c : M, φ_op.Realize Empty.elim ![a, b, c] → a = mOPair hz b c)
    (vs : Fin (k + 11) → M)
    (hb : (ap φ_body Fin.elim0).Realize Empty.elim vs)
    (ht : (call φ_tor (idxTor k)).Realize Empty.elim vs)
    (hl : (call φ_op (idxOp k)).Realize Empty.elim vs) :
    (fChoiceGoal k φ_sel).Realize Empty.elim vs := by
  let mps : Fin k → M := fun j => vs (Fin.castAdd 11 j)
  let ys : Fin 11 → M := fun j => vs (Fin.natAdd k j)
  have hvs : vs = Fin.addCases mps ys := split_addCases vs
  have hb' : φ_body.Realize Empty.elim (Fin.addCases mps Fin.elim0) :=
    (realize_ap_to (fun _ => rfl) fun j => j.elim0).mp hb
  have ht' : φ_tor.Realize Empty.elim
      ![ys 0, ys 1, ys 2, ys 3, ys 4, ys 5, ys 6, ys 7, ys 8, ys 9] := by
    have h1 := (realize_call φ_tor (idxTor k) (Fin.addCases mps ys)).mp ((realize_eq_env hvs).mp ht)
    rwa [eval_idxTor] at h1
  have hl' : ys 10 = mOPair hz (ys 7) (ys 9) := by
    have h1 := (realize_call φ_op (idxOp k) (Fin.addCases mps ys)).mp ((realize_eq_env hvs).mp hl)
    rw [eval_idxOp] at h1; exact hop_iff (ys 10) (ys 7) (ys 9) h1
  rcases hmain mps hb'
    (ys 0) (ys 1) (ys 2) (ys 3) (ys 4) (ys 5) (ys 6) (ys 7) (ys 8) (ys 9) (ys 10) ht' hl'
    with ⟨x, hxT, hxsel, hxuniq⟩
  refine (realize_eq_env hvs).mpr (BoundedFormula.realize_ex.mpr ⟨x, ?_⟩)
  refine BoundedFormula.realize_inf.mpr ⟨BoundedFormula.realize_inf.mpr ⟨?_, ?_⟩, fun y hysel => ?_⟩
  · rw [realize_memF]; simp only [termIdx_bv]
    have e1 := snoc_at_lv_last (Fin.addCases mps ys : Fin (k + 11) → M) x (by omega)
    have e2 := (snoc_at_lv_lt (Fin.addCases mps ys : Fin (k + 11) → M) x 7 (by omega)
      (by omega)).trans (addCases_natAdd mps ys 7 (by omega))
    rw [e1, e2]; exact hxT
  · exact (realize_ap_to (m := 12)
      (fun j => (snoc_at_castAdd _ x j).trans (Fin.addCases_left j))
      (eval_idxSel1 mps ys x)).mpr hxsel
  · have hsel' : φ_sel.Realize Empty.elim
        (Fin.addCases mps ![ys 0, ys 5, ys 7, ys 8, ys 9, ys 10, y]) :=
      (realize_ap_to (m := 13)
        (fun j => (snoc_at_castAdd _ y j).trans
          ((snoc_at_castAdd _ x j).trans (Fin.addCases_left j)))
        (eval_idxSel2 mps ys x y)).mp hysel
    rw [BoundedFormula.realize_bdEqual]; simp only [realize_bv]
    let w1 : Fin (k + 12) → M := Fin.snoc (Fin.addCases mps ys : Fin (k + 11) → M) x
    have e1 := snoc_at_lv_last w1 y (by omega)
    have e2 := (snoc_at_lv_lt w1 y 11 (by omega) (by omega)).trans
      (snoc_at_lv_last (Fin.addCases mps ys : Fin (k + 11) → M) x (by omega))
    exact e1.trans ((hxuniq y hsel').trans e2.symm)

private lemma forces_select_aux (k : ℕ)
    (φ_body : LSet.BoundedFormula Empty (k + 0))
    (φ_tor : LSet.BoundedFormula Empty 10)
    (φ_op : LSet.BoundedFormula Empty 3)
    (φ_sel : LSet.BoundedFormula Empty (k + 7))
    (hrefl : ∀ (M : Type) [LSet.Structure M], Nonempty M → M ⊨ ZFC → ∀ vs : Fin (k + 11) → M,
      (ap φ_body Fin.elim0).Realize Empty.elim vs →
      (call φ_tor (idxTor k)).Realize Empty.elim vs →
      (call φ_op (idxOp k)).Realize Empty.elim vs →
      (fChoiceGoal k φ_sel).Realize Empty.elim vs)
    (α : Ordinal.{0}) (p₀ : P) (ps : Fin k → PName) (ys : Fin 11 → PName)
    (hy7 : ys 7 = torsorName α)
    (hbody : forces p₀ φ_body (Fin.addCases ps Fin.elim0))
    (htor : forces p₀ φ_tor ![ys 0, ys 1, ys 2, ys 3, ys 4, ys 5, ys 6, ys 7, ys 8, ys 9])
    (hop : forces p₀ φ_op ![ys 10, ys 7, ys 9]) :
    ∃ (p₂ : P) (a : Grp α),
      forces p₂ φ_sel
        (Fin.addCases ps ![ys 0, ys 5, ys 7, ys 8, ys 9, ys 10, tauName α a]) ∧
      ∀ (y : PName) (q : P), q ≤ p₂ →
        forces q φ_sel (Fin.addCases ps ![ys 0, ys 5, ys 7, ys 8, ys 9, ys 10, y]) →
        forcesEq q y (tauName α a) := by
  let w0 : Fin (k + 11) → PName := Fin.addCases ps ys
  have h1 : forces p₀ (ap φ_body Fin.elim0) w0 :=
    (forces_ap_to (fun j => Fin.addCases_left j) fun j => j.elim0).mpr hbody
  have h2 : forces p₀ (call φ_tor (idxTor k)) w0 :=
    forces_call_of_eq (idxTor k) w0 (eval_idxTor ps ys) htor
  have h3 : forces p₀ (call φ_op (idxOp k)) w0 :=
    forces_call_of_eq (idxOp k) w0 (eval_idxOp ps ys) hop
  have hex : forces p₀ (fChoiceGoal k φ_sel) w0 := forces_of_zfc_imp3 hrefl h1 h2 h3
  unfold fChoiceGoal at hex
  rcases forces_ex.mp hex p₀ le_rfl with ⟨p₁, _, x₀, hx₀⟩
  rcases forces_and.mp hx₀ with ⟨hx₀12, hx₀U⟩
  rcases forces_and.mp hx₀12 with ⟨hx₀T, hx₀S⟩
  let w1 : Fin (k + 12) → PName := Fin.snoc w0 x₀
  have hx₀T' : forcesMem p₁ x₀ (torsorName α) := by
    have ht1 : forcesMem p₁ (w1 (Fin.natAdd k (⟨11, by omega⟩ : Fin 12)))
        (w1 (Fin.natAdd k (⟨7, by omega⟩ : Fin 12))) :=
      (forces_memF_bv p₁ _ _ w1).mp hx₀T
    have e1 : w1 (Fin.natAdd k (⟨11, by omega⟩ : Fin 12)) = x₀ :=
      snoc_at_lv_last w0 x₀ (by omega)
    have e2 : w1 (Fin.natAdd k (⟨7, by omega⟩ : Fin 12)) = torsorName α :=
      ((snoc_at_lv_lt w0 x₀ 7 (by omega) (by omega)).trans
        (addCases_natAdd ps ys 7 (by omega))).trans hy7
    rwa [e1, e2] at ht1
  rcases forcesMem_cSet.mp hx₀T' p₁ le_rfl with ⟨p₂, hp₂, a, hxa⟩
  have hsel_x₀ : forces p₂ φ_sel
      (Fin.addCases ps ![ys 0, ys 5, ys 7, ys 8, ys 9, ys 10, x₀]) :=
    (forces_ap_to (m := 12)
      (fun j => (snoc_at_castAdd w0 x₀ j).trans (Fin.addCases_left j))
      (eval_idxSel1 ps ys x₀)).mp (forces_mono hp₂ hx₀S)
  refine ⟨p₂, a,
    forces_congr_sel7 φ_sel ps (ys 0) (ys 5) (ys 7) (ys 8) (ys 9) (ys 10) x₀ (tauName α a)
      hxa hsel_x₀,
    fun y q hq hsy => ?_⟩
  let w2 : Fin (k + 13) → PName := Fin.snoc w1 y
  have hsy' : forces q (ap (m := 13) φ_sel (idxSel2 k)) w2 :=
    (forces_ap_to (m := 13)
      (fun j => (snoc_at_castAdd w1 y j).trans
        ((snoc_at_castAdd w0 x₀ j).trans (Fin.addCases_left j)))
      (eval_idxSel2 ps ys x₀ y)).mpr hsy
  have hu0 : forces q
      (Term.bdEqual (bv (Fin.natAdd k (⟨12, by omega⟩ : Fin 13)))
        (bv (Fin.natAdd k (⟨11, by omega⟩ : Fin 13)))) w2 :=
    hx₀U y q (le_trans hq hp₂) hsy'
  have hu1 : forcesEq q (w2 (Fin.natAdd k (⟨12, by omega⟩ : Fin 13)))
      (w2 (Fin.natAdd k (⟨11, by omega⟩ : Fin 13))) :=
    (forces_bdEqual_bv q _ _ w2).mp hu0
  have e1 : w2 (Fin.natAdd k (⟨12, by omega⟩ : Fin 13)) = y := snoc_at_lv_last w1 y (by omega)
  have e2 : w2 (Fin.natAdd k (⟨11, by omega⟩ : Fin 13)) = x₀ :=
    (snoc_at_lv_lt w1 y 11 (by omega) (by omega)).trans (snoc_at_lv_last w0 x₀ (by omega))
  rw [e1, e2] at hu1
  exact forcesEq_trans hu1 (forcesEq_mono hq hxa)

private lemma forces_select_torsor (k : ℕ)
    (φ_le : LSet.BoundedFormula Empty (k + 2))
    (φ_sys : LSet.BoundedFormula Empty (k + 3))
    (φ_iso : LSet.BoundedFormula Empty (k + 3))
    (α : Ordinal.{0}) (p₀ : P) (ps : Fin k → PName)
    (hbody : forces p₀ (fDirLimBody k φ_le φ_sys φ_iso) (Fin.addCases ps Fin.elim0)) :
    ∃ (p₂ : P) (a : Grp α),
      forces p₂ (fSelect k φ_iso)
        (Fin.addCases ps
          ![cTheta α, cDelta α, torsorName α, actName α, relName α, linOrdName α, tauName α a]) ∧
      ∀ (y : PName) (q : P), q ≤ p₂ →
        forces q (fSelect k φ_iso)
          (Fin.addCases ps
            ![cTheta α, cDelta α, torsorName α, actName α, relName α, linOrdName α, y]) →
        forcesEq q y (tauName α a) :=
  forces_select_aux k (fDirLimBody k φ_le φ_sys φ_iso) fTorsorSetup fOPair (fSelect k φ_iso)
    (fun M _ _ hz vs => zfc_choice_reflect_aux k
      (fDirLimBody k φ_le φ_sys φ_iso) fTorsorSetup fOPair (fSelect k φ_iso) M hz
      (zfc_surreal_torsor_choice k φ_le φ_sys φ_iso M hz)
      (fun a b c h => (realize_fOPair hz a b c).mp h) vs)
    α p₀ ps
    ![cTheta α, cGrp α, cZeroG α, cAdd α, cPos α, cDelta α, cSuppMax α,
      torsorName α, actName α, relName α, linOrdName α]
    rfl hbody
    (forces_mono (le_top : p₀ ≤ ⊤) (forces_torsorSetup α))
    (forces_fOPair_cOPair p₀ (torsorName α) (relName α))

private lemma forces_not_definesSurrealDirectLimit (k : ℕ)
    (φ_le : LSet.BoundedFormula Empty (k + 2))
    (φ_sys : LSet.BoundedFormula Empty (k + 3))
    (φ_iso : LSet.BoundedFormula Empty (k + 3)) :
    forces ⊤ (∼(definesSurrealDirectLimit k φ_le φ_sys φ_iso)) Fin.elim0 := by
  intro p _ hdef
  have heq_def : definesSurrealDirectLimit k φ_le φ_sys φ_iso =
      existss (k + 0) (fDirLimBody k φ_le φ_sys φ_iso) := rfl
  rw [heq_def, forces_existss] at hdef
  rcases hdef p le_rfl with ⟨p₀, _, xs₀, hbody⟩
  let ps : Fin k → PName := fun j => xs₀ (Fin.castAdd 0 j)
  have hxs₀ : xs₀ = Fin.addCases ps Fin.elim0 := by
    ext i
    refine Fin.addCases (fun j => (addCases_castAdd ps Fin.elim0 j).symm) (fun j => j.elim0) i
  rw [hxs₀] at hbody
  let α : Ordinal.{0} := ⨆ j : Fin k, suppBound (ps j)
  have hps_le : ∀ j : Fin k, suppBound (ps j) ≤ α :=
    fun j => le_ciSup (f := fun i : Fin k => suppBound (ps i)) Ordinal.bddAbove_of_small j
  -- Reflect `zfc_surreal_torsor_choice` into Kripke-Joyal forcing over `P`.
  rcases forces_select_torsor k φ_le φ_sys φ_iso α p₀ ps hbody with ⟨p₂, a, hsel_a, huniq_a⟩
  let selEnv : PName → Fin (k + 7) → PName := fun z =>
    Fin.addCases ps ![cTheta α, cDelta α, torsorName α, actName α, relName α, linOrdName α, z]
  -- Apply a disjoint stage-`α` single-coordinate shift `σ = shiftAlpha α (single i₀ 1)`.
  rcases exists_disjoint_coord (p₂.1 α) (p₂.1 α) with ⟨i₀, hcomp₀⟩
  let d : Grp α := Finsupp.single i₀ 1
  have hd_ne : d ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  let σ : Shift := shiftAlpha α d
  have hcomp : PCompat (shiftP σ p₂) p₂ := by
    intro β
    by_cases hβ : β = α
    · rw [hβ]
      change QCompat (shiftQ (σ.1 α) (p₂.1 α)) (p₂.1 α)
      rw [shiftAlpha_at]; exact hcomp₀
    · change QCompat (shiftQ (σ.1 β) (p₂.1 β)) (p₂.1 β)
      rw [shiftAlpha_ne α d hβ, shiftQ_zero]
      exact fun _ _ _ h₁ h₂ => Option.some.inj (h₁.symm.trans h₂)
  let q : P := infCompat (shiftP σ p₂) p₂
  have hq_sh : q ≤ shiftP σ p₂ := infCompat_le_left hcomp
  have hq_p₂ : q ≤ p₂ := infCompat_le_right hcomp
  have hsh_sel : forces q (fSelect k φ_iso) (fun i => shiftName σ (selEnv (tauName α a) i)) :=
    forces_mono hq_sh ((forces_shift (fSelect k φ_iso) σ p₂ _).mpr hsel_a)
  have hps_fix : ∀ j : Fin k, shiftName σ (ps j) = ps j := fun j =>
    shiftName_fix fun β hβ => shiftAlpha_ne α d (ne_of_lt (lt_of_lt_of_le hβ (hps_le j)))
  have hsel_ad : forces q (fSelect k φ_iso) (selEnv (tauName α (a + d))) := by
    refine (forces_congr (fSelect k φ_iso) (p := q) fun i => ?_).mp hsh_sel
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [selEnv, Fin.addCases_left, hps_fix j]; exact forcesEq_refl _ q
    · simp only [selEnv, Fin.addCases_right]
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
        (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun r => r.elim0)))))) j
      · change forcesEq q (shiftName σ (cTheta α)) (cTheta α)
        rw [shiftName_eq_of_zero (suppBound_cTheta α)]; exact forcesEq_refl _ q
      · change forcesEq q (shiftName σ (cDelta α)) (cDelta α)
        rw [shiftName_eq_of_zero (suppBound_cDelta α)]; exact forcesEq_refl _ q
      · exact forcesEq_mono le_top (shift_torsorName α d)
      · exact forcesEq_mono le_top (shift_actName α d)
      · exact forcesEq_mono le_top (shift_relName α d)
      · exact forcesEq_mono le_top (shift_linOrdName α d)
      · change forcesEq q (shiftName σ (tauName α a)) (tauName α (a + d))
        rw [shiftName_tauName]; exact forcesEq_refl _ q
  have heq_ad : forcesEq q (tauName α (a + d)) (tauName α a) :=
    huniq_a (tauName α (a + d)) q hq_p₂ hsel_ad
  have hne_ad : a + d ≠ a := fun e => hd_ne (add_left_cancel (e.trans (add_zero a).symm))
  exact tauName_free hne_ad heq_ad

end

end Mathoverflow434405

/-- No ZFC-definable (even with finitely many set parameters) directed system of order-embeddings
on the class of all linear orders has direct limit definably order-isomorphic to the surreal line
`⟨No, ≤⟩`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_434405.main) := by
  rintro ⟨k, φ_le, φ_sys, φ_iso, hall⟩
  rcases Mathoverflow434405.exists_countable_model ⊤
      (∼(OMA.S_mo_434405.definesSurrealDirectLimit k φ_le φ_sys φ_iso)) Fin.elim0
      (Mathoverflow434405.forces_not_definesSurrealDirectLimit k φ_le φ_sys φ_iso) with
    ⟨M, str, hne, vs, hzfc, hnot⟩
  have hmod : @FirstOrder.Language.Sentence.Realize OMA.S_mo_434405.LSet M str
      (OMA.S_mo_434405.definesSurrealDirectLimit k φ_le φ_sys φ_iso) :=
    @hall M str hne hzfc
  have hreal : @FirstOrder.Language.BoundedFormula.Realize OMA.S_mo_434405.LSet M str Empty 0
      (OMA.S_mo_434405.definesSurrealDirectLimit k φ_le φ_sys φ_iso) Empty.elim vs := by
    let _ : OMA.S_mo_434405.LSet.Structure M := str
    unfold FirstOrder.Language.Sentence.Realize FirstOrder.Language.Formula.Realize at hmod
    rwa [Subsingleton.elim (default : Empty → M) Empty.elim,
      Subsingleton.elim (default : Fin 0 → M) vs] at hmod
  exact hnot hreal
