import OMAStatements.S_mo_479147

open scoped BigOperators
open Finset PowerSeries OMA.S_mo_479147

namespace OMA

abbrev PT (m : ℕ) := {p // p ∈ planeTrees m}
lemma plane_prop {m : ℕ} (p : PT m) : p.val 0 = 0 ∧ Monotone p.val ∧ ∀ x, x ≠ 0 → p.val x < x := by
  simpa [planeTrees] using p.property

abbrev Iso {m : ℕ} (p q : ParentMap m) := {e // preservesParents p q e}
noncomputable instance {m : ℕ} (p q : ParentMap m) : Fintype (Iso p q) := Fintype.ofFinite _
def Iso.id {m : ℕ} (p : ParentMap m) : Iso p p := ⟨Equiv.refl _, rfl, fun _ => rfl⟩
def Iso.symm {m : ℕ} {p q : ParentMap m} (e : Iso p q) : Iso q p :=
  ⟨e.val.symm, e.val.symm_apply_eq.mpr e.property.1.symm,
    fun x => e.val.symm_apply_eq.mpr (by rw [e.property.2, Equiv.apply_symm_apply])⟩
def Iso.trans {m : ℕ} {p q t : ParentMap m} (e : Iso p q) (f : Iso q t) : Iso p t :=
  ⟨e.val.trans f.val, by simp [e.property.1, f.property.1], fun x => by simp [e.property.2, f.property.2]⟩

abbrev Kids {m : ℕ} (p : ParentMap m) (v : Fin (m+1)) := {w : Fin (m+1) // w ≠ 0 ∧ p w = v}
noncomputable instance {m : ℕ} (p : ParentMap m) (v : Fin (m+1)) : Fintype (Kids p v) := Fintype.ofFinite _
lemma kids_card {m : ℕ} (p : ParentMap m) (v : Fin (m+1)) : Fintype.card (Kids p v) = childCount p v := by
  classical
  exact Fintype.card_of_subtype (univ.filter fun w => w ≠ 0 ∧ p w = v) (by simp)

abbrev Ranks {m : ℕ} (p : ParentMap m) := ∀ v, Kids p v ≃ Fin (Fintype.card (Kids p v))
lemma ranks_card {m : ℕ} (p : ParentMap m) : Fintype.card (Ranks p) = ∏ v, (childCount p v).factorial := by
  classical
  unfold Ranks
  rw [Fintype.card_pi]
  apply prod_congr rfl
  intro v hv
  let e := Fintype.equivFin (Kids p v)
  let E : (Kids p v ≃ Fin (Fintype.card (Kids p v))) ≃ Equiv.Perm (Kids p v) :=
    ⟨fun f => f.trans e.symm, fun σ => σ.trans e, fun f => by ext; simp, fun σ => by ext; simp⟩
  rw [Fintype.card_congr E, Fintype.card_perm, kids_card]

def kidIso {m : ℕ} {p q : ParentMap m} (e : Iso p q) (v : Fin (m+1)) : Kids p v ≃ Kids q (e.val v) where
  toFun x := ⟨e.val x.val, fun h => x.property.1 (e.val.injective (h.trans e.property.1.symm)), by rw [← e.property.2, x.property.2]⟩
  invFun x := ⟨e.val.symm x.val, fun h => x.property.1 ((e.val.symm_apply_eq.mp h).trans e.property.1),
    e.val.injective (by rw [e.property.2, Equiv.apply_symm_apply, x.property.2])⟩
  left_inv x := Subtype.ext (e.val.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.val.apply_symm_apply x.val)

noncomputable def ranksOf {m : ℕ} {p q : ParentMap m} (e : Iso p q) : Ranks p :=
  fun v => (kidIso e v).trans (Fintype.orderIsoFinOfCardEq _ (Fintype.card_congr (kidIso e v).symm)).symm.toEquiv

lemma ranksOf_le {m : ℕ} {p q : ParentMap m} (e : Iso p q) {v : Fin (m+1)} (x y : Kids p v) :
    ranksOf e v x ≤ ranksOf e v y ↔ e.val x.val ≤ e.val y.val := by
  unfold ranksOf
  exact OrderIso.le_iff_le _

lemma ordered_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (h : Monotone e) : e = Equiv.refl _ := by
  apply Equiv.ext
  intro x
  have h1 : StrictMono e := h.strictMono_of_injective e.injective
  have h2 : StrictMono e.symm := by
    intro a b hab
    apply lt_of_not_ge
    intro H
    have := h H
    simp at this
    exact hab.not_ge this
  have H := h2.id_le x
  exact le_antisymm ((h H).trans_eq (e.apply_symm_apply x)) (h1.id_le x)

lemma rank_same {m : ℕ} {p : ParentMap m} (ρ σ : Ranks p)
    (h : ∀ v (x y : Kids p v), ρ v x ≤ ρ v y ↔ σ v x ≤ σ v y) : ρ = σ := by
  funext v
  have H : (ρ v).symm.trans (σ v) = Equiv.refl _ := ordered_perm _ (by
    intro x y hxy
    exact (h _ ((ρ v).symm x) ((ρ v).symm y)).mp (by simpa))
  apply Equiv.ext
  intro x
  have e := DFunLike.congr_fun H (ρ v x)
  simpa using e.symm

lemma iso_unique {m : ℕ} (p q : PT m) (e : Iso p.val q.val)
    (hlocal : ∀ v (x y : Kids p.val v), x.val ≤ y.val → e.val x.val ≤ e.val y.val) : e.val = Equiv.refl _ := by
  apply ordered_perm
  suffices H : ∀ y x, x ≤ y → e.val x ≤ e.val y from fun x y h => H y x h
  intro y
  induction y using (measure Fin.val).wf.induction with
  | h y ih =>
    intro x h
    by_cases hx : x = 0
    · simp [hx, e.property.1]
    have hy : y ≠ 0 := fun he => hx (Fin.le_zero_iff.mp (he ▸ h))
    have H := (plane_prop p).2.1 h
    rcases H.eq_or_lt with hh | hh
    · exact hlocal _ ⟨x, hx, rfl⟩ ⟨y, hy, hh.symm⟩ h
    · have h' : e.val (p.val x) < e.val (p.val y) := lt_of_le_of_ne
        (ih _ ((plane_prop p).2.2 y hy) _ hh.le) (fun h => hh.ne (e.val.injective h))
      rw [e.property.2, e.property.2] at h'
      exact ((plane_prop q).2.1.reflect_lt h').le

noncomputable def digit {m : ℕ} {p : ParentMap m} (ρ : Ranks p) (x : Fin (m+1)) : ℕ := by
  classical
  exact if h : x = 0 then 0 else (ρ (p x) ⟨x, h, rfl⟩).val + 1
lemma digit_bound {m : ℕ} {p : ParentMap m} (ρ : Ranks p) (x : Fin (m+1)) : digit ρ x < m+2 := by
  classical
  have hc : Fintype.card (Kids p (p x)) ≤ m+1 := by
    simpa using Fintype.card_le_of_injective (f := (Subtype.val : Kids p (p x) → Fin (m+1))) Subtype.val_injective
  unfold digit
  split
  · omega
  · have := (ρ (p x) ⟨x, by assumption, rfl⟩).isLt
    omega
lemma digit_pos {m : ℕ} {p : ParentMap m} (ρ : Ranks p) {x : Fin (m+1)} (h : x ≠ 0) : 0 < digit ρ x := by
  classical
  simp [digit, h]
lemma digit_kid {m : ℕ} {p : ParentMap m} (ρ : Ranks p) {v : Fin (m+1)} (z : Kids p v) :
    digit ρ z.val = (ρ v z).val + 1 := by
  classical
  obtain ⟨z, hz, rfl⟩ := z
  simp [digit, hz]
lemma digit_inj {m : ℕ} {p : ParentMap m} (ρ : Ranks p) (x y : Fin (m+1)) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : p x = p y) (ha : digit ρ x = digit ρ y) : x = y := by
  let z : Kids p (p x) := ⟨y, hy, h.symm⟩
  rw [digit_kid ρ ⟨x,hx,rfl⟩, digit_kid ρ z] at ha
  have he : ρ (p x) ⟨x,hx,rfl⟩ = ρ (p x) z := Fin.ext (Nat.add_right_cancel ha)
  exact congrArg Subtype.val ((ρ _).injective he)

noncomputable def bc {m : ℕ} (p : PT m) (ρ : Ranks p.val) (x : Fin (m+1)) : ℕ := by
  classical
  exact if h : x = 0 then 0 else (m+2) * bc p ρ (p.val x) + digit ρ x
termination_by x.val
decreasing_by exact (plane_prop p).2.2 x h

lemma bc_root {m : ℕ} (p : PT m) (ρ : Ranks p.val) : bc p ρ 0 = 0 := by rw [bc]; simp
lemma bc_next {m : ℕ} (p : PT m) (ρ : Ranks p.val) {x : Fin (m+1)} (h : x ≠ 0) :
    bc p ρ x = (m+2) * bc p ρ (p.val x) + digit ρ x := by rw [bc]; simp [h]
lemma bc_div {m : ℕ} (p : PT m) (ρ : Ranks p.val) (x : Fin (m+1)) : bc p ρ x / (m+2) = bc p ρ (p.val x) := by
  by_cases h : x = 0
  · subst x; simp [(plane_prop p).1, bc_root]
  rw [bc_next p ρ h, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (digit_bound ρ x), Nat.add_zero]
lemma bc_inj {m : ℕ} (p : PT m) (ρ : Ranks p.val) : Function.Injective (bc p ρ) := by
  intro x
  induction x using (measure Fin.val).wf.induction with
  | h x ih =>
    intro y hxy
    by_cases hx : x = 0
    · subst x
      by_contra hy
      rw [bc_root, bc_next p ρ (Ne.symm hy)] at hxy
      have := digit_pos ρ (Ne.symm hy)
      omega
    by_cases hy : y = 0
    · subst y
      rw [bc_root, bc_next p ρ hx] at hxy
      have := digit_pos ρ hx
      omega
    have hp : p.val x = p.val y := ih _ ((plane_prop p).2.2 x hx) (by rw [← bc_div, ← bc_div, hxy])
    apply digit_inj ρ x y hx hy hp
    rw [bc_next p ρ hx, bc_next p ρ hy, hp] at hxy
    omega

noncomputable def codeLabel {α : Type} [Fintype α] (f : α → ℕ) (hf : Function.Injective f) :
    α ≃ Fin (Fintype.card α) := by
  let e := Equiv.ofInjective f hf
  letI : Fintype (Set.range f) := Fintype.ofEquiv _ e
  exact e.trans (Fintype.orderIsoFinOfCardEq (Set.range f) (Fintype.card_congr e.symm)).symm.toEquiv
lemma codeLabel_le {α : Type} [Fintype α] (f : α → ℕ) (hf : Function.Injective f) (x y : α) :
    codeLabel f hf x ≤ codeLabel f hf y ↔ f x ≤ f y := by
  unfold codeLabel
  exact OrderIso.le_iff_le _
noncomputable def fresh {m : ℕ} (p : PT m) (ρ : Ranks p.val) : Equiv.Perm (Fin (m+1)) :=
  (codeLabel (bc p ρ) (bc_inj p ρ)).trans (finCongr (Fintype.card_fin _))
lemma fresh_le {m : ℕ} (p : PT m) (ρ : Ranks p.val) (x y : Fin (m+1)) :
    fresh p ρ x ≤ fresh p ρ y ↔ bc p ρ x ≤ bc p ρ y := by
  simp [fresh, codeLabel_le]
lemma fresh_lt {m : ℕ} (p : PT m) (ρ : Ranks p.val) (x y : Fin (m+1)) :
    fresh p ρ x < fresh p ρ y ↔ bc p ρ x < bc p ρ y := by
  rw [lt_iff_not_ge, lt_iff_not_ge, fresh_le]
lemma fresh_root {m : ℕ} (p : PT m) (ρ : Ranks p.val) : fresh p ρ 0 = 0 := by
  apply le_antisymm _ (Fin.zero_le _)
  have H := (fresh_le p ρ 0 ((fresh p ρ).symm 0)).2 (by rw [bc_root]; exact Nat.zero_le _)
  simpa using H
lemma fresh_par_mono {m : ℕ} (p : PT m) (ρ : Ranks p.val) {x y : Fin (m+1)} (h : fresh p ρ x ≤ fresh p ρ y) :
    fresh p ρ (p.val x) ≤ fresh p ρ (p.val y) := by
  rw [fresh_le] at h ⊢
  rw [← bc_div p ρ x, ← bc_div p ρ y]
  exact Nat.div_le_div_right h
lemma fresh_par_lt {m : ℕ} (p : PT m) (ρ : Ranks p.val) {x : Fin (m+1)} (h : x ≠ 0) :
    fresh p ρ (p.val x) < fresh p ρ x := by
  rw [fresh_lt, bc_next p ρ h]
  have H : bc p ρ (p.val x) ≤ (m+2) * bc p ρ (p.val x) := Nat.le_mul_of_pos_left _ (by omega)
  have := digit_pos ρ h
  omega
lemma fresh_kid_le {m : ℕ} (p : PT m) (ρ : Ranks p.val) {v : Fin (m+1)} (x y : Kids p.val v) :
    fresh p ρ x.val ≤ fresh p ρ y.val ↔ ρ v x ≤ ρ v y := by
  rw [fresh_le, bc_next p ρ x.property.1, bc_next p ρ y.property.1, x.property.2, y.property.2,
      digit_kid, digit_kid]
  change _ ↔ (ρ v x).val ≤ (ρ v y).val
  omega
noncomputable def freshPT {m : ℕ} (p : PT m) (ρ : Ranks p.val) : PT m := by
  let e := fresh p ρ
  have h0 : e 0 = 0 := fresh_root p ρ
  refine ⟨fun i => e (p.val (e.symm i)), ?_⟩
  simp only [planeTrees, mem_filter, mem_univ, true_and]
  have hr : e.symm 0 = 0 := e.symm_apply_eq.mpr h0.symm
  refine ⟨by simp [hr, (plane_prop p).1, h0], ?_, ?_⟩
  · intro i j hij
    exact fresh_par_mono p ρ (x := e.symm i) (y := e.symm j) (by change e (e.symm i) ≤ e (e.symm j); simpa)
  · intro i hi
    have hh : e.symm i ≠ 0 := fun H => hi (by rw [← h0, ← H, Equiv.apply_symm_apply])
    have HH := fresh_par_lt p ρ hh
    change e (p.val (e.symm i)) < e (e.symm i) at HH
    simpa using HH
lemma fresh_isIso {m : ℕ} (p : PT m) (ρ : Ranks p.val) : preservesParents p.val (freshPT p ρ).val (fresh p ρ) := by
  refine ⟨fresh_root p ρ, fun x => ?_⟩
  change fresh p ρ (p.val x) = fresh p ρ (p.val ((fresh p ρ).symm (fresh p ρ x)))
  rw [Equiv.symm_apply_apply]

noncomputable def classPT {m : ℕ} (p : PT m) : Finset (ParentMap m) := by
  classical
  exact (planeTrees m).filter fun q => Nonempty (Iso p.val q)
lemma mem_classPT {m : ℕ} (p : PT m) (q : ParentMap m) : q ∈ classPT p ↔ q ∈ planeTrees m ∧ Nonempty (Iso p.val q) := by
  classical
  simp [classPT]
lemma classPT_congr {m : ℕ} {p q : PT m} (e : Iso p.val q.val) : classPT p = classPT q := by
  ext t
  simp only [mem_classPT]
  exact and_congr_right fun _ => ⟨fun ⟨g⟩ => ⟨e.symm.trans g⟩, fun ⟨g⟩ => ⟨e.trans g⟩⟩
lemma auto_card {m : ℕ} {p q : ParentMap m} (e : Iso p q) : Fintype.card (Iso p q) = Fintype.card (Iso p p) := by
  apply Fintype.card_congr
  exact ⟨fun f => f.trans e.symm, fun g => g.trans e, fun f => Subtype.ext (by ext; simp [Iso.trans, Iso.symm]),
    fun g => Subtype.ext (by ext; simp [Iso.trans, Iso.symm])⟩
lemma auto_card_filter {m : ℕ} (p : ParentMap m) : Fintype.card (Iso p p) = (by classical exact (univ.filter (preservesParents p p)).card) := by
  classical
  exact Fintype.card_of_subtype _ (by simp)

abbrev Pair {m : ℕ} (p : PT m) := Σ q : classPT p, Iso p.val q.val
lemma mult_of_bij {m : ℕ} (p : PT m) (E : Ranks p.val ≃ Pair p) : dysonMultiplicity p.val = (classPT p).card := by
  classical
  have H := Fintype.card_congr E
  unfold Pair at H
  rw [ranks_card, Fintype.card_sigma] at H
  have H' : (∑ q : classPT p, Fintype.card (Iso p.val q.val)) = (classPT p).card * Fintype.card (Iso p.val p.val) := by
    have H'' (q : classPT p) := auto_card ((mem_classPT p q.val).mp q.property).2.some
    simp [H'']
  rw [H'] at H
  have hp : 0 < Fintype.card (Iso p.val p.val) := Fintype.card_pos_iff.mpr ⟨Iso.id _⟩
  rw [dysonMultiplicity, ← auto_card_filter, H, Nat.mul_div_cancel _ hp]

lemma pair_inj {m : ℕ} (p : PT m) : Function.Injective (fun z : Pair p => ranksOf z.2) := by
  rintro ⟨q,e⟩ ⟨t,f⟩ h
  let g := e.symm.trans f
  have hg : g.val = Equiv.refl _ := iso_unique ⟨q.val, ((mem_classPT p _).mp q.property).1⟩
      ⟨t.val, ((mem_classPT p _).mp t.property).1⟩ g (by
    intro v
    obtain ⟨v, rfl⟩ := e.val.surjective v
    intro x y hxy
    let xx := (kidIso e v).symm x
    let yy := (kidIso e v).symm y
    have hh := (ranksOf_le e xx yy).mpr (show e.val (e.val.symm x.val) ≤ e.val (e.val.symm y.val) by simpa)
    change ranksOf e = ranksOf f at h
    rw [h] at hh
    exact (ranksOf_le f xx yy).mp hh)
  have hef : e.val = f.val := by
    apply Equiv.ext
    intro x
    have H := DFunLike.congr_fun hg (e.val x)
    simpa [g, Iso.trans, Iso.symm] using H.symm
  have hqt : q = t := by
    apply Subtype.ext
    funext x
    obtain ⟨x,rfl⟩ := e.val.surjective x
    rw [← e.property.2, hef, f.property.2]
  subst t
  have h' : e = f := Subtype.ext hef
  subst f
  rfl

lemma pair_surj {m : ℕ} (p : PT m) : Function.Surjective (fun z : Pair p => ranksOf z.2) := by
  intro ρ
  let q := freshPT p ρ
  let e : Iso p.val q.val := ⟨fresh p ρ, fresh_isIso p ρ⟩
  refine ⟨⟨⟨q.val, (mem_classPT p _).mpr ⟨q.property, ⟨e⟩⟩⟩, e⟩, rank_same _ _ ?_⟩
  intro v x y
  exact (ranksOf_le e x y).trans (fresh_kid_le p ρ x y)

lemma fiber_class {m : ℕ} (p q : PT m) : classPT q = classPT p ↔ q.val ∈ classPT p := by
  constructor
  · intro h
    rw [← h, mem_classPT]
    exact ⟨q.property, ⟨Iso.id _⟩⟩
  · intro h
    exact classPT_congr ((mem_classPT p _).mp h).2.some |>.symm

lemma unordered_image (m : ℕ) : unorderedTrees m = (planeTrees m).attach.image classPT := by
  classical
  ext c
  unfold unorderedTrees
  rw [mem_image, mem_image]
  have H (p : PT m) : (planeTrees m).filter (fun q => ∃ e, preservesParents p.val q e) = classPT p := by
    ext q
    simp only [mem_filter, mem_classPT]
    exact and_congr_right fun _ => ⟨fun ⟨e,h⟩ => ⟨⟨e,h⟩⟩, fun ⟨e⟩ => ⟨e.val,e.property⟩⟩
  exact ⟨fun ⟨p,hp,he⟩ => ⟨⟨p,hp⟩, mem_attach _ _, (H ⟨p,hp⟩).symm.trans he⟩,
    fun ⟨p,_,he⟩ => ⟨p.val, p.property, (H p).trans he⟩⟩

lemma prodWeight_eq {S : Type*} [CommMonoid S] {m : ℕ} {p q : ParentMap m} (e : Iso p q) (W : ℕ → S) :
    (∏ v, W (childCount p v)) = ∏ v, W (childCount q v) := by
  apply Fintype.prod_equiv e.val
  intro v
  rw [← kids_card, ← kids_card, Fintype.card_congr (kidIso e v)]

lemma expansion_layer {R : Type*} [CommRing R] (a₀ : Rˣ) (a : ℕ → R) (m : ℕ) :
    (∑ c ∈ unorderedTrees m, reweightedTree a₀ a c) = -(∑ p : PT m, ∏ v, vertexWeight a₀ a (childCount p.val v)) := by
  classical
  have mulCard (p : PT m) := mult_of_bij p (Equiv.ofBijective _ ⟨pair_inj p, pair_surj p⟩).symm
  rw [unordered_image, ← sum_neg_distrib]
  change (∑ c ∈ (planeTrees m).attach.image classPT, reweightedTree a₀ a c) =
    ∑ p ∈ (planeTrees m).attach, -(∏ v, vertexWeight a₀ a (childCount p.val v))
  apply Finset.sum_image'
  intro p hp
  have h : ∃ q, q ∈ classPT p := ⟨p.val, (fiber_class p p).mp rfl⟩
  rw [reweightedTree, dif_pos h]
  simp only
  let q : PT m := ⟨Classical.choose h, ((mem_classPT p _).mp (Classical.choose_spec h)).1⟩
  have hq : q.val ∈ classPT p := Classical.choose_spec h
  have e := ((mem_classPT p _).mp hq).2.some
  change C (-(dysonMultiplicity q.val : R)) * _ = _
  rw [mulCard q, (fiber_class p q).mpr hq, ← prodWeight_eq e, map_neg, map_natCast, neg_mul]
  have hcard : (((planeTrees m).attach.filter fun q => classPT q = classPT p).card) = (classPT p).card := by
    let E : {q // q ∈ (planeTrees m).attach.filter (fun q => classPT q = classPT p)} ≃ classPT p :=
      ⟨fun q => ⟨q.val.val, (fiber_class p _).mp (mem_filter.mp q.property).2⟩,
       fun q => ⟨⟨q.val, ((mem_classPT p _).mp q.property).1⟩,
         mem_filter.mpr ⟨mem_attach _ _, (fiber_class p _).mpr q.property⟩⟩,
       fun _ => rfl, fun _ => rfl⟩
    simpa only [Fintype.card_coe] using Fintype.card_congr E
  have H : (∑ j ∈ (planeTrees m).attach with classPT j = classPT p, -(∏ v, vertexWeight a₀ a (childCount j.val v))) =
      ∑ j ∈ (planeTrees m).attach with classPT j = classPT p, -(∏ v, vertexWeight a₀ a (childCount p.val v)) := by
    apply sum_congr rfl
    intro j hj
    have e' := ((mem_classPT p _).mp ((fiber_class p j).mp (mem_filter.mp hj).2)).2.some
    rw [prodWeight_eq e']
  rw [H, sum_const, hcard, nsmul_eq_mul, mul_neg]

def good : (m : ℕ) → ℕ → (Fin m → ℕ) → Prop
  | 0, q, _ => q = 0
  | m+1, q, f => 0 < q ∧ good m (q-1+f 0) (Fin.tail f)

noncomputable def pref {m : ℕ} (f : Fin m → ℕ) (i : ℕ) : ℕ :=
  ∑ j : Fin m, if j.val < i then f j else 0
lemma pref_zero {m : ℕ} (f : Fin m → ℕ) : pref f 0 = 0 := by simp [pref]
lemma pref_cons {m : ℕ} (f : Fin (m+1) → ℕ) (i : ℕ) : pref f (i+1) = f 0 + pref (Fin.tail f) i := by
  unfold pref
  rw [Fin.sum_univ_succ]
  simp [Fin.tail]
lemma pref_step {m : ℕ} (f : Fin m → ℕ) (i : Fin m) : pref f (i.val+1) = pref f i.val + f i := by
  classical
  have H : (∑ j : Fin m, if j = i then f j else 0) = f i := by simp
  rw [← H]
  unfold pref
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  by_cases h : j = i
  · subst j; simp
  · have H : j.val < i.val+1 ↔ j.val < i.val := by
      have H : j.val ≠ i.val := fun H => h (Fin.ext H)
      omega
    simp [H, h]
lemma pref_mono {m : ℕ} (f : Fin m → ℕ) : Monotone (pref f) := by
  intro i j h
  apply sum_le_sum
  intro x hx
  split_ifs <;> omega
lemma good_char (m q : ℕ) (f : Fin m → ℕ) : good m q f ↔
    q + pref f m = m ∧ ∀ i < m, i < q + pref f i := by
  induction m generalizing q with
  | zero => simp [good, pref_zero]
  | succ m ih =>
    rw [good, ih, pref_cons]
    constructor
    · rintro ⟨hq, he, hi⟩
      refine ⟨by omega, fun i him => ?_⟩
      cases i with
      | zero => simpa [pref_zero] using hq
      | succ i =>
        rw [pref_cons]
        have := hi i (by omega)
        omega
    · rintro ⟨he, hi⟩
      have hq := hi 0 (Nat.succ_pos _)
      rw [pref_zero, add_zero] at hq
      refine ⟨hq, by omega, fun i him => ?_⟩
      have hh := hi (i+1) (by omega)
      rw [pref_cons] at hh
      omega

lemma pref_child {m : ℕ} (p : PT m) (i : ℕ) : pref (childCount p.val) i =
    (univ.filter fun w : Fin (m+1) => w ≠ 0 ∧ (p.val w).val < i).card := by
  classical
  let s := univ.filter fun w : Fin (m+1) => w ≠ 0 ∧ (p.val w).val < i
  let t := univ.filter fun v : Fin (m+1) => v.val < i
  rw [pref, ← sum_filter]
  change ∑ v ∈ t, childCount p.val v = s.card
  refine Eq.trans ?_ (card_eq_sum_card_fiberwise (f := p.val) (t := t) (s := s) ?_).symm
  · apply sum_congr rfl
    intro v hv
    unfold childCount
    congr 1
    ext w
    have hv' : v.val < i := (mem_filter.mp hv).2
    simp only [s, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨⟨h, hv'⟩, rfl⟩
    · rintro ⟨⟨h,_⟩, he⟩; exact ⟨h,he⟩
  · intro w hw
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2.2⟩

lemma initial_card {m : ℕ} (s : Finset (Fin (m+1))) (hz : (0 : Fin (m+1)) ∉ s)
    (hs : ∀ {x y : Fin (m+1)}, x ≠ 0 → x ≤ y → y ∈ s → x ∈ s) (w : Fin (m+1)) :
    w ∈ s ↔ w ≠ 0 ∧ w.val ≤ s.card := by
  classical
  constructor
  · intro hw
    have hw0 : w ≠ 0 := fun h => hz (h ▸ hw)
    refine ⟨hw0, ?_⟩
    let f : Fin w.val → s := fun x =>
      ⟨⟨x.val+1, by have := w.isLt; omega⟩, hs (by intro hh; have := congrArg Fin.val hh; simp at this)
        (by change x.val+1 ≤ w.val; omega) hw⟩
    have hf : Function.Injective f := by
      intro x y he
      have H := congrArg (fun z : s => z.val.val) he
      exact Fin.ext (Nat.add_right_cancel H)
    simpa using Fintype.card_le_of_injective f hf
  · rintro ⟨hw0, hw⟩
    by_contra nh
    let f : s → Fin (w.val-1) := fun x =>
      ⟨x.val.val-1, by
        have H : x.val < w := lt_of_not_ge (fun hh => nh (hs hw0 hh x.property))
        change x.val.val < w.val at H
        have hx : x.val.val ≠ 0 := fun hh => hz ((show x.val = 0 from Fin.ext hh) ▸ x.property)
        omega⟩
    have hf : Function.Injective f := by
      intro x y he
      have H : x.val.val-1 = y.val.val-1 := congrArg Fin.val he
      have hx : x.val.val ≠ 0 := fun hh => hz ((show x.val = 0 from Fin.ext hh) ▸ x.property)
      have hy : y.val.val ≠ 0 := fun hh => hz ((show y.val = 0 from Fin.ext hh) ▸ y.property)
      exact Subtype.ext (Fin.ext (by omega))
    have hh : s.card ≤ w.val-1 := by simpa using Fintype.card_le_of_injective f hf
    have hh0 : w.val ≠ 0 := fun h => hw0 (Fin.ext h)
    omega

lemma pref_child_iff {m : ℕ} (p : PT m) (w : Fin (m+1)) (i : ℕ) :
    w ≠ 0 ∧ (p.val w).val < i ↔ w ≠ 0 ∧ w.val ≤ pref (childCount p.val) i := by
  classical
  rw [pref_child]
  let s := univ.filter fun w : Fin (m+1) => w ≠ 0 ∧ (p.val w).val < i
  have H := initial_card s (by simp [s]) (by
    intro x y hx hxy hy
    have h : (p.val x).val ≤ (p.val y).val := (plane_prop p).2.1 hxy
    exact mem_filter.mpr ⟨mem_univ _, hx, h.trans_lt (mem_filter.mp hy).2.2⟩) w
  simpa [s] using H

lemma child_good {m : ℕ} (p : PT m) : good (m+1) 1 (childCount p.val) := by
  classical
  rw [good_char]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [pref_child]
    simp only [Fin.isLt, and_true]
    rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  · by_cases hiz : i = 0
    · omega
    let w : Fin (m+1) := ⟨i,hi⟩
    have hw0 : w ≠ 0 := fun h => hiz (congrArg Fin.val h)
    have hp : (p.val w).val < i := (plane_prop p).2.2 w hw0
    have H : i ≤ pref (childCount p.val) i := ((pref_child_iff p w i).mp ⟨hw0,hp⟩).2
    omega

lemma child_iff {m : ℕ} (p : PT m) (w v : Fin (m+1)) :
    w ≠ 0 ∧ p.val w = v ↔ pref (childCount p.val) v.val < w.val ∧ w.val ≤ pref (childCount p.val) (v.val+1) := by
  by_cases hw0 : w = 0
  · subst w; simp
  have hL : (p.val w).val < v.val ↔ w.val ≤ pref (childCount p.val) v.val := by
    simpa [hw0] using pref_child_iff p w v.val
  have hR : (p.val w).val < v.val+1 ↔ w.val ≤ pref (childCount p.val) (v.val+1) := by
    simpa [hw0] using pref_child_iff p w (v.val+1)
  rw [← not_le, ← hL, ← hR]
  constructor
  · rintro ⟨_,h⟩; rw [h]; omega
  · intro h
    exact ⟨hw0, Fin.ext (by omega)⟩

lemma Ept {m : ℕ} (f : Fin (m+1) → ℕ) (H : good (m+1) 1 f) (w : Fin (m+1)) : ∃ j, w.val ≤ pref f (j+1) := by
  have H := (good_char _ _ _).mp H
  exact ⟨m, by have := w.isLt; omega⟩
noncomputable def ptOfGood {m : ℕ} (f : Fin (m+1) → ℕ) (hf : good (m+1) 1 f) : PT m := by
  classical
  have H := (good_char _ _ _).mp hf
  let p : ParentMap m := fun w => ⟨Nat.find (Ept f hf w), Nat.lt_succ_of_le (Nat.find_min' (Ept f hf w) (show w.val ≤ pref f (m+1) by have := w.isLt; omega))⟩
  refine ⟨p, ?_⟩
  simp only [planeTrees, mem_filter, mem_univ, true_and]
  refine ⟨Fin.ext (Nat.le_zero.mp (Nat.find_min' (Ept f hf 0) (Nat.zero_le _))), ?_, ?_⟩
  · intro w v h
    exact Nat.find_min' (Ept f hf w) (Nat.le_trans h (Nat.find_spec (Ept f hf v)))
  · intro w hw
    have hwv : 0 < w.val := Nat.pos_of_ne_zero fun h => hw (Fin.ext h)
    have H' := H.2 w.val w.isLt
    have h : w.val ≤ pref f ((w.val-1)+1) := by rw [Nat.sub_add_cancel hwv]; omega
    exact Nat.lt_of_le_of_lt (Nat.find_min' (Ept f hf w) h) (by omega)

lemma ptOfGood_iff {m : ℕ} (f : Fin (m+1) → ℕ) (hf : good (m+1) 1 f) (w v : Fin (m+1)) :
    w ≠ 0 ∧ (ptOfGood f hf).val w = v ↔ pref f v.val < w.val ∧ w.val ≤ pref f (v.val+1) := by
  classical
  simp only [Fin.ext_iff, ptOfGood]
  have hz : (0 : Fin (m+1)).val = 0 := rfl
  constructor
  · rintro ⟨hw0, h⟩
    rw [← h]
    refine ⟨?_, Nat.find_spec (Ept f hf w)⟩
    by_cases hv0 : Nat.find (Ept f hf w) = 0
    · rw [hv0, pref_zero]
      omega
    · by_contra! hle
      have hh : w.val ≤ pref f ((Nat.find (Ept f hf w)-1)+1) := by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hv0)]; exact hle
      have H := Nat.find_min' (Ept f hf w) hh
      omega
  · rintro ⟨hl, hr⟩
    refine ⟨by omega, le_antisymm (Nat.find_min' (Ept f hf w) hr) ?_⟩
    by_contra! h
    have H := Nat.find_spec (Ept f hf w)
    have HH := pref_mono f (show Nat.find (Ept f hf w) + 1 ≤ v.val by omega)
    omega

lemma good_card {m : ℕ} (f : Fin (m+1) → ℕ) (hf : good (m+1) 1 f) (v : Fin (m+1)) :
    childCount (ptOfGood f hf).val v = f v := by
  classical
  let s := univ.filter (fun w : Fin (m+1) => w ≠ 0 ∧ (ptOfGood f hf).val w = v)
  have hb : pref f (v.val+1) ≤ m := by
    have H := (good_char _ _ _).mp hf
    have H' : pref f (v.val+1) ≤ pref f (m+1) := pref_mono f (Nat.succ_le_of_lt v.isLt)
    omega
  let g : Fin (f v) → s := fun i =>
    ⟨⟨pref f v.val + i.val + 1, by rw [pref_step] at hb; have := i.isLt; omega⟩,
      mem_filter.mpr ⟨mem_univ _, (ptOfGood_iff f hf _ v).mpr (by
        change pref f v.val < pref f v.val + i.val + 1 ∧ pref f v.val + i.val + 1 ≤ pref f (v.val+1)
        rw [pref_step]; have := i.isLt; omega)⟩⟩
  have hgi : Function.Injective g := by
    intro x y h
    have H := congrArg (fun w : s => w.val.val) h
    change pref f v.val + x.val + 1 = pref f v.val + y.val + 1 at H
    exact Fin.ext (by omega)
  have hgs : Function.Surjective g := by
    intro w
    have H := (ptOfGood_iff f hf w.val v).mp (mem_filter.mp w.property).2
    rw [pref_step] at H
    refine ⟨⟨w.val.val - (pref f v.val + 1), by omega⟩, Subtype.ext (Fin.ext ?_)⟩
    change pref f v.val + (w.val.val - (pref f v.val + 1)) + 1 = w.val.val
    omega
  change s.card = f v
  simpa using (Fintype.card_congr (Equiv.ofBijective g ⟨hgi,hgs⟩)).symm

lemma pt_unique {m : ℕ} (p q : PT m) (h : childCount p.val = childCount q.val) : p = q := by
  apply Subtype.ext
  funext w
  by_cases hw : w = 0
  · simp [hw, (plane_prop p).1, (plane_prop q).1]
  have H := (child_iff p w (p.val w)).mp ⟨hw,rfl⟩
  rw [h] at H
  exact ((child_iff q w (p.val w)).mpr H).2.symm

lemma child_bnd {m : ℕ} (p : PT m) (i : Fin (m+1)) : childCount p.val i ≤ m := by
  have H := (good_char _ _ _).mp (child_good p)
  have h : pref (childCount p.val) (m+1) = m := by omega
  unfold pref at h
  simp only [Fin.isLt, if_true] at h
  have Hle : childCount p.val i ≤ ∑ j, childCount p.val j :=
    single_le_sum (fun j _ => Nat.zero_le (childCount p.val j)) (mem_univ i)
  exact Hle.trans_eq h

noncomputable def goodEquiv {m K : ℕ} (hm : m < K) :
    PT m ≃ {f : Fin (m+1) → Fin K // good (m+1) 1 (fun i => (f i).val)} where
  toFun p := ⟨fun i => ⟨childCount p.val i, (child_bnd p i).trans_lt hm⟩, child_good p⟩
  invFun f := ptOfGood _ f.property
  left_inv p := pt_unique _ _ (funext fun i => good_card _ (child_good p) i)
  right_inv f := Subtype.ext (funext fun i => Fin.ext (good_card _ f.property i))

variable {R : Type*} [CommRing R]

noncomputable def goodLayer (W : ℕ → PowerSeries R) (K q m : ℕ) : PowerSeries R := by
  classical
  exact ∑ f : Fin m → Fin K, if good m q (fun i => (f i).val) then ∏ i, W (f i).val else 0
lemma layer_zero (W : ℕ → PowerSeries R) (K q : ℕ) : goodLayer W K q 0 = if q = 0 then 1 else 0 := by
  classical
  simp [goodLayer, good, Finset.sum_const]
lemma layer_succ (W : ℕ → PowerSeries R) (K q m : ℕ) : goodLayer W K q (m+1) =
    if 0 < q then ∑ k : Fin K, W k.val * goodLayer W K (q-1+k.val) m else 0 := by
  classical
  let E : ((Fin (m+1)) → Fin K) ≃ Fin K × (Fin m → Fin K) :=
    ⟨fun f => (f 0, Fin.tail f), fun z => Fin.cons (α := fun _ => Fin K) z.1 z.2,
      fun f => Fin.cons_self_tail f, fun z => by rcases z with ⟨k,f⟩; simp⟩
  unfold goodLayer
  rw [← E.symm.sum_comp, Fintype.sum_prod_type]
  have ht (k : Fin K) (f : Fin m → Fin K) :
      Fin.tail (fun i => (Fin.cons (α := fun _ => Fin K) k f i).val) = fun i => (f i).val := by
    funext i
    simp [Fin.tail]
  by_cases hq : 0 < q
  · rw [if_pos hq]
    apply sum_congr rfl
    intro k hk
    rw [mul_sum]
    apply sum_congr rfl
    intro f hf
    simp only [E, Equiv.coe_fn_symm_mk, good, Fin.cons_zero, true_and, hq, ht]
    split_ifs
    · rw [Fin.prod_univ_succ]
      simp
    · rw [mul_zero]
  · simp [E, good, hq]

noncomputable def goodSum (W : ℕ → PowerSeries R) (K q s : ℕ) : PowerSeries R := ∑ m ∈ range s, goodLayer W K q m
lemma goodSum_step (W : ℕ → PowerSeries R) (K q s : ℕ) : goodSum W K (q+1) (s+1) =
    ∑ k : Fin K, W k.val * goodSum W K (q+k.val) s := by
  rw [goodSum, sum_range_succ']
  simp only [layer_zero, Nat.add_one_ne_zero, if_false, add_zero, layer_succ, Nat.zero_lt_succ, if_true,
    Nat.add_sub_cancel]
  rw [sum_comm]
  simp [goodSum, mul_sum]
lemma goodSum_0 (W : ℕ → PowerSeries R) (K s : ℕ) : goodSum W K 0 (s+1) = 1 := by
  rw [goodSum, sum_range_succ']
  simp [layer_zero, layer_succ]

lemma low_mul (W f g : PowerSeries R) (hW : constantCoeff W = 0) (n : ℕ)
    (hfg : ∀ j < n, coeff j f = coeff j g) : coeff n (W*f) = coeff n (W*g) := by
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  rintro ⟨i,j⟩ hij
  have H : i+j=n := mem_antidiagonal.mp hij
  by_cases h0 : i = 0
  · subst i; simp [coeff_zero_eq_constantCoeff, hW]
  · change coeff i W * coeff j f = coeff i W * coeff j g
    rw [hfg j (by omega)]
lemma goodSum_sol (W : ℕ → PowerSeries R) (hW : ∀ k, constantCoeff (W k) = 0) (K N : ℕ)
    (Y : PowerSeries R) (hY : ∀ n < N, coeff n Y = coeff n (∑ k : Fin K, W k.val * Y^k.val)) :
    ∀ n < N, ∀ q s : ℕ, n < s → coeff n (goodSum W K q s) = coeff n (Y^q) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn q s hs
    cases s with
    | zero => omega
    | succ s =>
      cases q with
      | zero => rw [goodSum_0, pow_zero]
      | succ q =>
        rw [goodSum_step, map_sum]
        have hy' : coeff n (Y^q * Y) = coeff n (Y^q * (∑ k : Fin K, W k.val * Y^k.val)) := by
          rw [coeff_mul, coeff_mul]
          apply sum_congr rfl
          rintro ⟨i,j⟩ hij
          have H : i+j=n := mem_antidiagonal.mp hij
          change coeff i (Y^q) * coeff j Y = coeff i (Y^q) * _
          rw [hY j (by omega)]
        rw [pow_succ, hy', mul_sum, map_sum]
        apply sum_congr rfl
        intro k hk
        rw [show Y^q * (W k.val * Y^k.val) = W k.val * Y^(q+k.val) by rw [pow_add]; ring]
        apply low_mul _ _ _ (hW _) _
        intro j hj
        exact ih j hj (hj.trans hn) _ s (by omega)

lemma goodLayer_eq (W : ℕ → PowerSeries R) (K m : ℕ) (hm : m < K) :
    goodLayer W K 1 (m+1) = ∑ p : PT m, ∏ i, W (childCount p.val i) := by
  classical
  rw [goodLayer, ← sum_filter]
  rw [sum_subtype _ (p := fun f : Fin (m+1) → Fin K => good (m+1) 1 (fun i => (f i).val)) (by simp)]
  rw [← (goodEquiv hm).sum_comp]
  rfl
lemma expansion_eq (a₀ : Rˣ) (a : ℕ → R) (N : ℕ) :
    reweightedExpansion a₀ a N = -goodSum (vertexWeight a₀ a) (N+1) 1 (N+1) := by
  rw [reweightedExpansion, goodSum, sum_range_succ', layer_zero]
  simp only [one_ne_zero, if_false, add_zero, ← sum_neg_distrib]
  apply sum_congr rfl
  intro m hm
  rw [expansion_layer, goodLayer_eq _ _ _ (Nat.lt_succ_of_lt (mem_range.mp hm))]

noncomputable def ng {A : Type*} [CommRing A] (u : A) (d N : ℕ) : A :=
  ∑ k ∈ range N, (Nat.multichoose d k : A) * u ^ k
lemma ng_step {A : Type*} [CommRing A] (u : A) (d N : ℕ) :
    (1-u) * ng u (d+1) (N+1) = ng u d (N+1) - (Nat.multichoose (d+1) N : A) * u ^ (N+1) := by
  induction N with
  | zero => simp [ng]
  | succ N ih =>
    simp only [ng, sum_range_succ _ (N+1)]
    change (1-u) * (ng u (d+1) (N+1) + _) = ng u d (N+1) + _ - _
    rw [mul_add, ih, Nat.multichoose_succ_succ, Nat.cast_add, pow_succ u (N+1)]
    ring
lemma ng_inv {A : Type*} [CommRing A] {u v : A} (N : ℕ) (h : u ^ (N+1) = 0) (hv : (1-u)*v = 1) (d : ℕ) :
    ng u d (N+1) = v ^ d := by
  induction d with
  | zero => simp [ng, sum_range_succ']
  | succ d ih =>
    have H := ng_step u d N
    rw [h, mul_zero, sub_zero, ih] at H
    calc
      ng u (d+1) (N+1) = (1-u)*v*ng u (d+1) (N+1) := by rw [hv, one_mul]
      _ = ((1-u)*ng u (d+1) (N+1))*v := by ring
      _ = v^(d+1) := by rw [H, pow_succ]

noncomputable abbrev cut (R : Type*) [CommRing R] (N : ℕ) : Ideal (PowerSeries R) := Ideal.span {(X : PowerSeries R)^N}
noncomputable abbrev cm (N : ℕ) : PowerSeries R →+* (PowerSeries R ⧸ cut R N) := Ideal.Quotient.mk _
lemma cm_eq {N : ℕ} {p q : PowerSeries R} :
    cm N p = cm N q ↔ ∀ m < N, coeff m p = coeff m q := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]
lemma cm_nil {Y : PowerSeries R} (hY : constantCoeff Y = 0) (N : ℕ) : cm N Y ^ N = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact pow_dvd_pow_of_dvd (X_dvd_iff.mpr hY) _

noncomputable def Aterm (a₀ : Rˣ) (a : ℕ → R) (d : ℕ) : PowerSeries R := C (a (d+1)*(a₀ : R)^d) * X^(d+1)
lemma Aterm_coeff (a₀ : Rˣ) (a : ℕ → R) (q : PowerSeries R) (m d : ℕ) :
    coeff m (Aterm a₀ a d * q) = if d < m then a (d+1) * (a₀ : R)^d * coeff (m-(d+1)) q else 0 := by
  rw [Aterm, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases hm : d < m
  · rw [if_pos hm, if_pos (by omega)]
  · rw [if_neg hm, if_neg (by omega), mul_zero]
lemma coeff_sum_Aterm (a₀ : Rˣ) (a : ℕ → R)
    (q : ℕ → PowerSeries R) (N m : ℕ) (hm : m ≤ N) :
    coeff m (∑ d ∈ range N, Aterm a₀ a d * q d) = ∑ d ∈ range m, a (d+1)*(a₀ : R)^d * coeff (m-(d+1)) (q d) := by
  rw [map_sum, ← sum_subset (range_mono hm)]
  · apply sum_congr rfl
    intro d hd
    rw [Aterm_coeff, if_pos (mem_range.mp hd)]
  · intro d _ hd'
    rw [Aterm_coeff, if_neg (fun h => hd' (mem_range.mpr h))]
lemma cm_weight (a₀ : Rˣ) (a : ℕ → R) (k N : ℕ) :
    cm N (vertexWeight a₀ a k) = cm N (∑ d ∈ range N, Aterm a₀ a d * C (Nat.multichoose d k : R)) := by
  apply cm_eq.mpr
  intro m hm
  rw [coeff_sum_Aterm a₀ a _ N m hm.le]
  cases m with
  | zero => simp [vertexWeight]
  | succ m =>
    rw [sum_eq_single m]
    · simp [vertexWeight]; ring
    · intro d hd hne
      have h : m - d ≠ 0 := by rw [mem_range] at hd; omega
      simp only [Nat.add_sub_add_right, coeff_C, if_neg h, mul_zero]
    · simp
lemma series_eq_map (a₀ : Rˣ) (a : ℕ → R) (Y : PowerSeries R)
    (hY : constantCoeff Y = 0) (h : ∀ n, coeff n Y = ∑ d ∈ range n, a (d+1)*(a₀ : R)^d *
      coeff (n-(d+1)) ((invOfUnit (1-Y) 1)^d)) (N : ℕ) :
    cm (N+1) Y = cm (N+1) (∑ k ∈ range (N+1), vertexWeight a₀ a k * Y^k) := by
  let φ := cm (R := R) (N+1)
  let V := invOfUnit (1-Y) 1
  have hv : (1-φ Y)*φ V = 1 := by
    have hh := mul_invOfUnit (1-Y) 1 (by simp [hY])
    simpa only [map_mul, map_sub, map_one] using congrArg φ hh
  have hy : φ Y = φ (∑ d ∈ range (N+1), Aterm a₀ a d * V^d) := by
    apply cm_eq.mpr
    intro m hm
    rw [coeff_sum_Aterm a₀ a _ _ m hm.le]
    exact h m
  change φ Y = φ _
  nth_rw 1 [hy]
  simp only [map_sum, map_mul, map_pow]
  simp_rw [show ∀ k, φ (vertexWeight a₀ a k) = φ (∑ d ∈ range (N+1), Aterm a₀ a d * C (Nat.multichoose d k : R)) from fun k => cm_weight a₀ a k (N+1), map_sum, map_mul, sum_mul]
  rw [sum_comm (s := range (N+1)) (t := range (N+1)) (f := fun k d => (φ (Aterm a₀ a d) * φ (C (↑(d.multichoose k) : R))) * φ Y ^ k)]
  apply sum_congr rfl
  intro d hd
  simp_rw [mul_assoc]
  rw [← mul_sum]
  congr 1
  simpa [ng] using (ng_inv (u := φ Y) (v := φ V) N (cm_nil hY _) hv d).symm

lemma transform (a₀ : Rˣ) (b : ℕ → R) (Y : PowerSeries R) (h : Y = 1-C (a₀ : R)*mk b)
    (hY : constantCoeff Y = 0) : b 0 = (↑(a₀⁻¹) : R) ∧
      ∀ n : ℕ, b (n+1) = (↑(a₀⁻¹) : R) * coeff (n+1) (-Y) := by
  subst Y
  have h0 : (a₀ : R) * b 0 = 1 := by
    have hh : (1 : R) - (a₀ : R) * b 0 = 0 := by
      simpa only [map_sub, map_one, map_mul, constantCoeff_C, constantCoeff_mk] using hY
    exact (sub_eq_zero.mp hh).symm
  constructor
  · calc
      b 0 = (↑(a₀⁻¹) : R) * ((a₀ : R) * b 0) := by rw [← mul_assoc]; simp
      _ = _ := by rw [h0, mul_one]
  · intro n
    simp [PowerSeries.coeff_one, ← mul_assoc]

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_479147.main := by
  intro R _ a₀ a b h
  let Y := 1 - C (a₀ : R) * mk b
  obtain ⟨_, hY, heq⟩ := h
  have ht := transform a₀ b Y rfl hY
  refine ⟨ht.1, fun n => ?_⟩
  let N := n+1
  let W := vertexWeight a₀ a
  have hW (k : ℕ) : constantCoeff (W k) = 0 := by simp [W, vertexWeight]
  have hy : ∀ i < N+1, coeff i Y = coeff i (∑ k : Fin (N+1), W k.val * Y^k.val) := by
    have HH : (∑ k : Fin (N+1), W k.val * Y^k.val) = ∑ k ∈ range (N+1), W k * Y^k :=
      Fin.sum_univ_eq_sum_range (fun k => W k * Y^k) (N+1)
    rw [HH]
    exact cm_eq.mp (series_eq_map a₀ a Y hY heq N)
  have hs := goodSum_sol W hW (N+1) (N+1) Y hy N (Nat.lt_succ_self _) 1 (N+1) (Nat.lt_succ_self _)
  have H : coeff (n+1) (reweightedExpansion a₀ a (n+1)) = coeff (n+1) (-Y) := by
    rw [expansion_eq, map_neg, map_neg]
    simpa [N, W] using congrArg Neg.neg hs
  rw [H, ← ht.2 n]
