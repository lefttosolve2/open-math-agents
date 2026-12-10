import OMAReductions.R_mo_105613_R1

/-!
A least or greatest element is recognizable in the vertex deck and suffices
for reconstruction. The least-element argument recovers the initial chain
from the minimum initial-chain size among the cards, then recovers its
complement from a card attaining that minimum.

The parent DAG reduction is due to @UlteriorAI. Lawrence Rowland's prior
width split is a separate approach to the same transitive leaf.
-/

namespace OMA.R_mo_105613_R1_H1_R2

open OMA.S_mo_105613

private def Least {V : Type} (R : V → V → Prop) (v : V) : Prop :=
  ∀ x, x ≠ v → R v x

private def Incomp {V : Type} (R : V → V → Prop) (x y : V) : Prop :=
  x ≠ y ∧ ¬ R x y ∧ ¬ R y x

private def Early {V : Type} (R : V → V → Prop) (v : V) : Prop :=
  ∀ x y, Incomp R x y → R v x ∧ R v y

-- The same outside-three counting argument is used by @UlteriorAI in the parent reduction.
private theorem outside_three {n : ℕ} (hn : 3 < n) (a b c : Fin n) :
    ∃ v, v ≠ a ∧ v ≠ b ∧ v ≠ c := by
  classical
  have bound : ({a, b, c} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
  have lt : ({a, b, c} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    simpa using lt_of_le_of_lt bound hn
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  exact ⟨v, by simpa using hv⟩

private theorem two_minima {n : ℕ} {R : Fin n → Fin n → Prop} (hn : 0 < n)
    (wf : WellFounded R) (tr : ∀ x y z, R x y → R y z → R x z)
    (h : ¬ ∃ v, Least R v) : ∃ a b, a ≠ b ∧ (∀ x, ¬ R x a) ∧ (∀ x, ¬ R x b) := by
  classical
  obtain ⟨a, _, ha⟩ := wf.has_min Set.univ ⟨⟨0, hn⟩, Set.mem_univ _⟩
  have hna : ¬ Least R a := fun ha' => h ⟨a, ha'⟩
  simp only [Least, not_forall] at hna
  obtain ⟨x, hxa, hax⟩ := hna
  let s : Set (Fin n) := {y | y = x ∨ R y x}
  obtain ⟨b, hb, hbmin⟩ := wf.has_min s ⟨x, Or.inl rfl⟩
  refine ⟨a, b, ?_, fun y => ha y (Set.mem_univ _), fun y hy => hbmin y ?_ hy⟩
  · intro hab
    rcases hb with hbx | hbx
    · exact hxa (hab.trans hbx).symm
    · exact hax (hab.symm ▸ hbx)
  · rcases hb with rfl | hbx
    · exact Or.inr hy
    · exact Or.inr (tr _ _ _ hy hbx)

private theorem least_exists_of_deck {n : ℕ} (hn : 3 < n) {A B : Fin n → Fin n → Prop}
    (wb : WellFounded B) (tb : ∀ x y z, B x y → B y z → B x z)
    (deck : HaveSameDeck A B) (a : Fin n) (ha : Least A a) : ∃ b, Least B b := by
  classical
  by_contra h
  obtain ⟨b, c, hbc, hb, hc⟩ := two_minima (by omega) wb tb h
  obtain ⟨f, cards⟩ := deck
  obtain ⟨v, hvb, hvc, hva⟩ := outside_three hn b c (f a)
  let u := f.symm v
  have huv : f u = v := f.apply_symm_apply v
  have hua : u ≠ a := fun e => hva (huv.symm.trans (congrArg f e))
  obtain ⟨e, he⟩ := cards u
  let a' : {w : Fin n // w ≠ u} := ⟨a, hua.symm⟩
  have hl : Least (deleteVertex B (f u)) (e a') := by
    intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    exact (he a' x).mp (ha x.val (fun eq => hy (congrArg e (Subtype.ext eq))))
  let b' : {w : Fin n // w ≠ f u} := ⟨b, fun h => hvb (huv.symm.trans h.symm)⟩
  let c' : {w : Fin n // w ≠ f u} := ⟨c, fun h => hvc (huv.symm.trans h.symm)⟩
  have be : b' = e a' := by
    by_contra hne
    exact hb _ (hl b' hne)
  have ce : c' = e a' := by
    by_contra hne
    exact hc _ (hl c' hne)
  exact hbc (congrArg Subtype.val (be.trans ce.symm))

private theorem least_early {V : Type} {R : V → V → Prop} {v : V} (h : Least R v) :
    Early R v := by
  intro x y hxy
  have hx : x ≠ v := by
    rintro rfl
    exact hxy.2.1 (h y hxy.1.symm)
  have hy : y ≠ v := by
    rintro rfl
    exact hxy.2.2 (h x hxy.1)
  exact ⟨h x hx, h y hy⟩

private theorem early_compare {V : Type} {R : V → V → Prop} (ir : Std.Irrefl R)
    {v x : V} (hv : Early R v) (hne : v ≠ x) : R v x ∨ R x v := by
  classical
  by_contra! h
  exact ir.irrefl _ (hv v x ⟨hne, h.1, h.2⟩).1

private theorem early_before {V : Type} {R : V → V → Prop} (ir : Std.Irrefl R)
    (tr : ∀ x y z, R x y → R y z → R x z) {v x : V} (hv : Early R v)
    (hx : ¬ Early R x) : R v x := by
  have hne : v ≠ x := by
    rintro rfl
    exact hx hv
  refine (early_compare ir hv hne).resolve_right ?_
  intro h
  exact hx fun y z hyz => ⟨tr _ _ _ h (hv y z hyz).1, tr _ _ _ h (hv y z hyz).2⟩

private theorem early_card_forward {V : Type} {R : V → V → Prop} (v : V)
    (x : {w : V // w ≠ v}) (hx : Early R x.val) : Early (deleteVertex R v) x :=
  fun y z h => hx y.val z.val ⟨fun e => h.1 (Subtype.ext e), h.2⟩

private theorem early_card_iff {V : Type} {R : V → V → Prop} (ir : Std.Irrefl R)
    {v : V} (hv : Early R v) (x : {w : V // w ≠ v}) :
    Early R x.val ↔ Early (deleteVertex R v) x := by
  refine ⟨early_card_forward v x, fun hx y z h => ?_⟩
  have hy : y ≠ v := fun e => ir.irrefl _ (e ▸ (hv y z h).1)
  have hz : z ≠ v := fun e => ir.irrefl _ (e ▸ (hv y z h).2)
  exact hx ⟨y, hy⟩ ⟨z, hz⟩ ⟨fun e => h.1 (congrArg Subtype.val e), h.2⟩

private theorem early_iso {V W : Type} {A : V → V → Prop} {B : W → W → Prop}
    (e : V ≃ W) (he : ∀ x y, A x y ↔ B (e x) (e y)) (v : V) :
    Early A v ↔ Early B (e v) := by
  constructor
  · intro h y z hyz
    obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨z, rfl⟩ := e.surjective z
    have h' := h y z ⟨fun eq => hyz.1 (congrArg e eq),
      fun h => hyz.2.1 ((he _ _).mp h), fun h => hyz.2.2 ((he _ _).mp h)⟩
    exact ⟨(he _ _).mp h'.1, (he _ _).mp h'.2⟩
  · intro h y z hyz
    have h' := h (e y) (e z) ⟨e.injective.ne hyz.1,
      fun h => hyz.2.1 ((he _ _).mpr h), fun h => hyz.2.2 ((he _ _).mpr h)⟩
    exact ⟨(he _ _).mpr h'.1, (he _ _).mpr h'.2⟩

private noncomputable def earlyCount {V : Type} (R : V → V → Prop) : ℕ :=
  Nat.card {x // Early R x}

private theorem earlyCount_iso {V W : Type} {A : V → V → Prop} {B : W → W → Prop}
    (h : Isomorphic A B) : earlyCount A = earlyCount B := by
  obtain ⟨e, he⟩ := h
  exact Nat.card_congr (e.subtypeEquiv (early_iso e he))

private theorem earlyCount_delete {V : Type} [Finite V] {R : V → V → Prop}
    (ir : Std.Irrefl R) (v : V) :
    (Early R v → earlyCount (deleteVertex R v) + 1 = earlyCount R) ∧
    (¬ Early R v → earlyCount R ≤ earlyCount (deleteVertex R v)) := by
  classical
  constructor
  · intro hv
    let e : {x : {w // Early R w} // x.val ≠ v} ≃
        {x : {w // w ≠ v} // Early (deleteVertex R v) x} :=
      { toFun := fun x => ⟨⟨x.val.val, x.property⟩, early_card_forward _ _ x.val.property⟩
        invFun := fun x => ⟨⟨x.val.val, (early_card_iff ir hv x.val).mpr x.property⟩, x.val.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let sing : {x : {w // Early R w} // ¬ x.val ≠ v} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨⟨v, hv⟩, not_not_intro rfl⟩
        left_inv := fun x => Subtype.ext (Subtype.ext (not_not.mp x.property).symm)
        right_inv := fun _ => rfl }
    change Nat.card _ + 1 = Nat.card _
    have hc := Nat.card_congr (Equiv.sumCompl (fun x : {w // Early R w} => x.val ≠ v))
    rw [Nat.card_sum, Nat.card_congr e, Nat.card_congr sing, Nat.card_unique (α := Unit)] at hc
    exact hc
  · intro hv
    exact Nat.card_le_card_of_injective
      (fun x : {w // Early R w} =>
        let y : {w // w ≠ v} := ⟨x.val, fun e => hv (e ▸ x.property)⟩
        (⟨y, early_card_forward v y x.property⟩ : {y // Early (deleteVertex R v) y}))
      (fun _ _ h => Subtype.ext (congrArg (fun w => w.val.val) h))

private theorem earlyCount_le_card_succ {V : Type} [Finite V] {R : V → V → Prop}
    (ir : Std.Irrefl R) (v : V) : earlyCount R ≤ earlyCount (deleteVertex R v) + 1 := by
  by_cases hv : Early R v
  · exact (earlyCount_delete ir v).1 hv |>.symm.le
  · exact ((earlyCount_delete ir v).2 hv).trans (Nat.le_succ _)

private theorem earlyLinear {V : Type} {R : V → V → Prop} (ir : Std.Irrefl R)
    (tr : ∀ x y z, R x y → R y z → R x z) :
    IsStrictTotalOrder {x // Early R x} (fun x y => R x.val y.val) where
  irrefl x := ir.irrefl x.val
  trans x y z := tr x.val y.val z.val
  trichotomous x y hxy hyx := by
    by_contra h
    exact (early_compare ir x.property (fun e => h (Subtype.ext e))).elim hxy hyx

private theorem assemble {V W : Type} [Finite V] [Finite W]
    {A : V → V → Prop} {B : W → W → Prop} {a : V} {b : W}
    (ia : Std.Irrefl A) (ib : Std.Irrefl B)
    (ta : ∀ x y z, A x y → A y z → A x z) (tb : ∀ x y z, B x y → B y z → B x z)
    (ha : Early A a) (hb : Early B b) (hc : earlyCount A = earlyCount B)
    (cardIso : Isomorphic (deleteVertex A a) (deleteVertex B b)) : Isomorphic A B := by
  classical
  let _ := earlyLinear ia ta
  let _ := earlyLinear ib tb
  let _ := linearOrderOfSTO (fun (x y : {x // Early A x}) => A x.val y.val)
  let _ := linearOrderOfSTO (fun (x y : {x // Early B x}) => B x.val y.val)
  let _ := Fintype.ofFinite {x // Early A x}
  let _ := Fintype.ofFinite {x // Early B x}
  have hfin : Fintype.card {x // Early A x} = Fintype.card {x // Early B x} := by
    simpa only [earlyCount, Nat.card_eq_fintype_card] using hc
  let head := (Fintype.orderIsoFinOfCardEq {x // Early A x} rfl).symm.trans
    (Fintype.orderIsoFinOfCardEq {x // Early B x} hfin.symm)
  obtain ⟨e, he⟩ := cardIso
  let remain {T : Type} {R : T → T → Prop} {v : T} (hv : Early R v) :
      {x // ¬ Early R x} ≃ {x : {w // w ≠ v} // ¬ Early R x.val} :=
    { toFun := fun x => ⟨⟨x.val, fun eq => x.property (eq.symm ▸ hv)⟩, x.property⟩
      invFun := fun x => ⟨x.val.val, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have htail x : (¬ Early A x.val) ↔ (¬ Early B (e x).val) :=
    not_congr ((early_card_iff ia ha x).trans
      ((early_iso e he x).trans (early_card_iff ib hb (e x)).symm))
  let tail := ((remain ha).trans (e.subtypeEquiv htail)).trans (remain hb).symm
  let full := (Equiv.sumCompl (Early A)).symm.trans
    ((head.toEquiv.sumCongr tail).trans (Equiv.sumCompl (Early B)))
  refine ⟨full, ?_⟩
  intro x y
  obtain ⟨x, rfl⟩ := (Equiv.sumCompl (Early A)).surjective x
  obtain ⟨y, rfl⟩ := (Equiv.sumCompl (Early A)).surjective y
  simp only [full, Equiv.trans_apply, Equiv.symm_apply_apply]
  rcases x with x | x <;> rcases y with y | y
  · exact (head.lt_iff_lt (x := x) (y := y)).symm
  · exact iff_of_true (early_before ia ta x.property y.property)
      (early_before ib tb (head x).property (tail y).property)
  · exact iff_of_false
      (fun h => ia.irrefl _ (ta _ _ _ h (early_before ia ta y.property x.property)))
      (fun h => ib.irrefl _ (tb _ _ _ h (early_before ib tb (head y).property (tail x).property)))
  · exact he ((remain ha) x).val ((remain ha) y).val

/-- A strict finite order with a least element is reconstructible from its vertex deck. -/
theorem reconstruct_least {n : ℕ} (hn : 3 < n) {A B : Fin n → Fin n → Prop}
    (wa : WellFounded A) (wb : WellFounded B)
    (ta : ∀ x y z, A x y → A y z → A x z) (tb : ∀ x y z, B x y → B y z → B x z)
    (hd : HaveSameDeck A B) (a : Fin n) (ha : ∀ x, x ≠ a → A a x) : Isomorphic A B := by
  obtain ⟨b, hb⟩ := least_exists_of_deck hn wb tb hd a ha
  obtain ⟨f, cards⟩ := hd
  have ea := least_early ha
  have eb := least_early hb
  have ca := (earlyCount_delete wa.irrefl a).1 ea
  have cb := (earlyCount_delete wb.irrefl b).1 eb
  have ha' := earlyCount_iso (cards a)
  have hb' := earlyCount_iso (cards (f.symm b))
  rw [f.apply_symm_apply] at hb'
  have ba := earlyCount_le_card_succ wb.irrefl (f a)
  have ab := earlyCount_le_card_succ wa.irrefl (f.symm b)
  have counts : earlyCount A = earlyCount B := by omega
  have eb' : Early B (f a) := by
    by_contra h
    have := (earlyCount_delete wb.irrefl (f a)).2 h
    omega
  exact assemble wa.irrefl wb.irrefl ta tb ea eb' counts (cards a)

private theorem reverse_wf {n : ℕ} {R : Fin n → Fin n → Prop} (wf : WellFounded R)
    (tr : ∀ x y z, R x y → R y z → R x z) : WellFounded (fun x y => R y x) := by
  let _ : IsTrans (Fin n) (fun x y => R y x) := ⟨fun _ _ _ h₁ h₂ => tr _ _ _ h₂ h₁⟩
  let _ : Std.Irrefl (fun x y => R y x) := ⟨wf.irrefl.irrefl⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

private theorem chain_three_transfer {n : ℕ} (hn : 3 < n) {A B : Fin n → Fin n → Prop}
    (hd : HaveSameDeck A B) (h : ∃ x y z, A x y ∧ A y z) : ∃ x y z, B x y ∧ B y z := by
  obtain ⟨x, y, z, hxy, hyz⟩ := h
  obtain ⟨v, hvx, hvy, hvz⟩ := outside_three hn x y z
  obtain ⟨f, cards⟩ := hd
  obtain ⟨e, he⟩ := cards v
  exact ⟨(e ⟨x, hvx.symm⟩).val, (e ⟨y, hvy.symm⟩).val, (e ⟨z, hvz.symm⟩).val,
    (he ⟨x, hvx.symm⟩ ⟨y, hvy.symm⟩).mp hxy, (he ⟨y, hvy.symm⟩ ⟨z, hvz.symm⟩).mp hyz⟩

/-- With neither extremum, the height-at-most-two case concerns oriented bipartite graphs. -/
def H1 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (A B : Fin n → Fin n → Prop),
    WellFounded A → WellFounded B →
    (∀ x y z, A x y → A y z → A x z) → (∀ x y z, B x y → B y z → B x z) →
    (∀ v, ∃ w, A v w ∨ A w v) → (∀ v, ∃ w, B v w ∨ B w v) →
    (∀ v, ∃ x, x ≠ v ∧ ¬ A v x) → (∀ v, ∃ x, x ≠ v ∧ ¬ B v x) →
    (∀ v, ∃ x, x ≠ v ∧ ¬ A x v) → (∀ v, ∃ x, x ≠ v ∧ ¬ B x v) →
    (∀ x y z, A x y → ¬ A y z) → (∀ x y z, B x y → ¬ B y z) →
    HaveSameDeck A B → Isomorphic A B

/-- The remaining orders have neither extremum and contain a chain on three vertices. -/
def H2 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (A B : Fin n → Fin n → Prop),
    WellFounded A → WellFounded B →
    (∀ x y z, A x y → A y z → A x z) → (∀ x y z, B x y → B y z → B x z) →
    (∀ v, ∃ w, A v w ∨ A w v) → (∀ v, ∃ w, B v w ∨ B w v) →
    (∀ v, ∃ x, x ≠ v ∧ ¬ A v x) → (∀ v, ∃ x, x ≠ v ∧ ¬ B v x) →
    (∀ v, ∃ x, x ≠ v ∧ ¬ A x v) → (∀ v, ∃ x, x ≠ v ∧ ¬ B x v) →
    (∃ x y z, A x y ∧ A y z) → (∃ x y z, B x y ∧ B y z) →
    HaveSameDeck A B → Isomorphic A B

theorem main : H1 → H2 → OMA.R_mo_105613_R1.H1 := by
  classical
  intro short long n hn A B wa wb ta tb ia ib hd
  have revDeck : HaveSameDeck (fun x y => A y x) (fun x y => B y x) := by
    obtain ⟨f, cards⟩ := hd
    refine ⟨f, fun v => ?_⟩
    obtain ⟨e, he⟩ := cards v
    exact ⟨e, fun x y => he y x⟩
  have symmDeck : HaveSameDeck B A := by
    obtain ⟨f, cards⟩ := hd
    refine ⟨f.symm, fun v => ?_⟩
    obtain ⟨e, he⟩ := cards (f.symm v)
    have card : Isomorphic (deleteVertex B (f (f.symm v))) (deleteVertex A (f.symm v)) :=
      ⟨e.symm, fun x y => by simpa using (he (e.symm x) (e.symm y)).symm⟩
    have eq : f (f.symm v) = v := f.apply_symm_apply v
    rw [eq] at card
    exact card
  have flipTr {R : Fin n → Fin n → Prop} (h : ∀ x y z, R x y → R y z → R x z) :
      ∀ x y z, R y x → R z y → R z x := fun _ _ _ h₁ h₂ => h _ _ _ h₂ h₁
  by_cases la : ∃ v, Least A v
  · obtain ⟨v, hv⟩ := la
    exact reconstruct_least (by omega) wa wb ta tb hd v hv
  by_cases ga : ∃ v, Least (fun x y => A y x) v
  · obtain ⟨v, hv⟩ := ga
    obtain ⟨e, he⟩ := reconstruct_least (by omega) (reverse_wf wa ta) (reverse_wf wb tb)
      (flipTr ta) (flipTr tb) revDeck v hv
    exact ⟨e, fun x y => he y x⟩
  have lb : ¬ ∃ v, Least B v := by
    rintro ⟨v, hv⟩
    exact la (least_exists_of_deck (by omega) wa ta symmDeck v hv)
  have gb : ¬ ∃ v, Least (fun x y => B y x) v := by
    rintro ⟨v, hv⟩
    have rd : HaveSameDeck (fun x y => B y x) (fun x y => A y x) := by
      obtain ⟨f, cards⟩ := symmDeck
      refine ⟨f, fun x => ?_⟩
      obtain ⟨e, he⟩ := cards x
      exact ⟨e, fun y z => he z y⟩
    exact ga (least_exists_of_deck (by omega) (reverse_wf wa ta) (flipTr ta) rd v hv)
  have missing {R : Fin n → Fin n → Prop} (h : ¬ ∃ v, Least R v) (v : Fin n) :
      ∃ x, x ≠ v ∧ ¬ R v x := by
    have hh : ¬ Least R v := fun hv => h ⟨v, hv⟩
    simp only [Least, not_forall] at hh
    obtain ⟨x, hx, hr⟩ := hh
    exact ⟨x, hx, hr⟩
  by_cases h : ∃ x y z, A x y ∧ A y z
  · exact long n hn A B wa wb ta tb ia ib (missing la) (missing lb) (missing ga) (missing gb)
      h (chain_three_transfer (by omega) hd h) hd
  · apply short n hn A B wa wb ta tb ia ib (missing la) (missing lb) (missing ga) (missing gb) _ _ hd
    · exact fun x y z hxy hyz => h ⟨x, y, z, hxy, hyz⟩
    · exact fun x y z hxy hyz => h (chain_three_transfer (by omega) symmDeck ⟨x, y, z, hxy, hyz⟩)

end OMA.R_mo_105613_R1_H1_R2
