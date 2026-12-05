import OMAReductions.R_Erdos597_erdos_597_variants_baumgartner_R1

/-!
# Step H2 for Erdos 597 (Baumgartner)

Characterizes when a subset `S` of `ω₁ ×ₗ ω₁` contains an order-embedded copy of `ω ×ₗ ω₁`
via infinitely many uncountable fibers, proving hypothesis `H2` of reduction
`Erdos597.erdos_597.variants.baumgartner.R1`.
-/

-- Step Erdos597.erdos_597.variants.baumgartner.R1.H2: hypothesis H2 of reduction Erdos597.erdos_597.variants.baumgartner.R1
-- Credit: @rongou

namespace Erdos597H2Proof

open Set Function Ordinal Cardinal
open scoped Ordinal Cardinal

private abbrev W : Type := (ω_ 1 : Ordinal.{0}).ToType

private lemma type_W : Ordinal.type ((· < ·) : W → W → Prop) = ω_ 1 :=
  Ordinal.type_toType (ω_ 1)

private lemma mk_W : #W = ℵ_ 1 := by
  have h := Ordinal.card_type ((· < ·) : W → W → Prop)
  rw [type_W, Ordinal.card_omega] at h
  exact h.symm

private lemma not_countable_W : ¬ Countable W := by
  intro hc
  have hle : #W ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hc
  rw [mk_W, ← Cardinal.aleph_zero] at hle
  have hlt : (ℵ_ 0 : Cardinal.{0}) < ℵ_ 1 := Cardinal.aleph_lt_aleph.mpr (by norm_num)
  exact not_lt_of_ge hle hlt

private lemma aleph_one_eq_succ : (ℵ_ 1 : Cardinal.{0}) = Order.succ ℵ₀ := by
  rw [← Cardinal.aleph_zero, Cardinal.succ_aleph, zero_add]

private lemma countable_Iio (y : W) : ({x : W | x < y}).Countable := by
  let seg : PrincipalSeg ((· < ·) : {x : W | x < y} → {x : W | x < y} → Prop)
      ((· < ·) : W → W → Prop) :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      map_rel_iff' := by intro a b; rfl
      top := y
      mem_range_iff_rel' := by intro b; simp }
  have hlt : Ordinal.type ((· < ·) : {x : W | x < y} → {x : W | x < y} → Prop) < (ℵ_ 1 : Cardinal.{0}).ord :=
    calc
      Ordinal.type ((· < ·) : {x : W | x < y} → {x : W | x < y} → Prop)
          < Ordinal.type ((· < ·) : W → W → Prop) := seg.ordinal_type_lt
      _ = ω_ 1 := type_W
      _ = (ℵ_ 1 : Cardinal.{0}).ord := (Cardinal.ord_aleph 1).symm
  have hcard : #({x : W | x < y} : Set W) < ℵ_ 1 := by
    rw [← Ordinal.card_type ((· < ·) : {x : W | x < y} → {x : W | x < y} → Prop)]
    exact Cardinal.lt_ord.mp hlt
  rw [aleph_one_eq_succ] at hcard
  exact Cardinal.le_aleph0_iff_set_countable.mp (Order.le_of_lt_succ hcard)

private lemma countable_Iic (y : W) : ({x : W | x ≤ y}).Countable := by
  have heq : {x : W | x ≤ y} = insert y {x : W | x < y} := by
    ext x
    simp [le_iff_eq_or_lt]
  rw [heq]
  exact (countable_Iio y).insert y

private lemma exists_uncountable_fiber {f : W → W} {u : W} (hbd : ∀ x, f x ≤ u) :
    ∃ a : W, ¬ ({x : W | f x = a}).Countable := by
  by_contra! h
  have huniv : (Set.univ : Set W) = ⋃ a ∈ {y : W | y ≤ u}, {x : W | f x = a} := by
    ext x
    simp [hbd x]
  have hcnt : (Set.univ : Set W).Countable := by
    rw [huniv]
    exact (countable_Iic u).biUnion (fun a _ => h a)
  exact not_countable_W (Set.countable_univ_iff.mp hcnt)

private lemma exists_strictMono_of_infinite {A : Set W} (hA : A.Infinite) :
    ∃ g : ℕ → W, StrictMono g ∧ ∀ n, g n ∈ A := by
  have : Infinite A := hA.to_subtype
  have hge : (ω : Ordinal.{0}) ≤ Ordinal.type ((· < ·) : A → A → Prop) := by
    by_contra hlt
    push Not at hlt
    rw [Ordinal.lt_omega0] at hlt
    rcases hlt with ⟨n, hn⟩
    have hcard : #A = (n : Cardinal.{0}) := by
      rw [← Ordinal.card_type ((· < ·) : A → A → Prop), hn, Ordinal.card_nat]
    have hfin : Finite A :=
      Cardinal.lt_aleph0_iff_finite.mp (by rw [hcard]; exact Cardinal.natCast_lt_aleph0)
    exact not_finite A
  have hnat : Ordinal.type ((· < ·) : ℕ → ℕ → Prop) = ω := Ordinal.type_nat_lt
  rw [← hnat] at hge
  obtain ⟨e⟩ := Ordinal.type_le_iff.mp hge
  refine ⟨fun n => (e n).1, ?_, fun n => (e n).2⟩
  intro m n hmn
  exact e.map_rel_iff.mpr hmn

private lemma exists_orderIso_of_uncountable {B : Set W} (hB : ¬ B.Countable) :
    ∃ e : W → W, StrictMono e ∧ ∀ x, e x ∈ B := by
  have hle : Ordinal.type ((· < ·) : B → B → Prop) ≤ ω_ 1 :=
    (Ordinal.type_set_le B).trans_eq type_W
  have hge : ω_ 1 ≤ Ordinal.type ((· < ·) : B → B → Prop) := by
    by_contra hlt
    push Not at hlt
    have hlt' : Ordinal.type ((· < ·) : B → B → Prop) < (ℵ_ 1 : Cardinal.{0}).ord := by
      rwa [Cardinal.ord_aleph]
    have hcard : (Ordinal.type ((· < ·) : B → B → Prop)).card < ℵ_ 1 :=
      Cardinal.lt_ord.mp hlt'
    rw [Ordinal.card_type, aleph_one_eq_succ] at hcard
    exact hB (Cardinal.le_aleph0_iff_set_countable.mp (Order.le_of_lt_succ hcard))
  have heq : Ordinal.type ((· < ·) : W → W → Prop) = Ordinal.type ((· < ·) : B → B → Prop) :=
    type_W.trans (le_antisymm hle hge).symm
  obtain ⟨e⟩ := Ordinal.type_eq.mp heq
  refine ⟨fun x => (e x).1, ?_, fun x => (e x).2⟩
  intro x y hxy
  exact e.map_rel_iff.mpr hxy

private lemma proof_H2 : OMA.R_Erdos597_erdos_597_variants_baumgartner_R1.H2 := by
  intro S
  constructor
  · rintro ⟨f, hf⟩
    have h0 : Nonempty W := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      exact not_countable_W inferInstance
    obtain ⟨w0⟩ := h0
    have hfiber : ∀ n : ℕ, ∃ a : W, ¬ ({β : W | (ofLex (f (toLex (n, β)))).1 = a}).Countable := by
      intro n
      apply exists_uncountable_fiber (u := (ofLex (f (toLex (n + 1, w0)))).1)
      intro β
      have hlt : toLex (n, β) < toLex (n + 1, w0) := by
        rw [Prod.Lex.lt_iff]
        left
        change n < n + 1
        omega
      have hflt : f (toLex (n, β)) < f (toLex (n + 1, w0)) := f.lt_iff_lt.mpr hlt
      rw [Prod.Lex.lt_iff] at hflt
      rcases hflt with h1 | ⟨h1, _⟩
      · exact le_of_lt h1
      · exact le_of_eq h1
    choose a ha using hfiber
    have hmem : ∀ n : ℕ, a n ∈ {x : W | ¬ {b : W | toLex (x, b) ∈ S}.Countable} := by
      intro n
      change ¬ {b : W | toLex (a n, b) ∈ S}.Countable
      intro hcnt
      apply ha n
      let g : {β : W | (ofLex (f (toLex (n, β)))).1 = a n} → {b : W | toLex (a n, b) ∈ S} :=
        fun β => ⟨(ofLex (f (toLex (n, β.1)))).2, by
          change toLex (a n, (ofLex (f (toLex (n, β.1)))).2) ∈ S
          have h1 : toLex (a n, (ofLex (f (toLex (n, β.1)))).2) = f (toLex (n, β.1)) := by
            apply ofLex.injective
            exact Prod.ext β.2.symm rfl
          rw [h1]
          exact hf _⟩
      have hginj : Function.Injective g := by
        intro β₁ β₂ hEq
        have h2 : (ofLex (f (toLex (n, β₁.1)))).2 = (ofLex (f (toLex (n, β₂.1)))).2 :=
          congrArg Subtype.val hEq
        have h1 : (ofLex (f (toLex (n, β₁.1)))).1 = (ofLex (f (toLex (n, β₂.1)))).1 :=
          β₁.2.trans β₂.2.symm
        have hfEq : f (toLex (n, β₁.1)) = f (toLex (n, β₂.1)) := by
          apply ofLex.injective
          exact Prod.ext h1 h2
        have hzEq : toLex (n, β₁.1) = toLex (n, β₂.1) := f.injective hfEq
        exact Subtype.ext (congrArg Prod.snd (toLex.injective hzEq))
      have : Countable {b : W | toLex (a n, b) ∈ S} := hcnt.to_subtype
      exact Set.countable_coe_iff.mp (Function.Injective.countable hginj)
    have hstrict : StrictMono a := by
      intro n m hnm
      have hPne : ({γ : W | (ofLex (f (toLex (m, γ)))).1 = a m}).Nonempty := by
        by_contra he
        rw [Set.not_nonempty_iff_eq_empty] at he
        exact ha m (he ▸ Set.countable_empty)
      obtain ⟨γ, hγ⟩ := hPne
      have hQne : ({β : W | (ofLex (f (toLex (n, β)))).1 = a n}).Nonempty := by
        by_contra he
        rw [Set.not_nonempty_iff_eq_empty] at he
        exact ha n (he ▸ Set.countable_empty)
      obtain ⟨β0, hβ0⟩ := hQne
      have hle : a n ≤ a m := by
        have hlt : toLex (n, β0) < toLex (m, γ) := by
          rw [Prod.Lex.lt_iff]
          left
          exact hnm
        have hflt := f.lt_iff_lt.mpr hlt
        rw [Prod.Lex.lt_iff] at hflt
        change (ofLex (f (toLex (n, β0)))).1 < (ofLex (f (toLex (m, γ)))).1 ∨ _ at hflt
        rw [hβ0, hγ] at hflt
        rcases hflt with h1 | ⟨h1, _⟩
        · exact le_of_lt h1
        · exact le_of_eq h1
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        apply ha n
        let u := (ofLex (f (toLex (m, γ)))).2
        let g : {β : W | (ofLex (f (toLex (n, β)))).1 = a n} → {b : W | b < u} :=
          fun β => ⟨(ofLex (f (toLex (n, β.1)))).2, by
            have hlt : toLex (n, β.1) < toLex (m, γ) := by
              rw [Prod.Lex.lt_iff]
              left
              exact hnm
            have hflt := f.lt_iff_lt.mpr hlt
            rw [Prod.Lex.lt_iff] at hflt
            rcases hflt with h1 | ⟨_, h2⟩
            · exfalso
              have h1' : a n < a m := by
                have hb := β.2
                have hg := hγ
                exact (hb ▸ hg ▸ h1)
              exact lt_irrefl _ (heq ▸ h1')
            · exact h2⟩
        have hginj : Function.Injective g := by
          intro β₁ β₂ hEq
          have h2 : (ofLex (f (toLex (n, β₁.1)))).2 = (ofLex (f (toLex (n, β₂.1)))).2 :=
            congrArg Subtype.val hEq
          have h1 : (ofLex (f (toLex (n, β₁.1)))).1 = (ofLex (f (toLex (n, β₂.1)))).1 :=
            β₁.2.trans β₂.2.symm
          have hfEq : f (toLex (n, β₁.1)) = f (toLex (n, β₂.1)) := by
            apply ofLex.injective
            exact Prod.ext h1 h2
          exact Subtype.ext (congrArg Prod.snd (toLex.injective (f.injective hfEq)))
        have : Countable {b : W | b < u} := (countable_Iio u).to_subtype
        exact Set.countable_coe_iff.mp (Function.Injective.countable hginj)
    exact Set.infinite_of_injective_forall_mem hstrict.injective hmem
  · intro hinf
    obtain ⟨a, ha_mono, ha_mem⟩ := exists_strictMono_of_infinite hinf
    have hB : ∀ n : ℕ, ∃ e : W → W, StrictMono e ∧ ∀ x, e x ∈ {b : W | toLex (a n, b) ∈ S} :=
      fun n => exists_orderIso_of_uncountable (ha_mem n)
    choose e he_mono he_mem using hB
    let fFun : (ℕ ×ₗ W) → (W ×ₗ W) := fun z => toLex (a (ofLex z).1, e (ofLex z).1 (ofLex z).2)
    have hf_mono : StrictMono fFun := by
      intro z₁ z₂ hlt
      rw [Prod.Lex.lt_iff] at hlt ⊢
      rcases hlt with h1 | ⟨h1, h2⟩
      · left
        exact ha_mono h1
      · right
        refine ⟨congrArg a h1, ?_⟩
        change e (ofLex z₁).1 (ofLex z₁).2 < e (ofLex z₂).1 (ofLex z₂).2
        rw [h1]
        exact he_mono (ofLex z₂).1 h2
    refine ⟨OrderEmbedding.ofStrictMono fFun hf_mono, ?_⟩
    intro z
    exact he_mem (ofLex z).1 (ofLex z).2

end Erdos597H2Proof

theorem OMA.solution : OMA.R_Erdos597_erdos_597_variants_baumgartner_R1.H2 :=
  Erdos597H2Proof.proof_H2
