import OMAReductions.R_Erdos597_erdos_597_variants_baumgartner_R1

/-!
# Order-type criterion for `ℕ ×ₗ ω₁` inside `ω₁ ×ₗ ω₁` (Erdős Problem 597, Baumgartner R1.H2)

A subset `S ⊆ ω₁ ×ₗ ω₁` contains an order-embedded copy of `ℕ ×ₗ ω₁` if and only if
infinitely many horizontal slices `{b | (a, b) ∈ S}` are uncountable.

* (`→`): Each block `f(n, ·)` lies below `f(n+1, w₀)`, so its first coordinates lie in a
  countable initial segment of `ω₁`; by uncountability of `ω₁`, some row `aₙ` has an
  uncountable fiber `Fₙ`, giving an uncountable slice of `S` at `aₙ`. Choosing `x ∈ Fₙ` with
  second coordinate at least that of some `y ∈ Fₙ₊₁` forces `aₙ < aₙ₊₁` by the lexicographic
  order, so `{aₙ}` is infinite.
* (`←`): From an infinite set of uncountable-slice rows, take the strictly increasing sequence
  of successive minimal elements `a₀ < a₁ < ⋯`, and inside each uncountable slice construct a
  strictly monotone embedding `ω₁ → ω₁` by well-founded recursion using that every initial
  segment of `ω₁` is countable.
-/

namespace OMA.P_Erdos597_baumgartner_R1_H2

open Set Function Ordinal Cardinal
open scoped Ordinal Cardinal

private abbrev W : Type := (ω_ 1 : Ordinal.{0}).ToType

private lemma countable_Iio_W (w : W) : (Set.Iio w).Countable := by
  rw [Cardinal.countable_iff_lt_aleph_one]
  have h := Cardinal.mk_Iio_lt w (by
    rw [Cardinal.mk_toType, Ordinal.type_toType, Ordinal.card_omega, Cardinal.ord_aleph])
  rwa [Cardinal.mk_toType, Ordinal.card_omega] at h

private lemma countable_Iic_W (w : W) : (Set.Iic w).Countable := by
  rw [← Set.Iio_insert]
  exact (countable_Iio_W w).insert w

private lemma not_countable_univ_W : ¬ (Set.univ : Set W).Countable := by
  rw [Cardinal.countable_iff_lt_aleph_one, Cardinal.mk_univ, Cardinal.mk_toType,
    Ordinal.card_omega]
  exact lt_irrefl _

private lemma nonempty_W : Nonempty W := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact not_countable_univ_W (Set.to_countable _)

/-- Every uncountable subset of `ω₁` admits a strictly monotone map from `ω₁`. -/
private lemma exists_strictMono_into_uncountable {T : Set W} (hT : ¬ T.Countable) :
    ∃ g : W → W, StrictMono g ∧ ∀ x, g x ∈ T := by
  have hex : ∀ (x : W) (prev : ∀ z : W, z < x → W),
      ∃ y : W, y ∈ T ∧ ∀ z (hz : z < x), prev z hz < y := by
    intro x prev
    by_contra hnone
    push Not at hnone
    have hsub : T ⊆ ⋃ z : Set.Iio x, Set.Iic (prev z.1 z.2) := by
      intro y hy
      obtain ⟨z, hz, hle⟩ := hnone y hy
      exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hle⟩
    have : Countable (Set.Iio x) := (countable_Iio_W x).to_subtype
    exact hT ((Set.countable_iUnion fun z : Set.Iio x => countable_Iic_W (prev z.1 z.2)).mono hsub)
  let g : W → W := wellFounded_lt.fix (fun x prev => Classical.choose (hex x prev))
  have hg : ∀ x : W, g x ∈ T ∧ ∀ z < x, g z < g x := by
    intro x
    have hspec := Classical.choose_spec (hex x (fun z _ => g z))
    have heq : g x = Classical.choose (hex x (fun z _ => g z)) := WellFounded.fix_eq _ _ x
    rwa [← heq] at hspec
  exact ⟨g, fun a b hab => (hg b).2 a hab, fun x => (hg x).1⟩

/-- Every infinite subset of a well-ordered linear order contains a strictly increasing sequence. -/
private lemma exists_strictMono_nat_of_infinite {A : Set W} (hA : A.Infinite) :
    ∃ a : ℕ → W, StrictMono a ∧ ∀ n, a n ∈ A := by
  have hne : ∀ (n : ℕ) (prev : ∀ k : ℕ, k < n → W),
      (A \ Set.range (fun k : Fin n => prev k.1 k.2)).Nonempty := by
    intro n prev
    exact (hA.sdiff (Set.finite_range _)).nonempty
  let a : ℕ → W := wellFounded_lt.fix (fun n prev =>
    wellFounded_lt.min (A \ Set.range (fun k : Fin n => prev k.1 k.2)) (hne n prev))
  have ha_eq : ∀ n : ℕ,
      a n = wellFounded_lt.min (A \ Set.range (fun k : Fin n => a k.1))
        (hne n (fun k _ => a k)) := fun n => WellFounded.fix_eq _ _ n
  have ha_mem : ∀ n : ℕ, a n ∈ A ∧ ∀ k < n, a n ≠ a k := by
    intro n
    have hmem := wellFounded_lt.min_mem (A \ Set.range (fun k : Fin n => a k.1))
      (hne n (fun k _ => a k))
    rw [← ha_eq n] at hmem
    refine ⟨hmem.1, fun k hk heq => hmem.2 ⟨⟨k, hk⟩, heq.symm⟩⟩
  have ha_lt : ∀ k n : ℕ, k < n → a k < a n := by
    intro k n hkn
    have hmem_n : a n ∈ A \ Set.range (fun j : Fin k => a j.1) := by
      refine ⟨(ha_mem n).1, ?_⟩
      rintro ⟨⟨j, hj⟩, heq⟩
      exact (ha_mem n).2 j (hj.trans hkn) heq.symm
    have hnotlt : ¬ a n < a k := by
      rw [ha_eq k]
      exact wellFounded_lt.not_lt_min (A \ Set.range (fun j : Fin k => a j.1)) hmem_n
    exact lt_of_le_of_ne (not_lt.mp hnotlt) ((ha_mem n).2 k hkn).symm
  exact ⟨a, fun _ _ h => ha_lt _ _ h, fun n => (ha_mem n).1⟩

end OMA.P_Erdos597_baumgartner_R1_H2

open OMA.P_Erdos597_baumgartner_R1_H2 in
theorem OMA.solution : OMA.R_Erdos597_erdos_597_variants_baumgartner_R1.H2 := by
  dsimp only [OMA.R_Erdos597_erdos_597_variants_baumgartner_R1.H2]
  intro S
  constructor
  · rintro ⟨f, hfS⟩
    obtain ⟨w0⟩ := nonempty_W
    have hex_row : ∀ n : ℕ,
        ∃ a : W, ¬ {x : W | (ofLex (f (toLex (n, x)))).1 = a}.Countable := by
      intro n
      by_contra hcount
      push Not at hcount
      let β : W := (ofLex (f (toLex (n + 1, w0)))).1
      have hsub : (Set.univ : Set W) ⊆
          ⋃ a : Set.Iic β, {x : W | (ofLex (f (toLex (n, x)))).1 = a.1} := by
        intro x _
        have hlt_in : (toLex (n, x) : ℕ ×ₗ W) < toLex (n + 1, w0) :=
          Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Nat.lt_succ_self n))
        have hlt_out : f (toLex (n, x)) < f (toLex (n + 1, w0)) := f.strictMono hlt_in
        have hle_fst : (ofLex (f (toLex (n, x)))).1 ≤ β := by
          rcases Prod.Lex.lt_iff.mp hlt_out with h | ⟨h, _⟩
          · exact le_of_lt h
          · exact le_of_eq h
        exact Set.mem_iUnion.mpr ⟨⟨(ofLex (f (toLex (n, x)))).1, hle_fst⟩, rfl⟩
      have : Countable (Set.Iic β) := (countable_Iic_W β).to_subtype
      exact not_countable_univ_W
        ((Set.countable_iUnion fun a : Set.Iic β => hcount a.1).mono hsub)
    choose a ha using hex_row
    have ha_mem : ∀ n : ℕ, a n ∈ {a : W | ¬ {b : W | toLex (a, b) ∈ S}.Countable} := by
      intro n hcnt
      let F : Set W := {x : W | (ofLex (f (toLex (n, x)))).1 = a n}
      let g : F → {b : W | toLex (a n, b) ∈ S} := fun x =>
        ⟨(ofLex (f (toLex (n, x.1)))).2, by
          have hfx := hfS (toLex (n, x.1))
          have h1 : (ofLex (f (toLex (n, x.1)))).1 = a n := x.2
          have hpair : toLex (a n, (ofLex (f (toLex (n, x.1)))).2) = f (toLex (n, x.1)) := by
            rw [← h1]
            exact toLex_ofLex _
          rw [Set.mem_ofPred_eq, hpair]
          exact hfx⟩
      have hg_inj : Function.Injective g := by
        intro x y hxy
        have h2 : (ofLex (f (toLex (n, x.1)))).2 = (ofLex (f (toLex (n, y.1)))).2 :=
          congrArg Subtype.val hxy
        have h1 : (ofLex (f (toLex (n, x.1)))).1 = (ofLex (f (toLex (n, y.1)))).1 :=
          x.2.trans y.2.symm
        have hof : ofLex (f (toLex (n, x.1))) = ofLex (f (toLex (n, y.1))) :=
          Prod.ext h1 h2
        have hfeq : f (toLex (n, x.1)) = f (toLex (n, y.1)) :=
          (toLex_ofLex _).symm.trans ((congrArg toLex hof).trans (toLex_ofLex _))
        have hzeq := f.injective hfeq
        exact Subtype.ext (congrArg (fun z : ℕ ×ₗ W => (ofLex z).2) hzeq)
      have : Countable {b : W | toLex (a n, b) ∈ S} := hcnt.to_subtype
      have : Countable F := hg_inj.countable
      exact ha n (Set.countable_coe_iff.mp inferInstance)
    have ha_step : ∀ n : ℕ, a n < a (n + 1) := by
      intro n
      have hne_next : {y : W | (ofLex (f (toLex (n + 1, y)))).1 = a (n + 1)}.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact ha (n + 1) (hemp ▸ Set.countable_empty)
      obtain ⟨y, hy⟩ := hne_next
      let b1 : W := (ofLex (f (toLex (n + 1, y)))).2
      have hex_x : ∃ x : W, (ofLex (f (toLex (n, x)))).1 = a n ∧
          b1 ≤ (ofLex (f (toLex (n, x)))).2 := by
        by_contra hnone
        push Not at hnone
        let F : Set W := {x : W | (ofLex (f (toLex (n, x)))).1 = a n}
        let g : F → Set.Iio b1 := fun x => ⟨(ofLex (f (toLex (n, x.1)))).2, hnone x.1 x.2⟩
        have hg_inj : Function.Injective g := by
          intro x₁ x₂ hx
          have h2 : (ofLex (f (toLex (n, x₁.1)))).2 = (ofLex (f (toLex (n, x₂.1)))).2 :=
            congrArg Subtype.val hx
          have h1 : (ofLex (f (toLex (n, x₁.1)))).1 = (ofLex (f (toLex (n, x₂.1)))).1 :=
            x₁.2.trans x₂.2.symm
          have hof : ofLex (f (toLex (n, x₁.1))) = ofLex (f (toLex (n, x₂.1))) := Prod.ext h1 h2
          have hfeq : f (toLex (n, x₁.1)) = f (toLex (n, x₂.1)) :=
            (toLex_ofLex _).symm.trans ((congrArg toLex hof).trans (toLex_ofLex _))
          exact Subtype.ext (congrArg (fun z : ℕ ×ₗ W => (ofLex z).2) (f.injective hfeq))
        have : Countable (Set.Iio b1) := (countable_Iio_W b1).to_subtype
        have : Countable F := hg_inj.countable
        exact ha n (Set.countable_coe_iff.mp inferInstance)
      obtain ⟨x, hx, hbx⟩ := hex_x
      have hlt_in : (toLex (n, x) : ℕ ×ₗ W) < toLex (n + 1, y) :=
        Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Nat.lt_succ_self n))
      have hlt_out : f (toLex (n, x)) < f (toLex (n + 1, y)) := f.strictMono hlt_in
      rcases Prod.Lex.lt_iff.mp hlt_out with h1 | ⟨_, h2⟩
      · rwa [hx, hy] at h1
      · exact absurd h2 (not_lt.mpr hbx)
    have ha_strict : StrictMono a := strictMono_nat_of_lt_succ ha_step
    exact Set.infinite_of_injective_forall_mem ha_strict.injective ha_mem
  · intro hinf
    obtain ⟨a, ha_strict, ha_mem⟩ := exists_strictMono_nat_of_infinite hinf
    have hex_g : ∀ n : ℕ, ∃ g : W → W, StrictMono g ∧ ∀ x, toLex (a n, g x) ∈ S :=
      fun n => exists_strictMono_into_uncountable (ha_mem n)
    choose g hg_strict hg_mem using hex_g
    let Ffun : (ℕ ×ₗ W) → (W ×ₗ W) := fun z => toLex (a (ofLex z).1, g (ofLex z).1 (ofLex z).2)
    have hF_strict : StrictMono Ffun := by
      intro z₁ z₂ hlt
      rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨h1, h2⟩
      · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (ha_strict h1))
      · refine Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨congrArg a h1, ?_⟩)
        rw [h1]
        exact hg_strict _ h2
    exact ⟨OrderEmbedding.ofStrictMono Ffun hF_strict, fun z => hg_mem (ofLex z).1 (ofLex z).2⟩
