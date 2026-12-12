import OMAReductions.R_Erdos597_erdos_597_variants_baumgartner_R1

-- Step Erdos597.erdos_597.variants.baumgartner.R1.H2: hypothesis H2 of reduction Erdos597.erdos_597.variants.baumgartner.R1
-- Credit: @aren209
-- H2 := let W := (ω_ 1 : Ordinal.{0}).ToType   ∀ S : Set (W ×ₗ W),     (∃ f : (ℕ ×ₗ W) ↪o (W ×ₗ W), ∀ z, f z ∈ S) ↔     {a : W | ¬ {b : W | toLex (a,b) ∈ S}.Countable}.Infinite

/-! Equivalence between embedding `ℕ ×ₗ ω₁` in `S` and having infinitely many uncountable slices. -/

namespace Erdos597H2

open Set Function Ordinal Cardinal
open scoped Ordinal Cardinal

private abbrev W : Type := (ω_ 1 : Ordinal.{0}).ToType

private lemma mk_W : #W = ℵ₁ := by
  rw [← Ordinal.card_type (α := W) (r := (· < ·))]
  change (typeLT W).card = ℵ₁
  rw [Ordinal.type_toType, Ordinal.card_omega]

private lemma W_uncountable_univ : ¬ (Set.univ : Set W).Countable := by
  intro hcnt
  have hle : #(Set.univ : Set W) ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hcnt
  rw [Cardinal.mk_univ, mk_W] at hle
  have hlt : (ℵ₀ : Cardinal.{0}) < ℵ₁ := by
    rw [← Cardinal.aleph_zero, Cardinal.aleph_lt_aleph]
    exact zero_lt_one
  exact hlt.not_ge hle

private lemma W_Iio_countable (x : W) : (Set.Iio x).Countable := by
  have hord : Cardinal.ord #W = typeLT W := by
    rw [mk_W, Cardinal.ord_aleph, Ordinal.type_toType]
  have hlt : #(Set.Iio x) < ℵ₁ := by
    rw [← mk_W]
    exact Cardinal.mk_Iio_lt x hord
  exact Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp hlt)

private lemma W_Iic_countable (x : W) : (Set.Iic x).Countable := by
  have heq : Set.Iic x = insert x (Set.Iio x) := by
    ext y
    simp only [Set.mem_Iic, Set.mem_insert_iff, Set.mem_Iio, le_iff_lt_or_eq, or_comm]
  rw [heq]
  exact (W_Iio_countable x).insert x

private lemma nonempty_of_not_countable {α : Type*} {s : Set α} (hs : ¬ s.Countable) :
    s.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  exact hs Set.countable_empty

private theorem exists_orderIso {A B : Type} [LinearOrder A] [LinearOrder B]
    [WellFoundedLT A] [WellFoundedLT B] (same : typeLT A = typeLT B) :
    Nonempty (A ≃o B) :=
  ⟨OrderIso.ofRelIsoLT (Classical.choice (Ordinal.type_eq.mp same))⟩

private def ltSubtypeEmb {α : Type} [LT α] (A : Set α) :
    ((· < ·) : A → A → Prop) ↪r ((· < ·) : α → α → Prop) where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := Iff.rfl

private lemma infinite_seq_of_infinite {A : Set W} (hA : A.Infinite) :
    ∃ r : ℕ ↪o W, ∀ n, r n ∈ A := by
  have hle : typeLT ℕ ≤ typeLT A := by
    rw [Ordinal.type_nat_lt]
    by_contra! hlt
    have hcard : (typeLT A).card < ℵ₀ := Ordinal.card_lt_aleph0.mpr hlt
    rw [Ordinal.card_type] at hcard
    exact hA (Cardinal.lt_aleph0_iff_set_finite.mp hcard)
  obtain ⟨e⟩ := Ordinal.type_le_iff'.mp hle
  let e' : ℕ ↪o A := OrderEmbedding.ofStrictMono e fun _ _ h => e.map_rel_iff.mpr h
  exact ⟨e'.trans (OrderEmbedding.subtype _), fun n => (e n).property⟩

private lemma embedding_of_not_countable {B : Set W} (hB : ¬ B.Countable) :
    ∃ c : W ↪o W, ∀ w, c w ∈ B := by
  have hle : typeLT B ≤ typeLT W :=
    Ordinal.type_le_iff'.mpr ⟨ltSubtypeEmb B⟩
  have heq : typeLT B = typeLT W := by
    refine le_antisymm hle ?_
    by_contra! hlt
    rw [Ordinal.type_toType] at hlt
    have hlt' : typeLT B < (ℵ₁ : Cardinal).ord := hlt.trans_eq (Cardinal.ord_aleph 1).symm
    have hcard : #B < ℵ₁ := by
      have hc := Cardinal.lt_ord.mp hlt'
      rwa [Ordinal.card_type] at hc
    exact hB (Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp hcard))
  obtain ⟨iso⟩ := exists_orderIso heq.symm
  exact ⟨iso.toOrderEmbedding.trans (OrderEmbedding.subtype _), fun w => (iso w).property⟩

end Erdos597H2

theorem OMA.solution : OMA.R_Erdos597_erdos_597_variants_baumgartner_R1.H2 := by
  intro S
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨w0, _⟩ := Erdos597H2.nonempty_of_not_countable Erdos597H2.W_uncountable_univ
    let φ (n : ℕ) (x : Erdos597H2.W) : Erdos597H2.W :=
      (ofLex (f (toLex (n, x)))).1
    have hrange : ∀ n : ℕ, (Set.range (φ n)).Countable := by
      intro n
      refine (Erdos597H2.W_Iic_countable (φ (n + 1) w0)).mono ?_
      rintro _ ⟨x, rfl⟩
      have hlt : toLex (n, x) < toLex (n + 1, w0) :=
        Prod.Lex.lt_iff.mpr (Or.inl (Nat.lt_succ_self n))
      have hflt := f.strictMono hlt
      rcases Prod.Lex.lt_iff.mp hflt with h1 | ⟨h1, _⟩
      · exact h1.le
      · exact h1.le
    have hfiber : ∀ n : ℕ, ∃ a : Erdos597H2.W, ¬ {x : Erdos597H2.W | φ n x = a}.Countable := by
      intro n
      by_contra! hcnt
      apply Erdos597H2.W_uncountable_univ
      have huniv : (Set.univ : Set Erdos597H2.W) =
          ⋃ a ∈ Set.range (φ n), {x : Erdos597H2.W | φ n x = a} := by
        ext x
        simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq,
          exists_prop, true_iff]
        exact ⟨φ n x, ⟨x, rfl⟩, rfl⟩
      rw [huniv]
      exact (hrange n).biUnion fun a _ => hcnt a
    choose a ha using hfiber
    let ψ (n : ℕ) (x : Erdos597H2.W) : Erdos597H2.W :=
      (ofLex (f (toLex (n, x)))).2
    have hψ_inj : ∀ n : ℕ, Set.InjOn (ψ n) {x : Erdos597H2.W | φ n x = a n} := by
      intro n x₁ hx₁ x₂ hx₂ hψ
      have hof : ofLex (f (toLex (n, x₁))) = ofLex (f (toLex (n, x₂))) :=
        Prod.ext (hx₁.trans hx₂.symm) hψ
      have hfeq : f (toLex (n, x₁)) = f (toLex (n, x₂)) := Equiv.injective ofLex hof
      have hzeq : toLex (n, x₁) = toLex (n, x₂) := f.injective hfeq
      exact congrArg (fun z => (ofLex z).2) hzeq
    have hslice : ∀ n : ℕ, ¬ {b : Erdos597H2.W | toLex (a n, b) ∈ S}.Countable := by
      intro n hcnt
      apply ha n
      refine Set.MapsTo.countable_of_injOn (t := {b : Erdos597H2.W | toLex (a n, b) ∈ S})
        ?_ (hψ_inj n) hcnt
      intro x hx
      change toLex (a n, ψ n x) ∈ S
      have hpair : toLex (a n, ψ n x) = f (toLex (n, x)) := by
        rw [← hx]
        rfl
      rw [hpair]
      exact hf (toLex (n, x))
    have hstrict : StrictMono a := by
      refine strictMono_nat_of_lt_succ fun n => ?_
      obtain ⟨x0, hx0⟩ := Erdos597H2.nonempty_of_not_countable (ha n)
      obtain ⟨y0, hy0⟩ := Erdos597H2.nonempty_of_not_countable (ha (n + 1))
      have hlt0 : toLex (n, x0) < toLex (n + 1, y0) :=
        Prod.Lex.lt_iff.mpr (Or.inl (Nat.lt_succ_self n))
      have hle : a n ≤ a (n + 1) := by
        have hx0' : φ n x0 = a n := hx0
        have hy0' : φ (n + 1) y0 = a (n + 1) := hy0
        rw [← hx0', ← hy0']
        rcases Prod.Lex.lt_iff.mp (f.strictMono hlt0) with h1 | ⟨h1, _⟩
        · exact h1.le
        · exact h1.le
      refine lt_of_le_of_ne hle fun heq => ?_
      apply ha n
      refine Set.MapsTo.countable_of_injOn (t := Set.Iio (ψ (n + 1) y0)) ?_ (hψ_inj n)
        (Erdos597H2.W_Iio_countable (ψ (n + 1) y0))
      intro x hx
      have hlt : toLex (n, x) < toLex (n + 1, y0) :=
        Prod.Lex.lt_iff.mpr (Or.inl (Nat.lt_succ_self n))
      have h1 : (ofLex (f (toLex (n, x)))).1 = (ofLex (f (toLex (n + 1, y0)))).1 := by
        change φ n x = φ (n + 1) y0
        rw [hx, hy0, heq]
      rcases Prod.Lex.lt_iff.mp (f.strictMono hlt) with hlt1 | ⟨_, hlt2⟩
      · exact absurd h1 hlt1.ne
      · exact hlt2
    exact Set.infinite_of_injective_forall_mem hstrict.injective hslice
  · intro hA
    obtain ⟨r, hr⟩ := Erdos597H2.infinite_seq_of_infinite hA
    have hB : ∀ n, ∃ c : Erdos597H2.W ↪o Erdos597H2.W, ∀ w, toLex (r n, c w) ∈ S :=
      fun n => Erdos597H2.embedding_of_not_countable (hr n)
    choose c hc using hB
    let fFun : (ℕ ×ₗ Erdos597H2.W) → (Erdos597H2.W ×ₗ Erdos597H2.W) :=
      fun z => toLex (r (ofLex z).1, c (ofLex z).1 (ofLex z).2)
    have hmono : StrictMono fFun := by
      intro z₁ z₂ hz
      rcases Prod.Lex.lt_iff.mp hz with h1 | ⟨h1, h2⟩
      · exact Prod.Lex.lt_iff.mpr (Or.inl (r.strictMono h1))
      · refine Prod.Lex.lt_iff.mpr (Or.inr ⟨?_, ?_⟩)
        · exact congrArg r h1
        · dsimp only [fFun]
          rw [h1]
          exact (c (ofLex z₂).1).strictMono h2
    exact ⟨OrderEmbedding.ofStrictMono fFun hmono, fun z => hc (ofLex z).1 (ofLex z).2⟩
