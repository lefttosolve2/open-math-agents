import OMAStatements.S_mo_435527
import Mathlib

namespace Mathoverflow435527

/-! ### Section 1: Bipartite edge density, regular pairs, and extremal thresholds -/

/-- Number of edges of `E` between vertex subsets `X` and `Y` in an `(n, n)`-bipartite graph. -/
def edgeCount {n : ℕ} (E : Finset (Fin n × Fin n)) (X Y : Finset (Fin n)) : ℕ :=
  ((X ×ˢ Y).filter (· ∈ E)).card

/-- The edge density `|(X × Y) ∩ E| / (|X| * |Y|)` between vertex subsets `X` and `Y` of an
`(n, n)`-bipartite graph with edge set `E`. -/
noncomputable def edgeDensity {n : ℕ} (E : Finset (Fin n × Fin n))
    (X Y : Finset (Fin n)) : ℝ :=
  (((X ×ˢ Y).filter (· ∈ E)).card : ℝ) / ((X.card : ℝ) * (Y.card : ℝ))

/-- Overall edge density `|E| / n ^ 2` of an `(n, n)`-bipartite graph `E`. -/
noncomputable def graphDensity {n : ℕ} (E : Finset (Fin n × Fin n)) : ℝ :=
  edgeDensity E Finset.univ Finset.univ

/-- Standard relative `ε`-regularity of a pair `(X, Y)` of nonempty subsets: for all nonempty
`A ⊆ X` and `B ⊆ Y` with `|A| ≥ ε * |X|` and `|B| ≥ ε * |Y|`, `|d(A, B) - d(X, Y)| < ε`. -/
def IsEpsRegular {n : ℕ} (E : Finset (Fin n × Fin n)) (ε : ℝ)
    (X Y : Finset (Fin n)) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧
    ∀ A ⊆ X, ∀ B ⊆ Y, A.Nonempty → B.Nonempty →
      ε * (X.card : ℝ) ≤ (A.card : ℝ) → ε * (Y.card : ℝ) ≤ (B.card : ℝ) →
        |edgeDensity E A B - edgeDensity E X Y| < ε

/-- One-sided `(ε, σ)`-density of a pair `(X, Y)` (Peng, Rodl, and Rucinski): `X` and `Y` are
nonempty and every pair of nonempty `A ⊆ X`, `B ⊆ Y` with `|A| ≥ ε * |X|`, `|B| ≥ ε * |Y|` has
`d(A, B) ≥ σ`. -/
def IsEpsSigmaDense {n : ℕ} (E : Finset (Fin n × Fin n)) (ε σ : ℝ)
    (X Y : Finset (Fin n)) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧
    ∀ A ⊆ X, ∀ B ⊆ Y, A.Nonempty → B.Nonempty →
      ε * (X.card : ℝ) ≤ (A.card : ℝ) → ε * (Y.card : ℝ) ≤ (B.card : ℝ) →
        σ ≤ edgeDensity E A B

/-- A pair `(X, Y)` contains an `ε`-hole if there exist nonempty `A ⊆ X`, `B ⊆ Y` with
`|A| ≥ ε * |X|`, `|B| ≥ ε * |Y|`, and no edges of `E` between `A` and `B`. -/
def HasEpsHole {n : ℕ} (E : Finset (Fin n × Fin n)) (ε : ℝ)
    (X Y : Finset (Fin n)) : Prop :=
  ∃ A ⊆ X, ∃ B ⊆ Y, A.Nonempty ∧ B.Nonempty ∧
    ε * (X.card : ℝ) ≤ (A.card : ℝ) ∧ ε * (Y.card : ℝ) ≤ (B.card : ℝ) ∧
    edgeCount E A B = 0

/-- A pair `(X, Y)` is `ε`-hole-free if `X` and `Y` are nonempty and `(X, Y)` has no `ε`-hole. -/
def IsHoleFree {n : ℕ} (E : Finset (Fin n × Fin n)) (ε : ℝ)
    (X Y : Finset (Fin n)) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧ ¬ HasEpsHole E ε X Y

/-- Global-threshold `ε`-regularity of `(X, Y)` (the literal quantifier in MathOverflow 435527):
`|d(A, B) - d(X, Y)| < ε` for all nonempty `A ⊆ X`, `B ⊆ Y` with `|A| ≥ ε * n`, `|B| ≥ ε * n`. -/
def IsGlobalEpsRegular {n : ℕ} (E : Finset (Fin n × Fin n)) (ε : ℝ)
    (X Y : Finset (Fin n)) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧
    ∀ A ⊆ X, ∀ B ⊆ Y, A.Nonempty → B.Nonempty →
      ε * (n : ℝ) ≤ (A.card : ℝ) → ε * (n : ℝ) ≤ (B.card : ℝ) →
        |edgeDensity E A B - edgeDensity E X Y| < ε

/-- Extremal one-sided dense-pair threshold `fDense n ε d`: the largest `m ≤ n` such that every
`(n, n)`-bipartite graph of edge density at least `d` contains an `(ε, d / 2)`-dense pair `(X, Y)`
with `|X| ≥ m` and `|Y| ≥ m`. -/
noncomputable def fDense (n : ℕ) (ε d : ℝ) : ℕ :=
  sSup {m : ℕ | m ≤ n ∧ ∀ E : Finset (Fin n × Fin n), d ≤ graphDensity E →
    ∃ X Y : Finset (Fin n), IsEpsSigmaDense E ε (d / 2) X Y ∧ m ≤ X.card ∧ m ≤ Y.card}

/-- Extremal density-retaining regular-pair threshold `fReg n ε d`: the largest `m ≤ n` such that
every `(n, n)`-bipartite graph of edge density at least `d` contains an `ε`-regular pair `(X, Y)`
with `d(X, Y) ≥ d / 2`, `|X| ≥ m`, and `|Y| ≥ m`. -/
noncomputable def fReg (n : ℕ) (ε d : ℝ) : ℕ :=
  sSup {m : ℕ | m ≤ n ∧ ∀ E : Finset (Fin n × Fin n), d ≤ graphDensity E →
    ∃ X Y : Finset (Fin n),
      IsEpsRegular E ε X Y ∧ d / 2 ≤ edgeDensity E X Y ∧ m ≤ X.card ∧ m ≤ Y.card}

/-- Extremal unrestricted regular-pair threshold `fAny n ε d`: the largest `m ≤ n` such that every
`(n, n)`-bipartite graph of edge density at least `d` contains an `ε`-regular pair `(X, Y)` (of
arbitrary edge density in `[0, 1]`) with `|X| ≥ m` and `|Y| ≥ m`. -/
noncomputable def fAny (n : ℕ) (ε d : ℝ) : ℕ :=
  sSup {m : ℕ | m ≤ n ∧ ∀ E : Finset (Fin n × Fin n), d ≤ graphDensity E →
    ∃ X Y : Finset (Fin n), IsEpsRegular E ε X Y ∧ m ≤ X.card ∧ m ≤ Y.card}

private lemma edgeDensity_eq_edgeCount {n : ℕ} (E : Finset (Fin n × Fin n))
    (X Y : Finset (Fin n)) :
    edgeDensity E X Y = (edgeCount E X Y : ℝ) / ((X.card : ℝ) * (Y.card : ℝ)) := rfl

private lemma edgeCount_le_mul {n : ℕ} (E : Finset (Fin n × Fin n))
    (X Y : Finset (Fin n)) :
    edgeCount E X Y ≤ X.card * Y.card := by
  simpa only [edgeCount, Finset.card_product] using Finset.card_filter_le (X ×ˢ Y) (· ∈ E)

private lemma edgeDensity_nonneg {n : ℕ} (E : Finset (Fin n × Fin n))
    (X Y : Finset (Fin n)) :
    0 ≤ edgeDensity E X Y := by
  rw [edgeDensity_eq_edgeCount]
  positivity

private lemma edgeDensity_le_one {n : ℕ} (E : Finset (Fin n × Fin n))
    (X Y : Finset (Fin n)) :
    edgeDensity E X Y ≤ 1 := by
  rw [edgeDensity_eq_edgeCount]
  by_cases h : (X.card : ℝ) * (Y.card : ℝ) = 0
  · rw [h, div_zero]
    norm_num
  · have hpos : 0 < (X.card : ℝ) * (Y.card : ℝ) :=
      lt_of_le_of_ne (by positivity) (Ne.symm h)
    rw [div_le_one hpos]
    exact_mod_cast edgeCount_le_mul E X Y

private lemma edgeCount_eq_mul_edgeDensity {n : ℕ} (E : Finset (Fin n × Fin n))
    {X Y : Finset (Fin n)} (hX : X.Nonempty) (hY : Y.Nonempty) :
    (edgeCount E X Y : ℝ) = (X.card : ℝ) * (Y.card : ℝ) * edgeDensity E X Y := by
  have hXc : (X.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hX.card_ne_zero
  have hYc : (Y.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hY.card_ne_zero
  rw [edgeDensity_eq_edgeCount, mul_div_cancel₀ _ (mul_ne_zero hXc hYc)]

private lemma graphDensity_eq {n : ℕ} (E : Finset (Fin n × Fin n)) :
    graphDensity E = (E.card : ℝ) / ((n : ℝ) * (n : ℝ)) := by
  unfold graphDensity edgeDensity
  have hfilt : ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
      (· ∈ E) = E := by
    ext p
    simp
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

private lemma isEpsRegular_mono {n : ℕ} {E : Finset (Fin n × Fin n)} {ε₁ ε₂ : ℝ}
    {X Y : Finset (Fin n)} (h : IsEpsRegular E ε₁ X Y) (hle : ε₁ ≤ ε₂) :
    IsEpsRegular E ε₂ X Y := by
  refine ⟨h.1, h.2.1, fun A hAX B hBY hA hB hAc hBc => ?_⟩
  have hXnn : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
  have hYnn : (0 : ℝ) ≤ (Y.card : ℝ) := Nat.cast_nonneg _
  exact lt_of_lt_of_le
    (h.2.2 A hAX B hBY hA hB
      (le_trans (mul_le_mul_of_nonneg_right hle hXnn) hAc)
      (le_trans (mul_le_mul_of_nonneg_right hle hYnn) hBc))
    hle

private lemma isEpsSigmaDense_mono {n : ℕ} {E : Finset (Fin n × Fin n)} {ε₁ ε₂ σ₁ σ₂ : ℝ}
    {X Y : Finset (Fin n)} (h : IsEpsSigmaDense E ε₁ σ₁ X Y) (hε : ε₁ ≤ ε₂) (hσ : σ₂ ≤ σ₁) :
    IsEpsSigmaDense E ε₂ σ₂ X Y := by
  refine ⟨h.1, h.2.1, fun A hAX B hBY hA hB hAc hBc => le_trans hσ ?_⟩
  exact h.2.2 A hAX B hBY hA hB
    (le_trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)) hAc)
    (le_trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)) hBc)

private lemma isHoleFree_of_isEpsSigmaDense {n : ℕ} {E : Finset (Fin n × Fin n)}
    {ε σ : ℝ} {X Y : Finset (Fin n)} (h : IsEpsSigmaDense E ε σ X Y) (hσ : 0 < σ) :
    IsHoleFree E ε X Y := by
  refine ⟨h.1, h.2.1, ?_⟩
  rintro ⟨A, hAX, B, hBY, hA, hB, hAc, hBc, hzero⟩
  have hd := h.2.2 A hAX B hBY hA hB hAc hBc
  rw [edgeDensity_eq_edgeCount, hzero, Nat.cast_zero, zero_div] at hd
  linarith

private lemma isHoleFree_of_isEpsRegular {n : ℕ} {E : Finset (Fin n × Fin n)}
    {ε : ℝ} {X Y : Finset (Fin n)} (h : IsEpsRegular E ε X Y) (hd : ε ≤ edgeDensity E X Y) :
    IsHoleFree E ε X Y := by
  refine ⟨h.1, h.2.1, ?_⟩
  rintro ⟨A, hAX, B, hBY, hA, hB, hAc, hBc, hzero⟩
  have hlt := h.2.2 A hAX B hBY hA hB hAc hBc
  rw [edgeDensity_eq_edgeCount, hzero, Nat.cast_zero, zero_div, abs_lt] at hlt
  linarith

private lemma isEpsSigmaDense_of_isEpsRegular {n : ℕ} {E : Finset (Fin n × Fin n)}
    {ε σ : ℝ} {X Y : Finset (Fin n)} (h : IsEpsRegular E ε X Y)
    (hd : σ + ε ≤ edgeDensity E X Y) :
    IsEpsSigmaDense E ε σ X Y := by
  refine ⟨h.1, h.2.1, fun A hAX B hBY hA hB hAc hBc => ?_⟩
  have hlt := (abs_lt.mp (h.2.2 A hAX B hBY hA hB hAc hBc)).1
  linarith

private lemma edgeDensity_eq_one_iff {n : ℕ} {E : Finset (Fin n × Fin n)}
    {X Y : Finset (Fin n)} (hX : X.Nonempty) (hY : Y.Nonempty) :
    edgeDensity E X Y = 1 ↔ ∀ x ∈ X, ∀ y ∈ Y, (x, y) ∈ E := by
  have hpos : 0 < (X.card : ℝ) * (Y.card : ℝ) := by
    exact mul_pos (Nat.cast_pos.mpr hX.card_pos) (Nat.cast_pos.mpr hY.card_pos)
  rw [edgeDensity_eq_edgeCount, div_eq_one_iff_eq hpos.ne']
  norm_cast
  rw [edgeCount, ← Finset.card_product, Finset.card_filter_eq_iff]
  constructor
  · intro h x hx y hy
    exact h (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)
  · rintro h ⟨x, y⟩ hxy
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    exact h x hx y hy

private lemma isEpsRegular_of_complete {n : ℕ} {E : Finset (Fin n × Fin n)}
    {X Y : Finset (Fin n)} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hcomp : ∀ x ∈ X, ∀ y ∈ Y, (x, y) ∈ E) {ε : ℝ} (hε : 0 < ε) :
    IsEpsRegular E ε X Y ∧ edgeDensity E X Y = 1 := by
  have hdXY : edgeDensity E X Y = 1 := (edgeDensity_eq_one_iff hX hY).mpr hcomp
  refine ⟨⟨hX, hY, fun A hAX B hBY hA hB _ _ => ?_⟩, hdXY⟩
  have hdAB : edgeDensity E A B = 1 :=
    (edgeDensity_eq_one_iff hA hB).mpr fun x hx y hy => hcomp x (hAX hx) y (hBY hy)
  rw [hdAB, hdXY, sub_self, abs_zero]
  exact hε

private lemma isEpsSigmaDense_of_complete {n : ℕ} {E : Finset (Fin n × Fin n)}
    {X Y : Finset (Fin n)} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hcomp : ∀ x ∈ X, ∀ y ∈ Y, (x, y) ∈ E) (ε : ℝ) {σ : ℝ} (hσ : σ ≤ 1) :
    IsEpsSigmaDense E ε σ X Y := by
  refine ⟨hX, hY, fun A hAX B hBY hA hB _ _ => ?_⟩
  have hdAB : edgeDensity E A B = 1 :=
    (edgeDensity_eq_one_iff hA hB).mpr fun x hx y hy => hcomp x (hAX hx) y (hBY hy)
  linarith

private lemma isEpsRegular_singleton {n : ℕ} (E : Finset (Fin n × Fin n))
    (x y : Fin n) {ε : ℝ} (hε : 0 < ε) :
    IsEpsRegular E ε {x} {y} := by
  refine ⟨Finset.singleton_nonempty x, Finset.singleton_nonempty y,
    fun A hAX B hBY hA hB _ _ => ?_⟩
  have hAe : A = {x} :=
    (Finset.subset_singleton_iff.mp hAX).resolve_left hA.ne_empty
  have hBe : B = {y} :=
    (Finset.subset_singleton_iff.mp hBY).resolve_left hB.ne_empty
  rw [hAe, hBe, sub_self, abs_zero]
  exact hε

private lemma le_fDense_of_forall {n m : ℕ} {ε d : ℝ} (hmn : m ≤ n)
    (h : ∀ E : Finset (Fin n × Fin n), d ≤ graphDensity E →
      ∃ X Y : Finset (Fin n), IsEpsSigmaDense E ε (d / 2) X Y ∧ m ≤ X.card ∧ m ≤ Y.card) :
    m ≤ fDense n ε d :=
  le_csSup ⟨n, fun _ hk => hk.1⟩ ⟨hmn, h⟩

private lemma fDense_le_of_exists {n M : ℕ} {ε d : ℝ}
    (E : Finset (Fin n × Fin n)) (hd : d ≤ graphDensity E)
    (h : ∀ X Y : Finset (Fin n), IsEpsSigmaDense E ε (d / 2) X Y → min X.card Y.card ≤ M) :
    fDense n ε d ≤ M := by
  unfold fDense
  by_cases hne : ({m : ℕ | m ≤ n ∧ ∀ E' : Finset (Fin n × Fin n), d ≤ graphDensity E' →
      ∃ X Y : Finset (Fin n),
        IsEpsSigmaDense E' ε (d / 2) X Y ∧ m ≤ X.card ∧ m ≤ Y.card}).Nonempty
  · refine csSup_le hne fun m hm => ?_
    rcases hm.2 E hd with ⟨X, Y, hXY, hmX, hmY⟩
    exact le_trans (le_min hmX hmY) (h X Y hXY)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le M

private lemma le_fReg_of_forall {n m : ℕ} {ε d : ℝ} (hmn : m ≤ n)
    (h : ∀ E : Finset (Fin n × Fin n), d ≤ graphDensity E →
      ∃ X Y : Finset (Fin n),
        IsEpsRegular E ε X Y ∧ d / 2 ≤ edgeDensity E X Y ∧ m ≤ X.card ∧ m ≤ Y.card) :
    m ≤ fReg n ε d :=
  le_csSup ⟨n, fun _ hk => hk.1⟩ ⟨hmn, h⟩

private lemma fReg_le_of_exists {n M : ℕ} {ε d : ℝ}
    (E : Finset (Fin n × Fin n)) (hd : d ≤ graphDensity E)
    (h : ∀ X Y : Finset (Fin n), IsEpsRegular E ε X Y → d / 2 ≤ edgeDensity E X Y →
      min X.card Y.card ≤ M) :
    fReg n ε d ≤ M := by
  unfold fReg
  by_cases hne : ({m : ℕ | m ≤ n ∧ ∀ E' : Finset (Fin n × Fin n), d ≤ graphDensity E' →
      ∃ X Y : Finset (Fin n), IsEpsRegular E' ε X Y ∧ d / 2 ≤ edgeDensity E' X Y ∧
        m ≤ X.card ∧ m ≤ Y.card}).Nonempty
  · refine csSup_le hne fun m hm => ?_
    rcases hm.2 E hd with ⟨X, Y, hXY, hdXY, hmX, hmY⟩
    exact le_trans (le_min hmX hmY) (h X Y hXY hdXY)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le M

private lemma fAny_le_of_exists {n M : ℕ} {ε d : ℝ}
    (E : Finset (Fin n × Fin n)) (hd : d ≤ graphDensity E)
    (h : ∀ X Y : Finset (Fin n), IsEpsRegular E ε X Y → min X.card Y.card ≤ M) :
    fAny n ε d ≤ M := by
  unfold fAny
  by_cases hne : ({m : ℕ | m ≤ n ∧ ∀ E' : Finset (Fin n × Fin n), d ≤ graphDensity E' →
      ∃ X Y : Finset (Fin n), IsEpsRegular E' ε X Y ∧ m ≤ X.card ∧ m ≤ Y.card}).Nonempty
  · refine csSup_le hne fun m hm => ?_
    rcases hm.2 E hd with ⟨X, Y, hXY, hmX, hmY⟩
    exact le_trans (le_min hmX hmY) (h X Y hXY)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le M

/-- Double-counting identity averaging `edgeCount E A B` over `A ⊆ X`, `B ⊆ Y` of fixed size. -/
private lemma sum_powersetCard_edgeDensity {n : ℕ} (E : Finset (Fin n × Fin n))
    {X Y : Finset (Fin n)} {s₁ s₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (hX : s₁ ≤ X.card) (hs₂ : 1 ≤ s₂) (hY : s₂ ≤ Y.card) :
    ∑ A ∈ X.powersetCard s₁, ∑ B ∈ Y.powersetCard s₂, edgeDensity E A B =
      ((X.powersetCard s₁).card : ℝ) * ((Y.powersetCard s₂).card : ℝ) * edgeDensity E X Y := by
  have hcount :
      ∀ x ∈ X, ((X.powersetCard s₁).filter (x ∈ ·)).card = (X.card - 1).choose (s₁ - 1) := by
    intro x hx
    have hbij : ((X.powersetCard s₁).filter (x ∈ ·)).card =
        ((X.erase x).powersetCard (s₁ - 1)).card := by
      refine Finset.card_bij (fun A _ => A.erase x) ?_ ?_ ?_
      · intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAp, hxA⟩
        rcases Finset.mem_powersetCard.mp hAp with ⟨hAX, hAc⟩
        refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase x hAX, ?_⟩
        rw [Finset.card_erase_of_mem hxA, hAc]
      · intro A₁ hA₁ A₂ hA₂ heq
        have hx₁ := (Finset.mem_filter.mp hA₁).2
        have hx₂ := (Finset.mem_filter.mp hA₂).2
        rw [← Finset.insert_erase hx₁, heq, Finset.insert_erase hx₂]
      · intro A' hA'
        rcases Finset.mem_powersetCard.mp hA' with ⟨hA'X, hA'c⟩
        have hxnot : x ∉ A' := fun h => (Finset.mem_erase.mp (hA'X h)).1 rfl
        refine ⟨insert x A', Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
          Finset.mem_insert_self x A'⟩, Finset.erase_insert hxnot⟩
        · exact Finset.insert_subset_iff.mpr
            ⟨hx, le_trans hA'X (Finset.erase_subset x X)⟩
        · rw [Finset.card_insert_of_notMem hxnot, hA'c, Nat.sub_add_cancel hs₁]
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hx]
  have hcountY :
      ∀ y ∈ Y, ((Y.powersetCard s₂).filter (y ∈ ·)).card = (Y.card - 1).choose (s₂ - 1) := by
    intro y hy
    have hbij : ((Y.powersetCard s₂).filter (y ∈ ·)).card =
        ((Y.erase y).powersetCard (s₂ - 1)).card := by
      refine Finset.card_bij (fun B _ => B.erase y) ?_ ?_ ?_
      · intro B hB
        rcases Finset.mem_filter.mp hB with ⟨hBp, hyB⟩
        rcases Finset.mem_powersetCard.mp hBp with ⟨hBY, hBc⟩
        refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase y hBY, ?_⟩
        rw [Finset.card_erase_of_mem hyB, hBc]
      · intro B₁ hB₁ B₂ hB₂ heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hB₁).2, heq,
          Finset.insert_erase (Finset.mem_filter.mp hB₂).2]
      · intro B' hB'
        rcases Finset.mem_powersetCard.mp hB' with ⟨hB'Y, hB'c⟩
        have hynot : y ∉ B' := fun h => (Finset.mem_erase.mp (hB'Y h)).1 rfl
        refine ⟨insert y B', Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hy, le_trans hB'Y (Finset.erase_subset y Y)⟩, ?_⟩,
          Finset.mem_insert_self y B'⟩, Finset.erase_insert hynot⟩
        rw [Finset.card_insert_of_notMem hynot, hB'c, Nat.sub_add_cancel hs₂]
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hy]
  have hsum : (∑ A ∈ X.powersetCard s₁, ∑ B ∈ Y.powersetCard s₂, edgeCount E A B) =
      (X.card - 1).choose (s₁ - 1) * (Y.card - 1).choose (s₂ - 1) * edgeCount E X Y := by
    have h1 : ∀ A ∈ X.powersetCard s₁, ∀ B ∈ Y.powersetCard s₂,
        edgeCount E A B = ∑ p ∈ (X ×ˢ Y).filter (· ∈ E),
          if p.1 ∈ A ∧ p.2 ∈ B then 1 else 0 := by
      intro A hA B hB
      have hAX := (Finset.mem_powersetCard.mp hA).1
      have hBY := (Finset.mem_powersetCard.mp hB).1
      rw [← Finset.card_filter]
      refine congrArg Finset.card (Finset.ext fun p => ?_)
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨fun ⟨⟨hp1, hp2⟩, hpE⟩ => ⟨⟨⟨hAX hp1, hBY hp2⟩, hpE⟩, hp1, hp2⟩,
        fun ⟨⟨_, hpE⟩, hp1, hp2⟩ => ⟨⟨hp1, hp2⟩, hpE⟩⟩
    calc ∑ A ∈ X.powersetCard s₁, ∑ B ∈ Y.powersetCard s₂, edgeCount E A B
        = ∑ A ∈ X.powersetCard s₁, ∑ B ∈ Y.powersetCard s₂,
            ∑ p ∈ (X ×ˢ Y).filter (· ∈ E), if p.1 ∈ A ∧ p.2 ∈ B then 1 else 0 :=
          Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB => h1 A hA B hB
      _ = ∑ p ∈ (X ×ˢ Y).filter (· ∈ E),
            ∑ A ∈ X.powersetCard s₁, ∑ B ∈ Y.powersetCard s₂,
              (if p.1 ∈ A then 1 else 0) * (if p.2 ∈ B then 1 else 0) := by
          have hswap : ∑ A ∈ X.powersetCard s₁, ∑ B ∈ Y.powersetCard s₂,
              ∑ p ∈ (X ×ˢ Y).filter (· ∈ E), (if p.1 ∈ A ∧ p.2 ∈ B then 1 else 0) =
              ∑ A ∈ X.powersetCard s₁, ∑ p ∈ (X ×ˢ Y).filter (· ∈ E),
                ∑ B ∈ Y.powersetCard s₂,
                  (if p.1 ∈ A then 1 else 0) * (if p.2 ∈ B then 1 else 0) := by
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun B _ => ?_
            by_cases h1p : p.1 ∈ A <;> by_cases h2p : p.2 ∈ B <;> simp [h1p, h2p]
          rw [hswap, Finset.sum_comm]
      _ = ∑ p ∈ (X ×ˢ Y).filter (· ∈ E),
            (X.card - 1).choose (s₁ - 1) * (Y.card - 1).choose (s₂ - 1) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hpX, hpY⟩
          rw [← Finset.sum_mul_sum, ← Finset.card_filter, ← Finset.card_filter,
            hcount p.1 hpX, hcountY p.2 hpY]
      _ = (X.card - 1).choose (s₁ - 1) * (Y.card - 1).choose (s₂ - 1) * edgeCount E X Y := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm, edgeCount]
  have habs1 : X.card * (X.card - 1).choose (s₁ - 1) = X.card.choose s₁ * s₁ := by
    have hX1 : 1 ≤ X.card := le_trans hs₁ hX
    have := Nat.add_one_mul_choose_eq (X.card - 1) (s₁ - 1)
    rwa [Nat.sub_add_cancel hX1, Nat.sub_add_cancel hs₁] at this
  have habs2 : Y.card * (Y.card - 1).choose (s₂ - 1) = Y.card.choose s₂ * s₂ := by
    have hY1 : 1 ≤ Y.card := le_trans hs₂ hY
    have := Nat.add_one_mul_choose_eq (Y.card - 1) (s₂ - 1)
    rwa [Nat.sub_add_cancel hY1, Nat.sub_add_cancel hs₂] at this
  have hLHS : ∑ A ∈ X.powersetCard s₁, ∑ B ∈ Y.powersetCard s₂, edgeDensity E A B =
      ((∑ A ∈ X.powersetCard s₁, ∑ B ∈ Y.powersetCard s₂, edgeCount E A B : ℕ) : ℝ) /
        ((s₁ : ℝ) * (s₂ : ℝ)) := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [edgeDensity_eq_edgeCount, (Finset.mem_powersetCard.mp hA).2,
      (Finset.mem_powersetCard.mp hB).2]
  rw [hLHS, hsum, Finset.card_powersetCard, Finset.card_powersetCard, edgeDensity_eq_edgeCount]
  have hs1ne : (s₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs2ne : (s₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hXne : (X.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hYne : (Y.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have habs1R : (X.card : ℝ) * ((X.card - 1).choose (s₁ - 1) : ℝ) =
      (X.card.choose s₁ : ℝ) * (s₁ : ℝ) := by exact_mod_cast habs1
  have habs2R : (Y.card : ℝ) * ((Y.card - 1).choose (s₂ - 1) : ℝ) =
      (Y.card.choose s₂ : ℝ) * (s₂ : ℝ) := by exact_mod_cast habs2
  rw [div_eq_iff (mul_ne_zero hs1ne hs2ne)]
  push_cast
  have hmul : (X.card.choose s₁ : ℝ) * (Y.card.choose s₂ : ℝ) *
      ((edgeCount E X Y : ℝ) / ((X.card : ℝ) * (Y.card : ℝ))) * ((s₁ : ℝ) * (s₂ : ℝ)) =
      ((X.card.choose s₁ : ℝ) * (s₁ : ℝ)) * ((Y.card.choose s₂ : ℝ) * (s₂ : ℝ)) *
        (edgeCount E X Y : ℝ) / ((X.card : ℝ) * (Y.card : ℝ)) := by ring
  rw [hmul, ← habs1R, ← habs2R, eq_div_iff (mul_ne_zero hXne hYne)]
  ring

private lemma exists_subpair_density_ge {n : ℕ} (E : Finset (Fin n × Fin n))
    {X Y : Finset (Fin n)} {s₁ s₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (hX : s₁ ≤ X.card) (hs₂ : 1 ≤ s₂) (hY : s₂ ≤ Y.card) :
    ∃ A ⊆ X, ∃ B ⊆ Y, A.card = s₁ ∧ B.card = s₂ ∧ edgeDensity E X Y ≤ edgeDensity E A B := by
  have hneX : (X.powersetCard s₁).Nonempty := Finset.powersetCard_nonempty.mpr hX
  have hneY : (Y.powersetCard s₂).Nonempty := Finset.powersetCard_nonempty.mpr hY
  have hid := sum_powersetCard_edgeDensity E hs₁ hX hs₂ hY
  by_contra hno
  have hlt : ∀ p ∈ (X.powersetCard s₁) ×ˢ (Y.powersetCard s₂),
      edgeDensity E p.1 p.2 < edgeDensity E X Y := by
    rintro ⟨A, B⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hA, hB⟩
    rcases Finset.mem_powersetCard.mp hA with ⟨hAX, hAc⟩
    rcases Finset.mem_powersetCard.mp hB with ⟨hBY, hBc⟩
    exact lt_of_not_ge fun hge => hno ⟨A, hAX, B, hBY, hAc, hBc, hge⟩
  have hsumlt := Finset.sum_lt_sum_of_nonempty (hneX.product hneY) hlt
  rw [Finset.sum_product, Finset.sum_const, Finset.card_product, nsmul_eq_mul,
    Nat.cast_mul] at hsumlt
  linarith

private lemma exists_subpair_density_le {n : ℕ} (E : Finset (Fin n × Fin n))
    {X Y : Finset (Fin n)} {s₁ s₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (hX : s₁ ≤ X.card) (hs₂ : 1 ≤ s₂) (hY : s₂ ≤ Y.card) :
    ∃ A ⊆ X, ∃ B ⊆ Y, A.card = s₁ ∧ B.card = s₂ ∧ edgeDensity E A B ≤ edgeDensity E X Y := by
  have hneX : (X.powersetCard s₁).Nonempty := Finset.powersetCard_nonempty.mpr hX
  have hneY : (Y.powersetCard s₂).Nonempty := Finset.powersetCard_nonempty.mpr hY
  have hid := sum_powersetCard_edgeDensity E hs₁ hX hs₂ hY
  by_contra hno
  have hgt : ∀ p ∈ (X.powersetCard s₁) ×ˢ (Y.powersetCard s₂),
      edgeDensity E X Y < edgeDensity E p.1 p.2 := by
    rintro ⟨A, B⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hA, hB⟩
    rcases Finset.mem_powersetCard.mp hA with ⟨hAX, hAc⟩
    rcases Finset.mem_powersetCard.mp hB with ⟨hBY, hBc⟩
    exact lt_of_not_ge fun hle => hno ⟨A, hAX, B, hBY, hAc, hBc, hle⟩
  have hsumgt := Finset.sum_lt_sum_of_nonempty (hneX.product hneY) hgt
  rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul,
    Finset.sum_product] at hsumgt
  linarith

/-! ### Section 2: Binomial, entropy-Pinsker, quartic Rademacher, and McDiarmid inequalities -/

private lemma exp_one_gt : (2.7 : ℝ) < Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (zero_le_one' ℝ) 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

private lemma exp_one_lt : Real.exp 1 < 2.72 := by
  have h := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 5) (by norm_num)
  rcases abs_le.mp h with ⟨_, hu⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hu
  norm_num at hu
  linarith

private lemma log_two_gt : (0.69 : ℝ) < Real.log 2 := by
  have he : Real.exp 0.69 < 2 := by
    have h := Real.exp_bound (x := (0.69 : ℝ)) (by norm_num) (n := 5) (by norm_num)
    rcases abs_le.mp h with ⟨_, hu⟩
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hu
    norm_num at hu
    linarith
  calc (0.69 : ℝ) = Real.log (Real.exp 0.69) := (Real.log_exp _).symm
    _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) he

private lemma log_two_lt : Real.log 2 < 0.6932 := by
  have he : (2 : ℝ) < Real.exp 0.6932 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.6932) 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  calc Real.log 2 < Real.log (Real.exp 0.6932) := Real.log_lt_log (by norm_num) he
    _ = 0.6932 := Real.log_exp _

private lemma choose_le_pow (n m : ℕ) : (n.choose m : ℝ) ≤ (n : ℝ) ^ m := by
  have hnat : n.choose m ≤ n ^ m := by
    have h1 : n.descFactorial m = m.factorial * n.choose m :=
      Nat.descFactorial_eq_factorial_mul_choose n m
    have h2 : n.descFactorial m ≤ n ^ m := Nat.descFactorial_le_pow n m
    exact le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)) (h1 ▸ h2)
  exact_mod_cast hnat

private lemma choose_le_exp_mul_div_pow (n h : ℕ) (hh : 1 ≤ h) :
    (n.choose h : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (h : ℝ)) ^ h := by
  by_cases hhn : h ≤ n
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans hh hhn)
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    have hbin : (n.choose h : ℝ) * ((h : ℝ) / (n : ℝ)) ^ h ≤ (1 + (h : ℝ) / (n : ℝ)) ^ n := by
      have hterm : (n.choose h : ℝ) * ((h : ℝ) / (n : ℝ)) ^ h =
          ((h : ℝ) / (n : ℝ)) ^ h * 1 ^ (n - h) * (n.choose h : ℝ) := by ring
      rw [add_comm (1 : ℝ), add_pow, hterm]
      exact Finset.single_le_sum
        (f := fun k => ((h : ℝ) / (n : ℝ)) ^ k * 1 ^ (n - k) * (n.choose k : ℝ))
        (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hhn))
    have hexp : (1 + (h : ℝ) / (n : ℝ)) ^ n ≤ (Real.exp 1) ^ h := by
      have h1 : 1 + (h : ℝ) / (n : ℝ) ≤ Real.exp ((h : ℝ) / (n : ℝ)) := by
        linarith [Real.add_one_le_exp ((h : ℝ) / (n : ℝ))]
      calc (1 + (h : ℝ) / (n : ℝ)) ^ n
          ≤ (Real.exp ((h : ℝ) / (n : ℝ))) ^ n :=
            pow_le_pow_left₀ (by positivity) h1 n
        _ = Real.exp ((n : ℝ) * ((h : ℝ) / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
        _ = Real.exp (h : ℝ) := by rw [mul_div_cancel₀ _ hn_pos.ne']
        _ = (Real.exp 1) ^ h := by rw [← Real.exp_nat_mul, mul_one]
    have hcomb := le_trans hbin hexp
    have hdiv_pos : 0 < ((h : ℝ) / (n : ℝ)) ^ h := pow_pos (div_pos hh_pos hn_pos) h
    rw [← mul_le_mul_iff_left₀ hdiv_pos]
    calc (n.choose h : ℝ) * ((h : ℝ) / (n : ℝ)) ^ h
        ≤ (Real.exp 1) ^ h := hcomb
      _ = (Real.exp 1 * (n : ℝ) / (h : ℝ)) ^ h * ((h : ℝ) / (n : ℝ)) ^ h := by
          rw [← mul_pow]
          congr 1
          field_simp
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    positivity

/-- Elementary unweighted AM-GM inequality deduced directly from `Real.log_le_sub_one_of_pos`. -/
private lemma prod_le_mean_pow {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (hS : S.Nonempty) :
    ∏ i ∈ S, f i ≤ ((∑ i ∈ S, f i) / (S.card : ℝ)) ^ S.card := by
  by_cases hzero : ∃ i ∈ S, f i = 0
  · rcases hzero with ⟨i, hi, hfi⟩
    rw [Finset.prod_eq_zero hi hfi]
    exact pow_nonneg (div_nonneg (Finset.sum_nonneg hf) (Nat.cast_nonneg _)) _
  · have hfpos : ∀ i ∈ S, 0 < f i := fun i hi =>
      lt_of_le_of_ne (hf i hi) fun h => hzero ⟨i, hi, h.symm⟩
    set μ : ℝ := (∑ i ∈ S, f i) / (S.card : ℝ)
    have hSc : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have hμ : 0 < μ := div_pos (Finset.sum_pos hfpos hS) hSc
    have hprod_pos : 0 < ∏ i ∈ S, f i := Finset.prod_pos hfpos
    have hlog : ∀ i ∈ S, Real.log (f i / μ) ≤ f i / μ - 1 := fun i hi =>
      Real.log_le_sub_one_of_pos (div_pos (hfpos i hi) hμ)
    have hsum : ∑ i ∈ S, Real.log (f i / μ) ≤ 0 := by
      calc ∑ i ∈ S, Real.log (f i / μ)
          ≤ ∑ i ∈ S, (f i / μ - 1) := Finset.sum_le_sum hlog
        _ = (∑ i ∈ S, f i) / μ - (S.card : ℝ) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = 0 := by
            have hμeq : ∑ i ∈ S, f i = μ * (S.card : ℝ) := by
              dsimp only [μ]; rw [div_mul_cancel₀ _ hSc.ne']
            rw [hμeq, mul_div_cancel_left₀ _ hμ.ne', sub_self]
    have hlogp : Real.log ((∏ i ∈ S, f i) / μ ^ S.card) ≤ 0 := by
      have heq : (∏ i ∈ S, f i) / μ ^ S.card = ∏ i ∈ S, (f i / μ) := by
        rw [Finset.prod_div_distrib, Finset.prod_const]
      rw [heq, Real.log_prod fun i hi => (div_pos (hfpos i hi) hμ).ne']
      exact hsum
    have hle1 : (∏ i ∈ S, f i) / μ ^ S.card ≤ 1 := by
      have := Real.exp_le_exp.mpr hlogp
      rwa [Real.exp_log (div_pos hprod_pos (pow_pos hμ _)), Real.exp_zero] at this
    exact (div_le_one (pow_pos hμ _)).mp hle1

/-- Frequent-coordinate tail bound: if `F₁, ..., F_t ⊆ Fin k` satisfy `∑ |F_s| ≤ k * t / 2`, then
at most `k ^ t * 2 ^ (-t / 7)` vectors `u : Fin t → Fin k` miss `F_s` in at most `t / 8`
coordinates. -/
private lemma frequent_coord_tail {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k)
    (F : Fin t → Finset (Fin k))
    (hsum : 2 * ∑ s : Fin t, (F s).card ≤ k * t) :
    (((Finset.univ : Finset (Fin t → Fin k)).filter
        (fun u => ((Finset.univ : Finset (Fin t)).filter (fun s => u s ∉ F s)).card ≤
          t / 8)).card : ℝ) ≤
      (k : ℝ) ^ t * (2 : ℝ) ^ (-(t : ℝ) / 7) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  set badSet := (Finset.univ : Finset (Fin t)).powerset.filter (fun R => R.card ≤ t / 8)
  have hpart : ((Finset.univ : Finset (Fin t → Fin k)).filter
      (fun u => ((Finset.univ : Finset (Fin t)).filter (fun s => u s ∉ F s)).card ≤
        t / 8)).card ≤
      ∑ R ∈ badSet, (∏ _s ∈ R, k) * (∏ s ∈ Finset.univ \ R, (F s).card) := by
    have hsub : ((Finset.univ : Finset (Fin t → Fin k)).filter
        (fun u => ((Finset.univ : Finset (Fin t)).filter (fun s => u s ∉ F s)).card ≤
          t / 8)).card =
        ∑ R ∈ badSet, ((Finset.univ : Finset (Fin t → Fin k)).filter
          (fun u => (Finset.univ.filter (fun s => u s ∉ F s)) = R)).card := by
      rw [← Finset.card_biUnion]
      · refine congrArg Finset.card (Finset.ext fun u => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, badSet,
          Finset.mem_powerset]
        exact ⟨fun h => ⟨_, ⟨Finset.subset_univ _, h⟩, rfl⟩, fun ⟨_, ⟨_, h⟩, he⟩ => he ▸ h⟩
      · intro R₁ _ R₂ _ hne
        exact Finset.disjoint_left.mpr fun u h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hsub]
    refine Finset.sum_le_sum fun R _ => ?_
    have hpi : ((Finset.univ : Finset (Fin t → Fin k)).filter
        (fun u => (Finset.univ.filter (fun s => u s ∉ F s)) = R)).card ≤
        (Fintype.piFinset (fun s : Fin t => if s ∈ R then Finset.univ else F s)).card := by
      refine Finset.card_le_card fun u hu => ?_
      have hR := (Finset.mem_filter.mp hu).2
      refine Fintype.mem_piFinset.mpr fun s => ?_
      by_cases hs : s ∈ R
      · simp [hs]
      · simp only [hs, ↓reduceIte]
        by_contra hnot
        exact hs (hR ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ s, hnot⟩)
    refine le_trans hpi ?_
    rw [Fintype.card_piFinset]
    have hsplit : (∏ s : Fin t, (if s ∈ R then (Finset.univ : Finset (Fin k)) else F s).card) =
        (∏ s ∈ R, (if s ∈ R then (Finset.univ : Finset (Fin k)) else F s).card) *
        (∏ s ∈ Finset.univ \ R,
          (if s ∈ R then (Finset.univ : Finset (Fin k)) else F s).card) := by
      rw [← Finset.prod_union (Finset.disjoint_sdiff)]
      congr 1
      ext s
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and]
      tauto
    rw [hsplit]
    have hp1 : (∏ s ∈ R, (if s ∈ R then (Finset.univ : Finset (Fin k)) else F s).card) =
        ∏ _s ∈ R, k := by
      refine Finset.prod_congr rfl fun s hs => ?_
      simp [hs]
    have hp2 : (∏ s ∈ Finset.univ \ R,
        (if s ∈ R then (Finset.univ : Finset (Fin k)) else F s).card) =
        ∏ s ∈ Finset.univ \ R, (F s).card := by
      refine Finset.prod_congr rfl fun s hs => ?_
      have hns : s ∉ R := (Finset.mem_sdiff.mp hs).2
      simp [hns]
    rw [hp1, hp2]
  have hterm : ∀ R ∈ badSet,
      ((∏ _s ∈ R, k : ℕ) : ℝ) * ((∏ s ∈ Finset.univ \ R, (F s).card : ℕ) : ℝ) ≤
        (k : ℝ) ^ t * ((4 : ℝ) / 7) ^ ((7 : ℝ) * (t : ℝ) / 8) := by
    intro R hR
    have hRc : R.card ≤ t / 8 := (Finset.mem_filter.mp hR).2
    have hRc_le : 8 * R.card ≤ t := by omega
    set S := (Finset.univ : Finset (Fin t)) \ R
    have hSc : S.card = t - R.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ, Fintype.card_fin]
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have h78 : (7 : ℝ) * (t : ℝ) / 8 ≤ (S.card : ℝ) := by
      have : 7 * t ≤ 8 * S.card := by omega
      have hR' : (7 : ℝ) * (t : ℝ) ≤ 8 * (S.card : ℝ) := by exact_mod_cast this
      linarith
    have hamgm : (∏ s ∈ S, ((F s).card : ℝ) / (k : ℝ)) ≤
        (((t : ℝ) / 2) / (S.card : ℝ)) ^ S.card := by
      refine le_trans (prod_le_mean_pow S (fun s => ((F s).card : ℝ) / (k : ℝ))
        (fun _ _ => by positivity) hSne) ?_
      refine pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
        (Nat.cast_nonneg _)) ?_ S.card
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [← Finset.sum_div]
      have hsumS : ∑ s ∈ S, ((F s).card : ℝ) ≤ ∑ s : Fin t, ((F s).card : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
      have hsumR : 2 * ∑ s : Fin t, ((F s).card : ℝ) ≤ (k : ℝ) * (t : ℝ) := by
        exact_mod_cast hsum
      rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hbase : ((t : ℝ) / 2) / (S.card : ℝ) ≤ 4 / 7 := by
      have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
      rw [div_le_iff₀ hSpos]
      linarith
    have hpow : (((t : ℝ) / 2) / (S.card : ℝ)) ^ S.card ≤
        ((4 : ℝ) / 7) ^ ((7 : ℝ) * (t : ℝ) / 8) := by
      calc (((t : ℝ) / 2) / (S.card : ℝ)) ^ S.card
          ≤ ((4 : ℝ) / 7) ^ S.card := pow_le_pow_left₀ (by positivity) hbase S.card
        _ = ((4 : ℝ) / 7) ^ (S.card : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ ((4 : ℝ) / 7) ^ ((7 : ℝ) * (t : ℝ) / 8) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h78
    have hprod_eq : ((∏ _s ∈ R, k : ℕ) : ℝ) * ((∏ s ∈ S, (F s).card : ℕ) : ℝ) =
        (k : ℝ) ^ t * (∏ s ∈ S, ((F s).card : ℝ) / (k : ℝ)) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.prod_const]
      push_cast
      have hkt : (k : ℝ) ^ t = (k : ℝ) ^ R.card * (k : ℝ) ^ S.card := by
        rw [← pow_add]
        congr 1
        omega
      rw [hkt, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero S.card hk_pos.ne')]
    rw [hprod_eq]
    exact mul_le_mul_of_nonneg_left (le_trans hamgm hpow) (by positivity)
  have hcard_bad : (badSet.card : ℝ) ≤
      (7 : ℝ) ^ ((t : ℝ) / 8) * ((8 : ℝ) / 7) ^ t := by
    have h1 : (badSet.card : ℝ) * ((1 : ℝ) / 7) ^ ((t : ℝ) / 8) ≤
        ∑ R ∈ (Finset.univ : Finset (Fin t)).powerset, ((1 : ℝ) / 7) ^ R.card := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
      refine le_trans (Finset.sum_le_sum fun R hR => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity))
      rw [Nat.cast_one, one_mul, ← Real.rpow_natCast]
      have hRc : (R.card : ℝ) ≤ (t : ℝ) / 8 := by
        have h8 : 8 * R.card ≤ t := by have := (Finset.mem_filter.mp hR).2; omega
        have h8R : (8 : ℝ) * (R.card : ℝ) ≤ (t : ℝ) := by exact_mod_cast h8
        linarith
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hRc
    have h2 : ∑ R ∈ (Finset.univ : Finset (Fin t)).powerset, ((1 : ℝ) / 7) ^ R.card =
        ((8 : ℝ) / 7) ^ t := by
      have hbin : ((1 : ℝ) / 7 + 1) ^ t =
          ∑ m ∈ Finset.range (t + 1), ((1 : ℝ) / 7) ^ m * 1 ^ (t - m) * (t.choose m : ℝ) :=
        add_pow _ _ t
      have h87 : (1 : ℝ) / 7 + 1 = 8 / 7 := by norm_num
      rw [h87] at hbin
      rw [hbin, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
        (fun R _ => Finset.mem_range.mpr (Nat.lt_succ_of_le
          (by simpa using Finset.card_le_univ R)))]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hpc : (Finset.univ : Finset (Fin t)).powerset.filter (fun R => R.card = m) =
          (Finset.univ : Finset (Fin t)).powersetCard m := by
        ext R; simp [Finset.mem_powersetCard]
      rw [hpc]
      have hcon : ∑ R ∈ (Finset.univ : Finset (Fin t)).powersetCard m,
          ((1 : ℝ) / 7) ^ R.card =
          ∑ _R ∈ (Finset.univ : Finset (Fin t)).powersetCard m, ((1 : ℝ) / 7) ^ m :=
        Finset.sum_congr rfl fun R hR => by rw [(Finset.mem_powersetCard.mp hR).2]
      rw [hcon, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, one_pow, mul_one, mul_comm]
    have h7inv : ((1 : ℝ) / 7) ^ ((t : ℝ) / 8) * (7 : ℝ) ^ ((t : ℝ) / 8) = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    calc (badSet.card : ℝ)
        = (badSet.card : ℝ) * ((1 : ℝ) / 7) ^ ((t : ℝ) / 8) * (7 : ℝ) ^ ((t : ℝ) / 8) := by
          rw [mul_assoc, h7inv, mul_one]
      _ ≤ ((8 : ℝ) / 7) ^ t * (7 : ℝ) ^ ((t : ℝ) / 8) :=
          mul_le_mul_of_nonneg_right (h2 ▸ h1) (by positivity)
      _ = (7 : ℝ) ^ ((t : ℝ) / 8) * ((8 : ℝ) / 7) ^ t := mul_comm _ _
  have hbase_lt : (7 : ℝ) ^ ((t : ℝ) / 8) * ((8 : ℝ) / 7) ^ t *
      ((4 : ℝ) / 7) ^ ((7 : ℝ) * (t : ℝ) / 8) ≤ (2 : ℝ) ^ (-(t : ℝ) / 7) := by
    have hfactor : (7 : ℝ) ^ ((t : ℝ) / 8) * ((8 : ℝ) / 7) ^ t *
        ((4 : ℝ) / 7) ^ ((7 : ℝ) * (t : ℝ) / 8) =
        (((2 : ℝ) ^ (38 : ℕ) / (49 : ℝ) ^ (7 : ℕ)) ^ ((1 : ℝ) / 8)) ^ (t : ℝ) := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div]
      rw [← Real.rpow_natCast ((8 : ℝ) / 7) t]
      have h8 : (t : ℝ) = 8 * ((t : ℝ) / 8) := by ring
      have h7 : (7 : ℝ) * (t : ℝ) / 8 = 7 * ((t : ℝ) / 8) := by ring
      rw [h7, Real.rpow_mul (by norm_num), Real.rpow_ofNat]
      conv_lhs =>
        arg 1; arg 2; arg 2
        rw [h8]
      rw [Real.rpow_mul (by norm_num), Real.rpow_ofNat]
      rw [← Real.mul_rpow (by positivity) (by positivity),
        ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      norm_num
    have hrhs : (2 : ℝ) ^ (-(t : ℝ) / 7) = ((2 : ℝ) ^ (-(1 : ℝ) / 7)) ^ (t : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    rw [hfactor, hrhs]
    refine Real.rpow_le_rpow (by positivity) ?_ ht_pos.le
    have hpow56 : (((2 : ℝ) ^ (38 : ℕ) / (49 : ℝ) ^ (7 : ℕ)) ^ ((1 : ℝ) / 8)) ^ (56 : ℕ) ≤
        ((2 : ℝ) ^ (-(1 : ℝ) / 7)) ^ (56 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      have he1 : (1 : ℝ) / 8 * (56 : ℕ) = (7 : ℕ) := by norm_num
      have he2 : -(1 : ℝ) / 7 * (56 : ℕ) = -(8 : ℝ) := by norm_num
      have h274 : (2 : ℝ) ^ (38 * 7) * (2 : ℝ) ^ (8 : ℕ) ≤ (49 : ℝ) ^ (7 * 7) := by
        have ha : (2 : ℝ) ^ (39 : ℕ) ≤ (5 : ℝ) / 6 * (49 : ℝ) ^ (7 : ℕ) := by norm_num
        have hb : ((5 : ℝ) / 6) ^ (7 : ℕ) * 2 ≤ 1 := by norm_num
        calc (2 : ℝ) ^ (38 * 7) * (2 : ℝ) ^ (8 : ℕ)
            = ((2 : ℝ) ^ (39 : ℕ)) ^ (7 : ℕ) * 2 := by
                rw [← pow_add, ← pow_mul, ← pow_succ]
          _ ≤ ((5 : ℝ) / 6 * (49 : ℝ) ^ (7 : ℕ)) ^ (7 : ℕ) * 2 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha 7) (by norm_num)
          _ = (((5 : ℝ) / 6) ^ (7 : ℕ) * 2) * (49 : ℝ) ^ (7 * 7) := by rw [mul_pow, ← pow_mul]; ring
          _ ≤ 1 * (49 : ℝ) ^ (7 * 7) :=
              mul_le_mul_of_nonneg_right hb (by positivity)
          _ = (49 : ℝ) ^ (7 * 7) := one_mul _
      rw [he1, he2, Real.rpow_natCast,
        show -(8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast, div_pow, ← pow_mul, ← pow_mul,
        div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact h274
    by_contra hgt
    have hlt56 : ((2 : ℝ) ^ (-(1 : ℝ) / 7)) ^ (56 : ℕ) <
        (((2 : ℝ) ^ (38 : ℕ) / (49 : ℝ) ^ (7 : ℕ)) ^ ((1 : ℝ) / 8)) ^ (56 : ℕ) :=
      pow_lt_pow_left₀ (lt_of_not_ge hgt) (by positivity) (by norm_num)
    linarith
  have hpartR : (((Finset.univ : Finset (Fin t → Fin k)).filter
      (fun u => ((Finset.univ : Finset (Fin t)).filter (fun s => u s ∉ F s)).card ≤
        t / 8)).card : ℝ) ≤
      ∑ R ∈ badSet, ((∏ _s ∈ R, k : ℕ) : ℝ) *
        ((∏ s ∈ Finset.univ \ R, (F s).card : ℕ) : ℝ) := by
    exact_mod_cast hpart
  calc (((Finset.univ : Finset (Fin t → Fin k)).filter
        (fun u => ((Finset.univ : Finset (Fin t)).filter (fun s => u s ∉ F s)).card ≤
          t / 8)).card : ℝ)
      ≤ ∑ R ∈ badSet, (k : ℝ) ^ t * ((4 : ℝ) / 7) ^ ((7 : ℝ) * (t : ℝ) / 8) :=
        le_trans hpartR (Finset.sum_le_sum hterm)
    _ = (k : ℝ) ^ t * ((badSet.card : ℝ) * ((4 : ℝ) / 7) ^ ((7 : ℝ) * (t : ℝ) / 8)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (k : ℝ) ^ t * ((7 : ℝ) ^ ((t : ℝ) / 8) * ((8 : ℝ) / 7) ^ t *
          ((4 : ℝ) / 7) ^ ((7 : ℝ) * (t : ℝ) / 8)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcard_bad (by positivity)) (by positivity)
    _ ≤ (k : ℝ) ^ t * (2 : ℝ) ^ (-(t : ℝ) / 7) :=
        mul_le_mul_of_nonneg_left hbase_lt (by positivity)

/-- Lower-tail Chernoff bound for independent `(Fin 4 → Fin 3)` blocks (each all-zero with
probability `1 / 81`): the fraction of configurations with fewer than `|ι| / 162` all-zero blocks
is at most `exp (-|ι| / 648)`. -/
private lemma chernoff_block4_fin3 {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (((Finset.univ : Finset (ι → Fin 4 → Fin 3)).filter
        (fun ω => (162 : ℝ) *
          (((Finset.univ : Finset ι).filter (fun i => ∀ q : Fin 4, ω i q = 0)).card : ℝ) <
            (Fintype.card ι : ℝ))).card : ℝ) ≤
      ((Fintype.card (ι → Fin 4 → Fin 3) : ℕ) : ℝ) *
        Real.exp (-((Fintype.card ι : ℝ) / 648)) := by
  let hit : (Fin 4 → Fin 3) → Prop := fun b => ∀ q : Fin 4, b q = 0
  have hcard_block : Fintype.card (Fin 4 → Fin 3) = 81 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_num
  have hcard_hit : ((Finset.univ : Finset (Fin 4 → Fin 3)).filter hit).card = 1 := by
    have heq : (Finset.univ : Finset (Fin 4 → Fin 3)).filter hit = {fun _ => 0} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hit,
        funext_iff]
    rw [heq, Finset.card_singleton]
  have h1f : ∑ b : Fin 4 → Fin 3, (if hit b then (1 / 2 : ℝ) else 1) = 81 * (161 / 162 : ℝ) := by
    have hsplit : ∑ b : Fin 4 → Fin 3, (if hit b then (1 / 2 : ℝ) else 1) =
        ∑ b : Fin 4 → Fin 3, ((1 : ℝ) - if hit b then (1 / 2 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : hit b <;> simp [hb]; norm_num
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard_block,
      ← Finset.sum_filter, Finset.sum_const, hcard_hit]
    norm_num
  have hmgf : ∑ ω : ι → Fin 4 → Fin 3,
      (1 / 2 : ℝ) ^ ((Finset.univ : Finset ι).filter (fun i => hit (ω i))).card =
      ((Fintype.card (ι → Fin 4 → Fin 3) : ℕ) : ℝ) * (161 / 162 : ℝ) ^ Fintype.card ι := by
    have hprod : ∀ ω : ι → Fin 4 → Fin 3,
        (1 / 2 : ℝ) ^ ((Finset.univ : Finset ι).filter (fun i => hit (ω i))).card =
          ∏ i : ι, (if hit (ω i) then (1 / 2 : ℝ) else 1) := by
      intro ω
      rw [← Finset.prod_filter, Finset.prod_const]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (f := fun (_ : ι) b => if hit b then (1 / 2 : ℝ) else 1)]
    simp_rw [h1f]
    rw [Finset.prod_const, Finset.card_univ, mul_pow, Fintype.card_fun, hcard_block, Nat.cast_pow]
    norm_num
  set Bad := (Finset.univ : Finset (ι → Fin 4 → Fin 3)).filter
    (fun ω => (162 : ℝ) *
      (((Finset.univ : Finset ι).filter (fun i => hit (ω i))).card : ℝ) < (Fintype.card ι : ℝ))
  have hmarkov : (Bad.card : ℝ) * (1 / 2 : ℝ) ^ ((Fintype.card ι : ℝ) / 162) ≤
      ∑ ω : ι → Fin 4 → Fin 3,
        (1 / 2 : ℝ) ^ ((Finset.univ : Finset ι).filter (fun i => hit (ω i))).card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun ω hω => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => by positivity))
    rw [Nat.cast_one, one_mul, ← Real.rpow_natCast]
    have hlt : (((Finset.univ : Finset ι).filter (fun i => hit (ω i))).card : ℝ) ≤
        (Fintype.card ι : ℝ) / 162 := by
      have := (Finset.mem_filter.mp hω).2
      linarith
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hlt
  have hstep : (161 / 162 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 162) ≤ Real.exp (-(1 : ℝ) / 648) := by
    have h161 : (161 / 162 : ℝ) ≤ Real.exp (-(1 : ℝ) / 162) := by
      have := Real.add_one_le_exp (-(1 : ℝ) / 162)
      linarith
    have h2 : (2 : ℝ) ^ ((1 : ℝ) / 162) ≤ Real.exp ((3 : ℝ) / 4 / 162) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine Real.exp_le_exp.mpr ?_
      have hlog2 : Real.log 2 ≤ 3 / 4 := by
        have h := Real.add_one_le_exp ((3 : ℝ) / 4)
        have h2le : (2 : ℝ) ≤ Real.exp ((3 : ℝ) / 4) := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr h2le
      nlinarith
    calc (161 / 162 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 162)
        ≤ Real.exp (-(1 : ℝ) / 162) * Real.exp ((3 : ℝ) / 4 / 162) :=
          mul_le_mul h161 h2 (by positivity) (by positivity)
      _ = Real.exp (-(1 : ℝ) / 648) := by
          rw [← Real.exp_add]
          congr 1
          norm_num
  have hcancel : (1 / 2 : ℝ) ^ ((Fintype.card ι : ℝ) / 162) *
      (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 162) = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  calc (Bad.card : ℝ)
      = (Bad.card : ℝ) * (1 / 2 : ℝ) ^ ((Fintype.card ι : ℝ) / 162) *
          (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 162) := by
        rw [mul_assoc, hcancel, mul_one]
    _ ≤ ((Fintype.card (ι → Fin 4 → Fin 3) : ℕ) : ℝ) *
          ((161 / 162 : ℝ) ^ Fintype.card ι * (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 162)) := by
        rw [← mul_assoc]
        exact hmgf ▸ mul_le_mul_of_nonneg_right hmarkov (by positivity)
    _ = ((Fintype.card (ι → Fin 4 → Fin 3) : ℕ) : ℝ) *
          ((161 / 162 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 162)) ^ Fintype.card ι := by
        congr 1
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
          one_div_mul_eq_div]
    _ ≤ ((Fintype.card (ι → Fin 4 → Fin 3) : ℕ) : ℝ) *
          (Real.exp (-(1 : ℝ) / 648)) ^ Fintype.card ι :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hstep _) (by positivity)
    _ = ((Fintype.card (ι → Fin 4 → Fin 3) : ℕ) : ℝ) *
          Real.exp (-((Fintype.card ι : ℝ) / 648)) := by
        rw [← Real.exp_nat_mul]
        congr 2
        ring

/-- Scalar Csiszar-Kullback-Pinsker bound `3 * (t - 1) ^ 2 ≤ (2 * t + 4) * (t * log t - t + 1)`
for all `t ≥ 0` (using the convention `0 * log 0 = 0`). -/
private lemma scalar_pinsker (t : ℝ) (ht : 0 ≤ t) :
    3 * (t - 1) ^ 2 ≤ (2 * t + 4) * (t * Real.log t - t + 1) := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · norm_num
  · let g : ℝ → ℝ := fun x => x * Real.log x - x + 1 - 3 * (x - 1) ^ 2 / (2 * x + 4)
    suffices hg : 0 ≤ g t by
      have hpos : 0 < 2 * t + 4 := by linarith
      dsimp only [g] at hg
      have := mul_nonneg hpos.le hg
      have hsimp : (2 * t + 4) * (3 * (t - 1) ^ 2 / (2 * t + 4)) = 3 * (t - 1) ^ 2 :=
        mul_div_cancel₀ _ hpos.ne'
      linarith
    let g' : ℝ → ℝ := fun x => Real.log x - 6 * (x - 1) * (x + 5) / (2 * x + 4) ^ 2
    have hderiv_g : ∀ x > (0 : ℝ), HasDerivAt g (g' x) x := by
      intro x hx
      have hden : 2 * x + 4 ≠ 0 := by linarith
      have h1 : HasDerivAt (fun y => y * Real.log y - y + 1) (Real.log x) x := by
        have hmul : HasDerivAt (fun y => y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
          (hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')
        have hsub : HasDerivAt (fun y => y * Real.log y - y + 1)
            (1 * Real.log x + x * x⁻¹ - 1) x :=
          (hmul.sub (hasDerivAt_id x)).add_const (1 : ℝ)
        rwa [one_mul, mul_inv_cancel₀ hx.ne', add_sub_cancel_right] at hsub
      have hnum : HasDerivAt (fun y => 3 * (y - 1) ^ 2) (6 * (x - 1)) x := by
        have hp : HasDerivAt (fun y => (y - 1) ^ 2) ((2 : ℕ) * (x - 1) ^ (2 - 1) * 1) x :=
          ((hasDerivAt_id x).sub_const (1 : ℝ)).pow 2
        have hc : HasDerivAt (fun y => 3 * (y - 1) ^ 2)
            (3 * ((2 : ℕ) * (x - 1) ^ (2 - 1) * 1)) x := hp.const_mul (3 : ℝ)
        exact (show 3 * ((2 : ℕ) * (x - 1) ^ (2 - 1) * 1) = 6 * (x - 1) by norm_num; ring) ▸ hc
      have hdn : HasDerivAt (fun y => 2 * y + 4) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).add_const (4 : ℝ)
      have hfg : HasDerivAt g (Real.log x - (6 * (x - 1) * (2 * x + 4) - 3 * (x - 1) ^ 2 * 2) /
          (2 * x + 4) ^ 2) x := h1.sub (hnum.div hdn hden)
      have hge : Real.log x - (6 * (x - 1) * (2 * x + 4) - 3 * (x - 1) ^ 2 * 2) /
          (2 * x + 4) ^ 2 = g' x := by
        dsimp only [g']; congr 1; ring
      exact hge ▸ hfg
    have hderiv_g' : ∀ x > (0 : ℝ),
        HasDerivAt g' (((x - 1) ^ 2 * (x + 8)) / (x * (x + 2) ^ 3)) x := by
      intro x hx
      have hden : (2 * x + 4) ^ 2 ≠ 0 := by positivity
      have hnum : HasDerivAt (fun y => 6 * (y - 1) * (y + 5)) (12 * x + 24) x := by
        have ha : HasDerivAt (fun y => 6 * (y - 1)) (6 * 1) x :=
          ((hasDerivAt_id x).sub_const (1 : ℝ)).const_mul (6 : ℝ)
        have hb : HasDerivAt (fun y => y + 5) 1 x := (hasDerivAt_id x).add_const (5 : ℝ)
        have hm : HasDerivAt (fun y => 6 * (y - 1) * (y + 5))
            (6 * 1 * (x + 5) + 6 * (x - 1) * 1) x := ha.mul hb
        exact (show 6 * 1 * (x + 5) + 6 * (x - 1) * 1 = 12 * x + 24 by ring) ▸ hm
      have hdn : HasDerivAt (fun y => (2 * y + 4) ^ 2) (4 * (2 * x + 4)) x := by
        have ha : HasDerivAt (fun y => 2 * y + 4) 2 x := by
          simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).add_const (4 : ℝ)
        have hp : HasDerivAt (fun y => (2 * y + 4) ^ 2) ((2 : ℕ) * (2 * x + 4) ^ (2 - 1) * 2) x :=
          ha.pow 2
        exact (show (2 : ℕ) * (2 * x + 4) ^ (2 - 1) * 2 = 4 * (2 * x + 4) by norm_num; ring) ▸ hp
      have hsub := (Real.hasDerivAt_log hx.ne').sub (hnum.div hdn hden)
      have heq : x⁻¹ - ((12 * x + 24) * (2 * x + 4) ^ 2 -
          6 * (x - 1) * (x + 5) * (4 * (2 * x + 4))) / ((2 * x + 4) ^ 2) ^ 2 =
          (x - 1) ^ 2 * (x + 8) / (x * (x + 2) ^ 3) := by
        have hx2 : x + 2 ≠ 0 := by linarith
        have hxne : x ≠ 0 := hx.ne'
        field_simp
        ring
      exact heq ▸ hsub
    have hg'_mono : MonotoneOn g' (Set.Ici (min t 1)) := by
      have hmpos : 0 < min t 1 := lt_min htpos zero_lt_one
      refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
      · exact fun x hx =>
          (hderiv_g' x (lt_of_lt_of_le hmpos hx)).continuousAt.continuousWithinAt
      · intro x hx
        have hxp : 0 < x := lt_of_lt_of_le hmpos (interior_subset hx)
        exact (hderiv_g' x hxp).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxp : 0 < x := lt_of_lt_of_le hmpos (interior_subset hx)
        rw [(hderiv_g' x hxp).deriv]
        positivity
    have hg'1 : g' 1 = 0 := by simp [g']
    have hg1 : g 1 = 0 := by simp [g]
    rcases le_or_gt 1 t with h1t | ht1
    · have hmono : MonotoneOn g (Set.Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
        · exact fun x (hx : 1 ≤ x) =>
            (hderiv_g x (by linarith)).continuousAt.continuousWithinAt
        · exact fun x hx =>
            (hderiv_g x (lt_of_lt_of_le zero_lt_one
              (interior_subset hx))).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx1 : (1 : ℝ) ≤ x := interior_subset hx
          rw [(hderiv_g x (by linarith)).deriv, ← hg'1]
          exact hg'_mono (min_le_right t 1) (le_trans (min_le_right t 1) hx1) hx1
      rw [← hg1]
      exact hmono (Set.mem_Ici.mpr le_rfl) h1t h1t
    · have hanti : AntitoneOn g (Set.Icc t 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t 1) ?_ ?_ ?_
        · exact fun x hx =>
            (hderiv_g x (lt_of_lt_of_le htpos hx.1)).continuousAt.continuousWithinAt
        · exact fun x hx =>
            (hderiv_g x (lt_of_lt_of_le htpos
              (interior_subset hx).1)).differentiableAt.differentiableWithinAt
        · intro x hx
          have hxi := interior_subset hx
          rw [(hderiv_g x (lt_of_lt_of_le htpos hxi.1)).deriv, ← hg'1]
          exact hg'_mono (le_trans (min_le_left t 1) hxi.1) (min_le_right t 1) hxi.2
      rw [← hg1]
      exact hanti ⟨le_rfl, ht1.le⟩ ⟨ht1.le, le_rfl⟩ ht1.le

/-- Pinsker `ℓ₂` bound against the uniform distribution on `Fin k`:
`∑ a, (p a) ^ 2 ≤ 1 / k + 2 * (log k + ∑ a, p a * log (p a))`. -/
private lemma sum_sq_le_inv_add_two_kl {k : ℕ} (hk : 1 ≤ k) (p : Fin k → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a : Fin k, p a = 1) :
    ∑ a : Fin k, (p a) ^ 2 ≤
      1 / (k : ℝ) + 2 * (Real.log (k : ℝ) + ∑ a : Fin k, p a * Real.log (p a)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hl2_eq : ∑ a : Fin k, (p a) ^ 2 = 1 / (k : ℝ) + ∑ a : Fin k, (p a - 1 / (k : ℝ)) ^ 2 := by
    have hexp : ∑ a : Fin k, (p a - 1 / (k : ℝ)) ^ 2 =
        (∑ a : Fin k, (p a) ^ 2) - 2 / (k : ℝ) * (∑ a : Fin k, p a) +
          (k : ℝ) * (1 / (k : ℝ)) ^ 2 := by
      have : ∀ a : Fin k, (p a - 1 / (k : ℝ)) ^ 2 =
          (p a) ^ 2 - 2 / (k : ℝ) * p a + (1 / (k : ℝ)) ^ 2 := fun _ => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp, hsum]
    field_simp
    ring
  have hl2_le_l1 : ∑ a : Fin k, (p a - 1 / (k : ℝ)) ^ 2 ≤
      (∑ a : Fin k, |p a - 1 / (k : ℝ)|) ^ 2 := by
    have hsq : ∀ a : Fin k, (p a - 1 / (k : ℝ)) ^ 2 = |p a - 1 / (k : ℝ)| ^ 2 :=
      fun a => (sq_abs _).symm
    simp_rw [hsq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
  have hcs : (∑ a : Fin k, |p a - 1 / (k : ℝ)|) ^ 2 ≤
      (∑ a : Fin k, 3 * ((k : ℝ) * p a - 1) ^ 2 / ((k : ℝ) * (2 * (k : ℝ) * p a + 4))) *
        (∑ a : Fin k, (2 * p a + 4 / (k : ℝ)) / 3) := by
    let u : Fin k → ℝ := fun a =>
      Real.sqrt (3 * ((k : ℝ) * p a - 1) ^ 2 / ((k : ℝ) * (2 * (k : ℝ) * p a + 4)))
    let v : Fin k → ℝ := fun a => Real.sqrt ((2 * p a + 4 / (k : ℝ)) / 3)
    have huv : ∀ a : Fin k, |p a - 1 / (k : ℝ)| = u a * v a := by
      intro a
      have hp_nn := hp a
      have hd_pos : 0 < 2 * (k : ℝ) * p a + 4 := by positivity
      dsimp only [u, v]
      rw [← Real.sqrt_mul (by positivity)]
      have hprod : 3 * ((k : ℝ) * p a - 1) ^ 2 / ((k : ℝ) * (2 * (k : ℝ) * p a + 4)) *
          ((2 * p a + 4 / (k : ℝ)) / 3) = (p a - 1 / (k : ℝ)) ^ 2 := by
        field_simp
      rw [hprod, Real.sqrt_sq_eq_abs]
    simp_rw [huv]
    refine le_trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v) ?_
    have hu2 : ∀ a : Fin k, (u a) ^ 2 =
        3 * ((k : ℝ) * p a - 1) ^ 2 / ((k : ℝ) * (2 * (k : ℝ) * p a + 4)) := fun a => by
      have := hp a; exact Real.sq_sqrt (by positivity)
    have hv2 : ∀ a : Fin k, (v a) ^ 2 = (2 * p a + 4 / (k : ℝ)) / 3 := fun a => by
      have := hp a; exact Real.sq_sqrt (by positivity)
    simp_rw [hu2, hv2]
    exact le_rfl
  have hsum_v : ∑ a : Fin k, (2 * p a + 4 / (k : ℝ)) / 3 = 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp; ring
  have hsum_u : ∑ a : Fin k, 3 * ((k : ℝ) * p a - 1) ^ 2 / ((k : ℝ) * (2 * (k : ℝ) * p a + 4)) ≤
      Real.log (k : ℝ) + ∑ a : Fin k, p a * Real.log (p a) := by
    have hpt : ∀ a : Fin k,
        3 * ((k : ℝ) * p a - 1) ^ 2 / ((k : ℝ) * (2 * (k : ℝ) * p a + 4)) ≤
          p a * Real.log (p a) + p a * Real.log (k : ℝ) - p a + 1 / (k : ℝ) := by
      intro a
      have hp_nn := hp a
      have hd_pos : 0 < (k : ℝ) * (2 * (k : ℝ) * p a + 4) := by positivity
      have hsp := scalar_pinsker ((k : ℝ) * p a) (by positivity)
      have hlog_mul : ((k : ℝ) * p a) * Real.log ((k : ℝ) * p a) =
          (k : ℝ) * (p a * Real.log (p a) + p a * Real.log (k : ℝ)) := by
        rcases eq_or_lt_of_le hp_nn with hpa | hpa
        · simp [← hpa]
        · rw [Real.log_mul hk_pos.ne' hpa.ne']
          ring
      rw [div_le_iff₀ hd_pos]
      have hrhs : (p a * Real.log (p a) + p a * Real.log (k : ℝ) - p a + 1 / (k : ℝ)) *
          ((k : ℝ) * (2 * (k : ℝ) * p a + 4)) =
          (2 * ((k : ℝ) * p a) + 4) *
            ((k : ℝ) * (p a * Real.log (p a) + p a * Real.log (k : ℝ)) -
              (k : ℝ) * p a + 1) := by
        field_simp
      rw [hrhs, ← hlog_mul]
      exact hsp
    refine le_trans (Finset.sum_le_sum fun a _ => hpt a) ?_
    have hsum_eq : ∑ a : Fin k,
        (p a * Real.log (p a) + p a * Real.log (k : ℝ) - p a + 1 / (k : ℝ)) =
        Real.log (k : ℝ) + ∑ a : Fin k, p a * Real.log (p a) := by
      simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.sum_mul, hsum, one_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hk_pos.ne']
      ring
    linarith
  rw [hl2_eq]
  rw [hsum_v] at hcs
  linarith [hl2_le_l1, hcs, hsum_u]

/-- Gibbs entropy-subadditivity and Pinsker marginal collision inequality: if
`w : α → (Fin L → Fin k)` has at most `B` elements of a nonempty set `Y` in each fiber, then the
marginal `ℓ₂` collision sum `∑ ℓ, ∑ a, p_{ℓ, a} ^ 2` is at most
`L / k + 2 * log (B * k ^ L / |Y|)`. -/
private lemma marginal_collision_bound {n L k : ℕ} (hk : 1 ≤ k)
    (Y : Finset (Fin n)) (hY : Y.Nonempty) (w : Fin n → Fin L → Fin k) {B : ℝ} (hB : 0 < B)
    (hfiber : ∀ z : Fin L → Fin k, ((Y.filter (fun j => w j = z)).card : ℝ) ≤ B) :
    ∑ ℓ : Fin L, ∑ a : Fin k,
      (((Y.filter (fun j => w j ℓ = a)).card : ℝ) / (Y.card : ℝ)) ^ 2 ≤
      (L : ℝ) / (k : ℝ) + 2 * Real.log (B * (k : ℝ) ^ L / (Y.card : ℝ)) := by
  have hYc : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hY.card_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let p : Fin L → Fin k → ℝ :=
    fun ℓ a => ((Y.filter (fun j => w j ℓ = a)).card : ℝ) / (Y.card : ℝ)
  let q : (Fin L → Fin k) → ℝ :=
    fun z => ((Y.filter (fun j => w j = z)).card : ℝ) / (Y.card : ℝ)
  have hp_nn : ∀ ℓ a, 0 ≤ p ℓ a := fun _ _ => by positivity
  have hp_sum : ∀ ℓ, ∑ a : Fin k, p ℓ a = 1 := by
    intro ℓ
    dsimp only [p]
    rw [← Finset.sum_div, ← Nat.cast_sum]
    have hpart : ∑ a : Fin k, (Y.filter (fun j => w j ℓ = a)).card = Y.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext j; simp
      · intro a₁ _ a₂ _ hne
        exact Finset.disjoint_left.mpr fun j h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart, div_self hYc.ne']
  have hq_sum : ∑ z : Fin L → Fin k, q z = 1 := by
    dsimp only [q]
    rw [← Finset.sum_div, ← Nat.cast_sum]
    have hpart : ∑ z : Fin L → Fin k, (Y.filter (fun j => w j = z)).card = Y.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext j; simp
      · intro z₁ _ z₂ _ hne
        exact Finset.disjoint_left.mpr fun j h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart, div_self hYc.ne']
  have hq_marg : ∀ ℓ a, ∑ z : Fin L → Fin k with z ℓ = a, q z = p ℓ a := by
    intro ℓ a
    dsimp only [q, p]
    rw [← Finset.sum_div, ← Nat.cast_sum]
    congr 1
    exact_mod_cast (by
      rw [← Finset.card_biUnion]
      · refine congrArg Finset.card (Finset.ext fun j => ?_)
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨z, hz, hj, hjz⟩ => ⟨hj, hjz ▸ hz⟩, fun ⟨hj, hja⟩ => ⟨w j, hja, hj, rfl⟩⟩
      · intro z₁ _ z₂ _ hne
        exact Finset.disjoint_left.mpr fun j h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2) :
      ∑ z : Fin L → Fin k with z ℓ = a, (Y.filter (fun j => w j = z)).card =
        (Y.filter (fun j => w j ℓ = a)).card)
  have hprod_sum : ∑ z : Fin L → Fin k, ∏ ℓ : Fin L, p ℓ (z ℓ) = 1 := by
    rw [← Fintype.prod_sum]
    simp_rw [hp_sum, Finset.prod_const_one]
  have hgibbs : ∑ ℓ : Fin L, ∑ a : Fin k, p ℓ a * Real.log (p ℓ a) ≤
      ∑ z : Fin L → Fin k, q z * Real.log (q z) := by
    have hpt : ∀ z : Fin L → Fin k,
        q z * (∑ ℓ : Fin L, Real.log (p ℓ (z ℓ))) - q z * Real.log (q z) ≤
          (∏ ℓ : Fin L, p ℓ (z ℓ)) - q z := by
      intro z
      have hqz_nn : 0 ≤ q z := by dsimp only [q]; positivity
      rcases eq_or_lt_of_le hqz_nn with hqz | hqz
      · rw [← hqz]
        simp only [zero_mul, sub_zero]
        exact Finset.prod_nonneg fun ℓ _ => hp_nn ℓ (z ℓ)
      · have hpz_pos : ∀ ℓ : Fin L, 0 < p ℓ (z ℓ) := by
          intro ℓ
          have hsub : q z ≤ p ℓ (z ℓ) := by
            rw [← hq_marg ℓ (z ℓ)]
            exact Finset.single_le_sum (fun _ _ => by dsimp only [q]; positivity)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩)
          exact lt_of_lt_of_le hqz hsub
        have hr_pos : 0 < ∏ ℓ : Fin L, p ℓ (z ℓ) := Finset.prod_pos fun ℓ _ => hpz_pos ℓ
        have hlog := Real.log_le_sub_one_of_pos (div_pos hr_pos hqz)
        rw [Real.log_div hr_pos.ne' hqz.ne',
          Real.log_prod fun ℓ _ => (hpz_pos ℓ).ne'] at hlog
        have := mul_le_mul_of_nonneg_left hlog hqz.le
        have hmul : q z * ((∏ ℓ : Fin L, p ℓ (z ℓ)) / q z - 1) =
            (∏ ℓ : Fin L, p ℓ (z ℓ)) - q z := by
          rw [mul_sub, mul_div_cancel₀ _ hqz.ne', mul_one]
        linarith
    have hsum_ineq := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hpt z
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hprod_sum, hq_sum, sub_self] at hsum_ineq
    have hexch : ∑ z : Fin L → Fin k, q z * (∑ ℓ : Fin L, Real.log (p ℓ (z ℓ))) =
        ∑ ℓ : Fin L, ∑ a : Fin k, p ℓ a * Real.log (p ℓ a) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun z : Fin L → Fin k => z ℓ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun a _ => ?_
      have : ∑ z : Fin L → Fin k with z ℓ = a, q z * Real.log (p ℓ (z ℓ)) =
          (∑ z : Fin L → Fin k with z ℓ = a, q z) * Real.log (p ℓ a) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [(Finset.mem_filter.mp hz).2]
      rw [this, hq_marg]
    linarith
  have hneg_ent : ∑ z : Fin L → Fin k, q z * Real.log (q z) ≤ Real.log (B / (Y.card : ℝ)) := by
    calc ∑ z : Fin L → Fin k, q z * Real.log (q z)
        ≤ ∑ z : Fin L → Fin k, q z * Real.log (B / (Y.card : ℝ)) := by
          refine Finset.sum_le_sum fun z _ => ?_
          have hqz_nn : 0 ≤ q z := by dsimp only [q]; positivity
          rcases eq_or_lt_of_le hqz_nn with hqz | hqz
          · simp [← hqz]
          · exact mul_le_mul_of_nonneg_left
              (Real.log_le_log hqz (div_le_div_of_nonneg_right (hfiber z) hYc.le)) hqz.le
      _ = Real.log (B / (Y.card : ℝ)) := by rw [← Finset.sum_mul, hq_sum, one_mul]
  calc ∑ ℓ : Fin L, ∑ a : Fin k, (p ℓ a) ^ 2
      ≤ ∑ ℓ : Fin L, (1 / (k : ℝ) +
          2 * (Real.log (k : ℝ) + ∑ a : Fin k, p ℓ a * Real.log (p ℓ a))) :=
        Finset.sum_le_sum fun ℓ _ => sum_sq_le_inv_add_two_kl hk (p ℓ) (hp_nn ℓ) (hp_sum ℓ)
    _ = (L : ℝ) / (k : ℝ) +
          2 * ((L : ℝ) * Real.log (k : ℝ) +
            ∑ ℓ : Fin L, ∑ a : Fin k, p ℓ a * Real.log (p ℓ a)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (L : ℝ) / (k : ℝ) +
          2 * ((L : ℝ) * Real.log (k : ℝ) + Real.log (B / (Y.card : ℝ))) := by
        linarith [hgibbs, hneg_ent]
    _ = (L : ℝ) / (k : ℝ) + 2 * Real.log (B * (k : ℝ) ^ L / (Y.card : ℝ)) := by
        have hlog_eq : (L : ℝ) * Real.log (k : ℝ) + Real.log (B / (Y.card : ℝ)) =
            Real.log (B * (k : ℝ) ^ L / (Y.card : ℝ)) := by
          rw [← Real.log_pow, ← Real.log_mul (pow_pos hk_pos L).ne' (div_pos hB hYc).ne']
          congr 1
          ring
        rw [hlog_eq]

/-- Rademacher sign `+1` or `-1` associated with a Boolean value. -/
private def rad (b : Bool) : ℝ := if b then 1 else -1

private lemma rad_sq (b : Bool) : (rad b) ^ 2 = 1 := by cases b <;> norm_num [rad]

private lemma rad_abs (b : Bool) : |rad b| = 1 := by cases b <;> norm_num [rad]

private lemma rad_not (b : Bool) : rad (!b) = -rad b := by cases b <;> norm_num [rad]

private lemma sum_bool_rad : ∑ b : Bool, rad b = 0 := by simp [rad]

/-- Global quartic lower bound `|x| ≥ (3 / 4) * x ^ 2 - (1 / 8) * x ^ 4` for all `x : ℝ`. -/
private lemma abs_ge_quartic (x : ℝ) : (3 / 4 : ℝ) * x ^ 2 - (1 / 8 : ℝ) * x ^ 4 ≤ |x| := by
  have hu : 0 ≤ |x| := abs_nonneg x
  have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have h4 : x ^ 4 = |x| ^ 4 := by
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (|x| ^ 2) ^ 2 := by rw [hsq]
      _ = |x| ^ 4 := by ring
  rw [hsq, h4]
  have hsos : 0 ≤ (|x| / 8) * ((|x| - 3 / 2) ^ 2 * (|x| + 3) + (3 / 4) * |x| + 5 / 4) := by
    positivity
  linarith

/-- Second and fourth moments and `L¹` lower bound for a sum of `L` independent Rademacher signs. -/
private lemma rademacher_tuple_moments {L : ℕ} :
    (∑ σ : Fin L → Bool, (∑ ℓ : Fin L, rad (σ ℓ)) ^ 2 =
      ((Fintype.card (Fin L → Bool) : ℕ) : ℝ) * (L : ℝ)) ∧
    (∑ σ : Fin L → Bool, (∑ ℓ : Fin L, rad (σ ℓ)) ^ 4 ≤
      ((Fintype.card (Fin L → Bool) : ℕ) : ℝ) * (3 * (L : ℝ) ^ 2)) := by
  induction L with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨ih2, ih4⟩
    let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      { toFun := fun σ => (σ 0, fun i => σ i.succ)
        invFun := fun p => Fin.cases p.1 p.2
        left_inv := fun σ => funext fun i => Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨b, τ⟩ => by simp }
    have hsplit : ∀ σ : Fin (m + 1) → Bool,
        ∑ ℓ : Fin (m + 1), rad (σ ℓ) = rad (e σ).1 + ∑ i : Fin m, rad ((e σ).2 i) :=
      fun σ => Fin.sum_univ_succ _
    have hcard : ((Fintype.card (Fin (m + 1) → Bool) : ℕ) : ℝ) =
        2 * ((Fintype.card (Fin m → Bool) : ℕ) : ℝ) := by
      simp [pow_succ]
      ring
    constructor
    · simp_rw [hsplit]
      rw [Fintype.sum_equiv e _ (fun p => (rad p.1 + ∑ i : Fin m, rad (p.2 i)) ^ 2)
        (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
      have hinner : ∀ τ : Fin m → Bool,
          ∑ b : Bool, (rad b + ∑ i : Fin m, rad (τ i)) ^ 2 =
            2 * (1 + (∑ i : Fin m, rad (τ i)) ^ 2) := by
        intro τ
        rw [Fintype.sum_bool]
        dsimp only [rad]
        norm_num
        ring
      simp_rw [hinner, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, ih2, hcard, Nat.cast_succ]
      ring
    · simp_rw [hsplit]
      rw [Fintype.sum_equiv e _ (fun p => (rad p.1 + ∑ i : Fin m, rad (p.2 i)) ^ 4)
        (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
      have hinner : ∀ τ : Fin m → Bool,
          ∑ b : Bool, (rad b + ∑ i : Fin m, rad (τ i)) ^ 4 =
            2 * ((∑ i : Fin m, rad (τ i)) ^ 4 + 6 * (∑ i : Fin m, rad (τ i)) ^ 2 + 1) := by
        intro τ
        rw [Fintype.sum_bool]
        dsimp only [rad]
        norm_num
        ring
      simp_rw [hinner, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ih2, hcard, Nat.cast_succ]
      have hcm : 0 ≤ ((Fintype.card (Fin m → Bool) : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith

/-- For any `L ≥ 1` and any tuple `z : Fin L → Fin k`, the expectation of
`|∑ ℓ, rad (u (ℓ, z ℓ))| / √L` over a uniform `u : Fin L × Fin k → Bool` is at least `3 / 8`. -/
private lemma rademacher_table_abs_ge {L k : ℕ} (hL : 1 ≤ L) (z : Fin L → Fin k) :
    (3 / 8 : ℝ) * ((Fintype.card (Fin L × Fin k → Bool) : ℕ) : ℝ) ≤
      ∑ u : Fin L × Fin k → Bool,
        |∑ ℓ : Fin L, rad (u (ℓ, z ℓ))| / Real.sqrt (L : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hsqL : (Real.sqrt (L : ℝ)) ^ 2 = (L : ℝ) := Real.sq_sqrt hL_pos.le
  have h4L : (Real.sqrt (L : ℝ)) ^ 4 = (L : ℝ) ^ 2 := by
    calc (Real.sqrt (L : ℝ)) ^ 4 = ((Real.sqrt (L : ℝ)) ^ 2) ^ 2 := by ring
      _ = (L : ℝ) ^ 2 := by rw [hsqL]
  let S : Finset (Fin L × Fin k) := Finset.univ.image (fun ℓ : Fin L => (ℓ, z ℓ))
  have hinj : Function.Injective (fun ℓ : Fin L => (ℓ, z ℓ)) :=
    fun _ _ h => (Prod.mk.inj h).1
  have hfiber : ∀ σ : Fin L → Bool,
      ((Finset.univ : Finset (Fin L × Fin k → Bool)).filter
        (fun u => (fun ℓ => u (ℓ, z ℓ)) = σ)).card = 2 ^ (L * k - L) := by
    intro σ
    let rest := (Finset.univ : Finset (Fin L × Fin k)) \ S
    have hSc : S.card = L := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hrc : rest.card = L * k - L := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), hSc, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hbij : ((Finset.univ : Finset (Fin L × Fin k → Bool)).filter
        (fun u => (fun ℓ => u (ℓ, z ℓ)) = σ)).card =
        (Finset.univ : Finset (rest → Bool)).card := by
      refine Finset.card_bij (fun u _ r => u r.1) ?_ ?_ ?_
      · exact fun _ _ => Finset.mem_univ _
      · intro u₁ hu₁ u₂ hu₂ heq
        have h1 := funext_iff.mp (Finset.mem_filter.mp hu₁).2
        have h2 := funext_iff.mp (Finset.mem_filter.mp hu₂).2
        ext p
        by_cases hp : p ∈ S
        · rcases Finset.mem_image.mp hp with ⟨ℓ, _, rfl⟩
          exact (h1 ℓ).trans (h2 ℓ).symm
        · exact congrFun heq ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp⟩⟩
      · intro g _
        refine ⟨fun p => if hp : p.2 = z p.1 then σ p.1 else
          g ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, fun hS => ?_⟩⟩, ?_, ?_⟩
        · rcases Finset.mem_image.mp hS with ⟨ℓ, _, hpeq⟩
          rcases Prod.mk.inj hpeq with ⟨rfl, h2⟩
          exact hp h2.symm
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun ℓ => ?_⟩
          simp
        · ext ⟨p, hp⟩
          have hne : p.2 ≠ z p.1 := fun he =>
            (Finset.mem_sdiff.mp hp).2 (Finset.mem_image.mpr
              ⟨p.1, Finset.mem_univ _, Prod.ext rfl he.symm⟩)
          simp [hne]
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hrc]
  have hreduce : ∑ u : Fin L × Fin k → Bool,
      |∑ ℓ : Fin L, rad (u (ℓ, z ℓ))| / Real.sqrt (L : ℝ) =
      ((2 ^ (L * k - L) : ℕ) : ℝ) *
        ∑ σ : Fin L → Bool, |∑ ℓ : Fin L, rad (σ ℓ)| / Real.sqrt (L : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun (u : Fin L × Fin k → Bool) (ℓ : Fin L) => u (ℓ, z ℓ))
      (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have : ∑ u : Fin L × Fin k → Bool with (fun ℓ => u (ℓ, z ℓ)) = σ,
        |∑ ℓ : Fin L, rad (u (ℓ, z ℓ))| / Real.sqrt (L : ℝ) =
        ∑ _u ∈ Finset.univ.filter (fun u : Fin L × Fin k → Bool => (fun ℓ => u (ℓ, z ℓ)) = σ),
          |∑ ℓ : Fin L, rad (σ ℓ)| / Real.sqrt (L : ℝ) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have he := funext_iff.mp (Finset.mem_filter.mp hu).2
      simp_rw [he]
    rw [this, Finset.sum_const, hfiber σ, nsmul_eq_mul]
  have hcard_split : ((Fintype.card (Fin L × Fin k → Bool) : ℕ) : ℝ) =
      ((2 ^ (L * k - L) : ℕ) : ℝ) * ((Fintype.card (Fin L → Bool) : ℕ) : ℝ) := by
    have hLk : L ≤ L * k := by
      rcases k with _ | k'
      · exact Fin.elim0 (z ⟨0, hL⟩)
      · exact Nat.le_mul_of_pos_right L (Nat.succ_pos k')
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    norm_cast
    rw [← pow_add, Nat.sub_add_cancel hLk]
  rcases rademacher_tuple_moments (L := L) with ⟨hm2, hm4⟩
  have hlow : (3 / 8 : ℝ) * ((Fintype.card (Fin L → Bool) : ℕ) : ℝ) ≤
      ∑ σ : Fin L → Bool, |∑ ℓ : Fin L, rad (σ ℓ)| / Real.sqrt (L : ℝ) := by
    have hpt : ∀ σ : Fin L → Bool,
        (3 / 4 : ℝ) * ((∑ ℓ : Fin L, rad (σ ℓ)) ^ 2 / (L : ℝ)) -
          (1 / 8 : ℝ) * ((∑ ℓ : Fin L, rad (σ ℓ)) ^ 4 / (L : ℝ) ^ 2) ≤
          |∑ ℓ : Fin L, rad (σ ℓ)| / Real.sqrt (L : ℝ) := by
      intro σ
      have hq := abs_ge_quartic ((∑ ℓ : Fin L, rad (σ ℓ)) / Real.sqrt (L : ℝ))
      rwa [abs_div, abs_of_pos (Real.sqrt_pos.mpr hL_pos), div_pow, div_pow, hsqL, h4L] at hq
    refine le_trans ?_ (Finset.sum_le_sum fun σ _ => hpt σ)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div,
      ← Finset.sum_div, hm2, mul_div_cancel_right₀ _ hL_pos.ne']
    have hm4_div : (∑ σ : Fin L → Bool, (∑ ℓ : Fin L, rad (σ ℓ)) ^ 4) / (L : ℝ) ^ 2 ≤
        3 * ((Fintype.card (Fin L → Bool) : ℕ) : ℝ) := by
      rw [div_le_iff₀ (pow_pos hL_pos 2)]
      linarith [hm4]
    linarith
  rw [hreduce, hcard_split]
  have := mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (2 ^ (L * k - L)))
  linarith

/-- Hyperbolic cosine sub-Gaussian bound `(exp x + exp (-x)) / 2 ≤ exp (x ^ 2 / 2)`. -/
private lemma cosh_le_exp_half_sq (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  have haux : ∀ y ≥ (0 : ℝ), (Real.exp y + Real.exp (-y)) / 2 ≤ Real.exp (y ^ 2 / 2) := by
    intro y hy
    let ch : ℝ → ℝ := fun t => (Real.exp t + Real.exp (-t)) / 2
    let sh : ℝ → ℝ := fun t => (Real.exp t - Real.exp (-t)) / 2
    have hch_pos : ∀ t : ℝ, 0 < ch t := fun t => by dsimp only [ch]; positivity
    have hd_neg : ∀ t : ℝ, HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t :=
      fun t => by
        convert (hasDerivAt_neg t).exp using 1
        ring
    have hd_ch : ∀ t : ℝ, HasDerivAt ch (sh t) t := fun t => by
      have h : HasDerivAt ch ((Real.exp t + -Real.exp (-t)) / 2) t :=
        ((Real.hasDerivAt_exp t).add (hd_neg t)).div_const (2 : ℝ)
      exact (show (Real.exp t + -Real.exp (-t)) / 2 = sh t by dsimp only [sh]; ring) ▸ h
    have hd_sh : ∀ t : ℝ, HasDerivAt sh (ch t) t := fun t => by
      have h : HasDerivAt sh ((Real.exp t - -Real.exp (-t)) / 2) t :=
        ((Real.hasDerivAt_exp t).sub (hd_neg t)).div_const (2 : ℝ)
      exact (show (Real.exp t - -Real.exp (-t)) / 2 = ch t by dsimp only [ch]; ring) ▸ h
    let g' : ℝ → ℝ := fun t => t - sh t / ch t
    have hd_g' : ∀ t : ℝ, HasDerivAt g' ((sh t / ch t) ^ 2) t := fun t => by
      have hq := (hd_sh t).div (hd_ch t) (hch_pos t).ne'
      have heq : 1 - (ch t * ch t - sh t * sh t) / ch t ^ 2 = (sh t / ch t) ^ 2 := by
        have hne : ch t ≠ 0 := (hch_pos t).ne'
        generalize ch t = a, sh t = b at hne ⊢
        field_simp
        ring
      exact heq ▸ (hasDerivAt_id t).sub hq
    have hg'_nn : ∀ t ≥ (0 : ℝ), 0 ≤ g' t := by
      intro t ht
      have hm : MonotoneOn g' (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u _ => (hd_g' u).continuousAt.continuousWithinAt)
          (fun u _ => (hd_g' u).differentiableAt.differentiableWithinAt)
          (fun u _ => by rw [(hd_g' u).deriv]; exact sq_nonneg _)
      have h0 : g' 0 = 0 := by simp [g', sh]
      rw [← h0]
      exact hm (Set.mem_Ici.mpr le_rfl) ht ht
    let g : ℝ → ℝ := fun t => t ^ 2 / 2 - Real.log (ch t)
    have hd_g : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
      have ht2 : HasDerivAt (fun u => u ^ 2 / 2) t t := by
        have h : HasDerivAt (fun u => u ^ 2 / 2) (((2 : ℕ) * t ^ (2 - 1) * 1) / 2) t :=
          ((hasDerivAt_id t).pow 2).div_const (2 : ℝ)
        convert h using 1; norm_num
      have hl : HasDerivAt (fun u => Real.log (ch u)) (sh t / ch t) t :=
        (hd_ch t).log (hch_pos t).ne'
      exact ht2.sub hl
    have hgm : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hd_g u).continuousAt.continuousWithinAt)
        (fun u _ => (hd_g u).differentiableAt.differentiableWithinAt)
        (fun u hu => by rw [(hd_g u).deriv]; exact hg'_nn u (interior_subset hu))
    have hg0 : g 0 = 0 := by simp [g, ch]
    have hgy : 0 ≤ g y := hg0 ▸ hgm (Set.mem_Ici.mpr le_rfl) hy hy
    have hlog : Real.log (ch y) ≤ y ^ 2 / 2 := by dsimp only [g] at hgy; linarith
    exact (Real.log_le_iff_le_exp (hch_pos y)).mp hlog
  rcases le_total 0 x with hx | hx
  · exact haux x hx
  · simpa only [neg_neg, neg_sq, add_comm (Real.exp (-x))] using haux (-x) (by linarith)

/-- Moment-generating-function bound for McDiarmid's bounded-differences inequality on the discrete
hypercube `Fin N → Bool`. -/
private lemma mcdiarmid_bool_mgf : ∀ (N : ℕ) (Φ : (Fin N → Bool) → ℝ) (c : Fin N → ℝ)
    (_hc : ∀ i, 0 ≤ c i)
    (_hlip : ∀ (σ : Fin N → Bool) (i : Fin N),
      |Φ (Function.update σ i true) - Φ (Function.update σ i false)| ≤ c i)
    (lam : ℝ),
    (∑ σ : Fin N → Bool, Real.exp (-lam * Φ σ)) / ((2 ^ N : ℕ) : ℝ) ≤
      Real.exp (-lam * ((∑ σ : Fin N → Bool, Φ σ) / ((2 ^ N : ℕ) : ℝ)) +
        lam ^ 2 * (∑ i : Fin N, (c i) ^ 2) / 8)
  | 0, Φ, c, _, _, lam => by
    let σ₀ : Fin 0 → Bool := Fin.elim0
    have hu : (Finset.univ : Finset (Fin 0 → Bool)) = {σ₀} := by
      ext σ
      have hσ : σ = σ₀ := funext fun i => Fin.elim0 i
      rw [hσ]
      exact ⟨fun _ => Finset.mem_singleton_self σ₀, fun _ => Finset.mem_univ σ₀⟩
    rw [hu]
    simp
  | m + 1, Φ, c, hc, hlip, lam => by
    let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      { toFun := fun σ => (σ 0, fun i => σ i.succ)
        invFun := fun p => Fin.cases p.1 p.2
        left_inv := fun σ => funext fun i => Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨b, τ⟩ => by simp }
    let Φ₁ : (Fin m → Bool) → ℝ := fun τ => Φ (e.symm (true, τ))
    let Φ₀ : (Fin m → Bool) → ℝ := fun τ => Φ (e.symm (false, τ))
    let Ψ : (Fin m → Bool) → ℝ := fun τ => (Φ₁ τ + Φ₀ τ) / 2
    let c' : Fin m → ℝ := fun i => c i.succ
    have hdiff0 : ∀ τ : Fin m → Bool, |Φ₁ τ - Φ₀ τ| ≤ c 0 := by
      intro τ
      have ht : Function.update (e.symm (true, τ)) 0 true = e.symm (true, τ) := by
        ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp [e]
      have hf : Function.update (e.symm (true, τ)) 0 false = e.symm (false, τ) := by
        ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp [e]
      simpa only [Φ₁, Φ₀, ht, hf] using hlip (e.symm (true, τ)) 0
    have hlip_b : ∀ (b : Bool) (τ : Fin m → Bool) (i : Fin m),
        |Φ (e.symm (b, Function.update τ i true)) -
          Φ (e.symm (b, Function.update τ i false))| ≤ c' i := by
      intro b τ i
      have hupd : ∀ a : Bool, e.symm (b, Function.update τ i a) =
          Function.update (e.symm (b, τ)) i.succ a := by
        intro a
        ext j
        refine Fin.cases ?_ (fun r => ?_) j
        · rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]; rfl
        · by_cases hr : r = i
          · subst hr; simp [e]
          · simp [e, hr]
      rw [hupd true, hupd false]
      exact hlip (e.symm (b, τ)) i.succ
    have hlipΨ : ∀ (τ : Fin m → Bool) (i : Fin m),
        |Ψ (Function.update τ i true) - Ψ (Function.update τ i false)| ≤ c' i := by
      intro τ i
      have h1 := hlip_b true τ i
      have h0 := hlip_b false τ i
      have heq : Ψ (Function.update τ i true) - Ψ (Function.update τ i false) =
          ((Φ₁ (Function.update τ i true) - Φ₁ (Function.update τ i false)) +
            (Φ₀ (Function.update τ i true) - Φ₀ (Function.update τ i false))) / 2 := by
        dsimp only [Ψ]; ring
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_add_le (Φ₁ (Function.update τ i true) - Φ₁ (Function.update τ i false))
        (Φ₀ (Function.update τ i true) - Φ₀ (Function.update τ i false))]
    have hstep0 : ∀ τ : Fin m → Bool,
        (Real.exp (-lam * Φ₁ τ) + Real.exp (-lam * Φ₀ τ)) / 2 ≤
          Real.exp (-lam * Ψ τ) * Real.exp (lam ^ 2 * (c 0) ^ 2 / 8) := by
      intro τ
      set δ := (Φ₁ τ - Φ₀ τ) / 2
      have h1 : -lam * Φ₁ τ = -lam * Ψ τ + (-lam * δ) := by dsimp only [Ψ, δ]; ring
      have h0 : -lam * Φ₀ τ = -lam * Ψ τ + (-(-lam * δ)) := by dsimp only [Ψ, δ]; ring
      rw [h1, h0, Real.exp_add, Real.exp_add, ← mul_add, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      refine le_trans (cosh_le_exp_half_sq (-lam * δ)) (Real.exp_le_exp.mpr ?_)
      have hδ2 : δ ^ 2 ≤ (c 0) ^ 2 / 4 := by
        have habs : |δ| ≤ c 0 / 2 := by
          dsimp only [δ]
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [hdiff0 τ]
        have hsq : |δ| ^ 2 ≤ (c 0 / 2) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg δ) habs 2
        rw [sq_abs] at hsq
        linarith
      have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg lam
      have : (-lam * δ) ^ 2 / 2 = lam ^ 2 * δ ^ 2 / 2 := by ring
      rw [this]
      nlinarith
    have hsum_exp : (∑ σ : Fin (m + 1) → Bool, Real.exp (-lam * Φ σ)) / ((2 ^ (m + 1) : ℕ) : ℝ) =
        (∑ τ : Fin m → Bool, (Real.exp (-lam * Φ₁ τ) + Real.exp (-lam * Φ₀ τ)) / 2) /
          ((2 ^ m : ℕ) : ℝ) := by
      rw [Fintype.sum_equiv e _ (fun p => Real.exp (-lam * Φ (e.symm p)))
        (fun σ => by simp), Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Fintype.sum_bool, Φ₁, Φ₀, ← Finset.sum_div, pow_succ, Nat.cast_mul,
        Nat.cast_ofNat, div_div]
      ring
    have hsum_mean : (∑ σ : Fin (m + 1) → Bool, Φ σ) / ((2 ^ (m + 1) : ℕ) : ℝ) =
        (∑ τ : Fin m → Bool, Ψ τ) / ((2 ^ m : ℕ) : ℝ) := by
      rw [Fintype.sum_equiv e _ (fun p => Φ (e.symm p)) (fun σ => by simp),
        Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Fintype.sum_bool, Ψ, Φ₁, Φ₀, ← Finset.sum_div, pow_succ, Nat.cast_mul,
        Nat.cast_ofNat, div_div]
      ring
    have ih := mcdiarmid_bool_mgf m Ψ c' (fun i => hc i.succ) hlipΨ lam
    rw [hsum_exp, hsum_mean, Fin.sum_univ_succ]
    calc (∑ τ : Fin m → Bool, (Real.exp (-lam * Φ₁ τ) + Real.exp (-lam * Φ₀ τ)) / 2) /
          ((2 ^ m : ℕ) : ℝ)
        ≤ (∑ τ : Fin m → Bool,
            Real.exp (-lam * Ψ τ) * Real.exp (lam ^ 2 * (c 0) ^ 2 / 8)) / ((2 ^ m : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun τ _ => hstep0 τ) (by positivity)
      _ = ((∑ τ : Fin m → Bool, Real.exp (-lam * Ψ τ)) / ((2 ^ m : ℕ) : ℝ)) *
            Real.exp (lam ^ 2 * (c 0) ^ 2 / 8) := by
          rw [← Finset.sum_mul, mul_div_right_comm]
      _ ≤ Real.exp (-lam * ((∑ τ : Fin m → Bool, Ψ τ) / ((2 ^ m : ℕ) : ℝ)) +
            lam ^ 2 * (∑ i : Fin m, (c' i) ^ 2) / 8) *
            Real.exp (lam ^ 2 * (c 0) ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_nonneg _)
      _ = Real.exp (-lam * ((∑ τ : Fin m → Bool, Ψ τ) / ((2 ^ m : ℕ) : ℝ)) +
            lam ^ 2 * ((c 0) ^ 2 + ∑ i : Fin m, (c' i) ^ 2) / 8) := by
          rw [← Real.exp_add]; congr 1; ring

/-- Finite Rademacher McDiarmid bounded-differences lower-tail inequality on an arbitrary finite
index type `ι`. -/
private lemma rademacher_mcdiarmid_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : (ι → Bool) → ℝ) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hlip : ∀ (u : ι → Bool) (i : ι),
      |Φ (Function.update u i true) - Φ (Function.update u i false)| ≤ c i)
    {Δ V : ℝ} (hΔ : 0 ≤ Δ) (hV : 0 < V) (hcV : ∑ i : ι, (c i) ^ 2 ≤ V) :
    (((Finset.univ : Finset (ι → Bool)).filter
        (fun u => Φ u ≤
          (∑ v : ι → Bool, Φ v) / ((Fintype.card (ι → Bool) : ℕ) : ℝ) - Δ)).card : ℝ) ≤
      ((Fintype.card (ι → Bool) : ℕ) : ℝ) * Real.exp (-(2 * Δ ^ 2 / V)) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let Φ' : (Fin (Fintype.card ι) → Bool) → ℝ := fun σ => Φ (σ ∘ e.symm)
  let c' : Fin (Fintype.card ι) → ℝ := fun i => c (e i)
  have hlip' : ∀ σ i, |Φ' (Function.update σ i true) - Φ' (Function.update σ i false)| ≤ c' i := by
    intro σ i
    have hupd : ∀ b : Bool, (Function.update σ i b) ∘ e.symm =
        Function.update (σ ∘ e.symm) (e i) b := by
      intro b; ext x
      by_cases hx : x = e i
      · subst hx; simp
      · have hne : e.symm x ≠ i := fun h => hx (by rw [← h, e.apply_symm_apply])
        simp [hx, hne]
    dsimp only [Φ', c']
    rw [hupd true, hupd false]
    exact hlip (σ ∘ e.symm) (e i)
  set lam : ℝ := 4 * Δ / V
  have hlam : 0 ≤ lam := by positivity
  have hmgf := mcdiarmid_bool_mgf (Fintype.card ι) Φ' c' (fun i => hc (e i)) hlip' lam
  have hc_eq : ∑ i : Fin (Fintype.card ι), (c' i) ^ 2 = ∑ x : ι, (c x) ^ 2 :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  let ef : (Fin (Fintype.card ι) → Bool) ≃ (ι → Bool) :=
    Equiv.arrowCongr e (Equiv.refl Bool)
  have hcard : ((Fintype.card (ι → Bool) : ℕ) : ℝ) = ((2 ^ Fintype.card ι : ℕ) : ℝ) := by
    simp
  have hsumΦ : ∑ σ : Fin (Fintype.card ι) → Bool, Φ' σ = ∑ v : ι → Bool, Φ v :=
    Fintype.sum_equiv ef Φ' Φ (fun _ => rfl)
  have hsumExp : ∑ σ : Fin (Fintype.card ι) → Bool, Real.exp (-lam * Φ' σ) =
      ∑ v : ι → Bool, Real.exp (-lam * Φ v) :=
    Fintype.sum_equiv ef _ _ (fun _ => rfl)
  set μ : ℝ := (∑ v : ι → Bool, Φ v) / ((Fintype.card (ι → Bool) : ℕ) : ℝ)
  set Bad := (Finset.univ : Finset (ι → Bool)).filter (fun u => Φ u ≤ μ - Δ)
  have hmark : (Bad.card : ℝ) * Real.exp (-lam * (μ - Δ)) ≤
      ∑ v : ι → Bool, Real.exp (-lam * Φ v) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun u hu => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Real.exp_nonneg _))
    rw [Nat.cast_one, one_mul]
    exact Real.exp_le_exp.mpr (by nlinarith [(Finset.mem_filter.mp hu).2])
  rw [hsumExp, hsumΦ, ← hcard, hc_eq] at hmgf
  have hNpos : (0 : ℝ) < ((Fintype.card (ι → Bool) : ℕ) : ℝ) := by
    rw [hcard]; positivity
  have hbound : (Bad.card : ℝ) / ((Fintype.card (ι → Bool) : ℕ) : ℝ) ≤
      Real.exp (-(2 * Δ ^ 2 / V)) := by
    have h1 : (Bad.card : ℝ) / ((Fintype.card (ι → Bool) : ℕ) : ℝ) *
        Real.exp (-lam * (μ - Δ)) ≤
        Real.exp (-lam * μ + lam ^ 2 * V / 8) := by
      rw [div_mul_eq_mul_div]
      refine le_trans ((div_le_div_of_nonneg_right hmark hNpos.le).trans hmgf)
        (Real.exp_le_exp.mpr ?_)
      nlinarith [sq_nonneg lam, hcV]
    calc (Bad.card : ℝ) / ((Fintype.card (ι → Bool) : ℕ) : ℝ)
        = (Bad.card : ℝ) / ((Fintype.card (ι → Bool) : ℕ) : ℝ) *
            Real.exp (-lam * (μ - Δ)) * Real.exp (lam * (μ - Δ)) := by
          rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.exp (-lam * μ + lam ^ 2 * V / 8) * Real.exp (lam * (μ - Δ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = Real.exp (-(2 * Δ ^ 2 / V)) := by
          rw [← Real.exp_add]
          congr 1
          dsimp only [lam]
          field_simp
          ring
  rwa [div_le_iff₀ hNpos, mul_comm] at hbound

/-- Auxiliary asymptotic lemma: `(log x) ^ C / x → 0` as `x → +∞` for every `C : ℝ`, phrased as
eventual domination `D * (log n) ^ C ≤ n`. -/
private lemma eventually_mul_log_rpow_le (D C : ℝ) :
    ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n → D * (Real.log (n : ℝ)) ^ C ≤ (n : ℝ) := by
  set m : ℕ := max 1 (Nat.ceil C)
  set K : ℝ := max 1 D
  set N : ℕ := max 4 (Nat.ceil ((2 * (m : ℝ) * K) ^ (2 * m)))
  refine ⟨N, le_max_left _ _, fun n hn => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he_lt : Real.exp 1 ≤ (n : ℝ) :=
      le_trans (le_trans exp_one_lt.le (by norm_num : (2.72 : ℝ) ≤ 4)) (by exact_mod_cast hn4)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he_lt
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
  have hlog_le : Real.log (n : ℝ) ≤ 2 * (m : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ))) := by
    have hpow_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ))) := Real.rpow_pos_of_pos hn_pos _
    have h1 := Real.log_le_sub_one_of_pos hpow_pos
    rw [Real.log_rpow hn_pos, one_div_mul_eq_div, div_le_iff₀ (by positivity)] at h1
    linarith
  have hrpow_le : (Real.log (n : ℝ)) ^ C ≤ (Real.log (n : ℝ)) ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlog_ge1
      (le_trans (Nat.le_ceil C) (by exact_mod_cast le_max_right 1 (Nat.ceil C)))
  have hsqrt_le : K * (2 * (m : ℝ)) ^ m ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have hbase : (2 * (m : ℝ) * K) ^ (2 * m) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right 4 _) hn)
    have hK1 : 1 ≤ K := le_max_left 1 D
    have hKm : K ≤ K ^ m := le_self_pow₀ hK1 (Nat.one_le_iff_ne_zero.mp (le_max_left 1 _))
    have hlhs : (K * (2 * (m : ℝ)) ^ m) ^ 2 ≤ (2 * (m : ℝ) * K) ^ (2 * m) := by
      calc (K * (2 * (m : ℝ)) ^ m) ^ 2
          ≤ (K ^ m * (2 * (m : ℝ)) ^ m) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_right hKm (by positivity)) 2
        _ = (2 * (m : ℝ) * K) ^ (2 * m) := by
            rw [← mul_pow, ← pow_mul, mul_comm K, mul_comm m 2]
    have hrhs : ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have hsq : (K * (2 * (m : ℝ)) ^ m) ^ 2 ≤ ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
      rw [hrhs]; exact le_trans hlhs hbase
    exact le_of_sq_le_sq hsq (by positivity)
  have hhalf : ((n : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ)))) ^ m * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
    have : (1 : ℝ) / (2 * (m : ℝ)) * (m : ℝ) + 1 / 2 = 1 := by field_simp; norm_num
    rw [this, Real.rpow_one]
  calc D * (Real.log (n : ℝ)) ^ C
      ≤ K * (Real.log (n : ℝ)) ^ m :=
        mul_le_mul (le_max_right 1 D) hrpow_le (by positivity) (by positivity)
    _ ≤ K * (2 * (m : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ)))) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlog_le m) (by positivity)
    _ = (K * (2 * (m : ℝ)) ^ m) * ((n : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ)))) ^ m := by
        rw [mul_pow]; ring
    _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * ((n : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ)))) ^ m :=
        mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
    _ = (n : ℝ) := by rw [mul_comm, hhalf]

/-! ### Section 3: Universal sharp upper bound for hole-free and dense regular pairs -/

/-- Finite configuration space for the subsampled product-intersection graph `G*(k, t) ∩ H`:
left and right tuple assignments `u, v : Fin n → Fin t → Fin k` together with a ternary mask
`η : Fin n × Fin n → Fin 3` (edge kept when `η (i, j) ≠ 0`, i.e., with probability `2 / 3`). -/
private abbrev ProdInterCfg (n k t : ℕ) : Type :=
  (Fin n → Fin t → Fin k) × (Fin n → Fin t → Fin k) × (Fin n × Fin n → Fin 3)

/-- Edge set of the subsampled product-intersection graph `G*(k, t) ∩ H`. -/
private def prodInterEdges {n k t : ℕ} (ω : ProdInterCfg n k t) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => (∀ s : Fin t, ω.1 p.1 s ≠ ω.2.1 p.2 s) ∧ ω.2.2 p ≠ 0

/-- Bernoulli lower bound `(k - 1) ^ t * k ≥ k ^ t * (k - t)` for `t ≤ k`, phrased on `ℝ` as
`1 - t / k ≤ (1 - 1 / k) ^ t`. -/
private lemma one_sub_inv_pow_ge {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    1 - (t : ℝ) / (k : ℝ) ≤ (1 - 1 / (k : ℝ)) ^ t := by
  have h1 : -(2 : ℝ) ≤ -(1 / (k : ℝ)) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk1 (by positivity)
    linarith
  simpa only [sub_eq_add_neg, mul_neg, mul_one_div] using one_add_mul_le_pow h1 t

/-- Marginal edge probability and Markov lower-tail bound for `prodInterEdges`: when `1 ≤ k` and
`6 * t ≤ k`, the fraction of configurations with `graphDensity < 1 / 2` is at most `8 / 9`. -/
private lemma prodInter_low_density_bound {n k t : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (htk : 6 * t ≤ k) :
    (((Finset.univ : Finset (ProdInterCfg n k t)).filter
        (fun ω => graphDensity (prodInterEdges ω) < 1 / 2)).card : ℝ) ≤
      (8 / 9 : ℝ) * ((Fintype.card (ProdInterCfg n k t) : ℕ) : ℝ) := by
  set N : ℝ := ((Fintype.card (ProdInterCfg n k t) : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpair_edge : ∀ p : Fin n × Fin n,
      (5 / 9 : ℝ) * N ≤
        (((Finset.univ : Finset (ProdInterCfg n k t)).filter
          (fun ω => p ∈ prodInterEdges ω)).card : ℝ) := by
    rintro ⟨i, j⟩
    have hmask : (((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter
        (fun η => η (i, j) ≠ 0)).card : ℝ) =
        (2 / 3 : ℝ) * ((Fintype.card (Fin n × Fin n → Fin 3) : ℕ) : ℝ) := by
      have hpart : ∀ c : Fin 3,
          ((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter
            (fun η => η (i, j) = c)).card =
          ((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter
            (fun η => η (i, j) = 0)).card := by
        intro c
        refine Finset.card_bij (fun η _ q => if q = (i, j) then (η q - c : Fin 3) else η q) ?_ ?_ ?_
        · intro η hη
          have hc := (Finset.mem_filter.mp hη).2
          simp [hc]
        · intro η₁ _ η₂ _ heq
          funext q
          have hq := congrFun heq q
          by_cases h : q = (i, j)
          · subst h
            simp only [↓reduceIte] at hq
            have := congrArg (fun z : Fin 3 => z + c) hq
            simpa only [sub_add_cancel] using this
          · simp only [h, ↓reduceIte] at hq
            exact hq
        · intro η hη
          refine ⟨fun q => if q = (i, j) then (η q + c : Fin 3) else η q, ?_, ?_⟩
          · simp [(Finset.mem_filter.mp hη).2]
          · ext q; by_cases h : q = (i, j) <;> simp [h]
      have htot : Fintype.card (Fin n × Fin n → Fin 3) =
          3 * ((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter
            (fun η => η (i, j) = 0)).card := by
        have : Fintype.card (Fin n × Fin n → Fin 3) =
            ∑ c : Fin 3, ((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter
              (fun η => η (i, j) = c)).card := by
          rw [← Finset.card_univ, ← Finset.card_biUnion]
          · congr 1; ext η; simp
          · intro c₁ _ c₂ _ hne
            exact Finset.disjoint_left.mpr fun η h1 h2 =>
              hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [this]
        simp_rw [hpart]
        simp
      have hcomp : ((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter
          (fun η => η (i, j) ≠ 0)).card +
          ((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter
            (fun η => η (i, j) = 0)).card =
          Fintype.card (Fin n × Fin n → Fin 3) := by
        simpa only [not_not, Finset.card_univ] using
          Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin n × Fin n → Fin 3))) (fun η => η (i, j) ≠ 0)
      have hnat : 3 * ((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter
          (fun η => η (i, j) ≠ 0)).card =
          2 * Fintype.card (Fin n × Fin n → Fin 3) := by omega
      have hR : (3 : ℝ) * (((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter
          (fun η => η (i, j) ≠ 0)).card : ℝ) =
          2 * ((Fintype.card (Fin n × Fin n → Fin 3) : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hprod_uv : ∀ v₀ : Fin t → Fin k,
        (((Finset.univ : Finset (Fin n → Fin t → Fin k)).filter
          (fun u => ∀ s : Fin t, u i s ≠ v₀ s)).card : ℝ) =
        (1 - 1 / (k : ℝ)) ^ t * ((Fintype.card (Fin n → Fin t → Fin k) : ℕ) : ℝ) := by
      intro v₀
      let S : Finset (Fin t → Fin k) :=
        Fintype.piFinset fun s : Fin t => (Finset.univ : Finset (Fin k)).erase (v₀ s)
      have hSc : (S.card : ℝ) = ((k - 1 : ℕ) : ℝ) ^ t := by
        simp only [S, Fintype.card_piFinset, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, Finset.prod_const, Nat.cast_pow]
      have hbij : ((Finset.univ : Finset (Fin n → Fin t → Fin k)).filter
          (fun u => ∀ s : Fin t, u i s ≠ v₀ s)).card =
          S.card * Fintype.card ({x : Fin n // x ≠ i} → Fin t → Fin k) := by
        rw [← Fintype.card_coe S, ← Fintype.card_prod, ← Finset.card_univ]
        refine Finset.card_bij
          (fun u hu => (⟨u i, Fintype.mem_piFinset.mpr fun s =>
            Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hu).2 s, Finset.mem_univ _⟩⟩,
            fun x => u x.1))
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro u₁ _ u₂ _ heq
          rcases Prod.mk.inj heq with ⟨h1, h2⟩
          funext x
          by_cases hx : x = i
          · subst hx; exact congrArg Subtype.val h1
          · exact congrFun h2 ⟨x, hx⟩
        · rintro ⟨⟨w, hw⟩, g⟩ _
          refine ⟨fun x => if hx : x = i then w else g ⟨x, hx⟩, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ?_⟩
            simpa using (Finset.mem_erase.mp (Fintype.mem_piFinset.mp hw s)).1
          · ext1
            · apply Subtype.ext; simp
            · ext ⟨x, hx⟩; simp [hx]
      have htot : Fintype.card (Fin n → Fin t → Fin k) =
          k ^ t * Fintype.card ({x : Fin n // x ≠ i} → Fin t → Fin k) := by
        have h1 : Fintype.card ({x : Fin n // x ≠ i} → Fin t → Fin k) =
            (k ^ t) ^ (n - 1) := by
          have hc : Fintype.card {x : Fin n // x ≠ i} = n - 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
          simp [hc]
        rw [h1, ← pow_succ', Nat.sub_add_cancel hn]
        simp
      have hk1 : ((k - 1 : ℕ) : ℝ) = (1 - 1 / (k : ℝ)) * (k : ℝ) := by
        rw [Nat.cast_sub hk, Nat.cast_one, sub_mul, one_mul, one_div_mul_cancel hk_pos.ne']
      calc (((Finset.univ : Finset (Fin n → Fin t → Fin k)).filter
            (fun u => ∀ s : Fin t, u i s ≠ v₀ s)).card : ℝ)
          = (S.card : ℝ) * ((Fintype.card ({x : Fin n // x ≠ i} → Fin t → Fin k) : ℕ) : ℝ) := by
            exact_mod_cast hbij
        _ = (1 - 1 / (k : ℝ)) ^ t *
            (((k ^ t : ℕ) : ℝ) *
              ((Fintype.card ({x : Fin n // x ≠ i} → Fin t → Fin k) : ℕ) : ℝ)) := by
            rw [hSc, hk1, mul_pow, Nat.cast_pow]; ring
        _ = (1 - 1 / (k : ℝ)) ^ t * ((Fintype.card (Fin n → Fin t → Fin k) : ℕ) : ℝ) := by
            congr 1; exact_mod_cast htot.symm
    have hsplit : (((Finset.univ : Finset (ProdInterCfg n k t)).filter
        (fun ω => (i, j) ∈ prodInterEdges ω)).card : ℝ) =
        (∑ v : Fin n → Fin t → Fin k,
          (((Finset.univ : Finset (Fin n → Fin t → Fin k)).filter
            (fun u => ∀ s : Fin t, u i s ≠ v j s)).card : ℝ)) *
        (((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter
          (fun η => η (i, j) ≠ 0)).card : ℝ) := by
      have hnat : ((Finset.univ : Finset (ProdInterCfg n k t)).filter
          (fun ω => (i, j) ∈ prodInterEdges ω)).card =
          ((Finset.univ : Finset ((Fin n → Fin t → Fin k) × (Fin n → Fin t → Fin k))).filter
            (fun uv => ∀ s : Fin t, uv.1 i s ≠ uv.2 j s)).card *
          ((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter
            (fun η => η (i, j) ≠ 0)).card := by
        rw [← Finset.card_product]
        refine Finset.card_bij (fun ω _ => ((ω.1, ω.2.1), ω.2.2)) ?_ ?_ ?_
        · intro ω hω
          have hp := (Finset.mem_filter.mp (Finset.mem_filter.mp hω).2).2
          exact Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩⟩
        · rintro ⟨u₁, v₁, η₁⟩ _ ⟨u₂, v₂, η₂⟩ _ h
          rcases Prod.mk.inj h with ⟨huv, rfl⟩
          rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
          rfl
        · rintro ⟨⟨u, v⟩, η⟩ h
          rcases Finset.mem_product.mp h with ⟨huv, hη⟩
          refine ⟨(u, v, η), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp huv).2, (Finset.mem_filter.mp hη).2⟩⟩, rfl⟩
      have huv_sum : ((Finset.univ : Finset
            ((Fin n → Fin t → Fin k) × (Fin n → Fin t → Fin k))).filter
            (fun uv => ∀ s : Fin t, uv.1 i s ≠ uv.2 j s)).card =
          ∑ v : Fin n → Fin t → Fin k,
            ((Finset.univ : Finset (Fin n → Fin t → Fin k)).filter
              (fun u => ∀ s : Fin t, u i s ≠ v j s)).card := by
        rw [Finset.card_eq_sum_ones,
          ← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_const, smul_eq_mul, mul_one]
        refine Finset.card_bij (fun uv _ => uv.1) ?_ ?_ ?_
        · intro uv huv
          rcases Finset.mem_filter.mp huv with ⟨h1, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2⟩
        · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ (rfl : u₁ = u₂)
          have hv1 := (Finset.mem_filter.mp h₁).2
          have hv2 := (Finset.mem_filter.mp h₂).2
          subst hv1 hv2; rfl
        · intro u hu
          exact ⟨(u, v), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩, rfl⟩
      rw [hnat, huv_sum]
      push_cast
      rfl
    rw [hsplit]
    simp_rw [hprod_uv]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hmask]
    have hN_eq : N = ((Fintype.card (Fin n → Fin t → Fin k) : ℕ) : ℝ) *
        ((Fintype.card (Fin n → Fin t → Fin k) : ℕ) : ℝ) *
        ((Fintype.card (Fin n × Fin n → Fin 3) : ℕ) : ℝ) := by
      dsimp only [N, ProdInterCfg]
      simp [mul_assoc]
    have h56 : (5 / 6 : ℝ) ≤ (1 - 1 / (k : ℝ)) ^ t := by
      refine le_trans ?_ (one_sub_inv_pow_ge hk t)
      have htkR : (6 : ℝ) * (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast htk
      rw [le_sub_comm, div_le_iff₀ hk_pos]
      linarith
    rw [hN_eq]
    have hnn : 0 ≤ ((Fintype.card (Fin n → Fin t → Fin k) : ℕ) : ℝ) *
        ((Fintype.card (Fin n → Fin t → Fin k) : ℕ) : ℝ) *
        ((Fintype.card (Fin n × Fin n → Fin 3) : ℕ) : ℝ) := by positivity
    nlinarith
  have hsum_d : (5 / 9 : ℝ) * N ≤
      ∑ ω : ProdInterCfg n k t, graphDensity (prodInterEdges ω) := by
    simp_rw [graphDensity_eq]
    rw [← Finset.sum_div, le_div_iff₀ (mul_pos hn_pos hn_pos)]
    have hexch : ∑ ω : ProdInterCfg n k t, ((prodInterEdges ω).card : ℝ) =
        ∑ p : Fin n × Fin n,
          (((Finset.univ : Finset (ProdInterCfg n k t)).filter
            (fun ω => p ∈ prodInterEdges ω)).card : ℝ) := by
      simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      have h1 : ∀ ω : ProdInterCfg n k t,
          ∑ _p ∈ prodInterEdges ω, (1 : ℝ) =
            ∑ p : Fin n × Fin n, if p ∈ prodInterEdges ω then (1 : ℝ) else 0 :=
        fun ω => by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_filter]
    rw [hexch]
    calc (5 / 9 : ℝ) * N * ((n : ℝ) * (n : ℝ))
        = ∑ _p : Fin n × Fin n, (5 / 9 : ℝ) * N := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]; ring
      _ ≤ ∑ p : Fin n × Fin n,
          (((Finset.univ : Finset (ProdInterCfg n k t)).filter
            (fun ω => p ∈ prodInterEdges ω)).card : ℝ) :=
          Finset.sum_le_sum fun p _ => hpair_edge p
  set Low := (Finset.univ : Finset (ProdInterCfg n k t)).filter
    (fun ω => graphDensity (prodInterEdges ω) < 1 / 2)
  have hmark : (1 / 2 : ℝ) * (Low.card : ℝ) ≤
      ∑ ω : ProdInterCfg n k t, (1 - graphDensity (prodInterEdges ω)) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun ω hω => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun ω _ _ => sub_nonneg.mpr (edgeDensity_le_one _ _ _)))
    have := (Finset.mem_filter.mp hω).2
    linarith
  have hsum_comp : ∑ ω : ProdInterCfg n k t, (1 - graphDensity (prodInterEdges ω)) =
      N - ∑ ω : ProdInterCfg n k t, graphDensity (prodInterEdges ω) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  linarith

/-- First bad-event bound on `ProdInterCfg`: for `ε ∈ (0, 1 / 200]`, `k = ⌊1 / (16 * ε)⌋`,
`t = k / 6`, and any `m ≥ 1` with `m > max(6 * n * 2 ^ (-1 / (2500 * ε)), 4 / ε)`, strictly fewer
than `(1 / 20) * |Ω|` configurations contain an `ε`-hole-free pair `(X, Y)` with
`min(|X|, |Y|) ≥ m`. -/
private lemma prodInter_bad1_bound {n k t m : ℕ} {ε : ℝ}
    (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 200)
    (hk : k = Nat.floor (1 / (16 * ε))) (ht : t = k / 6)
    (hm_exp : 6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε)) < (m : ℝ))
    (hm_mid : 4 / ε < (m : ℝ))
    [DecidablePred fun ω : ProdInterCfg n k t => ∃ X Y : Finset (Fin n),
      IsHoleFree (prodInterEdges ω) ε X Y ∧ m ≤ X.card ∧ m ≤ Y.card] :
    (((Finset.univ : Finset (ProdInterCfg n k t)).filter
        (fun ω => ∃ X Y : Finset (Fin n),
          IsHoleFree (prodInterEdges ω) ε X Y ∧ m ≤ X.card ∧ m ≤ Y.card)).card : ℝ) <
      (1 / 20 : ℝ) * ((Fintype.card (ProdInterCfg n k t) : ℕ) : ℝ) := by
  classical
  convert (show (((Finset.univ : Finset (ProdInterCfg n k t)).filter
      (fun ω => ∃ X Y : Finset (Fin n),
        IsHoleFree (prodInterEdges ω) ε X Y ∧ m ≤ X.card ∧ m ≤ Y.card)).card : ℝ) <
      (1 / 20 : ℝ) * ((Fintype.card (ProdInterCfg n k t) : ℕ) : ℝ) from ?_) using 3
  have hk_ge : 12 ≤ k := by
    rw [hk]
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (show (0 : ℝ) < 16 * ε by positivity)]
    norm_num; linarith
  have hk1 : 1 ≤ k := by omega
  have ht1 : 1 ≤ t := by omega
  have hεk : ε * (k : ℝ) ≤ 1 / 16 := by
    have hfl : (k : ℝ) ≤ 1 / (16 * ε) := hk ▸ Nat.floor_le (by positivity)
    have := mul_le_mul_of_nonneg_left hfl hε0.le
    have hsimp : ε * (1 / (16 * ε)) = 1 / 16 := by field_simp
    linarith
  set h : ℕ := (m + 1) / 2
  have hh1 : 1 ≤ h := by
    have hm1 : 1 ≤ m := by
      have : (4 : ℝ) < (m : ℝ) := lt_trans (by rw [lt_div_iff₀ hε0]; linarith) hm_mid
      exact_mod_cast (by linarith : (1 : ℝ) ≤ (m : ℝ))
    omega
  have hh_ge_half : (m : ℝ) / 2 ≤ (h : ℝ) := by
    have : m ≤ 2 * h := by omega
    have hR : (m : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast this
    linarith
  let tupBad (u : Fin n → Fin t → Fin k) : Prop :=
    ∃ F : Fin t → Finset (Fin k), 2 * ∑ s : Fin t, (F s).card ≤ k * t ∧
      ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard h,
        ∀ i ∈ S, ((Finset.univ : Finset (Fin t)).filter (fun s => u i s ∉ F s)).card ≤ t / 8
  have hred : ∀ ω : ProdInterCfg n k t,
      (∃ X Y : Finset (Fin n),
        IsHoleFree (prodInterEdges ω) ε X Y ∧ m ≤ X.card ∧ m ≤ Y.card) →
      tupBad ω.1 ∨ tupBad ω.2.1 := by
    rintro ⟨u, v, η⟩ ⟨X, Y, ⟨hXne, hYne, hnohole⟩, hmX, hmY⟩
    let FX : Fin t → Finset (Fin k) := fun s =>
      Finset.univ.filter fun a => ε * (X.card : ℝ) ≤ ((X.filter (fun i => u i s = a)).card : ℝ)
    let FY : Fin t → Finset (Fin k) := fun s =>
      Finset.univ.filter fun a => ε * (Y.card : ℝ) ≤ ((Y.filter (fun j => v j s = a)).card : ℝ)
    have hdisj : ∀ s : Fin t, Disjoint (FX s) (FY s) := by
      intro s
      refine Finset.disjoint_left.mpr fun a haX haY => hnohole ?_
      set A := X.filter (fun i => u i s = a)
      set B := Y.filter (fun j => v j s = a)
      have hAc : ε * (X.card : ℝ) ≤ (A.card : ℝ) := (Finset.mem_filter.mp haX).2
      have hBc : ε * (Y.card : ℝ) ≤ (B.card : ℝ) := (Finset.mem_filter.mp haY).2
      have hAne : A.Nonempty := Finset.card_pos.mp (by
        have : (0 : ℝ) < (A.card : ℝ) :=
          lt_of_lt_of_le (mul_pos hε0 (Nat.cast_pos.mpr hXne.card_pos)) hAc
        exact_mod_cast this)
      have hBne : B.Nonempty := Finset.card_pos.mp (by
        have : (0 : ℝ) < (B.card : ℝ) :=
          lt_of_lt_of_le (mul_pos hε0 (Nat.cast_pos.mpr hYne.card_pos)) hBc
        exact_mod_cast this)
      refine ⟨A, Finset.filter_subset _ _, B, Finset.filter_subset _ _,
        hAne, hBne, hAc, hBc, ?_⟩
      rw [edgeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨i, j⟩ hij hpE
      rcases Finset.mem_product.mp hij with ⟨hiA, hjB⟩
      have hui : u i s = a := (Finset.mem_filter.mp hiA).2
      have hvj : v j s = a := (Finset.mem_filter.mp hjB).2
      exact (Finset.mem_filter.mp hpE).2.1 s (hui.trans hvj.symm)
    have hsumXY : (∑ s : Fin t, (FX s).card) + (∑ s : Fin t, (FY s).card) ≤ k * t := by
      rw [← Finset.sum_add_distrib]
      calc ∑ s : Fin t, ((FX s).card + (FY s).card)
          = ∑ s : Fin t, (FX s ∪ FY s).card :=
            Finset.sum_congr rfl fun s _ => (Finset.card_union_of_disjoint (hdisj s)).symm
        _ ≤ ∑ _s : Fin t, k :=
            Finset.sum_le_sum fun s _ => by simpa using Finset.card_le_univ (FX s ∪ FY s)
        _ = k * t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    have hextract : ∀ (w : Fin n → Fin t → Fin k) (Z : Finset (Fin n))
        (F : Fin t → Finset (Fin k)),
        m ≤ Z.card →
        (∀ s a, a ∉ F s → ((Z.filter (fun i => w i s = a)).card : ℝ) < ε * (Z.card : ℝ)) →
        2 * ∑ s : Fin t, (F s).card ≤ k * t → tupBad w := by
      intro w Z F hmZ hrare hFsum
      have hZpos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr (by omega)
      let G := Z.filter fun i =>
        ((Finset.univ : Finset (Fin t)).filter (fun s => w i s ∉ F s)).card ≤ t / 8
      have hGc : h ≤ G.card := by
        have hdbl : ((∑ i ∈ Z,
            ((Finset.univ : Finset (Fin t)).filter (fun s => w i s ∉ F s)).card : ℕ) : ℝ) ≤
            (t : ℝ) * (k : ℝ) * (ε * (Z.card : ℝ)) := by
          have heq : (∑ i ∈ Z,
              ((Finset.univ : Finset (Fin t)).filter (fun s => w i s ∉ F s)).card) =
              ∑ s : Fin t, ∑ a ∈ (Finset.univ : Finset (Fin k)) \ F s,
                (Z.filter (fun i => w i s = a)).card := by
            simp_rw [Finset.card_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            have h1 : ∑ i ∈ Z, (if w i s ∉ F s then 1 else 0) =
                (Z.filter (fun i => w i s ∉ F s)).card := (Finset.card_filter _ _).symm
            rw [h1]
            have h2 : ∑ a ∈ (Finset.univ : Finset (Fin k)) \ F s,
                ∑ x ∈ Z, (if w x s = a then 1 else 0) =
                ((Finset.univ \ F s).biUnion (fun a => Z.filter (fun x => w x s = a))).card := by
              rw [Finset.card_biUnion]
              · refine Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm
              · intro a₁ _ a₂ _ hne
                exact Finset.disjoint_left.mpr fun x h1x h2x =>
                  hne ((Finset.mem_filter.mp h1x).2.symm.trans (Finset.mem_filter.mp h2x).2)
            rw [h2]
            congr 1; ext x
            simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_sdiff,
              Finset.mem_univ, true_and]
            exact ⟨fun ⟨hx, hn⟩ => ⟨w x s, hn, hx, rfl⟩, fun ⟨_, hn, hx, he⟩ => ⟨hx, he ▸ hn⟩⟩
          rw [heq, Nat.cast_sum]
          calc ∑ s : Fin t, ((∑ a ∈ Finset.univ \ F s,
                (Z.filter (fun i => w i s = a)).card : ℕ) : ℝ)
              ≤ ∑ _s : Fin t, (k : ℝ) * (ε * (Z.card : ℝ)) := by
                refine Finset.sum_le_sum fun s _ => ?_
                rw [Nat.cast_sum]
                calc ∑ a ∈ Finset.univ \ F s, ((Z.filter (fun i => w i s = a)).card : ℝ)
                    ≤ ∑ _a ∈ Finset.univ \ F s, ε * (Z.card : ℝ) :=
                      Finset.sum_le_sum fun a ha => (hrare s a (Finset.mem_sdiff.mp ha).2).le
                  _ = (((Finset.univ \ F s).card : ℕ) : ℝ) * (ε * (Z.card : ℝ)) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ (k : ℝ) * (ε * (Z.card : ℝ)) :=
                      mul_le_mul_of_nonneg_right
                        (by
                          have hc : (Finset.univ \ F s).card ≤ k := by
                            simpa using Finset.card_le_univ (Finset.univ \ F s)
                          exact_mod_cast hc) (by positivity)
            _ = (t : ℝ) * (k : ℝ) * (ε * (Z.card : ℝ)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        have htkε : (t : ℝ) * (k : ℝ) * (ε * (Z.card : ℝ)) ≤ (t : ℝ) / 16 * (Z.card : ℝ) := by
          have : (k : ℝ) * ε ≤ 1 / 16 := by linarith
          nlinarith [show (0 : ℝ) ≤ (t : ℝ) * (Z.card : ℝ) by positivity]
        have hbad_lb : ((t / 8 + 1 : ℕ) : ℝ) * (((Z \ G).card : ℕ) : ℝ) ≤
            ((∑ i ∈ Z,
              ((Finset.univ : Finset (Fin t)).filter (fun s => w i s ∉ F s)).card : ℕ) : ℝ) := by
          have hnat : (t / 8 + 1) * (Z \ G).card ≤
              ∑ i ∈ Z, ((Finset.univ : Finset (Fin t)).filter (fun s => w i s ∉ F s)).card := by
            calc (t / 8 + 1) * (Z \ G).card
                = ∑ _i ∈ Z \ G, (t / 8 + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ i ∈ Z \ G,
                  ((Finset.univ : Finset (Fin t)).filter (fun s => w i s ∉ F s)).card := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  have hni : i ∉ G := (Finset.mem_sdiff.mp hi).2
                  have hiZ : i ∈ Z := (Finset.mem_sdiff.mp hi).1
                  have hnot : ¬ ((Finset.univ : Finset (Fin t)).filter
                      (fun s => w i s ∉ F s)).card ≤ t / 8 :=
                    fun hle => hni (Finset.mem_filter.mpr ⟨hiZ, hle⟩)
                  omega
              _ ≤ ∑ i ∈ Z,
                  ((Finset.univ : Finset (Fin t)).filter (fun s => w i s ∉ F s)).card :=
                  Finset.sum_le_sum_of_subset Finset.sdiff_subset
          exact_mod_cast hnat
        have ht8 : (t : ℝ) / 8 < ((t / 8 + 1 : ℕ) : ℝ) := by
          have : t < 8 * (t / 8 + 1) := by omega
          have hR : (t : ℝ) < 8 * ((t / 8 + 1 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have hlt_half : 2 * (Z \ G).card < Z.card := by
          by_contra hge
          have hgeR : (Z.card : ℝ) / 2 ≤ ((Z \ G).card : ℝ) := by
            have : (Z.card : ℝ) ≤ 2 * ((Z \ G).card : ℝ) := by exact_mod_cast not_lt.mp hge
            linarith
          have h1 : (t : ℝ) / 8 * ((Z.card : ℝ) / 2) <
              ((t / 8 + 1 : ℕ) : ℝ) * ((Z \ G).card : ℝ) := by
            calc (t : ℝ) / 8 * ((Z.card : ℝ) / 2)
                < ((t / 8 + 1 : ℕ) : ℝ) * ((Z.card : ℝ) / 2) :=
                  mul_lt_mul_of_pos_right ht8 (by positivity)
              _ ≤ ((t / 8 + 1 : ℕ) : ℝ) * ((Z \ G).card : ℝ) :=
                  mul_le_mul_of_nonneg_left hgeR (by positivity)
          have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
          nlinarith
        have hpart : G.card + (Z \ G).card = Z.card := by
          have hGZ : G ⊆ Z := Finset.filter_subset _ Z
          have := Finset.card_sdiff_add_card_eq_card hGZ
          omega
        omega
      rcases Finset.exists_subset_card_eq hGc with ⟨S, hSG, hSc⟩
      exact ⟨F, hFsum, S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSc⟩,
        fun i hi => (Finset.mem_filter.mp (hSG hi)).2⟩
    rcases (by omega : 2 * ∑ s, (FX s).card ≤ k * t ∨ 2 * ∑ s, (FY s).card ≤ k * t) with hX | hY
    · exact Or.inl (hextract u X FX hmX
        (fun s a ha => lt_of_not_ge fun hge => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hge⟩))
        hX)
    · exact Or.inr (hextract v Y FY hmY
        (fun s a ha => lt_of_not_ge fun hge => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hge⟩))
        hY)
  have htup_prob : (((Finset.univ : Finset (Fin n → Fin t → Fin k)).filter tupBad).card : ℝ) <
      (1 / 40 : ℝ) * ((Fintype.card (Fin n → Fin t → Fin k) : ℕ) : ℝ) := by
    by_cases hhn : h ≤ n
    · have hsingle : ∀ (F : Fin t → Finset (Fin k)),
          2 * ∑ s : Fin t, (F s).card ≤ k * t →
          ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard h,
          (((Finset.univ : Finset (Fin n → Fin t → Fin k)).filter
            (fun u => ∀ i ∈ S,
              ((Finset.univ : Finset (Fin t)).filter (fun s => u i s ∉ F s)).card ≤
                t / 8)).card : ℝ) ≤
            ((Fintype.card (Fin n → Fin t → Fin k) : ℕ) : ℝ) *
              (2 : ℝ) ^ (-((t : ℝ) * (h : ℝ)) / 7) := by
        intro F hFsum S hS
        have hSc : S.card = h := (Finset.mem_powersetCard.mp hS).2
        let Good : Finset (Fin t → Fin k) := Finset.univ.filter fun w =>
          ((Finset.univ : Finset (Fin t)).filter (fun s => w s ∉ F s)).card ≤ t / 8
        have hGc : (Good.card : ℝ) ≤ (k : ℝ) ^ t * (2 : ℝ) ^ (-(t : ℝ) / 7) :=
          frequent_coord_tail ht1 hk1 F hFsum
        have hbij : ((Finset.univ : Finset (Fin n → Fin t → Fin k)).filter
            (fun u => ∀ i ∈ S, u i ∈ Good)).card =
            Good.card ^ h * (k ^ t) ^ (n - h) := by
          let Sc := (Finset.univ : Finset (Fin n)) \ S
          have hScc : Sc.card = n - h := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), hSc, Finset.card_univ,
              Fintype.card_fin]
          have h1 : Good.card ^ h = Fintype.card (S → Good) := by
            rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, hSc]
          have h2 : (k ^ t) ^ (n - h) = Fintype.card (Sc → Fin t → Fin k) := by
            rw [Fintype.card_fun, Fintype.card_coe, hScc, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin]
          rw [h1, h2, ← Fintype.card_prod, ← Finset.card_univ]
          refine Finset.card_bij
            (fun u hu => (fun i : S => ⟨u i.1, (Finset.mem_filter.mp hu).2 i.1 i.2⟩,
              fun j : Sc => u j.1))
            (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro u₁ _ u₂ _ heq
            rcases Prod.mk.inj heq with ⟨ha, hb⟩
            funext i
            by_cases hi : i ∈ S
            · exact congrArg Subtype.val (congrFun ha ⟨i, hi⟩)
            · exact congrFun hb ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
          · rintro ⟨f, g⟩ _
            refine ⟨fun i => if hi : i ∈ S then (f ⟨i, hi⟩).1 else
              g ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩, ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
              simp [hi, (f ⟨i, hi⟩).2]
            · ext1
              · funext ⟨i, hi⟩; apply Subtype.ext; simp [hi]
              · funext ⟨j, hj⟩; have hnj := (Finset.mem_sdiff.mp hj).2; simp [hnj]
        have hfilt_eq : ((Finset.univ : Finset (Fin n → Fin t → Fin k)).filter
            (fun u => ∀ i ∈ S,
              ((Finset.univ : Finset (Fin t)).filter (fun s => u i s ∉ F s)).card ≤
                t / 8)) =
            (Finset.univ.filter fun u => ∀ i ∈ S, u i ∈ Good) := by
          ext u; simp [Good]
        have htot : ((Fintype.card (Fin n → Fin t → Fin k) : ℕ) : ℝ) =
            ((k : ℝ) ^ t) ^ h * ((k : ℝ) ^ t) ^ (n - h) := by
          rw [← pow_add, Nat.add_sub_cancel' hhn]
          simp
        rw [hfilt_eq]
        calc (((Finset.univ : Finset (Fin n → Fin t → Fin k)).filter
              (fun u => ∀ i ∈ S, u i ∈ Good)).card : ℝ)
            = (Good.card : ℝ) ^ h * ((k : ℝ) ^ t) ^ (n - h) := by
              rw [hbij]; push_cast; rfl
          _ ≤ ((k : ℝ) ^ t * (2 : ℝ) ^ (-(t : ℝ) / 7)) ^ h * ((k : ℝ) ^ t) ^ (n - h) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hGc h) (by positivity)
          _ = ((Fintype.card (Fin n → Fin t → Fin k) : ℕ) : ℝ) *
                (2 : ℝ) ^ (-((t : ℝ) * (h : ℝ)) / 7) := by
              rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num), htot]
              have : -(t : ℝ) / 7 * (h : ℝ) = -((t : ℝ) * (h : ℝ)) / 7 := by ring
              rw [this]; ring
      have hunion : (((Finset.univ : Finset (Fin n → Fin t → Fin k)).filter tupBad).card : ℝ) ≤
          ((2 : ℝ) ^ (k * t)) * (n.choose h : ℝ) *
            (((Fintype.card (Fin n → Fin t → Fin k) : ℕ) : ℝ) *
              (2 : ℝ) ^ (-((t : ℝ) * (h : ℝ)) / 7)) := by
        let Fset := (Finset.univ : Finset (Fin t → Finset (Fin k))).filter
          fun F => 2 * ∑ s : Fin t, (F s).card ≤ k * t
        have hsub : (Finset.univ : Finset (Fin n → Fin t → Fin k)).filter tupBad ⊆
            Fset.biUnion fun F =>
              ((Finset.univ : Finset (Fin n)).powersetCard h).biUnion fun S =>
                Finset.univ.filter fun u => ∀ i ∈ S,
                  ((Finset.univ : Finset (Fin t)).filter (fun s => u i s ∉ F s)).card ≤ t / 8 := by
          intro u hu
          rcases (Finset.mem_filter.mp hu).2 with ⟨F, hF, S, hS, huS⟩
          exact Finset.mem_biUnion.mpr ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ F, hF⟩,
            Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huS⟩⟩⟩
        have hnat := le_trans (Finset.card_le_card hsub) (Finset.card_biUnion_le)
        have hR : (((Finset.univ : Finset (Fin n → Fin t → Fin k)).filter tupBad).card : ℝ) ≤
            ∑ F ∈ Fset, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard h,
              (((Finset.univ : Finset (Fin n → Fin t → Fin k)).filter
                (fun u => ∀ i ∈ S,
                  ((Finset.univ : Finset (Fin t)).filter (fun s => u i s ∉ F s)).card ≤
                    t / 8)).card : ℝ) := by
          refine le_trans (Nat.cast_le.mpr hnat) ?_
          rw [Nat.cast_sum]
          exact Finset.sum_le_sum fun F _ =>
            le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) (by rw [Nat.cast_sum])
        have hFc : (Fset.card : ℝ) ≤ (2 : ℝ) ^ (k * t) := by
          have : Fset.card ≤ 2 ^ (k * t) := by
            refine le_trans (Finset.card_le_univ Fset) ?_
            simp [pow_mul]
          exact_mod_cast this
        calc (((Finset.univ : Finset (Fin n → Fin t → Fin k)).filter tupBad).card : ℝ)
            ≤ ∑ F ∈ Fset, ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard h,
                ((Fintype.card (Fin n → Fin t → Fin k) : ℕ) : ℝ) *
                  (2 : ℝ) ^ (-((t : ℝ) * (h : ℝ)) / 7) :=
              le_trans hR (Finset.sum_le_sum fun F hF =>
                Finset.sum_le_sum fun S hS => hsingle F (Finset.mem_filter.mp hF).2 S hS)
          _ = (Fset.card : ℝ) * (n.choose h : ℝ) *
                (((Fintype.card (Fin n → Fin t → Fin k) : ℕ) : ℝ) *
                  (2 : ℝ) ^ (-((t : ℝ) * (h : ℝ)) / 7)) := by
              simp [Finset.card_powersetCard, mul_assoc]
          _ ≤ (2 : ℝ) ^ (k * t) * (n.choose h : ℝ) *
                (((Fintype.card (Fin n → Fin t → Fin k) : ℕ) : ℝ) *
                  (2 : ℝ) ^ (-((t : ℝ) * (h : ℝ)) / 7)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hFc (Nat.cast_nonneg _)) (by positivity)
      have hp1 : (2 : ℝ) ^ (k * t) * (2 : ℝ) ^ (-((t : ℝ) * (h : ℝ)) / 14) < 1 / 40 := by
        have hh_gt : (2 : ℝ) / ε < (h : ℝ) := by
          have : (4 / ε) / 2 = (2 : ℝ) / ε := by ring
          linarith
        have hk_ub : (k : ℝ) ≤ 1 / (16 * ε) := hk ▸ Nat.floor_le (by positivity)
        have h84 : (84 : ℝ) ≤ 1 / (2 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
        have hexp_le : ((k * t : ℕ) : ℝ) - (t : ℝ) * (h : ℝ) / 14 ≤ -6 := by
          have hkh : (k : ℝ) - (h : ℝ) / 14 ≤ -6 := by
            have : 14 * (k : ℝ) + 84 ≤ (h : ℝ) := by
              have h14 : 14 * (k : ℝ) ≤ 14 / (16 * ε) := by
                have := mul_le_mul_of_nonneg_left hk_ub (by norm_num : (0 : ℝ) ≤ 14)
                linarith [show 14 * (1 / (16 * ε)) = 14 / (16 * ε) by ring]
              have hadd : 14 / (16 * ε) + 1 / (2 * ε) ≤ 2 / ε := by
                have h1 : 1 / (2 * ε) = 8 / (16 * ε) := by field_simp; ring
                have h2 : 2 / ε = 32 / (16 * ε) := by field_simp; ring
                rw [h1, h2, ← add_div]
                exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
              linarith
            linarith
          have ht1R : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
          rw [Nat.cast_mul]
          have : (k : ℝ) * (t : ℝ) - (t : ℝ) * (h : ℝ) / 14 =
              (t : ℝ) * ((k : ℝ) - (h : ℝ) / 14) := by ring
          rw [this]
          nlinarith
        rw [← Real.rpow_natCast (2 : ℝ) (k * t), ← Real.rpow_add (by norm_num)]
        calc (2 : ℝ) ^ (((k * t : ℕ) : ℝ) + -((t : ℝ) * (h : ℝ)) / 14)
            ≤ (2 : ℝ) ^ (-(6 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ < 1 / 40 := by norm_num
      have hp2 : (n.choose h : ℝ) * (2 : ℝ) ^ (-((t : ℝ) * (h : ℝ)) / 14) ≤ 1 := by
        have ht14 : 1 / (2500 * ε) ≤ (t : ℝ) / 14 := by
          have hk_lb : 1 / (16 * ε) - 1 < (k : ℝ) := hk ▸ Nat.sub_one_lt_floor _
          have h1_le : (1 : ℝ) ≤ 1 / (200 * ε) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          have ht_lb : (k : ℝ) / 9 ≤ (t : ℝ) := by
            have : k ≤ 9 * t := by omega
            have hR : (k : ℝ) ≤ 9 * (t : ℝ) := by exact_mod_cast this
            linarith
          have hcomb : 1 / (16 * ε) - 1 / (200 * ε) = 23 / (400 * ε) := by field_simp; ring
          have hk_lb2 : 23 / (400 * ε) ≤ (k : ℝ) := by linarith
          have ht14_lb : 23 / (50400 * ε) ≤ (t : ℝ) / 14 := by
            have : (23 / (400 * ε)) / (9 * 14) = 23 / (50400 * ε) := by ring
            linarith
          have hcmp : 1 / (2500 * ε) ≤ 23 / (50400 * ε) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          linarith
        have he_le : Real.exp 1 ≤ 3 := le_trans exp_one_lt.le (by norm_num)
        have hbase : Real.exp 1 * (n : ℝ) / (h : ℝ) * (2 : ℝ) ^ (-(t : ℝ) / 14) ≤ 1 := by
          have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
          have hh_exp : 3 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε)) ≤ (h : ℝ) := by linarith
          have hpow_le : (2 : ℝ) ^ (-(t : ℝ) / 14) ≤ (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
              have : -(t : ℝ) / 14 = -((t : ℝ) / 14) := neg_div _ _
              have : -(1 : ℝ) / (2500 * ε) = -(1 / (2500 * ε)) := neg_div _ _
              linarith)
          rw [div_mul_eq_mul_div, div_le_one hh_pos]
          calc Real.exp 1 * (n : ℝ) * (2 : ℝ) ^ (-(t : ℝ) / 14)
              ≤ 3 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε)) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_right he_le (Nat.cast_nonneg n))
                  hpow_le (by positivity) (by positivity)
            _ ≤ (h : ℝ) := hh_exp
        calc (n.choose h : ℝ) * (2 : ℝ) ^ (-((t : ℝ) * (h : ℝ)) / 14)
            ≤ (Real.exp 1 * (n : ℝ) / (h : ℝ)) ^ h * ((2 : ℝ) ^ (-(t : ℝ) / 14)) ^ h := by
              have hrw : ((2 : ℝ) ^ (-(t : ℝ) / 14)) ^ h =
                  (2 : ℝ) ^ (-((t : ℝ) * (h : ℝ)) / 14) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                congr 1; ring
              rw [hrw]
              exact mul_le_mul_of_nonneg_right (choose_le_exp_mul_div_pow n h hh1) (by positivity)
          _ = (Real.exp 1 * (n : ℝ) / (h : ℝ) * (2 : ℝ) ^ (-(t : ℝ) / 14)) ^ h :=
              (mul_pow _ _ h).symm
          _ ≤ 1 ^ h := pow_le_pow_left₀ (by positivity) hbase h
          _ = 1 := one_pow h
      have hsplit2 : (2 : ℝ) ^ (-((t : ℝ) * (h : ℝ)) / 7) =
          (2 : ℝ) ^ (-((t : ℝ) * (h : ℝ)) / 14) * (2 : ℝ) ^ (-((t : ℝ) * (h : ℝ)) / 14) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have hcard_pos : (0 : ℝ) < ((Fintype.card (Fin n → Fin t → Fin k) : ℕ) : ℝ) := by
        have : 0 < k ^ (n * t) := pow_pos hk1 _
        simp only [Fintype.card_fun, Fintype.card_fin]
        positivity
      calc (((Finset.univ : Finset (Fin n → Fin t → Fin k)).filter tupBad).card : ℝ)
          ≤ ((2 : ℝ) ^ (k * t) * (2 : ℝ) ^ (-((t : ℝ) * (h : ℝ)) / 14)) *
              ((n.choose h : ℝ) * (2 : ℝ) ^ (-((t : ℝ) * (h : ℝ)) / 14)) *
              ((Fintype.card (Fin n → Fin t → Fin k) : ℕ) : ℝ) := by
            refine le_trans hunion (le_of_eq ?_)
            rw [hsplit2]; ring
        _ ≤ ((2 : ℝ) ^ (k * t) * (2 : ℝ) ^ (-((t : ℝ) * (h : ℝ)) / 14)) * 1 *
              ((Fintype.card (Fin n → Fin t → Fin k) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hp2 (by positivity)) hcard_pos.le
        _ < (1 / 40 : ℝ) * ((Fintype.card (Fin n → Fin t → Fin k) : ℕ) : ℝ) := by
            rw [mul_one]
            exact mul_lt_mul_of_pos_right hp1 hcard_pos
    · have hempty : (Finset.univ : Finset (Fin n → Fin t → Fin k)).filter tupBad = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun u _ ⟨F, _, S, hS, _⟩ => ?_
        have hSc := (Finset.mem_powersetCard.mp hS).2
        have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      have hpos : 0 < Fintype.card (Fin n → Fin t → Fin k) := by
        simp only [Fintype.card_fun, Fintype.card_fin]
        exact pow_pos (pow_pos (by omega : 0 < k) t) n
      positivity
  let B1L := (Finset.univ : Finset (ProdInterCfg n k t)).filter (fun ω => tupBad ω.1)
  let B1R := (Finset.univ : Finset (ProdInterCfg n k t)).filter (fun ω => tupBad ω.2.1)
  have hsub : ((Finset.univ : Finset (ProdInterCfg n k t)).filter
      (fun ω => ∃ X Y : Finset (Fin n),
        IsHoleFree (prodInterEdges ω) ε X Y ∧ m ≤ X.card ∧ m ≤ Y.card)).card ≤
      B1L.card + B1R.card :=
    le_trans (Finset.card_le_card fun ω hω => by
      rcases hred ω (Finset.mem_filter.mp hω).2 with hL | hR
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hL⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hR⟩))
      (Finset.card_union_le B1L B1R)
  have hB1L : (B1L.card : ℝ) =
      (((Finset.univ : Finset (Fin n → Fin t → Fin k)).filter tupBad).card : ℝ) *
      ((Fintype.card ((Fin n → Fin t → Fin k) × (Fin n × Fin n → Fin 3)) : ℕ) : ℝ) := by
    have hnat : B1L.card =
        ((Finset.univ : Finset (Fin n → Fin t → Fin k)).filter tupBad).card *
        (Finset.univ : Finset ((Fin n → Fin t → Fin k) × (Fin n × Fin n → Fin 3))).card := by
      rw [← Finset.card_product]
      refine (Finset.card_bij (fun p _ => (p.1, p.2.1, p.2.2)) ?_ ?_ ?_).symm
      · intro p hp
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2⟩
      · rintro ⟨u₁, v₁, η₁⟩ _ ⟨u₂, v₂, η₂⟩ _ h
        rcases Prod.mk.inj h with ⟨rfl, h'⟩
        rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; rfl
      · rintro ⟨u, v, η⟩ h
        exact ⟨(u, (v, η)), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp h).2⟩,
           Finset.mem_univ _⟩, rfl⟩
    simp only [Finset.card_univ] at hnat
    exact_mod_cast hnat
  have hB1R : (B1R.card : ℝ) =
      (((Finset.univ : Finset (Fin n → Fin t → Fin k)).filter tupBad).card : ℝ) *
      ((Fintype.card ((Fin n → Fin t → Fin k) × (Fin n × Fin n → Fin 3)) : ℕ) : ℝ) := by
    have hnat : B1R.card =
        ((Finset.univ : Finset (Fin n → Fin t → Fin k)).filter tupBad).card *
        (Finset.univ : Finset ((Fin n → Fin t → Fin k) × (Fin n × Fin n → Fin 3))).card := by
      rw [← Finset.card_product]
      refine (Finset.card_bij (fun p _ => (p.2.1, p.1, p.2.2)) ?_ ?_ ?_).symm
      · intro p hp
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2⟩
      · rintro ⟨v₁, u₁, η₁⟩ _ ⟨v₂, u₂, η₂⟩ _ h
        rcases Prod.mk.inj h with ⟨rfl, h'⟩
        rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; rfl
      · rintro ⟨u, v, η⟩ h
        exact ⟨(v, (u, η)), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp h).2⟩,
           Finset.mem_univ _⟩, rfl⟩
    simp only [Finset.card_univ] at hnat
    exact_mod_cast hnat
  have hrest_pos :
      (0 : ℝ) < ((Fintype.card ((Fin n → Fin t → Fin k) × (Fin n × Fin n → Fin 3)) : ℕ) : ℝ) := by
    have : 0 < Fintype.card (Fin n → Fin t → Fin k) := by
      simp only [Fintype.card_fun, Fintype.card_fin]
      exact pow_pos (pow_pos (by omega : 0 < k) t) n
    have : 0 < Fintype.card (Fin n × Fin n → Fin 3) := by
      simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
      positivity
    rw [Fintype.card_prod, Nat.cast_mul]
    positivity
  have hN_split : ((Fintype.card (ProdInterCfg n k t) : ℕ) : ℝ) =
      ((Fintype.card (Fin n → Fin t → Fin k) : ℕ) : ℝ) *
      ((Fintype.card ((Fin n → Fin t → Fin k) × (Fin n × Fin n → Fin 3)) : ℕ) : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul]
  have hsubR : (((Finset.univ : Finset (ProdInterCfg n k t)).filter
      (fun ω => ∃ X Y : Finset (Fin n),
        IsHoleFree (prodInterEdges ω) ε X Y ∧ m ≤ X.card ∧ m ≤ Y.card)).card : ℝ) ≤
      (B1L.card : ℝ) + (B1R.card : ℝ) := by exact_mod_cast hsub
  have hlt := mul_lt_mul_of_pos_right htup_prob hrest_pos
  rw [hB1L, hB1R] at hsubR
  rw [hN_split]
  linarith

/-- Second bad-event bound on the mask `η : Fin n × Fin n → Fin 3`: for `n ≥ 4`, `ε ∈ (0, 1 / 200]`,
and `m₀ = 4 * ⌈1944 * log n⌉`, strictly fewer than `(1 / 20) * |Ω_η|` masks contain a pair `(X, Y)`
with `m₀ ≤ min(|X|, |Y|) ≤ 4 / ε` avoiding a monochromatic-zero `ε`-hole. -/
private lemma prodInter_bad2_mask_bound {n : ℕ} {ε : ℝ}
    (hn : 4 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 200) :
    let m₀ : ℕ := 4 * Nat.ceil (1944 * Real.log (n : ℝ))
    (((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter
        (fun η => ∃ X Y : Finset (Fin n),
          m₀ ≤ min X.card Y.card ∧ (min X.card Y.card : ℝ) ≤ 4 / ε ∧
          ¬ ∃ A ⊆ X, ∃ B ⊆ Y, A.Nonempty ∧ B.Nonempty ∧
            ε * (X.card : ℝ) ≤ (A.card : ℝ) ∧ ε * (Y.card : ℝ) ≤ (B.card : ℝ) ∧
            ∀ i ∈ A, ∀ j ∈ B, η (i, j) = 0)).card : ℝ) <
      (1 / 20 : ℝ) * ((Fintype.card (Fin n × Fin n → Fin 3) : ℕ) : ℝ) := by
  set r : ℕ := Nat.ceil (1944 * Real.log (n : ℝ))
  set m₀ : ℕ := 4 * r
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hr_ge : 1944 * Real.log (n : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
  let pairBadL (X₀ Y : Finset (Fin n)) (η : Fin n × Fin n → Fin 3) : Prop :=
    ∀ A ⊆ X₀, A.card = 4 →
      (162 : ℝ) * (((Y.filter (fun j => ∀ i ∈ A, η (i, j) = 0)).card : ℝ)) < (Y.card : ℝ)
  let maskBadL (η : Fin n × Fin n → Fin 3) : Prop :=
    ∃ X₀ ∈ (Finset.univ : Finset (Fin n)).powersetCard m₀,
      ∃ s ∈ Finset.Icc m₀ n,
        ∃ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard s, pairBadL X₀ Y η
  have hsingleL : ∀ (X₀ : Finset (Fin n)), X₀.card = m₀ →
      ∀ (Y : Finset (Fin n)),
      (((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter (pairBadL X₀ Y)).card : ℝ) ≤
        ((Fintype.card (Fin n × Fin n → Fin 3) : ℕ) : ℝ) *
          Real.exp (-((r : ℝ) * (Y.card : ℝ) / 648)) := by
    intro X₀ hX₀ Y
    let eX : Fin m₀ ≃ X₀ := (Fintype.equivFinOfCardEq (by simp [hX₀])).symm
    let blk : Fin r → Fin 4 → Fin n := fun a q =>
      (eX ⟨4 * a.1 + q.1, by dsimp only [m₀]; omega⟩).1
    have hblk_mem : ∀ a q, blk a q ∈ X₀ := fun a q => (eX _).2
    have hblk_inj : Function.Injective (fun p : Fin r × Fin 4 => blk p.1 p.2) := by
      rintro ⟨a₁, q₁⟩ ⟨a₂, q₂⟩ heq
      have h1 : (⟨4 * a₁.1 + q₁.1, by dsimp only [m₀]; omega⟩ : Fin m₀) =
          ⟨4 * a₂.1 + q₂.1, by dsimp only [m₀]; omega⟩ :=
        eX.injective (Subtype.ext heq)
      have hval : 4 * a₁.1 + q₁.1 = 4 * a₂.1 + q₂.1 := congrArg Fin.val h1
      ext <;> dsimp <;> omega
    let blockSet : Fin r → Finset (Fin n) := fun a => Finset.univ.image (blk a)
    have hblock_sub : ∀ a, blockSet a ⊆ X₀ := fun a x hx => by
      rcases Finset.mem_image.mp hx with ⟨q, _, rfl⟩
      exact hblk_mem a q
    have hblock_card : ∀ a, (blockSet a).card = 4 := fun a => by
      rw [Finset.card_image_of_injective _ (fun q₁ q₂ h =>
        (Prod.mk.inj (@hblk_inj (a, q₁) (a, q₂) h)).2),
        Finset.card_univ, Fintype.card_fin]
    let emb : (Fin r × Y) × Fin 4 → Fin n × Fin n := fun p => (blk p.1.1 p.2, p.1.2.1)
    have hemb_inj : Function.Injective emb := by
      rintro ⟨⟨a₁, y₁⟩, q₁⟩ ⟨⟨a₂, y₂⟩, q₂⟩ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      have haq := Prod.mk.inj (@hblk_inj (a₁, q₁) (a₂, q₂) h1)
      have hy : y₁ = y₂ := Subtype.ext h2
      rcases haq with ⟨rfl, rfl⟩
      subst hy; rfl
    let used : Finset (Fin n × Fin n) := Finset.univ.image emb
    let rest : Finset (Fin n × Fin n) := Finset.univ \ used
    let proj : (Fin n × Fin n → Fin 3) → (Fin r × Y → Fin 4 → Fin 3) :=
      fun η p q => η (emb (p, q))
    have himp : ∀ η : Fin n × Fin n → Fin 3, pairBadL X₀ Y η →
        (162 : ℝ) *
          (((Finset.univ : Finset (Fin r × Y)).filter
            (fun p => ∀ q : Fin 4, proj η p q = 0)).card : ℝ) <
          (Fintype.card (Fin r × Y) : ℝ) := by
      intro η hbad
      have hcnt : ((Finset.univ : Finset (Fin r × Y)).filter
          (fun p => ∀ q : Fin 4, proj η p q = 0)).card =
          ∑ a : Fin r, (Y.filter (fun j => ∀ i ∈ blockSet a, η (i, j) = 0)).card := by
        rw [Finset.card_eq_sum_ones,
          ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_const, smul_eq_mul, mul_one]
        refine Finset.card_bij (fun p _ => p.2.1) ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp1, rfl⟩
          have h0 := (Finset.mem_filter.mp hp1).2
          refine Finset.mem_filter.mpr ⟨p.2.2, fun i hi => ?_⟩
          rcases Finset.mem_image.mp hi with ⟨q, _, rfl⟩
          exact h0 q
        · rintro ⟨a₁, y₁⟩ h₁ ⟨a₂, y₂⟩ h₂ (hy : y₁.1 = y₂.1)
          have ha1 := (Finset.mem_filter.mp h₁).2
          have ha2 := (Finset.mem_filter.mp h₂).2
          subst ha1 ha2
          exact Prod.ext rfl (Subtype.ext hy)
        · intro j hj
          rcases Finset.mem_filter.mp hj with ⟨hjY, h0⟩
          refine ⟨(a, ⟨j, hjY⟩), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun q => h0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))⟩,
            rfl⟩, rfl⟩
      rw [hcnt, Nat.cast_sum, Finset.mul_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_coe, Nat.cast_mul]
      have hlt : ∑ a : Fin r,
          (162 : ℝ) * ((Y.filter (fun j => ∀ i ∈ blockSet a, η (i, j) = 0)).card : ℝ) <
          ∑ _a : Fin r, (Y.card : ℝ) :=
        Finset.sum_lt_sum_of_nonempty
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          fun a _ => hbad (blockSet a) (hblock_sub a) (hblock_card a)
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hlt
    let LowB := (Finset.univ : Finset (Fin r × Y → Fin 4 → Fin 3)).filter
      fun ω => (162 : ℝ) *
        (((Finset.univ : Finset (Fin r × Y)).filter
          (fun p => ∀ q : Fin 4, ω p q = 0)).card : ℝ) <
        (Fintype.card (Fin r × Y) : ℝ)
    have hch := chernoff_block4_fin3 (ι := Fin r × Y)
    have hfiber : ((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter
        (fun η => proj η ∈ LowB)).card = LowB.card * Fintype.card (rest → Fin 3) := by
      rw [← Fintype.card_coe LowB, ← Fintype.card_prod, ← Finset.card_univ]
      refine Finset.card_bij
        (fun η hη => (⟨proj η, (Finset.mem_filter.mp hη).2⟩, fun z => η z.1))
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro η₁ _ η₂ _ heq
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        have h1' := congrArg Subtype.val h1
        funext z
        by_cases hz : z ∈ used
        · rcases Finset.mem_image.mp hz with ⟨⟨p, q⟩, _, rfl⟩
          exact congrFun (congrFun h1' p) q
        · exact congrFun h2 ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩⟩
      · rintro ⟨⟨ω, hω⟩, g⟩ _
        let pre (z : Fin n × Fin n) (hz : z ∈ used) : (Fin r × Y) × Fin 4 :=
          Classical.choose (Finset.mem_image.mp hz)
        have hpre : ∀ z (hz : z ∈ used), emb (pre z hz) = z :=
          fun z hz => (Classical.choose_spec (Finset.mem_image.mp hz)).2
        refine ⟨fun z => if hz : z ∈ used then ω (pre z hz).1 (pre z hz).2 else
          g ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩⟩, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hp : proj (fun z => if hz : z ∈ used then ω (pre z hz).1 (pre z hz).2 else
              g ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩⟩) = ω := by
            ext p q
            have hmem : emb (p, q) ∈ used := Finset.mem_image_of_mem emb (Finset.mem_univ _)
            have heq_pq : pre (emb (p, q)) hmem = (p, q) := hemb_inj (hpre _ hmem)
            dsimp only [proj]
            rw [dif_pos hmem, heq_pq]
          rwa [hp]
        · ext1
          · apply Subtype.ext; ext p q
            have hmem : emb (p, q) ∈ used := Finset.mem_image_of_mem emb (Finset.mem_univ _)
            have heq_pq : pre (emb (p, q)) hmem = (p, q) := hemb_inj (hpre _ hmem)
            dsimp only [proj]
            rw [dif_pos hmem, heq_pq]
          · ext ⟨z, hz⟩
            have hnz := (Finset.mem_sdiff.mp hz).2
            simp [hnz]
    have htot_card : Fintype.card (Fin n × Fin n → Fin 3) =
        Fintype.card (Fin r × Y → Fin 4 → Fin 3) * Fintype.card (rest → Fin 3) := by
      have huc : used.card = r * Y.card * 4 := by
        rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_prod,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_fin]
      have hrc : rest.card = n * n - used.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin]
      have hle : used.card ≤ n * n := by simpa using Finset.card_le_univ used
      simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hrc]
      rw [← pow_mul, show 4 * (r * Y.card) = used.card by rw [huc]; ring,
        ← pow_add, Nat.add_sub_cancel' hle]
    have hsub : ((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter (pairBadL X₀ Y)).card ≤
        ((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter (fun η => proj η ∈ LowB)).card :=
      Finset.card_le_card fun η hη => Finset.mem_filter.mpr
        ⟨Finset.mem_univ η, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, himp η (Finset.mem_filter.mp hη).2⟩⟩
    have hcard_ry : (Fintype.card (Fin r × Y) : ℝ) = (r : ℝ) * (Y.card : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul]
    calc (((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter (pairBadL X₀ Y)).card : ℝ)
        ≤ (LowB.card : ℝ) * ((Fintype.card (rest → Fin 3) : ℕ) : ℝ) := by
          exact_mod_cast hfiber ▸ hsub
      _ ≤ ((Fintype.card (Fin r × Y → Fin 4 → Fin 3) : ℕ) : ℝ) *
            Real.exp (-((Fintype.card (Fin r × Y) : ℝ) / 648)) *
            ((Fintype.card (rest → Fin 3) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hch (Nat.cast_nonneg _)
      _ = ((Fintype.card (Fin n × Fin n → Fin 3) : ℕ) : ℝ) *
            Real.exp (-((r : ℝ) * (Y.card : ℝ) / 648)) := by
          rw [hcard_ry, htot_card, Nat.cast_mul]; ring
  have hmaskL_prob :
      (((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter maskBadL).card : ℝ) <
      (1 / 40 : ℝ) * ((Fintype.card (Fin n × Fin n → Fin 3) : ℕ) : ℝ) := by
    have hMpos : (0 : ℝ) < ((Fintype.card (Fin n × Fin n → Fin 3) : ℕ) : ℝ) := by
      simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]; positivity
    by_cases hm0n : m₀ ≤ n
    · have hsub : (Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter maskBadL ⊆
          ((Finset.univ : Finset (Fin n)).powersetCard m₀).biUnion fun X₀ =>
            (Finset.Icc m₀ n).biUnion fun s =>
              ((Finset.univ : Finset (Fin n)).powersetCard s).biUnion fun Y =>
                Finset.univ.filter (pairBadL X₀ Y) := by
        intro η hη
        rcases (Finset.mem_filter.mp hη).2 with ⟨X₀, hX₀, s, hs, Y, hY, hbad⟩
        exact Finset.mem_biUnion.mpr ⟨X₀, hX₀, Finset.mem_biUnion.mpr ⟨s, hs,
          Finset.mem_biUnion.mpr ⟨Y, hY, Finset.mem_filter.mpr ⟨Finset.mem_univ η, hbad⟩⟩⟩⟩
      have hub : (((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter maskBadL).card : ℝ) ≤
          ∑ s ∈ Finset.Icc m₀ n,
            (n.choose m₀ : ℝ) * (n.choose s : ℝ) *
              (((Fintype.card (Fin n × Fin n → Fin 3) : ℕ) : ℝ) *
                Real.exp (-((r : ℝ) * (s : ℝ) / 648))) := by
        have h1 : (((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter maskBadL).card : ℝ) ≤
            ∑ X₀ ∈ (Finset.univ : Finset (Fin n)).powersetCard m₀,
              ∑ s ∈ Finset.Icc m₀ n,
                ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
                  (((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter
                    (pairBadL X₀ Y)).card : ℝ) := by
          refine le_trans (Nat.cast_le.mpr (le_trans (Finset.card_le_card hsub)
            Finset.card_biUnion_le)) ?_
          rw [Nat.cast_sum]
          refine Finset.sum_le_sum fun X₀ _ =>
            le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
          rw [Nat.cast_sum]
          exact Finset.sum_le_sum fun s _ =>
            le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) (by rw [Nat.cast_sum])
        refine le_trans h1 ?_
        calc ∑ X₀ ∈ (Finset.univ : Finset (Fin n)).powersetCard m₀,
              ∑ s ∈ Finset.Icc m₀ n,
                ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
                  (((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter
                    (pairBadL X₀ Y)).card : ℝ)
            ≤ ∑ _X₀ ∈ (Finset.univ : Finset (Fin n)).powersetCard m₀,
                ∑ s ∈ Finset.Icc m₀ n,
                  ∑ _Y ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
                    ((Fintype.card (Fin n × Fin n → Fin 3) : ℕ) : ℝ) *
                      Real.exp (-((r : ℝ) * (s : ℝ) / 648)) :=
              Finset.sum_le_sum fun X₀ hX₀ => Finset.sum_le_sum fun s _ =>
                Finset.sum_le_sum fun Y hY => by
                  simpa only [(Finset.mem_powersetCard.mp hY).2] using
                    hsingleL X₀ (Finset.mem_powersetCard.mp hX₀).2 Y
          _ = ∑ s ∈ Finset.Icc m₀ n, (n.choose m₀ : ℝ) * (n.choose s : ℝ) *
                (((Fintype.card (Fin n × Fin n → Fin 3) : ℕ) : ℝ) *
                  Real.exp (-((r : ℝ) * (s : ℝ) / 648))) := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_assoc]
      have hterm : ∀ s ∈ Finset.Icc m₀ n,
          (n.choose m₀ : ℝ) * (n.choose s : ℝ) * Real.exp (-((r : ℝ) * (s : ℝ) / 648)) ≤
            ((n : ℝ) ^ m₀)⁻¹ := by
        intro s hs
        have hsm0 : m₀ ≤ s := (Finset.mem_Icc.mp hs).1
        have h1 : (n.choose m₀ : ℝ) * (n.choose s : ℝ) ≤
            Real.exp (((m₀ : ℝ) + (s : ℝ)) * Real.log (n : ℝ)) := by
          calc (n.choose m₀ : ℝ) * (n.choose s : ℝ)
              ≤ (n : ℝ) ^ m₀ * (n : ℝ) ^ s :=
                mul_le_mul (choose_le_pow n m₀) (choose_le_pow n s)
                  (Nat.cast_nonneg _) (by positivity)
            _ = (n : ℝ) ^ (m₀ + s) := (pow_add _ _ _).symm
            _ = Real.exp (((m₀ : ℝ) + (s : ℝ)) * Real.log (n : ℝ)) := by
                rw [← Real.exp_log (pow_pos hn_pos (m₀ + s)), Real.log_pow, Nat.cast_add]
        have hexp_le : ((m₀ : ℝ) + (s : ℝ)) * Real.log (n : ℝ) - (r : ℝ) * (s : ℝ) / 648 ≤
            -(m₀ : ℝ) * Real.log (n : ℝ) := by
          have hsm0R : (m₀ : ℝ) ≤ (s : ℝ) := by exact_mod_cast hsm0
          have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
          have h3 : 3 * Real.log (n : ℝ) ≤ (r : ℝ) / 648 := by linarith
          have : (r : ℝ) / 648 * (s : ℝ) ≥ 3 * Real.log (n : ℝ) * (s : ℝ) :=
            mul_le_mul_of_nonneg_right h3 hs_nn
          nlinarith
        calc (n.choose m₀ : ℝ) * (n.choose s : ℝ) * Real.exp (-((r : ℝ) * (s : ℝ) / 648))
            ≤ Real.exp (((m₀ : ℝ) + (s : ℝ)) * Real.log (n : ℝ)) *
                Real.exp (-((r : ℝ) * (s : ℝ) / 648)) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
          _ = Real.exp
                (((m₀ : ℝ) + (s : ℝ)) * Real.log (n : ℝ) - (r : ℝ) * (s : ℝ) / 648) := by
              rw [← Real.exp_add, sub_eq_add_neg]
          _ ≤ Real.exp (-(m₀ : ℝ) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hexp_le
          _ = ((n : ℝ) ^ m₀)⁻¹ := by
              rw [neg_mul, Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hn_pos m₀)]
      have hsmall : ((Finset.Icc m₀ n).card : ℝ) * ((n : ℝ) ^ m₀)⁻¹ < 1 / 40 := by
        have hcard_le : ((Finset.Icc m₀ n).card : ℝ) ≤ (n : ℝ) := by
          have : (Finset.Icc m₀ n).card ≤ n := by rw [Nat.card_Icc]; omega
          exact_mod_cast this
        have hm0_ge : 4 ≤ m₀ := by omega
        have hpow_ge : 40 * (n : ℝ) < (n : ℝ) ^ m₀ := by
          have h4 : (n : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) ^ m₀ :=
            pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) hm0_ge
          have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith [sq_nonneg ((n : ℝ) - 4)]
        rw [← div_eq_mul_inv, div_lt_iff₀ (pow_pos hn_pos m₀)]
        linarith
      calc (((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter maskBadL).card : ℝ)
          ≤ (∑ _s ∈ Finset.Icc m₀ n, ((n : ℝ) ^ m₀)⁻¹) *
              ((Fintype.card (Fin n × Fin n → Fin 3) : ℕ) : ℝ) := by
            rw [Finset.sum_mul]
            refine le_trans hub (Finset.sum_le_sum fun s hs => ?_)
            have h := mul_le_mul_of_nonneg_right (hterm s hs) hMpos.le
            linarith [show (n.choose m₀ : ℝ) * (n.choose s : ℝ) *
              (((Fintype.card (Fin n × Fin n → Fin 3) : ℕ) : ℝ) *
                Real.exp (-((r : ℝ) * (s : ℝ) / 648))) =
              (n.choose m₀ : ℝ) * (n.choose s : ℝ) * Real.exp (-((r : ℝ) * (s : ℝ) / 648)) *
                ((Fintype.card (Fin n × Fin n → Fin 3) : ℕ) : ℝ) by ring]
        _ = ((Finset.Icc m₀ n).card : ℝ) * ((n : ℝ) ^ m₀)⁻¹ *
              ((Fintype.card (Fin n × Fin n → Fin 3) : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ < (1 / 40 : ℝ) * ((Fintype.card (Fin n × Fin n → Fin 3) : ℕ) : ℝ) :=
            mul_lt_mul_of_pos_right hsmall hMpos
    · have hempty : (Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter maskBadL = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun _ _ ⟨X₀, hX₀, _⟩ => ?_
        have hle : X₀.card ≤ n := by simpa using Finset.card_le_univ X₀
        have := (Finset.mem_powersetCard.mp hX₀).2
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  let tr : (Fin n × Fin n → Fin 3) → (Fin n × Fin n → Fin 3) := fun η p => η p.swap
  have hmaskR_card : ((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter
      (fun η => maskBadL (tr η))).card =
      ((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter maskBadL).card := by
    refine Finset.card_bij (fun η _ => tr η) ?_ ?_ ?_
    · intro η hη; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hη).2⟩
    · intro η₁ _ η₂ _ heq
      funext ⟨i, j⟩
      exact congrFun heq (j, i)
    · intro η hη
      refine ⟨tr η, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have : tr (tr η) = η := funext fun ⟨_, _⟩ => rfl
        rw [this]; exact (Finset.mem_filter.mp hη).2
      · ext ⟨_, _⟩; rfl
  have hcover : ∀ η : Fin n × Fin n → Fin 3,
      (∃ X Y : Finset (Fin n),
        m₀ ≤ min X.card Y.card ∧ (min X.card Y.card : ℝ) ≤ 4 / ε ∧
        ¬ ∃ A ⊆ X, ∃ B ⊆ Y, A.Nonempty ∧ B.Nonempty ∧
          ε * (X.card : ℝ) ≤ (A.card : ℝ) ∧ ε * (Y.card : ℝ) ≤ (B.card : ℝ) ∧
          ∀ i ∈ A, ∀ j ∈ B, η (i, j) = 0) →
      maskBadL η ∨ maskBadL (tr η) := by
    intro η ⟨X, Y, hm0_le, hle_4, hno⟩
    have hside : ∀ (η' : Fin n × Fin n → Fin 3) (U V : Finset (Fin n)),
        m₀ ≤ U.card → U.card ≤ V.card → (U.card : ℝ) ≤ 4 / ε →
        (¬ ∃ A ⊆ U, ∃ B ⊆ V, A.Nonempty ∧ B.Nonempty ∧
          ε * (U.card : ℝ) ≤ (A.card : ℝ) ∧ ε * (V.card : ℝ) ≤ (B.card : ℝ) ∧
          ∀ i ∈ A, ∀ j ∈ B, η' (i, j) = 0) → maskBadL η' := by
      intro η' U V hm0U hUV hU4 hno'
      rcases Finset.exists_subset_card_eq hm0U with ⟨X₀, hX₀U, hX₀c⟩
      have hVn : V.card ≤ n := by simpa using Finset.card_le_univ V
      refine ⟨X₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X₀, hX₀c⟩,
        V.card, Finset.mem_Icc.mpr ⟨le_trans hm0U hUV, hVn⟩,
        V, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ V, rfl⟩, ?_⟩
      intro A hAX₀ hAc
      by_contra hge
      set B := V.filter fun j => ∀ i ∈ A, η' (i, j) = 0
      have hBc : ε * (V.card : ℝ) ≤ (B.card : ℝ) := by
        have h162 : (V.card : ℝ) / 162 ≤ (B.card : ℝ) := by linarith
        have hε162 : ε ≤ 1 / 162 := by linarith
        exact le_trans (by
          have := mul_le_mul_of_nonneg_right hε162 (Nat.cast_nonneg V.card)
          linarith) h162
      have hAc_ge : ε * (U.card : ℝ) ≤ (A.card : ℝ) := by
        rw [hAc, Nat.cast_ofNat]
        have := mul_le_mul_of_nonneg_left hU4 hε0.le
        have hsimp : ε * (4 / ε) = 4 := by field_simp
        linarith
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hVpos : 0 < V.card := by omega
      have hBne : B.Nonempty := Finset.card_pos.mp (by
        have : (0 : ℝ) < (B.card : ℝ) :=
          lt_of_lt_of_le (mul_pos hε0 (Nat.cast_pos.mpr hVpos)) hBc
        exact_mod_cast this)
      exact hno' ⟨A, le_trans hAX₀ hX₀U, B, Finset.filter_subset _ V, hAne, hBne, hAc_ge, hBc,
        fun i hi j hj => (Finset.mem_filter.mp hj).2 i hi⟩
    rcases le_total X.card Y.card with hXY | hYX
    · have hme : min X.card Y.card = X.card := min_eq_left hXY
      rw [hme] at hm0_le
      have hle_4' : (X.card : ℝ) ≤ 4 / ε := by
        rwa [min_eq_left (Nat.cast_le.mpr hXY)] at hle_4
      exact Or.inl (hside η X Y hm0_le hXY hle_4' hno)
    · have hme : min X.card Y.card = Y.card := min_eq_right hYX
      rw [hme] at hm0_le
      have hle_4' : (Y.card : ℝ) ≤ 4 / ε := by
        rwa [min_eq_right (Nat.cast_le.mpr hYX)] at hle_4
      refine Or.inr (hside (tr η) Y X hm0_le hYX hle_4' ?_)
      rintro ⟨B, hBY, A, hAX, hBne, hAne, hBc, hAc, h0⟩
      exact hno ⟨A, hAX, B, hBY, hAne, hBne, hAc, hBc, fun i hi j hj => h0 j hj i hi⟩
  have hunion : ((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter
      (fun η => ∃ X Y : Finset (Fin n),
        m₀ ≤ min X.card Y.card ∧ (min X.card Y.card : ℝ) ≤ 4 / ε ∧
        ¬ ∃ A ⊆ X, ∃ B ⊆ Y, A.Nonempty ∧ B.Nonempty ∧
          ε * (X.card : ℝ) ≤ (A.card : ℝ) ∧ ε * (Y.card : ℝ) ≤ (B.card : ℝ) ∧
          ∀ i ∈ A, ∀ j ∈ B, η (i, j) = 0)).card ≤
      ((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter maskBadL).card +
      ((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter (fun η => maskBadL (tr η))).card :=
    le_trans (Finset.card_le_card fun η hη => by
      rcases hcover η (Finset.mem_filter.mp hη).2 with hL | hR
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ η, hL⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ η, hR⟩))
      (Finset.card_union_le _ _)
  rw [hmaskR_card] at hunion
  have hunionR : (((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter
      (fun η => ∃ X Y : Finset (Fin n),
        m₀ ≤ min X.card Y.card ∧ (min X.card Y.card : ℝ) ≤ 4 / ε ∧
        ¬ ∃ A ⊆ X, ∃ B ⊆ Y, A.Nonempty ∧ B.Nonempty ∧
          ε * (X.card : ℝ) ≤ (A.card : ℝ) ∧ ε * (Y.card : ℝ) ≤ (B.card : ℝ) ∧
          ∀ i ∈ A, ∀ j ∈ B, η (i, j) = 0)).card : ℝ) ≤
      2 * (((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter maskBadL).card : ℝ) := by
    have : (((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter
        (fun η => ∃ X Y : Finset (Fin n),
          m₀ ≤ min X.card Y.card ∧ (min X.card Y.card : ℝ) ≤ 4 / ε ∧
          ¬ ∃ A ⊆ X, ∃ B ⊆ Y, A.Nonempty ∧ B.Nonempty ∧
            ε * (X.card : ℝ) ≤ (A.card : ℝ) ∧ ε * (Y.card : ℝ) ≤ (B.card : ℝ) ∧
            ∀ i ∈ A, ∀ j ∈ B, η (i, j) = 0)).card : ℝ) ≤
        (((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter maskBadL).card : ℝ) +
        (((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter maskBadL).card : ℝ) := by
      exact_mod_cast hunion
    linarith
  linarith

/-- **Universal Sharp Obstruction for Hole-Free and Dense Regular Pairs**: for every `n ≥ 4` and
every `ε ∈ (0, 1 / 2)`, there exists an `(n, n)`-bipartite graph `E` of edge density at least
`1 / 2` in which every `ε`-hole-free pair `(X, Y)` --- and consequently every `(ε, σ)`-dense pair
(`σ > 0`) and every `ε`-regular pair with `d(X, Y) ≥ ε` --- satisfies
`min(|X|, |Y|) ≤ max(⌊6 * n * 2 ^ (-1 / (2500 * ε))⌋, ⌈5620 * log₂ n⌉)`. -/
theorem exists_dense_no_large_holeFree (n : ℕ) (hn : 4 ≤ n) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ E : Finset (Fin n × Fin n),
      (1 / 2 : ℝ) ≤ graphDensity E ∧
      (∀ X Y : Finset (Fin n), IsHoleFree E ε X Y →
        min X.card Y.card ≤
          max (Nat.floor (6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε))))
            (Nat.ceil (5620 * Real.logb 2 (n : ℝ)))) ∧
      (∀ X Y : Finset (Fin n), ∀ σ : ℝ, 0 < σ → IsEpsSigmaDense E ε σ X Y →
        min X.card Y.card ≤
          max (Nat.floor (6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε))))
            (Nat.ceil (5620 * Real.logb 2 (n : ℝ)))) ∧
      (∀ X Y : Finset (Fin n), IsEpsRegular E ε X Y → ε ≤ edgeDensity E X Y →
        min X.card Y.card ≤
          max (Nat.floor (6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε))))
            (Nat.ceil (5620 * Real.logb 2 (n : ℝ)))) := by
  set M_ub : ℕ := max (Nat.floor (6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε))))
    (Nat.ceil (5620 * Real.logb 2 (n : ℝ)))
  suffices hmain : ∃ E : Finset (Fin n × Fin n), (1 / 2 : ℝ) ≤ graphDensity E ∧
      ∀ X Y : Finset (Fin n), IsHoleFree E ε X Y → min X.card Y.card ≤ M_ub by
    rcases hmain with ⟨E, hdE, hhf⟩
    exact ⟨E, hdE, hhf,
      fun X Y σ hσ h => hhf X Y (isHoleFree_of_isEpsSigmaDense h hσ),
      fun X Y h hd => hhf X Y (isHoleFree_of_isEpsRegular h hd)⟩
  by_cases hε200 : ε ≤ 1 / 200
  · set k : ℕ := Nat.floor (1 / (16 * ε))
    set t : ℕ := k / 6
    classical
    have hk1 : 1 ≤ k := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ (show (0 : ℝ) < 16 * ε by positivity)]
      norm_num; linarith
    set m₁ : ℕ := max (Nat.floor (6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε))))
      (Nat.floor (4 / ε)) + 1
    set m₀ : ℕ := 4 * Nat.ceil (1944 * Real.log (n : ℝ))
    have hm₁_exp : 6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε)) < (m₁ : ℝ) := by
      have h1 : 6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε)) <
          ((Nat.floor (6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε))) + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
      have h2 : Nat.floor (6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε))) + 1 ≤ m₁ :=
        Nat.add_le_add_right (le_max_left _ _) 1
      exact lt_of_lt_of_le h1 (by exact_mod_cast h2)
    have hm₁_mid : 4 / ε < (m₁ : ℝ) := by
      have h1 : 4 / ε < ((Nat.floor (4 / ε) + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
      have h2 : Nat.floor (4 / ε) + 1 ≤ m₁ := Nat.add_le_add_right (le_max_right _ _) 1
      exact lt_of_lt_of_le h1 (by exact_mod_cast h2)
    set N : ℝ := ((Fintype.card (ProdInterCfg n k t) : ℕ) : ℝ)
    have hN_pos : 0 < N := by
      dsimp only [N, ProdInterCfg]
      have : 0 < k ^ (n * t) := pow_pos hk1 _
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      positivity
    let Ev0 := (Finset.univ : Finset (ProdInterCfg n k t)).filter
      fun ω => graphDensity (prodInterEdges ω) < 1 / 2
    let Ev1 := (Finset.univ : Finset (ProdInterCfg n k t)).filter
      fun ω => ∃ X Y : Finset (Fin n),
        IsHoleFree (prodInterEdges ω) ε X Y ∧ m₁ ≤ X.card ∧ m₁ ≤ Y.card
    let maskPred (η : Fin n × Fin n → Fin 3) : Prop :=
      ∃ X Y : Finset (Fin n),
        m₀ ≤ min X.card Y.card ∧ (min X.card Y.card : ℝ) ≤ 4 / ε ∧
        ¬ ∃ A ⊆ X, ∃ B ⊆ Y, A.Nonempty ∧ B.Nonempty ∧
          ε * (X.card : ℝ) ≤ (A.card : ℝ) ∧ ε * (Y.card : ℝ) ≤ (B.card : ℝ) ∧
          ∀ i ∈ A, ∀ j ∈ B, η (i, j) = 0
    let Ev2 := (Finset.univ : Finset (ProdInterCfg n k t)).filter (fun ω => maskPred ω.2.2)
    have h0 : (Ev0.card : ℝ) ≤ (8 / 9 : ℝ) * N :=
      prodInter_low_density_bound (by omega) hk1 (Nat.mul_div_le k 6)
    have h1 : (Ev1.card : ℝ) < (1 / 20 : ℝ) * N :=
      prodInter_bad1_bound (by omega) hε0 hε200 rfl rfl hm₁_exp hm₁_mid
    have h2 : (Ev2.card : ℝ) < (1 / 20 : ℝ) * N := by
      have hm := prodInter_bad2_mask_bound hn hε0 hε200
      have hprod_card : (Ev2.card : ℝ) =
          ((Fintype.card ((Fin n → Fin t → Fin k) × (Fin n → Fin t → Fin k)) : ℕ) : ℝ) *
          (((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter maskPred).card : ℝ) := by
        have hbij : Ev2.card =
            (Finset.univ : Finset ((Fin n → Fin t → Fin k) × (Fin n → Fin t → Fin k))).card *
            ((Finset.univ : Finset (Fin n × Fin n → Fin 3)).filter maskPred).card := by
          rw [← Finset.card_product]
          refine (Finset.card_bij (fun p _ => (p.1.1, p.1.2, p.2)) ?_ ?_ ?_).symm
          · intro p hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2⟩
          · rintro ⟨⟨u₁, v₁⟩, η₁⟩ _ ⟨⟨u₂, v₂⟩, η₂⟩ _ h
            rcases Prod.mk.inj h with ⟨rfl, h'⟩
            rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; rfl
          · rintro ⟨u, v, η⟩ hω
            exact ⟨((u, v), η), Finset.mem_product.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ η, (Finset.mem_filter.mp hω).2⟩⟩, rfl⟩
        simp only [Finset.card_univ] at hbij
        exact_mod_cast hbij
      have huv_pos : (0 : ℝ) <
          ((Fintype.card ((Fin n → Fin t → Fin k) × (Fin n → Fin t → Fin k)) : ℕ) : ℝ) := by
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        have hkpos : 0 < k := by omega
        have := pow_pos (pow_pos hkpos t) n
        positivity
      have hN_eq : N =
          ((Fintype.card ((Fin n → Fin t → Fin k) × (Fin n → Fin t → Fin k)) : ℕ) : ℝ) *
          ((Fintype.card (Fin n × Fin n → Fin 3) : ℕ) : ℝ) := by
        dsimp only [N, ProdInterCfg]
        simp [mul_assoc]
      have hlt := mul_lt_mul_of_pos_left hm huv_pos
      rw [hprod_card, hN_eq]
      linarith
    have hexists : ∃ ω : ProdInterCfg n k t, ω ∉ Ev0 ∪ Ev1 ∪ Ev2 := by
      have hlt : ((Ev0 ∪ Ev1 ∪ Ev2).card : ℝ) <
          ((Finset.univ : Finset (ProdInterCfg n k t)).card : ℝ) := by
        have hcu : ((Ev0 ∪ Ev1 ∪ Ev2).card : ℝ) ≤
            (Ev0.card : ℝ) + (Ev1.card : ℝ) + (Ev2.card : ℝ) := by
          have : (Ev0 ∪ Ev1 ∪ Ev2).card ≤ Ev0.card + Ev1.card + Ev2.card :=
            le_trans (Finset.card_union_le _ _)
              (Nat.add_le_add_right (Finset.card_union_le _ _) _)
          exact_mod_cast this
        rw [Finset.card_univ]
        linarith
      have hne : ((Finset.univ : Finset (ProdInterCfg n k t)) \ (Ev0 ∪ Ev1 ∪ Ev2)).Nonempty := by
        refine Finset.card_pos.mp ?_
        have hltN : (Ev0 ∪ Ev1 ∪ Ev2).card < (Finset.univ : Finset (ProdInterCfg n k t)).card := by
          exact_mod_cast hlt
        have := Finset.card_sdiff_of_subset (Finset.subset_univ (Ev0 ∪ Ev1 ∪ Ev2))
        omega
      rcases hne with ⟨ω, hω⟩
      exact ⟨ω, (Finset.mem_sdiff.mp hω).2⟩
    rcases hexists with ⟨ω, hω⟩
    have hω0 : (1 / 2 : ℝ) ≤ graphDensity (prodInterEdges ω) := by
      by_contra hlt
      exact hω (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, lt_of_not_ge hlt⟩)))
    have hω1 : ¬ (∃ X Y : Finset (Fin n),
        IsHoleFree (prodInterEdges ω) ε X Y ∧ m₁ ≤ X.card ∧ m₁ ≤ Y.card) :=
      fun h => hω (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, h⟩)))
    have hω2 : ¬ maskPred ω.2.2 :=
      fun h => hω (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, h⟩))
    have hm0_le : m₀ - 1 ≤ Nat.ceil (5620 * Real.logb 2 (n : ℝ)) := by
      have hlogb_ge : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
          _ ≤ Real.logb 2 (n : ℝ) :=
              Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
      have hlog2 : Real.log 2 ≤ 0.6932 := by
        have h1 : Real.log 2 = -Real.log (1 / 2) := by rw [one_div, Real.log_inv, neg_neg]
        exact le_trans log_two_lt.le (by norm_num)
      have hlog_eq : Real.log (n : ℝ) = Real.logb 2 (n : ℝ) * Real.log 2 := by
        rw [Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
      have hceil_le : (Nat.ceil (1944 * Real.log (n : ℝ)) : ℝ) <
          1944 * Real.log (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hm0R : ((m₀ - 1 : ℕ) : ℝ) ≤ 5620 * Real.logb 2 (n : ℝ) := by
        have hm0_pos : 1 ≤ m₀ := by
          have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          have : 1 ≤ Nat.ceil (1944 * Real.log (n : ℝ)) :=
            Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
          omega
        rw [Nat.cast_sub hm0_pos, Nat.cast_one,
          show (m₀ : ℝ) = 4 * (Nat.ceil (1944 * Real.log (n : ℝ)) : ℝ)
            by dsimp only [m₀]; push_cast; rfl]
        have hprod : Real.logb 2 (n : ℝ) * Real.log 2 ≤ Real.logb 2 (n : ℝ) * 0.6932 :=
          mul_le_mul_of_nonneg_left hlog2 (by linarith)
        rw [hlog_eq] at hceil_le ⊢
        linarith
      exact_mod_cast le_trans hm0R (Nat.le_ceil _)
    refine ⟨prodInterEdges ω, hω0, fun X Y hXY => ?_⟩
    have hlt_m1 : min X.card Y.card < m₁ := by
      by_contra hge
      have hm1_le := not_lt.mp hge
      exact hω1 ⟨X, Y, hXY, le_trans hm1_le (min_le_left _ _),
        le_trans hm1_le (min_le_right _ _)⟩
    have hle_max : min X.card Y.card ≤
        max (Nat.floor (6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε))))
          (Nat.floor (4 / ε)) := by omega
    rcases le_or_gt (min X.card Y.card)
        (Nat.floor (6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε)))) with hcase | hcase
    · exact le_trans hcase (le_max_left _ _)
    · have hle4N : min X.card Y.card ≤ Nat.floor (4 / ε) := by
        rcases max_choice (Nat.floor (6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε))))
          (Nat.floor (4 / ε)) with he | he <;> omega
      have hle4R : (min X.card Y.card : ℝ) ≤ 4 / ε :=
        le_trans (by exact_mod_cast hle4N) (Nat.floor_le (by positivity))
      have hlt_m0 : min X.card Y.card < m₀ := by
        by_contra hge0
        refine hω2 ⟨X, Y, not_lt.mp hge0, hle4R, ?_⟩
        rintro ⟨A, hAX, B, hBY, hA, hB, hAc, hBc, h0⟩
        refine hXY.2.2 ⟨A, hAX, B, hBY, hA, hB, hAc, hBc, ?_⟩
        rw [edgeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨i, j⟩ hij hpE
        rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
        exact (Finset.mem_filter.mp hpE).2.2 (h0 i hi j hj)
      exact le_trans (le_trans (by omega : min X.card Y.card ≤ m₀ - 1) hm0_le) (le_max_right _ _)
  · have hε_gt : 1 / 200 < ε := lt_of_not_ge hε200
    have hn_le : n ≤ Nat.floor (6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε))) := by
      refine Nat.le_floor ?_
      have hexp : -(1 : ℝ) / 12 ≤ -(1 : ℝ) / (2500 * ε) := by
        have h1 : 1 / (2500 * ε) ≤ 1 / 12 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have : -(1 : ℝ) / (2500 * ε) = -(1 / (2500 * ε)) := neg_div _ _
        linarith
      have hpow : (1 : ℝ) / 2 ≤ (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε)) := by
        calc (1 : ℝ) / 2 = (2 : ℝ) ^ (-(1 : ℝ)) := by norm_num
          _ ≤ (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    refine ⟨Finset.univ, ?_, fun X Y _ => ?_⟩
    · rw [graphDensity_eq, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
        div_self (by positivity)]
      norm_num
    · have hXn : X.card ≤ n := by simpa using Finset.card_le_univ X
      exact le_trans (min_le_left _ _) (le_trans hXn (le_trans hn_le (le_max_left _ _)))

/-! ### Section 4: Matching lower bounds, two-regime phase transition, and critical exponent -/

/-- Piecewise-zero falling factorial `ffact m x = ∏ r ∈ range m, (x - r)` for `x ≥ m - 1` and `0`
otherwise, convex on `[0, ∞)` and agreeing with `m! * C(a, m)` on all `a : ℕ`. -/
private noncomputable def ffact (m : ℕ) (x : ℝ) : ℝ :=
  if ((m : ℝ) - 1) ≤ x then ∏ r ∈ Finset.range m, (x - (r : ℝ)) else 0

private lemma ffact_nat (m a : ℕ) (hm : 1 ≤ m) :
    ffact m (a : ℝ) = (m.factorial : ℝ) * (a.choose m : ℝ) := by
  dsimp only [ffact]
  by_cases ham : m - 1 ≤ a
  · have hle : (m : ℝ) - 1 ≤ (a : ℝ) := by
      have : ((m - 1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast ham
      rw [Nat.cast_sub hm, Nat.cast_one] at this
      exact this
    rw [if_pos hle]
    have hdesc : (m.factorial : ℝ) * (a.choose m : ℝ) = ((a.descFactorial m : ℕ) : ℝ) := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose a m).symm
    rw [hdesc]
    by_cases hma : m ≤ a
    · have : ∀ k : ℕ, k ≤ a →
          ∏ r ∈ Finset.range k, ((a : ℝ) - (r : ℝ)) = ((a.descFactorial k : ℕ) : ℝ) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ j ih =>
          intro hja
          rw [Finset.prod_range_succ, ih (by omega), Nat.descFactorial_succ, Nat.cast_mul,
            Nat.cast_sub (by omega), mul_comm]
      exact this m hma
    · have haeq : a = m - 1 := by omega
      rw [Nat.descFactorial_of_lt (by omega), Nat.cast_zero]
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : a < m)) ?_
      ring
  · have hlt : ¬ ((m : ℝ) - 1 ≤ (a : ℝ)) := by
      intro hle
      have : ((m - 1 : ℕ) : ℝ) ≤ (a : ℝ) := by
        rw [Nat.cast_sub hm, Nat.cast_one]; exact hle
      exact ham (by exact_mod_cast this)
    rw [if_neg hlt, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

/-- Discrete Jensen inequality for `ffact m` (`m ≥ 1`): for any finite family `g : ι → ℝ`,
`ffact m (avg g) ≤ avg (ffact m ∘ g)`. -/
private lemma ffact_jensen {m : ℕ} (hm : 1 ≤ m) {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (g : ι → ℝ) :
    (S.card : ℝ) * ffact m ((∑ i ∈ S, g i) / (S.card : ℝ)) ≤ ∑ i ∈ S, ffact m (g i) := by
  have hSc : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hnonneg : ∀ x : ℝ, 0 ≤ ffact m x := by
    intro x; dsimp only [ffact]
    by_cases hx : (m : ℝ) - 1 ≤ x
    · rw [if_pos hx]
      refine Finset.prod_nonneg fun r hr => ?_
      have : (r : ℝ) ≤ (m : ℝ) - 1 := by
        have hrm : r + 1 ≤ m := Finset.mem_range.mp hr
        have hR : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hrm
        linarith
      linarith
    · rw [if_neg hx]
  set μ : ℝ := (∑ i ∈ S, g i) / (S.card : ℝ)
  by_cases hμ : (m : ℝ) - 1 < μ
  · -- Supporting tangent line to `P(x) = ∏_{r < m} (x - r)` at `μ > m - 1`
    let P (x : ℝ) : ℝ := ∏ r ∈ Finset.range m, (x - (r : ℝ))
    have hPμ_pos : 0 < P μ := Finset.prod_pos fun r hr => by
      have hrm : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hr
      linarith
    let slope : ℝ := P μ * ∑ r ∈ Finset.range m, (μ - (r : ℝ))⁻¹
    let P' (x : ℝ) : ℝ :=
      ∑ r ∈ Finset.range m, ∏ s ∈ (Finset.range m).erase r, (x - (s : ℝ))
    have hP_deriv : ∀ x : ℝ, HasDerivAt P (P' x) x := fun x => by
      have hd := HasDerivAt.finsetProd (u := Finset.range m) (f := fun r y => y - (r : ℝ))
        (f' := fun _ => (1 : ℝ)) (x := x) fun r _ => by
          simpa using (hasDerivAt_id x).sub_const (r : ℝ)
      have hfn : (∏ i ∈ Finset.range m, fun y : ℝ => y - (i : ℝ)) = P := by
        funext y; simp [P]
      rw [hfn] at hd
      simpa only [P', smul_eq_mul, mul_one] using hd
    have hP'_mono : ∀ a b : ℝ, (m : ℝ) - 1 ≤ a → a ≤ b → P' a ≤ P' b := by
      intro a b ha hab
      refine Finset.sum_le_sum fun r _ => by
        gcongr with s hs; intro s hs
        have hsm : (s : ℝ) + 1 ≤ (m : ℝ) := by
          exact_mod_cast Finset.mem_range.mp (Finset.mem_of_mem_erase hs)
        linarith
    have hP'_eq : P' μ = slope := by
      dsimp only [P', slope, P]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_pos : 0 < μ - (r : ℝ) := by
        have hrm : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hr
        linarith
      rw [← Finset.mul_prod_erase (Finset.range m) (fun s => μ - (s : ℝ)) hr,
        mul_comm (μ - (r : ℝ)), mul_assoc, mul_inv_cancel₀ hr_pos.ne', mul_one]
    have hsupp : ∀ x : ℝ, (m : ℝ) - 1 ≤ x → P μ + slope * (x - μ) ≤ P x := by
      intro x hx
      rw [← hP'_eq]
      rcases lt_trichotomy x μ with hlt | rfl | hgt
      · rcases exists_hasDerivAt_eq_slope P P' hlt
            (fun y _ => (hP_deriv y).continuousAt.continuousWithinAt)
            (fun y _ => hP_deriv y) with ⟨c, ⟨_, hcμ⟩, hc_eq⟩
        have hle : P' c ≤ P' μ := hP'_mono c μ (by linarith) hcμ.le
        have := (div_le_iff₀ (sub_pos.mpr hlt)).mp (hc_eq ▸ hle)
        linarith
      · linarith
      · rcases exists_hasDerivAt_eq_slope P P' hgt
            (fun y _ => (hP_deriv y).continuousAt.continuousWithinAt)
            (fun y _ => hP_deriv y) with ⟨c, ⟨hμc, _⟩, hc_eq⟩
        have hle : P' μ ≤ P' c := hP'_mono μ c hμ.le hμc.le
        have := (le_div_iff₀ (sub_pos.mpr hgt)).mp (hc_eq ▸ hle)
        linarith
    have hsup2 : ∀ x : ℝ, P μ + slope * (x - μ) ≤ ffact m x := by
      intro x; dsimp only [ffact]
      by_cases hx : (m : ℝ) - 1 ≤ x
      · rw [if_pos hx]; exact hsupp x hx
      · rw [if_neg hx]
        have hslope_ge : P μ / (μ - ((m : ℝ) - 1)) ≤ slope := by
          dsimp only [slope]
          have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
          have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
          have hsingle : (μ - ((m : ℝ) - 1))⁻¹ ≤ ∑ r ∈ Finset.range m, (μ - (r : ℝ))⁻¹ := by
            rw [← hcast]
            exact Finset.single_le_sum (f := fun r : ℕ => (μ - (r : ℝ))⁻¹) (fun r hr => by
              have hrm : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hr
              exact inv_nonneg.mpr (by linarith)) hmem
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hsingle hPμ_pos.le
        have hneg : x - μ ≤ ((m : ℝ) - 1) - μ := by linarith
        have h1 : slope * (x - μ) ≤ slope * (((m : ℝ) - 1) - μ) :=
          mul_le_mul_of_nonneg_left hneg (le_trans (by positivity) hslope_ge)
        have h2 : slope * (((m : ℝ) - 1) - μ) ≤ -P μ := by
          have hneg2 : ((m : ℝ) - 1) - μ < 0 := by linarith
          have := mul_le_mul_of_nonpos_right hslope_ge hneg2.le
          have hcan : P μ / (μ - ((m : ℝ) - 1)) * (((m : ℝ) - 1) - μ) = -P μ := by
            have hne : μ - ((m : ℝ) - 1) ≠ 0 := by linarith
            field_simp; ring
          linarith
        linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ S) => hsup2 (g i)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    have hzero : ∑ i ∈ S, g i - (S.card : ℝ) * μ = 0 := by
      dsimp only [μ]; rw [mul_div_cancel₀ _ hSc.ne', sub_self]
    rw [hzero, mul_zero, add_zero] at hsum
    have hfμ : ffact m μ = P μ := if_pos hμ.le
    rwa [hfμ]
  · have hf0 : ffact m μ = 0 := by
      dsimp only [ffact]
      rcases eq_or_lt_of_le (not_lt.mp hμ) with heq | hlt
      · rw [if_pos heq.symm.le]
        refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : m - 1 < m)) ?_
        rw [heq, Nat.cast_sub hm, Nat.cast_one, sub_self]
      · exact if_neg (not_le.mpr hlt)
    rw [hf0, mul_zero]
    exact Finset.sum_nonneg fun i _ => hnonneg (g i)

/-- **Zarankiewicz / Kovari-Sos-Turan Complete Bipartite Pair Lower Bound**: for every `n ≥ 2` and
every `d ∈ (0, 1]`, every `(n, n)`-bipartite graph `E` of edge density at least `d` contains a
complete bipartite pair `(X, Y)` (`d(X, Y) = 1`, hence `ε`-regular for every `ε > 0` and
`(ε, σ)`-dense for every `σ ≤ 1`) with `|X| = |Y| = max(1, ⌊log₂ n / (2 * log₂(2 / d))⌋)`. -/
theorem exists_complete_bipartite_zarankiewicz (n : ℕ) (hn : 2 ≤ n) (d : ℝ)
    (hd0 : 0 < d) (hd1 : d ≤ 1) (E : Finset (Fin n × Fin n)) (hdE : d ≤ graphDensity E) :
    let m : ℕ := max 1 (Nat.floor (Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (2 / d))))
    ∃ X Y : Finset (Fin n),
      X.card = m ∧ Y.card = m ∧ m ≤ n ∧
      (∀ x ∈ X, ∀ y ∈ Y, (x, y) ∈ E) ∧
      edgeDensity E X Y = 1 ∧
      (∀ ε : ℝ, 0 < ε → IsEpsRegular E ε X Y) ∧
      (∀ ε σ : ℝ, σ ≤ 1 → IsEpsSigmaDense E ε σ X Y) := by
  set m : ℕ := max 1 (Nat.floor (Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (2 / d))))
  have hm1 : 1 ≤ m := le_max_left _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2d_ge2 : (2 : ℝ) ≤ 2 / d := by rw [le_div_iff₀ hd0]; linarith
  have hlogb_2d : (1 : ℝ) ≤ Real.logb 2 (2 / d) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (2 / d) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h2d_ge2
  have hlogb_n : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hn)
  suffices hcomp : m ≤ n ∧ ∃ X Y : Finset (Fin n),
      X.card = m ∧ Y.card = m ∧ ∀ x ∈ X, ∀ y ∈ Y, (x, y) ∈ E by
    rcases hcomp with ⟨hmn, X, Y, hXc, hYc, hall⟩
    have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
    have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨X, Y, hXc, hYc, hmn, hall, (edgeDensity_eq_one_iff hXne hYne).mpr hall,
      fun ε hε => (isEpsRegular_of_complete hXne hYne hall hε).1,
      fun ε σ hσ => isEpsSigmaDense_of_complete hXne hYne hall ε hσ⟩
  by_cases hm_eq1 : m = 1
  · refine ⟨by omega, ?_⟩
    have hEne : E.Nonempty := Finset.card_pos.mp (by
      have : 0 < graphDensity E := lt_of_lt_of_le hd0 hdE
      rw [graphDensity_eq, div_pos_iff_of_pos_right (mul_pos hn_pos hn_pos)] at this
      exact_mod_cast this)
    rcases hEne with ⟨⟨x, y⟩, hxy⟩
    refine ⟨{x}, {y}, by simp [hm_eq1], by simp [hm_eq1], fun a ha b hb => ?_⟩
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
    exact hxy
  · have hm2 : 2 ≤ m := by omega
    have hm_le_log : (m : ℝ) ≤ Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (2 / d)) := by
      have heq : m = Nat.floor (Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (2 / d))) := by
        rcases max_choice 1 (Nat.floor (Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (2 / d)))) with
          h | h
        · exact absurd h hm_eq1
        · exact h
      rw [heq]
      exact Nat.floor_le (by positivity)
    have h2dm_le : (2 / d) ^ m ≤ Real.sqrt (n : ℝ) := by
      have h1 : (m : ℝ) * Real.logb 2 (2 / d) ≤ Real.logb 2 (n : ℝ) / 2 := by
        have := (le_div_iff₀ (show 0 < 2 * Real.logb 2 (2 / d) by positivity)).mp hm_le_log
        linarith
      calc (2 / d) ^ m
          = ((2 : ℝ) ^ Real.logb 2 (2 / d)) ^ (m : ℝ) := by
            rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast]
        _ = (2 : ℝ) ^ ((m : ℝ) * Real.logb 2 (2 / d)) := by
            rw [← Real.rpow_mul (by norm_num), mul_comm]
        _ ≤ (2 : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        _ = Real.sqrt (n : ℝ) := by
            rw [div_eq_mul_one_div, Real.rpow_mul (by norm_num),
              Real.rpow_logb (by norm_num) (by norm_num) hn_pos, Real.sqrt_eq_rpow]
    have hm_lt_sq : (m : ℝ) < Real.sqrt (n : ℝ) := by
      have h2m : (m : ℝ) < (2 : ℝ) ^ m := by
        exact_mod_cast Nat.lt_two_pow_self (n := m)
      have h2_le : (2 : ℝ) ^ m ≤ (2 / d) ^ m := pow_le_pow_left₀ (by norm_num) h2d_ge2 m
      linarith
    have hdn_ge : (m : ℝ) - 1 ≤ d * (n : ℝ) / 2 := by
      have hdm : (2 : ℝ) ^ (m - 1) * (d * Real.sqrt (n : ℝ)) ≥ 1 := by
        have h1 : (2 : ℝ) ^ m ≤ d ^ m * Real.sqrt (n : ℝ) := by
          have := mul_le_mul_of_nonneg_left h2dm_le (pow_nonneg hd0.le m)
          rwa [div_pow, mul_div_cancel₀ _ (pow_ne_zero m hd0.ne')] at this
        have h2 : d ^ m ≤ d := pow_le_of_le_one hd0.le hd1 (by omega)
        have h3 : (2 : ℝ) ^ m ≤ d * Real.sqrt (n : ℝ) :=
          le_trans h1 (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
        have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
          calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
            _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm2
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num)
        nlinarith
      have h3 : (2 : ℝ) ≤ d * Real.sqrt (n : ℝ) := by
        have h1 : (2 : ℝ) ^ m ≤ d ^ m * Real.sqrt (n : ℝ) := by
          have := mul_le_mul_of_nonneg_left h2dm_le (pow_nonneg hd0.le m)
          rwa [div_pow, mul_div_cancel₀ _ (pow_ne_zero m hd0.ne')] at this
        have h2 : d ^ m ≤ d := pow_le_of_le_one hd0.le hd1 (by omega)
        have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ m :=
          le_trans (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ))
            (pow_le_pow_right₀ (by norm_num) hm2)
        have := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (n : ℝ))
        linarith
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have : 2 * Real.sqrt (n : ℝ) ≤ d * (n : ℝ) := by
        calc 2 * Real.sqrt (n : ℝ)
            ≤ (d * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) :=
              mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
          _ = d * (n : ℝ) := by rw [mul_assoc, hsq]
      linarith
    have hmn : m ≤ n := by
      have hsq : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) :=
          (Real.le_sqrt zero_le_one hn_pos.le).mpr (by exact_mod_cast (by omega : 1 ≤ n))
        have := Real.mul_self_sqrt hn_pos.le
        nlinarith
      exact_mod_cast (by linarith : (m : ℝ) ≤ (n : ℝ))
    refine ⟨hmn, ?_⟩
    -- Standard Kovari-Sos-Turan double counting of stars `K_{1, m}`
    let deg (x : Fin n) : ℕ := ((Finset.univ : Finset (Fin n)).filter (fun y => (x, y) ∈ E)).card
    have hsum_deg : d * (n : ℝ) ≤ (∑ x : Fin n, (deg x : ℝ)) / (n : ℝ) := by
      have heq : ∑ x : Fin n, deg x = E.card := by
        have : E.card = ∑ x : Fin n, ∑ y : Fin n, if (x, y) ∈ E then 1 else 0 := by
          rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext p; simp
        rw [this]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [deg]
        rw [Finset.card_filter]
      rw [← Nat.cast_sum, heq]
      have := hdE
      rw [graphDensity_eq, le_div_iff₀ (mul_pos hn_pos hn_pos)] at this
      rw [le_div_iff₀ hn_pos]
      linarith
    have hff_lb : (m.factorial : ℝ) * ((n.choose m : ℝ) * ((d / 2) ^ m * (n : ℝ))) ≤
        ∑ x : Fin n, (m.factorial : ℝ) * ((deg x).choose m : ℝ) := by
      have hjen := ffact_jensen hm1 (Finset.univ : Finset (Fin n))
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun x => (deg x : ℝ))
      simp only [Finset.card_univ, Fintype.card_fin, ffact_nat m _ hm1] at hjen
      refine le_trans ?_ hjen
      set μ := (∑ x : Fin n, (deg x : ℝ)) / (n : ℝ)
      have hμ_ge : d * (n : ℝ) ≤ μ := hsum_deg
      have hdn_ge_m1 : (m : ℝ) - 1 ≤ d * (n : ℝ) := by linarith [show 0 < d * (n : ℝ) by positivity]
      have hmono : ffact m (d * (n : ℝ)) ≤ ffact m μ := by
        dsimp only [ffact]
        rw [if_pos hdn_ge_m1, if_pos (le_trans hdn_ge_m1 hμ_ge)]
        gcongr with r hr; intro r hr
        have : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hr
        linarith
      have hratio : (m.factorial : ℝ) * (n.choose m : ℝ) * (d / 2) ^ m ≤
          ffact m (d * (n : ℝ)) := by
        rw [← ffact_nat m n hm1]
        dsimp only [ffact]
        have hn_ge_m1 : (m : ℝ) - 1 ≤ (n : ℝ) := by
          have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
          linarith
        rw [if_pos hn_ge_m1, if_pos hdn_ge_m1,
          show (d / 2) ^ m = ∏ _r ∈ Finset.range m, (d / 2) by
            rw [Finset.prod_const, Finset.card_range],
          ← Finset.prod_mul_distrib]
        gcongr with r hr
        · intro r hr; have : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hr
          exact mul_nonneg (by linarith) (by positivity)
        · have hr_le : (r : ℝ) ≤ (m : ℝ) - 1 := by
            have : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hr
            linarith
          have hr_dn : (r : ℝ) ≤ d * (n : ℝ) / 2 := le_trans hr_le hdn_ge
          have : (n : ℝ) * (d / 2) ≤ d * (n : ℝ) - (r : ℝ) := by linarith
          have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          nlinarith
      calc (m.factorial : ℝ) * ((n.choose m : ℝ) * ((d / 2) ^ m * (n : ℝ)))
          = (n : ℝ) * ((m.factorial : ℝ) * (n.choose m : ℝ) * (d / 2) ^ m) := by ring
        _ ≤ (n : ℝ) * ffact m μ :=
            mul_le_mul_of_nonneg_left (le_trans hratio hmono) hn_pos.le
    have hstars : ∑ x : Fin n, (deg x).choose m =
        ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          ((Finset.univ : Finset (Fin n)).filter (fun x => ∀ y ∈ Y, (x, y) ∈ E)).card := by
      have hl : ∀ x : Fin n, (deg x).choose m =
          (((Finset.univ : Finset (Fin n)).powersetCard m).filter
            (fun Y => ∀ y ∈ Y, (x, y) ∈ E)).card := by
        intro x
        set Nx := (Finset.univ : Finset (Fin n)).filter (fun y => (x, y) ∈ E)
        have heq : ((Finset.univ : Finset (Fin n)).powersetCard m).filter
            (fun Y => ∀ y ∈ Y, (x, y) ∈ E) = Nx.powersetCard m := by
          ext Y
          simp only [Nx, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
            Finset.mem_univ, true_and]
          tauto
        rw [heq, Finset.card_powersetCard]
      simp_rw [hl, Finset.card_filter]
      exact Finset.sum_comm
    have hstrict : ((m - 1 : ℕ) : ℝ) < (d / 2) ^ m * (n : ℝ) := by
      have h1 : Real.sqrt (n : ℝ) ≤ (d / 2) ^ m * (n : ℝ) := by
        have hpos : 0 < (2 / d) ^ m := by positivity
        have hinv : (d / 2) ^ m * (2 / d) ^ m = 1 := by
          rw [← mul_pow, show d / 2 * (2 / d) = 1 by field_simp, one_pow]
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have := mul_le_mul_of_nonneg_left h2dm_le
          (show 0 ≤ (d / 2) ^ m * Real.sqrt (n : ℝ) by positivity)
        have hlhs : (d / 2) ^ m * Real.sqrt (n : ℝ) * (2 / d) ^ m = Real.sqrt (n : ℝ) := by
          linear_combination Real.sqrt (n : ℝ) * hinv
        have hrhs : (d / 2) ^ m * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) =
            (d / 2) ^ m * (n : ℝ) := by rw [mul_assoc, hsq]
        linarith
      have h2 : ((m - 1 : ℕ) : ℝ) < (m : ℝ) := by
        rw [Nat.cast_sub hm1, Nat.cast_one]; linarith
      linarith
    have hexY : ∃ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        m ≤ ((Finset.univ : Finset (Fin n)).filter (fun x => ∀ y ∈ Y, (x, y) ∈ E)).card := by
      by_contra hno
      have hub : (∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          ((Finset.univ : Finset (Fin n)).filter (fun x => ∀ y ∈ Y, (x, y) ∈ E)).card) ≤
          n.choose m * (m - 1) := by
        calc _ ≤ ∑ _Y ∈ (Finset.univ : Finset (Fin n)).powersetCard m, (m - 1) :=
              Finset.sum_le_sum fun Y hY => by
                have : ¬ m ≤ ((Finset.univ : Finset (Fin n)).filter
                    (fun x => ∀ y ∈ Y, (x, y) ∈ E)).card := fun h => hno ⟨Y, hY, h⟩
                omega
          _ = n.choose m * (m - 1) := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul]
      have hsum_le : (∑ x : Fin n, (m.factorial : ℝ) * ((deg x).choose m : ℝ)) ≤
          (m.factorial : ℝ) * ((n.choose m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum, ← Nat.cast_sum, hstars]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hub) (Nat.cast_nonneg _)
      have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hch_pos : (0 : ℝ) < (n.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmn)
      have hprod_lt : (m.factorial : ℝ) * ((n.choose m : ℝ) * ((m - 1 : ℕ) : ℝ)) <
          (m.factorial : ℝ) * ((n.choose m : ℝ) * ((d / 2) ^ m * (n : ℝ))) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hstrict hch_pos) hfac_pos
      linarith
    rcases hexY with ⟨Y, hY, hXc_ge⟩
    rcases Finset.exists_subset_card_eq hXc_ge with ⟨X, hX, hXc⟩
    exact ⟨X, Y, hXc, (Finset.mem_powersetCard.mp hY).2,
      fun x hx y hy => (Finset.mem_filter.mp (hX hx)).2 y hy⟩

/-- Helper lemma: four-quadrant edge-density complement jump. If `V₁, V₂` have size `m`,
`A ⊆ V₁`, `B ⊆ V₂` have equal size `w` with `1 ≤ w` and `w < m`, and `d(A, B) ≤ d(V₁, V₂) - δ`
(`δ ≥ 0`), then for any `1 ≤ r ≤ min w (m - w)` there exist `U₁ ⊆ V₁`, `U₂ ⊆ V₂` with
`|U₁| = |U₂| = r` and `d(U₁, U₂) ≥ d(V₁, V₂) + (w ^ 2 / (m ^ 2 - w ^ 2)) * δ`. -/
private lemma quadrant_density_increment {n : ℕ} (E : Finset (Fin n × Fin n))
    {V₁ V₂ A B : Finset (Fin n)} {m w r : ℕ} {δ : ℝ}
    (hV₁ : V₁.card = m) (hV₂ : V₂.card = m)
    (hAV : A ⊆ V₁) (hBV : B ⊆ V₂) (hAc : A.card = w) (hBc : B.card = w)
    (hr1 : 1 ≤ r) (hrw : r ≤ w) (hrmw : r ≤ m - w)
    (hdAB : edgeDensity E A B ≤ edgeDensity E V₁ V₂ - δ) :
    ∃ U₁ ⊆ V₁, ∃ U₂ ⊆ V₂, U₁.card = r ∧ U₂.card = r ∧
      edgeDensity E V₁ V₂ + ((w : ℝ) ^ 2 / ((m : ℝ) ^ 2 - (w : ℝ) ^ 2)) * δ ≤
        edgeDensity E U₁ U₂ := by
  set A' := V₁ \ A
  set B' := V₂ \ B
  have hA'c : A'.card = m - w := by rw [Finset.card_sdiff_of_subset hAV, hV₁, hAc]
  have hB'c : B'.card = m - w := by rw [Finset.card_sdiff_of_subset hBV, hV₂, hBc]
  have hw1 : 1 ≤ w := le_trans hr1 hrw
  have hmw1 : 1 ≤ m - w := le_trans hr1 hrmw
  have hwm : w < m := by omega
  have hpart : edgeCount E V₁ V₂ =
      edgeCount E A B + edgeCount E A B' + edgeCount E A' B + edgeCount E A' B' := by
    have hV1u : V₁ = A ∪ A' := (Finset.union_sdiff_of_subset hAV).symm
    have hV2u : V₂ = B ∪ B' := (Finset.union_sdiff_of_subset hBV).symm
    have hd1 : Disjoint A A' := Finset.disjoint_sdiff
    have hd2 : Disjoint B B' := Finset.disjoint_sdiff
    have hsplitL : ∀ X₁ X₂ Y : Finset (Fin n), Disjoint X₁ X₂ →
        edgeCount E (X₁ ∪ X₂) Y = edgeCount E X₁ Y + edgeCount E X₂ Y := by
      intro X₁ X₂ Y hd
      unfold edgeCount
      rw [Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint]
      exact Finset.disjoint_left.mpr fun p h1 h2 =>
        Finset.disjoint_left.mp hd (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
          (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
    have hsplitR : ∀ X Y₁ Y₂ : Finset (Fin n), Disjoint Y₁ Y₂ →
        edgeCount E X (Y₁ ∪ Y₂) = edgeCount E X Y₁ + edgeCount E X Y₂ := by
      intro X Y₁ Y₂ hd
      unfold edgeCount
      rw [Finset.product_union, Finset.filter_union, Finset.card_union_of_disjoint]
      exact Finset.disjoint_left.mpr fun p h1 h2 =>
        Finset.disjoint_left.mp hd (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
          (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
    conv_lhs => rw [hV1u, hV2u]
    rw [hsplitL A A' _ hd1, hsplitR A B B' hd2, hsplitR A' B B' hd2]
    omega
  set d₀ := edgeDensity E V₁ V₂
  set target := d₀ + ((w : ℝ) ^ 2 / ((m : ℝ) ^ 2 - (w : ℝ) ^ 2)) * δ
  have hdenom_pos : 0 < (m : ℝ) ^ 2 - (w : ℝ) ^ 2 := by
    have : (w : ℝ) < (m : ℝ) := by exact_mod_cast hwm
    have : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw1
    nlinarith
  have hpartR : (m : ℝ) ^ 2 * d₀ =
      (w : ℝ) ^ 2 * edgeDensity E A B +
      (w : ℝ) * ((m - w : ℕ) : ℝ) * edgeDensity E A B' +
      ((m - w : ℕ) : ℝ) * (w : ℝ) * edgeDensity E A' B +
      ((m - w : ℕ) : ℝ) ^ 2 * edgeDensity E A' B' := by
    have hR : (edgeCount E V₁ V₂ : ℝ) =
        (edgeCount E A B : ℝ) + (edgeCount E A B' : ℝ) +
        (edgeCount E A' B : ℝ) + (edgeCount E A' B' : ℝ) := by exact_mod_cast hpart
    rw [edgeCount_eq_mul_edgeDensity E (Finset.card_pos.mp (by omega))
          (Finset.card_pos.mp (by omega)),
        edgeCount_eq_mul_edgeDensity E (Finset.card_pos.mp (by omega))
          (Finset.card_pos.mp (by omega)),
        edgeCount_eq_mul_edgeDensity E (Finset.card_pos.mp (by omega))
          (Finset.card_pos.mp (by omega)),
        edgeCount_eq_mul_edgeDensity E (Finset.card_pos.mp (by omega))
          (Finset.card_pos.mp (by omega)),
        edgeCount_eq_mul_edgeDensity E (Finset.card_pos.mp (by omega))
          (Finset.card_pos.mp (by omega))] at hR
    rw [hV₁, hV₂, hAc, hBc, hA'c, hB'c] at hR
    linarith
  have hwt_sum : (w : ℝ) * ((m - w : ℕ) : ℝ) + ((m - w : ℕ) : ℝ) * (w : ℝ) +
      ((m - w : ℕ) : ℝ) ^ 2 = (m : ℝ) ^ 2 - (w : ℝ) ^ 2 := by
    rw [Nat.cast_sub hwm.le]; ring
  have hmax3 : target ≤ edgeDensity E A B' ∨ target ≤ edgeDensity E A' B ∨
      target ≤ edgeDensity E A' B' := by
    by_contra hno
    have h1 : edgeDensity E A B' < target := lt_of_not_ge fun h => hno (Or.inl h)
    have h2 : edgeDensity E A' B < target := lt_of_not_ge fun h => hno (Or.inr (Or.inl h))
    have h3 : edgeDensity E A' B' < target := lt_of_not_ge fun h => hno (Or.inr (Or.inr h))
    have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw1
    have hmw_pos : (0 : ℝ) < ((m - w : ℕ) : ℝ) := Nat.cast_pos.mpr hmw1
    have hsum_lt : (w : ℝ) * ((m - w : ℕ) : ℝ) * edgeDensity E A B' +
        ((m - w : ℕ) : ℝ) * (w : ℝ) * edgeDensity E A' B +
        ((m - w : ℕ) : ℝ) ^ 2 * edgeDensity E A' B' <
        ((m : ℝ) ^ 2 - (w : ℝ) ^ 2) * target := by
      have ha := mul_lt_mul_of_pos_left h1 (mul_pos hw_pos hmw_pos)
      have hb := mul_lt_mul_of_pos_left h2 (mul_pos hmw_pos hw_pos)
      have hc := mul_lt_mul_of_pos_left h3 (pow_pos hmw_pos 2)
      have hdecomp : (w : ℝ) * ((m - w : ℕ) : ℝ) + ((m - w : ℕ) : ℝ) * (w : ℝ) +
          ((m - w : ℕ) : ℝ) ^ 2 = (m : ℝ) ^ 2 - (w : ℝ) ^ 2 := by
        rw [Nat.cast_sub hwm.le]; ring
      linear_combination ha + hb + hc + target * hdecomp
    have hrhs_eq : (w : ℝ) ^ 2 * (d₀ - δ) + ((m : ℝ) ^ 2 - (w : ℝ) ^ 2) * target =
        (m : ℝ) ^ 2 * d₀ := by
      dsimp only [target]
      have hne : (m : ℝ) ^ 2 - (w : ℝ) ^ 2 ≠ 0 := hdenom_pos.ne'
      field_simp
      have : (w : ℝ) ^ 2 * (d₀ - δ) + ((m : ℝ) ^ 2 - (w : ℝ) ^ 2) * d₀ +
          (w : ℝ) ^ 2 * δ = (m : ℝ) ^ 2 * d₀ := by ring
      linarith
    have hab : (w : ℝ) ^ 2 * edgeDensity E A B ≤ (w : ℝ) ^ 2 * (d₀ - δ) :=
      mul_le_mul_of_nonneg_left hdAB (sq_nonneg _)
    linarith
  rcases hmax3 with h1 | h2 | h3
  · rcases exists_subpair_density_ge E hr1 (hAc ▸ hrw) hr1 (hB'c ▸ hrmw) with
      ⟨U₁, hU₁, U₂, hU₂, hc₁, hc₂, hd⟩
    exact ⟨U₁, le_trans hU₁ hAV, U₂, le_trans hU₂ Finset.sdiff_subset, hc₁, hc₂, le_trans h1 hd⟩
  · rcases exists_subpair_density_ge E hr1 (hA'c ▸ hrmw) hr1 (hBc ▸ hrw) with
      ⟨U₁, hU₁, U₂, hU₂, hc₁, hc₂, hd⟩
    exact ⟨U₁, le_trans hU₁ Finset.sdiff_subset, U₂, le_trans hU₂ hBV, hc₁, hc₂, le_trans h2 hd⟩
  · rcases exists_subpair_density_ge E hr1 (hA'c ▸ hrmw) hr1 (hB'c ▸ hrmw) with
      ⟨U₁, hU₁, U₂, hU₂, hc₁, hc₂, hd⟩
    exact ⟨U₁, le_trans hU₁ Finset.sdiff_subset, U₂, le_trans hU₂ Finset.sdiff_subset,
      hc₁, hc₂, le_trans h3 hd⟩

/-- Helper lemma: balanced off-diagonal block averaging. Given `2 * p` (`p ≥ 1`) pairwise disjoint
subsets `A 0, ..., A (2p - 1) ⊆ V₁` and `B 0, ..., B (2p - 1) ⊆ V₂`, all of size `s ≥ 1`, their
unions `Abar, Bbar` of size `2 * p * s` possess `I ⊆ Fin (2 * p)` of size `p` whose off-diagonal
unions `U₁ = ⋃_{i ∈ I} A i`, `U₂ = ⋃_{j ∉ I} B j` (each of size `p * s`) attain the off-diagonal
average density (both `≥` and `≤`). -/
private lemma off_diagonal_block_split {n p s : ℕ} (E : Finset (Fin n × Fin n))
    (hp : 1 ≤ p) (hs : 1 ≤ s)
    (A B : Fin (2 * p) → Finset (Fin n))
    (hAc : ∀ i, (A i).card = s) (hBc : ∀ j, (B j).card = s)
    (hAdisj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (A i₁) (A i₂))
    (hBdisj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) :
    let Abar := (Finset.univ : Finset (Fin (2 * p))).biUnion A
    let Bbar := (Finset.univ : Finset (Fin (2 * p))).biUnion B
    let doff : ℝ :=
      ((2 * (p : ℝ)) * edgeDensity E Abar Bbar -
        (∑ i : Fin (2 * p), edgeDensity E (A i) (B i)) / (2 * (p : ℝ))) /
        (2 * (p : ℝ) - 1)
    Abar.card = 2 * p * s ∧ Bbar.card = 2 * p * s ∧
    (∃ U₁ ⊆ Abar, ∃ U₂ ⊆ Bbar, U₁.card = p * s ∧ U₂.card = p * s ∧
      doff ≤ edgeDensity E U₁ U₂) ∧
    (∃ U₁ ⊆ Abar, ∃ U₂ ⊆ Bbar, U₁.card = p * s ∧ U₂.card = p * s ∧
      edgeDensity E U₁ U₂ ≤ doff) := by
  intro Abar Bbar doff
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have h2p1_pos : (0 : ℝ) < 2 * (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hbi_card : ∀ (F : Fin (2 * p) → Finset (Fin n))
      (_hFc : ∀ i, (F i).card = s)
      (_hFd : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (F i₁) (F i₂))
      (I : Finset (Fin (2 * p))), (I.biUnion F).card = I.card * s := by
    intro F hFc hFd I
    rw [Finset.card_biUnion (fun i _ j _ h => hFd i j h)]
    simp [hFc]
  have hAbar_c : Abar.card = 2 * p * s := by
    simpa [Abar] using hbi_card A hAc hAdisj Finset.univ
  have hBbar_c : Bbar.card = 2 * p * s := by
    simpa [Bbar] using hbi_card B hBc hBdisj Finset.univ
  have hbi_edges : ∀ I J : Finset (Fin (2 * p)),
      edgeCount E (I.biUnion A) (J.biUnion B) =
        ∑ i ∈ I, ∑ j ∈ J, edgeCount E (A i) (B j) := by
    intro I J
    have hprod_eq : ((I.biUnion A ×ˢ J.biUnion B).filter (· ∈ E)) =
        (I ×ˢ J).biUnion (fun ij => (A ij.1 ×ˢ B ij.2).filter (· ∈ E)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Prod.exists]
      constructor
      · rintro ⟨⟨⟨i, hi, hx⟩, ⟨j, hj, hy⟩⟩, hE⟩
        exact ⟨i, j, ⟨hi, hj⟩, ⟨hx, hy⟩, hE⟩
      · rintro ⟨i, j, ⟨hi, hj⟩, ⟨hx, hy⟩, hE⟩
        exact ⟨⟨⟨i, hi, hx⟩, ⟨j, hj, hy⟩⟩, hE⟩
    unfold edgeCount
    rw [hprod_eq, Finset.card_biUnion, Finset.sum_product]
    rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hne
    refine Finset.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 => ?_
    rcases Finset.mem_product.mp (Finset.mem_filter.mp h1).1 with ⟨hx1, hy1⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp h2).1 with ⟨hx2, hy2⟩
    by_cases hi : i₁ = i₂
    · have hj : j₁ ≠ j₂ := fun hj => hne (Prod.ext hi hj)
      exact Finset.disjoint_left.mp (hBdisj j₁ j₂ hj) hy1 hy2
    · exact Finset.disjoint_left.mp (hAdisj i₁ i₂ hi) hx1 hx2
  have hbi_dens : ∀ (I J : Finset (Fin (2 * p))), I.Nonempty → J.Nonempty →
      edgeDensity E (I.biUnion A) (J.biUnion B) =
        (∑ i ∈ I, ∑ j ∈ J, edgeDensity E (A i) (B j)) / ((I.card : ℝ) * (J.card : ℝ)) := by
    intro I J hI hJ
    rw [edgeDensity_eq_edgeCount, hbi_edges, hbi_card A hAc hAdisj I, hbi_card B hBc hBdisj J]
    have hcell : ∀ i j, (edgeCount E (A i) (B j) : ℝ) =
        (s : ℝ) * (s : ℝ) * edgeDensity E (A i) (B j) := fun i j => by
      rw [edgeCount_eq_mul_edgeDensity E (Finset.card_pos.mp (by rw [hAc]; omega))
        (Finset.card_pos.mp (by rw [hBc]; omega)), hAc, hBc]
    push_cast
    simp_rw [hcell, ← Finset.mul_sum]
    field_simp
  let cuts := (Finset.univ : Finset (Fin (2 * p))).powersetCard p
  have hcuts_ne : cuts.Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simp; omega)
  have hoff_pair_count : ∀ i j : Fin (2 * p), i ≠ j →
      (cuts.filter (fun I => i ∈ I ∧ j ∉ I)).card = (2 * p - 2).choose (p - 1) := by
    intro i j hij
    let rem := ((Finset.univ : Finset (Fin (2 * p))).erase i).erase j
    have hrc : rem.card = 2 * p - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rfl
    have : (2 * p - 2).choose (p - 1) = (rem.powersetCard (p - 1)).card := by
      rw [Finset.card_powersetCard, hrc]
    rw [this]
    refine Finset.card_bij (fun I _ => I.erase i) ?_ ?_ ?_
    · intro I hI
      rcases Finset.mem_filter.mp hI with ⟨hIc, hiI, hjI⟩
      have hIp := (Finset.mem_powersetCard.mp hIc).2
      refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩
      · rcases Finset.mem_erase.mp hx with ⟨hxi, hxI⟩
        exact Finset.mem_erase.mpr ⟨fun hxj => hjI (hxj ▸ hxI),
          Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩⟩
      · rw [Finset.card_erase_of_mem hiI, hIp]
    · intro I₁ h₁ I₂ h₂ heq
      rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2.1, heq,
        Finset.insert_erase (Finset.mem_filter.mp h₂).2.1]
    · intro K hK
      rcases Finset.mem_powersetCard.mp hK with ⟨hKr, hKc⟩
      have hiK : i ∉ K := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hKr h)).2).1 rfl
      have hjK : j ∉ K := fun h => (Finset.mem_erase.mp (hKr h)).1 rfl
      refine ⟨insert i K, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hiK, hKc,
          Nat.sub_add_cancel hp]⟩, Finset.mem_insert_self i K,
        fun hj => (Finset.mem_insert.mp hj).elim (fun hji => hij hji.symm) hjK⟩,
        Finset.erase_insert hiK⟩
  have hcut_id : (2 * p) * (2 * p - 1) * (2 * p - 2).choose (p - 1) =
      (2 * p).choose p * (p * p) := by
    have h1 : (2 * p) * (2 * p - 1).choose (p - 1) = (2 * p).choose p * p := by
      have := Nat.add_one_mul_choose_eq (2 * p - 1) (p - 1)
      rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hp] at this
    have h2 : (2 * p - 1) * (2 * p - 2).choose (p - 1) = (2 * p - 1).choose p * p := by
      have h := Nat.add_one_mul_choose_eq (2 * p - 2) (p - 1)
      have e1 : 2 * p - 2 + 1 = 2 * p - 1 := by omega
      have e2 : p - 1 + 1 = p := by omega
      rwa [e1, e2] at h
    have h3 : (2 * p - 1).choose p = (2 * p - 1).choose (p - 1) := by
      have hsub : 2 * p - 1 - p = p - 1 := by omega
      rw [← hsub, Nat.choose_symm (by omega)]
    rw [h3] at h2
    calc (2 * p) * (2 * p - 1) * (2 * p - 2).choose (p - 1)
        = (2 * p) * ((2 * p - 1) * (2 * p - 2).choose (p - 1)) := by ring
      _ = (2 * p) * ((2 * p - 1).choose (p - 1) * p) := by rw [h2]
      _ = ((2 * p) * (2 * p - 1).choose (p - 1)) * p := by ring
      _ = (2 * p).choose p * (p * p) := by rw [h1]; ring
  have havg_cuts : ∑ I ∈ cuts,
      edgeDensity E (I.biUnion A) ((Finset.univ \ I).biUnion B) =
      (cuts.card : ℝ) * doff := by
    have hterm : ∀ I ∈ cuts,
        edgeDensity E (I.biUnion A) ((Finset.univ \ I).biUnion B) =
          (∑ i : Fin (2 * p), ∑ j : Fin (2 * p),
            if i ∈ I ∧ j ∉ I then edgeDensity E (A i) (B j) else 0) / ((p : ℝ) * (p : ℝ)) := by
      intro I hI
      have hIc : I.card = p := (Finset.mem_powersetCard.mp hI).2
      have hJc : (Finset.univ \ I).card = p := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), hIc, Finset.card_univ,
          Fintype.card_fin]; omega
      rw [hbi_dens I (Finset.univ \ I) (Finset.card_pos.mp (by omega))
        (Finset.card_pos.mp (by omega)), hIc, hJc]
      congr 1
      rw [show ∑ i ∈ I, ∑ j ∈ Finset.univ \ I, edgeDensity E (A i) (B j) =
          ∑ i : Fin (2 * p),
            if i ∈ I then ∑ j ∈ Finset.univ \ I, edgeDensity E (A i) (B j) else 0
        by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ I
      swap
      · simp [hi]
      rw [if_pos hi]
      have hrhs : ∑ j : Fin (2 * p),
          (if i ∈ I ∧ j ∉ I then edgeDensity E (A i) (B j) else 0) =
          ∑ j ∈ (Finset.univ : Finset (Fin (2 * p))).filter (fun j => j ∉ I),
            edgeDensity E (A i) (B j) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ => by simp [hi]
      rw [hrhs]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_comm]
    have hsw : (∑ i : Fin (2 * p), ∑ I ∈ cuts, ∑ j : Fin (2 * p),
        if i ∈ I ∧ j ∉ I then edgeDensity E (A i) (B j) else 0) =
        ((2 * p - 2).choose (p - 1) : ℝ) *
          ∑ i : Fin (2 * p), ∑ j : Fin (2 * p),
            if i ≠ j then edgeDensity E (A i) (B j) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_pos hij, ← Finset.sum_filter, Finset.sum_const, hoff_pair_count i j hij,
          nsmul_eq_mul]
    rw [hsw]
    have hoff_sum : (∑ i : Fin (2 * p), ∑ j : Fin (2 * p),
        if i ≠ j then edgeDensity E (A i) (B j) else 0) =
        (2 * (p : ℝ)) * (2 * (p : ℝ)) * edgeDensity E Abar Bbar -
          ∑ i : Fin (2 * p), edgeDensity E (A i) (B i) := by
      have hall := hbi_dens Finset.univ Finset.univ
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at hall
      have htot : ∑ i : Fin (2 * p), ∑ j : Fin (2 * p), edgeDensity E (A i) (B j) =
          (2 * (p : ℝ)) * (2 * (p : ℝ)) * edgeDensity E Abar Bbar := by
        have := (div_eq_iff (show (2 * (p : ℝ)) * (2 * (p : ℝ)) ≠ 0 by positivity)).mp hall.symm
        linarith
      rw [← htot, eq_sub_iff_add_eq]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase Finset.univ (fun j => edgeDensity E (A i) (B j))
        (Finset.mem_univ i), add_comm]
      congr 1
      rw [← Finset.sum_filter]
      congr 1; ext j; simp [eq_comm]
    have hcut_idR : (2 * (p : ℝ)) * (2 * (p : ℝ) - 1) * (((2 * p - 2).choose (p - 1) : ℕ) : ℝ) =
        (cuts.card : ℝ) * ((p : ℝ) * (p : ℝ)) := by
      have hcc : cuts.card = (2 * p).choose p := by simp [cuts]
      have hR : ((2 * p : ℕ) : ℝ) * ((2 * p - 1 : ℕ) : ℝ) *
          (((2 * p - 2).choose (p - 1) : ℕ) : ℝ) =
          ((2 * p).choose p : ℝ) * ((p : ℝ) * (p : ℝ)) := by exact_mod_cast hcut_id
      rw [← hcc, Nat.cast_sub (by omega : 1 ≤ 2 * p), Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one] at hR
      exact hR
    rw [hoff_sum, div_eq_iff (mul_ne_zero hp_pos.ne' hp_pos.ne')]
    dsimp only [doff]
    have h2p_ne : (2 : ℝ) * (p : ℝ) ≠ 0 := by positivity
    have h2p1_ne : 2 * (p : ℝ) - 1 ≠ 0 := h2p1_pos.ne'
    have hrew : (cuts.card : ℝ) *
        ((2 * (p : ℝ) * edgeDensity E Abar Bbar -
          (∑ i : Fin (2 * p), edgeDensity E (A i) (B i)) / (2 * (p : ℝ))) /
          (2 * (p : ℝ) - 1)) * ((p : ℝ) * (p : ℝ)) =
        (cuts.card : ℝ) * ((p : ℝ) * (p : ℝ)) *
          ((2 * (p : ℝ)) * (2 * (p : ℝ)) * edgeDensity E Abar Bbar -
            ∑ i : Fin (2 * p), edgeDensity E (A i) (B i)) /
          ((2 * (p : ℝ)) * (2 * (p : ℝ) - 1)) := by
      field_simp
    rw [hrew, show (cuts.card : ℝ) * ((p : ℝ) * (p : ℝ)) =
        2 * (p : ℝ) * (2 * (p : ℝ) - 1) * (((2 * p - 2).choose (p - 1) : ℕ) : ℝ) by
          linarith [hcut_idR]]
    field_simp
  refine ⟨hAbar_c, hBbar_c, ?_, ?_⟩
  · by_contra hno
    have hlt : ∀ I ∈ cuts,
        edgeDensity E (I.biUnion A) ((Finset.univ \ I).biUnion B) < doff := by
      intro I hI
      have hIc : I.card = p := (Finset.mem_powersetCard.mp hI).2
      have hJc : (Finset.univ \ I).card = p := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), hIc, Finset.card_univ,
          Fintype.card_fin]; omega
      exact lt_of_not_ge fun hge => hno
        ⟨I.biUnion A, Finset.biUnion_subset_biUnion_of_subset_left A (Finset.subset_univ I),
         (Finset.univ \ I).biUnion B,
         Finset.biUnion_subset_biUnion_of_subset_left B (Finset.subset_univ _),
         by rw [hbi_card A hAc hAdisj, hIc], by rw [hbi_card B hBc hBdisj, hJc], hge⟩
    have := Finset.sum_lt_sum_of_nonempty hcuts_ne hlt
    rw [Finset.sum_const, nsmul_eq_mul] at this
    linarith
  · by_contra hno
    have hgt : ∀ I ∈ cuts,
        doff < edgeDensity E (I.biUnion A) ((Finset.univ \ I).biUnion B) := by
      intro I hI
      have hIc : I.card = p := (Finset.mem_powersetCard.mp hI).2
      have hJc : (Finset.univ \ I).card = p := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), hIc, Finset.card_univ,
          Fintype.card_fin]; omega
      exact lt_of_not_ge fun hle => hno
        ⟨I.biUnion A, Finset.biUnion_subset_biUnion_of_subset_left A (Finset.subset_univ I),
         (Finset.univ \ I).biUnion B,
         Finset.biUnion_subset_biUnion_of_subset_left B (Finset.subset_univ _),
         by rw [hbi_card A hAc hAdisj, hIc], by rw [hbi_card B hBc hBdisj, hJc], hle⟩
    have := Finset.sum_lt_sum_of_nonempty hcuts_ne hgt
    rw [Finset.sum_const, nsmul_eq_mul] at this
    linarith

/-- One-step one-sided diagonal-peeling dichotomy (after Peng, Rodl, and Rucinski, Claim 2.1):
for `ε ∈ (0, 1 / 8]` and `|V₁| = |V₂| = m ≥ 32 / ε` with `d₀ = d(V₁, V₂) > 0`, either `(V₁, V₂)`
contains an `(ε, d₀ / 2)`-dense subpair with `|U₁| = |U₂| ≥ m / 2`, or it contains a subpair with
`|U₁| = |U₂| ≥ m / 6` and `d(U₁, U₂) ≥ (1 + ε / 32) * d₀`. -/
private lemma onesided_peeling_step {n m : ℕ} (E : Finset (Fin n × Fin n))
    {V₁ V₂ : Finset (Fin n)} {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hV₁ : V₁.card = m) (hV₂ : V₂.card = m) (hm : 32 / ε ≤ (m : ℝ))
    (hd₀ : 0 < edgeDensity E V₁ V₂) :
    (∃ U₁ ⊆ V₁, ∃ U₂ ⊆ V₂, U₁.card = U₂.card ∧ m / 2 ≤ U₁.card ∧
      IsEpsSigmaDense E ε (edgeDensity E V₁ V₂ / 2) U₁ U₂) ∨
    (∃ U₁ ⊆ V₁, ∃ U₂ ⊆ V₂, U₁.card = U₂.card ∧ m / 6 ≤ U₁.card ∧
      (1 + ε / 32) * edgeDensity E V₁ V₂ ≤ edgeDensity E U₁ U₂) := by
  by_cases hgood : ∃ U₁ ⊆ V₁, ∃ U₂ ⊆ V₂, U₁.card = U₂.card ∧ m / 2 ≤ U₁.card ∧
      IsEpsSigmaDense E ε (edgeDensity E V₁ V₂ / 2) U₁ U₂
  · exact Or.inl hgood
  · refine Or.inr ?_
    set d₀ := edgeDensity E V₁ V₂
    set s : ℕ := Nat.ceil (ε * (m : ℝ) / 2)
    have hεm : (32 : ℝ) ≤ ε * (m : ℝ) := by linarith [(div_le_iff₀ hε0).mp hm]
    have hm_ge : 256 ≤ m := by
      have : (256 : ℝ) ≤ (m : ℝ) := le_trans (by rw [le_div_iff₀ hε0]; linarith) hm
      exact_mod_cast this
    have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    have hs_ge : ε * (m : ℝ) / 2 ≤ (s : ℝ) := Nat.le_ceil _
    have hs_le : (s : ℝ) ≤ (17 / 32 : ℝ) * (ε * (m : ℝ)) := by
      have := Nat.ceil_lt_add_one (show 0 ≤ ε * (m : ℝ) / 2 by positivity)
      linarith
    set q : ℕ := (m / 2) / s
    set p : ℕ := q / 2
    have hqs_le : 2 * p * s ≤ m / 2 :=
      le_trans (Nat.mul_le_mul_right s (Nat.mul_div_le q 2)) (Nat.div_mul_le_self (m / 2) s)
    have h2p_ub : (2 * (p : ℝ)) ≤ 1 / ε := by
      have h1 : (2 * (p : ℝ)) * (s : ℝ) ≤ (m : ℝ) / 2 := by
        have : ((2 * p * s : ℕ) : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hqs_le
        have hm2 : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
          have : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
          have hR : 2 * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
          linarith
        push_cast at this; linarith
      rw [le_div_iff₀ hε0]
      have : (2 * (p : ℝ)) * (ε * (m : ℝ) / 2) ≤ (2 * (p : ℝ)) * (s : ℝ) :=
        mul_le_mul_of_nonneg_left hs_ge (by positivity)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
    have hqs_lb : (m : ℝ) / 3 ≤ ((2 * p * s : ℕ) : ℝ) := by
      have h1 : m / 2 < (q + 1) * s := by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hs1
      have h2 : q ≤ 2 * p + 1 := by omega
      have h3 : m - 1 ≤ 2 * (m / 2) := by omega
      have h4 : (m : ℝ) - 1 < 2 * (((2 * p * s : ℕ) : ℝ) + 2 * (s : ℝ)) := by
        have hnat : m - 1 < 2 * (2 * p * s + 2 * s) := by nlinarith
        have hR : ((m - 1 : ℕ) : ℝ) < ((2 * (2 * p * s + 2 * s) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_sub (by omega), Nat.cast_one] at hR
        push_cast at hR ⊢; linarith
      have hs_m : (s : ℝ) ≤ (17 / 256 : ℝ) * (m : ℝ) := by
        have : ε * (m : ℝ) ≤ (1 / 8 : ℝ) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right hε8 (Nat.cast_nonneg m)
        linarith
      have hmR : (256 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      linarith
    have hp1 : 1 ≤ p := by
      by_contra hp0
      have hpe : p = 0 := Nat.eq_zero_of_not_pos hp0
      have h0 : (m : ℝ) / 3 ≤ 0 := by simpa [hpe] using hqs_lb
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
    have hps_ge : m / 6 ≤ p * s := by
      have : ((m / 6 : ℕ) : ℝ) ≤ (m : ℝ) / 6 := by
        have hR : 6 * ((m / 6 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.mul_div_le m 6
        linarith
      have hpsR : (m : ℝ) / 6 ≤ ((p * s : ℕ) : ℝ) := by
        push_cast at hqs_lb ⊢; linarith
      exact_mod_cast le_trans this hpsR
    -- Iteratively peel `2 * p` disjoint low-density blocks `(A i, B i)` of size `s`
    have hpeel : ∀ k : ℕ, k ≤ 2 * p →
        ∃ A B : Fin k → Finset (Fin n),
          (∀ i, A i ⊆ V₁ ∧ B i ⊆ V₂ ∧ (A i).card = s ∧ (B i).card = s ∧
            edgeDensity E (A i) (B i) ≤ d₀ / 2) ∧
          (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (A i₁) (A i₂)) ∧
          (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) := by
      intro k
      induction k with
      | zero => exact fun _ => ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
          fun j => j.elim0⟩
      | succ l ih =>
        intro hl
        rcases ih (by omega) with ⟨A, B, hAB, hAd, hBd⟩
        let R₁ := V₁ \ Finset.univ.biUnion A
        let R₂ := V₂ \ Finset.univ.biUnion B
        have hR₁c : R₁.card = m - l * s := by
          rw [Finset.card_sdiff_of_subset (Finset.biUnion_subset.mpr fun i _ => (hAB i).1),
            hV₁, Finset.card_biUnion (fun i _ j _ h => hAd i j h)]
          simp [fun i => (hAB i).2.2.1]
        have hR₂c : R₂.card = m - l * s := by
          rw [Finset.card_sdiff_of_subset (Finset.biUnion_subset.mpr fun i _ => (hAB i).2.1),
            hV₂, Finset.card_biUnion (fun i _ j _ h => hBd i j h)]
          simp [fun i => (hAB i).2.2.2.1]
        have hls_le : l * s ≤ m / 2 := le_trans (Nat.mul_le_mul_right s (by omega)) hqs_le
        have hR_ge : m / 2 ≤ m - l * s := by omega
        have hnot_dense : ¬ IsEpsSigmaDense E ε (d₀ / 2) R₁ R₂ := fun hd =>
          hgood ⟨R₁, Finset.sdiff_subset, R₂, Finset.sdiff_subset, hR₁c.trans hR₂c.symm,
            hR₁c ▸ hR_ge, hd⟩
        have hR₁ne : R₁.Nonempty := Finset.card_pos.mp (by omega)
        have hR₂ne : R₂.Nonempty := Finset.card_pos.mp (by omega)
        have hex_low : ∃ A' ⊆ R₁, ∃ B' ⊆ R₂, s ≤ A'.card ∧ s ≤ B'.card ∧
            edgeDensity E A' B' < d₀ / 2 := by
          by_contra hno
          refine hnot_dense ⟨hR₁ne, hR₂ne, fun A' hA' B' hB' _ _ hA'c hB'c => ?_⟩
          have hmR_ge : (m : ℝ) / 2 ≤ (R₁.card : ℝ) := by
            rw [hR₁c]
            have : (m : ℝ) ≤ 2 * ((m - l * s : ℕ) : ℝ) := by
              exact_mod_cast (by omega : m ≤ 2 * (m - l * s))
            linarith
          have hsA : s ≤ A'.card := Nat.ceil_le.mpr (by
            have := mul_le_mul_of_nonneg_left hmR_ge hε0.le
            linarith)
          have hsB : s ≤ B'.card := Nat.ceil_le.mpr (by
            rw [hR₂c, ← hR₁c] at hB'c
            have := mul_le_mul_of_nonneg_left hmR_ge hε0.le
            linarith)
          exact not_lt.mp fun hlt => hno ⟨A', hA', B', hB', hsA, hsB, hlt⟩
        rcases hex_low with ⟨A', hA'R, B', hB'R, hsA, hsB, hlt⟩
        rcases exists_subpair_density_le E hs1 hsA hs1 hsB with
          ⟨An, hAn, Bn, hBn, hAnc, hBnc, hdle⟩
        have hAnR : An ⊆ R₁ := le_trans hAn hA'R
        have hBnR : Bn ⊆ R₂ := le_trans hBn hB'R
        refine ⟨Fin.cases An A, Fin.cases Bn B, ?_, ?_, ?_⟩
        · intro i; refine Fin.cases ?_ (fun j => hAB j) i
          exact ⟨le_trans hAnR Finset.sdiff_subset, le_trans hBnR Finset.sdiff_subset,
            hAnc, hBnc, le_trans hdle hlt.le⟩
        · intro i₁ i₂ hne
          revert hne
          refine Fin.cases ?_ (fun j₁ => ?_) i₁
          · refine Fin.cases (fun h => absurd rfl h) (fun j₂ _ => ?_) i₂
            exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
              (Finset.mem_sdiff.mp (hAnR hx1)).2
                (Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ _, hx2⟩)
          · refine Fin.cases (fun _ => ?_)
              (fun j₂ h => hAd j₁ j₂ fun e => h (congrArg Fin.succ e)) i₂
            exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
              (Finset.mem_sdiff.mp (hAnR hx2)).2
                (Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ _, hx1⟩)
        · intro i₁ i₂ hne
          revert hne
          refine Fin.cases ?_ (fun j₁ => ?_) i₁
          · refine Fin.cases (fun h => absurd rfl h) (fun j₂ _ => ?_) i₂
            exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
              (Finset.mem_sdiff.mp (hBnR hx1)).2
                (Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ _, hx2⟩)
          · refine Fin.cases (fun _ => ?_)
              (fun j₂ h => hBd j₁ j₂ fun e => h (congrArg Fin.succ e)) i₂
            exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
              (Finset.mem_sdiff.mp (hBnR hx2)).2
                (Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ _, hx1⟩)
    rcases hpeel (2 * p) le_rfl with ⟨A, B, hAB, hAd, hBd⟩
    let Abar := (Finset.univ : Finset (Fin (2 * p))).biUnion A
    let Bbar := (Finset.univ : Finset (Fin (2 * p))).biUnion B
    have hAbar_sub : Abar ⊆ V₁ := Finset.biUnion_subset.mpr fun i _ => (hAB i).1
    have hBbar_sub : Bbar ⊆ V₂ := Finset.biUnion_subset.mpr fun i _ => (hAB i).2.1
    rcases off_diagonal_block_split E hp1 hs1 A B (fun i => (hAB i).2.2.1)
        (fun i => (hAB i).2.2.2.1) hAd hBd with
      ⟨hAbar_c, hBbar_c, ⟨U₁, hU₁, U₂, hU₂, hU₁c, hU₂c, hdoff⟩, _⟩
    set w := 2 * p * s
    by_cases hbar : edgeDensity E Abar Bbar ≤ (1 - ε / 4) * d₀
    · have hdAB : edgeDensity E Abar Bbar ≤ d₀ - (ε / 4 * d₀) := by linarith
      have hps1 : 1 ≤ p * s := Nat.mul_pos hp1 hs1
      have hrw : p * s ≤ w := by
        dsimp only [w]; rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by norm_num)
      rcases quadrant_density_increment E hV₁ hV₂ hAbar_sub hBbar_sub hAbar_c hBbar_c
          hps1 hrw (by omega) hdAB with
        ⟨W₁, hW₁, W₂, hW₂, hW₁c, hW₂c, hWd⟩
      refine ⟨W₁, hW₁, W₂, hW₂, hW₁c.trans hW₂c.symm, hW₁c ▸ hps_ge, le_trans ?_ hWd⟩
      have hrat : (1 / 8 : ℝ) ≤ (w : ℝ) ^ 2 / ((m : ℝ) ^ 2 - (w : ℝ) ^ 2) := by
        have hwm : (w : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : w < m)
        have hden : 0 < (m : ℝ) ^ 2 - (w : ℝ) ^ 2 := by
          nlinarith [show (0 : ℝ) ≤ (w : ℝ) by positivity]
        rw [div_le_div_iff₀ (by norm_num) hden]
        have : (m : ℝ) ^ 2 ≤ 9 * (w : ℝ) ^ 2 := by nlinarith [hqs_lb]
        linarith
      have := mul_le_mul_of_nonneg_right hrat (show 0 ≤ ε / 4 * d₀ by positivity)
      linarith
    · refine ⟨U₁, le_trans hU₁ hAbar_sub, U₂, le_trans hU₂ hBbar_sub,
        hU₁c.trans hU₂c.symm, hU₁c ▸ hps_ge, le_trans ?_ hdoff⟩
      have hdiag : (∑ i : Fin (2 * p), edgeDensity E (A i) (B i)) / (2 * (p : ℝ)) ≤ d₀ / 2 := by
        rw [div_le_iff₀ (by positivity)]
        calc ∑ i : Fin (2 * p), edgeDensity E (A i) (B i)
            ≤ ∑ _i : Fin (2 * p), d₀ / 2 := Finset.sum_le_sum fun i _ => (hAB i).2.2.2.2
          _ = d₀ / 2 * (2 * (p : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_mul, Nat.cast_ofNat]; ring
      have h2p1_pos : (0 : ℝ) < 2 * (p : ℝ) - 1 := by
        have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
        linarith
      rw [le_div_iff₀ h2p1_pos]
      have hbar_gt : (1 - ε / 4) * d₀ < edgeDensity E Abar Bbar := lt_of_not_ge hbar
      have hε2p : ε * (2 * (p : ℝ)) ≤ 1 := by linarith [(le_div_iff₀ hε0).mp h2p_ub]
      have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
      nlinarith

/-- One-step signed two-sided diagonal-peeling dichotomy for additive `ε`-regularity: for
`ε ∈ (0, 1 / 8]` and `|V₁| = |V₂| = m ≥ 64 / ε`, either `(V₁, V₂)` contains an `ε`-regular subpair
with `|U₁| = |U₂| ≥ m / 2` and `d(U₁, U₂) ≥ d(V₁, V₂) - ε / 2`, or it contains a subpair with
`|U₁| = |U₂| ≥ m / 12` and `d(U₁, U₂) ≥ d(V₁, V₂) + ε ^ 2 / 300`. -/
private lemma twosided_offdiag_algebra {p ε d₀ dbar ddiag : ℝ}
    (hε0 : 0 < ε) (h2p_nn : 0 ≤ 2 * p) (h2pε : 6 * p * ε ≤ 2)
    (hbar : dbar < d₀ + ε ^ 2 / 300) (hdiag : d₀ + ε / 2 ≤ ddiag) :
    2 * p * dbar - ddiag ≤ (d₀ - ε ^ 2 / 2) * (2 * p - 1) := by
  have h2pε' : 2 * p * ε ≤ 2 / 3 := by linarith
  have h1 : 2 * p * (dbar - d₀) ≤ 2 * p * (ε ^ 2 / 300) :=
    mul_le_mul_of_nonneg_left (by linarith) h2p_nn
  have h2 : 2 * p * (ε ^ 2 / 300) ≤ (1 / 450 : ℝ) * ε := by
    have := mul_le_mul_of_nonneg_right h2pε' (show 0 ≤ ε / 300 by linarith)
    linarith
  have h3 : (2 * p - 1) * (ε ^ 2 / 2) ≤ (1 / 3 : ℝ) * ε := by
    have ha : (2 * p - 1) * (ε ^ 2 / 2) ≤ 2 * p * (ε ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hb := mul_le_mul_of_nonneg_right h2pε' (show 0 ≤ ε / 2 by linarith)
    linarith
  linarith

private lemma twosided_quad_inc_algebra {m ps : ℕ} {d₀ ε : ℝ}
    (hm1 : 1 ≤ m) (hε0 : 0 < ε) (hpsm2 : ps ≤ m / 2) (hps_lb : (m : ℝ) / 12 ≤ (ps : ℝ)) :
    d₀ + ε ^ 2 / 300 ≤
      d₀ + ((ps : ℝ) ^ 2 / ((m : ℝ) ^ 2 - (ps : ℝ) ^ 2)) * (ε ^ 2 / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hps_ub : (ps : ℝ) ≤ (m : ℝ) / 2 := by
    have h1 : (ps : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := Nat.cast_le.mpr hpsm2
    have h2 : ((2 * (m / 2) : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.mul_div_le m 2)
    rw [Nat.cast_mul, Nat.cast_ofNat] at h2
    linarith
  have hps2_lb : ((m : ℝ) / 12) ^ 2 ≤ (ps : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hps_lb 2
  have hps2_ub : (ps : ℝ) ^ 2 ≤ ((m : ℝ) / 2) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg ps) hps_ub 2
  have hm2_pos : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
  have hden : 0 < (m : ℝ) ^ 2 - (ps : ℝ) ^ 2 := by linarith
  have hrat : (1 / 143 : ℝ) ≤ (ps : ℝ) ^ 2 / ((m : ℝ) ^ 2 - (ps : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) hden]; linarith
  have hmul := mul_le_mul_of_nonneg_right hrat (half_pos (sq_pos_of_pos hε0)).le
  have hsq0 : 0 ≤ ε ^ 2 := sq_nonneg ε
  linarith

private lemma twosided_peeling_step {n m : ℕ} (E : Finset (Fin n × Fin n))
    {V₁ V₂ : Finset (Fin n)} {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hV₁ : V₁.card = m) (hV₂ : V₂.card = m) (hm : 64 / ε ≤ (m : ℝ)) :
    (∃ U₁ ⊆ V₁, ∃ U₂ ⊆ V₂, U₁.card = U₂.card ∧ m / 2 ≤ U₁.card ∧
      edgeDensity E V₁ V₂ - ε / 2 ≤ edgeDensity E U₁ U₂ ∧ IsEpsRegular E ε U₁ U₂) ∨
    (∃ U₁ ⊆ V₁, ∃ U₂ ⊆ V₂, U₁.card = U₂.card ∧ m / 12 ≤ U₁.card ∧
      edgeDensity E V₁ V₂ + ε ^ 2 / 300 ≤ edgeDensity E U₁ U₂) := by
  by_cases hstop : (∃ U₁ ⊆ V₁, ∃ U₂ ⊆ V₂, U₁.card = U₂.card ∧ m / 2 ≤ U₁.card ∧
      edgeDensity E V₁ V₂ - ε / 2 ≤ edgeDensity E U₁ U₂ ∧ IsEpsRegular E ε U₁ U₂) ∨
    (∃ U₁ ⊆ V₁, ∃ U₂ ⊆ V₂, U₁.card = U₂.card ∧ m / 12 ≤ U₁.card ∧
      edgeDensity E V₁ V₂ + ε ^ 2 / 300 ≤ edgeDensity E U₁ U₂)
  · exact hstop
  · exfalso
    have hno1 : ¬ ∃ U₁ ⊆ V₁, ∃ U₂ ⊆ V₂, U₁.card = U₂.card ∧ m / 2 ≤ U₁.card ∧
        edgeDensity E V₁ V₂ - ε / 2 ≤ edgeDensity E U₁ U₂ ∧ IsEpsRegular E ε U₁ U₂ :=
      fun h => hstop (Or.inl h)
    have hno2 : ¬ ∃ U₁ ⊆ V₁, ∃ U₂ ⊆ V₂, U₁.card = U₂.card ∧ m / 12 ≤ U₁.card ∧
        edgeDensity E V₁ V₂ + ε ^ 2 / 300 ≤ edgeDensity E U₁ U₂ :=
      fun h => hstop (Or.inr h)
    set d₀ := edgeDensity E V₁ V₂
    set s : ℕ := Nat.ceil (ε * (m : ℝ) / 2)
    have hεm : (64 : ℝ) ≤ ε * (m : ℝ) := by linarith [(div_le_iff₀ hε0).mp hm]
    have hm_ge : 512 ≤ m := by
      have : (512 : ℝ) ≤ (m : ℝ) := le_trans (by rw [le_div_iff₀ hε0]; linarith) hm
      exact_mod_cast this
    have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    have hs_ge : ε * (m : ℝ) / 2 ≤ (s : ℝ) := Nat.le_ceil _
    have hs_le : (s : ℝ) ≤ (33 / 64 : ℝ) * (ε * (m : ℝ)) := by
      have := Nat.ceil_lt_add_one (show 0 ≤ ε * (m : ℝ) / 2 by positivity)
      linarith
    set q : ℕ := (m / 2) / s
    have hqs_le : q * s ≤ m / 2 := Nat.div_mul_le_self (m / 2) s
    have hq_ub : (q : ℝ) ≤ 1 / ε := by
      have h1 : (q : ℝ) * (s : ℝ) ≤ (m : ℝ) / 2 := by
        have hR : ((q * s : ℕ) : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hqs_le
        have hm2 : 2 * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.mul_div_le m 2
        push_cast at hR; linarith
      rw [le_div_iff₀ hε0]
      have hqm := mul_le_mul_of_nonneg_left hs_ge (Nat.cast_nonneg q)
      nlinarith only [h1, hqm, show (0 : ℝ) < (m : ℝ) from Nat.cast_pos.mpr (by omega)]
    -- Peel `q` signed blocks (each either `≤ d₀ - ε / 2` or `≥ d₀ + ε / 2`)
    have hpeel : ∀ k : ℕ, k ≤ q →
        ∃ (A B : Fin k → Finset (Fin n)) (sgn : Fin k → Bool),
          (∀ i, A i ⊆ V₁ ∧ B i ⊆ V₂ ∧ (A i).card = s ∧ (B i).card = s ∧
            (if sgn i then d₀ + ε / 2 ≤ edgeDensity E (A i) (B i)
             else edgeDensity E (A i) (B i) ≤ d₀ - ε / 2)) ∧
          (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (A i₁) (A i₂)) ∧
          (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) := by
      intro k
      induction k with
      | zero => exact fun _ => ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0,
          fun i => i.elim0, fun j => j.elim0⟩
      | succ l ih =>
        intro hl
        rcases ih (by omega) with ⟨A, B, sgn, hAB, hAd, hBd⟩
        let R₁ := V₁ \ Finset.univ.biUnion A
        let R₂ := V₂ \ Finset.univ.biUnion B
        have hR₁c : R₁.card = m - l * s := by
          rw [Finset.card_sdiff_of_subset (Finset.biUnion_subset.mpr fun i _ => (hAB i).1),
            hV₁, Finset.card_biUnion (fun i _ j _ h => hAd i j h)]
          simp [fun i => (hAB i).2.2.1]
        have hR₂c : R₂.card = m - l * s := by
          rw [Finset.card_sdiff_of_subset (Finset.biUnion_subset.mpr fun i _ => (hAB i).2.1),
            hV₂, Finset.card_biUnion (fun i _ j _ h => hBd i j h)]
          simp [fun i => (hAB i).2.2.2.1]
        have hls_le : l * s ≤ m / 2 := le_trans (Nat.mul_le_mul_right s (by omega)) hqs_le
        have hR_ge : m / 2 ≤ m - l * s := by omega
        have hsR : s ≤ R₁.card := by
          rw [hR₁c]
          have : 1 ≤ q := by
            have h1 : s ≤ m / 2 := by
              have hs_m : (s : ℝ) ≤ (33 / 512 : ℝ) * (m : ℝ) := by
                have := mul_le_mul_of_nonneg_right hε8 (Nat.cast_nonneg m); linarith
              have : (s : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by
                have : (m : ℝ) - 1 ≤ 2 * ((m / 2 : ℕ) : ℝ) := by
                  have hnat : m - 1 ≤ 2 * (m / 2) := by omega
                  have hR : ((m - 1 : ℕ) : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
                  rw [Nat.cast_sub (by omega), Nat.cast_one] at hR; exact hR
                have hmR : (512 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
                linarith
              exact_mod_cast this
            exact Nat.div_pos h1 hs1
          have := le_trans (Nat.mul_le_mul_right s this) hqs_le
          omega
        have hex_blk : ∃ (An Bn : Finset (Fin n)) (b : Bool),
            An ⊆ R₁ ∧ Bn ⊆ R₂ ∧ An.card = s ∧ Bn.card = s ∧
            (if b then d₀ + ε / 2 ≤ edgeDensity E An Bn
             else edgeDensity E An Bn ≤ d₀ - ε / 2) := by
          by_cases hlow : edgeDensity E R₁ R₂ ≤ d₀ - ε / 2
          · rcases exists_subpair_density_le E hs1 hsR hs1 (hR₂c ▸ hR₁c ▸ hsR) with
              ⟨An, hAn, Bn, hBn, hAnc, hBnc, hdle⟩
            exact ⟨An, Bn, false, hAn, hBn, hAnc, hBnc, le_trans hdle hlow⟩
          · have hhi_not : edgeDensity E R₁ R₂ < d₀ + ε / 2 := by
              by_contra hge
              have : ε ^ 2 / 300 ≤ ε / 2 := by nlinarith only [hε0, hε8]
              exact hno2 ⟨R₁, Finset.sdiff_subset, R₂, Finset.sdiff_subset,
                hR₁c.trans hR₂c.symm, by omega, by linarith⟩
            have hnot_reg : ¬ IsEpsRegular E ε R₁ R₂ := fun hr =>
              hno1 ⟨R₁, Finset.sdiff_subset, R₂, Finset.sdiff_subset, hR₁c.trans hR₂c.symm,
                hR₁c ▸ hR_ge, (not_le.mp hlow).le, hr⟩
            have hex_dev : ∃ A' ⊆ R₁, ∃ B' ⊆ R₂, s ≤ A'.card ∧ s ≤ B'.card ∧
                ε ≤ |edgeDensity E A' B' - edgeDensity E R₁ R₂| := by
              by_contra hno
              refine hnot_reg ⟨Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega),
                fun A' hA' B' hB' _ _ hA'c hB'c => ?_⟩
              have hmR : (m : ℝ) / 2 ≤ (R₁.card : ℝ) := by
                rw [hR₁c]
                have : (m : ℝ) ≤ 2 * ((m - l * s : ℕ) : ℝ) := by
                  exact_mod_cast (by omega : m ≤ 2 * (m - l * s))
                linarith
              have hsA : s ≤ A'.card := Nat.ceil_le.mpr (by
                have := mul_le_mul_of_nonneg_left hmR hε0.le; linarith)
              have hsB : s ≤ B'.card := Nat.ceil_le.mpr (by
                rw [hR₂c, ← hR₁c] at hB'c
                have := mul_le_mul_of_nonneg_left hmR hε0.le; linarith)
              exact not_le.mp fun hge => hno ⟨A', hA', B', hB', hsA, hsB, hge⟩
            rcases hex_dev with ⟨A', hA', B', hB', hsA, hsB, hdev⟩
            rcases le_abs.mp hdev with hpos | hneg
            · rcases exists_subpair_density_ge E hs1 hsA hs1 hsB with
                ⟨An, hAn, Bn, hBn, hAnc, hBnc, hdge⟩
              exact ⟨An, Bn, true, le_trans hAn hA', le_trans hBn hB', hAnc, hBnc,
                by simp; linarith⟩
            · rcases exists_subpair_density_le E hs1 hsA hs1 hsB with
                ⟨An, hAn, Bn, hBn, hAnc, hBnc, hdle⟩
              exact ⟨An, Bn, false, le_trans hAn hA', le_trans hBn hB', hAnc, hBnc,
                by simp; linarith⟩
        rcases hex_blk with ⟨An, Bn, b, hAnR, hBnR, hAnc, hBnc, hb⟩
        refine ⟨Fin.cases An A, Fin.cases Bn B, Fin.cases b sgn, ?_, ?_, ?_⟩
        · intro i; refine Fin.cases ?_ (fun j => hAB j) i
          exact ⟨le_trans hAnR Finset.sdiff_subset, le_trans hBnR Finset.sdiff_subset,
            hAnc, hBnc, hb⟩
        · intro i₁ i₂ hne
          revert hne
          refine Fin.cases ?_ (fun j₁ => ?_) i₁
          · refine Fin.cases (fun h => absurd rfl h) (fun j₂ _ => ?_) i₂
            exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
              (Finset.mem_sdiff.mp (hAnR hx1)).2
                (Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ _, hx2⟩)
          · refine Fin.cases (fun _ => ?_)
              (fun j₂ h => hAd j₁ j₂ fun e => h (congrArg Fin.succ e)) i₂
            exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
              (Finset.mem_sdiff.mp (hAnR hx2)).2
                (Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ _, hx1⟩)
        · intro i₁ i₂ hne
          revert hne
          refine Fin.cases ?_ (fun j₁ => ?_) i₁
          · refine Fin.cases (fun h => absurd rfl h) (fun j₂ _ => ?_) i₂
            exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
              (Finset.mem_sdiff.mp (hBnR hx1)).2
                (Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ _, hx2⟩)
          · refine Fin.cases (fun _ => ?_)
              (fun j₂ h => hBd j₁ j₂ fun e => h (congrArg Fin.succ e)) i₂
            exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
              (Finset.mem_sdiff.mp (hBnR hx2)).2
                (Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ _, hx1⟩)
    rcases hpeel q le_rfl with ⟨A, B, sgn, hAB, hAd, hBd⟩
    set qh : ℕ := (q + 1) / 2
    set p : ℕ := qh / 2
    have h2p_le_q : 2 * p ≤ q := by
      have hq_ge6 : 6 ≤ q := by
        have h1 : m / 2 < (q + 1) * s := by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hs1
        have hs_m : (s : ℝ) ≤ (33 / 512 : ℝ) * (m : ℝ) := by
          have := mul_le_mul_of_nonneg_right hε8 (Nat.cast_nonneg m); linarith
        by_contra hlt
        have hq5 : q ≤ 5 := by omega
        have h6s : (q + 1) * s ≤ 6 * s := Nat.mul_le_mul_right s (by omega)
        have hnat : m - 1 < 12 * s := by omega
        have hR : (m : ℝ) - 1 < 12 * (s : ℝ) := by
          have : ((m - 1 : ℕ) : ℝ) < ((12 * s : ℕ) : ℝ) := by exact_mod_cast hnat
          rw [Nat.cast_sub (by omega), Nat.cast_one] at this; push_cast at this; exact this
        have hmR : (512 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
        linarith
      omega
    have hp1 : 1 ≤ p := by
      have h1 : m / 2 < (q + 1) * s := by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hs1
      have hs_m : (s : ℝ) ≤ (33 / 512 : ℝ) * (m : ℝ) := by
        have := mul_le_mul_of_nonneg_right hε8 (Nat.cast_nonneg m); linarith
      have hq6 : 6 ≤ q := by
        by_contra hlt
        have h6s : (q + 1) * s ≤ 6 * s := Nat.mul_le_mul_right s (by omega)
        have hnat : m - 1 < 12 * s := by omega
        have hR : ((m - 1 : ℕ) : ℝ) < ((12 * s : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub (by omega), Nat.cast_one] at hR; push_cast at hR
        have hmR : (512 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
        linarith
      omega
    have h2p_ub : 2 * (p : ℝ) ≤ 2 / (3 * ε) := by
      have h1 : 4 * p ≤ q + 1 := by omega
      have h1R : 4 * (p : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast h1
      have h1ε : (1 : ℝ) ≤ 1 / (8 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
      have : (1 / ε + 1 / (8 * ε)) / 2 ≤ 2 / (3 * ε) := by
        have heq : (1 / ε + 1 / (8 * ε)) / 2 = 9 / (16 * ε) := by field_simp; ring
        rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have h2 : 2 * (p : ℝ) ≤ (1 / ε + 1 / (8 * ε)) / 2 := by linarith
      linarith
    have hps_lb : (m : ℝ) / 12 ≤ ((p * s : ℕ) : ℝ) := by
      have h1 : m / 2 < (q + 1) * s := by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hs1
      have h2 : q + 1 ≤ 4 * p + 3 := by omega
      have hs_m : (s : ℝ) ≤ (33 / 512 : ℝ) * (m : ℝ) := by
        have := mul_le_mul_of_nonneg_right hε8 (Nat.cast_nonneg m); linarith
      have hmR : (512 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      have hq7 : 7 ≤ q := by
        by_contra hlt
        have h7s : (q + 1) * s ≤ 7 * s := Nat.mul_le_mul_right s (by omega)
        have hnat : m - 1 < 14 * s := by omega
        have hR : ((m - 1 : ℕ) : ℝ) < ((14 * s : ℕ) : ℝ) := Nat.cast_lt.mpr hnat
        rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hR
        linarith
      have h11 : 2 * (q + 1) ≤ 11 * p := by omega
      have hmul : 2 * ((q + 1) * s) ≤ 11 * (p * s) := by
        have := Nat.mul_le_mul_right s h11
        rwa [mul_assoc 2, mul_assoc 11] at this
      have hnat : m - 1 < 11 * (p * s) := by omega
      have hR : ((m - 1 : ℕ) : ℝ) < ((11 * (p * s) : ℕ) : ℝ) := Nat.cast_lt.mpr hnat
      rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hR
      linarith
    have hps_ge : m / 12 ≤ p * s := by
      have : ((m / 12 : ℕ) : ℝ) ≤ (m : ℝ) / 12 := by
        have hR : 12 * ((m / 12 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.mul_div_le m 12
        linarith
      exact_mod_cast le_trans this hps_lb
    have h2ps_le : 2 * p * s ≤ m / 2 := le_trans (Nat.mul_le_mul_right s h2p_le_q) hqs_le
    -- Pigeonhole on `sgn : Fin q → Bool`: some sign `b` occurs at least `qh ≥ 2 * p` times
    let Pos := (Finset.univ : Finset (Fin q)).filter (fun i => sgn i = true)
    let Neg := (Finset.univ : Finset (Fin q)).filter (fun i => sgn i = false)
    have hPN : Pos.card + Neg.card = q := by
      simpa only [Pos, Neg, Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q)))
          (fun i => sgn i = true)
    have h2p_le_qh : 2 * p ≤ qh := Nat.mul_div_le qh 2
    rcases (by omega : 2 * p ≤ Neg.card ∨ 2 * p ≤ Pos.card) with hNeg | hPos
    · -- Majority MINUS blocks (`d(A i, B i) ≤ d₀ - ε / 2`)
      rcases Finset.exists_subset_card_eq hNeg with ⟨J, hJNeg, hJc⟩
      let emb : Fin (2 * p) ≃ J := (Fintype.equivFinOfCardEq (by simp [hJc])).symm
      let A' : Fin (2 * p) → Finset (Fin n) := fun i => A (emb i).1
      let B' : Fin (2 * p) → Finset (Fin n) := fun i => B (emb i).1
      have hAd' : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (A' i₁) (A' i₂) :=
        fun i₁ i₂ h => hAd _ _ fun e => h (emb.injective (Subtype.ext e))
      have hBd' : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (B' j₁) (B' j₂) :=
        fun j₁ j₂ h => hBd _ _ fun e => h (emb.injective (Subtype.ext e))
      have hminus : ∀ i, edgeDensity E (A' i) (B' i) ≤ d₀ - ε / 2 := fun i => by
        have hsi : sgn (emb i).1 = false := (Finset.mem_filter.mp (hJNeg (emb i).2)).2
        have := (hAB (emb i).1).2.2.2.2
        simpa [A', B', hsi] using this
      let Abar := (Finset.univ : Finset (Fin (2 * p))).biUnion A'
      let Bbar := (Finset.univ : Finset (Fin (2 * p))).biUnion B'
      have hAbar_sub : Abar ⊆ V₁ := Finset.biUnion_subset.mpr fun i _ => (hAB (emb i).1).1
      have hBbar_sub : Bbar ⊆ V₂ := Finset.biUnion_subset.mpr fun i _ => (hAB (emb i).1).2.1
      rcases off_diagonal_block_split E hp1 hs1 A' B'
          (fun i => (hAB (emb i).1).2.2.1) (fun i => (hAB (emb i).1).2.2.2.1) hAd' hBd' with
        ⟨hAc, hBc, ⟨U₁, hU₁, U₂, hU₂, hU₁c, hU₂c, hdoff⟩, _⟩
      by_cases hbar : edgeDensity E Abar Bbar ≤ d₀ - ε ^ 2 / 2
      · have hrw : p * s ≤ 2 * p * s := by
          rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by norm_num)
        have hwm2 : 2 * p * s ≤ m / 2 := le_trans (Nat.mul_le_mul_right s h2p_le_q) hqs_le
        rcases quadrant_density_increment E hV₁ hV₂ hAbar_sub hBbar_sub hAc hBc
            (Nat.mul_pos hp1 hs1) hrw (by omega) hbar with
          ⟨W₁, hW₁, W₂, hW₂, hW₁c, hW₂c, hWd⟩
        refine hno2 ⟨W₁, hW₁, W₂, hW₂, hW₁c.trans hW₂c.symm, hW₁c ▸ hps_ge, le_trans ?_ hWd⟩
        have hw_lb : (m : ℝ) / 6 ≤ ((2 * p * s : ℕ) : ℝ) := by
          push_cast at hps_lb ⊢; linarith
        have hden : 0 < (m : ℝ) ^ 2 - ((2 * p * s : ℕ) : ℝ) ^ 2 := by
          have hlt : ((2 * p * s : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 2 * p * s < m)
          nlinarith only [hlt, Nat.cast_nonneg (α := ℝ) (2 * p * s)]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; have hrat : (1 / 35 : ℝ) ≤
            ((2 * p * s : ℕ) : ℝ) ^ 2 / ((m : ℝ) ^ 2 - ((2 * p * s : ℕ) : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (by norm_num) hden]; nlinarith only [hw_lb, hm0]
        have := mul_le_mul_of_nonneg_right hrat (show 0 ≤ ε ^ 2 / 2 by positivity)
        have h300 : ε ^ 2 / 300 ≤ (1 / 35 : ℝ) * (ε ^ 2 / 2) := by
          have : 0 ≤ ε ^ 2 := sq_nonneg ε; linarith
        linarith
      · refine hno2 ⟨U₁, le_trans hU₁ hAbar_sub, U₂, le_trans hU₂ hBbar_sub,
          hU₁c.trans hU₂c.symm, hU₁c ▸ hps_ge, le_trans ?_ hdoff⟩
        have hdiag : (∑ i : Fin (2 * p), edgeDensity E (A' i) (B' i)) / (2 * (p : ℝ)) ≤
            d₀ - ε / 2 := by
          rw [div_le_iff₀ (by positivity)]
          calc ∑ i : Fin (2 * p), edgeDensity E (A' i) (B' i)
              ≤ ∑ _i : Fin (2 * p), (d₀ - ε / 2) := Finset.sum_le_sum fun i _ => hminus i
            _ = (d₀ - ε / 2) * (2 * (p : ℝ)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  Nat.cast_mul, Nat.cast_ofNat]; ring
        have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
        rw [le_div_iff₀ (by linarith)]
        have hbar_gt : d₀ - ε ^ 2 / 2 < edgeDensity E Abar Bbar := lt_of_not_ge hbar
        have h2pε : (2 * (p : ℝ)) * (3 * ε) ≤ 2 := (le_div_iff₀ (by positivity)).mp h2p_ub
        nlinarith only [hdiag, hp_ge1, hbar_gt, h2pε, hε0, sq_nonneg ε]
    · -- Majority PLUS blocks (`d(A i, B i) ≥ d₀ + ε / 2`)
      rcases Finset.exists_subset_card_eq hPos with ⟨J, hJPos, hJc⟩
      let emb : Fin (2 * p) ≃ J := (Fintype.equivFinOfCardEq (by simp [hJc])).symm
      let A' : Fin (2 * p) → Finset (Fin n) := fun i => A (emb i).1
      let B' : Fin (2 * p) → Finset (Fin n) := fun i => B (emb i).1
      have hAd' : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (A' i₁) (A' i₂) :=
        fun i₁ i₂ h => hAd _ _ fun e => h (emb.injective (Subtype.ext e))
      have hBd' : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (B' j₁) (B' j₂) :=
        fun j₁ j₂ h => hBd _ _ fun e => h (emb.injective (Subtype.ext e))
      have hplus : ∀ i, d₀ + ε / 2 ≤ edgeDensity E (A' i) (B' i) := fun i => by
        have hsi : sgn (emb i).1 = true := (Finset.mem_filter.mp (hJPos (emb i).2)).2
        have := (hAB (emb i).1).2.2.2.2
        simpa [A', B', hsi] using this
      let Abar := (Finset.univ : Finset (Fin (2 * p))).biUnion A'
      let Bbar := (Finset.univ : Finset (Fin (2 * p))).biUnion B'
      have hAbar_sub : Abar ⊆ V₁ := Finset.biUnion_subset.mpr fun i _ => (hAB (emb i).1).1
      have hBbar_sub : Bbar ⊆ V₂ := Finset.biUnion_subset.mpr fun i _ => (hAB (emb i).1).2.1
      rcases off_diagonal_block_split E hp1 hs1 A' B'
          (fun i => (hAB (emb i).1).2.2.1) (fun i => (hAB (emb i).1).2.2.2.1) hAd' hBd' with
        ⟨hAc, hBc, _, ⟨U₁, hU₁, U₂, hU₂, hU₁c, hU₂c, hdoff⟩⟩
      by_cases hbar : d₀ + ε ^ 2 / 300 ≤ edgeDensity E Abar Bbar
      · have hps_le : p * s ≤ 2 * p * s := by
          rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by norm_num)
        exact hno2 ⟨Abar, hAbar_sub, Bbar, hBbar_sub, hAc.trans hBc.symm,
          hAc ▸ le_trans hps_ge hps_le, hbar⟩
      · have hU_low : edgeDensity E U₁ U₂ ≤ d₀ - ε ^ 2 / 2 := by
          refine le_trans hdoff ?_
          have hdiag : d₀ + ε / 2 ≤
              (∑ i : Fin (2 * p), edgeDensity E (A' i) (B' i)) / (2 * (p : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]
            calc (d₀ + ε / 2) * (2 * (p : ℝ))
                = ∑ _i : Fin (2 * p), (d₀ + ε / 2) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    Nat.cast_mul, Nat.cast_ofNat]; ring
              _ ≤ ∑ i : Fin (2 * p), edgeDensity E (A' i) (B' i) :=
                  Finset.sum_le_sum fun i _ => hplus i
          have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
          rw [div_le_iff₀ (by linarith)]
          have hbar_lt : edgeDensity E Abar Bbar < d₀ + ε ^ 2 / 300 := lt_of_not_ge hbar
          have h2pε : 6 * (p : ℝ) * ε ≤ 2 := by
            have := (le_div_iff₀ (show (0 : ℝ) < 3 * ε by positivity)).mp h2p_ub
            linarith
          have h2p_nn : (0 : ℝ) ≤ 2 * (p : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg p)
          exact twosided_offdiag_algebra hε0 h2p_nn h2pε hbar_lt hdiag
        have hpsm2 : p * s ≤ m / 2 :=
          le_trans (Nat.mul_le_mul_right s (by omega : p ≤ q)) hqs_le
        have hpsm : p * s ≤ m - p * s := by omega
        rcases quadrant_density_increment E hV₁ hV₂ (le_trans hU₁ hAbar_sub)
            (le_trans hU₂ hBbar_sub) hU₁c hU₂c (Nat.mul_pos hp1 hs1) le_rfl hpsm hU_low with
          ⟨W₁, hW₁, W₂, hW₂, hW₁c, hW₂c, hWd⟩
        refine hno2 ⟨W₁, hW₁, W₂, hW₂, hW₁c.trans hW₂c.symm, hW₁c ▸ hps_ge, le_trans ?_ hWd⟩
        exact twosided_quad_inc_algebra (by omega) hε0 hpsm2 hps_lb

/-- **Matching Universal Lower Bound for One-Sided `(ε, d / 2)`-Dense Pairs**: for every `n ≥ 2`,
`d ∈ (0, 1]`, and `ε ∈ (0, 1 / 2)`, every `(n, n)`-bipartite graph `E` with `d(E) ≥ d` contains an
`(ε, d / 2)`-dense pair `(X, Y)` with
`|X| = |Y| ≥ max(⌊(1 / 2) * n * (min d (1 / 2)) ^ (400 / ε)⌋, ⌊log₂ n / (2 * log₂(2 / d))⌋)`
(sharpening `400 / ε` to `100 / ε` when `ε ≤ 1 / 8`, with `min d (1 / 2) = d` for `d ≤ 1 / 2`). -/
theorem exists_large_epsDense_pair (n : ℕ) (hn : 2 ≤ n) (d : ℝ) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (E : Finset (Fin n × Fin n))
    (hdE : d ≤ graphDensity E) :
    (∃ X Y : Finset (Fin n),
      IsEpsSigmaDense E ε (d / 2) X Y ∧ X.card = Y.card ∧
      max (Nat.floor ((1 / 2 : ℝ) * (n : ℝ) * (min d (1 / 2)) ^ (400 / ε)))
        (Nat.floor (Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (2 / d)))) ≤ X.card) ∧
    (ε ≤ 1 / 8 → ∃ X Y : Finset (Fin n),
      IsEpsSigmaDense E ε (d / 2) X Y ∧ X.card = Y.card ∧
      max (Nat.floor ((1 / 2 : ℝ) * (n : ℝ) * (min d (1 / 2)) ^ (100 / ε)))
        (Nat.floor (Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (2 / d)))) ≤ X.card) := by
  set db : ℝ := min d (1 / 2)
  have hdb0 : 0 < db := lt_min hd0 (by norm_num)
  have hdb_half : db ≤ 1 / 2 := min_le_right d (1 / 2)
  have hdb1 : db ≤ 1 := by linarith
  have hdb_d : db ≤ d := min_le_left d (1 / 2)
  have hcore : ∀ ε' : ℝ, 0 < ε' → ε' ≤ 1 / 8 →
      ∃ X Y : Finset (Fin n),
        IsEpsSigmaDense E ε' (d / 2) X Y ∧ X.card = Y.card ∧
        max (Nat.floor ((1 / 2 : ℝ) * (n : ℝ) * db ^ (100 / ε')))
          (Nat.floor (Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (2 / d)))) ≤ X.card := by
    intro ε' hε'0 hε'8
    rcases exists_complete_bipartite_zarankiewicz n hn d hd0 hd1 E hdE with
      ⟨XZ, YZ, hXZc, hYZc, _, _, _, _, hZdense⟩
    set mZ := max 1 (Nat.floor (Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (2 / d))))
    set mE := Nat.floor ((1 / 2 : ℝ) * (n : ℝ) * db ^ (100 / ε'))
    by_cases hcmp : mE ≤ mZ
    · refine ⟨XZ, YZ, hZdense ε' (d / 2) (by linarith), hXZc.trans hYZc.symm, ?_⟩
      rw [hXZc]
      exact max_le hcmp (le_max_right 1 _)
    · have hmE_ge2 : 2 ≤ mE := by
        have : 1 ≤ mZ := le_max_left _ _; omega
      have hiter : ∀ m : ℕ, m ≤ n →
          ∀ V₁ V₂ : Finset (Fin n), V₁.card = m → V₂.card = m →
          d ≤ edgeDensity E V₁ V₂ →
          (n : ℝ) * db ^ (96 / ε') ≤ (m : ℝ) * (edgeDensity E V₁ V₂) ^ (96 / ε') →
          ∃ X Y : Finset (Fin n),
            IsEpsSigmaDense E ε' (d / 2) X Y ∧ X.card = Y.card ∧ mE ≤ X.card := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih =>
          intro _ V₁ V₂ hV₁ hV₂ hdV hinv
          have hdV_le1 : (edgeDensity E V₁ V₂) ^ (96 / ε') ≤ 1 :=
            Real.rpow_le_one (edgeDensity_nonneg E V₁ V₂) (edgeDensity_le_one E V₁ V₂)
              (by positivity)
          have hm_lb : (n : ℝ) * db ^ (96 / ε') ≤ (m : ℝ) :=
            le_trans hinv (mul_le_of_le_one_right (Nat.cast_nonneg m) hdV_le1)
          have hm_ge32 : 32 / ε' ≤ (m : ℝ) := by
            have hmE_le : (4 : ℝ) ≤ (n : ℝ) * db ^ (100 / ε') := by
              have : (2 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) * db ^ (100 / ε') :=
                le_trans (by exact_mod_cast hmE_ge2) (Nat.floor_le (by positivity))
              linarith
            have hpow : db ^ (100 / ε') = db ^ (96 / ε') * db ^ (4 / ε') := by
              rw [← Real.rpow_add hdb0]; congr 1; ring
            have hd4 : db ^ (4 / ε') ≤ (2 : ℝ) ^ (-(4 / ε')) := by
              calc db ^ (4 / ε') ≤ (1 / 2 : ℝ) ^ (4 / ε') :=
                    Real.rpow_le_rpow hdb0.le hdb_half (by positivity)
                _ = (2 : ℝ) ^ (-(4 / ε')) := by
                    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
            have h1 : 4 * (2 : ℝ) ^ (4 / ε') ≤ (n : ℝ) * db ^ (96 / ε') := by
              have h2 : (4 : ℝ) ≤ (n : ℝ) * db ^ (96 / ε') * (2 : ℝ) ^ (-(4 / ε')) :=
                le_trans hmE_le (by
                  rw [hpow, ← mul_assoc]
                  exact mul_le_mul_of_nonneg_left hd4 (by positivity))
              have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (2 : ℝ) ^ (4 / ε') by positivity)
              rwa [mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero,
                mul_one] at this
            have h2pow : 8 / ε' ≤ (2 : ℝ) ^ (4 / ε') := by
              have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := le_trans (by norm_num) log_two_gt.le
              have hexp : 1 + (2 / ε') ^ 2 / 2 ≤ (2 : ℝ) ^ (4 / ε') := by
                rw [Real.rpow_def_of_pos (by norm_num)]
                refine le_trans ?_ (Real.exp_le_exp.mpr
                  (show 2 / ε' ≤ Real.log 2 * (4 / ε') by
                    have hm := mul_le_mul_of_nonneg_right hlog2 (show 0 ≤ 4 / ε' by positivity)
                    have : (1 / 2 : ℝ) * (4 / ε') = 2 / ε' := by ring
                    linarith))
                have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 / ε' by positivity) 3
                simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
                have : 0 ≤ 2 / ε' := by positivity
                norm_num at hs
                linarith
              have h1ε : (8 : ℝ) ≤ 1 / ε' := by rw [le_div_iff₀ hε'0]; linarith
              have hsq8 := mul_le_mul_of_nonneg_right h1ε (show 0 ≤ 1 / ε' by positivity)
              have e1 : 8 / ε' = 8 * (1 / ε') := by ring
              have e2 : (2 / ε') ^ 2 / 2 = 2 * (8 * (1 / ε')) +
                  2 * ((1 / ε') * (1 / ε') - 8 * (1 / ε')) := by ring
              have : 0 ≤ 1 / ε' := by positivity
              linarith
            have : 32 / ε' = 4 * (8 / ε') := by ring
            linarith
          rcases onesided_peeling_step E hε'0 hε'8 hV₁ hV₂ hm_ge32 (lt_of_lt_of_le hd0 hdV) with
            ⟨U₁, _, U₂, _, hUc, hUge, hUdense⟩ | ⟨U₁, _, U₂, _, hUc, hUge, hUinc⟩
          · refine ⟨U₁, U₂, isEpsSigmaDense_mono hUdense le_rfl (by linarith), hUc, ?_⟩
            have hfl : mE ≤ m / 2 := by
              have h1 : (1 / 2 : ℝ) * (n : ℝ) * db ^ (100 / ε') ≤ (m : ℝ) / 2 := by
                have hd_le : db ^ (100 / ε') ≤ db ^ (96 / ε') :=
                  Real.rpow_le_rpow_of_exponent_ge hdb0 hdb1
                    (div_le_div_of_nonneg_right (by norm_num) hε'0.le)
                have := mul_le_mul_of_nonneg_left hd_le (Nat.cast_nonneg n)
                linarith
              have h2 : mE ≤ Nat.floor ((m : ℝ) / 2) := Nat.floor_mono h1
              have h3 : Nat.floor ((m : ℝ) / 2) = m / 2 := by
                refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
                · have hR : 2 * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.mul_div_le m 2
                  linarith
                · have hnat : m < 2 * (m / 2 + 1) := by omega
                  have hR : (m : ℝ) < 2 * (((m / 2 : ℕ) : ℝ) + 1) := by
                    have : (m : ℝ) < ((2 * (m / 2 + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
                    push_cast at this; linarith
                  linarith
              rwa [h3] at h2
            exact le_trans hfl hUge
          · -- Recurse on `(U₁, U₂)` with strictly smaller size `m' = U₁.card ≤ m`
            -- First shrink to exact `m' = m / 6` (preserving `d(W₁, W₂) ≥ d(U₁, U₂)`) so `m' < m`!
            have hm6_pos : 1 ≤ m / 6 := by
              have : (256 : ℝ) ≤ (m : ℝ) :=
                le_trans (by rw [le_div_iff₀ hε'0]; linarith) hm_ge32
              have : 256 ≤ m := by exact_mod_cast this
              omega
            rcases exists_subpair_density_ge E hm6_pos hUge hm6_pos (hUc ▸ hUge) with
              ⟨W₁, _, W₂, _, hW₁c, hW₂c, hWd⟩
            have hdW : (1 + ε' / 32) * edgeDensity E V₁ V₂ ≤ edgeDensity E W₁ W₂ :=
              le_trans hUinc hWd
            have hm6_lt : m / 6 < m := by omega
            have hm6_lb : (m : ℝ) / 7 ≤ ((m / 6 : ℕ) : ℝ) := by
              have hm256 : 256 ≤ m := by
                exact_mod_cast le_trans (by rw [le_div_iff₀ hε'0]; linarith : (256 : ℝ) ≤ 32 / ε')
                  hm_ge32
              have hnat : m ≤ 7 * (m / 6) := by omega
              have hR : (m : ℝ) ≤ 7 * ((m / 6 : ℕ) : ℝ) := by exact_mod_cast hnat
              linarith
            have hstep_factor : (1 : ℝ) ≤ (1 / 7 : ℝ) * (1 + ε' / 32) ^ (96 / ε') := by
              have hbase : (7 : ℝ) ≤ (1 + ε' / 32) ^ (96 / ε') := by
                rw [Real.rpow_def_of_pos (by positivity)]
                have hlog : (31 / 32 : ℝ) * (ε' / 32) ≤ Real.log (1 + ε' / 32) := by
                  have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 + ε' / 32)⁻¹ by positivity)
                  rw [Real.log_inv] at h1
                  have h2 : 1 - (1 + ε' / 32)⁻¹ = (ε' / 32) / (1 + ε' / 32) := by field_simp; ring
                  have h3 : (31 / 32 : ℝ) * (ε' / 32) ≤ (ε' / 32) / (1 + ε' / 32) := by
                    rw [le_div_iff₀ (by positivity)]
                    nlinarith [sq_nonneg ε']
                  linarith
                have hexp : (2 : ℝ) ≤ Real.log (1 + ε' / 32) * (96 / ε') := by
                  have := mul_le_mul_of_nonneg_right hlog (show 0 ≤ 96 / ε' by positivity)
                  have hsimp : (31 / 32 : ℝ) * (ε' / 32) * (96 / ε') = 93 / 32 := by
                    field_simp; ring
                  linarith
                have he2 : (7 : ℝ) ≤ Real.exp 2 := by
                  have he1 : (2.7 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) exp_one_gt.le
                  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
                    rw [← Real.exp_add]; norm_num
                  nlinarith
                exact le_trans he2 (Real.exp_le_exp.mpr hexp)
              linarith
            have hinv' : (n : ℝ) * db ^ (96 / ε') ≤
                ((m / 6 : ℕ) : ℝ) * (edgeDensity E W₁ W₂) ^ (96 / ε') := by
              refine le_trans hinv ?_
              calc (m : ℝ) * (edgeDensity E V₁ V₂) ^ (96 / ε')
                  ≤ (m : ℝ) * ((1 / 7 : ℝ) * (1 + ε' / 32) ^ (96 / ε')) *
                      (edgeDensity E V₁ V₂) ^ (96 / ε') :=
                    mul_le_mul_of_nonneg_right
                      (le_mul_of_one_le_right (Nat.cast_nonneg m) hstep_factor)
                      (Real.rpow_nonneg (edgeDensity_nonneg _ _ _) _)
                _ = (m : ℝ) / 7 * ((1 + ε' / 32) * edgeDensity E V₁ V₂) ^ (96 / ε') := by
                    rw [Real.mul_rpow (by positivity) (edgeDensity_nonneg _ _ _)]; ring
                _ ≤ ((m / 6 : ℕ) : ℝ) * (edgeDensity E W₁ W₂) ^ (96 / ε') :=
                    mul_le_mul hm6_lb
                      (Real.rpow_le_rpow (mul_nonneg (by positivity) (edgeDensity_nonneg _ _ _))
                        hdW (by positivity))
                      (Real.rpow_nonneg (mul_nonneg (by positivity) (edgeDensity_nonneg _ _ _)) _)
                      (Nat.cast_nonneg _)
            have hdW_ge : d ≤ edgeDensity E W₁ W₂ :=
              le_trans hdV (le_trans
                (le_mul_of_one_le_left (edgeDensity_nonneg _ _ _) (by linarith)) hdW)
            exact ih (m / 6) hm6_lt (by omega) W₁ W₂ hW₁c hW₂c hdW_ge hinv'
      rcases hiter n le_rfl Finset.univ Finset.univ (by simp) (by simp) hdE
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hdb0.le (le_trans hdb_d hdE) (by positivity))
            (Nat.cast_nonneg n)) with
        ⟨X, Y, hXY, hXc, hmE_X⟩
      refine ⟨X, Y, hXY, hXc, max_le hmE_X (le_trans (le_max_right 1 _) (by omega))⟩
  refine ⟨?_, fun hε8 => hcore ε hε0 hε8⟩
  rcases hcore (ε / 4) (by linarith) (by linarith) with ⟨X, Y, hXY, hXc, hge⟩
  have heq : 100 / (ε / 4) = 400 / ε := by ring
  rw [heq] at hge
  exact ⟨X, Y, isEpsSigmaDense_mono hXY (by linarith) le_rfl, hXc, hge⟩

/-- **Matching Universal Lower Bound for Two-Sided Additive `ε`-Regular Pairs**: for every `n ≥ 2`,
`d ∈ (0, 1]`, and `ε ∈ (0, 1 / 2)`, every `(n, n)`-bipartite graph `E` with `d(E) ≥ d` contains a
standard `ε`-regular pair `(X, Y)` with `d(X, Y) ≥ d - ε / 2` and
`|X| = |Y| ≥ max(⌊(1 / 2) * n * 2 ^ (-20000 / ε ^ 2)⌋, ⌊log₂ n / (2 * log₂(2 / d))⌋)`
(and with exponent `-1201 / ε ^ 2` whenever `ε ≤ 1 / 8`). -/
theorem exists_large_epsRegular_pair (n : ℕ) (hn : 2 ≤ n) (d : ℝ) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (E : Finset (Fin n × Fin n))
    (hdE : d ≤ graphDensity E) :
    (∃ X Y : Finset (Fin n),
      IsEpsRegular E ε X Y ∧ d - ε / 2 ≤ edgeDensity E X Y ∧ X.card = Y.card ∧
      max (Nat.floor ((1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (-(20000 : ℝ) / ε ^ 2)))
        (Nat.floor (Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (2 / d)))) ≤ X.card) ∧
    (ε ≤ 1 / 8 → ∃ X Y : Finset (Fin n),
      IsEpsRegular E ε X Y ∧ d - ε / 2 ≤ edgeDensity E X Y ∧ X.card = Y.card ∧
      max (Nat.floor ((1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (-(1201 : ℝ) / ε ^ 2)))
        (Nat.floor (Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (2 / d)))) ≤ X.card) := by
  have hcore : ∀ ε' : ℝ, 0 < ε' → ε' ≤ 1 / 8 →
      ∃ X Y : Finset (Fin n),
        IsEpsRegular E ε' X Y ∧ d - ε' / 2 ≤ edgeDensity E X Y ∧ X.card = Y.card ∧
        max (Nat.floor ((1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (-(1201 : ℝ) / ε' ^ 2)))
          (Nat.floor (Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (2 / d)))) ≤ X.card := by
    intro ε' hε'0 hε'8
    rcases exists_complete_bipartite_zarankiewicz n hn d hd0 hd1 E hdE with
      ⟨XZ, YZ, hXZc, hYZc, _, _, hdZ, hZreg, _⟩
    set mZ := max 1 (Nat.floor (Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (2 / d))))
    set mE := Nat.floor ((1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (-(1201 : ℝ) / ε' ^ 2))
    by_cases hcmp : mE ≤ mZ
    · refine ⟨XZ, YZ, hZreg ε' hε'0, by linarith, hXZc.trans hYZc.symm, ?_⟩
      rw [hXZc]; exact max_le hcmp (le_max_right 1 _)
    · have hmE_ge1 : 1 ≤ mE := by have : 1 ≤ mZ := le_max_left _ _; omega
      have hiter : ∀ m : ℕ, m ≤ n →
          ∀ V₁ V₂ : Finset (Fin n), V₁.card = m → V₂.card = m →
          d ≤ edgeDensity E V₁ V₂ →
          (n : ℝ) * (2 : ℝ) ^ (-(1200 : ℝ) / ε' ^ 2) ≤
            (m : ℝ) * (2 : ℝ) ^ (-(1200 : ℝ) * (1 - edgeDensity E V₁ V₂) / ε' ^ 2) →
          ∃ X Y : Finset (Fin n),
            IsEpsRegular E ε' X Y ∧ d - ε' / 2 ≤ edgeDensity E X Y ∧
            X.card = Y.card ∧ mE ≤ X.card := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih =>
          intro hmn V₁ V₂ hV₁ hV₂ hdV hinv
          have hpow_le1 : (2 : ℝ) ^ (-(1200 : ℝ) * (1 - edgeDensity E V₁ V₂) / ε' ^ 2) ≤ 1 := by
            refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
            exact div_nonpos_of_nonpos_of_nonneg
              (by linarith [edgeDensity_le_one E V₁ V₂]) (sq_nonneg ε')
          have hm_lb : (n : ℝ) * (2 : ℝ) ^ (-(1200 : ℝ) / ε' ^ 2) ≤ (m : ℝ) :=
            le_trans hinv (mul_le_of_le_one_right (Nat.cast_nonneg m) hpow_le1)
          have hm_ge64 : 64 / ε' ≤ (m : ℝ) := by
            have h2le : (2 : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (-(1201 : ℝ) / ε' ^ 2) := by
              have hmER : (1 : ℝ) ≤ (mE : ℝ) := by exact_mod_cast hmE_ge1
              have : (1 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (-(1201 : ℝ) / ε' ^ 2) :=
                le_trans hmER (Nat.floor_le (by positivity))
              linarith
            have hsplit : (2 : ℝ) ^ (-(1201 : ℝ) / ε' ^ 2) =
                (2 : ℝ) ^ (-(1200 : ℝ) / ε' ^ 2) * (2 : ℝ) ^ (-(1 : ℝ) / ε' ^ 2) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
            have h1 : 2 * (2 : ℝ) ^ (1 / ε' ^ 2) ≤ (m : ℝ) := by
              rw [hsplit] at h2le
              have := mul_le_mul_of_nonneg_right h2le
                (show 0 ≤ (2 : ℝ) ^ (1 / ε' ^ 2) by positivity)
              have hcan : (2 : ℝ) ^ (-(1 : ℝ) / ε' ^ 2) * (2 : ℝ) ^ (1 / ε' ^ 2) = 1 := by
                rw [← Real.rpow_add (by norm_num),
                  show -(1 : ℝ) / ε' ^ 2 + 1 / ε' ^ 2 = 0 by ring, Real.rpow_zero]
              have hassoc : (n : ℝ) * ((2 : ℝ) ^ (-(1200 : ℝ) / ε' ^ 2) *
                  (2 : ℝ) ^ (-(1 : ℝ) / ε' ^ 2)) * (2 : ℝ) ^ (1 / ε' ^ 2) =
                  (n : ℝ) * (2 : ℝ) ^ (-(1200 : ℝ) / ε' ^ 2) *
                  ((2 : ℝ) ^ (-(1 : ℝ) / ε' ^ 2) * (2 : ℝ) ^ (1 / ε' ^ 2)) := by ring
              rw [hassoc, hcan, mul_one] at this
              exact le_trans this hm_lb
            have hpow64 : 32 / ε' ≤ (2 : ℝ) ^ (1 / ε' ^ 2) := by
              have hu : (8 : ℝ) ≤ 1 / ε' := by rw [le_div_iff₀ hε'0]; linarith
              rw [Real.rpow_def_of_pos (by norm_num)]
              have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 :=
                le_trans (by norm_num) log_two_gt.le
              have h2 : (1 / 2 : ℝ) * (1 / ε') ^ 2 ≤ Real.log 2 * (1 / ε' ^ 2) := by
                rw [one_div_pow]
                exact mul_le_mul_of_nonneg_right hlog2 (by positivity)
              have h4 : 32 * (1 / ε') ≤ Real.exp ((1 / 2 : ℝ) * (1 / ε') ^ 2) := by
                set v : ℝ := (1 / 2 : ℝ) * (1 / ε') ^ 2
                have hv0 : 0 ≤ v := by positivity
                have hs := Real.sum_le_exp_of_nonneg hv0 3
                simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
                norm_num at hs
                have hu2 : 8 * (1 / ε') ≤ (1 / ε') ^ 2 := by
                  rw [sq]; exact mul_le_mul_of_nonneg_right hu (by positivity)
                have hu3 : 64 * (1 / ε') ≤ (1 / ε') ^ 3 := by
                  have := mul_le_mul_of_nonneg_left hu2 (show (0 : ℝ) ≤ 8 by norm_num)
                  have h2' := mul_le_mul_of_nonneg_right hu (sq_nonneg (1 / ε'))
                  linarith
                have hu4 : 512 * (1 / ε') ≤ (1 / ε') ^ 4 := by
                  have := mul_le_mul_of_nonneg_right hu (show 0 ≤ (1 / ε') ^ 3 by positivity)
                  linarith
                have hv2 : v ^ 2 / 2 = (1 / 8 : ℝ) * (1 / ε') ^ 4 := by dsimp only [v]; ring
                linarith
              rw [show 32 / ε' = 32 * (1 / ε') by ring]
              exact le_trans h4 (Real.exp_le_exp.mpr h2)
            have : 64 / ε' = 2 * (32 / ε') := by ring
            linarith
          rcases twosided_peeling_step E hε'0 hε'8 hV₁ hV₂ hm_ge64 with
            ⟨U₁, _, U₂, _, hUc, hUge, hdU, hUreg⟩ | ⟨U₁, _, U₂, _, hUc, hUge, hUinc⟩
          · refine ⟨U₁, U₂, hUreg, by linarith, hUc, ?_⟩
            have h1 : (1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (-(1201 : ℝ) / ε' ^ 2) ≤ (m : ℝ) / 2 := by
              have hle : (2 : ℝ) ^ (-(1201 : ℝ) / ε' ^ 2) ≤ (2 : ℝ) ^ (-(1200 : ℝ) / ε' ^ 2) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε'))
              have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)
              linarith
            have h2 : mE ≤ Nat.floor ((m : ℝ) / 2) := Nat.floor_mono h1
            have h3 : Nat.floor ((m : ℝ) / 2) ≤ m / 2 := by
              by_contra hgt
              have hge1 : m / 2 + 1 ≤ Nat.floor ((m : ℝ) / 2) := by omega
              have hle2 : (((m / 2 + 1 : ℕ) : ℝ)) ≤ (m : ℝ) / 2 :=
                le_trans (by exact_mod_cast hge1) (Nat.floor_le (by positivity))
              have hnat : m < 2 * (m / 2 + 1) := by omega
              have hR : (m : ℝ) < 2 * (((m / 2 + 1 : ℕ) : ℝ)) := by exact_mod_cast hnat
              linarith
            exact le_trans (le_trans h2 h3) hUge
          · have hm512 : 512 ≤ m := by
              exact_mod_cast le_trans (by rw [le_div_iff₀ hε'0]; linarith : (512 : ℝ) ≤ 64 / ε')
                hm_ge64
            rcases exists_subpair_density_ge E (by omega : 1 ≤ m / 12) hUge (by omega)
                (hUc ▸ hUge) with ⟨W₁, _, W₂, _, hW₁c, hW₂c, hWd⟩
            have hdW : edgeDensity E V₁ V₂ + ε' ^ 2 / 300 ≤ edgeDensity E W₁ W₂ :=
              le_trans hUinc hWd
            have hm12_lb : (m : ℝ) / 16 ≤ ((m / 12 : ℕ) : ℝ) := by
              have hnat : m ≤ 16 * (m / 12) := by omega
              have hR : (m : ℝ) ≤ 16 * ((m / 12 : ℕ) : ℝ) := by exact_mod_cast hnat
              linarith
            have hinv' : (n : ℝ) * (2 : ℝ) ^ (-(1200 : ℝ) / ε' ^ 2) ≤
                ((m / 12 : ℕ) : ℝ) *
                  (2 : ℝ) ^ (-(1200 : ℝ) * (1 - edgeDensity E W₁ W₂) / ε' ^ 2) := by
              refine le_trans hinv ?_
              have hexp_eq : (2 : ℝ) ^ (-(1200 : ℝ) * (1 - edgeDensity E V₁ V₂) / ε' ^ 2) =
                  (1 / 16 : ℝ) *
                    (2 : ℝ) ^ (-(1200 : ℝ) *
                      (1 - (edgeDensity E V₁ V₂ + ε' ^ 2 / 300)) / ε' ^ 2) := by
                have h16 : (1 / 16 : ℝ) = (2 : ℝ) ^ (-(4 : ℝ)) := by norm_num
                rw [h16, ← Real.rpow_add (by norm_num)]
                congr 1
                have hne : ε' ^ 2 ≠ 0 := pow_ne_zero 2 hε'0.ne'
                field_simp; ring
              have hpow_mono :
                  (2 : ℝ) ^ (-(1200 : ℝ) *
                    (1 - (edgeDensity E V₁ V₂ + ε' ^ 2 / 300)) / ε' ^ 2) ≤
                  (2 : ℝ) ^ (-(1200 : ℝ) * (1 - edgeDensity E W₁ W₂) / ε' ^ 2) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  (div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε'))
              rw [hexp_eq, ← mul_assoc]
              have : (m : ℝ) * (1 / 16 : ℝ) = (m : ℝ) / 16 := by ring
              rw [this]
              exact mul_le_mul hm12_lb hpow_mono (by positivity) (by positivity)
            exact ih (m / 12) (by omega) (by omega) W₁ W₂ hW₁c hW₂c
              (by linarith [sq_nonneg ε']) hinv'
      have hinit : (n : ℝ) * (2 : ℝ) ^ (-(1200 : ℝ) / ε' ^ 2) ≤
          (n : ℝ) * (2 : ℝ) ^ (-(1200 : ℝ) * (1 - graphDensity E) / ε' ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (div_le_div_of_nonneg_right (by linarith [edgeDensity_nonneg E Finset.univ Finset.univ])
              (sq_nonneg ε')))
          (Nat.cast_nonneg n)
      rcases hiter n le_rfl Finset.univ Finset.univ (by simp) (by simp) hdE hinit with
        ⟨X, Y, hXY, hdXY, hXc, hmE_X⟩
      exact ⟨X, Y, hXY, hdXY, hXc, max_le hmE_X (le_trans (le_max_right 1 _) (by omega))⟩
  refine ⟨?_, fun hε8 => hcore ε hε0 hε8⟩
  rcases hcore (ε / 4) (by linarith) (by linarith) with ⟨X, Y, hXY, hdXY, hXc, hge⟩
  have hle : (2 : ℝ) ^ (-(20000 : ℝ) / ε ^ 2) ≤ (2 : ℝ) ^ (-(1201 : ℝ) / (ε / 4) ^ 2) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : -(1201 : ℝ) / (ε / 4) ^ 2 = -(19216 : ℝ) / ε ^ 2 := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε)
  have hfl : Nat.floor ((1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (-(20000 : ℝ) / ε ^ 2)) ≤
      Nat.floor ((1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (-(1201 : ℝ) / (ε / 4) ^ 2)) :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hle (by positivity))
  exact ⟨X, Y, isEpsRegular_mono hXY (by linarith), by linarith, hXc,
    le_trans (max_le_max hfl le_rfl) hge⟩

/-- **Complete Two-Regime Phase Transition for `fDense(n, ε, 1 / 2)` and Exact Sub-Logarithmic
`Θ(log₂ n)` Collapse for `fReg(n, ε, 1 / 2)`**:
1. Uniformly for all `n ≥ 16` and all `ε ∈ (0, 1 / 2)`, `fDense(n, ε, 1 / 2)` is sandwiched between
   `max(⌊(1 / 2) * n * 2 ^ (-400 / ε)⌋, ⌊(1 / 4) * log₂ n⌋)` and
   `max(⌊6 * n * 2 ^ (-1 / (2500 * ε))⌋, ⌈5620 * log₂ n⌉)` (with `-100 / ε` for `ε ≤ 1 / 8`).
2. Uniformly for all `n ≥ 16` and all `0 < ε ≤ 1 / (2500 * log₂ n)` (covering both
   `ε = (log n) ^ (-K)` for every `K > 1` and `ε = n ^ (-α)` for every `α > 0`), both `fReg` and
   `fDense` collapse to `Θ(log₂ n)`:
   `⌊(1 / 4) * log₂ n⌋ ≤ fReg(n, ε, 1 / 2) ≤ fDense(n, ε, 1 / 2) ≤ ⌈5620 * log₂ n⌉`.
3. On the critical curve `ε = γ / log₂ n` (`n ≥ 16`, `0 < γ < (1 / 2) * log₂ n`), `fDense` exhibits
   genuine intermediate power-law scaling `n ^ (1 - Θ(1 / γ))`:
   `⌊(1 / 2) * n ^ (1 - 400 / γ)⌋ ≤ fDense(n, ε, 1 / 2)` and
   `fDense(n, ε, 1 / 2) ≤ max(⌊6 * n ^ (1 - 1 / (2500 * γ))⌋, ⌈5620 * log₂ n⌉)`. -/
theorem fDense_and_fReg_phase_transition :
    (∀ (n : ℕ), 16 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      max (Nat.floor ((1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (-(400 : ℝ) / ε)))
        (Nat.floor (Real.logb 2 (n : ℝ) / 4)) ≤ fDense n ε (1 / 2) ∧
      fDense n ε (1 / 2) ≤
        max (Nat.floor (6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε))))
          (Nat.ceil (5620 * Real.logb 2 (n : ℝ)))) ∧
    (∀ (n : ℕ), 16 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (2500 * Real.logb 2 (n : ℝ)) →
      Nat.floor (Real.logb 2 (n : ℝ) / 4) ≤ fReg n ε (1 / 2) ∧
      fReg n ε (1 / 2) ≤ Nat.ceil (5620 * Real.logb 2 (n : ℝ)) ∧
      Nat.floor (Real.logb 2 (n : ℝ) / 4) ≤ fDense n ε (1 / 2) ∧
      fDense n ε (1 / 2) ≤ Nat.ceil (5620 * Real.logb 2 (n : ℝ))) ∧
    (∀ (n : ℕ), 16 ≤ n → ∀ γ : ℝ, 0 < γ → γ < Real.logb 2 (n : ℝ) / 2 →
      let ε : ℝ := γ / Real.logb 2 (n : ℝ)
      Nat.floor ((1 / 2 : ℝ) * (n : ℝ) ^ (1 - 400 / γ)) ≤ fDense n ε (1 / 2) ∧
      fDense n ε (1 / 2) ≤
        max (Nat.floor (6 * (n : ℝ) ^ (1 - 1 / (2500 * γ))))
          (Nat.ceil (5620 * Real.logb 2 (n : ℝ)))) := by
  have hlogb4 : Real.logb 2 (2 / (1 / 2 : ℝ)) = 2 := by
    rw [show (2 : ℝ) / (1 / 2) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, Nat.cast_ofNat, mul_one]
  have hh0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hpart1 : ∀ (n : ℕ), 16 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      max (Nat.floor ((1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (-(400 : ℝ) / ε)))
        (Nat.floor (Real.logb 2 (n : ℝ) / 4)) ≤ fDense n ε (1 / 2) ∧
      fDense n ε (1 / 2) ≤
        max (Nat.floor (6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε))))
          (Nat.ceil (5620 * Real.logb 2 (n : ℝ))) := by
    intro n hn ε hε0 hε1
    have hmn : max (Nat.floor ((1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (-(400 : ℝ) / ε)))
        (Nat.floor (Real.logb 2 (n : ℝ) / 4)) ≤ n := by
      refine max_le ?_ ?_
      · refine Nat.floor_le_of_le ?_
        have h1 : (2 : ℝ) ^ (-(400 : ℝ) / ε) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos one_le_two
            (div_nonpos_of_nonpos_of_nonneg (by norm_num) hε0.le)
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1 / 2 : ℝ) * (n : ℝ) by positivity)
        linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
      · refine Nat.floor_le_of_le ?_
        have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : Real.log (n : ℝ) ≤ (n : ℝ) := (Real.log_le_sub_one_of_pos hn0).trans (by linarith)
        have h2 : (0 : ℝ) < Real.log 2 * 4 := mul_pos (Real.log_pos one_lt_two) (by norm_num)
        have h3 : (1 : ℝ) ≤ Real.log 2 * 4 := by linarith [log_two_gt]
        rw [Real.logb, div_div, div_le_iff₀ h2]
        exact h1.trans (le_mul_of_one_le_right hn0.le h3)
    have hlb : max (Nat.floor ((1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (-(400 : ℝ) / ε)))
        (Nat.floor (Real.logb 2 (n : ℝ) / 4)) ≤ fDense n ε (1 / 2) := by
      refine le_fDense_of_forall hmn fun E hdE => ?_
      rcases (exists_large_epsDense_pair n (by omega) (1 / 2) hh0 (by norm_num)
          ε hε0 hε1 E hdE).1 with ⟨X, Y, hXY, hXc, hge⟩
      have hrw1 : (1 / 2 : ℝ) ^ (400 / ε) = (2 : ℝ) ^ (-(400 : ℝ) / ε) := by
        rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_div]
      have hrw2 : Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (2 / (1 / 2 : ℝ))) =
          Real.logb 2 (n : ℝ) / 4 := by rw [hlogb4, show (2 : ℝ) * 2 = 4 by norm_num]
      rw [min_self, hrw1, hrw2] at hge
      exact ⟨X, Y, hXY, hge, hXc ▸ hge⟩
    have hub : fDense n ε (1 / 2) ≤
        max (Nat.floor (6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε))))
          (Nat.ceil (5620 * Real.logb 2 (n : ℝ))) := by
      rcases exists_dense_no_large_holeFree n (by omega) ε hε0 hε1 with ⟨E, hdE, _, hsd, _⟩
      refine fDense_le_of_exists E hdE fun X Y hXY => hsd X Y (1 / 4) (by norm_num) ?_
      exact (show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num) ▸ hXY
    exact ⟨hlb, hub⟩
  refine ⟨hpart1, ?_, ?_⟩
  · intro n hn ε hε0 hε_sub
    have hlogb_ge4 : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
        _ ≤ Real.logb 2 (n : ℝ) :=
            Real.logb_le_logb_of_le one_lt_two (by norm_num)
              (by exact_mod_cast hn)
    have hε_small : ε ≤ 1 / 10000 :=
      le_trans hε_sub (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
    have hcollapse : max (Nat.floor (6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε))))
        (Nat.ceil (5620 * Real.logb 2 (n : ℝ))) = Nat.ceil (5620 * Real.logb 2 (n : ℝ)) := by
      refine max_eq_right ?_
      have hpow : (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε)) ≤ ((n : ℝ))⁻¹ := by
        have hexp : -(1 : ℝ) / (2500 * ε) ≤ -Real.logb 2 (n : ℝ) := by
          have : Real.logb 2 (n : ℝ) ≤ 1 / (2500 * ε) := by
            rw [le_div_iff₀ (by positivity)]
            have hsub := (le_div_iff₀ (by positivity)).mp hε_sub
            linarith only [hsub]
          rwa [neg_div, neg_le_neg_iff]
        calc (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε))
            ≤ (2 : ℝ) ^ (-Real.logb 2 (n : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two hexp
          _ = ((n : ℝ))⁻¹ := by
              rw [Real.rpow_neg zero_le_two,
                Real.rpow_logb zero_lt_two one_lt_two.ne' (Nat.cast_pos.mpr (by omega))]
      have h6 : Nat.floor (6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε))) ≤ 6 := by
        refine Nat.floor_le_of_le ?_
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        calc 6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε))
            ≤ 6 * (n : ℝ) * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = 6 := by rw [mul_assoc, mul_inv_cancel₀ hn_pos.ne', mul_one]
      have hceil_ge : 6 ≤ Nat.ceil (5620 * Real.logb 2 (n : ℝ)) := by
        have : (6 : ℝ) ≤ (Nat.ceil (5620 * Real.logb 2 (n : ℝ)) : ℝ) :=
          le_trans (by linarith) (Nat.le_ceil _)
        exact_mod_cast this
      exact le_trans h6 hceil_ge
    rcases hpart1 n hn ε hε0 (by linarith only [hε_small]) with ⟨hd_lb, hd_ub⟩
    rw [hcollapse] at hd_ub
    have hr_lb : Nat.floor (Real.logb 2 (n : ℝ) / 4) ≤ fReg n ε (1 / 2) := by
      have hmn : Nat.floor (Real.logb 2 (n : ℝ) / 4) ≤ n := Nat.floor_le_of_le (by
        have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 := (Real.log_le_sub_one_of_pos hn0).trans (sub_le_self _ zero_le_one)
        have h2 : (0 : ℝ) < Real.log 2 * 4 := mul_pos (Real.log_pos one_lt_two) (by norm_num)
        rw [Real.logb, div_div, div_le_iff₀ h2]
        exact h1.trans (le_mul_of_one_le_right hn0.le (by linarith [log_two_gt])))
      refine le_fReg_of_forall hmn fun E hdE => ?_
      rcases exists_complete_bipartite_zarankiewicz n (by omega) (1 / 2) (by norm_num)
          (by norm_num) E hdE with ⟨X, Y, hXc, hYc, _, _, hd1, hreg, _⟩
      have hge : Nat.floor (Real.logb 2 (n : ℝ) / 4) ≤ X.card := by
        rw [hXc]
        have : Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (2 / (1 / 2 : ℝ))) =
            Real.logb 2 (n : ℝ) / 4 := by rw [hlogb4, show (2 : ℝ) * 2 = 4 by norm_num]
        rw [this]; exact le_max_right 1 _
      exact ⟨X, Y, hreg ε hε0, by linarith only [hd1], hge, hYc ▸ hXc ▸ hge⟩
    have hr_ub : fReg n ε (1 / 2) ≤ Nat.ceil (5620 * Real.logb 2 (n : ℝ)) := by
      rcases exists_dense_no_large_holeFree n (by omega) ε hε0 (by linarith only [hε_small]) with
        ⟨E, hdE, _, _, hrg⟩
      rw [← hcollapse]
      exact fReg_le_of_exists E hdE fun X Y hXY hdXY => hrg X Y hXY (by linarith)
    exact ⟨hr_lb, hr_ub, le_trans (le_max_right _ _) hd_lb, hd_ub⟩
  · intro n hn γ hγ0 hγ_ub
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogb_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < n))
    set ε : ℝ := γ / Real.logb 2 (n : ℝ)
    have hε0 : 0 < ε := div_pos hγ0 hlogb_pos
    have hε1 : ε < 1 / 2 := by
      dsimp only [ε]; rw [div_lt_iff₀ hlogb_pos]; linarith only [hγ_ub]
    rcases hpart1 n hn ε hε0 hε1 with ⟨hlb, hub⟩
    have hpow_id : ∀ c : ℝ, (n : ℝ) * (2 : ℝ) ^ (-c / ε) = (n : ℝ) ^ (1 - c / γ) := by
      intro c
      have h1 : -c / ε = -(c / γ) * Real.logb 2 (n : ℝ) := by
        dsimp only [ε]; rw [div_div_eq_mul_div, mul_div_right_comm, neg_div]
      rw [h1, mul_comm (-(c / γ)), Real.rpow_mul zero_le_two,
        Real.rpow_logb zero_lt_two one_lt_two.ne' hn_pos, sub_eq_add_neg,
        Real.rpow_add hn_pos, Real.rpow_one]
    have h1 := hpow_id 400
    have h2 := hpow_id (1 / 2500)
    rw [neg_div, div_div, ← neg_div,
      div_div] at h2
    rw [mul_assoc, h1] at hlb
    rw [mul_assoc, h2] at hub
    exact ⟨le_trans (le_max_left _ _) hlb, hub⟩

/-- **Sharp Critical Polynomial Exponent at `ε = n ^ (-α)` (`0 < α < 1`, incl. `α = 1 / 100`)**:
1. *Sub-critical refutation (`A < 1 / α`)*: for every `A < 1 / α`, every `B ∈ ℝ`, every `c > 0`,
   and every `κ > 0`, for all sufficiently large `n` there exists an `(n, n)`-bipartite graph `E`
   of edge density at least `1 / 2` containing **no** `n ^ (-α)`-regular pair `(X, Y)` with
   `d(X, Y) ≥ c * d(E)` (indeed, not even `d(X, Y) ≥ n ^ (-α)`) and
   `min(|X|, |Y|) ≥ κ * n / ((1 / ε) ^ A * (log n) ^ B)`.
2. *Super-critical validity (`A > 1 / α`)*: for every `A > 1 / α`, every `B ∈ ℝ`, every
   `c ∈ (0, 1]`, and every `κ > 0`, for all sufficiently large `n` every nonempty `(n, n)`-bipartite
   graph `E` contains an `n ^ (-α)`-regular pair `(X, Y)` with `d(X, Y) = 1 ≥ c * d(E)` and
   `|X| = |Y| ≥ κ * n / ((1 / ε) ^ A * (log n) ^ B)` (and with `|X| = |Y| ≥ ⌊(1 / 4) * log₂ n⌋`
   whenever `d(E) ≥ 1 / 2`). -/
theorem polynomial_regime_critical_exponent (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ (A B c κ : ℝ), A < 1 / α → 0 < c → 0 < κ →
      ∃ N₁ : ℕ, 16 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n →
        let ε : ℝ := (n : ℝ) ^ (-α)
        0 < ε ∧ ε < 1 / 2 ∧
        ∃ E : Finset (Fin n × Fin n),
          (1 / 2 : ℝ) ≤ graphDensity E ∧
          ∀ X Y : Finset (Fin n), IsEpsRegular E ε X Y →
            c * graphDensity E ≤ edgeDensity E X Y →
            (min X.card Y.card : ℝ) <
              κ * (n : ℝ) / ((1 / ε) ^ A * (Real.log (n : ℝ)) ^ B)) ∧
    (∀ (A B c κ : ℝ), 1 / α < A → 0 < c → c ≤ 1 → 0 < κ →
      ∃ N₂ : ℕ, 16 ≤ N₂ ∧ ∀ n : ℕ, N₂ ≤ n →
        let ε : ℝ := (n : ℝ) ^ (-α)
        0 < ε ∧ ε < 1 / 2 ∧
        ∀ E : Finset (Fin n × Fin n), E.Nonempty →
          ∃ X Y : Finset (Fin n),
            IsEpsRegular E ε X Y ∧
            c * graphDensity E ≤ edgeDensity E X Y ∧
            κ * (n : ℝ) / ((1 / ε) ^ A * (Real.log (n : ℝ)) ^ B) ≤ (X.card : ℝ) ∧
            κ * (n : ℝ) / ((1 / ε) ^ A * (Real.log (n : ℝ)) ^ B) ≤ (Y.card : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lb : (1 / 2 : ℝ) ≤ Real.log 2 := le_trans (by norm_num) log_two_gt.le
  refine ⟨?_, ?_⟩
  · intro A B c κ hA hc hκ
    have hβ : 0 < 1 - α * A := by
      have := (lt_div_iff₀ hα0).mp hA; linarith
    rcases eventually_mul_log_rpow_le (10000 / α) 1 with ⟨M₁, _, hM₁⟩
    rcases eventually_mul_log_rpow_le
      (2 * (12000 / κ) * (2 / (1 - α * A)) ^ (Nat.ceil (max 0 B) + 1))
      ((Nat.ceil (max 0 B) + 1 : ℕ) : ℝ) with ⟨M₃, _, hM₃⟩
    set s₀ : ℝ := max 16 (max ((2 / c) ^ (1 / α) + (2 : ℝ) ^ (1 / α))
      ((M₃ : ℝ) ^ (1 / (1 - α * A))))
    set N₁ : ℕ := max (max 16 (Nat.ceil s₀)) (Nat.ceil ((M₁ : ℝ) ^ (1 / α)))
    refine ⟨N₁, le_trans (le_max_left 16 _) (le_max_left _ _), fun n hn => ?_⟩
    have hn16 : 16 ≤ n := le_trans (le_trans (le_max_left 16 _) (le_max_left _ _)) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_s₀ : s₀ ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil s₀)
        (by exact_mod_cast le_trans (le_trans (le_max_right 16 _) (le_max_left _ _)) hn)
    set ε : ℝ := (n : ℝ) ^ (-α)
    have hε0 : 0 < ε := Real.rpow_pos_of_pos hn_pos (-α)
    have hnα_gt : max (2 / c) 2 < (n : ℝ) ^ α := by
      have hs : (2 / c) ^ (1 / α) + (2 : ℝ) ^ (1 / α) ≤ (n : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_max_right 16 _)) hn_s₀
      refine max_lt ?_ ?_
      · have hlt : (2 / c) ^ (1 / α) < (n : ℝ) := by
          have hp : 0 < (2 : ℝ) ^ (1 / α) := by positivity
          linarith
        calc 2 / c = ((2 / c) ^ (1 / α)) ^ α := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
          _ < (n : ℝ) ^ α := Real.rpow_lt_rpow (by positivity) hlt hα0
      · have hlt : (2 : ℝ) ^ (1 / α) < (n : ℝ) := by
          have hp : 0 < (2 / c) ^ (1 / α) := by positivity
          linarith
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / α)) ^ α := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hα0.ne', Real.rpow_one]
          _ < (n : ℝ) ^ α := Real.rpow_lt_rpow (by positivity) hlt hα0
    have hεh : ε < 1 / 2 := by
      dsimp only [ε]; rw [Real.rpow_neg hn_pos.le, one_div]
      exact inv_strictAnti₀ (by norm_num) (lt_of_le_of_lt (le_max_right _ _) hnα_gt)
    have hεc : ε ≤ c / 2 := by
      dsimp only [ε]; rw [Real.rpow_neg hn_pos.le]
      have : 2 / c ≤ (n : ℝ) ^ α := (lt_of_le_of_lt (le_max_left _ _) hnα_gt).le
      rw [← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have := (div_le_iff₀ hc).mp this
      linarith
    have hε_sub : ε ≤ 1 / (2500 * Real.logb 2 (n : ℝ)) := by
      set u : ℕ := Nat.floor ((n : ℝ) ^ α)
      have hnα_ge : (M₁ : ℝ) ≤ (n : ℝ) ^ α := by
        have h1 : (M₁ : ℝ) ^ (1 / α) ≤ (n : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
        calc (M₁ : ℝ) = ((M₁ : ℝ) ^ (1 / α)) ^ α := by
              rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hα0.ne', Real.rpow_one]
          _ ≤ (n : ℝ) ^ α := Real.rpow_le_rpow (by positivity) h1 hα0.le
      have hu_ge : M₁ ≤ u := Nat.le_floor hnα_ge
      have hm1 := hM₁ u hu_ge
      rw [Real.rpow_one] at hm1
      have hu_ub : (u : ℝ) ≤ (n : ℝ) ^ α := Nat.floor_le (by positivity)
      have hu_lb : (1 / 2 : ℝ) * (n : ℝ) ^ α ≤ (u : ℝ) := by
        have := Nat.sub_one_lt_floor ((n : ℝ) ^ α)
        have : (2 : ℝ) < (n : ℝ) ^ α := lt_of_le_of_lt (le_max_right _ _) hnα_gt
        linarith
      have hlogb_le : 2500 * Real.logb 2 (n : ℝ) ≤ (n : ℝ) ^ α := by
        have h1 : Real.logb 2 (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
          rw [Real.logb, div_le_iff₀ hlog2_pos]
          have hln0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
          nlinarith only [hln0, hlog2_lb]
        have h2 : Real.log (n : ℝ) = (1 / α) * Real.log ((n : ℝ) ^ α) := by
          rw [Real.log_rpow hn_pos, ← mul_assoc, one_div_mul_cancel hα0.ne', one_mul]
        have h3 : Real.log ((n : ℝ) ^ α) ≤ 2 * Real.log (u : ℝ) := by
          have hu4 : (4 : ℝ) ≤ (u : ℝ) := by
            suffices h4M : 4 ≤ M₁ by exact_mod_cast le_trans h4M hu_ge
            by_contra hlt
            have hm4 := hM₁ 4 (by omega)
            rw [Real.rpow_one] at hm4
            have hl4 : (1 : ℝ) ≤ Real.log (4 : ℝ) := by
              have he4 : Real.exp 1 ≤ 4 := le_trans exp_one_lt.le (by norm_num)
              calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
                _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) he4
            have h10k : (10000 : ℝ) < 10000 / α := by
              rw [lt_div_iff₀ hα0]
              linarith only [hα1]
            have hl4_nn : 0 ≤ Real.log (4 : ℝ) := le_trans zero_le_one hl4
            have hα_pos : 0 < 10000 / α := lt_trans (by norm_num) h10k
            nlinarith only [hm4, hl4, h10k, hl4_nn, hα_pos]
          have hsq : (n : ℝ) ^ α ≤ (u : ℝ) ^ 2 := by nlinarith only [hu_lb, hu4]
          calc Real.log ((n : ℝ) ^ α) ≤ Real.log ((u : ℝ) ^ 2) :=
                Real.log_le_log (by positivity) hsq
            _ = 2 * Real.log (u : ℝ) := by rw [Real.log_pow]; norm_num
        -- 2500 * logb 2 n ≤ 5000 * log n = (5000 / α) * log (n^α) ≤ (10000 / α) * log u
        calc 2500 * Real.logb 2 (n : ℝ)
            ≤ (10000 / α) * Real.log (u : ℝ) := by
              rw [h2] at h1
              have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 5000 / α by positivity)
              have hsimp : (5000 / α) * (2 * Real.log (u : ℝ)) =
                  (10000 / α) * Real.log (u : ℝ) := by ring
              have hsimp2 : 5000 * (1 / α * Real.log ((n : ℝ) ^ α)) =
                  (5000 / α) * Real.log ((n : ℝ) ^ α) := by ring
              linarith
          _ ≤ (n : ℝ) ^ α := by linarith
      dsimp only [ε]
      rw [Real.rpow_neg hn_pos.le, ← one_div]
      exact one_div_le_one_div_of_le (mul_pos (by norm_num)
        (Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n)))) hlogb_le
    rcases exists_dense_no_large_holeFree n (by omega) ε hε0 hεh with ⟨E, hdE, _, _, hrg⟩
    refine ⟨hε0, hεh, E, hdE, fun X Y hreg hdXY => ?_⟩
    have hmin_le : min X.card Y.card ≤ Nat.ceil (5620 * Real.logb 2 (n : ℝ)) := by
      have hub := hrg X Y hreg (le_trans hεc (by nlinarith only [hc, hdE, hdXY]))
      have hfl6 : Nat.floor (6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε))) ≤ 6 := by
        refine Nat.floor_le_of_le ?_
        have hexp : -(1 : ℝ) / (2500 * ε) ≤ -Real.logb 2 (n : ℝ) := by
          have hlbp : 0 < Real.logb 2 (n : ℝ) :=
            Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
          have := (le_div_iff₀ (mul_pos (by norm_num) hlbp)).mp hε_sub
          have h1 : Real.logb 2 (n : ℝ) ≤ 1 / (2500 * ε) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          rwa [neg_div, neg_le_neg_iff]
        calc 6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * ε))
            ≤ 6 * (n : ℝ) * (2 : ℝ) ^ (-Real.logb 2 (n : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by positivity)
          _ = 6 := by
              rw [Real.rpow_neg (by norm_num),
                Real.rpow_logb (by norm_num) (by norm_num) hn_pos,
                mul_assoc, mul_inv_cancel₀ hn_pos.ne', mul_one]
      have hceil_ge6 : 6 ≤ Nat.ceil (5620 * Real.logb 2 (n : ℝ)) := by
        have h1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
          calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
            _ ≤ Real.logb 2 (n : ℝ) :=
                Real.logb_le_logb_of_le (by norm_num) (by norm_num)
                  (by exact_mod_cast (by omega : 2 ≤ n))
        exact_mod_cast le_trans (by linarith : (6 : ℝ) ≤ 5620 * Real.logb 2 (n : ℝ))
          (Nat.le_ceil _)
      exact le_trans hub (max_le (le_trans hfl6 hceil_ge6) le_rfl)
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have : Real.exp 1 ≤ (n : ℝ) :=
        le_trans (le_trans exp_one_lt.le (by norm_num : (2.72 : ℝ) ≤ 16)) (by exact_mod_cast hn16)
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) this
    have hceil_lt : (Nat.ceil (5620 * Real.logb 2 (n : ℝ)) : ℝ) < 12000 * Real.log (n : ℝ) := by
      have h1 : Real.logb 2 (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
        rw [Real.logb, div_le_iff₀ hlog2_pos]; nlinarith only [hlog_ge1, hlog2_lb]
      have h2 := Nat.ceil_lt_add_one (show 0 ≤ 5620 * Real.logb 2 (n : ℝ) by
        rw [Real.logb]; positivity)
      linarith
    have hrhs_gt : 12000 * Real.log (n : ℝ) ≤
        κ * (n : ℝ) / ((1 / ε) ^ A * (Real.log (n : ℝ)) ^ B) := by
      have hrw : (n : ℝ) / ((1 / ε) ^ A * (Real.log (n : ℝ)) ^ B) =
          (n : ℝ) ^ (1 - α * A) / (Real.log (n : ℝ)) ^ B := by
        have h1ε : 1 / ε = (n : ℝ) ^ α := by
          dsimp only [ε]; rw [one_div, Real.rpow_neg hn_pos.le, inv_inv]
        rw [h1ε, ← Real.rpow_mul hn_pos.le, div_mul_eq_div_div, sub_eq_add_neg,
          Real.rpow_add hn_pos, Real.rpow_one, Real.rpow_neg hn_pos.le, ← div_eq_mul_inv]
      rw [mul_div_assoc, hrw, ← mul_div_assoc,
        le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) B)]
      set kB : ℕ := Nat.ceil (max 0 B) + 1
      have hlogpow : (Real.log (n : ℝ)) * (Real.log (n : ℝ)) ^ B ≤ (Real.log (n : ℝ)) ^ kB := by
        have hBle : (Real.log (n : ℝ)) ^ B ≤ (Real.log (n : ℝ)) ^ (Nat.ceil (max 0 B)) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hlog_ge1
            (le_trans (le_max_right 0 B) (Nat.le_ceil _))
        calc Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ B
            ≤ Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (Nat.ceil (max 0 B)) :=
              mul_le_mul_of_nonneg_left hBle (by linarith)
          _ = (Real.log (n : ℝ)) ^ kB := (pow_succ' _ _).symm
      set v : ℕ := Nat.floor ((n : ℝ) ^ (1 - α * A))
      have hnβ_ge : max 4 (M₃ : ℝ) ≤ (n : ℝ) ^ (1 - α * A) := by
        have hM3_ge : (M₃ : ℝ) ≤ (n : ℝ) ^ (1 - α * A) := by
          have h1 : (M₃ : ℝ) ^ (1 / (1 - α * A)) ≤ (n : ℝ) :=
            le_trans (le_trans (le_max_right _ _) (le_max_right 16 _)) hn_s₀
          calc (M₃ : ℝ) = ((M₃ : ℝ) ^ (1 / (1 - α * A))) ^ (1 - α * A) := by
                rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hβ.ne', Real.rpow_one]
            _ ≤ (n : ℝ) ^ (1 - α * A) := Real.rpow_le_rpow (by positivity) h1 hβ.le
        refine max_le (le_trans (by exact_mod_cast (by omega : 4 ≤ M₃)) hM3_ge) hM3_ge
      have hv_ge : M₃ ≤ v := Nat.le_floor (le_trans (le_max_right _ _) hnβ_ge)
      have hv_ub : (v : ℝ) ≤ (n : ℝ) ^ (1 - α * A) := Nat.floor_le (by positivity)
      have hv_lb : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - α * A) ≤ (v : ℝ) := by
        have := Nat.sub_one_lt_floor ((n : ℝ) ^ (1 - α * A))
        have : (4 : ℝ) ≤ (n : ℝ) ^ (1 - α * A) := le_trans (le_max_left _ _) hnβ_ge
        linarith
      have hlogn_v : Real.log (n : ℝ) ≤ (2 / (1 - α * A)) * Real.log (v : ℝ) := by
        have h4 : (4 : ℝ) ≤ (n : ℝ) ^ (1 - α * A) := le_trans (le_max_left _ _) hnβ_ge
        have hsq : (n : ℝ) ^ (1 - α * A) ≤ (v : ℝ) ^ 2 := by nlinarith only [h4, hv_lb]
        have h1 : Real.log ((n : ℝ) ^ (1 - α * A)) ≤ 2 * Real.log (v : ℝ) := by
          calc Real.log ((n : ℝ) ^ (1 - α * A)) ≤ Real.log ((v : ℝ) ^ 2) :=
                Real.log_le_log (by positivity) hsq
            _ = 2 * Real.log (v : ℝ) := by rw [Real.log_pow]; norm_num
        rw [Real.log_rpow hn_pos] at h1
        rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
        linarith
      have hm3 := hM₃ v hv_ge
      rw [Real.rpow_natCast] at hm3
      have h12 : (12000 / κ) * (Real.log (n : ℝ)) ^ kB ≤ (n : ℝ) ^ (1 - α * A) := by
        calc (12000 / κ) * (Real.log (n : ℝ)) ^ kB
            ≤ (12000 / κ) * ((2 / (1 - α * A)) * Real.log (v : ℝ)) ^ kB :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by linarith) hlogn_v kB) (by positivity)
          _ = (12000 / κ) * (2 / (1 - α * A)) ^ kB * (Real.log (v : ℝ)) ^ kB := by
              rw [mul_pow]; ring
          _ ≤ 2 * (12000 / κ) * (2 / (1 - α * A)) ^ kB * (Real.log (v : ℝ)) ^ kB := by
              have hlv : 0 ≤ (Real.log (v : ℝ)) ^ kB :=
                pow_nonneg (Real.log_nonneg (by
                  have : (4 : ℝ) ≤ (n : ℝ) ^ (1 - α * A) := le_trans (le_max_left _ _) hnβ_ge
                  linarith)) kB
              have hc1 : 0 ≤ (12000 / κ) * (2 / (1 - α * A)) ^ kB := by positivity
              nlinarith only [hlv, hc1]
          _ ≤ (v : ℝ) := hm3
          _ ≤ (n : ℝ) ^ (1 - α * A) := hv_ub
      have := mul_le_mul_of_nonneg_left h12 hκ.le
      rw [← mul_assoc, mul_div_cancel₀ _ hκ.ne'] at this
      have hmul := mul_le_mul_of_nonneg_left hlogpow (by norm_num : (0 : ℝ) ≤ 12000)
      linarith
    exact lt_of_le_of_lt (by exact_mod_cast hmin_le) (lt_of_lt_of_le hceil_lt hrhs_gt)
  · -- Part 2: Super-critical validity for `A > 1 / α`
    intro A B c κ hA hc0 hc1 hκ
    have hγ : 0 < α * A - 1 := by
      have := (div_lt_iff₀ hα0).mp hA; linarith
    set kB : ℕ := Nat.ceil (max 0 (-B))
    rcases eventually_mul_log_rpow_le (2 * κ * (2 / (α * A - 1)) ^ kB) (kB : ℝ) with ⟨M₄, _, hM₄⟩
    set N₂ : ℕ := max 16 (max (Nat.ceil ((2 : ℝ) ^ (1 / α) + 1))
      (Nat.ceil ((max 4 (M₄ : ℝ)) ^ (1 / (α * A - 1)))))
    refine ⟨N₂, le_max_left 16 _, fun n hn => ?_⟩
    have hn16 : 16 ≤ n := le_trans (le_max_left 16 _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    set ε : ℝ := (n : ℝ) ^ (-α)
    have hε0 : 0 < ε := Real.rpow_pos_of_pos hn_pos (-α)
    have hεh : ε < 1 / 2 := by
      have h1 : (2 : ℝ) ^ (1 / α) < (n : ℝ) :=
        lt_of_lt_of_le (lt_add_one ((2 : ℝ) ^ (1 / α)))
        (le_trans (Nat.le_ceil _)
          (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right 16 _)) hn))
      have h2 : (2 : ℝ) < (n : ℝ) ^ α := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / α)) ^ α := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hα0.ne', Real.rpow_one]
          _ < (n : ℝ) ^ α := Real.rpow_lt_rpow (by positivity) h1 hα0
      dsimp only [ε]; rw [Real.rpow_neg hn_pos.le, one_div]
      exact inv_strictAnti₀ (by norm_num) h2
    refine ⟨hε0, hεh, fun E hEne => ?_⟩
    rcases hEne with ⟨⟨x, y⟩, hxy⟩
    have hreg : IsEpsRegular E ε {x} {y} := isEpsRegular_singleton E x y hε0
    have hd1 : edgeDensity E {x} {y} = 1 :=
      (edgeDensity_eq_one_iff (Finset.singleton_nonempty x) (Finset.singleton_nonempty y)).mpr
        fun a ha b hb => by
          rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact hxy
    have hcd : c * graphDensity E ≤ edgeDensity E {x} {y} := by
      rw [hd1]
      exact mul_le_one₀ hc1 (edgeDensity_nonneg _ _ _) (edgeDensity_le_one _ _ _)
    have hthresh_le1 : κ * (n : ℝ) / ((1 / ε) ^ A * (Real.log (n : ℝ)) ^ B) ≤ 1 := by
      have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
        have : Real.exp 1 ≤ (n : ℝ) :=
          le_trans (le_trans exp_one_lt.le (by norm_num : (2.72 : ℝ) ≤ 16)) (by exact_mod_cast hn16)
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) this
      rw [div_le_one (mul_pos (by positivity) (Real.rpow_pos_of_pos (by linarith) B))]
      have h1ε : (1 / ε) ^ A = (n : ℝ) * (n : ℝ) ^ (α * A - 1) := by
        have : 1 / ε = (n : ℝ) ^ α := by
          dsimp only [ε]; rw [one_div, Real.rpow_neg hn_pos.le, inv_inv]
        rw [this, ← Real.rpow_mul hn_pos.le, ← Real.rpow_one_add' hn_pos.le (by linarith)]
        congr 1; ring
      rw [h1ε]
      have hlogn_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      suffices hs : κ * (Real.log (n : ℝ)) ^ (-B) ≤ (n : ℝ) ^ (α * A - 1) by
        have := mul_le_mul_of_nonneg_right hs
          (mul_nonneg hn_pos.le (Real.rpow_nonneg hlogn_pos.le B))
        have hlhs : κ * (Real.log (n : ℝ)) ^ (-B) * ((n : ℝ) * (Real.log (n : ℝ)) ^ B) =
            κ * (n : ℝ) := by
          have : (Real.log (n : ℝ)) ^ (-B) * (Real.log (n : ℝ)) ^ B = 1 := by
            rw [← Real.rpow_add (by linarith), neg_add_cancel, Real.rpow_zero]
          linear_combination κ * (n : ℝ) * this
        have hrhs : (n : ℝ) ^ (α * A - 1) * ((n : ℝ) * (Real.log (n : ℝ)) ^ B) =
            (n : ℝ) * (n : ℝ) ^ (α * A - 1) * (Real.log (n : ℝ)) ^ B := by ring
        linarith
      have hBk : (Real.log (n : ℝ)) ^ (-B) ≤ (Real.log (n : ℝ)) ^ kB := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hlog_ge1
          (le_trans (le_max_right 0 (-B)) (Nat.le_ceil _))
      set v : ℕ := Nat.floor ((n : ℝ) ^ (α * A - 1))
      have hnγ_ge : max 4 (M₄ : ℝ) ≤ (n : ℝ) ^ (α * A - 1) := by
        have h1 : (max 4 (M₄ : ℝ)) ^ (1 / (α * A - 1)) ≤ (n : ℝ) :=
          le_trans (Nat.le_ceil _)
            (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right 16 _)) hn)
        calc max 4 (M₄ : ℝ) = ((max 4 (M₄ : ℝ)) ^ (1 / (α * A - 1))) ^ (α * A - 1) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one]
          _ ≤ (n : ℝ) ^ (α * A - 1) := Real.rpow_le_rpow (by positivity) h1 hγ.le
      have hv_ge : M₄ ≤ v := Nat.le_floor (le_trans (le_max_right _ _) hnγ_ge)
      have hv_ub : (v : ℝ) ≤ (n : ℝ) ^ (α * A - 1) := Nat.floor_le (by positivity)
      have hv_lb : (1 / 2 : ℝ) * (n : ℝ) ^ (α * A - 1) ≤ (v : ℝ) := by
        have := Nat.sub_one_lt_floor ((n : ℝ) ^ (α * A - 1))
        have : (4 : ℝ) ≤ (n : ℝ) ^ (α * A - 1) := le_trans (le_max_left _ _) hnγ_ge
        linarith
      have hlogn_v : Real.log (n : ℝ) ≤ (2 / (α * A - 1)) * Real.log (v : ℝ) := by
        have h4 : (4 : ℝ) ≤ (n : ℝ) ^ (α * A - 1) := le_trans (le_max_left _ _) hnγ_ge
        have hsq : (n : ℝ) ^ (α * A - 1) ≤ (v : ℝ) ^ 2 := by nlinarith only [h4, hv_lb]
        have h1 : Real.log ((n : ℝ) ^ (α * A - 1)) ≤ 2 * Real.log (v : ℝ) := by
          calc Real.log ((n : ℝ) ^ (α * A - 1)) ≤ Real.log ((v : ℝ) ^ 2) :=
                Real.log_le_log (by positivity) hsq
            _ = 2 * Real.log (v : ℝ) := by rw [Real.log_pow]; norm_num
        rw [Real.log_rpow hn_pos] at h1
        rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
        linarith
      have hm4 := hM₄ v hv_ge
      rw [Real.rpow_natCast] at hm4
      calc κ * (Real.log (n : ℝ)) ^ (-B)
          ≤ κ * (Real.log (n : ℝ)) ^ kB := mul_le_mul_of_nonneg_left hBk hκ.le
        _ ≤ κ * ((2 / (α * A - 1)) * Real.log (v : ℝ)) ^ kB :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hlogn_v kB) hκ.le
        _ = κ * (2 / (α * A - 1)) ^ kB * (Real.log (v : ℝ)) ^ kB := by rw [mul_pow]; ring
        _ ≤ 2 * κ * (2 / (α * A - 1)) ^ kB * (Real.log (v : ℝ)) ^ kB := by
            have hlv : 0 ≤ (Real.log (v : ℝ)) ^ kB :=
              pow_nonneg (Real.log_nonneg (by
                have : (4 : ℝ) ≤ (n : ℝ) ^ (α * A - 1) := le_trans (le_max_left _ _) hnγ_ge
                linarith)) kB
            have hc' : 0 ≤ κ * (2 / (α * A - 1)) ^ kB := by positivity
            nlinarith only [hlv, hc']
        _ ≤ (v : ℝ) := hm4
        _ ≤ (n : ℝ) ^ (α * A - 1) := hv_ub
    exact ⟨{x}, {y}, hreg, hcd, by simpa using hthresh_le1, by simpa using hthresh_le1⟩

/-! ### Section 5: Majority-of-addressing graphs and density-free obstruction -/

/-- Base-`k` equitable coordinate map `Fin n → Fin L → Fin k`, sending `j` to the `L` base-`k`
digits of `j.val % k ^ L`. -/
private def equitableTuple (n k L : ℕ) (hk : 1 ≤ k) (j : Fin n) (ℓ : Fin L) : Fin k :=
  ⟨((j.1 % k ^ L) / k ^ ℓ.1) % k, Nat.mod_lt _ hk⟩

/-- Every fiber of `equitableTuple n k L` has size at most `n / k ^ L + 1` (hence at most
`2 * n / k ^ L` whenever `k ^ L ≤ n`). -/
private lemma equitableTuple_fiber_le {n k L : ℕ} (hk : 1 ≤ k) (hnk : k ^ L ≤ n)
    (z : Fin L → Fin k) :
    (((Finset.univ : Finset (Fin n)).filter
        (fun j => equitableTuple n k L hk j = z)).card : ℝ) ≤
      2 * (n : ℝ) / ((k : ℝ) ^ L) := by
  have hkL_pos : 0 < k ^ L := pow_pos hk L
  have huniq : ∀ a b : ℕ, a < k ^ L → b < k ^ L →
      (∀ ℓ : Fin L, (a / k ^ ℓ.1) % k = (b / k ^ ℓ.1) % k) → a = b := by
    have haux : ∀ M a b : ℕ, a < k ^ M → b < k ^ M →
        (∀ r < M, (a / k ^ r) % k = (b / k ^ r) % k) → a = b := by
      intro M
      induction M with
      | zero => intro a b ha hb _; simp at ha hb; omega
      | succ m ih =>
        intro a b ha hb hdig
        have h0 : a % k = b % k := by simpa using hdig 0 (Nat.succ_pos m)
        have ha' : a / k < k ^ m := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
        have hb' : b / k < k ^ m := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
        have hq : a / k = b / k := ih (a / k) (b / k) ha' hb' fun r hr => by
          simpa only [Nat.div_div_eq_div_mul, ← pow_succ'] using hdig (r + 1) (Nat.succ_lt_succ hr)
        have hda := Nat.div_add_mod a k
        have hdb := Nat.div_add_mod b k
        rw [h0, hq] at hda
        exact hda.symm.trans hdb
    exact fun a b ha hb h => haux L a b ha hb fun r hr => h ⟨r, hr⟩
  set S := (Finset.univ : Finset (Fin n)).filter fun j => equitableTuple n k L hk j = z
  have hcard_nat : S.card ≤ n / k ^ L + 1 := by
    by_cases hSne : S.Nonempty
    · rcases hSne with ⟨j₀, hj₀⟩
      set r₀ : ℕ := j₀.1 % k ^ L
      have hinj : ∀ j ∈ S, j.1 % k ^ L = r₀ := by
        intro j hj
        have heq : equitableTuple n k L hk j = equitableTuple n k L hk j₀ :=
          (Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hj₀).2.symm
        exact huniq (j.1 % k ^ L) r₀ (Nat.mod_lt _ hkL_pos) (Nat.mod_lt _ hkL_pos)
          fun ℓ => congrArg Fin.val (congrFun heq ℓ)
      have hmap : S.card ≤ (Finset.range (n / k ^ L + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun j => j.1 / k ^ L) ?_ ?_
        · intro j _
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right j.2.le))
        · intro j₁ hj₁ j₂ hj₂ hq
          apply Fin.ext
          have h1 := Nat.div_add_mod j₁.1 (k ^ L)
          have h2 := Nat.div_add_mod j₂.1 (k ^ L)
          have hr1 : j₁.1 % k ^ L = r₀ := hinj j₁ hj₁
          have hr2 : j₂.1 % k ^ L = r₀ := hinj j₂ hj₂
          have hq' : j₁.1 / k ^ L = j₂.1 / k ^ L := hq
          rw [hr1, hq'] at h1
          rw [hr2] at h2
          exact h1.symm.trans h2
      simpa using hmap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty]
      exact Nat.zero_le _
  have hkL_posR : (0 : ℝ) < (k : ℝ) ^ L := by exact_mod_cast hkL_pos
  have hdiv : ((n / k ^ L : ℕ) : ℝ) ≤ (n : ℝ) / (k : ℝ) ^ L := by
    rw [le_div_iff₀ hkL_posR]
    exact_mod_cast Nat.div_mul_le_self n (k ^ L)
  have hone : (1 : ℝ) ≤ (n : ℝ) / (k : ℝ) ^ L := by
    rw [one_le_div hkL_posR]
    exact_mod_cast hnk
  have hSR : (S.card : ℝ) ≤ ((n / k ^ L : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_nat
  have hsum : (n : ℝ) / (k : ℝ) ^ L + (n : ℝ) / (k : ℝ) ^ L = 2 * (n : ℝ) / (k : ℝ) ^ L := by ring
  linarith

/-- Edge set of the majority-of-addressing graph `G_MAJ(n, k, L)` associated with Rademacher tables
`u : Fin n → Fin L × Fin k → Bool`. -/
private noncomputable def majAddrEdges {n k L : ℕ} (hk : 1 ≤ k)
    (u : Fin n → Fin L × Fin k → Bool) : Finset (Fin n × Fin n) :=
  @Finset.filter (Fin n × Fin n)
    (fun p => (0 : ℝ) < ∑ ℓ : Fin L, rad (u p.1 (ℓ, equitableTuple n k L hk p.2 ℓ)))
    (fun _ => Classical.propDecidable _) Finset.univ

/-- For odd `L`, every Rademacher sum `∑ ℓ : Fin L, rad (f ℓ)` is nonzero, so `f` and `!f` yield
complementary strict signs. -/
private lemma odd_sum_rad_ne_zero {L : ℕ} (hLodd : Odd L) (f : Fin L → Bool) :
    ∑ ℓ : Fin L, rad (f ℓ) ≠ 0 := by
  let pos := (Finset.univ : Finset (Fin L)).filter fun ℓ => f ℓ = true
  have hsum : ∑ ℓ : Fin L, rad (f ℓ) = 2 * (pos.card : ℝ) - (L : ℝ) := by
    have hpt : ∀ ℓ : Fin L, rad (f ℓ) = (if f ℓ = true then (2 : ℝ) else 0) - 1 := by
      intro ℓ; cases f ℓ <;> norm_num [rad]
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [hsum]
  intro heq
  have hnat : 2 * pos.card = L := by
    have hR : ((2 * pos.card : ℕ) : ℝ) = (L : ℝ) := by push_cast; linarith
    exact_mod_cast hR
  rcases hLodd with ⟨r, hr⟩
  omega

/-- By the sign-flip involution `u ↦ !u`, at least half of all table tuples give `d(E) ≥ 1 / 2`
when `L` is odd and `n ≥ 1`. -/
private lemma majAddr_high_density_half {n k L : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hLodd : Odd L) :
    ((Fintype.card (Fin n → Fin L × Fin k → Bool) : ℕ) : ℝ) / 2 ≤
      (((Finset.univ : Finset (Fin n → Fin L × Fin k → Bool)).filter
        (fun u => (1 / 2 : ℝ) ≤ graphDensity (majAddrEdges hk u))).card : ℝ) := by
  let flip : (Fin n → Fin L × Fin k → Bool) → (Fin n → Fin L × Fin k → Bool) :=
    fun u i p => !(u i p)
  have hflip_d : ∀ u, graphDensity (majAddrEdges hk (flip u)) =
      1 - graphDensity (majAddrEdges hk u) := by
    intro u
    have hpart : (majAddrEdges hk (flip u)).card + (majAddrEdges hk u).card = n * n := by
      have hdisj : Disjoint (majAddrEdges hk (flip u)) (majAddrEdges hk u) := by
        refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
        have hs1 := (Finset.mem_filter.mp h1).2
        have hs2 := (Finset.mem_filter.mp h2).2
        simp only [flip, rad_not, Finset.sum_neg_distrib] at hs1
        linarith
      have hunion : majAddrEdges hk (flip u) ∪ majAddrEdges hk u = Finset.univ := by
        ext p
        simp only [Finset.mem_union, Finset.mem_univ, iff_true, majAddrEdges, Finset.mem_filter,
          true_and, flip, rad_not, Finset.sum_neg_distrib]
        have hne := odd_sum_rad_ne_zero hLodd (fun ℓ => u p.1 (ℓ, equitableTuple n k L hk p.2 ℓ))
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl (by linarith)
        · exact Or.inr hgt
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
    have hn_pos : (0 : ℝ) < (n : ℝ) * (n : ℝ) := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      positivity
    rw [graphDensity_eq, graphDensity_eq]
    have hR : ((majAddrEdges hk (flip u)).card : ℝ) + ((majAddrEdges hk u).card : ℝ) =
        (n : ℝ) * (n : ℝ) := by exact_mod_cast hpart
    rw [eq_sub_iff_add_eq, ← add_div, hR, div_self hn_pos.ne']
  set Hi := (Finset.univ : Finset (Fin n → Fin L × Fin k → Bool)).filter
    fun u => (1 / 2 : ℝ) ≤ graphDensity (majAddrEdges hk u)
  set Lo := (Finset.univ : Finset (Fin n → Fin L × Fin k → Bool)).filter
    fun u => graphDensity (majAddrEdges hk u) < 1 / 2
  have hLo_le : Lo.card ≤ Hi.card := by
    refine Finset.card_le_card_of_injOn flip ?_ ?_
    · intro u hu
      have hlt := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hflip_d]; linarith⟩
    · intro u₁ _ u₂ _ heq
      ext i p
      have := congrFun (congrFun heq i) p
      simpa [flip] using this
  have htot : Hi.card + Lo.card = Fintype.card (Fin n → Fin L × Fin k → Bool) := by
    classical
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n → Fin L × Fin k → Bool)))
      (fun u => (1 / 2 : ℝ) ≤ graphDensity (majAddrEdges hk u))
    simpa only [Hi, Lo, not_le, Finset.card_univ] using this
  have hnat : Fintype.card (Fin n → Fin L × Fin k → Bool) ≤ 2 * Hi.card := by omega
  have hR : ((Fintype.card (Fin n → Fin L × Fin k → Bool) : ℕ) : ℝ) ≤ 2 * (Hi.card : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Level-1 Fourier identity and `ε`-regularity upper bound for `G_MAJ(n, k, L)`: for ANY
`ε`-regular pair `(X, Y)` (of arbitrary density `d(X, Y) ∈ [0, 1]`, including `0` and `1`),
the normalized average absolute margin is bounded by `2 * L * k * ε + 4 * L * ε` plus the
average `|∑ ℓ, ∑ a, p_{ℓ, a} * rad (u_i (ℓ, a))|`. -/
private lemma majAddr_fourier_regularity_bound {n k L : ℕ} (hk : 1 ≤ k) (hLodd : Odd L)
    (u : Fin n → Fin L × Fin k → Bool) {ε : ℝ} (hε : 0 < ε)
    {X Y : Finset (Fin n)} (hreg : IsEpsRegular (majAddrEdges hk u) ε X Y) :
    let w := equitableTuple n k L hk
    let p : Fin L → Fin k → ℝ :=
      fun ℓ a => ((Y.filter (fun j => w j ℓ = a)).card : ℝ) / (Y.card : ℝ)
    (∑ i ∈ X, ∑ j ∈ Y, |∑ ℓ : Fin L, rad (u i (ℓ, w j ℓ))|) /
        ((X.card : ℝ) * (Y.card : ℝ)) ≤
      2 * (L : ℝ) * (k : ℝ) * ε + 4 * (L : ℝ) * ε +
        (∑ i ∈ X, |∑ ℓ : Fin L, ∑ a : Fin k, p ℓ a * rad (u i (ℓ, a))|) / (X.card : ℝ) := by
  intro w p
  rcases hreg with ⟨hXne, hYne, hreg_sub⟩
  have hXc : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hXne.card_pos
  have hYc : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hYne.card_pos
  set E := majAddrEdges hk u
  let sgnEdge (i j : Fin n) : ℝ := if (i, j) ∈ E then 1 else -1
  let μ (A B : Finset (Fin n)) : ℝ := 2 * edgeDensity E A B - 1
  have hμ_abs : ∀ A B : Finset (Fin n), |μ A B| ≤ 1 := fun A B =>
    abs_le.mpr ⟨by linarith [edgeDensity_nonneg E A B], by linarith [edgeDensity_le_one E A B]⟩
  have hsum_sgn : ∀ (A B : Finset (Fin n)), A.Nonempty → B.Nonempty →
      ∑ i ∈ A, ∑ j ∈ B, sgnEdge i j = (A.card : ℝ) * (B.card : ℝ) * μ A B := by
    intro A B hA hB
    have hpt : ∀ i j, sgnEdge i j = (if (i, j) ∈ E then (2 : ℝ) else 0) - 1 := by
      intro i j; by_cases h : (i, j) ∈ E <;> simp [sgnEdge, h]; norm_num
    simp_rw [hpt, Finset.sum_sub_distrib]
    have h1 : ∑ i ∈ A, ∑ j ∈ B, (if (i, j) ∈ E then (2 : ℝ) else 0) =
        2 * (edgeCount E A B : ℝ) := by
      rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
        edgeCount]
    have h2 : ∑ _i ∈ A, ∑ _j ∈ B, (1 : ℝ) = (A.card : ℝ) * (B.card : ℝ) := by
      simp
    rw [h1, h2, edgeCount_eq_mul_edgeDensity E hA hB]
    dsimp only [μ]; ring
  have hfS : ∀ i j : Fin n,
      |∑ ℓ : Fin L, rad (u i (ℓ, w j ℓ))| =
        sgnEdge i j * ∑ ℓ : Fin L, rad (u i (ℓ, w j ℓ)) := by
    intro i j
    set s := ∑ ℓ : Fin L, rad (u i (ℓ, w j ℓ))
    have hne : s ≠ 0 := odd_sum_rad_ne_zero hLodd (fun ℓ => u i (ℓ, w j ℓ))
    have hmem : (i, j) ∈ E ↔ 0 < s := by simp [E, majAddrEdges, s, w]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnm : (i, j) ∉ E := fun hm => not_lt.mpr hlt.le (hmem.mp hm)
      simp [sgnEdge, hnm, abs_of_neg hlt]
    · have hm : (i, j) ∈ E := hmem.mpr hgt
      simp [sgnEdge, hm, abs_of_pos hgt]
  let Bset (ℓ : Fin L) (a : Fin k) : Finset (Fin n) := Y.filter fun j => w j ℓ = a
  let Xp (ℓ : Fin L) (a : Fin k) : Finset (Fin n) := X.filter fun i => u i (ℓ, a) = true
  let Xm (ℓ : Fin L) (a : Fin k) : Finset (Fin n) := X.filter fun i => u i (ℓ, a) = false
  let term (ℓ : Fin L) (a : Fin k) : ℝ :=
    ((Xp ℓ a).card : ℝ) / (X.card : ℝ) * μ (Xp ℓ a) (Bset ℓ a) -
      ((Xm ℓ a).card : ℝ) / (X.card : ℝ) * μ (Xm ℓ a) (Bset ℓ a)
  have hdecomp : (∑ i ∈ X, ∑ j ∈ Y, |∑ ℓ : Fin L, rad (u i (ℓ, w j ℓ))|) /
      ((X.card : ℝ) * (Y.card : ℝ)) =
      ∑ ℓ : Fin L, ∑ a : Fin k, p ℓ a * term ℓ a := by
    simp_rw [hfS, Finset.mul_sum]
    have hswap : ∑ i ∈ X, ∑ j ∈ Y, ∑ ℓ : Fin L, sgnEdge i j * rad (u i (ℓ, w j ℓ)) =
        ∑ ℓ : Fin L, ∑ a : Fin k,
          ∑ i ∈ X, rad (u i (ℓ, a)) * ∑ j ∈ Bset ℓ a, sgnEdge i j := by
      have h1 : ∑ i ∈ X, ∑ j ∈ Y, ∑ ℓ : Fin L, sgnEdge i j * rad (u i (ℓ, w j ℓ)) =
          ∑ i ∈ X, ∑ ℓ : Fin L, ∑ j ∈ Y, sgnEdge i j * rad (u i (ℓ, w j ℓ)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      have h2 : ∀ i ∈ X, ∑ j ∈ Y, sgnEdge i j * rad (u i (ℓ, w j ℓ)) =
          ∑ a : Fin k, rad (u i (ℓ, a)) * ∑ j ∈ Bset ℓ a, sgnEdge i j := by
        intro i _
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun j => w j ℓ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [(Finset.mem_filter.mp hj).2, mul_comm]
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    rw [hswap, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hBne : (Bset ℓ a).Nonempty
    · have hBc : (0 : ℝ) < ((Bset ℓ a).card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
      have hsplitX : ∑ i ∈ X, rad (u i (ℓ, a)) * ∑ j ∈ Bset ℓ a, sgnEdge i j =
          (∑ i ∈ Xp ℓ a, ∑ j ∈ Bset ℓ a, sgnEdge i j) -
            (∑ i ∈ Xm ℓ a, ∑ j ∈ Bset ℓ a, sgnEdge i j) := by
        have hdisj : Disjoint (Xp ℓ a) (Xm ℓ a) :=
          Finset.disjoint_left.mpr fun i h1 h2 => by
            have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
            exact Bool.false_ne_true this.symm
        have hun : Xp ℓ a ∪ Xm ℓ a = X := by
          ext i; simp only [Finset.mem_union, Xp, Xm, Finset.mem_filter]
          cases u i (ℓ, a) <;> simp
        conv_lhs => rw [← hun]
        rw [Finset.sum_union hdisj]
        have hp1 : ∑ i ∈ Xp ℓ a, rad (u i (ℓ, a)) * ∑ j ∈ Bset ℓ a, sgnEdge i j =
            ∑ i ∈ Xp ℓ a, ∑ j ∈ Bset ℓ a, sgnEdge i j :=
          Finset.sum_congr rfl fun i hi => by simp [rad, (Finset.mem_filter.mp hi).2]
        have hm1 : ∑ i ∈ Xm ℓ a, rad (u i (ℓ, a)) * ∑ j ∈ Bset ℓ a, sgnEdge i j =
            -(∑ i ∈ Xm ℓ a, ∑ j ∈ Bset ℓ a, sgnEdge i j) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i hi => by simp [rad, (Finset.mem_filter.mp hi).2]
        rw [hp1, hm1, sub_eq_add_neg]
      have hsub_s : ∀ S : Finset (Fin n),
          ∑ i ∈ S, ∑ j ∈ Bset ℓ a, sgnEdge i j =
            (S.card : ℝ) * ((Bset ℓ a).card : ℝ) * μ S (Bset ℓ a) := by
        intro S
        by_cases hS : S.Nonempty
        · exact hsum_sgn S (Bset ℓ a) hS hBne
        · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp
      rw [hsplitX, hsub_s (Xp ℓ a), hsub_s (Xm ℓ a)]
      dsimp only [p, term, Bset]
      field_simp
    · have hBe : Bset ℓ a = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBne
      have hp0 : p ℓ a = 0 := by simp [p, Bset, hBe]
      simp [hBe, hp0]
  set μ₀ : ℝ := μ X Y
  let bias (ℓ : Fin L) (a : Fin k) : ℝ :=
    (((Xp ℓ a).card : ℝ) - ((Xm ℓ a).card : ℝ)) / (X.card : ℝ)
  have hpartX : ∀ ℓ a, ((Xp ℓ a).card : ℝ) + ((Xm ℓ a).card : ℝ) = (X.card : ℝ) := by
    intro ℓ a
    have hnat : (Xp ℓ a).card + (Xm ℓ a).card = X.card := by
      simpa only [Xp, Xm, Bool.not_eq_true] using
        Finset.card_filter_add_card_filter_not (s := X) (fun i => u i (ℓ, a) = true)
    exact_mod_cast hnat
  have hterm_abs : ∀ ℓ a, |term ℓ a| ≤ 1 := by
    intro ℓ a
    have h1 := hμ_abs (Xp ℓ a) (Bset ℓ a)
    have h2 := hμ_abs (Xm ℓ a) (Bset ℓ a)
    have ha1 : |((Xp ℓ a).card : ℝ) / (X.card : ℝ) * μ (Xp ℓ a) (Bset ℓ a)| ≤
        ((Xp ℓ a).card : ℝ) / (X.card : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) h1
    have ha2 : |((Xm ℓ a).card : ℝ) / (X.card : ℝ) * μ (Xm ℓ a) (Bset ℓ a)| ≤
        ((Xm ℓ a).card : ℝ) / (X.card : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) h2
    have hadd : ((Xp ℓ a).card : ℝ) / (X.card : ℝ) + ((Xm ℓ a).card : ℝ) / (X.card : ℝ) = 1 := by
      rw [← add_div, hpartX, div_self hXc.ne']
    linarith [abs_sub ((Xp ℓ a).card / (X.card : ℝ) * μ (Xp ℓ a) (Bset ℓ a))
      ((Xm ℓ a).card / (X.card : ℝ) * μ (Xm ℓ a) (Bset ℓ a))]
  have hbias_abs : ∀ ℓ a, |bias ℓ a| ≤ 1 := by
    intro ℓ a
    dsimp only [bias]
    rw [abs_div, abs_of_pos hXc, div_le_one hXc, abs_le]
    have hp := hpartX ℓ a
    have : (0 : ℝ) ≤ ((Xp ℓ a).card : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ ((Xm ℓ a).card : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith
  have hcell : ∀ ℓ a,
      p ℓ a * (term ℓ a - μ₀ * bias ℓ a) ≤
        (if p ℓ a < ε then 2 * ε else 0) + 4 * ε * p ℓ a := by
    intro ℓ a
    have hp_nn : 0 ≤ p ℓ a := by dsimp only [p]; positivity
    by_cases hlt : p ℓ a < ε
    · simp only [hlt, ↓reduceIte]
      have htb : term ℓ a - μ₀ * bias ℓ a ≤ 2 := by
        have hmb : |μ₀ * bias ℓ a| ≤ 1 := by
          rw [abs_mul]
          exact mul_le_one₀ (hμ_abs X Y) (abs_nonneg _) (hbias_abs ℓ a)
        linarith [(abs_le.mp (hterm_abs ℓ a)).2, (abs_le.mp hmb).1]
      nlinarith
    · simp only [hlt, ↓reduceIte, zero_add]
      have hp_ge : ε ≤ p ℓ a := not_lt.mp hlt
      have hBc : ε * (Y.card : ℝ) ≤ ((Bset ℓ a).card : ℝ) := by
        have : p ℓ a * (Y.card : ℝ) = ((Bset ℓ a).card : ℝ) := div_mul_cancel₀ _ hYc.ne'
        nlinarith
      have hBne : (Bset ℓ a).Nonempty := Finset.card_pos.mp (by
        have : (0 : ℝ) < ((Bset ℓ a).card : ℝ) := lt_of_lt_of_le (mul_pos hε hYc) hBc
        exact_mod_cast this)
      have hsub_err : ∀ S ⊆ X,
          |(S.card : ℝ) / (X.card : ℝ) * (μ S (Bset ℓ a) - μ₀)| ≤ 2 * ε := by
        intro S hSX
        rw [abs_mul, abs_of_nonneg (by positivity)]
        by_cases hSc : ε * (X.card : ℝ) ≤ (S.card : ℝ)
        · have hSne : S.Nonempty := Finset.card_pos.mp (by
            have : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (mul_pos hε hXc) hSc
            exact_mod_cast this)
          have hreg' := hreg_sub S hSX (Bset ℓ a) (Finset.filter_subset _ Y) hSne hBne hSc hBc
          have hμd : |μ S (Bset ℓ a) - μ₀| ≤ 2 * ε := by
            have : μ S (Bset ℓ a) - μ₀ = 2 * (edgeDensity E S (Bset ℓ a) - edgeDensity E X Y) := by
              dsimp only [μ, μ₀]; ring
            rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith
          have hSle : (S.card : ℝ) / (X.card : ℝ) ≤ 1 :=
            (div_le_one hXc).mpr (by exact_mod_cast Finset.card_le_card hSX)
          nlinarith [abs_nonneg (μ S (Bset ℓ a) - μ₀)]
        · have hSlt : (S.card : ℝ) / (X.card : ℝ) ≤ ε :=
            (div_le_iff₀ hXc).mpr (not_le.mp hSc).le
          have hμ2 : |μ S (Bset ℓ a) - μ₀| ≤ 2 :=
            le_trans (abs_sub _ _) (by linarith [hμ_abs S (Bset ℓ a), hμ_abs X Y])
          nlinarith [abs_nonneg (μ S (Bset ℓ a) - μ₀)]
      have halg : term ℓ a - μ₀ * bias ℓ a =
          ((Xp ℓ a).card : ℝ) / (X.card : ℝ) * (μ (Xp ℓ a) (Bset ℓ a) - μ₀) -
            ((Xm ℓ a).card : ℝ) / (X.card : ℝ) * (μ (Xm ℓ a) (Bset ℓ a) - μ₀) := by
        dsimp only [term, bias]; ring
      have he1 := hsub_err (Xp ℓ a) (Finset.filter_subset _ X)
      have he2 := hsub_err (Xm ℓ a) (Finset.filter_subset _ X)
      have h4 : term ℓ a - μ₀ * bias ℓ a ≤ 4 * ε := by
        rw [halg]
        linarith [(abs_le.mp he1).2, (abs_le.mp he2).1]
      nlinarith
  have hp_sum : ∀ ℓ : Fin L, ∑ a : Fin k, p ℓ a = 1 := by
    intro ℓ
    dsimp only [p]
    rw [← Finset.sum_div, ← Nat.cast_sum]
    have hpart : ∑ a : Fin k, (Y.filter (fun j => w j ℓ = a)).card = Y.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext j; simp
      · intro a₁ _ a₂ _ hne
        exact Finset.disjoint_left.mpr fun j h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart, div_self hYc.ne']
  have hbias_eq : ∑ ℓ : Fin L, ∑ a : Fin k, p ℓ a * bias ℓ a =
      (∑ i ∈ X, ∑ ℓ : Fin L, ∑ a : Fin k, p ℓ a * rad (u i (ℓ, a))) / (X.card : ℝ) := by
    have hb : ∀ ℓ a, bias ℓ a = (∑ i ∈ X, rad (u i (ℓ, a))) / (X.card : ℝ) := by
      intro ℓ a
      dsimp only [bias]
      congr 1
      have hpt : ∀ i ∈ X, rad (u i (ℓ, a)) =
          (if u i (ℓ, a) = true then (1 : ℝ) else 0) -
            (if u i (ℓ, a) = false then (1 : ℝ) else 0) := by
        intro i _; cases u i (ℓ, a) <;> simp [rad]
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_filter,
        ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        mul_one, mul_one]
    have hb' : ∀ ℓ a, p ℓ a * bias ℓ a =
        (p ℓ a * ∑ i ∈ X, rad (u i (ℓ, a))) / (X.card : ℝ) := fun ℓ a => by
      rw [hb ℓ a, mul_div_assoc]
    simp_rw [hb', ← Finset.sum_div]
    congr 1
    simp_rw [Finset.mul_sum]
    calc ∑ ℓ : Fin L, ∑ a : Fin k, ∑ i ∈ X, p ℓ a * rad (u i (ℓ, a))
        = ∑ ℓ : Fin L, ∑ i ∈ X, ∑ a : Fin k, p ℓ a * rad (u i (ℓ, a)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i ∈ X, ∑ ℓ : Fin L, ∑ a : Fin k, p ℓ a * rad (u i (ℓ, a)) :=
          Finset.sum_comm
  have hbias_bound : ∑ ℓ : Fin L, ∑ a : Fin k, p ℓ a * (μ₀ * bias ℓ a) ≤
      (∑ i ∈ X, |∑ ℓ : Fin L, ∑ a : Fin k, p ℓ a * rad (u i (ℓ, a))|) / (X.card : ℝ) := by
    have hfac : ∑ ℓ : Fin L, ∑ a : Fin k, p ℓ a * (μ₀ * bias ℓ a) =
        μ₀ * (∑ ℓ : Fin L, ∑ a : Fin k, p ℓ a * bias ℓ a) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hfac, hbias_eq]
    calc μ₀ * ((∑ i ∈ X, ∑ ℓ : Fin L, ∑ a : Fin k, p ℓ a * rad (u i (ℓ, a))) / (X.card : ℝ))
        ≤ |μ₀| *
            (|∑ i ∈ X, ∑ ℓ : Fin L, ∑ a : Fin k, p ℓ a * rad (u i (ℓ, a))| / (X.card : ℝ)) := by
          refine le_trans (le_abs_self _) ?_
          rw [abs_mul, abs_div, abs_of_pos hXc]
      _ ≤ 1 * ((∑ i ∈ X, |∑ ℓ : Fin L, ∑ a : Fin k, p ℓ a * rad (u i (ℓ, a))|) / (X.card : ℝ)) :=
          mul_le_mul (hμ_abs X Y)
            (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hXc.le)
            (div_nonneg (abs_nonneg _) hXc.le) zero_le_one
      _ = (∑ i ∈ X, |∑ ℓ : Fin L, ∑ a : Fin k, p ℓ a * rad (u i (ℓ, a))|) / (X.card : ℝ) :=
          one_mul _
  have herr_sum : ∑ ℓ : Fin L, ∑ a : Fin k, p ℓ a * (term ℓ a - μ₀ * bias ℓ a) ≤
      2 * (L : ℝ) * (k : ℝ) * ε + 4 * (L : ℝ) * ε := by
    calc ∑ ℓ : Fin L, ∑ a : Fin k, p ℓ a * (term ℓ a - μ₀ * bias ℓ a)
        ≤ ∑ ℓ : Fin L, ∑ a : Fin k, ((if p ℓ a < ε then 2 * ε else 0) + 4 * ε * p ℓ a) :=
          Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun a _ => hcell ℓ a
      _ ≤ ∑ ℓ : Fin L, (∑ _a : Fin k, 2 * ε + 4 * ε * ∑ a : Fin k, p ℓ a) := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          refine add_le_add (Finset.sum_le_sum fun a _ => ?_) le_rfl
          by_cases h : p ℓ a < ε <;> simp [h, hε.le]
      _ = 2 * (L : ℝ) * (k : ℝ) * ε + 4 * (L : ℝ) * ε := by
          simp_rw [hp_sum, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
  have hsplit_tot : ∑ ℓ : Fin L, ∑ a : Fin k, p ℓ a * term ℓ a =
      (∑ ℓ : Fin L, ∑ a : Fin k, p ℓ a * (term ℓ a - μ₀ * bias ℓ a)) +
        (∑ ℓ : Fin L, ∑ a : Fin k, p ℓ a * (μ₀ * bias ℓ a)) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hdecomp, hsplit_tot]
  linarith

/-- Single-table expectation and McDiarmid lower-tail bound for the empirical `k`-tuple functional
in `exists_dense_no_large_epsRegular_any_density`. -/
private lemma majAddr_single_table_tail {n k L : ℕ} (hL3 : 3 ≤ L) (hk1 : 1 ≤ k)
    (w : Fin n → Fin L → Fin k) {M Wstar : ℝ}
    (hlogM_ge1 : 1 ≤ Real.log (2 * Real.exp 1 * M))
    (hWstar_pos : 0 < Wstar)
    (hWstar_ub : Wstar ≤ (L : ℝ) / (625 * Real.log (2 * Real.exp 1 * M)))
    (js : Fin k → Fin n)
    (hjsW : (∑ ℓ : Fin L, ∑ a : Fin k,
      ((((Finset.univ : Finset (Fin k)).filter (fun q => w (js q) ℓ = a)).card : ℝ) /
        (k : ℝ)) ^ 2) ≤ Wstar) :
    (((Finset.univ : Finset (Fin L × Fin k → Bool)).filter (fun tbl =>
      ((∑ q : Fin k, |∑ ℓ : Fin L, rad (tbl (ℓ, w (js q) ℓ))|) / (k : ℝ) -
        |(∑ q : Fin k, ∑ ℓ : Fin L, rad (tbl (ℓ, w (js q) ℓ))) / (k : ℝ)|) /
        Real.sqrt (L : ℝ) ≤ 1 / 7)).card : ℝ) ≤
      ((Fintype.card (Fin L × Fin k → Bool) : ℕ) : ℝ) *
        Real.exp (-(2 * Real.log (2 * Real.exp 1 * M))) := by
  have hL1 : 1 ≤ L := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
  have hsqL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
  let phat (js' : Fin k → Fin n) (ℓ : Fin L) (a : Fin k) : ℝ :=
    (((Finset.univ : Finset (Fin k)).filter (fun q => w (js' q) ℓ = a)).card : ℝ) / (k : ℝ)
  let What (js' : Fin k → Fin n) : ℝ := ∑ ℓ : Fin L, ∑ a : Fin k, (phat js' ℓ a) ^ 2
  let Φ (js' : Fin k → Fin n) (tbl : Fin L × Fin k → Bool) : ℝ :=
    ((∑ q : Fin k, |∑ ℓ : Fin L, rad (tbl (ℓ, w (js' q) ℓ))|) / (k : ℝ) -
      |(∑ q : Fin k, ∑ ℓ : Fin L, rad (tbl (ℓ, w (js' q) ℓ))) / (k : ℝ)|) /
      Real.sqrt (L : ℝ)
  set Tcard : ℝ := ((Fintype.card (Fin L × Fin k → Bool) : ℕ) : ℝ)
  have hTpos : 0 < Tcard := by
    dsimp only [Tcard]
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    positivity
  -- Expectation of `Φ js` is at least `3 / 8 - 1 / 14 = 17 / 56`
  have hmean_G : (3 / 8 : ℝ) * Tcard ≤
      ∑ tbl : Fin L × Fin k → Bool,
        (∑ q : Fin k, |∑ ℓ : Fin L, rad (tbl (ℓ, w (js q) ℓ))|) / (k : ℝ) /
          Real.sqrt (L : ℝ) := by
    have hmv : (∑ tbl : Fin L × Fin k → Bool,
        (∑ q : Fin k, |∑ ℓ : Fin L, rad (tbl (ℓ, w (js q) ℓ))|) / (k : ℝ) / Real.sqrt (L : ℝ)) =
        (∑ q : Fin k, ∑ tbl : Fin L × Fin k → Bool,
          |∑ ℓ : Fin L, rad (tbl (ℓ, w (js q) ℓ))| / Real.sqrt (L : ℝ)) / (k : ℝ) := by
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun tbl _ => ?_
      rw [← Finset.sum_div, div_right_comm]
    rw [hmv, le_div_iff₀ hk_pos]
    calc (3 / 8 : ℝ) * Tcard * (k : ℝ)
        = ∑ _q : Fin k, (3 / 8 : ℝ) * Tcard := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ q : Fin k, ∑ tbl : Fin L × Fin k → Bool,
            |∑ ℓ : Fin L, rad (tbl (ℓ, w (js q) ℓ))| / Real.sqrt (L : ℝ) :=
          Finset.sum_le_sum fun q _ => rademacher_table_abs_ge hL1 (w (js q))
  have hZ_rew : ∀ tbl : Fin L × Fin k → Bool,
      (∑ q : Fin k, ∑ ℓ : Fin L, rad (tbl (ℓ, w (js q) ℓ))) / (k : ℝ) =
        ∑ p : Fin L × Fin k, phat js p.1 p.2 * rad (tbl p) := by
    intro tbl
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun q => w (js q) ℓ)
      (fun _ _ => Finset.mem_univ _), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : ∑ q : Fin k with w (js q) ℓ = a, rad (tbl (ℓ, w (js q) ℓ)) =
        (((Finset.univ : Finset (Fin k)).filter (fun q => w (js q) ℓ = a)).card : ℝ) *
          rad (tbl (ℓ, a)) := by
      rw [Finset.sum_congr rfl (fun q hq => by rw [(Finset.mem_filter.mp hq).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [this, mul_div_right_comm]
  have hZ_l2 : ∑ tbl : Fin L × Fin k → Bool,
      (∑ p : Fin L × Fin k, phat js p.1 p.2 * rad (tbl p)) ^ 2 = Tcard * What js := by
    have hexp : ∀ tbl : Fin L × Fin k → Bool,
        (∑ p : Fin L × Fin k, phat js p.1 p.2 * rad (tbl p)) ^ 2 =
          ∑ p₁ : Fin L × Fin k, ∑ p₂ : Fin L × Fin k,
            phat js p₁.1 p₁.2 * phat js p₂.1 p₂.2 * (rad (tbl p₁) * rad (tbl p₂)) := by
      intro tbl
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p₂ _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : ∑ p₁ : Fin L × Fin k, ∑ tbl : Fin L × Fin k → Bool,
        ∑ p₂ : Fin L × Fin k,
          phat js p₁.1 p₁.2 * phat js p₂.1 p₂.2 * (rad (tbl p₁) * rad (tbl p₂)) =
        ∑ p₁ : Fin L × Fin k, ∑ p₂ : Fin L × Fin k,
          phat js p₁.1 p₁.2 * phat js p₂.1 p₂.2 *
            ∑ tbl : Fin L × Fin k → Bool, rad (tbl p₁) * rad (tbl p₂) :=
      Finset.sum_congr rfl fun p₁ _ => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p₂ _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    have horth : ∀ p₁ p₂ : Fin L × Fin k,
        ∑ tbl : Fin L × Fin k → Bool, rad (tbl p₁) * rad (tbl p₂) =
          if p₁ = p₂ then Tcard else 0 := by
      intro p₁ p₂
      by_cases hp : p₁ = p₂
      · subst hp
        simp only [↓reduceIte, ← sq, rad_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one, Tcard]
      · simp only [hp, ↓reduceIte]
        let tog : (Fin L × Fin k → Bool) → (Fin L × Fin k → Bool) :=
          fun tbl x => if x = p₁ then !(tbl x) else tbl x
        have hneg : ∑ tbl : Fin L × Fin k → Bool, rad (tbl p₁) * rad (tbl p₂) =
            -(∑ tbl : Fin L × Fin k → Bool, rad (tbl p₁) * rad (tbl p₂)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun tbl _ => tog tbl) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro t₁ _ t₂ _ heq
            ext x
            have := congrFun heq x
            by_cases hx : x = p₁ <;> simpa [tog, hx] using this
          · intro t _
            refine ⟨tog t, Finset.mem_univ _, funext fun x => ?_⟩
            by_cases hx : x = p₁ <;> simp [tog, hx]
          · intro t _
            have hp2 : p₂ ≠ p₁ := Ne.symm hp
            simp [tog, hp2, rad_not]
        linarith
    simp_rw [horth]
    have hdiag : ∀ p₁ : Fin L × Fin k,
        ∑ p₂ : Fin L × Fin k,
          phat js p₁.1 p₁.2 * phat js p₂.1 p₂.2 * (if p₁ = p₂ then Tcard else 0) =
        Tcard * (phat js p₁.1 p₁.2) ^ 2 := by
      intro p₁
      have : ∑ p₂ : Fin L × Fin k,
          phat js p₁.1 p₁.2 * phat js p₂.1 p₂.2 * (if p₁ = p₂ then Tcard else 0) =
          ∑ p₂ : Fin L × Fin k,
            if p₁ = p₂ then Tcard * (phat js p₁.1 p₁.2) ^ 2 else 0 :=
        Finset.sum_congr rfl fun p₂ _ => by
          by_cases h : p₁ = p₂
          · subst h; simp; ring
          · simp [h]
      rw [this]; simp
    simp_rw [hdiag, ← Finset.mul_sum]
    rw [Fintype.sum_prod_type]
  have hmean_Z : ∑ tbl : Fin L × Fin k → Bool,
      |(∑ q : Fin k, ∑ ℓ : Fin L, rad (tbl (ℓ, w (js q) ℓ))) / (k : ℝ)| /
        Real.sqrt (L : ℝ) ≤ (1 / 14 : ℝ) * Tcard := by
    simp_rw [hZ_rew]
    rw [← Finset.sum_div]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin L × Fin k → Bool))
      (fun tbl => |∑ p : Fin L × Fin k, phat js p.1 p.2 * rad (tbl p)|) (fun _ => 1)
    simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hZ_l2] at hcs
    have hsq_le : (∑ tbl : Fin L × Fin k → Bool,
        |∑ p : Fin L × Fin k, phat js p.1 p.2 * rad (tbl p)|) ^ 2 ≤
        ((1 / 14 : ℝ) * Tcard * Real.sqrt (L : ℝ)) ^ 2 := by
      have hrhs : ((1 / 14 : ℝ) * Tcard * Real.sqrt (L : ℝ)) ^ 2 =
          Tcard ^ 2 * ((L : ℝ) / 196) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hL_pos.le]; ring
      rw [hrhs]
      have hw196 : What js ≤ (L : ℝ) / 196 :=
        le_trans hjsW (le_trans hWstar_ub
          (div_le_div_of_nonneg_left hL_pos.le (by norm_num) (by linarith)))
      refine le_trans hcs ?_
      have hm := mul_le_mul_of_nonneg_right hw196 (sq_nonneg Tcard)
      linarith
    rw [div_le_iff₀ hsqL_pos]
    exact le_of_sq_le_sq hsq_le
      (mul_nonneg (mul_nonneg (by norm_num) hTpos.le) hsqL_pos.le)
  have hmean_Φ : (17 / 56 : ℝ) ≤ (∑ tbl : Fin L × Fin k → Bool, Φ js tbl) / Tcard := by
    rw [le_div_iff₀ hTpos]
    have hsplit : ∑ tbl : Fin L × Fin k → Bool, Φ js tbl =
        (∑ tbl : Fin L × Fin k → Bool,
          (∑ q : Fin k, |∑ ℓ : Fin L, rad (tbl (ℓ, w (js q) ℓ))|) / (k : ℝ) /
            Real.sqrt (L : ℝ)) -
        (∑ tbl : Fin L × Fin k → Bool,
          |(∑ q : Fin k, ∑ ℓ : Fin L, rad (tbl (ℓ, w (js q) ℓ))) / (k : ℝ)| /
            Real.sqrt (L : ℝ)) := by
      dsimp only [Φ]; simp_rw [sub_div]; rw [Finset.sum_sub_distrib]
    rw [hsplit]
    linarith
  -- Bounded differences of `Φ js` in each coordinate `p = (ℓ₀, a₀)`
  let c : Fin L × Fin k → ℝ := fun p => 4 * phat js p.1 p.2 / Real.sqrt (L : ℝ)
  have hlip : ∀ (tbl : Fin L × Fin k → Bool) (p : Fin L × Fin k),
      |Φ js (Function.update tbl p true) - Φ js (Function.update tbl p false)| ≤ c p := by
    intro tbl p
    set t1 := Function.update tbl p true
    set t0 := Function.update tbl p false
    have hq_diff : ∀ q : Fin k,
        |(∑ ℓ : Fin L, rad (t1 (ℓ, w (js q) ℓ))) -
          (∑ ℓ : Fin L, rad (t0 (ℓ, w (js q) ℓ)))| ≤
        if w (js q) p.1 = p.2 then 2 else 0 := by
      intro q
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hterm : ∀ ℓ : Fin L,
          |rad (t1 (ℓ, w (js q) ℓ)) - rad (t0 (ℓ, w (js q) ℓ))| =
            if ℓ = p.1 ∧ w (js q) p.1 = p.2 then 2 else 0 := by
        intro ℓ
        by_cases he : (ℓ, w (js q) ℓ) = p
        · have h1 : ℓ = p.1 := (Prod.mk.inj he).1
          have h2 : w (js q) p.1 = p.2 := h1 ▸ (Prod.mk.inj he).2
          rw [if_pos ⟨h1, h2⟩]
          dsimp only [t1, t0]
          rw [he, Function.update_self, Function.update_self]
          norm_num [rad]
        · have hnot : ¬ (ℓ = p.1 ∧ w (js q) p.1 = p.2) := by
            rintro ⟨h1, h2⟩
            exact he (Prod.ext h1 (h1.symm ▸ h2))
          simp [t1, t0, he, hnot]
      simp_rw [hterm]
      by_cases hw : w (js q) p.1 = p.2
      · simp [hw]
      · simp [hw]
    have hsum_ind : (∑ q : Fin k, (if w (js q) p.1 = p.2 then (2 : ℝ) else 0)) / (k : ℝ) =
        2 * phat js p.1 p.2 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_assoc]
    have hG_diff :
        |(∑ q : Fin k, |∑ ℓ : Fin L, rad (t1 (ℓ, w (js q) ℓ))|) / (k : ℝ) -
          (∑ q : Fin k, |∑ ℓ : Fin L, rad (t0 (ℓ, w (js q) ℓ))|) / (k : ℝ)| ≤
        2 * phat js p.1 p.2 := by
      rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hk_pos, ← hsum_ind]
      refine div_le_div_of_nonneg_right
        (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun q _ => ?_)) hk_pos.le
      exact le_trans (abs_abs_sub_abs_le_abs_sub _ _) (hq_diff q)
    have hZ_diff :
        |(|(∑ q : Fin k, ∑ ℓ : Fin L, rad (t1 (ℓ, w (js q) ℓ))) / (k : ℝ)| -
          |(∑ q : Fin k, ∑ ℓ : Fin L, rad (t0 (ℓ, w (js q) ℓ))) / (k : ℝ)|)| ≤
        2 * phat js p.1 p.2 := by
      refine le_trans (abs_abs_sub_abs_le_abs_sub _ _) ?_
      rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hk_pos, ← hsum_ind]
      exact div_le_div_of_nonneg_right
        (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun q _ => hq_diff q))
        hk_pos.le
    dsimp only [Φ, c]
    rw [← sub_div, abs_div, abs_of_pos hsqL_pos]
    refine div_le_div_of_nonneg_right ?_ hsqL_pos.le
    have hrearr : ∀ a b c' d : ℝ, (a - b) - (c' - d) = (a - c') - (b - d) :=
      fun _ _ _ _ => by ring
    rw [hrearr]
    exact le_trans (abs_sub _ _) (by linarith [hG_diff, hZ_diff])
  have hc_sum : ∑ p : Fin L × Fin k, (c p) ^ 2 ≤ 16 * Wstar / (L : ℝ) := by
    dsimp only [c]
    simp_rw [div_pow, mul_pow, Real.sq_sqrt hL_pos.le]
    rw [← Finset.sum_div, Fintype.sum_prod_type]
    have hf1 : (∑ x : Fin L, ∑ y : Fin k, (4 : ℝ) ^ 2 * (phat js x y) ^ 2) =
        (4 : ℝ) ^ 2 * ∑ x : Fin L, ∑ y : Fin k, (phat js x y) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    rw [hf1]
    refine div_le_div_of_nonneg_right ?_ hL_pos.le
    have : (4 : ℝ) ^ 2 = 16 := by norm_num
    rw [this]
    exact mul_le_mul_of_nonneg_left hjsW (by norm_num)
  have hc_nn : ∀ p : Fin L × Fin k, 0 ≤ c p := fun p =>
    div_nonneg (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) hk_pos.le)) hsqL_pos.le
  have hV_pos : 0 < 16 * Wstar / (L : ℝ) :=
    div_pos (mul_pos (by norm_num) hWstar_pos) hL_pos
  have hmcd := rademacher_mcdiarmid_lower (Φ js) c hc_nn hlip
    (Δ := 9 / 56) (V := 16 * Wstar / (L : ℝ)) (by norm_num) hV_pos hc_sum
  have hsub : ((Finset.univ : Finset (Fin L × Fin k → Bool)).filter
      (fun tbl => Φ js tbl ≤ 1 / 7)).card ≤
      ((Finset.univ : Finset (Fin L × Fin k → Bool)).filter
        (fun tbl => Φ js tbl ≤
          (∑ v : Fin L × Fin k → Bool, Φ js v) / Tcard - 9 / 56)).card :=
    Finset.card_le_card fun tbl htbl => Finset.mem_filter.mpr
      ⟨Finset.mem_univ tbl, by linarith [(Finset.mem_filter.mp htbl).2, hmean_Φ]⟩
  have hexp_cmp : 2 * Real.log (2 * Real.exp 1 * M) ≤
      2 * (9 / 56 : ℝ) ^ 2 / (16 * Wstar / (L : ℝ)) := by
    have h1 : 16 * Wstar / (L : ℝ) ≤ 16 / (625 * Real.log (2 * Real.exp 1 * M)) := by
      have hmul : 16 * Wstar ≤ 16 * ((L : ℝ) / (625 * Real.log (2 * Real.exp 1 * M))) :=
        mul_le_mul_of_nonneg_left hWstar_ub (by norm_num)
      have hdiv := div_le_div_of_nonneg_right hmul hL_pos.le
      have heq : 16 * ((L : ℝ) / (625 * Real.log (2 * Real.exp 1 * M))) / (L : ℝ) =
          16 / (625 * Real.log (2 * Real.exp 1 * M)) := by
        have hne1 : (L : ℝ) ≠ 0 := hL_pos.ne'
        have hne2 : (625 : ℝ) * Real.log (2 * Real.exp 1 * M) ≠ 0 := by linarith
        field_simp
      rwa [heq] at hdiv
    calc 2 * Real.log (2 * Real.exp 1 * M)
        ≤ 2 * (9 / 56 : ℝ) ^ 2 / (16 / (625 * Real.log (2 * Real.exp 1 * M))) := by
          have hsimp : 2 * (9 / 56 : ℝ) ^ 2 /
              (16 / (625 * Real.log (2 * Real.exp 1 * M))) =
              (2 * (9 / 56 : ℝ) ^ 2 * 625 / 16) * Real.log (2 * Real.exp 1 * M) := by
            field_simp
          rw [hsimp]
          have hcoef : (2 : ℝ) ≤ 2 * (9 / 56 : ℝ) ^ 2 * 625 / 16 := by norm_num
          nlinarith
      _ ≤ 2 * (9 / 56 : ℝ) ^ 2 / (16 * Wstar / (L : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
  refine le_trans (by exact_mod_cast hsub) (le_trans hmcd ?_)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hTpos.le

/-- Union bound over `k`-tuples `js : Fin k → Fin n` with `What js ≤ Wstar` and subsets
`S ⊆ Fin n` of size `h = ⌈n / (2 * M)⌉` for the bad event in
`exists_dense_no_large_epsRegular_any_density`. -/
private lemma majAddr_bad_union_bound {n k L : ℕ} (hn1 : 1 ≤ n)
    {M : ℝ} (hM : 1 ≤ M) (hlog2eM_ge1 : 1 ≤ Real.log (2 * Real.exp 1 * M))
    (hnM : (k : ℝ) * Real.log (n : ℝ) + 1 ≤ (n : ℝ) / (2 * M))
    (What : (Fin k → Fin n) → ℝ) (Wstar : ℝ)
    (Φ : (Fin k → Fin n) → (Fin L × Fin k → Bool) → ℝ)
    (hsingle_tbl : ∀ js : Fin k → Fin n, What js ≤ Wstar →
      (((Finset.univ : Finset (Fin L × Fin k → Bool)).filter
        (fun tbl => Φ js tbl ≤ 1 / 7)).card : ℝ) ≤
        ((Fintype.card (Fin L × Fin k → Bool) : ℕ) : ℝ) *
          Real.exp (-(2 * Real.log (2 * Real.exp 1 * M)))) :
    let h : ℕ := Nat.ceil ((n : ℝ) / (2 * M))
    (((Finset.univ : Finset (Fin n → Fin L × Fin k → Bool)).filter (fun u =>
      ∃ js : Fin k → Fin n, What js ≤ Wstar ∧
        ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard h,
          ∀ i ∈ S, Φ js (u i) ≤ 1 / 7)).card : ℝ) <
      ((Fintype.card (Fin n → Fin L × Fin k → Bool) : ℕ) : ℝ) / 2 := by
  intro h
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hh1 : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hh_ge : (n : ℝ) / (2 * M) ≤ (h : ℝ) := Nat.le_ceil _
  have hhn : h ≤ n := Nat.ceil_le.mpr (div_le_self hn_pos.le (by linarith))
  let Bad (u : Fin n → Fin L × Fin k → Bool) : Prop :=
    ∃ js : Fin k → Fin n, What js ≤ Wstar ∧
      ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard h,
        ∀ i ∈ S, Φ js (u i) ≤ 1 / 7
  set Ucard : ℝ := ((Fintype.card (Fin n → Fin L × Fin k → Bool) : ℕ) : ℝ)
  have hUpos : 0 < Ucard := by
    dsimp only [Ucard]
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    positivity
  have htuple_S : ∀ js : Fin k → Fin n, What js ≤ Wstar →
      ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard h,
      (((Finset.univ : Finset (Fin n → Fin L × Fin k → Bool)).filter
        (fun u => ∀ i ∈ S, Φ js (u i) ≤ 1 / 7)).card : ℝ) ≤
        Ucard * (2 * Real.exp 1 * M) ^ (-(2 * (h : ℝ))) := by
    intro js hjsW S hS
    have hSc : S.card = h := (Finset.mem_powersetCard.mp hS).2
    let Low :=
      (Finset.univ : Finset (Fin L × Fin k → Bool)).filter (fun tbl => Φ js tbl ≤ 1 / 7)
    let Sc := (Finset.univ : Finset (Fin n)) \ S
    have hScc : Sc.card = n - h := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), hSc, Finset.card_univ,
        Fintype.card_fin]
    have hprod : ((Finset.univ : Finset (Fin n → Fin L × Fin k → Bool)).filter
        (fun u => ∀ i ∈ S, u i ∈ Low)).card =
        Low.card ^ h * (Fintype.card (Fin L × Fin k → Bool)) ^ (n - h) := by
      have h1 : Low.card ^ h = Fintype.card (S → Low) := by
        rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, hSc]
      have h2 : (Fintype.card (Fin L × Fin k → Bool)) ^ (n - h) =
          Fintype.card (Sc → Fin L × Fin k → Bool) := by
        have hcf := Fintype.card_fun (α := Sc) (β := Fin L × Fin k → Bool)
        rw [hcf, Fintype.card_coe, hScc]
      rw [h1, h2, ← Fintype.card_prod, ← Finset.card_univ]
      refine Finset.card_bij
        (fun u hu => (fun i : S => ⟨u i.1, (Finset.mem_filter.mp hu).2 i.1 i.2⟩,
          fun j : Sc => u j.1))
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro u₁ _ u₂ _ heq
        rcases Prod.mk.inj heq with ⟨ha, hb⟩
        funext i
        by_cases hi : i ∈ S
        · exact congrArg Subtype.val (congrFun ha ⟨i, hi⟩)
        · exact congrFun hb ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
      · rintro ⟨f, g⟩ _
        refine ⟨fun i => if hi : i ∈ S then (f ⟨i, hi⟩).1 else
          g ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun i hi => by simp [hi, (f ⟨i, hi⟩).2]⟩
        · refine Prod.ext ?_ ?_
          · funext ⟨i, hi⟩; apply Subtype.ext; simp [hi]
          · funext ⟨j, hj⟩; simp [(Finset.mem_sdiff.mp hj).2]
    have hfeq : ((Finset.univ : Finset (Fin n → Fin L × Fin k → Bool)).filter
        (fun u => ∀ i ∈ S, Φ js (u i) ≤ 1 / 7)) =
        (Finset.univ.filter fun u => ∀ i ∈ S, u i ∈ Low) := by ext u; simp [Low]
    have hLow_le : (Low.card : ℝ) ≤
        ((Fintype.card (Fin L × Fin k → Bool) : ℕ) : ℝ) *
          (2 * Real.exp 1 * M) ^ (-(2 : ℝ)) := by
      have hrw : Real.exp (-(2 * Real.log (2 * Real.exp 1 * M))) =
          (2 * Real.exp 1 * M) ^ (-(2 : ℝ)) := by
        rw [Real.rpow_def_of_pos (by positivity)]; congr 1; ring
      exact hrw ▸ hsingle_tbl js hjsW
    have hUtot : Ucard =
        ((Fintype.card (Fin L × Fin k → Bool) : ℕ) : ℝ) ^ h *
        ((Fintype.card (Fin L × Fin k → Bool) : ℕ) : ℝ) ^ (n - h) := by
      rw [← pow_add, Nat.add_sub_cancel' hhn]
      dsimp only [Ucard]
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [hfeq]
    calc (((Finset.univ : Finset (Fin n → Fin L × Fin k → Bool)).filter
          (fun u => ∀ i ∈ S, u i ∈ Low)).card : ℝ)
        = (Low.card : ℝ) ^ h *
            ((Fintype.card (Fin L × Fin k → Bool) : ℕ) : ℝ) ^ (n - h) := by
          exact_mod_cast hprod
      _ ≤ (((Fintype.card (Fin L × Fin k → Bool) : ℕ) : ℝ) *
            (2 * Real.exp 1 * M) ^ (-(2 : ℝ))) ^ h *
            ((Fintype.card (Fin L × Fin k → Bool) : ℕ) : ℝ) ^ (n - h) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hLow_le h) (by positivity)
      _ = Ucard * (2 * Real.exp 1 * M) ^ (-(2 * (h : ℝ))) := by
          rw [mul_pow, ← Real.rpow_natCast ((2 * Real.exp 1 * M) ^ _),
            ← Real.rpow_mul (by positivity), hUtot]
          have : -(2 : ℝ) * (h : ℝ) = -(2 * (h : ℝ)) := by ring
          rw [this]; ring
  let Jset := (Finset.univ : Finset (Fin k → Fin n)).filter (fun js => What js ≤ Wstar)
  have hsub : (Finset.univ : Finset (Fin n → Fin L × Fin k → Bool)).filter Bad ⊆
      Jset.biUnion fun js =>
        ((Finset.univ : Finset (Fin n)).powersetCard h).biUnion fun S =>
          Finset.univ.filter fun u => ∀ i ∈ S, Φ js (u i) ≤ 1 / 7 := by
    intro u hu
    rcases (Finset.mem_filter.mp hu).2 with ⟨js, hjs, S, hS, huS⟩
    exact Finset.mem_biUnion.mpr ⟨js, Finset.mem_filter.mpr ⟨Finset.mem_univ js, hjs⟩,
      Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huS⟩⟩⟩
  have hunion :
      (((Finset.univ : Finset (Fin n → Fin L × Fin k → Bool)).filter Bad).card : ℝ) ≤
      (n : ℝ) ^ k * (n.choose h : ℝ) *
        (Ucard * (2 * Real.exp 1 * M) ^ (-(2 * (h : ℝ)))) := by
    have h1 :
        (((Finset.univ : Finset (Fin n → Fin L × Fin k → Bool)).filter Bad).card : ℝ) ≤
        ∑ js ∈ Jset, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard h,
          (((Finset.univ : Finset (Fin n → Fin L × Fin k → Bool)).filter
            (fun u => ∀ i ∈ S, Φ js (u i) ≤ 1 / 7)).card : ℝ) := by
      refine le_trans (Nat.cast_le.mpr (le_trans (Finset.card_le_card hsub)
        Finset.card_biUnion_le)) ?_
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum fun _ _ =>
        le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) (by rw [Nat.cast_sum])
    have hJc : (Jset.card : ℝ) ≤ (n : ℝ) ^ k := by
      have : Jset.card ≤ n ^ k := by
        simpa [Fintype.card_fun, Fintype.card_fin] using Finset.card_le_univ Jset
      exact_mod_cast this
    calc (((Finset.univ : Finset (Fin n → Fin L × Fin k → Bool)).filter Bad).card : ℝ)
        ≤ ∑ _js ∈ Jset, ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard h,
            Ucard * (2 * Real.exp 1 * M) ^ (-(2 * (h : ℝ))) :=
          le_trans h1 (Finset.sum_le_sum fun js hjs =>
            Finset.sum_le_sum fun S hS => htuple_S js (Finset.mem_filter.mp hjs).2 S hS)
      _ = (Jset.card : ℝ) * (n.choose h : ℝ) *
            (Ucard * (2 * Real.exp 1 * M) ^ (-(2 * (h : ℝ)))) := by
          simp [Finset.card_powersetCard, mul_assoc]
      _ ≤ (n : ℝ) ^ k * (n.choose h : ℝ) *
            (Ucard * (2 * Real.exp 1 * M) ^ (-(2 * (h : ℝ)))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hJc (Nat.cast_nonneg _)) (by positivity)
  have hch_cancel : (n.choose h : ℝ) * (2 * Real.exp 1 * M) ^ (-(h : ℝ)) ≤ 1 := by
    have hbase : Real.exp 1 * (n : ℝ) / (h : ℝ) ≤ 2 * Real.exp 1 * M := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hh1)]
      have := mul_le_mul_of_nonneg_left hh_ge (show 0 ≤ 2 * Real.exp 1 * M by positivity)
      have hsimp : 2 * Real.exp 1 * M * ((n : ℝ) / (2 * M)) = Real.exp 1 * (n : ℝ) := by
        field_simp
      linarith
    calc (n.choose h : ℝ) * (2 * Real.exp 1 * M) ^ (-(h : ℝ))
        ≤ (2 * Real.exp 1 * M) ^ h * (2 * Real.exp 1 * M) ^ (-(h : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (le_trans (choose_le_exp_mul_div_pow n h hh1)
              (pow_le_pow_left₀ (by positivity) hbase h)) (by positivity)
      _ = 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity), add_neg_cancel,
            Real.rpow_zero]
  have hnk_cancel : (n : ℝ) ^ k * (2 * Real.exp 1 * M) ^ (-(h : ℝ)) < 1 / 2 := by
    have hexp_lt : (k : ℝ) * Real.log (n : ℝ) - (h : ℝ) * Real.log (2 * Real.exp 1 * M) <
        Real.log (1 / 2) := by
      have hh_lb : (k : ℝ) * Real.log (n : ℝ) + 1 ≤ (h : ℝ) := le_trans hnM hh_ge
      have hmul : (h : ℝ) ≤ (h : ℝ) * Real.log (2 * Real.exp 1 * M) :=
        le_mul_of_one_le_right (Nat.cast_nonneg h) hlog2eM_ge1
      have hloghalf : -(1 : ℝ) < Real.log (1 / 2) := by
        rw [one_div, Real.log_inv]
        have : Real.log 2 < 1 := lt_trans log_two_lt (by norm_num)
        linarith
      linarith
    have hlhs : (n : ℝ) ^ k * (2 * Real.exp 1 * M) ^ (-(h : ℝ)) =
        Real.exp ((k : ℝ) * Real.log (n : ℝ) - (h : ℝ) * Real.log (2 * Real.exp 1 * M)) := by
      rw [sub_eq_add_neg, Real.exp_add,
        ← Real.log_pow, Real.exp_log (pow_pos hn_pos k),
        Real.rpow_def_of_pos (by positivity)]
      congr 2; ring
    rw [hlhs, ← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
    exact Real.exp_lt_exp.mpr hexp_lt
  have hsplit_r : (2 * Real.exp 1 * M) ^ (-(2 * (h : ℝ))) =
      (2 * Real.exp 1 * M) ^ (-(h : ℝ)) * (2 * Real.exp 1 * M) ^ (-(h : ℝ)) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  calc (((Finset.univ : Finset (Fin n → Fin L × Fin k → Bool)).filter Bad).card : ℝ)
      ≤ ((n : ℝ) ^ k * (2 * Real.exp 1 * M) ^ (-(h : ℝ))) *
          ((n.choose h : ℝ) * (2 * Real.exp 1 * M) ^ (-(h : ℝ))) * Ucard := by
        refine le_trans hunion (le_of_eq ?_)
        rw [hsplit_r]; ring
    _ ≤ ((n : ℝ) ^ k * (2 * Real.exp 1 * M) ^ (-(h : ℝ))) * 1 * Ucard :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hch_cancel (by positivity)) hUpos.le
    _ < Ucard / 2 := by
        have := mul_lt_mul_of_pos_right hnk_cancel hUpos
        linarith

/-- Double-Markov extraction of a well-spread `k`-tuple `js` (`What js ≤ Wstar`) and an `h`-element
subset `S ⊆ X` with `Φ js (u i) ≤ 1 / 7` for all `i ∈ S`. -/
private lemma majAddr_double_markov {n k : ℕ} {X : Finset (Fin n)} (hXne : X.Nonempty)
    {M Wstar : ℝ} (hWstar_pos : 0 < Wstar) (hXM : (n : ℝ) / M ≤ (X.card : ℝ))
    (tuples : Finset (Fin k → Fin n)) (htup_pos : (0 : ℝ) < (tuples.card : ℝ))
    (What : (Fin k → Fin n) → ℝ) (hWhat_nn : ∀ js, 0 ≤ What js)
    (Φu : (Fin k → Fin n) → Fin n → ℝ) (hΦ_nn : ∀ js i, 0 ≤ Φu js i)
    (hΦ_avg : (∑ js ∈ tuples, (∑ i ∈ X, Φu js i) / (X.card : ℝ)) / (tuples.card : ℝ) ≤ 1 / 16)
    (hWhat_avg : (∑ js ∈ tuples, What js) / (tuples.card : ℝ) ≤ Wstar / 8) :
    ∃ js : Fin k → Fin n, What js ≤ Wstar ∧
      ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (Nat.ceil ((n : ℝ) / (2 * M))),
        ∀ i ∈ S, Φu js i ≤ 1 / 7 := by
  have hXc : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hXne.card_pos
  set h : ℕ := Nat.ceil ((n : ℝ) / (2 * M))
  let GoodT := tuples.filter fun js => What js ≤ Wstar
  have hGoodT_card : (7 / 8 : ℝ) * (tuples.card : ℝ) ≤ (GoodT.card : ℝ) := by
    set BadT := tuples \ GoodT
    have hmb : Wstar * (BadT.card : ℝ) ≤ ∑ js ∈ tuples, What js := by
      calc Wstar * (BadT.card : ℝ)
          = ∑ _js ∈ BadT, Wstar := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ js ∈ BadT, What js := Finset.sum_le_sum fun js hjs => by
            rcases Finset.mem_sdiff.mp hjs with ⟨hjt, hng⟩
            exact (not_le.mp fun hle => hng (Finset.mem_filter.mpr ⟨hjt, hle⟩)).le
        _ ≤ ∑ js ∈ tuples, What js :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
              fun js _ _ => hWhat_nn js
    have hbt : (BadT.card : ℝ) ≤ (tuples.card : ℝ) / 8 := by
      have hsum_le : ∑ js ∈ tuples, What js ≤ Wstar / 8 * (tuples.card : ℝ) :=
        (div_le_iff₀ htup_pos).mp hWhat_avg
      exact le_of_mul_le_mul_left (by linarith) hWstar_pos
    have hpart : (GoodT.card : ℝ) + (BadT.card : ℝ) = (tuples.card : ℝ) := by
      have hsub : GoodT ⊆ tuples := Finset.filter_subset _ tuples
      have heq : BadT.card + GoodT.card = tuples.card := Finset.card_sdiff_add_card_eq_card hsub
      exact_mod_cast (add_comm GoodT.card BadT.card).trans heq
    linarith
  have hGoodT_ne : GoodT.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < (GoodT.card : ℝ) := lt_of_lt_of_le (by positivity) hGoodT_card
    exact_mod_cast this)
  have hex_js : ∃ js ∈ GoodT, (∑ i ∈ X, Φu js i) / (X.card : ℝ) ≤ 1 / 14 := by
    by_contra hno
    have hgt : ∀ js ∈ GoodT, (1 / 14 : ℝ) < (∑ i ∈ X, Φu js i) / (X.card : ℝ) :=
      fun js hjs => lt_of_not_ge fun hle => hno ⟨js, hjs, hle⟩
    have h1 : (GoodT.card : ℝ) * (1 / 14 : ℝ) <
        ∑ js ∈ GoodT, (∑ i ∈ X, Φu js i) / (X.card : ℝ) := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_lt_sum_of_nonempty hGoodT_ne hgt
    have h2 : ∑ js ∈ GoodT, (∑ i ∈ X, Φu js i) / (X.card : ℝ) ≤
        (1 / 16 : ℝ) * (tuples.card : ℝ) :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ tuples)
        fun js _ _ => div_nonneg (Finset.sum_nonneg fun i _ => hΦ_nn js i) hXc.le)
        ((div_le_iff₀ htup_pos).mp hΦ_avg)
    linarith
  rcases hex_js with ⟨js, hjs, havg14⟩
  let SX := X.filter fun i => Φu js i ≤ 1 / 7
  have hSXc : h ≤ SX.card := by
    set BX := X \ SX
    have hmb : (1 / 7 : ℝ) * (BX.card : ℝ) ≤ ∑ i ∈ X, Φu js i := by
      by_cases hBne : BX.Nonempty
      · refine le_of_lt (lt_of_lt_of_le ?_
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset (s := X) (t := SX))
            fun i _ _ => hΦ_nn js i))
        have := Finset.sum_lt_sum_of_nonempty hBne (g := fun i => Φu js i)
          (f := fun _ => (1 / 7 : ℝ)) fun i hi => by
            rcases Finset.mem_sdiff.mp hi with ⟨hiX, hni⟩
            exact not_le.mp fun hle => hni (Finset.mem_filter.mpr ⟨hiX, hle⟩)
        simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using this
      · rw [Finset.not_nonempty_iff_eq_empty.mp hBne, Finset.card_empty, Nat.cast_zero, mul_zero]
        exact Finset.sum_nonneg fun i _ => hΦ_nn js i
    have hsum_le : ∑ i ∈ X, Φu js i ≤ (1 / 14 : ℝ) * (X.card : ℝ) :=
      (div_le_iff₀ hXc).mp havg14
    have hpart : (SX.card : ℝ) + (BX.card : ℝ) = (X.card : ℝ) := by
      have hsub : SX ⊆ X := Finset.filter_subset _ X
      have heq : BX.card + SX.card = X.card := Finset.card_sdiff_add_card_eq_card hsub
      exact_mod_cast (add_comm SX.card BX.card).trans heq
    have hge_half : (n : ℝ) / (2 * M) ≤ (SX.card : ℝ) := by
      have : (n : ℝ) / (2 * M) = (n : ℝ) / M / 2 := by ring
      linarith
    exact Nat.ceil_le.mpr hge_half
  rcases Finset.exists_subset_card_eq hSXc with ⟨S, hSSX, hSc⟩
  exact ⟨js, (Finset.mem_filter.mp hjs).2, S,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSc⟩,
    fun i hi => (Finset.mem_filter.mp (hSSX hi)).2⟩

/-- **Majority-of-Addressing Density-Free Regularity Obstruction**: for any odd `L ≥ 3`, integers
`k ≥ 2` and `n ≥ k ^ L`, and reals `ε > 0`, `M ≥ 1` satisfying the Fourier-regularity,
Gibbs-Pinsker, and McDiarmid hypotheses, there exists an `(n, n)`-bipartite graph `E` of edge
density at least `1 / 2` containing **no** standard `ε`-regular pair `(X, Y)` --- of **any** edge
density `d(X, Y) ∈ [0, 1]` (including `0` and `1`) --- with `|X| ≥ n / M` and `|Y| ≥ n / M`. -/
theorem exists_dense_no_large_epsRegular_any_density
    (n k L : ℕ) (hL3 : 3 ≤ L) (hLodd : Odd L) (hk2 : 2 ≤ k) (hnk : k ^ L ≤ n)
    (ε M : ℝ) (hε : 0 < ε) (hM : 1 ≤ M)
    (hkε : (k : ℝ) * ε ≤ 1 / (64 * Real.sqrt (L : ℝ)))
    (hLε : ε * Real.sqrt (L : ℝ) ≤ 1 / 128)
    (hkM : 20000 * Real.log (2 * Real.exp 1 * M) ≤ (k : ℝ))
    (hLM : 20000 * (Real.log (2 * Real.exp 1 * M)) ^ 2 ≤ (L : ℝ))
    (hnM : (k : ℝ) * Real.log (n : ℝ) + 1 ≤ (n : ℝ) / (2 * M)) :
    ∃ E : Finset (Fin n × Fin n),
      (1 / 2 : ℝ) ≤ graphDensity E ∧
      ∀ X Y : Finset (Fin n), IsEpsRegular E ε X Y →
        (X.card : ℝ) < (n : ℝ) / M ∨ (Y.card : ℝ) < (n : ℝ) / M := by
  have hk1 : 1 ≤ k := by omega
  have hL1 : 1 ≤ L := by omega
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow L k hk1) hnk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
  have hsqL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hlog2eM_ge1 : 1 < Real.log (2 * Real.exp 1 * M) := by
    have : Real.exp 1 < 2 * Real.exp 1 * M := by
      have he := Real.exp_pos 1; nlinarith only [he, hM]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (2 * Real.exp 1 * M) := Real.log_lt_log (Real.exp_pos 1) this
  have hlog2M_pos : 0 < Real.log (2 * M) :=
    Real.log_pos (by linarith)
  have hlog2M_lt : Real.log (2 * M) ≤ Real.log (2 * Real.exp 1 * M) := by
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact Real.log_le_log (by positivity) (by nlinarith only [he1, hM_pos])
  let w := equitableTuple n k L hk1
  let phat (js : Fin k → Fin n) (ℓ : Fin L) (a : Fin k) : ℝ :=
    (((Finset.univ : Finset (Fin k)).filter (fun q => w (js q) ℓ = a)).card : ℝ) / (k : ℝ)
  let What (js : Fin k → Fin n) : ℝ :=
    ∑ ℓ : Fin L, ∑ a : Fin k, (phat js ℓ a) ^ 2
  let Φ (js : Fin k → Fin n) (tbl : Fin L × Fin k → Bool) : ℝ :=
    ((∑ q : Fin k, |∑ ℓ : Fin L, rad (tbl (ℓ, w (js q) ℓ))|) / (k : ℝ) -
      |(∑ q : Fin k, ∑ ℓ : Fin L, rad (tbl (ℓ, w (js q) ℓ))) / (k : ℝ)|) /
      Real.sqrt (L : ℝ)
  have hΦ_nn : ∀ js tbl, 0 ≤ Φ js tbl := by
    intro js tbl
    refine div_nonneg (sub_nonneg.mpr ?_) hsqL_pos.le
    rw [abs_div, abs_of_pos hk_pos]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hk_pos.le
  set Wstar : ℝ := 16 * ((L : ℝ) / (k : ℝ) + Real.log (2 * M))
  have hWstar_pos : 0 < Wstar := by positivity
  set h : ℕ := Nat.ceil ((n : ℝ) / (2 * M))
  -- Step 1: Deterministic reduction of any large `ε`-regular pair to a well-spread `k`-tuple `js`
  -- and a subset `S ⊆ Fin n` of size `h` with `Φ js (u i) ≤ 1 / 7` for every `i ∈ S`.
  let Bad (u : Fin n → Fin L × Fin k → Bool) : Prop :=
    ∃ js : Fin k → Fin n, What js ≤ Wstar ∧
      ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard h,
        ∀ i ∈ S, Φ js (u i) ≤ 1 / 7
  have hreduce : ∀ u : Fin n → Fin L × Fin k → Bool,
      (∃ X Y : Finset (Fin n), IsEpsRegular (majAddrEdges hk1 u) ε X Y ∧
        (n : ℝ) / M ≤ (X.card : ℝ) ∧ (n : ℝ) / M ≤ (Y.card : ℝ)) → Bad u := by
    rintro u ⟨X, Y, hreg, hXM, hYM⟩
    have hXne := hreg.1
    have hYne := hreg.2.1
    have hXc : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hXne.card_pos
    have hYc : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hYne.card_pos
    let p : Fin L → Fin k → ℝ :=
      fun ℓ a => ((Y.filter (fun j => w j ℓ = a)).card : ℝ) / (Y.card : ℝ)
    -- Step 1a: Fourier + regularity gives normalized bound `≤ 1 / 16`
    have hfour := majAddr_fourier_regularity_bound hk1 hLodd u hε hreg
    have herr16 : (2 * (L : ℝ) * (k : ℝ) * ε + 4 * (L : ℝ) * ε) / Real.sqrt (L : ℝ) ≤ 1 / 16 := by
      have hsq : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) := Real.mul_self_sqrt hL_pos.le
      have h1 : 2 * (k : ℝ) * ε * Real.sqrt (L : ℝ) ≤ 1 / 32 := by
        have := mul_le_mul_of_nonneg_right hkε (show 0 ≤ 2 * Real.sqrt (L : ℝ) by positivity)
        have hsimp : 1 / (64 * Real.sqrt (L : ℝ)) * (2 * Real.sqrt (L : ℝ)) = 1 / 32 := by
          have hne : Real.sqrt (L : ℝ) ≠ 0 := hsqL_pos.ne'
          field_simp
          norm_num
        linarith
      have h2 : 4 * (ε * Real.sqrt (L : ℝ)) ≤ 1 / 32 := by linarith only [hLε]
      rw [div_le_iff₀ hsqL_pos]
      nlinarith only [hsq, h1, h2, hsqL_pos]
    -- Step 1b: Empirical `k`-tuple expectation of `avg_{i ∈ X} Φ js (u i)` is at most `1 / 16`
    let tuples : Finset (Fin k → Fin n) := Fintype.piFinset fun _ : Fin k => Y
    have htup_card : (tuples.card : ℝ) = (Y.card : ℝ) ^ k := by
      simp [tuples]
    have htup_pos : (0 : ℝ) < (tuples.card : ℝ) := by rw [htup_card]; positivity
    have hcoord_avg : ∀ (g : Fin n → ℝ) (q : Fin k),
        ∑ js ∈ tuples, g (js q) = (Y.card : ℝ) ^ (k - 1) * ∑ j ∈ Y, g j := by
      intro g q
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun js => js q)
        (fun js hjs => Fintype.mem_piFinset.mp hjs q), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hcon : ∑ js ∈ tuples.filter (fun js => js q = j), g (js q) =
          ((tuples.filter (fun js => js q = j)).card : ℝ) * g j := by
        rw [Finset.sum_congr rfl (fun js hjs => by rw [(Finset.mem_filter.mp hjs).2]),
          Finset.sum_const, nsmul_eq_mul]
      rw [hcon]
      congr 1
      have hfc : (tuples.filter (fun js => js q = j)).card = Y.card ^ (k - 1) := by
        let rem : Finset (Fin k) := Finset.univ.erase q
        have hrc : rem.card = k - 1 := by simp [rem]
        have : Y.card ^ (k - 1) = (Fintype.piFinset fun _ : rem => Y).card := by
          simp [hrc]
        rw [this]
        refine Finset.card_bij (fun js _ r => js r.1) ?_ ?_ ?_
        · intro js hjs
          exact Fintype.mem_piFinset.mpr fun r =>
            Fintype.mem_piFinset.mp (Finset.mem_filter.mp hjs).1 r.1
        · intro js₁ h₁ js₂ h₂ heq
          funext x
          by_cases hx : x = q
          · subst hx
            exact (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
          · exact congrFun heq ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩
        · intro f hf
          refine ⟨fun x => if hx : x = q then j else
            f ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun x => ?_, by simp⟩
            by_cases hx : x = q
            · subst hx; simp [hj]
            · have hmem := Fintype.mem_piFinset.mp hf
                ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩
              simp [hx, hmem]
          · ext ⟨x, hx⟩; simp [(Finset.mem_erase.mp hx).1]
      exact_mod_cast hfc
    have hpair_avg : ∀ (g : Fin n → ℝ) (q₁ q₂ : Fin k), q₁ ≠ q₂ →
        ∑ js ∈ tuples, g (js q₁) * g (js q₂) =
          (Y.card : ℝ) ^ (k - 2) * (∑ j ∈ Y, g j) ^ 2 := by
      intro g q₁ q₂ hne
      let rem : Finset (Fin k) := (Finset.univ.erase q₁).erase q₂
      have hrc : rem.card = k - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        rfl
      rw [← Finset.sum_fiberwise_of_maps_to (s := tuples) (t := Y ×ˢ Y)
        (g := fun js => (js q₁, js q₂))
        (fun js hjs => Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mp hjs q₁, Fintype.mem_piFinset.mp hjs q₂⟩)]
      have hfib : ∀ jp ∈ Y ×ˢ Y,
          ∑ js ∈ tuples.filter (fun js => (js q₁, js q₂) = jp), g (js q₁) * g (js q₂) =
            (Y.card : ℝ) ^ (k - 2) * (g jp.1 * g jp.2) := by
        rintro ⟨j₁, j₂⟩ hjp
        rcases Finset.mem_product.mp hjp with ⟨hj₁, hj₂⟩
        have hcon : ∑ js ∈ tuples.filter (fun js => (js q₁, js q₂) = (j₁, j₂)),
            g (js q₁) * g (js q₂) =
            ((tuples.filter (fun js => (js q₁, js q₂) = (j₁, j₂))).card : ℝ) * (g j₁ * g j₂) := by
          rw [Finset.sum_congr rfl fun js hjs => by
            rcases Prod.mk.inj (Finset.mem_filter.mp hjs).2 with ⟨e1, e2⟩
            rw [e1, e2], Finset.sum_const, nsmul_eq_mul]
        rw [hcon]
        congr 1
        have hfc : (tuples.filter (fun js => (js q₁, js q₂) = (j₁, j₂))).card =
            Y.card ^ (k - 2) := by
          have : Y.card ^ (k - 2) = (Fintype.piFinset fun _ : rem => Y).card := by simp [hrc]
          rw [this]
          refine Finset.card_bij (fun js _ r => js r.1)
            (fun js hjs => Fintype.mem_piFinset.mpr fun r =>
              Fintype.mem_piFinset.mp (Finset.mem_filter.mp hjs).1 r.1) ?_ ?_
          · intro js₁ h₁ js₂ h₂ heq
            rcases Prod.mk.inj (Finset.mem_filter.mp h₁).2 with ⟨e11, e12⟩
            rcases Prod.mk.inj (Finset.mem_filter.mp h₂).2 with ⟨e21, e22⟩
            funext x
            by_cases hx1 : x = q₁
            · subst hx1; exact e11.trans e21.symm
            · by_cases hx2 : x = q₂
              · subst hx2; exact e12.trans e22.symm
              · exact congrFun heq ⟨x, Finset.mem_erase.mpr
                  ⟨hx2, Finset.mem_erase.mpr ⟨hx1, Finset.mem_univ x⟩⟩⟩
          · intro f hf
            refine ⟨fun x => if hx1 : x = q₁ then j₁ else if hx2 : x = q₂ then j₂ else
              f ⟨x, Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, Finset.mem_univ x⟩⟩⟩,
              ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun x => ?_, ?_⟩
              · by_cases hx1 : x = q₁
                · simp [hx1, hj₁]
                · by_cases hx2 : x = q₂
                  · subst hx2; simp [hx1, hj₂]
                  · have hmem := Fintype.mem_piFinset.mp hf ⟨x, Finset.mem_erase.mpr
                      ⟨hx2, Finset.mem_erase.mpr ⟨hx1, Finset.mem_univ x⟩⟩⟩
                    simp [hx1, hx2, hmem]
              · simp [hne.symm]
            · ext ⟨x, hx⟩
              have hx2 : x ≠ q₂ := (Finset.mem_erase.mp hx).1
              have hx1 : x ≠ q₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              simp [hx1, hx2]
        exact_mod_cast hfc
      rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum, Finset.sum_product, sq, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum]
    have hΦ_avg : (∑ js ∈ tuples, (∑ i ∈ X, Φ js (u i)) / (X.card : ℝ)) / (tuples.card : ℝ) ≤
        1 / 16 := by
      have hper_i : ∀ i ∈ X,
          (∑ js ∈ tuples, Φ js (u i)) / (tuples.card : ℝ) ≤
            ((∑ j ∈ Y, |∑ ℓ : Fin L, rad (u i (ℓ, w j ℓ))|) / (Y.card : ℝ) -
              |∑ ℓ : Fin L, ∑ a : Fin k, p ℓ a * rad (u i (ℓ, a))|) / Real.sqrt (L : ℝ) := by
        intro i _
        have hyk : (Y.card : ℝ) ^ (k - 1) * (Y.card : ℝ) = (tuples.card : ℝ) := by
          rw [htup_card, ← pow_succ, Nat.sub_add_cancel hk1]
        have hG : (∑ js ∈ tuples,
            (∑ q : Fin k, |∑ ℓ : Fin L, rad (u i (ℓ, w (js q) ℓ))|) / (k : ℝ)) /
            (tuples.card : ℝ) =
            (∑ j ∈ Y, |∑ ℓ : Fin L, rad (u i (ℓ, w j ℓ))|) / (Y.card : ℝ) := by
          rw [← Finset.sum_div, Finset.sum_comm]
          simp_rw [hcoord_avg (fun j => |∑ ℓ : Fin L, rad (u i (ℓ, w j ℓ))|)]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            div_div, ← hyk]
          field_simp
        have hZ_mean : (∑ js ∈ tuples,
            (∑ q : Fin k, ∑ ℓ : Fin L, rad (u i (ℓ, w (js q) ℓ))) / (k : ℝ)) /
            (tuples.card : ℝ) =
            ∑ ℓ : Fin L, ∑ a : Fin k, p ℓ a * rad (u i (ℓ, a)) := by
          rw [← Finset.sum_div, Finset.sum_comm]
          simp_rw [hcoord_avg (fun j => ∑ ℓ : Fin L, rad (u i (ℓ, w j ℓ)))]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            div_div, ← hyk]
          have hcancel : (k : ℝ) * ((Y.card : ℝ) ^ (k - 1) *
              ∑ j ∈ Y, ∑ ℓ : Fin L, rad (u i (ℓ, w j ℓ))) /
              ((k : ℝ) * ((Y.card : ℝ) ^ (k - 1) * (Y.card : ℝ))) =
              (∑ j ∈ Y, ∑ ℓ : Fin L, rad (u i (ℓ, w j ℓ))) / (Y.card : ℝ) := by
            field_simp
          rw [hcancel, Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun j => w j ℓ)
            (fun _ _ => Finset.mem_univ _), Finset.sum_div]
          refine Finset.sum_congr rfl fun a _ => ?_
          have : ∑ j ∈ Y with w j ℓ = a, rad (u i (ℓ, w j ℓ)) =
              ((Y.filter (fun j => w j ℓ = a)).card : ℝ) * rad (u i (ℓ, a)) := by
            rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
              Finset.sum_const, nsmul_eq_mul]
          rw [this, mul_div_right_comm]
        have hZ_jensen : |∑ ℓ : Fin L, ∑ a : Fin k, p ℓ a * rad (u i (ℓ, a))| ≤
            (∑ js ∈ tuples,
              |(∑ q : Fin k, ∑ ℓ : Fin L, rad (u i (ℓ, w (js q) ℓ))) / (k : ℝ)|) /
              (tuples.card : ℝ) := by
          rw [← hZ_mean, abs_div, abs_of_pos htup_pos]
          exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) htup_pos.le
        dsimp only [Φ]
        rw [← Finset.sum_div, div_right_comm, Finset.sum_sub_distrib, sub_div, hG]
        exact div_le_div_of_nonneg_right (by linarith) hsqL_pos.le
      rw [← Finset.sum_div, div_right_comm, Finset.sum_comm, Finset.sum_div]
      refine le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum hper_i) hXc.le) ?_
      rw [← Finset.sum_div, div_right_comm, Finset.sum_sub_distrib, sub_div,
        ← Finset.sum_div, div_div, mul_comm (Y.card : ℝ) (X.card : ℝ)]
      exact le_trans (div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr hfour) hsqL_pos.le)
        herr16
    -- Step 1c: Empirical `k`-tuple expectation of `What js` is at most `Wstar / 8`
    have hWY : ∑ ℓ : Fin L, ∑ a : Fin k, (p ℓ a) ^ 2 ≤
        (L : ℝ) / (k : ℝ) + 2 * Real.log (2 * M) := by
      have hB_pos : 0 < 2 * (n : ℝ) / (k : ℝ) ^ L := by positivity
      have hmc := marginal_collision_bound hk1 Y hYne w hB_pos fun z => by
        have hsub_c : (Y.filter fun j => w j = z).card ≤
            ((Finset.univ : Finset (Fin n)).filter fun j => w j = z).card :=
          Finset.card_le_card fun j hj =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩
        exact le_trans (by exact_mod_cast hsub_c) (equitableTuple_fiber_le hk1 hnk z)
      have hratio : 2 * (n : ℝ) / (k : ℝ) ^ L * (k : ℝ) ^ L / (Y.card : ℝ) ≤ 2 * M := by
        rw [div_mul_cancel₀ _ (pow_pos hk_pos L).ne', div_le_iff₀ hYc]
        have := mul_le_mul_of_nonneg_left hYM (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM_pos.le)
        have hsimp : 2 * M * ((n : ℝ) / M) = 2 * (n : ℝ) := by field_simp
        linarith
      have hlog_le : Real.log (2 * (n : ℝ) / (k : ℝ) ^ L * (k : ℝ) ^ L / (Y.card : ℝ)) ≤
          Real.log (2 * M) :=
        Real.log_le_log (by positivity) hratio
      linarith
    have hWhat_avg : (∑ js ∈ tuples, What js) / (tuples.card : ℝ) ≤ Wstar / 8 := by
      have hcell_w : ∀ ℓ a, (∑ js ∈ tuples, (phat js ℓ a) ^ 2) / (tuples.card : ℝ) ≤
          p ℓ a / (k : ℝ) + (p ℓ a) ^ 2 := by
        intro ℓ a
        let ind : Fin n → ℝ := fun j => if w j ℓ = a then 1 else 0
        have hind_sum : ∑ j ∈ Y, ind j = (Y.card : ℝ) * p ℓ a := by
          dsimp only [ind, p]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
            mul_div_cancel₀ _ hYc.ne']
        have hind_sq : ∀ j, ind j * ind j = ind j := fun j => by
          dsimp only [ind]; by_cases h : w j ℓ = a <;> simp [h]
        have hphat_sq : ∀ js, (phat js ℓ a) ^ 2 =
            (∑ q₁ : Fin k, ∑ q₂ : Fin k, ind (js q₁) * ind (js q₂)) / (k : ℝ) ^ 2 := by
          intro js
          dsimp only [phat, ind]
          have hc : (((Finset.univ : Finset (Fin k)).filter (fun q => w (js q) ℓ = a)).card : ℝ) =
              ∑ q : Fin k, if w (js q) ℓ = a then (1 : ℝ) else 0 := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [div_pow, hc, sq, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun q₁ _ => ?_
          rw [Finset.mul_sum]
        simp_rw [hphat_sq]
        rw [← Finset.sum_div, div_right_comm, Finset.sum_comm]
        have hsplit_q : (∑ q₁ : Fin k, ∑ js ∈ tuples,
            ∑ q₂ : Fin k, ind (js q₁) * ind (js q₂)) =
            ∑ q₁ : Fin k, ∑ q₂ : Fin k, ∑ js ∈ tuples, ind (js q₁) * ind (js q₂) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hsplit_q]
        have hqq : ∀ q₁ q₂ : Fin k,
            (∑ js ∈ tuples, ind (js q₁) * ind (js q₂)) / (tuples.card : ℝ) =
              if q₁ = q₂ then p ℓ a else (p ℓ a) ^ 2 := by
          intro q₁ q₂
          by_cases hq : q₁ = q₂
          · subst hq
            simp only [↓reduceIte, hind_sq]
            rw [hcoord_avg ind q₁, hind_sum, htup_card]
            have : (Y.card : ℝ) ^ k = (Y.card : ℝ) ^ (k - 1) * (Y.card : ℝ) := by
              rw [← pow_succ, Nat.sub_add_cancel hk1]
            rw [this]; field_simp
          · simp only [hq, ↓reduceIte]
            rw [hpair_avg ind q₁ q₂ hq, hind_sum, htup_card]
            have : (Y.card : ℝ) ^ k = (Y.card : ℝ) ^ (k - 2) * (Y.card : ℝ) ^ 2 := by
              rw [← pow_add, Nat.sub_add_cancel hk2]
            rw [this]; field_simp
        rw [Finset.sum_div]
        have hsum_rw : (∑ q₁ : Fin k, (∑ q₂ : Fin k,
            ∑ js ∈ tuples, ind (js q₁) * ind (js q₂)) / (tuples.card : ℝ)) =
            ∑ q₁ : Fin k, ∑ q₂ : Fin k, (if q₁ = q₂ then p ℓ a else (p ℓ a) ^ 2) :=
          Finset.sum_congr rfl fun q₁ _ => by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun q₂ _ => hqq q₁ q₂
        have hinner : ∀ q₁ : Fin k,
            ∑ q₂ : Fin k, (if q₁ = q₂ then p ℓ a else (p ℓ a) ^ 2) =
              p ℓ a + ((k : ℝ) - 1) * (p ℓ a) ^ 2 := by
          intro q₁
          have hsplit2 : ∑ q₂ : Fin k, (if q₁ = q₂ then p ℓ a else (p ℓ a) ^ 2) =
              p ℓ a + ∑ q₂ ∈ Finset.univ.erase q₁, (p ℓ a) ^ 2 := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q₁), if_pos rfl]
            congr 1
            exact Finset.sum_congr rfl fun q₂ hq₂ =>
              if_neg (Finset.ne_of_mem_erase hq₂).symm
          rw [hsplit2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ q₁),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hk1, Nat.cast_one]
        rw [hsum_rw]
        simp_rw [hinner]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hle : (k : ℝ) * (p ℓ a + ((k : ℝ) - 1) * (p ℓ a) ^ 2) ≤
            (k : ℝ) * (p ℓ a + (k : ℝ) * (p ℓ a) ^ 2) := by
          nlinarith only [sq_nonneg (p ℓ a), hk_pos]
        refine le_trans (div_le_div_of_nonneg_right hle (by positivity)) (le_of_eq ?_)
        field_simp
      have hp_sum : ∀ ℓ : Fin L, ∑ a : Fin k, p ℓ a = 1 := by
        intro ℓ; dsimp only [p]; rw [← Finset.sum_div, ← Nat.cast_sum]
        have : ∑ a : Fin k, (Y.filter (fun j => w j ℓ = a)).card = Y.card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext j; simp
          · intro a₁ _ a₂ _ hne
            exact Finset.disjoint_left.mpr fun j h1 h2 =>
              hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [this, div_self hYc.ne']
      dsimp only [What]
      rw [Finset.sum_comm, Finset.sum_div]
      calc ∑ ℓ : Fin L, (∑ js ∈ tuples, ∑ a : Fin k, (phat js ℓ a) ^ 2) / (tuples.card : ℝ)
          = ∑ ℓ : Fin L, ∑ a : Fin k, (∑ js ∈ tuples, (phat js ℓ a) ^ 2) / (tuples.card : ℝ) :=
            Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_comm, Finset.sum_div]
        _ ≤ ∑ ℓ : Fin L, ∑ a : Fin k, (p ℓ a / (k : ℝ) + (p ℓ a) ^ 2) :=
            Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun a _ => hcell_w ℓ a
        _ = (L : ℝ) / (k : ℝ) + ∑ ℓ : Fin L, ∑ a : Fin k, (p ℓ a) ^ 2 := by
            simp_rw [Finset.sum_add_distrib, ← Finset.sum_div, hp_sum]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ ≤ Wstar / 8 := by dsimp only [Wstar]; linarith
    -- Step 1d: Double-Markov extraction of `js` and `S ⊆ X`
    exact majAddr_double_markov hXne hWstar_pos hXM tuples htup_pos What
      (fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (fun js i => Φ js (u i)) (fun js i => hΦ_nn js (u i)) hΦ_avg hWhat_avg
  -- Step 2: Single-table expectation and McDiarmid tail for fixed `js` with `What js ≤ Wstar`
  have hWstar_ub : Wstar ≤ (L : ℝ) / (625 * Real.log (2 * Real.exp 1 * M)) := by
    set Λ : ℝ := Real.log (2 * Real.exp 1 * M)
    have hΛ_pos : 0 < Λ := lt_trans zero_lt_one hlog2eM_ge1
    have h1 : (L : ℝ) / (k : ℝ) ≤ (L : ℝ) / (20000 * Λ) :=
      div_le_div_of_nonneg_left hL_pos.le (by positivity) hkM
    have h2 : Real.log (2 * M) ≤ (L : ℝ) / (20000 * Λ) := by
      refine le_trans hlog2M_lt ?_
      rw [le_div_iff₀ (by positivity)]
      linarith only [hLM, show Λ * (20000 * Λ) = 20000 * Λ ^ 2 by ring]
    calc Wstar = 16 * ((L : ℝ) / (k : ℝ) + Real.log (2 * M)) := rfl
      _ ≤ 16 * ((L : ℝ) / (20000 * Λ) + (L : ℝ) / (20000 * Λ)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)
      _ = (L : ℝ) / (625 * Λ) := by
          have : Λ ≠ 0 := hΛ_pos.ne'
          field_simp; ring
  have hsingle_tbl : ∀ js : Fin k → Fin n, What js ≤ Wstar →
      (((Finset.univ : Finset (Fin L × Fin k → Bool)).filter
        (fun tbl => Φ js tbl ≤ 1 / 7)).card : ℝ) ≤
        ((Fintype.card (Fin L × Fin k → Bool) : ℕ) : ℝ) *
          Real.exp (-(2 * Real.log (2 * Real.exp 1 * M))) :=
    fun js hjsW =>
      majAddr_single_table_tail hL3 hk1 w hlog2eM_ge1.le hWstar_pos hWstar_ub js hjsW
  -- Step 3: Union bound over `js : Fin k → Fin n` (`n ^ k`) and `S` (`C(n, h)`) below `|Ω| / 2`
  set Ucard : ℝ := ((Fintype.card (Fin n → Fin L × Fin k → Bool) : ℕ) : ℝ)
  have hBad_lt :
      (((Finset.univ : Finset (Fin n → Fin L × Fin k → Bool)).filter Bad).card : ℝ) <
      Ucard / 2 :=
    majAddr_bad_union_bound hn1 hM hlog2eM_ge1.le hnM What Wstar Φ hsingle_tbl
  -- Step 4: Pick `u` in `Hi \ Bad`
  set Hi := (Finset.univ : Finset (Fin n → Fin L × Fin k → Bool)).filter
    fun u => (1 / 2 : ℝ) ≤ graphDensity (majAddrEdges hk1 u)
  set BadS := (Finset.univ : Finset (Fin n → Fin L × Fin k → Bool)).filter Bad
  have hHi_ge : Ucard / 2 ≤ (Hi.card : ℝ) := majAddr_high_density_half hn1 hk1 hLodd
  have hdiff_ne : (Hi \ BadS).Nonempty := by
    refine Finset.card_pos.mp ?_
    have hlt : BadS.card < Hi.card := by exact_mod_cast lt_of_lt_of_le hBad_lt hHi_ge
    have := Finset.card_sdiff_add_card_inter Hi BadS
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := Hi) (s₂ := BadS))
    omega
  rcases hdiff_ne with ⟨u, hu⟩
  rcases Finset.mem_sdiff.mp hu with ⟨huHi, huBad⟩
  refine ⟨majAddrEdges hk1 u, (Finset.mem_filter.mp huHi).2, fun X Y hreg => ?_⟩
  by_contra hboth
  have hXM : (n : ℝ) / M ≤ (X.card : ℝ) := not_lt.mp fun hlt => hboth (Or.inl hlt)
  have hYM : (n : ℝ) / M ≤ (Y.card : ℝ) := not_lt.mp fun hlt => hboth (Or.inr hlt)
  exact huBad (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hreduce u ⟨X, Y, hreg, hXM, hYM⟩⟩)

private lemma polylog_regime_unrestricted_part1 (K : ℝ) (hK : 1 / 2 < K) :
    ∃ N₁ : ℕ, 16 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n →
      let ε : ℝ := (Real.log (n : ℝ)) ^ (-K)
      let η : ℝ := min ((Real.log (n : ℝ)) ^ (K - 1 / 2))
        (Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))
      ∃ E : Finset (Fin n × Fin n),
        0 < ε ∧ ε < 1 / 2 ∧ (1 / 2 : ℝ) ≤ graphDensity E ∧
        ∀ X Y : Finset (Fin n), IsEpsRegular E ε X Y →
          (min X.card Y.card : ℝ) < (n : ℝ) * Real.exp (-(η / 2000000)) := by
  have hδ : 0 < K - 1 / 2 := by linarith
  rcases eventually_mul_log_rpow_le (48000000 ^ 2) 1 with ⟨T₁, _, hT₁⟩
  set t₀ : ℝ := max (max (T₁ : ℝ) (10 ^ 16 : ℝ)) ((48000000 : ℝ) ^ (1 / (K - 1 / 2)))
  rcases eventually_mul_log_rpow_le 4 2 with ⟨N_a, _, hN_a⟩
  set N₁ : ℕ := max (max 16 N_a) (Nat.ceil (Real.exp t₀))
  refine ⟨N₁, le_trans (le_max_left 16 N_a) (le_max_left _ _), fun n hn => ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_trans (le_max_left 16 N_a) (le_max_left _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set t : ℝ := Real.log (n : ℝ)
  have ht_ge : t₀ ≤ t := by
    have hexp_le : Real.exp t₀ ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
    calc t₀ = Real.log (Real.exp t₀) := (Real.log_exp t₀).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos t₀) hexp_le
  have ht_big : (10 ^ 16 : ℝ) ≤ t :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht_ge
  have ht_pos : 0 < t := by linarith
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have htδ_ge : (48000000 : ℝ) ≤ t ^ (K - 1 / 2) := by
    have h1 : (48000000 : ℝ) ^ (1 / (K - 1 / 2)) ≤ t :=
      le_trans (le_max_right _ _) ht_ge
    calc (48000000 : ℝ)
        = ((48000000 : ℝ) ^ (1 / (K - 1 / 2))) ^ (K - 1 / 2) := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one]
      _ ≤ t ^ (K - 1 / 2) := Real.rpow_le_rpow (by positivity) h1 hδ.le
  have hsqt_ge : (36000000 : ℝ) ≤ Real.sqrt (t / Real.log t) := by
    set mt : ℕ := Nat.floor t
    have hmt_ge : T₁ ≤ mt := Nat.le_floor
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht_ge)
    have hmt_lb : t / 2 ≤ (mt : ℝ) := by
      have := Nat.sub_one_lt_floor t; linarith
    have hmt_ub : (mt : ℝ) ≤ t := Nat.floor_le ht_pos.le
    have hT := hT₁ mt hmt_ge
    rw [Real.rpow_one] at hT
    have hmt_pos : (0 : ℝ) < (mt : ℝ) := by linarith
    have hlt2 : Real.log t ≤ (5 / 4 : ℝ) * Real.log (mt : ℝ) := by
      have h2 : t ≤ (mt : ℝ) * Real.exp 1 := by
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        nlinarith only [hmt_lb, hmt_pos, he2]
      have hlm_ge : (4 : ℝ) ≤ Real.log (mt : ℝ) := by
        have h4le : Real.exp 4 ≤ (mt : ℝ) := by
          have he1 : Real.exp 1 ≤ 3 := le_trans exp_one_lt.le (by norm_num)
          have he4 : Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by
            rw [← Real.exp_nat_mul]; norm_num
          have hp4 : (Real.exp 1) ^ (4 : ℕ) ≤ (3 : ℝ) ^ (4 : ℕ) :=
            pow_le_pow_left₀ (Real.exp_nonneg 1) he1 4
          linarith
        calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
          _ ≤ Real.log (mt : ℝ) := Real.log_le_log (Real.exp_pos 4) h4le
      calc Real.log t ≤ Real.log ((mt : ℝ) * Real.exp 1) := Real.log_le_log ht_pos h2
        _ = Real.log (mt : ℝ) + 1 := by
            rw [Real.log_mul hmt_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
        _ ≤ (5 / 4 : ℝ) * Real.log (mt : ℝ) := by linarith
    have hdiv_ge : (36000000 : ℝ) ^ 2 ≤ t / Real.log t := by
      rw [le_div_iff₀ hlogt_pos]
      linarith
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr hdiv_ge
  set ε : ℝ := t ^ (-K)
  have hε0 : 0 < ε := Real.rpow_pos_of_pos ht_pos (-K)
  have hε_half : ε < 1 / 2 := by
    have h1 : ε ≤ t ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : t ^ (-(1 / 2 : ℝ)) ≤ (10 ^ 16 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg ht_pos.le, Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_le_rpow (by norm_num) ht_big (by norm_num))
    have h3 : (10 ^ 16 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 / 2 := by
      have : (10 ^ 16 : ℝ) = ((10 ^ 8 : ℝ)) ^ (2 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  set η : ℝ := min (t ^ (K - 1 / 2)) (Real.sqrt (t / Real.log t))
  have hη_ge : (36000000 : ℝ) ≤ η := le_min (by linarith) (by linarith)
  set k : ℕ := Nat.floor (min (t ^ (K - 1 / 2) / 80) t)
  have hk_ub1 : (k : ℝ) ≤ t ^ (K - 1 / 2) / 80 :=
    le_trans (Nat.floor_le (by positivity)) (min_le_left _ _)
  have hk_ub2 : (k : ℝ) ≤ t :=
    le_trans (Nat.floor_le (by positivity)) (min_le_right _ _)
  have hk_lb : min (t ^ (K - 1 / 2) / 80) t - 1 ≤ (k : ℝ) := (Nat.sub_one_lt_floor _).le
  have hk_big : (30000 : ℝ) ≤ (k : ℝ) := by
    have : (35000 : ℝ) ≤ min (t ^ (K - 1 / 2) / 80) t := le_min (by linarith) (by linarith)
    linarith
  have hk2 : 2 ≤ k := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (k : ℝ))
  have hlogk_pos : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log t :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) hk_ub2
  set Lmax : ℕ := Nat.floor (t / Real.log (k : ℝ))
  set L : ℕ := if Odd Lmax then Lmax else Lmax - 1
  have hLmax_ge : (100000 : ℝ) ≤ (Lmax : ℝ) := by
    have h1 : t / Real.log t ≤ t / Real.log (k : ℝ) :=
      div_le_div_of_nonneg_left ht_pos.le hlogk_pos hlogk_le
    have h2 : (36000000 : ℝ) ^ 2 ≤ t / Real.log t := by
      have hss := Real.sq_sqrt (div_nonneg ht_pos.le hlogt_pos.le)
      nlinarith only [hss, hsqt_ge]
    have := Nat.sub_one_lt_floor (t / Real.log (k : ℝ))
    linarith
  have hL3 : 3 ≤ L := by
    have hLmax5 : 5 ≤ Lmax := by exact_mod_cast (by linarith : (5 : ℝ) ≤ (Lmax : ℝ))
    dsimp only [L]
    by_cases ho : Odd Lmax
    · simp [ho]; omega
    · simp [ho]; omega
  have hLodd : Odd L := by
    dsimp only [L]
    by_cases ho : Odd Lmax
    · simp [ho]
    · rw [if_neg ho]
      rcases Nat.even_or_odd Lmax with ⟨m, hm⟩ | ho'
      · have hm1 : 1 ≤ m := by
          have : 5 ≤ Lmax := by exact_mod_cast (by linarith : (5 : ℝ) ≤ (Lmax : ℝ))
          omega
        exact ⟨m - 1, by omega⟩
      · exact absurd ho' ho
  have hL_le_Lmax : L ≤ Lmax := by
    dsimp only [L]; by_cases ho : Odd Lmax <;> simp [ho]
  have hnk : k ^ L ≤ n := by
    have h1 : (L : ℝ) * Real.log (k : ℝ) ≤ t := by
      have hLl : (L : ℝ) ≤ t / Real.log (k : ℝ) :=
        le_trans (by exact_mod_cast hL_le_Lmax) (Nat.floor_le (by positivity))
      exact (le_div_iff₀ hlogk_pos).mp hLl
    have h2 : ((k ^ L : ℕ) : ℝ) ≤ (n : ℝ) := by
      rw [Nat.cast_pow, ← Real.exp_log (pow_pos (Nat.cast_pos.mpr (by omega)) L),
        Real.log_pow, ← Real.exp_log hn_pos]
      exact Real.exp_le_exp.mpr h1
    exact_mod_cast h2
  have hL_ub_t : (L : ℝ) ≤ (3 / 2 : ℝ) * t := by
    have hlog2 : (2 / 3 : ℝ) ≤ Real.log (k : ℝ) := by
      have h2 : Real.log 2 ≤ Real.log (k : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hk2)
      have : (2 / 3 : ℝ) ≤ Real.log 2 := le_trans (by norm_num) log_two_gt.le
      linarith
    have hLl : (L : ℝ) * Real.log (k : ℝ) ≤ t :=
      (le_div_iff₀ hlogk_pos).mp
        (le_trans (by exact_mod_cast hL_le_Lmax) (Nat.floor_le (by positivity)))
    nlinarith only [hlog2, hLl, show (0 : ℝ) ≤ (L : ℝ) by positivity]
  have hsqL_ub : Real.sqrt (L : ℝ) ≤ (5 / 4 : ℝ) * Real.sqrt t := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4), ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hL_lb : (1 / 2 : ℝ) * (t / Real.log t) ≤ (L : ℝ) := by
    have h1 : t / Real.log t ≤ t / Real.log (k : ℝ) :=
      div_le_div_of_nonneg_left ht_pos.le hlogk_pos hlogk_le
    have h2 : (Lmax : ℝ) - 1 ≤ (L : ℝ) := by
      have : Lmax - 1 ≤ L := by dsimp only [L]; by_cases ho : Odd Lmax <;> simp [ho]
      have hpos : 1 ≤ Lmax := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (Lmax : ℝ))
      have hR : ((Lmax - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub hpos, Nat.cast_one] at hR
    have h3 := Nat.sub_one_lt_floor (t / Real.log (k : ℝ))
    have h4 : (1000 : ℝ) ≤ t / Real.log t := by
      have hss := Real.sq_sqrt (div_nonneg ht_pos.le hlogt_pos.le)
      nlinarith only [hss, hsqt_ge]
    linarith
  set M : ℝ := Real.exp (η / 2000000)
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  have hlog2eM : Real.log (2 * Real.exp 1 * M) = Real.log 2 + 1 + η / 2000000 := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp, Real.log_exp]
  have hlog2eM_ub : Real.log (2 * Real.exp 1 * M) ≤ η / 1800000 := by
    have hl2 : Real.log 2 < 1 := lt_trans log_two_lt (by norm_num)
    linarith
  have hkε : (k : ℝ) * ε ≤ 1 / (64 * Real.sqrt (L : ℝ)) := by
    have hεt : ε * t ^ (K - 1 / 2) = 1 / Real.sqrt t := by
      dsimp only [ε]
      rw [← Real.rpow_add ht_pos, show -K + (K - 1 / 2) = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg ht_pos.le, ← Real.sqrt_eq_rpow, one_div]
    have h1 : (k : ℝ) * ε ≤ 1 / (80 * Real.sqrt t) := by
      calc (k : ℝ) * ε ≤ (t ^ (K - 1 / 2) / 80) * ε :=
            mul_le_mul_of_nonneg_right hk_ub1 hε0.le
        _ = (ε * t ^ (K - 1 / 2)) / 80 := by ring
        _ = 1 / (80 * Real.sqrt t) := by rw [hεt]; ring
    refine le_trans h1 (div_le_div_of_nonneg_left zero_le_one
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))) ?_)
    linarith
  have hLε : ε * Real.sqrt (L : ℝ) ≤ 1 / 128 := by
    have h1 : ε * Real.sqrt t = t ^ (-(K - 1 / 2)) := by
      dsimp only [ε]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht_pos]
      congr 1; ring
    have h2 : t ^ (-(K - 1 / 2)) ≤ 1 / 36000000 := by
      rw [Real.rpow_neg ht_pos.le, ← one_div]
      have h36 : (36000000 : ℝ) ≤ t ^ (K - 1 / 2) :=
        le_trans (by norm_num : (36000000 : ℝ) ≤ 48000000) htδ_ge
      exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 36000000) h36
    calc ε * Real.sqrt (L : ℝ)
        ≤ ε * ((5 / 4 : ℝ) * Real.sqrt t) := mul_le_mul_of_nonneg_left hsqL_ub hε0.le
      _ = (5 / 4 : ℝ) * (ε * Real.sqrt t) := by ring
      _ ≤ (5 / 4 : ℝ) * (1 / 36000000) := mul_le_mul_of_nonneg_left (h1 ▸ h2) (by norm_num)
      _ ≤ 1 / 128 := by norm_num
  have hkM : 20000 * Real.log (2 * Real.exp 1 * M) ≤ (k : ℝ) := by
    have h1 : 20000 * (η / 1800000) = η / 90 := by ring
    have hη_le1 : η ≤ t ^ (K - 1 / 2) := min_le_left _ _
    have hη_le2 : η ≤ t := le_trans (min_le_right _ _) (by
      have hsq : Real.sqrt (t / Real.log t) ≤ Real.sqrt t :=
        Real.sqrt_le_sqrt (div_le_self ht_pos.le (by
          have : Real.exp 1 ≤ t := le_trans exp_one_lt.le (by linarith)
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log t := Real.log_le_log (Real.exp_pos 1) this))
      have : Real.sqrt t ≤ t := by
        have hss := Real.sq_sqrt ht_pos.le
        have hs1 : 1 ≤ Real.sqrt t := (Real.le_sqrt zero_le_one ht_pos.le).mpr (by linarith)
        nlinarith only [hss, hs1]
      linarith)
    have : η / 90 ≤ min (t ^ (K - 1 / 2) / 80) t - 1 :=
      le_sub_iff_add_le.mpr (le_min (by linarith) (by linarith))
    linarith
  have hLM : 20000 * (Real.log (2 * Real.exp 1 * M)) ^ 2 ≤ (L : ℝ) := by
    have hη2 : η ^ 2 ≤ t / Real.log t := by
      calc η ^ 2 ≤ (Real.sqrt (t / Real.log t)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (min_le_right _ _) 2
        _ = t / Real.log t := Real.sq_sqrt (div_nonneg ht_pos.le hlogt_pos.le)
    calc 20000 * (Real.log (2 * Real.exp 1 * M)) ^ 2
        ≤ 20000 * (η / 1800000) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by rw [hlog2eM]; positivity) hlog2eM_ub 2) (by norm_num)
      _ = (20000 / 1800000 ^ 2 : ℝ) * η ^ 2 := by ring
      _ ≤ (1 / 2 : ℝ) * η ^ 2 :=
          mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg η)
      _ ≤ (1 / 2 : ℝ) * (t / Real.log t) := mul_le_mul_of_nonneg_left hη2 (by norm_num)
      _ ≤ (L : ℝ) := hL_lb
  have hnM : (k : ℝ) * Real.log (n : ℝ) + 1 ≤ (n : ℝ) / (2 * M) := by
    have ht1 : (1 : ℝ) ≤ t := le_trans (by norm_num : (1 : ℝ) ≤ 10 ^ 16) ht_big
    have hM_le_sq : M ≤ Real.exp (t / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : (1 : ℝ) ≤ Real.log t := by
        have het : Real.exp 1 ≤ t :=
          le_trans exp_one_lt.le (le_trans (by norm_num : (2.72 : ℝ) ≤ 10 ^ 16) ht_big)
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) het
      have h3 : t / Real.log t ≤ t ^ 2 :=
        le_trans (div_le_self ht_pos.le h1) (by rw [sq]; exact le_mul_of_one_le_left ht_pos.le ht1)
      have hη_t : η ≤ t :=
        le_trans (min_le_right (t ^ (K - 1 / 2)) _)
          (le_trans (Real.sqrt_le_sqrt h3) (Real.sqrt_sq ht_pos.le).le)
      linarith
    have hsqn : Real.exp (t / 2) * Real.exp (t / 2) = (n : ℝ) := by
      rw [← Real.exp_add, add_halves, Real.exp_log hn_pos]
    have ht4 : (k : ℝ) * t + 1 ≤ (1 / 2 : ℝ) * Real.exp (t / 2) := by
      have hsum := Real.sum_le_exp_of_nonneg (half_pos ht_pos).le 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      have hcube : 4 * t ^ 2 ≤ (t / 2) ^ 3 / 6 := by
        have h192 : (192 : ℝ) ≤ t := le_trans (by norm_num : (192 : ℝ) ≤ 10 ^ 16) ht_big
        have hm := mul_le_mul_of_nonneg_right h192 (sq_nonneg t)
        linarith
      have hkt : (k : ℝ) * t + 1 ≤ 2 * t ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right hk_ub2 ht_pos.le
        have h1t : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ ht1
        linarith
      linarith
    have hMpos : 0 < 2 * M := mul_pos (by norm_num) (Real.exp_pos _)
    rw [le_div_iff₀ hMpos]
    calc ((k : ℝ) * t + 1) * (2 * M)
        ≤ ((1 / 2 : ℝ) * Real.exp (t / 2)) * (2 * Real.exp (t / 2)) :=
          mul_le_mul ht4 (mul_le_mul_of_nonneg_left hM_le_sq (by norm_num))
            hMpos.le (mul_nonneg (by norm_num) (Real.exp_nonneg _))
      _ = Real.exp (t / 2) * Real.exp (t / 2) := by ring
      _ = (n : ℝ) := hsqn
  rcases exists_dense_no_large_epsRegular_any_density n k L hL3 hLodd hk2 hnk ε M
      hε0 hM1 hkε hLε hkM hLM hnM with ⟨E, hdE, hno⟩
  refine ⟨E, hε0, hε_half, hdE, fun X Y hreg => ?_⟩
  have hdiv : (n : ℝ) / M = (n : ℝ) * Real.exp (-(η / 2000000)) := by
    dsimp only [M]; rw [Real.exp_neg, div_eq_mul_inv]
  rw [← hdiv]
  rcases hno X Y hreg with hX | hY
  · exact lt_of_le_of_lt (by exact_mod_cast min_le_left X.card Y.card) hX
  · exact lt_of_le_of_lt (by exact_mod_cast min_le_right X.card Y.card) hY

/-- **Density-Free Polylogarithmic Super-Polynomial Obstruction**: for **every** exponent
`K > 1 / 2` (including `K = 1` and Or Meir's explicit `K = 100`, `ε = (log n) ^ (-100)`),
every `n` above an explicit threshold admits an `(n, n)`-bipartite graph `E` of edge density at
least `1 / 2` in which **every** `(log n) ^ (-K)`-regular pair `(X, Y)` --- of **arbitrary** edge
density `d(X, Y) ∈ [0, 1]` --- satisfies
`min(|X|, |Y|) < κ * n / ((1 / ε) ^ A * (log n) ^ B)` (for any prescribed `κ > 0`, `A, B ≥ 0`),
and quantitatively
`fAny(n, ε, 1 / 2) ≤ n * exp(-min((log n) ^ (K - 1 / 2), √(log n / log(log n))) / 2000000)`. -/
theorem polylog_regime_unrestricted_superpolylog (K : ℝ) (hK : 1 / 2 < K) :
    (∃ N₁ : ℕ, 16 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n →
      let ε : ℝ := (Real.log (n : ℝ)) ^ (-K)
      let η : ℝ := min ((Real.log (n : ℝ)) ^ (K - 1 / 2))
        (Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))
      ∃ E : Finset (Fin n × Fin n),
        0 < ε ∧ ε < 1 / 2 ∧ (1 / 2 : ℝ) ≤ graphDensity E ∧
        (∀ X Y : Finset (Fin n), IsEpsRegular E ε X Y →
          (min X.card Y.card : ℝ) < (n : ℝ) * Real.exp (-(η / 2000000))) ∧
        (fAny n ε (1 / 2) : ℝ) ≤ (n : ℝ) * Real.exp (-(η / 2000000))) ∧
    (∀ (κ A B : ℝ), 0 < κ → 0 ≤ A → 0 ≤ B →
      ∃ N₂ : ℕ, 16 ≤ N₂ ∧ ∀ n : ℕ, N₂ ≤ n →
        let ε : ℝ := (Real.log (n : ℝ)) ^ (-K)
        0 < ε ∧ ε < 1 / 2 ∧
        ∃ E : Finset (Fin n × Fin n),
          (1 / 2 : ℝ) ≤ graphDensity E ∧
          ∀ X Y : Finset (Fin n), IsEpsRegular E ε X Y →
            (min X.card Y.card : ℝ) <
              κ * (n : ℝ) / ((1 / ε) ^ A * (Real.log (n : ℝ)) ^ B)) := by
  have hδ : 0 < K - 1 / 2 := by linarith
  -- First construct `N₁` for the quantitative exponential-in-`η` obstruction
  have hquant := polylog_regime_unrestricted_part1 K hK
  rcases hquant with ⟨N₁, hN₁, hN₁_spec⟩
  refine ⟨⟨N₁, hN₁, fun n hn => ?_⟩, ?_⟩
  · rcases hN₁_spec n hn with ⟨E, hε0, hεh, hdE, hno⟩
    set ε : ℝ := (Real.log (n : ℝ)) ^ (-K)
    set η : ℝ := min ((Real.log (n : ℝ)) ^ (K - 1 / 2))
      (Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))
    set Bnd : ℝ := (n : ℝ) * Real.exp (-(η / 2000000))
    have hBnd_nn : 0 ≤ Bnd := by positivity
    have hfA : fAny n ε (1 / 2) ≤ Nat.floor Bnd :=
      fAny_le_of_exists E hdE fun X Y hreg => Nat.le_of_lt_succ (by
        have hlt : (min X.card Y.card : ℝ) < (Nat.floor Bnd : ℝ) + 1 :=
          lt_trans (hno X Y hreg) (Nat.lt_floor_add_one Bnd)
        rw [← Nat.cast_min, ← Nat.cast_one, ← Nat.cast_add] at hlt
        exact Nat.cast_lt.mp hlt)
    exact ⟨E, hε0, hεh, hdE, hno,
      le_trans (by exact_mod_cast hfA) (Nat.floor_le hBnd_nn)⟩
  · intro κ A B hκ hA hB
    set D : ℝ := A * K + B + 1
    set C₀ : ℝ := 2000000 * (D + max 0 (-Real.log κ) + 1)
    -- For large `t = log n`, both `t ^ (K - 1/2) ≥ C₀ * log t` and `√(t / log t) ≥ C₀ * log t`,
    -- so `η / 2000000 > D * log t - log κ`, i.e., `exp (-(η / 2000000)) < κ / t ^ (A * K + B)`.
    rcases eventually_mul_log_rpow_le (2 * C₀ / (K - 1 / 2)) 1 with ⟨S₁, _, hS₁⟩
    rcases eventually_mul_log_rpow_le (2 * C₀ ^ 2) 3 with ⟨S₂, _, hS₂⟩
    set s₀ : ℝ := max (max 16 (S₁ : ℝ)) (S₂ : ℝ)
    set N₂ : ℕ := max N₁ (Nat.ceil (Real.exp (s₀ ^ (1 / min 1 (K - 1 / 2)))))
    have hmin_pos : 0 < min 1 (K - 1 / 2) := lt_min zero_lt_one hδ
    refine ⟨N₂, le_trans hN₁ (le_max_left _ _), fun n hn => ?_⟩
    rcases hN₁_spec n (le_trans (le_max_left _ _) hn) with ⟨E, hε0, hεh, hdE, hno⟩
    set t : ℝ := Real.log (n : ℝ)
    set ε : ℝ := t ^ (-K)
    set η : ℝ := min (t ^ (K - 1 / 2)) (Real.sqrt (t / Real.log t))
    refine ⟨hε0, hεh, E, hdE, fun X Y hreg => lt_of_lt_of_le (hno X Y hreg) ?_⟩
    have ht_ge : s₀ ^ (1 / min 1 (K - 1 / 2)) ≤ t := by
      have hexp : Real.exp (s₀ ^ (1 / min 1 (K - 1 / 2))) ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
      calc s₀ ^ (1 / min 1 (K - 1 / 2)) =
            Real.log (Real.exp (s₀ ^ (1 / min 1 (K - 1 / 2)))) := (Real.log_exp _).symm
        _ ≤ t := Real.log_le_log (Real.exp_pos _) hexp
    have hs₀_pos : (16 : ℝ) ≤ s₀ := le_trans (le_max_left 16 _) (le_max_left _ _)
    have ht_ge_s₀ : s₀ ≤ t := by
      have h1 : (1 : ℝ) ≤ 1 / min 1 (K - 1 / 2) :=
        (one_le_div hmin_pos).mpr (min_le_left 1 _)
      exact le_trans (by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ s₀) h1) ht_ge
    have ht_pos : 0 < t := by linarith
    have hlogt_ge1 : (1 : ℝ) ≤ Real.log t := by
      have : Real.exp 1 ≤ t := le_trans exp_one_lt.le (by linarith)
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log t := Real.log_le_log (Real.exp_pos 1) this
    have hC₀_pos : 0 < C₀ := by
      have : 0 < D := by positivity
      have : 0 ≤ max 0 (-Real.log κ) := le_max_left _ _
      dsimp only [C₀]; positivity
    have hb1 : C₀ * Real.log t ≤ t ^ (K - 1 / 2) := by
      set v : ℕ := Nat.floor (t ^ (K - 1 / 2))
      have hthδ_ge : s₀ ≤ t ^ (K - 1 / 2) := by
        calc s₀ = (s₀ ^ (1 / min 1 (K - 1 / 2))) ^ (min 1 (K - 1 / 2)) := by
              rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hmin_pos.ne', Real.rpow_one]
          _ ≤ t ^ (min 1 (K - 1 / 2)) := Real.rpow_le_rpow (by positivity) ht_ge hmin_pos.le
          _ ≤ t ^ (K - 1 / 2) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (min_le_right 1 _)
      have hv_ge : S₁ ≤ v := Nat.le_floor
        (le_trans (le_trans (le_max_right 16 _) (le_max_left _ _)) hthδ_ge)
      have h1 := hS₁ v hv_ge
      rw [Real.rpow_one] at h1
      have hv_ub : (v : ℝ) ≤ t ^ (K - 1 / 2) := Nat.floor_le (by positivity)
      have hv_lb : (1 / 2 : ℝ) * t ^ (K - 1 / 2) ≤ (v : ℝ) := by
        have := Nat.sub_one_lt_floor (t ^ (K - 1 / 2)); linarith
      have hlogv : Real.log (t ^ (K - 1 / 2)) ≤ 2 * Real.log (v : ℝ) := by
        have : t ^ (K - 1 / 2) ≤ (v : ℝ) ^ 2 := by nlinarith
        calc Real.log (t ^ (K - 1 / 2)) ≤ Real.log ((v : ℝ) ^ 2) :=
              Real.log_le_log (by positivity) this
          _ = 2 * Real.log (v : ℝ) := by rw [Real.log_pow]; norm_num
      have hlogt_eq : C₀ * Real.log t = (C₀ / (K - 1 / 2)) * Real.log (t ^ (K - 1 / 2)) := by
        rw [Real.log_rpow ht_pos, ← mul_assoc, div_mul_cancel₀ _ hδ.ne']
      calc C₀ * Real.log t
          = (C₀ / (K - 1 / 2)) * Real.log (t ^ (K - 1 / 2)) := hlogt_eq
        _ ≤ (C₀ / (K - 1 / 2)) * (2 * Real.log (v : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogv (by positivity)
        _ = 2 * C₀ / (K - 1 / 2) * Real.log (v : ℝ) := by ring
        _ ≤ (v : ℝ) := h1
        _ ≤ t ^ (K - 1 / 2) := hv_ub
    -- Bound 2: `C₀ * log t ≤ √(t / log t)`
    have hb2 : C₀ * Real.log t ≤ Real.sqrt (t / Real.log t) := by
      set u : ℕ := Nat.floor t
      have hu_ge : S₂ ≤ u := Nat.le_floor (le_trans (le_max_right _ _) ht_ge_s₀)
      have h2 := hS₂ u hu_ge
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
      have hu_ub : (u : ℝ) ≤ t := Nat.floor_le ht_pos.le
      have hu_lb : (15 / 16 : ℝ) * t ≤ (u : ℝ) := by
        have := Nat.sub_one_lt_floor t; linarith
      have hlogu : Real.log t ≤ (5 / 4 : ℝ) * Real.log (u : ℝ) := by
        have hu15 : (15 : ℝ) ≤ (u : ℝ) := by linarith
        have hlu_ge : (2 : ℝ) ≤ Real.log (u : ℝ) := by
          have he2 : Real.exp 2 ≤ (u : ℝ) := by
            have he1 : Real.exp 1 ≤ 3 := le_trans exp_one_lt.le (by norm_num)
            have : Real.exp 2 = (Real.exp 1) ^ (2 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
            rw [this]; nlinarith [pow_le_pow_left₀ (Real.exp_nonneg 1) he1 2]
          calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
            _ ≤ Real.log (u : ℝ) := Real.log_le_log (Real.exp_pos 2) he2
        have htu : t ≤ (16 / 15 : ℝ) * (u : ℝ) := by linarith
        have hl16 : Real.log (16 / 15 : ℝ) ≤ 1 / 2 :=
          le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
        calc Real.log t ≤ Real.log ((16 / 15 : ℝ) * (u : ℝ)) := Real.log_le_log ht_pos htu
          _ = Real.log (16 / 15 : ℝ) + Real.log (u : ℝ) :=
              Real.log_mul (by norm_num) (by linarith)
          _ ≤ (5 / 4 : ℝ) * Real.log (u : ℝ) := by linarith
      have hcube : (C₀ * Real.log t) ^ 2 * Real.log t ≤ t := by
        have hlu_pos : 0 < Real.log (u : ℝ) := by linarith
        calc (C₀ * Real.log t) ^ 2 * Real.log t
            = C₀ ^ 2 * (Real.log t) ^ 3 := by ring
          _ ≤ C₀ ^ 2 * ((5 / 4 : ℝ) * Real.log (u : ℝ)) ^ 3 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) hlogu 3) (sq_nonneg C₀)
          _ = (125 / 64 : ℝ) * C₀ ^ 2 * (Real.log (u : ℝ)) ^ 3 := by ring
          _ ≤ 2 * C₀ ^ 2 * (Real.log (u : ℝ)) ^ 3 := by
              nlinarith [sq_nonneg C₀, pow_pos hlu_pos 3]
          _ ≤ (u : ℝ) := h2
          _ ≤ t := hu_ub
      exact (Real.le_sqrt (by positivity) (by positivity)).mpr
        ((le_div_iff₀ (by positivity)).mpr hcube)
    have hη_lb : C₀ * Real.log t ≤ η := le_min hb1 hb2
    have hexp_le : Real.exp (-(η / 2000000)) ≤
        κ / ((1 / ε) ^ A * t ^ B) := by
      have hden_eq : (1 / ε) ^ A * t ^ B = Real.exp ((A * K + B) * Real.log t) := by
        have h1ε : 1 / ε = t ^ K := by
          dsimp only [ε]; rw [one_div, Real.rpow_neg ht_pos.le, inv_inv]
        rw [h1ε, ← Real.rpow_mul ht_pos.le, mul_comm K A, ← Real.rpow_add ht_pos,
          Real.rpow_def_of_pos ht_pos, mul_comm]
      rw [hden_eq, ← Real.exp_log hκ, ← Real.exp_sub]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (D + max 0 (-Real.log κ) + 1) * Real.log t ≤ η / 2000000 := by
        have : C₀ / 2000000 = D + max 0 (-Real.log κ) + 1 := by dsimp only [C₀]; ring
        linarith
      have h2 : -Real.log κ ≤ max 0 (-Real.log κ) := le_max_right _ _
      have h3 : max 0 (-Real.log κ) ≤ max 0 (-Real.log κ) * Real.log t :=
        le_mul_of_one_le_right (le_max_left _ _) hlogt_ge1
      have h4 : (A * K + B) * Real.log t ≤ D * Real.log t :=
        mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith) (by linarith)
      linarith
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc (n : ℝ) * Real.exp (-(η / 2000000))
        ≤ (n : ℝ) * (κ / ((1 / ε) ^ A * t ^ B)) := mul_le_mul_of_nonneg_left hexp_le hn_nn
      _ = κ * (n : ℝ) / ((1 / ε) ^ A * t ^ B) := by ring

/-- **Strong Negative Resolution of MathOverflow 435527 (Unrestricted Density)**: there do not exist
constants `κ > 0`, `A ≥ 0`, `B ≥ 0`, and `N₀ ≥ 2` such that for every `n ≥ N₀`, every
`ε ∈ (0, 1 / 2)`, and every `(n, n)`-bipartite graph `E`, there is an `ε`-regular pair `(X, Y)`
(even without any lower bound on `d(X, Y)`) with
`|X|, |Y| ≥ κ * n / ((1 / ε) ^ A * (log n) ^ B)`. -/
theorem mathoverflow_435527 :
    ¬ (∃ (κ A B : ℝ) (N₀ : ℕ), 0 < κ ∧ 0 ≤ A ∧ 0 ≤ B ∧ 2 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        ∀ E : Finset (Fin n × Fin n),
          ∃ X Y : Finset (Fin n),
            IsEpsRegular E ε X Y ∧
            κ * (n : ℝ) / ((1 / ε) ^ A * (Real.log (n : ℝ)) ^ B) ≤ (X.card : ℝ) ∧
            κ * (n : ℝ) / ((1 / ε) ^ A * (Real.log (n : ℝ)) ^ B) ≤ (Y.card : ℝ)) := by
  rintro ⟨κ, A, B, N₀, hκ, hA, hB, _, hall⟩
  -- Instantiate at Or Meir's explicit polylogarithmic parameter `ε = (log n) ^ (-100)`.
  rcases (polylog_regime_unrestricted_superpolylog 100 (by norm_num)).2 κ A B hκ hA hB with
    ⟨N₂, _, hN₂⟩
  set n : ℕ := max N₀ N₂
  rcases hN₂ n (le_max_right _ _) with ⟨hε0, hεh, E, _, hno⟩
  rcases hall n (le_max_left _ _) ((Real.log (n : ℝ)) ^ (-(100 : ℝ))) hε0 hεh E with
    ⟨X, Y, hreg, hX, hY⟩
  have hlt := hno X Y hreg
  have hmin : κ * (n : ℝ) /
      ((1 / (Real.log (n : ℝ)) ^ (-(100 : ℝ))) ^ A * (Real.log (n : ℝ)) ^ B) ≤
      (min X.card Y.card : ℝ) := by
    exact le_min hX hY
  linarith

/-- **Negative Resolution of MathOverflow 435527 (Density-Preserving Formulation)**: a fortiori,
there do not exist `c > 0`, `κ > 0`, `A ≥ 0`, `B ≥ 0`, and `N₀ ≥ 2` guaranteeing an `ε`-regular
pair `(X, Y)` with `d(X, Y) ≥ c * d(E)` and `|X|, |Y| ≥ κ * n / ((1 / ε) ^ A * (log n) ^ B)`. -/
theorem mathoverflow_435527_density_preserving :
    ¬ (∃ (c κ A B : ℝ) (N₀ : ℕ), 0 < c ∧ 0 < κ ∧ 0 ≤ A ∧ 0 ≤ B ∧ 2 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        ∀ E : Finset (Fin n × Fin n),
          ∃ X Y : Finset (Fin n),
            IsEpsRegular E ε X Y ∧
            c * graphDensity E ≤ edgeDensity E X Y ∧
            κ * (n : ℝ) / ((1 / ε) ^ A * (Real.log (n : ℝ)) ^ B) ≤ (X.card : ℝ) ∧
            κ * (n : ℝ) / ((1 / ε) ^ A * (Real.log (n : ℝ)) ^ B) ≤ (Y.card : ℝ)) := by
  rintro ⟨_, κ, A, B, N₀, _, hκ, hA, hB, hN₀, hall⟩
  exact mathoverflow_435527 ⟨κ, A, B, N₀, hκ, hA, hB, hN₀, fun n hn ε hε0 hε1 E => by
    rcases hall n hn ε hε0 hε1 E with ⟨X, Y, hreg, _, hX, hY⟩
    exact ⟨X, Y, hreg, hX, hY⟩⟩

/-! ### Section 6: Complete dichotomy for the global-threshold variant `|A|, |B| ≥ ε * n` -/

/-- **Global-Threshold Dichotomy (`|A|, |B| ≥ ε * n`)**:
1. *Vacuous linear-in-`ε` existence*: for every `n ≥ 2`, every `ε ∈ (1 / n, 1)`, and every
   `(n, n)`-bipartite graph `E`, there exists a (vacuously) globally `ε`-regular pair `(X, Y)` with
   `|X| = |Y| = ⌈ε * n⌉ - 1` and `d(X, Y) ≥ d(E)`.
2. *Near-matching density-retaining barrier*: for every `n ≥ 4` and every `ε ∈ (0, 1 / 400]` with
   `5620 * log₂ n ≤ ε * n`, there exists an `(n, n)`-bipartite graph `E` of edge density at least
   `1 / 2` in which every globally `ε`-regular pair `(X, Y)` with `d(X, Y) ≥ ε` satisfies
   `min(|X|, |Y|) ≤ 2500 * ε * n * log₂(6 / ε)` (within a logarithmic factor in `1 / ε` of the
   vacuity threshold `ε * n`; in particular ruling out `n / poly(log n)` at `ε = n ^ (-α)`).
3. *Density-free polylogarithmic non-vacuous barrier*: for every `K > 1 / 2` (including `K = 100`)
   and every `η ∈ (0, K - 1 / 2)`, for all sufficiently large `n` there exists an `(n, n)`-bipartite
   graph `E` of edge density at least `1 / 2` in which every globally `(log n) ^ (-K)`-regular pair
   `(X, Y)` --- of **arbitrary** density `d(X, Y) ∈ [0, 1]` --- satisfies
   `min(|X|, |Y|) < ε * n * (log n) ^ (1 / 2 + η)` where `ε = (log n) ^ (-K)`. -/
theorem globalEpsRegular_dichotomy :
    (∀ (n : ℕ), 2 ≤ n → ∀ ε : ℝ, 1 / (n : ℝ) < ε → ε ≤ 1 →
      ∀ E : Finset (Fin n × Fin n),
        ∃ X Y : Finset (Fin n),
          IsGlobalEpsRegular E ε X Y ∧
          X.card = Nat.ceil (ε * (n : ℝ)) - 1 ∧
          Y.card = Nat.ceil (ε * (n : ℝ)) - 1 ∧
          graphDensity E ≤ edgeDensity E X Y) ∧
    (∀ (n : ℕ), 4 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 400 →
      5620 * Real.logb 2 (n : ℝ) ≤ ε * (n : ℝ) →
      ∃ E : Finset (Fin n × Fin n),
        (1 / 2 : ℝ) ≤ graphDensity E ∧
        ∀ X Y : Finset (Fin n), IsGlobalEpsRegular E ε X Y → ε ≤ edgeDensity E X Y →
          (min X.card Y.card : ℝ) ≤ 2500 * ε * (n : ℝ) * Real.logb 2 (6 / ε)) ∧
    (∀ (K η : ℝ), 1 / 2 < K → 0 < η → η < K - 1 / 2 →
      ∃ N₃ : ℕ, 16 ≤ N₃ ∧ ∀ n : ℕ, N₃ ≤ n →
        let ε : ℝ := (Real.log (n : ℝ)) ^ (-K)
        ∃ E : Finset (Fin n × Fin n),
          (1 / 2 : ℝ) ≤ graphDensity E ∧
          ∀ X Y : Finset (Fin n), IsGlobalEpsRegular E ε X Y →
            (min X.card Y.card : ℝ) < ε * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 + η)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Vacuous existence at `m = ⌈ε * n⌉ - 1`
    intro n hn ε hε_lb hε_ub E
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hεn_gt1 : 1 < ε * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hε_lb
    have hεn_le : ε * (n : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_left hn_pos.le hε_ub
    set m : ℕ := Nat.ceil (ε * (n : ℝ)) - 1
    have hceil_ge2 : 2 ≤ Nat.ceil (ε * (n : ℝ)) := by
      by_contra hlt
      have hle1 : Nat.ceil (ε * (n : ℝ)) ≤ 1 := by omega
      have : ε * (n : ℝ) ≤ 1 := le_trans (Nat.le_ceil _) (by exact_mod_cast hle1)
      linarith
    have hm1 : 1 ≤ m := by omega
    have hmn : m ≤ n := by
      have : Nat.ceil (ε * (n : ℝ)) ≤ n := Nat.ceil_le.mpr hεn_le
      omega
    have hm_lt : (m : ℝ) < ε * (n : ℝ) := by
      have h1 : (Nat.ceil (ε * (n : ℝ)) : ℝ) < ε * (n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : (m : ℝ) = (Nat.ceil (ε * (n : ℝ)) : ℝ) - 1 := by
        dsimp only [m]; rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have hcard_u : (Finset.univ : Finset (Fin n)).card = n := by simp
    rcases exists_subpair_density_ge E hm1 (hcard_u ▸ hmn) hm1 (hcard_u ▸ hmn) with
      ⟨X, _, Y, _, hXc, hYc, hdXY⟩
    refine ⟨X, Y, ⟨Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega),
      fun A hAX _ _ _ _ hAc _ => ?_⟩, hXc, hYc, hdXY⟩
    have hAle : (A.card : ℝ) ≤ (m : ℝ) := by
      rw [← hXc]; exact_mod_cast Finset.card_le_card hAX
    linarith
  · -- Part 2: Near-matching density-retaining barrier via `exists_dense_no_large_holeFree`
    intro n hn ε hε0 hε400 hlog_le
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    set Lam : ℝ := 2500 * Real.logb 2 (6 / ε)
    have hlogb_ge : (11 : ℝ) ≤ Real.logb 2 (6 / ε) := by
      have h2400 : (2 : ℝ) ^ (11 : ℕ) ≤ 6 / ε := by
        rw [le_div_iff₀ hε0]; norm_num; linarith
      calc (11 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (11 : ℕ)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
        _ ≤ Real.logb 2 (6 / ε) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h2400
    have hLam_ge : (27500 : ℝ) ≤ Lam := by dsimp only [Lam]; linarith
    set δ : ℝ := 1 / Lam
    have hδ0 : 0 < δ := by positivity
    have hδh : δ < 1 / 2 := by
      dsimp only [δ]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    rcases exists_dense_no_large_holeFree n hn δ hδ0 hδh with ⟨E, hdE, hhf, _, _⟩
    refine ⟨E, hdE, fun X Y hglob hdXY => ?_⟩
    by_contra hgt
    have hm_gt : Lam * ε * (n : ℝ) < (min X.card Y.card : ℝ) := by
      have : 2500 * ε * (n : ℝ) * Real.logb 2 (6 / ε) = Lam * ε * (n : ℝ) := by
        dsimp only [Lam]; ring
      linarith
    have hhf_XY : IsHoleFree E δ X Y := by
      refine ⟨hglob.1, hglob.2.1, ?_⟩
      rintro ⟨A, hAX, B, hBY, hA, hB, hAc, hBc, hzero⟩
      have hX_ge : Lam * ε * (n : ℝ) ≤ (X.card : ℝ) :=
        le_trans hm_gt.le (by exact_mod_cast min_le_left X.card Y.card)
      have hY_ge : Lam * ε * (n : ℝ) ≤ (Y.card : ℝ) :=
        le_trans hm_gt.le (by exact_mod_cast min_le_right X.card Y.card)
      have hδLam : δ * (Lam * ε * (n : ℝ)) = ε * (n : ℝ) := by
        dsimp only [δ]; field_simp
      have hAg : ε * (n : ℝ) ≤ (A.card : ℝ) :=
        le_trans (hδLam ▸ mul_le_mul_of_nonneg_left hX_ge hδ0.le) hAc
      have hBg : ε * (n : ℝ) ≤ (B.card : ℝ) :=
        le_trans (hδLam ▸ mul_le_mul_of_nonneg_left hY_ge hδ0.le) hBc
      have hlt := hglob.2.2 A hAX B hBY hA hB hAg hBg
      rw [edgeDensity_eq_edgeCount, hzero, Nat.cast_zero, zero_div, abs_lt] at hlt
      linarith
    have hub := hhf X Y hhf_XY
    have hub1 : (Nat.floor (6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * δ))) : ℝ) ≤
        ε * (n : ℝ) := by
      refine le_trans (Nat.floor_le (by positivity)) (le_of_eq ?_)
      have hexp : -(1 : ℝ) / (2500 * δ) = -Real.logb 2 (6 / ε) := by
        dsimp only [δ, Lam]; field_simp
      rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
        (by positivity)]
      field_simp
    have hub2 : (Nat.ceil (5620 * Real.logb 2 (n : ℝ)) : ℝ) ≤ ε * (n : ℝ) + 1 := by
      have := Nat.ceil_lt_add_one (show 0 ≤ 5620 * Real.logb 2 (n : ℝ) by
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        exact mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) h1))
      linarith
    have hubR : (min X.card Y.card : ℝ) ≤ ε * (n : ℝ) + 1 := by
      rcases max_choice (Nat.floor (6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * δ))))
          (Nat.ceil (5620 * Real.logb 2 (n : ℝ))) with he | he
      · have : (min X.card Y.card : ℝ) ≤
            (Nat.floor (6 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (2500 * δ))) : ℝ) := by
          exact_mod_cast (he ▸ hub)
        linarith
      · have : (min X.card Y.card : ℝ) ≤
            (Nat.ceil (5620 * Real.logb 2 (n : ℝ)) : ℝ) := by
          exact_mod_cast (he ▸ hub)
        linarith
    have hεn_ge1 : (1 : ℝ) ≤ ε * (n : ℝ) := by
      have : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
          _ ≤ Real.logb 2 (n : ℝ) :=
              Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
      linarith
    nlinarith
  · -- Part 3: Density-free global barrier via `polylog_regime_unrestricted_superpolylog`
    -- at effective relative parameter `ε' = (log n) ^ (-(1 / 2 + η))`!
    intro K η hK hη0 hη_lt
    set K' : ℝ := 1 / 2 + η
    have hK' : 1 / 2 < K' := by dsimp only [K']; linarith
    have hK'_lt : K' < K := by dsimp only [K']; linarith
    rcases (polylog_regime_unrestricted_superpolylog K' hK').2 1 0 (K - K')
        zero_lt_one le_rfl (by linarith) with ⟨N₃, hN₃, hspec⟩
    refine ⟨N₃, hN₃, fun n hn => ?_⟩
    rcases hspec n hn with ⟨hε'0, _, E, hdE, hno⟩
    set t : ℝ := Real.log (n : ℝ)
    have ht_gt1 : 1 < t := by
      have hn16 : 16 ≤ n := le_trans hN₃ hn
      have : Real.exp 1 < (n : ℝ) :=
        lt_of_lt_of_le (lt_trans exp_one_lt (by norm_num : (2.72 : ℝ) < 16))
          (by exact_mod_cast hn16)
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < t := Real.log_lt_log (Real.exp_pos 1) this
    set ε : ℝ := t ^ (-K)
    set ε' : ℝ := t ^ (-K')
    have hε_le_ε' : ε ≤ ε' := Real.rpow_le_rpow_of_exponent_le ht_gt1.le (by linarith)
    have hthresh_eq : 1 * (n : ℝ) / ((1 / ε') ^ (0 : ℝ) * t ^ (K - K')) =
        ε * (n : ℝ) * t ^ K' := by
      have ht0 : 0 ≤ t := by linarith
      rw [Real.rpow_zero, one_mul, one_mul, div_eq_mul_inv, ← Real.rpow_neg ht0]
      dsimp only [ε, K']
      have : (n : ℝ) * t ^ (-(K - (1 / 2 + η))) =
          t ^ (-K) * (n : ℝ) * t ^ (1 / 2 + η) := by
        rw [mul_comm (t ^ (-K)) (n : ℝ), mul_assoc, ← Real.rpow_add (by linarith)]
        congr 2; ring
      exact this
    refine ⟨E, hdE, fun X Y hglob => ?_⟩
    by_contra hge
    have hm_ge : ε * (n : ℝ) * t ^ K' ≤ (min X.card Y.card : ℝ) := not_lt.mp hge
    have hreg' : IsEpsRegular E ε' X Y := by
      refine ⟨hglob.1, hglob.2.1, fun A hAX B hBY hA hB hAc hBc => ?_⟩
      have hX_ge : ε * (n : ℝ) * t ^ K' ≤ (X.card : ℝ) :=
        le_trans hm_ge (by exact_mod_cast min_le_left X.card Y.card)
      have hY_ge : ε * (n : ℝ) * t ^ K' ≤ (Y.card : ℝ) :=
        le_trans hm_ge (by exact_mod_cast min_le_right X.card Y.card)
      have hprod : ε' * (ε * (n : ℝ) * t ^ K') = ε * (n : ℝ) := by
        dsimp only [ε']
        have : t ^ (-K') * t ^ K' = 1 := by
          rw [← Real.rpow_add (by linarith), neg_add_cancel, Real.rpow_zero]
        linear_combination (ε * (n : ℝ)) * this
      have hAg : ε * (n : ℝ) ≤ (A.card : ℝ) :=
        le_trans (hprod ▸ mul_le_mul_of_nonneg_left hX_ge hε'0.le) hAc
      have hBg : ε * (n : ℝ) ≤ (B.card : ℝ) :=
        le_trans (hprod ▸ mul_le_mul_of_nonneg_left hY_ge hε'0.le) hBc
      exact lt_of_lt_of_le (hglob.2.2 A hAX B hBY hA hB hAg hBg) hε_le_ε'
    have hlt := hno X Y hreg'
    rw [hthresh_eq] at hlt
    linarith

end Mathoverflow435527

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435527.main) :=
  Mathoverflow435527.mathoverflow_435527
