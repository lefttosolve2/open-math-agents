import OMAStatements.S_mo_39615
import Mathlib

/-!
# Disproof of MathOverflow 39615

We refute `OMA.S_mo_39615.main` (showing that the induced map `m : MappingCyl g → MappingCyl f`
between mapping cylinders of a pullback square of Hurewicz fibrations need not be a Hurewicz
fibration in the category of topological spaces).

Take `A = (0, 1)`, `B = [0, 1]`, `f : A → B` the inclusion, and trivial bundles
`X = A × ℚ → A`, `Y = B × ℚ → B` with `g(a, y) = (f a, y)`. Because `ℚ` is totally
disconnected, lifting the standard contraction homotopy of `MappingCyl f` on `Z = MappingCyl f × ℚ`
forces a continuous inverse `(MappingCyl f) × ℚ → MappingCyl g`. Yet `m × id_ℚ` fails to be a
homeomorphism near `(0, 0) ∈ B × ℚ`: enumerating irrationals `√2 / k` produces a saturated open set
around `{0} × ℚ` in `MappingCyl g` whose image in `MappingCyl f × ℚ` contains no product
neighborhood of `(0, 0)`.
-/

namespace OMA.Mo39615

open OMA.S_mo_39615

abbrev A0 : Type := Set.Ioo (0 : ℝ) 1
abbrev B0 : Type := unitInterval
abbrev X0 : Type := A0 × ℚ
abbrev Y0 : Type := B0 × ℚ

def f0 : C(A0, B0) where
  toFun a := ⟨a.1, Set.Ioo_subset_Icc_self a.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

def g0 : C(X0, Y0) where
  toFun x := (f0 x.1, x.2)
  continuous_toFun := (f0.continuous.comp continuous_fst).prodMk continuous_snd

def q0 : C(X0, A0) := ⟨Prod.fst, continuous_fst⟩
def p0 : C(Y0, B0) := ⟨Prod.fst, continuous_fst⟩

lemma comm0 (x : X0) : p0 (g0 x) = f0 (q0 x) := rfl

lemma isPullback0 : IsPullbackSquare f0 g0 q0 p0 := by
  refine ⟨comm0, ?_⟩
  refine ⟨⟨fun w => (w.1.1, w.1.2.2), (continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))⟩, ?_, ?_⟩
  · intro x hx
    rfl
  · intro w
    refine ⟨rfl, ?_⟩
    apply Prod.ext
    · exact w.2
    · rfl

lemma fst_isHurewiczFibration (D E : Type) [TopologicalSpace D] [TopologicalSpace E] :
    IsHurewiczFibration (⟨Prod.fst, continuous_fst⟩ : C(D × E, D)) := by
  intro Z _ h₀ H hmatch
  refine ⟨⟨fun p => (H p, (h₀ p.1).2),
    H.continuous.prodMk ((continuous_snd.comp h₀.continuous).comp continuous_fst)⟩, ?_, ?_⟩
  · intro z
    exact Prod.ext (hmatch z).symm rfl
  · intro z t
    rfl

lemma cyl_projB_wd : ∀ u₁ u₂ : (A0 × unitInterval) ⊕ B0,
    cylSetoid f0 u₁ u₂ →
    (Sum.elim (fun p : A0 × unitInterval => f0 p.1) id u₁ =
     Sum.elim (fun p : A0 × unitInterval => f0 p.1) id u₂) := by
  intro u₁ u₂ h
  change cylTag f0 u₁ = cylTag f0 u₂ at h
  cases u₁ with
  | inl p₁ =>
    rcases p₁ with ⟨a₁, s₁⟩
    cases u₂ with
    | inl p₂ =>
      rcases p₂ with ⟨a₂, s₂⟩
      by_cases hs₁ : s₁ = 1 <;> by_cases hs₂ : s₂ = 1
      · simp only [cylTag, hs₁, ↓reduceDIte, hs₂] at h
        exact Sum.inr.inj h
      · simp only [cylTag, hs₁, ↓reduceDIte, hs₂] at h
        cases h
      · simp only [cylTag, hs₁, ↓reduceDIte, hs₂] at h
        cases h
      · simp only [cylTag, hs₁, ↓reduceDIte, hs₂] at h
        exact congrArg (fun z => f0 z.1) (Sum.inl.inj h)
    | inr b₂ =>
      by_cases hs₁ : s₁ = 1
      · simp only [cylTag, hs₁, ↓reduceDIte] at h
        exact Sum.inr.inj h
      · simp only [cylTag, hs₁, ↓reduceDIte] at h
        cases h
  | inr b₁ =>
    cases u₂ with
    | inl p₂ =>
      rcases p₂ with ⟨a₂, s₂⟩
      by_cases hs₂ : s₂ = 1
      · simp only [cylTag, hs₂, ↓reduceDIte] at h
        exact Sum.inr.inj h
      · simp only [cylTag, hs₂, ↓reduceDIte] at h
        cases h
    | inr b₂ =>
      simp only [cylTag] at h
      exact Sum.inr.inj h

def clamp01 (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 x), le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩

lemma continuous_clamp01 : Continuous clamp01 :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

lemma clamp01_eq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (clamp01 x).1 = x := by
  simp [clamp01, min_eq_right h1, max_eq_right h0]

lemma clamp01_of_eq {x : ℝ} {b : unitInterval} (hx : x = b.1) : clamp01 x = b :=
  Subtype.ext (by rw [clamp01_eq (hx ▸ b.2.1) (hx ▸ b.2.2), hx])

noncomputable def contractPath (n : MappingCyl f0) : C(unitInterval, MappingCyl f0) :=
  Quotient.lift
    (Sum.elim
      (fun p : A0 × unitInterval =>
        { toFun := fun t =>
            if t.1 ≤ (1 / 2 : ℝ) then
              Quotient.mk (cylSetoid f0) (.inr (clamp01 ((1 - 2 * t.1) + 2 * t.1 * (f0 p.1).1)))
            else
              Quotient.mk (cylSetoid f0) (.inl (p.1, clamp01 ((2 - 2 * t.1) + (2 * t.1 - 1) * p.2.1)))
          continuous_toFun := by
            apply Continuous.if_le
            · refine continuous_quot_mk.comp (continuous_inr.comp (continuous_clamp01.comp ?_))
              exact ((continuous_const.sub (continuous_const.mul continuous_subtype_val)).add
                ((continuous_const.mul continuous_subtype_val).mul continuous_const))
            · refine continuous_quot_mk.comp
                (continuous_inl.comp (continuous_const.prodMk (continuous_clamp01.comp ?_)))
              exact ((continuous_const.sub (continuous_const.mul continuous_subtype_val)).add
                (((continuous_const.mul continuous_subtype_val).sub continuous_const).mul continuous_const))
            · exact continuous_subtype_val
            · exact continuous_const
            · intro t ht
              apply Quotient.sound
              have ht1 : clamp01 ((2 - 2 * t.1) + (2 * t.1 - 1) * p.2.1) = 1 :=
                clamp01_of_eq (by change _ = (1 : ℝ); rw [ht]; ring)
              have hb : clamp01 ((1 - 2 * t.1) + 2 * t.1 * (f0 p.1).1) = f0 p.1 :=
                clamp01_of_eq (by rw [ht]; ring)
              change cylTag f0 (.inr _) = cylTag f0 (.inl _)
              simp only [cylTag, ht1, ↓reduceDIte, hb] })
      (fun b : B0 =>
        { toFun := fun t =>
            if t.1 ≤ (1 / 2 : ℝ) then
              Quotient.mk (cylSetoid f0) (.inr (clamp01 ((1 - 2 * t.1) + 2 * t.1 * b.1)))
            else
              Quotient.mk (cylSetoid f0) (.inr b)
          continuous_toFun := by
            apply Continuous.if_le
            · refine continuous_quot_mk.comp (continuous_inr.comp (continuous_clamp01.comp ?_))
              exact ((continuous_const.sub (continuous_const.mul continuous_subtype_val)).add
                ((continuous_const.mul continuous_subtype_val).mul continuous_const))
            · exact continuous_const
            · exact continuous_subtype_val
            · exact continuous_const
            · intro t ht
              have hb : clamp01 ((1 - 2 * t.1) + 2 * t.1 * b.1) = b :=
                clamp01_of_eq (by rw [ht]; ring)
              simp [hb] }))
    (fun u₁ u₂ hu => by
      apply ContinuousMap.ext
      intro t
      have hB := cyl_projB_wd u₁ u₂ hu
      by_cases ht : t.1 ≤ (1 / 2 : ℝ)
      · cases u₁ <;> cases u₂
        · simp only [Sum.elim_inl] at hB ⊢
          change (if t.1 ≤ (1 / 2 : ℝ) then _ else _) = if t.1 ≤ (1 / 2 : ℝ) then _ else _
          simp only [ht, ↓reduceIte]
          exact congrArg (fun b : B0 => Quotient.mk (cylSetoid f0) (.inr (clamp01 ((1 - 2 * t.1) + 2 * t.1 * b.1)))) hB
        · simp only [Sum.elim_inl, Sum.elim_inr] at hB ⊢
          change (if t.1 ≤ (1 / 2 : ℝ) then _ else _) = if t.1 ≤ (1 / 2 : ℝ) then _ else _
          simp only [ht, ↓reduceIte]
          exact congrArg (fun b : B0 => Quotient.mk (cylSetoid f0) (.inr (clamp01 ((1 - 2 * t.1) + 2 * t.1 * b.1)))) hB
        · simp only [Sum.elim_inl, Sum.elim_inr] at hB ⊢
          change (if t.1 ≤ (1 / 2 : ℝ) then _ else _) = if t.1 ≤ (1 / 2 : ℝ) then _ else _
          simp only [ht, ↓reduceIte]
          exact congrArg (fun b : B0 => Quotient.mk (cylSetoid f0) (.inr (clamp01 ((1 - 2 * t.1) + 2 * t.1 * b.1)))) hB
        · simp only [Sum.elim_inr] at hB ⊢
          change (if t.1 ≤ (1 / 2 : ℝ) then _ else _) = if t.1 ≤ (1 / 2 : ℝ) then _ else _
          simp only [ht, ↓reduceIte]
          exact congrArg (fun b : B0 => Quotient.mk (cylSetoid f0) (.inr (clamp01 ((1 - 2 * t.1) + 2 * t.1 * b.1)))) hB
      · cases u₁ with
        | inl p₁ =>
          rcases p₁ with ⟨a₁, s₁⟩
          cases u₂ with
          | inl p₂ =>
            rcases p₂ with ⟨a₂, s₂⟩
            change cylTag f0 (.inl (a₁, s₁)) = cylTag f0 (.inl (a₂, s₂)) at hu
            by_cases hs₁ : s₁ = 1 <;> by_cases hs₂ : s₂ = 1
            · simp only [cylTag, hs₁, ↓reduceDIte, hs₂] at hu
              injection hu with hfa
              change (if t.1 ≤ (1 / 2 : ℝ) then _ else _) = if t.1 ≤ (1 / 2 : ℝ) then _ else _
              simp only [ht, ↓reduceIte]
              apply Quotient.sound
              have hfa' : f0 a₁ = f0 a₂ := hfa
              have h11 : clamp01 ((2 - 2 * t.1) + (2 * t.1 - 1) * s₁.1) = 1 :=
                clamp01_of_eq (by rw [show s₁.1 = 1 from congrArg Subtype.val hs₁]; change _ = (1 : ℝ); ring)
              have h12 : clamp01 ((2 - 2 * t.1) + (2 * t.1 - 1) * s₂.1) = 1 :=
                clamp01_of_eq (by rw [show s₂.1 = 1 from congrArg Subtype.val hs₂]; change _ = (1 : ℝ); ring)
              change cylTag f0 (.inl _) = cylTag f0 (.inl _)
              simp only [cylTag, h11, h12, ↓reduceDIte, hfa']
            · simp only [cylTag, hs₁, ↓reduceDIte, hs₂] at hu; cases hu
            · simp only [cylTag, hs₁, ↓reduceDIte, hs₂] at hu; cases hu
            · simp only [cylTag, hs₁, ↓reduceDIte, hs₂] at hu
              injection hu with hpair
              have ha : a₁ = a₂ := congrArg Prod.fst hpair
              have hs : s₁ = s₂ := congrArg Subtype.val (congrArg Prod.snd hpair)
              subst ha; subst hs; rfl
          | inr b₂ =>
            change cylTag f0 (.inl (a₁, s₁)) = cylTag f0 (.inr b₂) at hu
            by_cases hs₁ : s₁ = 1
            · simp only [cylTag, hs₁, ↓reduceDIte] at hu
              injection hu with hfa
              change (if t.1 ≤ (1 / 2 : ℝ) then _ else _) = if t.1 ≤ (1 / 2 : ℝ) then _ else _
              simp only [ht, ↓reduceIte]
              apply Quotient.sound
              have h11 : clamp01 ((2 - 2 * t.1) + (2 * t.1 - 1) * s₁.1) = 1 :=
                clamp01_of_eq (by rw [show s₁.1 = 1 from congrArg Subtype.val hs₁]; change _ = (1 : ℝ); ring)
              change cylTag f0 (.inl _) = cylTag f0 (.inr _)
              simp only [cylTag, h11, ↓reduceDIte]
              exact congrArg Sum.inr hfa
            · simp only [cylTag, hs₁, ↓reduceDIte] at hu; cases hu
        | inr b₁ =>
          cases u₂ with
          | inl p₂ =>
            rcases p₂ with ⟨a₂, s₂⟩
            change cylTag f0 (.inr b₁) = cylTag f0 (.inl (a₂, s₂)) at hu
            by_cases hs₂ : s₂ = 1
            · simp only [cylTag, hs₂, ↓reduceDIte] at hu
              injection hu with hfa
              change (if t.1 ≤ (1 / 2 : ℝ) then _ else _) = if t.1 ≤ (1 / 2 : ℝ) then _ else _
              simp only [ht, ↓reduceIte]
              apply Quotient.sound
              have h12 : clamp01 ((2 - 2 * t.1) + (2 * t.1 - 1) * s₂.1) = 1 :=
                clamp01_of_eq (by rw [show s₂.1 = 1 from congrArg Subtype.val hs₂]; change _ = (1 : ℝ); ring)
              change cylTag f0 (.inr _) = cylTag f0 (.inl _)
              simp only [cylTag, h12, ↓reduceDIte]
              exact congrArg Sum.inr hfa
            · simp only [cylTag, hs₂, ↓reduceDIte] at hu; cases hu
          | inr b₂ =>
            change cylTag f0 (.inr b₁) = cylTag f0 (.inr b₂) at hu
            injection hu with hb
            change (if t.1 ≤ (1 / 2 : ℝ) then _ else _) = if t.1 ≤ (1 / 2 : ℝ) then _ else _
            simp only [ht, ↓reduceIte, hb]) n

lemma continuous_contractPath : Continuous contractPath := by
  unfold contractPath
  refine Continuous.quotient_lift ?_ _
  apply Continuous.sumElim
  · apply ContinuousMap.continuous_of_continuous_uncurry
    show Continuous (fun p : (A0 × unitInterval) × unitInterval =>
      if p.2.1 ≤ (1 / 2 : ℝ) then
        Quotient.mk (cylSetoid f0) (.inr (clamp01 ((1 - 2 * p.2.1) + 2 * p.2.1 * (f0 p.1.1).1)))
      else
        Quotient.mk (cylSetoid f0) (.inl (p.1.1, clamp01 ((2 - 2 * p.2.1) + (2 * p.2.1 - 1) * p.1.2.1))))
    apply Continuous.if_le
    · refine continuous_quot_mk.comp (continuous_inr.comp (continuous_clamp01.comp ?_))
      have hfa : Continuous (fun p : (A0 × unitInterval) × unitInterval => (f0 p.1.1).1) :=
        continuous_subtype_val.comp (f0.continuous.comp (continuous_fst.comp continuous_fst))
      have ht : Continuous (fun p : (A0 × unitInterval) × unitInterval => p.2.1) :=
        continuous_subtype_val.comp continuous_snd
      exact (continuous_const.sub (continuous_const.mul ht)).add ((continuous_const.mul ht).mul hfa)
    · refine continuous_quot_mk.comp (continuous_inl.comp
        ((continuous_fst.comp continuous_fst).prodMk (continuous_clamp01.comp ?_)))
      have ht : Continuous (fun p : (A0 × unitInterval) × unitInterval => p.2.1) :=
        continuous_subtype_val.comp continuous_snd
      have hs : Continuous (fun p : (A0 × unitInterval) × unitInterval => p.1.2.1) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
      exact (continuous_const.sub (continuous_const.mul ht)).add
        (((continuous_const.mul ht).sub continuous_const).mul hs)
    · exact continuous_subtype_val.comp continuous_snd
    · exact continuous_const
    · intro p hp
      apply Quotient.sound
      have h1 : clamp01 ((2 - 2 * p.2.1) + (2 * p.2.1 - 1) * p.1.2.1) = 1 :=
        clamp01_of_eq (by change _ = (1 : ℝ); rw [hp]; ring)
      have hb : clamp01 ((1 - 2 * p.2.1) + 2 * p.2.1 * (f0 p.1.1).1) = f0 p.1.1 :=
        clamp01_of_eq (by rw [hp]; ring)
      change cylTag f0 (.inr _) = cylTag f0 (.inl _)
      simp only [cylTag, h1, ↓reduceDIte, hb]
  · apply ContinuousMap.continuous_of_continuous_uncurry
    show Continuous (fun p : B0 × unitInterval =>
      if p.2.1 ≤ (1 / 2 : ℝ) then
        Quotient.mk (cylSetoid f0) (.inr (clamp01 ((1 - 2 * p.2.1) + 2 * p.2.1 * p.1.1)))
      else
        Quotient.mk (cylSetoid f0) (.inr p.1))
    apply Continuous.if_le
    · refine continuous_quot_mk.comp (continuous_inr.comp (continuous_clamp01.comp ?_))
      have hb : Continuous (fun p : B0 × unitInterval => p.1.1) :=
        continuous_subtype_val.comp continuous_fst
      have ht : Continuous (fun p : B0 × unitInterval => p.2.1) :=
        continuous_subtype_val.comp continuous_snd
      exact (continuous_const.sub (continuous_const.mul ht)).add ((continuous_const.mul ht).mul hb)
    · exact continuous_quot_mk.comp (continuous_inr.comp continuous_fst)
    · exact continuous_subtype_val.comp continuous_snd
    · exact continuous_const
    · intro p hp
      have hb : clamp01 ((1 - 2 * p.2.1) + 2 * p.2.1 * p.1.1) = p.1 :=
        clamp01_of_eq (by rw [hp]; ring)
      simp [hb]

lemma contractPath_zero (n : MappingCyl f0) :
    contractPath n 0 = Quotient.mk (cylSetoid f0) (.inr 1) := by
  induction n using Quotient.inductionOn with
  | h u =>
    cases u with
    | inl p =>
      rcases p with ⟨a, s⟩
      change (if (0 : ℝ) ≤ 1 / 2 then _ else _) = _
      rw [if_pos (by norm_num)]
      congr 2
      exact clamp01_of_eq (by norm_num)
    | inr b =>
      change (if (0 : ℝ) ≤ 1 / 2 then _ else _) = _
      rw [if_pos (by norm_num)]
      congr 2
      exact clamp01_of_eq (by norm_num)

lemma contractPath_one (n : MappingCyl f0) : contractPath n 1 = n := by
  induction n using Quotient.inductionOn with
  | h u =>
    cases u with
    | inl p =>
      rcases p with ⟨a, s⟩
      change (if (1 : ℝ) ≤ 1 / 2 then _ else _) = Quotient.mk (cylSetoid f0) (.inl (a, s))
      rw [if_neg (by norm_num)]
      congr 2
      exact Prod.ext rfl (clamp01_of_eq (by norm_num))
    | inr b =>
      change (if (1 : ℝ) ≤ 1 / 2 then _ else _) = Quotient.mk (cylSetoid f0) (.inr b)
      rw [if_neg (by norm_num)]

noncomputable def prQ : C(MappingCyl g0, ℚ) where
  toFun := Quotient.lift
    (Sum.elim (fun p : X0 × unitInterval => p.1.2) (fun q : Y0 => q.2))
    (fun u₁ u₂ hu => by
      change cylTag g0 u₁ = cylTag g0 u₂ at hu
      cases u₁ with
      | inl p₁ =>
        rcases p₁ with ⟨⟨a₁, y₁⟩, s₁⟩
        cases u₂ with
        | inl p₂ =>
          rcases p₂ with ⟨⟨a₂, y₂⟩, s₂⟩
          by_cases hs₁ : s₁ = 1 <;> by_cases hs₂ : s₂ = 1
          · simp only [cylTag, hs₁, ↓reduceDIte, hs₂] at hu
            injection hu with hy
            simpa [g0] using congrArg Prod.snd hy
          · simp only [cylTag, hs₁, ↓reduceDIte, hs₂] at hu; cases hu
          · simp only [cylTag, hs₁, ↓reduceDIte, hs₂] at hu; cases hu
          · simp only [cylTag, hs₁, ↓reduceDIte, hs₂] at hu
            injection hu with hpair
            exact congrArg (fun p : X0 × {t : unitInterval // t ≠ 1} => p.1.2) hpair
        | inr q₂ =>
          rcases q₂ with ⟨b₂, y₂⟩
          by_cases hs₁ : s₁ = 1
          · simp only [cylTag, hs₁, ↓reduceDIte] at hu
            injection hu with hy
            simpa [g0] using congrArg Prod.snd hy
          · simp only [cylTag, hs₁, ↓reduceDIte] at hu; cases hu
      | inr q₁ =>
        rcases q₁ with ⟨b₁, y₁⟩
        cases u₂ with
        | inl p₂ =>
          rcases p₂ with ⟨⟨a₂, y₂⟩, s₂⟩
          by_cases hs₂ : s₂ = 1
          · simp only [cylTag, hs₂, ↓reduceDIte] at hu
            injection hu with hy
            simpa [g0] using congrArg Prod.snd hy
          · simp only [cylTag, hs₂, ↓reduceDIte] at hu; cases hu
        | inr q₂ =>
          rcases q₂ with ⟨b₂, y₂⟩
          simp only [cylTag] at hu
          injection hu with hy
          exact congrArg Prod.snd hy)
  continuous_toFun :=
    Continuous.quotient_lift ((continuous_snd.comp continuous_fst).sumElim continuous_snd) _

lemma continuous_unitInterval_to_rat_const (γ : C(unitInterval, ℚ)) (t : unitInterval) :
    γ t = γ 0 := by
  by_contra hne
  have hcast : Continuous (fun y : ℚ => (y : ℝ)) := by
    rw [Metric.continuous_iff]
    intro y ε hε
    refine ⟨ε, hε, fun x hx => ?_⟩
    simpa [Real.dist_eq, Rat.dist_eq] using hx
  let φ : unitInterval → ℝ := fun s => (γ s : ℝ)
  have hφ : Continuous φ := hcast.comp γ.continuous
  have hne_real : φ 0 ≠ φ t := fun h => hne (Rat.cast_injective h.symm)
  have h01 : (0 : unitInterval) ∈ Set.Icc (0 : unitInterval) 1 := ⟨le_rfl, zero_le_one⟩
  have ht1 : t ∈ Set.Icc (0 : unitInterval) 1 := ⟨t.2.1, t.2.2⟩
  rcases lt_or_gt_of_ne hne_real with hlt | hlt
  · obtain ⟨r, hirr, h0r, hrt⟩ := exists_irrational_btwn hlt
    have hpre : IsPreconnected (φ '' Set.univ) :=
      isPreconnected_univ.image φ hφ.continuousOn
    have hmem : r ∈ φ '' Set.univ := by
      have hsub := hpre.Icc_subset ⟨0, trivial, rfl⟩ ⟨t, trivial, rfl⟩
      exact hsub ⟨h0r.le, hrt.le⟩
    obtain ⟨s, _, hs⟩ := hmem
    exact hirr.ne_rat (γ s) hs.symm
  · obtain ⟨r, hirr, htr, hr0⟩ := exists_irrational_btwn hlt
    have hpre : IsPreconnected (φ '' Set.univ) :=
      isPreconnected_univ.image φ hφ.continuousOn
    have hmem : r ∈ φ '' Set.univ := by
      have hsub := hpre.Icc_subset ⟨t, trivial, rfl⟩ ⟨0, trivial, rfl⟩
      exact hsub ⟨htr.le, hr0.le⟩
    obtain ⟨s, _, hs⟩ := hmem
    exact hirr.ne_rat (γ s) hs.symm

lemma sqrt2_div_ne_rat (m : ℕ) (hm : m ≠ 0) (y : ℚ) :
    (y : ℝ) ≠ Real.sqrt 2 / (m : ℝ) := by
  intro h
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have heq : Real.sqrt 2 = ((m : ℚ) * y : ℚ) := by
    push_cast
    rw [h]
    field_simp [hm0]
  exact irrational_sqrt_two.ne_rat ((m : ℚ) * y) heq

lemma exists_nat_interval_cover (a : A0) (ha : a.1 ≤ 1 / 2) :
    ∃ m : ℕ, 1 ≤ m ∧ (1 : ℝ) / ((m : ℝ) + 2) < a.1 ∧ a.1 < (1 : ℝ) / (m : ℝ) := by
  have ha_pos : 0 < a.1 := a.2.1
  have hinv_ge : (2 : ℝ) ≤ 1 / a.1 := by
    rw [le_div_iff₀ ha_pos]
    linarith
  let c : ℕ := Nat.ceil (1 / a.1)
  have hc_ge_real : (2 : ℝ) ≤ (c : ℝ) := le_trans hinv_ge (Nat.le_ceil _)
  have hc_ge : 2 ≤ c := by exact_mod_cast hc_ge_real
  refine ⟨c - 1, by omega, ?_, ?_⟩
  · have hcm : ((c - 1 : ℕ) : ℝ) + 2 = (c : ℝ) + 1 := by
      have : (c - 1 : ℕ) + 2 = c + 1 := by omega
      exact_mod_cast this
    rw [hcm]
    have hceil : 1 / a.1 ≤ (c : ℝ) := Nat.le_ceil _
    have hlt : 1 / a.1 < (c : ℝ) + 1 := lt_of_le_of_lt hceil (lt_add_one _)
    have hpos_c1 : (0 : ℝ) < (c : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hpos_c1]
    calc (1 : ℝ) = a.1 * (1 / a.1) := by field_simp [ha_pos.ne']
      _ < a.1 * ((c : ℝ) + 1) := mul_lt_mul_of_pos_left hlt ha_pos
  · have hcm : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hlt_inv : (c : ℝ) - 1 < 1 / a.1 := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / a.1 by positivity)
      linarith
    have hm_pos : (0 : ℝ) < ((c - 1 : ℕ) : ℝ) := by
      have : (0 : ℕ) < c - 1 := by omega
      exact_mod_cast this
    rw [lt_div_iff₀ hm_pos, hcm]
    calc a.1 * ((c : ℝ) - 1) < a.1 * (1 / a.1) := mul_lt_mul_of_pos_left hlt_inv ha_pos
      _ = 1 := by field_simp [ha_pos.ne']

lemma exists_nat_interval_unique (m k : ℕ) (hm3 : 3 ≤ m) (hk1 : 1 ≤ k)
    (h1 : (1 : ℝ) / ((k : ℝ) + 2) < (1 : ℝ) / ((m : ℝ) + 1))
    (h2 : (1 : ℝ) / ((m : ℝ) + 1) < (1 : ℝ) / (k : ℝ)) : k = m := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk2pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [div_lt_div_iff₀ hk2pos hm1pos, one_mul, one_mul] at h1
  rw [div_lt_div_iff₀ hm1pos hkpos, one_mul, one_mul] at h2
  have h1' : m + 1 < k + 2 := by exact_mod_cast h1
  have h2' : k < m + 1 := by exact_mod_cast h2
  omega

lemma disproof_core (hfibr : IsHurewiczFibration (inducedCylMap f0 g0 q0 p0 comm0)) : False := by
  let Z : Type := MappingCyl f0 × ℚ
  let h₀ : C(Z, MappingCyl g0) :=
    ⟨fun z => Quotient.mk (cylSetoid g0) (.inr (1, z.2)),
      continuous_quot_mk.comp (continuous_inr.comp (continuous_const.prodMk continuous_snd))⟩
  let H : C(Z × unitInterval, MappingCyl f0) :=
    ⟨fun p => contractPath p.1.1 p.2,
      continuous_eval.comp ((continuous_contractPath.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)⟩
  have hmatch : ∀ z : Z, inducedCylMap f0 g0 q0 p0 comm0 (h₀ z) = H (z, 0) := by
    intro z
    change Quotient.mk (cylSetoid f0) (.inr 1) = contractPath z.1 0
    exact (contractPath_zero z.1).symm
  obtain ⟨Htilde, hH0, hHproj⟩ := hfibr Z h₀ H hmatch
  let Φinv : C(Z, MappingCyl g0) :=
    ⟨fun z => Htilde (z, 1), Htilde.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hΦ_m : ∀ z : Z, inducedCylMap f0 g0 q0 p0 comm0 (Φinv z) = z.1 := by
    intro z
    change inducedCylMap f0 g0 q0 p0 comm0 (Htilde (z, 1)) = z.1
    rw [hHproj z 1]
    exact contractPath_one z.1
  have hΦ_q : ∀ z : Z, prQ (Φinv z) = z.2 := by
    intro z
    let γ : C(unitInterval, ℚ) :=
      ⟨fun t => prQ (Htilde (z, t)), prQ.continuous.comp (Htilde.continuous.comp (continuous_const.prodMk continuous_id))⟩
    have hconst := continuous_unitInterval_to_rat_const γ 1
    change prQ (Htilde (z, 1)) = prQ (Htilde (z, 0)) at hconst
    change prQ (Htilde (z, 1)) = z.2
    rw [hconst, hH0 z]
    rfl
  let W_raw_A : Set (X0 × unitInterval) :=
    {p | (1 / 3 : ℝ) < p.1.1.1 ∧ (1 / 2 : ℝ) < p.2.1} ∪
      ⋃ m : ℕ, ⋃ (_ : 1 ≤ m),
        {p | (1 : ℝ) / ((m : ℝ) + 2) < p.1.1.1 ∧ p.1.1.1 < (1 : ℝ) / (m : ℝ) ∧
          1 - min (1 / 2 : ℝ) |((p.1.2 : ℝ) - Real.sqrt 2 / (m : ℝ))| < p.2.1}
  have hcastQ : Continuous (fun y : ℚ => (y : ℝ)) := by
    rw [Metric.continuous_iff]
    intro y ε hε
    refine ⟨ε, hε, fun x hx => ?_⟩
    simpa [Real.dist_eq, Rat.dist_eq] using hx
  have hopen_A : IsOpen W_raw_A := by
    apply IsOpen.union
    · exact (isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).inter
        (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
    · refine isOpen_iUnion fun m => isOpen_iUnion fun _ => ?_
      have ha_cont : Continuous (fun p : X0 × unitInterval => p.1.1.1) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
      have hy_cont : Continuous (fun p : X0 × unitInterval => (p.1.2 : ℝ)) :=
        hcastQ.comp (continuous_snd.comp continuous_fst)
      have hs_cont : Continuous (fun p : X0 × unitInterval => p.2.1) :=
        continuous_subtype_val.comp continuous_snd
      refine (isOpen_lt continuous_const ha_cont).inter ((isOpen_lt ha_cont continuous_const).inter ?_)
      have hdiff_cont : Continuous (fun p : X0 × unitInterval =>
          1 - min (1 / 2 : ℝ) |(p.1.2 : ℝ) - Real.sqrt 2 / (m : ℝ)|) :=
        continuous_const.sub ((continuous_const).min ((hy_cont.sub continuous_const).abs))
      exact isOpen_lt hdiff_cont hs_cont
  have hone_in_A : ∀ (a : A0) (y : ℚ), ((a, y), (1 : unitInterval)) ∈ W_raw_A := by
    intro a y
    by_cases ha : (1 / 2 : ℝ) < a.1
    · left
      exact ⟨by linarith, by norm_num⟩
    · right
      have ha_le : a.1 ≤ 1 / 2 := le_of_not_gt ha
      obtain ⟨m, hm1, hm_lo, hm_hi⟩ := exists_nat_interval_cover a ha_le
      refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm1, hm_lo, hm_hi, ?_⟩⟩
      have hne : |(y : ℝ) - Real.sqrt 2 / (m : ℝ)| ≠ 0 := by
        rw [abs_ne_zero, sub_ne_zero]
        exact (sqrt2_div_ne_rat m (by omega) y)
      have hpos : 0 < min (1 / 2 : ℝ) |(y : ℝ) - Real.sqrt 2 / (m : ℝ)| :=
        lt_min (by norm_num) (lt_of_le_of_ne (abs_nonneg _) hne.symm)
      change 1 - min (1 / 2 : ℝ) |(y : ℝ) - Real.sqrt 2 / (m : ℝ)| < 1
      linarith
  let W_raw : Set ((X0 × unitInterval) ⊕ Y0) :=
    {u | match u with | .inl p => p ∈ W_raw_A | .inr _ => True}
  have hopen_raw : IsOpen W_raw := isOpen_sum_iff.mpr ⟨hopen_A, isOpen_univ⟩
  have hsat : ∀ u₁ u₂, cylSetoid g0 u₁ u₂ → (u₁ ∈ W_raw ↔ u₂ ∈ W_raw) := by
    intro u₁ u₂ hu
    change cylTag g0 u₁ = cylTag g0 u₂ at hu
    cases u₁ with
    | inl p₁ =>
      rcases p₁ with ⟨⟨a₁, y₁⟩, s₁⟩
      cases u₂ with
      | inl p₂ =>
        rcases p₂ with ⟨⟨a₂, y₂⟩, s₂⟩
        by_cases hs₁ : s₁ = 1 <;> by_cases hs₂ : s₂ = 1
        · simp [W_raw, hs₁, hs₂, hone_in_A]
        · simp only [cylTag, hs₁, ↓reduceDIte, hs₂] at hu; cases hu
        · simp only [cylTag, hs₁, ↓reduceDIte, hs₂] at hu; cases hu
        · simp only [cylTag, hs₁, ↓reduceDIte, hs₂] at hu
          injection hu with hpair
          have h1 : (a₁, y₁) = (a₂, y₂) := congrArg Prod.fst hpair
          have h2 : s₁ = s₂ := congrArg Subtype.val (congrArg Prod.snd hpair)
          rw [h1, h2]
      | inr q₂ =>
        by_cases hs₁ : s₁ = 1
        · simp [W_raw, hs₁, hone_in_A]
        · simp only [cylTag, hs₁, ↓reduceDIte] at hu; cases hu
    | inr q₁ =>
      cases u₂ with
      | inl p₂ =>
        rcases p₂ with ⟨⟨a₂, y₂⟩, s₂⟩
        by_cases hs₂ : s₂ = 1
        · simp [W_raw, hs₂, hone_in_A]
        · simp only [cylTag, hs₂, ↓reduceDIte] at hu; cases hu
      | inr q₂ => simp [W_raw]
  let W_cyl : Set (MappingCyl g0) := Quotient.mk (cylSetoid g0) '' W_raw
  have hpre_W : Quotient.mk (cylSetoid g0) ⁻¹' W_cyl = W_raw := by
    ext u
    constructor
    · rintro ⟨u', hu', heq⟩
      exact (hsat u u' (Quotient.exact heq.symm)).mpr hu'
    · intro hu
      exact ⟨u, hu, rfl⟩
  have hopen_cyl : IsOpen W_cyl := by
    change IsOpen (Quotient.mk (cylSetoid g0) ⁻¹' W_cyl)
    rw [hpre_W]
    exact hopen_raw
  have hopen_pre : IsOpen (Φinv ⁻¹' W_cyl) := hopen_cyl.preimage Φinv.continuous
  have h00_mem : (Quotient.mk (cylSetoid f0) (.inr 0), (0 : ℚ)) ∈ Φinv ⁻¹' W_cyl := by
    change Φinv (Quotient.mk (cylSetoid f0) (.inr 0), 0) ∈ W_cyl
    have hm0 := hΦ_m (Quotient.mk (cylSetoid f0) (.inr 0), 0)
    obtain ⟨u, hu⟩ := Quotient.exists_rep (Φinv (Quotient.mk (cylSetoid f0) (.inr 0), 0))
    rw [← hu] at hm0 ⊢
    refine ⟨u, ?_, rfl⟩
    cases u with
    | inl p =>
      rcases p with ⟨⟨a', y'⟩, s'⟩
      change inducedCylMap f0 g0 q0 p0 comm0 (Quotient.mk (cylSetoid g0) (.inl ((a', y'), s'))) =
        Quotient.mk (cylSetoid f0) (.inr 0) at hm0
      have htag := Quotient.exact hm0
      change cylTag f0 (.inl (a', s')) = cylTag f0 (.inr 0) at htag
      by_cases hs' : s' = 1
      · simp [W_raw, hs', hone_in_A]
      · simp only [cylTag, hs', ↓reduceDIte] at htag
        cases htag
    | inr _ => simp [W_raw]
  obtain ⟨U, V, hU_open, hV_open, h0U, h0V, hUV⟩ := isOpen_prod_iff.mp hopen_pre _ _ h00_mem
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
  let preU_B : Set B0 := (fun b : B0 => Quotient.mk (cylSetoid f0) (.inr b)) ⁻¹' U
  have hopen_preU_B : IsOpen preU_B :=
    hU_open.preimage (continuous_quot_mk.comp continuous_inr)
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.isOpen_iff.mp hopen_preU_B 0 h0U
  obtain ⟨m_nat, hm_gt⟩ := exists_nat_gt (max (3 : ℝ) (max (1 / η) (2 * Real.sqrt 2 / δ)))
  have hm3 : 3 ≤ m_nat := by
    have hlt : (3 : ℝ) < m_nat := lt_of_le_of_lt (le_max_left _ _) hm_gt
    exact_mod_cast hlt.le
  have hm_eta : (1 : ℝ) / ((m_nat : ℝ) + 1) < η := by
    have hlt : 1 / η < m_nat := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hm_gt
    have hlt1 : 1 / η < (m_nat : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hη_pos).mp hlt1
    linarith
  have hm_delta : Real.sqrt 2 / (m_nat : ℝ) < δ / 2 := by
    have hlt : 2 * Real.sqrt 2 / δ < m_nat :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hm_gt
    have hmpos : (0 : ℝ) < m_nat := by positivity
    rw [div_lt_div_iff₀ hmpos (by norm_num)]
    have := (div_lt_iff₀ hδ_pos).mp hlt
    linarith
  let am : A0 := ⟨1 / ((m_nat : ℝ) + 1), by positivity, by
    rw [div_lt_one (by positivity)]
    have : (3 : ℝ) ≤ m_nat := by exact_mod_cast hm3
    linarith⟩
  have hbm_in_U : Quotient.mk (cylSetoid f0) (.inr (f0 am)) ∈ U := by
    apply hη_ball
    change dist (f0 am) 0 < η
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(1 / ((m_nat : ℝ) + 1)) - 0| < η
    rw [sub_zero, abs_of_pos (by positivity)]
    exact hm_eta
  have ham1_in_U : Quotient.mk (cylSetoid f0) (.inl (am, (1 : unitInterval))) ∈ U := by
    have heq : Quotient.mk (cylSetoid f0) (.inl (am, (1 : unitInterval))) =
        Quotient.mk (cylSetoid f0) (.inr (f0 am)) := by
      apply Quotient.sound
      change cylTag f0 (.inl (am, 1)) = cylTag f0 (.inr (f0 am))
      simp [cylTag]
    rwa [heq]
  let preU_I : Set unitInterval := (fun s : unitInterval => Quotient.mk (cylSetoid f0) (.inl (am, s))) ⁻¹' U
  have hopen_preU_I : IsOpen preU_I :=
    hU_open.preimage (continuous_quot_mk.comp (continuous_inl.comp (continuous_const.prodMk continuous_id)))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hopen_preU_I 1 ham1_in_U
  let s₀_val : ℝ := 1 - min (1 / 2 : ℝ) (r / 2)
  let s₀ : unitInterval := ⟨s₀_val, by
    have : min (1 / 2 : ℝ) (r / 2) ≤ 1 / 2 := min_le_left _ _
    linarith, by
    have : 0 < min (1 / 2 : ℝ) (r / 2) := lt_min (by norm_num) (by positivity)
    linarith⟩
  have hs₀_lt : s₀.1 < 1 := by
    have : 0 < min (1 / 2 : ℝ) (r / 2) := lt_min (by norm_num) (by positivity)
    change 1 - min (1 / 2 : ℝ) (r / 2) < 1
    linarith
  have hs₀_ne : s₀ ≠ 1 := fun h => hs₀_lt.ne (congrArg Subtype.val h)
  have hs₀_in_U : Quotient.mk (cylSetoid f0) (.inl (am, s₀)) ∈ U := by
    apply hr_ball
    change dist s₀ 1 < r
    rw [Subtype.dist_eq, Real.dist_eq]
    have hlt : min (1 / 2 : ℝ) (r / 2) < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    change |1 - min (1 / 2 : ℝ) (r / 2) - 1| < r
    have hpos : 0 < min (1 / 2 : ℝ) (r / 2) := lt_min (by norm_num) (by positivity)
    rw [show 1 - min (1 / 2 : ℝ) (r / 2) - 1 = -min (1 / 2 : ℝ) (r / 2) by ring, abs_neg, abs_of_pos hpos]
    exact hlt
  let eps : ℝ := min (δ / 2) ((1 - s₀.1) / 2)
  have heps_pos : 0 < eps := lt_min (by positivity) (by linarith)
  obtain ⟨y, hy_lo, hy_hi⟩ := exists_rat_btwn (show Real.sqrt 2 / (m_nat : ℝ) < Real.sqrt 2 / (m_nat : ℝ) + eps by linarith)
  have hy_in_V : y ∈ V := by
    apply hδ_ball
    change dist y 0 < δ
    rw [Rat.dist_eq]
    have hy_pos : 0 < (y : ℝ) := lt_trans (by positivity) hy_lo
    have hdelta_bound : (y : ℝ) < δ := by
      have : eps ≤ δ / 2 := min_le_left _ _
      linarith
    have habs : |((y - 0 : ℚ) : ℝ)| < δ := by
      push_cast
      rw [sub_zero, abs_of_pos hy_pos]
      exact hdelta_bound
    exact_mod_cast habs
  have hmem_W : Φinv (Quotient.mk (cylSetoid f0) (.inl (am, s₀)), y) ∈ W_cyl :=
    hUV ⟨hs₀_in_U, hy_in_V⟩
  have hm_eq := hΦ_m (Quotient.mk (cylSetoid f0) (.inl (am, s₀)), y)
  have hq_eq := hΦ_q (Quotient.mk (cylSetoid f0) (.inl (am, s₀)), y)
  obtain ⟨u, hu⟩ := Quotient.exists_rep (Φinv (Quotient.mk (cylSetoid f0) (.inl (am, s₀)), y))
  rw [← hu] at hm_eq hq_eq hmem_W
  have hu_raw : u ∈ W_raw := by
    rw [← hpre_W]
    exact hmem_W
  cases u with
  | inr q' =>
    change inducedCylMap f0 g0 q0 p0 comm0 (Quotient.mk (cylSetoid g0) (.inr q')) =
      Quotient.mk (cylSetoid f0) (.inl (am, s₀)) at hm_eq
    have htag := Quotient.exact hm_eq
    change cylTag f0 (.inr q'.1) = cylTag f0 (.inl (am, s₀)) at htag
    simp only [cylTag, hs₀_ne, ↓reduceDIte] at htag
    cases htag
  | inl p' =>
    rcases p' with ⟨⟨a', y'⟩, s'⟩
    change inducedCylMap f0 g0 q0 p0 comm0 (Quotient.mk (cylSetoid g0) (.inl ((a', y'), s'))) =
      Quotient.mk (cylSetoid f0) (.inl (am, s₀)) at hm_eq
    have htag := Quotient.exact hm_eq
    change cylTag f0 (.inl (a', s')) = cylTag f0 (.inl (am, s₀)) at htag
    by_cases hs' : s' = 1
    · simp only [cylTag, hs', ↓reduceDIte, hs₀_ne] at htag
      cases htag
    · simp only [cylTag, hs', ↓reduceDIte, hs₀_ne] at htag
      injection htag with hpair
      have ha_eq : a' = am := congrArg Prod.fst hpair
      have hs_eq : s' = s₀ := congrArg Subtype.val (congrArg Prod.snd hpair)
      have hy_eq : y' = y := hq_eq
      have hA_mem : ((am, y), s₀) ∈ W_raw_A := by
        simpa [W_raw, ha_eq, hy_eq, hs_eq] using hu_raw
      rcases hA_mem with ⟨h13, _⟩ | hU
      · have hm4 : (1 : ℝ) / ((m_nat : ℝ) + 1) ≤ 1 / 4 := by
          have : (4 : ℝ) ≤ (m_nat : ℝ) + 1 := by
            have : (3 : ℝ) ≤ m_nat := by exact_mod_cast hm3
            linarith
          exact one_div_le_one_div_of_le (by norm_num) this
        have : (1 / 3 : ℝ) < (1 / 4 : ℝ) := lt_of_lt_of_le h13 hm4
        norm_num at this
      · obtain ⟨k, hk1, hk_lo, hk_hi, hk_s⟩ := Set.mem_iUnion₂.mp hU
        have hkm : k = m_nat := exists_nat_interval_unique m_nat k hm3 hk1 hk_lo hk_hi
        subst hkm
        have hdist_lt : |(y : ℝ) - Real.sqrt 2 / (k : ℝ)| < (1 - s₀.1) / 2 := by
          rw [abs_of_pos (sub_pos.mpr hy_lo)]
          have : eps ≤ (1 - s₀.1) / 2 := min_le_right _ _
          linarith
        have hmin_le : min (1 / 2 : ℝ) |(y : ℝ) - Real.sqrt 2 / (k : ℝ)| ≤ |(y : ℝ) - Real.sqrt 2 / (k : ℝ)| :=
          min_le_right _ _
        linarith

end OMA.Mo39615

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_39615.main) := by
  intro hmain
  exact OMA.Mo39615.disproof_core
    (hmain OMA.Mo39615.A0 OMA.Mo39615.B0 OMA.Mo39615.X0 OMA.Mo39615.Y0
      OMA.Mo39615.f0 OMA.Mo39615.g0 OMA.Mo39615.q0 OMA.Mo39615.p0
      OMA.Mo39615.isPullback0
      (OMA.Mo39615.fst_isHurewiczFibration OMA.Mo39615.A0 ℚ)
      (OMA.Mo39615.fst_isHurewiczFibration OMA.Mo39615.B0 ℚ))
