import OMAStatements.S_arxiv_1802_02059
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Finite exterior conditioning for the Schonmann projection

Only probabilities of finite spin patterns enter the two sensitivity tests.
The first concerns increases in the conditional probability of a plus spin
when additional exterior spins are specified. The second concerns decreases.
Both allow the additional sites and their values to depend on the pattern.

A single spin flip gives uniform finite energy and full support. To pass
from finite observations to a measurable kernel we take a limsup along a
cofinal sequence. At each good exterior this is a limit, with continuity
even against nearby exteriors where convergence is unknown. The defining
integral is first checked on cylinders and then on the generated sigma algebra.
-/

namespace OMA.R_arxiv_1802_02059_R1

open OMA.S_arxiv_1802_02059 MeasureTheory Filter
open scoped Topology ENNReal

/-- Upward sensitivity to further conditioning vanishes in probability. -/
def H1 : Prop :=
  ∀ (β : ℝ), Real.log (1 + Real.sqrt 2) / 2 < β →
    ∀ (ν : Measure LineConfiguration) [IsProbabilityMeasure ν],
      (∀ (A : Finset ℤ) (η : LineConfiguration),
        Tendsto (fun n => boxCylinderProbability β n A η) atTop
          (𝓝 (ν.real (lineCylinder A η)))) →
      let p := fun (A : Finset {i : ℤ // i ≠ 0}) (η : ExteriorConfiguration) =>
        let C := {σ : LineConfiguration | A.restrict (exterior σ) = A.restrict η}
        ν.real (C ∩ {σ | σ 0 = true}) / ν.real C
      ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
        ∀ᶠ A in (atTop : Filter (Finset {i : ℤ // i ≠ 0})),
          ν {σ | ∃ B, A ⊆ B ∧ ∃ η : ExteriorConfiguration,
            A.restrict η = A.restrict (exterior σ) ∧
            p A (exterior σ) + ε < p B η} < δ

/-- Downward sensitivity to further conditioning vanishes in probability. -/
def H2 : Prop :=
  ∀ (β : ℝ), Real.log (1 + Real.sqrt 2) / 2 < β →
    ∀ (ν : Measure LineConfiguration) [IsProbabilityMeasure ν],
      (∀ (A : Finset ℤ) (η : LineConfiguration),
        Tendsto (fun n => boxCylinderProbability β n A η) atTop
          (𝓝 (ν.real (lineCylinder A η)))) →
      let p := fun (A : Finset {i : ℤ // i ≠ 0}) (η : ExteriorConfiguration) =>
        let C := {σ : LineConfiguration | A.restrict (exterior σ) = A.restrict η}
        ν.real (C ∩ {σ | σ 0 = true}) / ν.real C
      ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
        ∀ᶠ A in (atTop : Filter (Finset {i : ℤ // i ≠ 0})),
          ν {σ | ∃ B, A ⊆ B ∧ ∃ η : ExteriorConfiguration,
            A.restrict η = A.restrict (exterior σ) ∧
            p B η + ε < p A (exterior σ)} < δ

/-- A spin has two incident bonds in each coordinate direction. -/
lemma weight_compare {n : ℕ} (β : ℝ) (hβ : 0 ≤ β) (σ τ : BoxConfiguration n)
    (i : ↥(box n)) (h : ∀ j, j ≠ i → σ j = τ j) :
    boltzmannWeight β σ ≤ Real.exp (8 * β) * boltzmannWeight β τ := by
  classical
  let F (ρ : BoxConfiguration n) (x e : Site) :=
    if x ∈ box n ∨ x + e ∈ box n then
      spinValue (withPlusBoundary ρ x) * spinValue (withPlusBoundary ρ (x + e))
    else (0 : ℝ)
  have heq (x : Site) (hx : x ≠ i.val) : withPlusBoundary σ x = withPlusBoundary τ x := by
    unfold withPlusBoundary
    split
    · exact h _ (fun he => hx (congrArg Subtype.val he))
    · rfl
  have hb (ρ : BoxConfiguration n) (x e : Site) : -1 ≤ F ρ x e ∧ F ρ x e ≤ 1 := by
    unfold F spinValue
    split_ifs <;> norm_num
  have hstep (e : Site) :
      ∑ x ∈ box (n+1), F σ x e ≤ (∑ x ∈ box (n+1), F τ x e) + 4 := by
    calc
      _ ≤ ∑ x ∈ box (n+1), (F τ x e +
          (if x = i.val then (2 : ℝ) else 0) + (if x = i.val - e then (2 : ℝ) else 0)) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : x = i.val
        · rw [if_pos hx]
          split <;> linarith [(hb σ x e).2, (hb τ x e).1]
        rw [if_neg hx]
        by_cases hy : x = i.val - e
        · rw [if_pos hy]
          linarith [(hb σ x e).2, (hb τ x e).1]
        rw [if_neg hy, add_zero, add_zero]
        unfold F
        rw [heq x hx, heq (x + e) (fun he => hy (eq_sub_of_add_eq he))]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.sum_ite_eq']
        split_ifs <;> linarith
  have hsum : (∑ x ∈ box (n+1), ∑ e ∈ positiveSteps, F σ x e) ≤
      (∑ x ∈ box (n+1), ∑ e ∈ positiveSteps, F τ x e) + 8 := by
    rw [Finset.sum_comm, Finset.sum_comm (s := box (n+1))]
    have hcard : positiveSteps.card = 2 := by decide
    have hh := Finset.sum_le_sum (s := positiveSteps) (fun e _ => hstep e)
    rw [Finset.sum_add_distrib, Finset.sum_const, hcard] at hh
    norm_num at hh
    exact hh
  unfold boltzmannWeight
  rw [← Real.exp_add, Real.exp_le_exp]
  change β * (∑ x ∈ box (n+1), ∑ e ∈ positiveSteps, F σ x e) ≤
    8 * β + β * (∑ x ∈ box (n+1), ∑ e ∈ positiveSteps, F τ x e)
  linarith only [mul_le_mul_of_nonneg_left hsum hβ]

lemma box_compare {n : ℕ} (β : ℝ) (hβ : 0 ≤ β) (A : Finset ℤ)
    (η : LineConfiguration) (j : ℤ) (hj : (j, 0) ∈ box n) :
    boxCylinderProbability β n A η ≤ Real.exp (8 * β) *
      boxCylinderProbability β n A (Function.update η j (!η j)) := by
  classical
  let i : ↥(box n) := ⟨(j, 0), hj⟩
  let f (σ : BoxConfiguration n) := Function.update σ i (!(σ i))
  have hf : Function.Involutive f := by
    intro σ
    simp [f]
  let e := hf.toPerm f
  have hoff (σ : BoxConfiguration n) (k : ℤ) (hk : k ≠ j) :
      withPlusBoundary (e σ) (k, 0) = withPlusBoundary σ (k, 0) := by
    unfold withPlusBoundary
    split
    · rename_i h
      have hne : (⟨(k, 0), h⟩ : ↥(box n)) ≠ i := by
        intro he
        exact hk (congrArg (fun z : ↥(box n) => z.val.1) he)
      exact Function.update_of_ne hne _ _
    · rfl
  have hline (σ : BoxConfiguration n)
      (hs : (fun k => withPlusBoundary σ (k, 0)) ∈ lineCylinder A η) :
      (fun k => withPlusBoundary (e σ) (k, 0)) ∈ lineCylinder A (Function.update η j (!η j)) := by
    intro k hk
    by_cases h : k = j
    · subst k
      have hj' : σ i = η j := by simpa [withPlusBoundary, hj, i] using hs j hk
      simp only [withPlusBoundary, dif_pos hj, Function.update_self]
      change f σ i = _
      simp [f, hj']
    · rw [Function.update_of_ne h]
      exact (hoff σ k h).trans (hs k hk)
  unfold boxCylinderProbability
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg fun σ _ => (Real.exp_pos _).le)
  rw [← Equiv.sum_comp e (fun σ : BoxConfiguration n =>
    if (fun k => withPlusBoundary σ (k, 0)) ∈ lineCylinder A (Function.update η j (!η j))
      then boltzmannWeight β σ else 0), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro σ _
  split
  · rename_i hs
    rw [if_pos (hline σ hs)]
    exact weight_compare β hβ σ (e σ) i (fun k hk => (Function.update_of_ne hk _ _).symm)
  · split
    · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    · simp

lemma cyl_meas (A : Finset ℤ) (η : LineConfiguration) : MeasurableSet (lineCylinder A η) := by
  have he : lineCylinder A η = ⋂ j ∈ A, {σ : LineConfiguration | σ j = η j} := by
    ext σ
    simp [lineCylinder]
  rw [he]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (show Measurable (fun σ : LineConfiguration => σ j) from measurable_pi_apply j)
      (measurableSet_singleton (η j))

lemma compare_insert {β : ℝ} (hβ : 0 ≤ β) {ν : Measure LineConfiguration}
    [IsProbabilityMeasure ν] (hlim : ∀ (A : Finset ℤ) (η : LineConfiguration),
      Tendsto (fun n => boxCylinderProbability β n A η) atTop
        (𝓝 (ν.real (lineCylinder A η))))
    (A : Finset ℤ) (j : ℤ) (hj : j ∉ A) (η : LineConfiguration) :
    ν.real (lineCylinder A η) ≤
      (1 + Real.exp (8 * β)) * ν.real (lineCylinder (insert j A) η) := by
  classical
  let ρ := Function.update η j (!η j)
  have he : Function.update ρ j (!ρ j) = η := by simp [ρ]
  have hc : ν.real (lineCylinder (insert j A) ρ) ≤
      Real.exp (8 * β) * ν.real (lineCylinder (insert j A) η) := by
    apply le_of_tendsto_of_tendsto (hlim _ _) (tendsto_const_nhds.mul (hlim _ _))
    filter_upwards [eventually_ge_atTop j.natAbs] with n hn
    have hmem : (j, 0) ∈ box n := by simp [box]; omega
    simpa only [he] using box_compare β hβ (insert j A) ρ j hmem
  have heq : lineCylinder A η =
      lineCylinder (insert j A) η ∪ lineCylinder (insert j A) ρ := by
    ext σ
    have hoff (k : ℤ) (hk : k ∈ A) : ρ k = η k :=
      Function.update_of_ne (by rintro rfl; contradiction) _ _
    have ht : (∀ k ∈ A, σ k = ρ k) ↔ (∀ k ∈ A, σ k = η k) :=
      forall_congr' fun k => forall_congr' fun hk => by rw [hoff k hk]
    simp only [lineCylinder, Set.mem_ofPred_eq, Set.mem_union, Finset.forall_mem_insert, ht]
    have hρ : ρ j = !η j := Function.update_self _ _ _
    rw [hρ]
    cases σ j <;> cases η j <;> simp
  have hdis : Disjoint (lineCylinder (insert j A) η) (lineCylinder (insert j A) ρ) := by
    apply Set.disjoint_left.mpr
    intro σ hs ht
    have h := (hs j (Finset.mem_insert_self _ _)).symm.trans (ht j (Finset.mem_insert_self _ _))
    simp [ρ] at h
  rw [heq, measureReal_union hdis (cyl_meas _ _)]
  linarith

lemma cyl_pos {β : ℝ} (hβ : 0 ≤ β) {ν : Measure LineConfiguration}
    [IsProbabilityMeasure ν] (hlim : ∀ (A : Finset ℤ) (η : LineConfiguration),
      Tendsto (fun n => boxCylinderProbability β n A η) atTop
        (𝓝 (ν.real (lineCylinder A η))))
    (A : Finset ℤ) (η : LineConfiguration) : 0 < ν.real (lineCylinder A η) := by
  induction A using Finset.induction_on with
  | empty =>
    have he : lineCylinder ∅ η = Set.univ := by ext; simp [lineCylinder]
    simp [he, measureReal_def]
  | @insert j A hj ih =>
    exact pos_of_mul_pos_right (ih.trans_le (compare_insert hβ hlim A j hj η))
      (by positivity)

lemma measurable_exterior : Measurable exterior :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.val

lemma meas_origin : MeasurableSet {σ : LineConfiguration | σ 0 = true} :=
  (show Measurable (fun σ : LineConfiguration => σ 0) from measurable_pi_apply 0)
    (measurableSet_singleton true)

/-- Even on exceptional exterior configurations the finite ratios stay uniformly
inside the unit interval. -/
lemma ratio_bounds {β : ℝ} (hβ : 0 ≤ β) {ν : Measure LineConfiguration}
    [IsProbabilityMeasure ν] (hlim : ∀ (A : Finset ℤ) (η : LineConfiguration),
      Tendsto (fun n => boxCylinderProbability β n A η) atTop
        (𝓝 (ν.real (lineCylinder A η))))
    (p : Finset {i : ℤ // i ≠ 0} → ExteriorConfiguration → ℝ)
    (hp : ∀ A η, p A η =
      ν.real ({σ | A.restrict (exterior σ) = A.restrict η} ∩ {σ | σ 0 = true}) /
      ν.real {σ | A.restrict (exterior σ) = A.restrict η})
    (A : Finset {i : ℤ // i ≠ 0}) (η : ExteriorConfiguration) :
    0 < ν.real {σ | A.restrict (exterior σ) = A.restrict η} ∧
    1 / (1 + Real.exp (8 * β)) ≤ p A η ∧ p A η ≤ 1 - 1 / (1 + Real.exp (8 * β)) := by
  classical
  let C := {σ : LineConfiguration | A.restrict (exterior σ) = A.restrict η}
  let D (b : Bool) := C ∩ {σ | σ 0 = b}
  let S := A.image (fun i => i.val)
  let ξ (b : Bool) : LineConfiguration := fun j => if hj : j ≠ 0 then η ⟨j, hj⟩ else b
  have hn : (0 : ℤ) ∉ S := by
    intro hz
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp hz
    exact i.property he
  have hC (b) : lineCylinder S (ξ b) = C := by
    ext σ
    constructor
    · intro h
      funext i
      have hh := h i.val.val (Finset.mem_image_of_mem (fun j => j.val) i.property)
      change σ i.val.val = η i.val
      simpa [ξ, i.val.property] using hh
    · intro h j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      have hh : σ i.val = η i := congrFun (show A.restrict (exterior σ) = A.restrict η from h) ⟨i, hi⟩
      simpa [ξ, i.property] using hh
  have hD (b) : lineCylinder (insert 0 S) (ξ b) = D b := by
    unfold D
    rw [← hC b]
    ext σ
    simp [lineCylinder, ξ, and_comm]
  have hcomp (b) : ν.real C ≤ (1 + Real.exp (8 * β)) * ν.real (D b) := by
    simpa only [hC b, hD b] using compare_insert hβ hlim S 0 hn (ξ b)
  have hc : 0 < ν.real C := by rw [← hC true]; exact cyl_pos hβ hlim _ _
  have htotal : ν.real C = ν.real (D true) + ν.real (D false) := by
    have hu : D true ∪ D false = C := by
      ext σ
      simp only [D, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      cases σ 0 <;> simp
    have hd : Disjoint (D true) (D false) := by
      apply Set.disjoint_left.mpr
      intro σ hs ht
      exact (by decide : true ≠ false) ((show σ 0 = true from hs.2).symm.trans ht.2)
    rw [← measureReal_union hd (show MeasurableSet (D false) by rw [← hD]; exact cyl_meas _ _), hu]
  refine ⟨hc, ?_⟩
  rw [hp]
  change 1 / (1 + Real.exp (8 * β)) ≤ ν.real (D true) / ν.real C ∧
    ν.real (D true) / ν.real C ≤ 1 - 1 / (1 + Real.exp (8 * β))
  have hk : 0 < 1 + Real.exp (8 * β) := by positivity
  have he (b) : 1 / (1 + Real.exp (8 * β)) ≤ ν.real (D b) / ν.real C := by
    rw [div_le_div_iff₀ hk hc, one_mul, mul_comm (ν.real _)]
    exact hcomp b
  refine ⟨he true, ?_⟩
  have hsum : ν.real (D true) / ν.real C + ν.real (D false) / ν.real C = 1 := by
    rw [← add_div, ← htotal, div_self hc.ne']
  linarith [he false]

lemma finite_meas {ν : Measure LineConfiguration}
    (p : Finset {i : ℤ // i ≠ 0} → ExteriorConfiguration → ℝ)
    (hp : ∀ A η, p A η =
      ν.real ({σ | A.restrict (exterior σ) = A.restrict η} ∩ {σ | σ 0 = true}) /
      ν.real {σ | A.restrict (exterior σ) = A.restrict η})
    (A : Finset {i : ℤ // i ≠ 0}) : Measurable (p A) := by
  let f (z : ↥A → Bool) :=
    ν.real ({σ | A.restrict (exterior σ) = z} ∩ {σ | σ 0 = true}) /
      ν.real {σ | A.restrict (exterior σ) = z}
  have he : p A = f ∘ A.restrict := funext (hp A)
  rw [he]
  exact (measurable_of_finite f).comp (Finset.measurable_restrict A)

/-- It suffices to have a single good finite window at each accuracy.
No summability of the exceptional probabilities is required. -/
lemma good_windows (h₁ : H1) (h₂ : H2) {β : ℝ}
    (hβ : Real.log (1 + Real.sqrt 2) / 2 < β)
    {ν : Measure LineConfiguration} [IsProbabilityMeasure ν]
    (hlim : ∀ (A : Finset ℤ) (η : LineConfiguration),
      Tendsto (fun n => boxCylinderProbability β n A η) atTop
        (𝓝 (ν.real (lineCylinder A η))))
    (p : Finset {i : ℤ // i ≠ 0} → ExteriorConfiguration → ℝ)
    (hp : ∀ A η, p A η =
      ν.real ({σ | A.restrict (exterior σ) = A.restrict η} ∩ {σ | σ 0 = true}) /
      ν.real {σ | A.restrict (exterior σ) = A.restrict η}) :
    ∀ᵐ σ ∂ν, ∀ ε : ℝ, 0 < ε → ∃ A : Finset {i : ℤ // i ≠ 0},
      ∀ B, A ⊆ B → ∀ η : ExteriorConfiguration, A.restrict η = A.restrict (exterior σ) →
        p A (exterior σ) - ε ≤ p B η ∧ p B η ≤ p A (exterior σ) + ε := by
  let G (ε : ℝ) (σ : LineConfiguration) : Prop :=
    ∃ A : Finset {i : ℤ // i ≠ 0}, ∀ B, A ⊆ B → ∀ η : ExteriorConfiguration,
      A.restrict η = A.restrict (exterior σ) →
      p A (exterior σ) - ε ≤ p B η ∧ p B η ≤ p A (exterior σ) + ε
  have he : ∀ ε : ℝ, 0 < ε → ∀ᵐ σ ∂ν, G ε σ := by
    intro ε hε
    rw [ae_iff]
    by_contra hn
    let δ := ν {σ | ¬G ε σ}
    have hd : 0 < δ / 2 := ENNReal.half_pos hn
    have hu := h₁ β hβ ν hlim ε hε _ hd
    have hl := h₂ β hβ ν hlim ε hε _ hd
    have hp' : p = fun (A : Finset {i : ℤ // i ≠ 0}) (η : ExteriorConfiguration) =>
        ν.real ({σ | A.restrict (exterior σ) = A.restrict η} ∩ {σ | σ 0 = true}) /
          ν.real {σ | A.restrict (exterior σ) = A.restrict η} := funext fun A => funext (hp A)
    subst p
    obtain ⟨A, hA, hB⟩ := (hu.and hl).exists
    have ht := (measure_union_le _ _).trans_lt (ENNReal.add_lt_add hA hB)
    rw [ENNReal.add_halves] at ht
    apply ht.not_ge
    apply measure_mono
    intro σ hs
    by_contra hf
    apply hs
    refine ⟨A, fun B hAB η hη => ⟨?_, ?_⟩⟩
    · exact sub_le_iff_le_add.mpr (le_of_not_gt fun h => hf (Or.inr ⟨B, hAB, η, hη, h⟩))
    · exact le_of_not_gt fun h => hf (Or.inl ⟨B, hAB, η, hη, h⟩)
  have hc : ∀ᵐ σ ∂ν, ∀ n : ℕ, G (1 / ((n : ℝ) + 1)) σ :=
    ae_all_iff.mpr (fun n => he _ (by positivity))
  filter_upwards [hc] with σ hs
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨A, hA⟩ := hs n
  refine ⟨A, fun B hB η hη => ?_⟩
  obtain ⟨h, h'⟩ := hA B hB η hη
  constructor <;> linarith

lemma tail_bounds (u : ℕ → ℝ) {c : ℝ} (hb : ∀ n, c ≤ u n ∧ u n ≤ 1 - c)
    {l r : ℝ} (ht : ∀ᶠ n in atTop, l ≤ u n ∧ u n ≤ r) :
    l ≤ limsup u atTop ∧ limsup u atTop ≤ r := by
  have above := isBoundedUnder_of_eventually_le
    (f := (atTop : Filter ℕ)) (u := u) (Eventually.of_forall fun n => (hb n).2)
  have below := isBoundedUnder_of_eventually_ge
    (f := (atTop : Filter ℕ)) (u := u) (Eventually.of_forall fun n => (hb n).1)
  exact ⟨le_limsup_of_frequently_le (ht.mono fun _ h => h.1).frequently above,
    limsup_le_of_le below.isCoboundedUnder_le (ht.mono fun _ h => h.2)⟩

lemma local_control (p : Finset {i : ℤ // i ≠ 0} → ExteriorConfiguration → ℝ)
    {c : ℝ} (hb : ∀ A η, c ≤ p A η ∧ p A η ≤ 1 - c)
    (W : ℕ → Finset {i : ℤ // i ≠ 0}) (hw : Tendsto W atTop atTop)
    (ξ : ExteriorConfiguration)
    (hgood : ∀ ε : ℝ, 0 < ε → ∃ A : Finset {i : ℤ // i ≠ 0},
      ∀ B, A ⊆ B → ∀ η : ExteriorConfiguration, A.restrict η = A.restrict ξ →
        p A ξ - ε ≤ p B η ∧ p B η ≤ p A ξ + ε) :
    Tendsto (fun n => p (W n) ξ) atTop (𝓝 (limsup (fun n => p (W n) ξ) atTop)) ∧
    ContinuousAt (fun η => limsup (fun n => p (W n) η) atTop) ξ := by
  have close (ε : ℝ) (hε : 0 < ε) :
      ∃ A : Finset {i : ℤ // i ≠ 0}, ∀ η : ExteriorConfiguration, A.restrict η = A.restrict ξ →
        (∀ᶠ n in atTop, |p (W n) η - p A ξ| ≤ ε) ∧
        |limsup (fun n => p (W n) η) atTop - p A ξ| ≤ ε := by
    obtain ⟨A, hA⟩ := hgood ε hε
    refine ⟨A, fun η hη => ?_⟩
    have ht : ∀ᶠ n in atTop, p A ξ - ε ≤ p (W n) η ∧ p (W n) η ≤ p A ξ + ε :=
      (hw.eventually (eventually_ge_atTop A)).mono fun n hn => hA (W n) hn η hη
    constructor
    · filter_upwards [ht] with n hn
      rw [abs_le]
      constructor <;> linarith [hn.1, hn.2]
    · obtain ⟨h₁, h₂⟩ := tail_bounds (fun n => p (W n) η) (fun n => hb _ _) ht
      rw [abs_le]
      constructor <;> linarith
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨A, hA⟩ := close (ε / 3) (by linarith)
    obtain ⟨he, hl⟩ := hA ξ rfl
    filter_upwards [he] with n hn
    rw [Real.dist_eq, abs_lt]
    rw [abs_le] at hn hl
    constructor <;> linarith
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨A, hA⟩ := close (ε / 3) (by linarith)
    have hnb : ∀ᶠ η in 𝓝 ξ, A.restrict η = A.restrict ξ :=
      (Finset.continuous_restrict A).continuousAt
        (IsOpen.mem_nhds (isOpen_discrete {A.restrict ξ}) (Set.mem_singleton _))
    filter_upwards [hnb] with η hη
    have h₁ := (hA η hη).2
    have h₂ := (hA ξ rfl).2
    rw [abs_le] at h₁ h₂
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

lemma indicator_mass {ν : Measure LineConfiguration} (D : Set LineConfiguration) :
    (∫ σ in D, ({τ : LineConfiguration | τ 0 = true}).indicator (fun _ => (1 : ℝ)) σ ∂ν) =
      ν.real (D ∩ {σ | σ 0 = true}) := by
  rw [setIntegral_indicator meas_origin, setIntegral_const, smul_eq_mul, mul_one]

/-- Integrate over the atoms of the finer finite observation. -/
lemma finite_identity {ν : Measure LineConfiguration} [IsProbabilityMeasure ν]
    (p : Finset {i : ℤ // i ≠ 0} → ExteriorConfiguration → ℝ)
    (hp : ∀ A η, p A η =
      ν.real ({σ | A.restrict (exterior σ) = A.restrict η} ∩ {σ | σ 0 = true}) /
      ν.real {σ | A.restrict (exterior σ) = A.restrict η})
    {A B : Finset {i : ℤ // i ≠ 0}} (hAB : A ⊆ B)
    (D : Set ExteriorConfiguration) (hD : MeasurableSet D)
    (hdep : ∀ ξ ∈ D, ∀ η : ExteriorConfiguration, A.restrict η = A.restrict ξ → η ∈ D)
    (hi : Integrable (fun σ => p B (exterior σ)) ν) :
    (∫ σ in exterior ⁻¹' D, p B (exterior σ) ∂ν) =
      ∫ σ in exterior ⁻¹' D, ({τ : LineConfiguration | τ 0 = true}).indicator
        (fun _ => (1 : ℝ)) σ ∂ν := by
  classical
  let C (z : ↥B → Bool) := {σ : LineConfiguration | B.restrict (exterior σ) = z}
  let F (z : ↥B → Bool) := (exterior ⁻¹' D) ∩ C z
  have hm (z) : MeasurableSet (F z) :=
    (measurable_exterior hD).inter
      (((Finset.measurable_restrict B).comp measurable_exterior) (measurableSet_singleton z))
  have hd : Pairwise (Function.onFun Disjoint F) := by
    intro z w hzw
    refine Set.disjoint_left.mpr fun σ hz hw => hzw ?_
    exact (show B.restrict (exterior σ) = z from hz.2).symm.trans hw.2
  have he : exterior ⁻¹' D = ⋃ z, F z := by
    ext σ
    constructor
    · exact fun h => Set.mem_iUnion.mpr ⟨B.restrict (exterior σ), h, rfl⟩
    · intro h
      obtain ⟨_, hh⟩ := Set.mem_iUnion.mp h
      exact hh.1
  have hii : Integrable (({τ : LineConfiguration | τ 0 = true}).indicator (fun _ => (1 : ℝ))) ν :=
    (integrable_const _).indicator meas_origin
  rw [he, integral_iUnion_fintype hm hd (fun _ => hi.integrableOn),
    integral_iUnion_fintype hm hd (fun _ => hii.integrableOn)]
  apply Finset.sum_congr rfl
  intro z _
  rw [indicator_mass]
  rcases (F z).eq_empty_or_nonempty with h | ⟨σ, hs⟩
  · simp [h]
  have hz : B.restrict (exterior σ) = z := hs.2
  have heq : F z = C z := by
    refine Set.Subset.antisymm Set.inter_subset_right fun τ ht => ⟨?_, ht⟩
    apply hdep (exterior σ) hs.1
    have hh := (show B.restrict (exterior τ) = z from ht).trans hz.symm
    funext j
    exact congrFun hh ⟨j.val, hAB j.property⟩
  have hc : Set.EqOn (fun τ => p B (exterior τ)) (fun _ => p B (exterior σ)) (F z) := by
    intro τ ht
    have hh : B.restrict (exterior τ) = z := ht.2
    simp only [hp, hh, hz]
  rw [setIntegral_congr_fun (hm z) hc, setIntegral_const, smul_eq_mul, hp, hz, heq]
  change ν.real (C z) * (ν.real (C z ∩ {σ | σ 0 = true}) / ν.real (C z)) =
    ν.real (C z ∩ {σ | σ 0 = true})
  by_cases hn : ν.real (C z) = 0
  · have hm' : ν.real (C z ∩ {σ | σ 0 = true}) ≤ ν.real (C z) :=
      measureReal_mono Set.inter_subset_left
    rw [hn, zero_mul]
    exact le_antisymm measureReal_nonneg (hm'.trans_eq hn)
  · exact mul_div_cancel₀ _ hn

lemma extend_identity {ν : Measure LineConfiguration} {f g : LineConfiguration → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν)
    (hc : ∀ D ∈ measurableCylinders (fun _ : {i : ℤ // i ≠ 0} => Bool),
      (∫ σ in exterior ⁻¹' D, f σ ∂ν) = ∫ σ in exterior ⁻¹' D, g σ ∂ν)
    (D : Set ExteriorConfiguration) (hD : MeasurableSet D) :
    (∫ σ in exterior ⁻¹' D, f σ ∂ν) = ∫ σ in exterior ⁻¹' D, g σ ∂ν := by
  have hall : (∫ σ, f σ ∂ν) = ∫ σ, g σ ∂ν := by
    simpa using hc _ (univ_mem_measurableCylinders _)
  refine MeasurableSpace.induction_on_inter
    (C := fun E _ => (∫ σ in exterior ⁻¹' E, f σ ∂ν) = ∫ σ in exterior ⁻¹' E, g σ ∂ν)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    (by simp) hc ?_ ?_ D hD
  · intro E hE he
    rw [Set.preimage_compl, setIntegral_compl (measurable_exterior hE) hf,
      setIntegral_compl (measurable_exterior hE) hg, hall, he]
  · intro E hdis hE h
    have hm (i) := measurable_exterior (hE i)
    have hd : Pairwise (Function.onFun Disjoint (fun i => exterior ⁻¹' E i)) :=
      fun _ _ hij => (hdis hij).preimage exterior
    rw [Set.preimage_iUnion, integral_iUnion hm hd hf.integrableOn,
      integral_iUnion hm hd hg.integrableOn]
    exact tsum_congr h

lemma pass_to_limit {ν : Measure LineConfiguration} [IsProbabilityMeasure ν]
    (p : Finset {i : ℤ // i ≠ 0} → ExteriorConfiguration → ℝ)
    (hp : ∀ A η, p A η =
      ν.real ({σ | A.restrict (exterior σ) = A.restrict η} ∩ {σ | σ 0 = true}) /
      ν.real {σ | A.restrict (exterior σ) = A.restrict η})
    (W : ℕ → Finset {i : ℤ // i ≠ 0}) (hw : Tendsto W atTop atTop)
    (hb : ∀ A η, 0 ≤ p A η ∧ p A η ≤ 1)
    (γ : ExteriorConfiguration → ℝ) (hm : Measurable γ)
    (hg : ∀ η, 0 < γ η ∧ γ η < 1)
    (ht : ∀ᵐ σ ∂ν, Tendsto (fun n => p (W n) (exterior σ)) atTop (𝓝 (γ (exterior σ))))
    (D : Set ExteriorConfiguration) (hD : MeasurableSet D) :
    (∫ σ in exterior ⁻¹' D, γ (exterior σ) ∂ν) =
      ν.real ((exterior ⁻¹' D) ∩ {σ | σ 0 = true}) := by
  have hi : Integrable (fun σ => γ (exterior σ)) ν := by
    refine Integrable.of_bound (hm.comp measurable_exterior).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun σ => by
      change ‖γ (exterior σ)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_pos (hg _).1]
      exact (hg _).2.le
  have hi' : Integrable (({τ : LineConfiguration | τ 0 = true}).indicator (fun _ => (1 : ℝ))) ν :=
    (integrable_const _).indicator meas_origin
  rw [← indicator_mass]
  refine extend_identity hi hi' ?_ D hD
  intro E hE
  have he := MeasurableSet.of_mem_measurableCylinders hE
  obtain ⟨A, S, _, hS⟩ := (mem_measurableCylinders E).mp hE
  have hd : ∀ ξ ∈ E, ∀ η : ExteriorConfiguration, A.restrict η = A.restrict ξ → η ∈ E := by
    rw [hS]
    intro ξ hξ η hη
    rw [mem_cylinder, hη]
    exact hξ
  have hpn (B) : Measurable (fun σ => p B (exterior σ)) :=
    (finite_meas p hp B).comp measurable_exterior
  have hbn (B) (σ) : ‖p B (exterior σ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb _ _).1]
    exact (hb _ _).2
  have hlim : Tendsto (fun n => ∫ σ in exterior ⁻¹' E, p (W n) (exterior σ) ∂ν)
      atTop (𝓝 (∫ σ in exterior ⁻¹' E, γ (exterior σ) ∂ν)) :=
    tendsto_integral_filter_of_norm_le_const
      (Eventually.of_forall fun n => (hpn (W n)).aestronglyMeasurable)
      ⟨1, Eventually.of_forall fun n => Eventually.of_forall (hbn (W n))⟩
      (ae_restrict_of_ae ht)
  apply tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds
  filter_upwards [hw.eventually (eventually_ge_atTop A)] with n hn
  exact finite_identity p hp hn E he hd
    (Integrable.of_bound (hpn _).aestronglyMeasurable 1 (Eventually.of_forall (hbn _)))

/-- Along nested windows the ratios converge almost surely, even without
either sensitivity hypothesis. This is ordinary martingale convergence. -/
lemma ratios_converge {ν : Measure LineConfiguration} [IsProbabilityMeasure ν]
    (p : Finset {i : ℤ // i ≠ 0} → ExteriorConfiguration → ℝ)
    (hp : ∀ A η, p A η =
      ν.real ({σ | A.restrict (exterior σ) = A.restrict η} ∩ {σ | σ 0 = true}) /
      ν.real {σ | A.restrict (exterior σ) = A.restrict η})
    (W : ℕ → Finset {i : ℤ // i ≠ 0}) (hw : Monotone W)
    (hb : ∀ A η, 0 ≤ p A η ∧ p A η ≤ 1) :
    ∀ᵐ σ ∂ν, Tendsto (fun n => p (W n) (exterior σ)) atTop
      (𝓝 (limsup (fun n => p (W n) (exterior σ)) atTop)) := by
  let R (n : ℕ) (σ : LineConfiguration) := (W n).restrict (exterior σ)
  let m (n : ℕ) := MeasurableSpace.comap (R n) inferInstance
  have hm (n) : Measurable (R n) := (W n).measurable_restrict.comp measurable_exterior
  have hmono : Monotone m := by
    intro i j hij
    let r (z : ↥(W j) → Bool) (k : ↥(W i)) := z ⟨k.val, hw hij k.property⟩
    intro s hs
    obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    exact MeasurableSpace.measurableSet_comap.mpr ⟨r ⁻¹' t, measurable_of_finite r ht, rfl⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace LineConfiguration) :=
    ⟨m, hmono, fun n => (hm n).comap_le⟩
  let f := ({τ : LineConfiguration | τ 0 = true}).indicator (fun _ => (1 : ℝ))
  have hi : Integrable f ν := (integrable_const _).indicator meas_origin
  have hce (n : ℕ) : (fun σ => p (W n) (exterior σ)) =ᵐ[ν] ν[f | ℱ n] := by
    have hi' : Integrable (fun σ => p (W n) (exterior σ)) ν := by
      refine Integrable.of_bound ((finite_meas p hp _).comp measurable_exterior).aestronglyMeasurable
        1 (Eventually.of_forall fun σ => ?_)
      change ‖p (W n) (exterior σ)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (hb _ _).1]
      exact (hb _ _).2
    apply ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le n) hi (fun _ _ _ => hi'.integrableOn)
    · intro s hs _
      obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp
        (show MeasurableSet[m n] s from hs)
      apply finite_identity p hp (Finset.Subset.refl (W n)) ((W n).restrict ⁻¹' t)
        ((W n).measurable_restrict ht) _ hi'
      intro ξ hξ η hη
      change (W n).restrict η ∈ t
      rw [hη]
      exact hξ
    · let g (z : ↥(W n) → Bool) :=
        ν.real ({σ | R n σ = z} ∩ {σ | σ 0 = true}) / ν.real {σ | R n σ = z}
      have he : (fun σ => p (W n) (exterior σ)) = g ∘ R n :=
        funext fun σ => hp _ _
      rw [he]
      have hR : Measurable[ℱ n] (R n) := measurable_iff_comap_le.mpr le_rfl
      exact ((measurable_of_finite g).comp hR).aestronglyMeasurable
  have hall := ae_all_iff.mpr hce
  filter_upwards [hall, tendsto_ae_condExp (μ := ν) (ℱ := ℱ) f] with σ hs ht
  have he : (fun n => p (W n) (exterior σ)) = (fun n => ν[f | ℱ n] σ) := funext hs
  rw [he, ht.limsup_eq]
  exact ht

/-- Without any oscillation estimates, construct a conditional probability
with finite energy everywhere. It is continuous at every exterior admitting
a good window at each accuracy. -/
lemma conditional_version {β : ℝ} (hβ' : 0 ≤ β) {ν : Measure LineConfiguration}
    [IsProbabilityMeasure ν] (hlim : ∀ (A : Finset ℤ) (η : LineConfiguration),
      Tendsto (fun n => boxCylinderProbability β n A η) atTop
        (𝓝 (ν.real (lineCylinder A η))))
    (p : Finset {i : ℤ // i ≠ 0} → ExteriorConfiguration → ℝ)
    (hp : ∀ A η, p A η =
      ν.real ({σ | A.restrict (exterior σ) = A.restrict η} ∩ {σ | σ 0 = true}) /
      ν.real {σ | A.restrict (exterior σ) = A.restrict η}) :
    ∃ γ : ExteriorConfiguration → ℝ,
      Measurable γ ∧ (∀ η, 0 < γ η ∧ γ η < 1) ∧
      (∀ D : Set ExteriorConfiguration, MeasurableSet D →
        (∫ σ in exterior ⁻¹' D, γ (exterior σ) ∂ν) =
          ν.real ((exterior ⁻¹' D) ∩ {σ | σ 0 = true})) ∧
      (∀ ξ : ExteriorConfiguration, (∀ ε : ℝ, 0 < ε → ∃ A : Finset {i : ℤ // i ≠ 0},
        ∀ B, A ⊆ B → ∀ η : ExteriorConfiguration, A.restrict η = A.restrict ξ →
          p A ξ - ε ≤ p B η ∧ p B η ≤ p A ξ + ε) →
        ContinuousAt γ ξ) := by
  let c := 1 / (1 + Real.exp (8 * β))
  have hc : 0 < c := by unfold c; positivity
  have hb : ∀ A η, c ≤ p A η ∧ p A η ≤ 1 - c :=
    fun A η => (ratio_bounds hβ' hlim p hp A η).2
  obtain ⟨W, hw', hw⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset {i : ℤ // i ≠ 0})
  let γ (η : ExteriorConfiguration) := limsup (fun n => p (W n) η) atTop
  have hm : Measurable γ := Measurable.limsup (fun n => finite_meas p hp (W n))
  have hg (η) : 0 < γ η ∧ γ η < 1 := by
    have ht : c ≤ γ η ∧ γ η ≤ 1 - c := tail_bounds (fun n => p (W n) η)
      (fun n => hb _ _) (Eventually.of_forall fun n => hb _ _)
    exact ⟨hc.trans_le ht.1, ht.2.trans_lt (by linarith)⟩
  have h01 : ∀ A η, 0 ≤ p A η ∧ p A η ≤ 1 := fun A η =>
    ⟨hc.le.trans (hb A η).1, (hb A η).2.trans (by linarith)⟩
  have ht := ratios_converge p hp W hw' h01
  exact ⟨γ, hm, hg, pass_to_limit p hp W hw h01 γ hm hg ht,
    fun ξ hξ => (local_control p hb W hw ξ hξ).2⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1802_02059.main := by
  intro h₁ h₂ β hβ ν hν hlim
  have hβ' : 0 ≤ β := by
    have h : 0 ≤ Real.log (1 + Real.sqrt 2) := Real.log_nonneg (by simp)
    linarith
  let p := fun (A : Finset {i : ℤ // i ≠ 0}) (η : ExteriorConfiguration) =>
    let C := {σ : LineConfiguration | A.restrict (exterior σ) = A.restrict η}
    ν.real (C ∩ {σ | σ 0 = true}) / ν.real C
  have hp : ∀ A η, p A η =
      ν.real ({σ | A.restrict (exterior σ) = A.restrict η} ∩ {σ | σ 0 = true}) /
      ν.real {σ | A.restrict (exterior σ) = A.restrict η} := fun _ _ => rfl
  obtain ⟨γ, hm, hg, hi, hcont⟩ := conditional_version hβ' hlim p hp
  refine ⟨γ, hm, hg, hi, ?_⟩
  filter_upwards [good_windows h₁ h₂ hβ hlim p hp] with σ hs
  exact hcont (exterior σ) hs

lemma restrict_of_subset {A B : Finset {i : ℤ // i ≠ 0}} (h : A ⊆ B)
    {ξ η : ExteriorConfiguration} (he : B.restrict ξ = B.restrict η) :
    A.restrict ξ = A.restrict η := by
  funext j
  exact congrFun he ⟨j.val, h j.property⟩

/-- At every continuity point of any version, all sufficiently refined
finite conditional probabilities lie close to that version. -/
lemma version_control {ν : Measure LineConfiguration} [IsProbabilityMeasure ν]
    (p : Finset {i : ℤ // i ≠ 0} → ExteriorConfiguration → ℝ)
    (hp : ∀ A η, p A η =
      ν.real ({σ | A.restrict (exterior σ) = A.restrict η} ∩ {σ | σ 0 = true}) /
      ν.real {σ | A.restrict (exterior σ) = A.restrict η})
    (hpos : ∀ (A : Finset {i : ℤ // i ≠ 0}) (η : ExteriorConfiguration),
      0 < ν.real {σ | A.restrict (exterior σ) = A.restrict η})
    (γ : ExteriorConfiguration → ℝ) (hm : Measurable γ)
    (hg : ∀ η, 0 < γ η ∧ γ η < 1)
    (hi : ∀ D : Set ExteriorConfiguration, MeasurableSet D →
      (∫ σ in exterior ⁻¹' D, γ (exterior σ) ∂ν) =
        ν.real ((exterior ⁻¹' D) ∩ {σ | σ 0 = true}))
    (ξ : ExteriorConfiguration) (hc : ContinuousAt γ ξ) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : Finset {i : ℤ // i ≠ 0}, ∀ B, A ⊆ B → ∀ η : ExteriorConfiguration,
      A.restrict η = A.restrict ξ → |p B η - γ ξ| ≤ ε := by
  have hn : {η | dist (γ η) (γ ξ) < ε} ∈ 𝓝 ξ := Metric.tendsto_nhds.mp hc _ hε
  rw [nhds_pi, Filter.mem_pi'] at hn
  obtain ⟨A, t, ht, hsub⟩ := hn
  refine ⟨A, fun B hAB η hη => ?_⟩
  let D := {τ : ExteriorConfiguration | B.restrict τ = B.restrict η}
  have hD : MeasurableSet D :=
    (show Measurable (fun ξ : ExteriorConfiguration => B.restrict ξ) from B.measurable_restrict)
      (measurableSet_singleton (B.restrict η))
  have ha (σ : LineConfiguration) (hs : σ ∈ exterior ⁻¹' D) :
      γ ξ - ε ≤ γ (exterior σ) ∧ γ (exterior σ) ≤ γ ξ + ε := by
    have hh := (restrict_of_subset hAB (show B.restrict (exterior σ) = B.restrict η from hs)).trans hη
    have hx : dist (γ (exterior σ)) (γ ξ) < ε := hsub (by
      intro i hi
      have hh' : exterior σ i = ξ i := congrFun hh ⟨i, hi⟩
      rw [hh']
      exact mem_of_mem_nhds (ht i))
    rw [Real.dist_eq, abs_lt] at hx
    constructor <;> linarith
  have hgi : Integrable (fun σ => γ (exterior σ)) ν := by
    refine Integrable.of_bound (hm.comp measurable_exterior).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun σ => by
      change ‖γ (exterior σ)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_pos (hg _).1]
      exact (hg _).2.le
  have hlo := setIntegral_mono_on (integrable_const (γ ξ - ε)).integrableOn hgi.integrableOn
    (measurable_exterior hD) (fun σ hs => (ha σ hs).1)
  have hhi := setIntegral_mono_on hgi.integrableOn (integrable_const (γ ξ + ε)).integrableOn
    (measurable_exterior hD) (fun σ hs => (ha σ hs).2)
  rw [hi D hD, setIntegral_const, smul_eq_mul, mul_comm] at hlo hhi
  rw [hp]
  change |ν.real ((exterior ⁻¹' D) ∩ {σ | σ 0 = true}) / ν.real (exterior ⁻¹' D) - γ ξ| ≤ ε
  rw [abs_le]
  have hmass : 0 < ν.real (exterior ⁻¹' D) := hpos B η
  have hl := (le_div_iff₀ hmass).mpr hlo
  have hr := (div_le_iff₀ hmass).mpr hhi
  constructor <;> linarith

lemma small_sensitivity {ν : Measure LineConfiguration} [IsProbabilityMeasure ν]
    (p : Finset {i : ℤ // i ≠ 0} → ExteriorConfiguration → ℝ)
    (hctrl : ∀ᵐ σ ∂ν, ∀ ε : ℝ, 0 < ε →
      ∃ A : Finset {i : ℤ // i ≠ 0}, ∃ t : ℝ, ∀ B, A ⊆ B → ∀ η : ExteriorConfiguration,
        A.restrict η = A.restrict (exterior σ) → |p B η - t| ≤ ε)
    (ε : ℝ) (hε : 0 < ε) (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∀ᶠ A in (atTop : Filter (Finset {i : ℤ // i ≠ 0})),
      ν {σ | ∃ B, A ⊆ B ∧ ∃ η : ExteriorConfiguration,
        A.restrict η = A.restrict (exterior σ) ∧ ε < |p B η - p A (exterior σ)|} < δ := by
  let G (A : Finset {i : ℤ // i ≠ 0}) (z : ↥A → Bool) : Prop :=
    ∃ t : ℝ, ∀ B, A ⊆ B → ∀ η : ExteriorConfiguration, A.restrict η = z → |p B η - t| ≤ ε / 2
  let bad (A : Finset {i : ℤ // i ≠ 0}) :=
    {σ : LineConfiguration | ¬G A (A.restrict (exterior σ))}
  have hm (A) : MeasurableSet (bad A) := by
    have hh : Measurable (fun σ => A.restrict (exterior σ)) :=
      (Finset.measurable_restrict A).comp measurable_exterior
    exact hh (show MeasurableSet {z | ¬G A z} from (Set.to_countable _).measurableSet)
  have ha : Antitone bad := by
    intro A B hAB σ hσ h
    obtain ⟨t, ht⟩ := h
    apply hσ
    exact ⟨t, fun C hC η hη => ht C (Finset.Subset.trans hAB hC) η (restrict_of_subset hAB hη)⟩
  have hn : ν (⋂ A, bad A) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hctrl)
    intro σ hs h
    obtain ⟨A, hA⟩ := h (ε / 2) (by linarith)
    exact (Set.mem_iInter.mp hs A) hA
  have ht := tendsto_measure_iInter_atTop
    (fun A => (hm A).nullMeasurableSet (μ := ν)) ha ⟨∅, measure_ne_top _ _⟩
  rw [hn] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with A hA
  refine lt_of_le_of_lt (measure_mono ?_) (show ν (bad A) < δ from hA)
  rintro σ ⟨B, hB, η, hη, hx⟩ h
  obtain ⟨t, ht⟩ := h
  have h₁ := abs_le.mp (ht B hB η hη)
  have h₂ := abs_le.mp (ht A (Finset.Subset.refl A) (exterior σ) rfl)
  exact hx.not_ge (abs_le.mpr (by constructor <;> linarith))

/-- The two estimates are necessary as well as sufficient. -/
theorem converse (h : type_of% @OMA.S_arxiv_1802_02059.main) : H1 ∧ H2 := by
  constructor <;> intro β hβ ν hν hlim p ε hε δ hδ
  all_goals
    have hβ' : 0 ≤ β := by
      have hlog : 0 ≤ Real.log (1 + Real.sqrt 2) := Real.log_nonneg (by simp)
      linarith
    have hp : ∀ A η, p A η =
        ν.real ({σ | A.restrict (exterior σ) = A.restrict η} ∩ {σ | σ 0 = true}) /
        ν.real {σ | A.restrict (exterior σ) = A.restrict η} := fun _ _ => rfl
    obtain ⟨γ, hm, hg, hi, hc⟩ := h β hβ ν hlim
    have hv := version_control p hp
      (fun A η => (ratio_bounds hβ' hlim p hp A η).1) γ hm hg hi
    have hs := small_sensitivity (ν := ν) p (by
      filter_upwards [hc] with σ hσ
      intro r hr
      obtain ⟨A, hA⟩ := hv _ hσ r hr
      exact ⟨A, γ (exterior σ), hA⟩) ε hε δ hδ
    filter_upwards [hs] with A hA
    refine lt_of_le_of_lt (measure_mono ?_) hA
    rintro σ ⟨B, hB, η, hη, ht⟩
    refine ⟨B, hB, η, hη, ?_⟩
    rw [lt_abs]
    first | left; linarith | right; linarith

end OMA.R_arxiv_1802_02059_R1
