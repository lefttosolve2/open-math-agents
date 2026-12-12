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
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

section
/-!
# Finite exterior conditioning for the Schonmann projection

H1 asks for interior marginals with a surface bound and single-site identities.
H2 asks for a geometric comparison under reflection. The proof of upper_done
handles all upward changes without either hypothesis. For downward changes,
the lemma row_estimate supplies the abstract finite probability bound.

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

open Classical

/-- Interior marginals of the plus phase on a square. The three requirements
are a surface cost, translated row marginals, and one-site resampling at
spaced sites. The outermost two rows are excluded from resampling. -/
def H1 : Prop :=
  ∀ (β : ℝ), 0 ≤ β →
  ∀ (ν : Measure LineConfiguration) [IsProbabilityMeasure ν],
  (∀ (A : Finset ℤ) (η : LineConfiguration),
    Tendsto (fun n => boxCylinderProbability β n A η) atTop
      (𝓝 (ν.real (lineCylinder A η)))) →
  ∀ k : ℕ, 0 < k →
  let u := k ^ 4
  let r := u + 1
  let n := 2*u + 1
  let Ω := BoxConfiguration r
  let I := Fin u
  let x₀ := fun i : I => 2 * (i.val : ℤ) - u + 1
  let y₀ := fun j : Fin n => (j.val : ℤ) - u
  let setSpin := fun (b : Bool) (j : Fin n) (i : I) (x : Ω) (z : ↥(box r)) =>
    if z.val = (x₀ i, y₀ j) then b else x z
  let P := setSpin true
  let N := setSpin false
  let a := fun (v : ℕ) (x : Ω) (z : ↥(box r)) =>
    if z.val.2 < (v : ℤ) - u then x z else true
  let q₁ := fun x : Ω => boltzmannWeight β (fun z : ↥(box r) => !(x z))
  let q₂ := fun x : Ω => boltzmannWeight β x
  let m := fun (w : Ω → ℝ) (b : Ω → Ω) (x : Ω) => ∑ y, @ite ℝ (b y = b x) (Classical.propDecidable _) (w y) 0
  let l := fun (w q : Ω → ℝ) (b : Ω → Ω) (x : Ω) => Real.log (m w b x / m q b x)
  let paint := fun (i : I) (σ : LineConfiguration) (z : ↥(box r)) => σ (z.val.1 - x₀ i)
  ∃ w : Ω → ℝ, (∀ x, 0 < w x) ∧ (∑ x, w x) = 1 ∧
    (∀ x, l w q₁ (a n) x - l w q₁ (a 0) x ≤ (96 * β) * n) ∧
    (∀ x, l w q₂ (a n) x - l w q₂ (a 0) x ≤ (96 * β) * n) ∧
    (∀ (j : Fin n) (i : I) (F : Ω → ℝ),
      (∀ x y : Ω, (∀ z : ↥(box r), z.val.2 = y₀ j → x z = y z) → F x = F y) →
      Integrable (fun σ => F (paint i σ)) ν ∧
      (∫ σ, F (paint i σ) ∂ν) = ∑ x, w x * F x) ∧
    (∀ j, ∃ Z : I → Ω → ℝ,
      (∀ i (G : Ω → ℝ), (∑ x, w x * (G (P j i x) - G (N j i x))) =
        ∑ x, w x * (Z i x * G x)) ∧
      (∀ i x, Z i (P j i x) - Z i (N j i x) ≤ 2 + 2 * Real.exp (8 * β)) ∧
      (∀ i k, i ≠ k → ∀ x, Z k (P j i x) = Z k (N j i x)))

/-- Reflection and comparison. A log odds difference from revealing one
row dominates the effect of any additional pins beyond twice the radius. -/
def H2 : Prop :=
  ∀ (β : ℝ), 0 ≤ β →
  ∀ (ν : Measure LineConfiguration) [IsProbabilityMeasure ν],
  (∀ (A : Finset ℤ) (η : LineConfiguration),
    Tendsto (fun n => boxCylinderProbability β n A η) atTop
      (𝓝 (ν.real (lineCylinder A η)))) →
  ∀ k : ℕ, 0 < k →
  let u := k ^ 4
  let r := u + 1
  let n := 2*u + 1
  let Ω := BoxConfiguration r
  let I := Fin u
  let x₀ := fun i : I => 2 * (i.val : ℤ) - u + 1
  let y₀ := fun j : Fin n => (j.val : ℤ) - u
  let setSpin := fun (b : Bool) (j : Fin n) (i : I) (x : Ω) (z : ↥(box r)) =>
    if z.val = (x₀ i, y₀ j) then b else x z
  let P := setSpin true
  let N := setSpin false
  let a := fun (v : ℕ) (x : Ω) (z : ↥(box r)) =>
    if z.val.2 < (v : ℤ) - u then x z else true
  let q₁ := fun x : Ω => boltzmannWeight β (fun z : ↥(box r) => !(x z))
  let q₂ := fun x : Ω => boltzmannWeight β x
  let m := fun (w : Ω → ℝ) (b : Ω → Ω) (x : Ω) => ∑ y, @ite ℝ (b y = b x) (Classical.propDecidable _) (w y) 0
  let l := fun (w q : Ω → ℝ) (b : Ω → Ω) (x : Ω) => Real.log (m w b x / m q b x)
  let paint := fun (i : I) (σ : LineConfiguration) (z : ↥(box r)) => σ (z.val.1 - x₀ i)
  let p := fun (A : Finset {i : ℤ // i ≠ 0}) (η : ExteriorConfiguration) =>
    let C := {σ : LineConfiguration | A.restrict (exterior σ) = A.restrict η}
    ν.real (C ∩ {σ | σ 0 = true}) / ν.real C
  let W := (Finset.Icc (-(2 * (r : ℤ))) (2 * (r : ℤ))).subtype (· ≠ 0)
  ∀ j : Fin n,
    let R := fun x => l q₂ q₁ (a (j.val+1)) x - l q₂ q₁ (a j.val) x
    (∀ i x, R (N j i x) ≤ R x ∧ R x ≤ R (P j i x)) ∧
    (∀ i x, R (P j i x) - R (N j i x) ≤ 16 * β) ∧
    (∀ (i : I) (x y : Ω), (∀ z : ↥(box r), z.val.2 = y₀ j → x z = y z) →
      R (P j i x) - R (N j i x) = R (P j i y) - R (N j i y)) ∧
    (∀ (i : I) (σ : LineConfiguration) A, W ⊆ A → ∀ B, A ⊆ B →
      ∀ η : ExteriorConfiguration, A.restrict η = A.restrict (exterior σ) →
        p A (exterior σ) - p B η ≤
          R (P j i (paint i σ)) - R (N j i (paint i σ)))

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
lemma good_windows
    (h₁ :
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
                p A (exterior σ) + ε < p B η} < δ)
    (h₂ :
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
                p B η + ε < p A (exterior σ)} < δ) {β : ℝ}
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

/-- Both sensitivity estimates follow from the existence of the stated version. -/
theorem sensitivity_of_version (h : type_of% @OMA.S_arxiv_1802_02059.main) :
    (∀ (β : ℝ), Real.log (1 + Real.sqrt 2) / 2 < β →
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
            p A (exterior σ) + ε < p B η} < δ) ∧
    (∀ (β : ℝ), Real.log (1 + Real.sqrt 2) / 2 < β →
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
            p B η + ε < p A (exterior σ)} < δ) := by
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

/- Upward sensitivity via comparison of two finite plus boxes. -/
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma upper_done :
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
            p A (exterior σ) + ε < p B η} < δ := by
  intro β hβ ν hν hlim
  classical
  let row {n : ℕ} (σ : BoxConfiguration n) : LineConfiguration := fun j => withPlusBoundary σ (j, 0)

  have nested {r n : ℕ} (h : r ≤ n) : box r ⊆ box n := by
    rintro ⟨i,j⟩ hx
    simp [box] at hx ⊢
    omega

  let liftBox {r n : ℕ} (τ : BoxConfiguration r) : BoxConfiguration n :=
    fun i => withPlusBoundary τ i.val

  let joinBox {n r : ℕ} (σ : BoxConfiguration n) (τ : BoxConfiguration r) : BoxConfiguration r :=
    fun i => withPlusBoundary σ i.val ⊔ τ i

  have lift_spin {r n : ℕ} (h : r ≤ n) (τ : BoxConfiguration r) (x : Site) :
      withPlusBoundary (liftBox τ : BoxConfiguration n) x = withPlusBoundary τ x := by
    by_cases hx : x ∈ box n
    · rw [withPlusBoundary, dif_pos hx]
    · have hy : x ∉ box r := fun t => hx (nested h t)
      simp [withPlusBoundary, hx, hy]

  have lift_inj {r n : ℕ} (h : r ≤ n) :
      Function.Injective (liftBox : BoxConfiguration r → BoxConfiguration n) := by
    intro σ τ he
    funext i
    have hh := congrFun he ⟨i.val, nested h i.property⟩
    simpa [liftBox, withPlusBoundary, i.property] using hh

  have meet_spin {r n : ℕ} (h : r ≤ n) (σ : BoxConfiguration n) (τ : BoxConfiguration r) (x : Site) :
      withPlusBoundary (σ ⊓ liftBox τ) x = withPlusBoundary σ x ⊓ withPlusBoundary τ x := by
    rw [← lift_spin h τ x]
    by_cases hx : x ∈ box n <;> simp [withPlusBoundary, hx]

  have join_spin {r n : ℕ} (σ : BoxConfiguration n) (τ : BoxConfiguration r) (x : Site) :
      withPlusBoundary (joinBox σ τ) x = withPlusBoundary σ x ⊔ withPlusBoundary τ x := by
    by_cases hx : x ∈ box r
    · simp [withPlusBoundary, hx, joinBox]
    · simp [withPlusBoundary, hx]

  have lift_join {r n : ℕ} (σ : BoxConfiguration n) (τ : BoxConfiguration r) :
      liftBox (joinBox σ τ) = σ ⊔ liftBox τ := by
    funext i
    change withPlusBoundary (joinBox σ τ) i.val = σ i ⊔ withPlusBoundary τ i.val
    rw [join_spin]
    simp [withPlusBoundary, i.property]

  let bond {n : ℕ} (σ : BoxConfiguration n) (x e : Site) :=
    if x ∈ box n ∨ x + e ∈ box n then
      spinValue (withPlusBoundary σ x) * spinValue (withPlusBoundary σ (x+e))
    else (0 : ℝ)

  have enlarge {r n : ℕ} (h : r ≤ n) (τ : BoxConfiguration r) :
      (∑ x ∈ box (r+1), ∑ e ∈ positiveSteps, bond τ x e) =
        ∑ x ∈ box (n+1), ∑ e ∈ positiveSteps, bond τ x e := by
    refine Finset.sum_subset (nested (Nat.succ_le_succ h)) ?_
    rintro ⟨i,j⟩ _ hx
    apply Finset.sum_eq_zero
    intro e he
    have hh : ¬ ((i,j) ∈ box r ∨ (i,j) + e ∈ box r) := by
      simp [positiveSteps] at he
      rcases he with rfl | rfl <;> simp [box] at hx ⊢ <;> omega
    exact if_neg hh

  have spin_ineq (a b c d : Bool) :
      spinValue a * spinValue b + spinValue c * spinValue d ≤
      spinValue (a ⊓ c) * spinValue (b ⊓ d) + spinValue (a ⊔ c) * spinValue (b ⊔ d) := by
    cases a <;> cases b <;> cases c <;> cases d <;> norm_num [spinValue]

  have weight_cross {r n : ℕ} (h : r ≤ n) {β : ℝ} (hb : 0 ≤ β) (σ : BoxConfiguration n) (τ : BoxConfiguration r) :
      boltzmannWeight β σ * boltzmannWeight β τ ≤
        boltzmannWeight β (σ ⊓ liftBox τ) * boltzmannWeight β (joinBox σ τ) := by
    let E {m : ℕ} (ρ : BoxConfiguration m) := ∑ x ∈ box (m+1), ∑ e ∈ positiveSteps, bond ρ x e
    change Real.exp (β * E σ) * Real.exp (β * E τ) ≤
      Real.exp (β * E (σ ⊓ liftBox τ)) * Real.exp (β * E (joinBox σ τ))
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, ← mul_add, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hb
    unfold E
    rw [enlarge h τ, enlarge h (joinBox σ τ), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    by_cases hr : x ∈ box r ∨ x + e ∈ box r
    · have hn := hr.imp (fun hx => nested h hx) (fun hx => nested h hx)
      simp only [bond, if_pos hr, if_pos hn, meet_spin h, join_spin]
      exact spin_ineq _ _ _ _
    · push Not at hr
      simp [bond, hr.1, hr.2, meet_spin h, show withPlusBoundary τ x = true from dif_neg hr.1,
        show withPlusBoundary τ (x+e) = true from dif_neg hr.2]

  have cross_sums {r n : ℕ} (h : r ≤ n)
      (a c : BoxConfiguration n → ℝ) (b d : BoxConfiguration r → ℝ)
      (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b) (hd : 0 ≤ d)
      (hm : ∀ σ τ, a σ * b τ ≤ c (σ ⊓ liftBox τ) * d (joinBox σ τ)) :
      (∑ σ, a σ) * (∑ τ, b τ) ≤ (∑ σ, c σ) * ∑ τ, d τ := by
    let L : BoxConfiguration r → BoxConfiguration n := liftBox
    let E (f : BoxConfiguration r → ℝ) := Function.extend L f (fun _ => (0 : ℝ))
    have hinj : Function.Injective L := lift_inj h
    have hoff (f) (x) (hx : x ∉ Set.range L) : E f x = 0 :=
      Function.extend_apply' _ _ _ hx
    have hon (f) (y) : E f (L y) = f y := hinj.extend_apply _ _ y
    have hs (f) : ∑ τ, f τ = ∑ σ, E f σ :=
      Fintype.sum_of_injective L hinj f (E f) (hoff f) (fun τ => (hon f τ).symm)
    have he (f) (hf : 0 ≤ f) : 0 ≤ E f := by
      intro x
      by_cases hx : x ∈ Set.range L
      · obtain ⟨y, rfl⟩ := hx
        rw [hon]
        exact hf _
      · rw [hoff f x hx]; exact le_rfl
    rw [hs b, hs d]
    apply four_functions_theorem_univ a (E b) c (E d) ha (he b hb) hc (he d hd)
    intro x y
    by_cases hy : y ∈ Set.range L
    · obtain ⟨z, rfl⟩ := hy
      have ht : x ⊔ L z = L (joinBox x z) := (lift_join x z).symm
      rw [ht, hon, hon]
      exact hm x z
    · rw [hoff b y hy, mul_zero]
      exact mul_nonneg (hc _) (he d hd _)

  let avg (β : ℝ) (n : ℕ) (f : LineConfiguration → ℝ) :=
    (∑ σ : BoxConfiguration n, boltzmannWeight β σ * f (row σ)) / ∑ σ : BoxConfiguration n, boltzmannWeight β σ

  have weight_pos {n : ℕ} (β : ℝ) (σ : BoxConfiguration n) : 0 < boltzmannWeight β σ :=
    Real.exp_pos _

  have total_pos (β : ℝ) (n : ℕ) : 0 < ∑ σ : BoxConfiguration n, boltzmannWeight β σ :=
    Finset.sum_pos (fun i _ => weight_pos β i) Finset.univ_nonempty

  have avg_cross {r n : ℕ} (h : r ≤ n) {β : ℝ} (hb : 0 ≤ β)
      (a b c d : LineConfiguration → ℝ) (ha : 0 ≤ a) (hb' : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
      (hm : ∀ (σ : BoxConfiguration n) (τ : BoxConfiguration r), a (row σ) * b (row τ) ≤
        c (row σ ⊓ row τ) * d (row σ ⊔ row τ)) :
      avg β n a * avg β r b ≤ avg β n c * avg β r d := by
    unfold avg
    rw [div_mul_div_comm, div_mul_div_comm]
    apply div_le_div_of_nonneg_right _ (mul_pos (total_pos _ _) (total_pos _ _)).le
    apply cross_sums h
    · exact fun σ => mul_nonneg (weight_pos _ _).le (ha _)
    · exact fun σ => mul_nonneg (weight_pos _ _).le (hc _)
    · exact fun σ => mul_nonneg (weight_pos _ _).le (hb' _)
    · exact fun σ => mul_nonneg (weight_pos _ _).le (hd _)
    intro σ τ
    have hlow : row (σ ⊓ liftBox τ) = row σ ⊓ row τ :=
      funext fun j => meet_spin h σ τ (j, 0)
    have hhigh : row (joinBox σ τ) = row σ ⊔ row τ :=
      funext fun j => join_spin σ τ (j, 0)
    rw [hlow, hhigh, mul_mul_mul_comm, mul_mul_mul_comm (boltzmannWeight β (σ ⊓ liftBox τ))]
    exact mul_le_mul (weight_cross h hb σ τ) (hm σ τ) (mul_nonneg (ha _) (hb' _))
      (mul_pos (weight_pos _ _) (weight_pos _ _)).le

  let event (E : Set LineConfiguration) : LineConfiguration → ℝ := E.indicator (fun _ => 1)

  let prob (β : ℝ) (n : ℕ) (E : Set LineConfiguration) := avg β n (event E)

  let cell (A : Finset {i : ℤ // i ≠ 0}) (z : ↥A → Bool) : Set LineConfiguration :=
    {σ | A.restrict (exterior σ) = z}

  let plus : Set LineConfiguration := {σ | σ 0 = true}

  let window (r : ℕ) : Finset {i : ℤ // i ≠ 0} := (Finset.Icc (-(r : ℤ)) r).subtype (· ≠ 0)

  let q (β : ℝ) (r : ℕ) (z : ↥(window r) → Bool) :=
    prob β r (cell (window r) z ∩ plus) / prob β r (cell (window r) z)

  have event_nn (E) : 0 ≤ event E := Set.indicator_nonneg (fun _ _ => zero_le_one)

  have prob_nn (β : ℝ) (n : ℕ) (E) : 0 ≤ prob β n E :=
    div_nonneg (Finset.sum_nonneg fun _σ _ => mul_nonneg (weight_pos _ _).le (event_nn E _))
      (total_pos _ _).le

  have avg_one (β : ℝ) (n : ℕ) : avg β n 1 = 1 := by
    simp [avg, (total_pos β n).ne']

  have avg_mono {r n : ℕ} (h : r ≤ n) {β : ℝ} (hb : 0 ≤ β)
      (f : LineConfiguration → ℝ) (hf : 0 ≤ f) (hmono : Monotone f) :
      avg β n f ≤ avg β r f := by
    have he := avg_cross h hb f 1 1 f hf zero_le_one zero_le_one hf
      (by intro σ τ; simpa using hmono (show row σ ≤ row σ ⊔ row τ from le_sup_left))
    simpa only [avg_one, mul_one, one_mul] using he

  have cell_pos (β : ℝ) (r : ℕ) (z : ↥(window r) → Bool) :
      0 < prob β r (cell (window r) z) := by
    classical
    let σ : BoxConfiguration r := fun x => if h : x.val.1 ≠ 0 then
      if h' : (⟨x.val.1,h⟩ : {i : ℤ // i ≠ 0}) ∈ window r then z ⟨_,h'⟩ else true else true
    have he : row σ ∈ cell (window r) z := by
      funext j
      have hj := j.property
      have hx : (j.val.val, (0 : ℤ)) ∈ box r := by
        exact Finset.mem_product.mpr ⟨Finset.mem_subtype.mp hj, by simp⟩
      change withPlusBoundary σ (j.val.val, 0) = z j
      simp [withPlusBoundary, hx, σ, j.val.property, j.property]
    apply div_pos _ (total_pos _ _)
    apply Finset.sum_pos'
    · exact fun τ _ => mul_nonneg (weight_pos _ _).le (event_nn _ _)
    · refine ⟨σ, Finset.mem_univ _, ?_⟩
      simp only [event, Set.indicator_of_mem he, mul_one]
      exact weight_pos _ _

  have cell_compare {r n : ℕ} (h : r ≤ n) {β : ℝ} (hb : 0 ≤ β)
      {B : Finset {i : ℤ // i ≠ 0}} (hB : window r ⊆ B)
      (z : ↥B → Bool) (w : ↥(window r) → Bool)
      (hzw : ∀ i : ↥(window r), z ⟨i.val, hB i.property⟩ ≤ w i) :
      prob β n (cell B z ∩ plus) * prob β r (cell (window r) w) ≤
        prob β n (cell B z) * prob β r (cell (window r) w ∩ plus) := by
    apply avg_cross h hb _ _ _ _ (event_nn _) (event_nn _) (event_nn _) (event_nn _)
    intro σ τ
    by_cases hs : row σ ∈ cell B z ∩ plus
    · by_cases ht : row τ ∈ cell (window r) w
      · have hlow : row σ ⊓ row τ ∈ cell B z := by
          funext j
          have hsj : row σ j.val.val = z j := congrFun hs.1 j
          change row σ j.val.val ⊓ row τ j.val.val = z j
          rw [hsj, inf_eq_left]
          by_cases hj : j.val ∈ window r
          · have htj : row τ j.val.val = w ⟨j.val, hj⟩ := congrFun ht ⟨j.val,hj⟩
            rw [htj]
            exact hzw ⟨j.val, hj⟩
          · have hx : (j.val.val, (0 : ℤ)) ∉ box r := by simpa [window, box] using hj
            unfold row; rw [withPlusBoundary, dif_neg hx]
            exact Bool.le_true _
        have hhigh : row σ ⊔ row τ ∈ cell (window r) w ∩ plus := by
          constructor
          · funext j
            have hsj : row σ j.val.val = z ⟨j.val, hB j.property⟩ :=
              congrFun hs.1 ⟨j.val, hB j.property⟩
            have htj : row τ j.val.val = w j := congrFun ht j
            change row σ j.val.val ⊔ row τ j.val.val = w j
            rw [hsj, htj, sup_eq_right.mpr (hzw j)]
          · change row σ 0 ⊔ row τ 0 = true
            rw [show row σ 0 = true from hs.2]
            simp
        simp only [event, Set.indicator_of_mem hs, Set.indicator_of_mem ht,
          Set.indicator_of_mem hlow, Set.indicator_of_mem hhigh, le_refl]
      · rw [show event (cell (window r) w) (row τ) = 0 from Set.indicator_of_notMem ht _, mul_zero]
        exact mul_nonneg (event_nn _ _) (event_nn _ _)
    · rw [show event (cell B z ∩ plus) (row σ) = 0 from Set.indicator_of_notMem hs _, zero_mul]
      exact mul_nonneg (event_nn _ _) (event_nn _ _)

  have q_mono {β : ℝ} (hb : 0 ≤ β) (r : ℕ) : Monotone (q β r) := by
    intro z w hzw
    unfold q
    exact (div_le_div_iff₀ (cell_pos _ _ _) (cell_pos _ _ _)).mpr
      (cell_compare (le_refl r) hb (Finset.Subset.refl _) z w hzw |>.trans_eq (mul_comm _ _))

  have prob_cylinder (β : ℝ) (n : ℕ) (S : Finset ℤ) (ξ : LineConfiguration) :
      prob β n (lineCylinder S ξ) = boxCylinderProbability β n S ξ := by
    classical
    unfold prob avg boxCylinderProbability
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    unfold row
    split
    · next h => unfold event; rw [Set.indicator_of_mem h, mul_one]
    · next h => unfold event; rw [Set.indicator_of_notMem h, mul_zero]

  have represent (A : Finset {i : ℤ // i ≠ 0}) (z : ↥A → Bool) :
      ∃ (S : Finset ℤ) (ξ : LineConfiguration), lineCylinder S ξ = cell A z ∧
        lineCylinder (insert 0 S) ξ = cell A z ∩ plus := by
    classical
    let S := A.image (fun i => i.val)
    let ξ : LineConfiguration := fun j => if hj : j ≠ 0 then
      if h : (⟨j,hj⟩ : {i : ℤ // i ≠ 0}) ∈ A then z ⟨_,h⟩ else true else true
    have he : lineCylinder S ξ = cell A z := by
      ext σ
      constructor
      · intro h
        funext i
        have hh := h i.val.val (Finset.mem_image_of_mem (fun j => j.val) i.property)
        change σ i.val.val = z i
        simpa [ξ, i.val.property, i.property] using hh
      · intro h j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        have hh : σ i.val = z ⟨i, hi⟩ := congrFun h ⟨i, hi⟩
        simpa [ξ, i.property, hi] using hh
    refine ⟨S, ξ, he, ?_⟩
    rw [← he]
    ext σ
    simp [lineCylinder, ξ, plus, and_comm]

  let p (ν : Measure LineConfiguration) (A : Finset {i : ℤ // i ≠ 0}) (η : ExteriorConfiguration) :=
    ν.real (cell A (A.restrict η) ∩ plus) / ν.real (cell A (A.restrict η))

  have prob_lim (S : Finset ℤ) (ξ : LineConfiguration) :
      Tendsto (fun n => prob β n (lineCylinder S ξ)) atTop (𝓝 (ν.real (lineCylinder S ξ))) := by
    simp only [prob_cylinder]
    exact hlim S ξ

  have cell_lim (A : Finset {i : ℤ // i ≠ 0}) (z : ↥A → Bool) :
      Tendsto (fun n => prob β n (cell A z)) atTop (𝓝 (ν.real (cell A z))) := by
    obtain ⟨S, ξ, he, _⟩ := represent A z
    rw [← he]
    exact prob_lim _ _

  have origin_lim : Tendsto (fun n => prob β n plus) atTop (𝓝 (ν.real plus)) := by
    have he : plus = lineCylinder {0} (fun _ => true) := by ext σ; simp [plus, lineCylinder]
    rw [he]
    exact prob_lim _ _

  /- An upper bound uniform over every finite extension of the observed window. -/
  have upper_bound (hb : 0 ≤ β) {r : ℕ} {B : Finset {i : ℤ // i ≠ 0}} (hB : window r ⊆ B)
      (η ξ : ExteriorConfiguration) (he : ∀ i ∈ window r, η i = ξ i) :
      p ν B η ≤ q β r ((window r).restrict ξ) := by
    obtain ⟨S, τ, _, hplus⟩ := represent B (B.restrict η)
    have hl : Tendsto (fun n => prob β n (cell B (B.restrict η) ∩ plus)) atTop
        (𝓝 (ν.real (cell B (B.restrict η) ∩ plus))) := by
      rw [← hplus]
      exact prob_lim _ _
    have hp : 0 < ν.real (cell B (B.restrict η)) :=
      (ratio_bounds hb hlim (p ν) (fun _ _ => rfl) B η).1
    unfold p q
    apply (div_le_div_iff₀ hp (cell_pos _ _ _)).mpr
    rw [mul_comm (prob _ _ (_ ∩ plus))]
    apply le_of_tendsto_of_tendsto (hl.mul tendsto_const_nhds)
      ((cell_lim B (B.restrict η)).mul tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop r] with n hn
    exact cell_compare hn hb hB (B.restrict η) ((window r).restrict ξ)
      fun i => le_of_eq (he i.val i.property)

  let observe (A : Finset {i : ℤ // i ≠ 0}) (f : (↥A → Bool) → ℝ) (σ : LineConfiguration) :=
    f (A.restrict (exterior σ))

  have avg_observe (β : ℝ) (n : ℕ) (A : Finset {i : ℤ // i ≠ 0}) (f : (↥A → Bool) → ℝ) :
      avg β n (observe A f) = ∑ z, prob β n (cell A z) * f z := by
    classical
    simp only [prob, avg, div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Fintype.sum_eq_single (A.restrict (exterior (row σ)))]
    · have he : row σ ∈ cell A (A.restrict (exterior (row σ))) := rfl
      unfold event; rw [Set.indicator_of_mem he, mul_one]
    · intro z hz
      have he : row σ ∉ cell A z := fun h => hz (Eq.symm h)
      unfold event; rw [Set.indicator_of_notMem he, mul_zero, zero_mul]

  have avg_q (β : ℝ) (r : ℕ) :
      avg β r (observe (window r) (q β r)) = prob β r plus := by
    classical
    have he (z) : prob β r (cell (window r) z) * q β r z =
        prob β r (cell (window r) z ∩ plus) :=
      mul_div_cancel₀ _ (cell_pos β r z).ne'
    rw [avg_observe β r (window r) (q β r)]
    simp only [he]
    simp only [prob, avg, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Fintype.sum_eq_single ((window r).restrict (exterior (row σ)))]
    · have he' : row σ ∈ cell (window r) ((window r).restrict (exterior (row σ))) := rfl
      by_cases h : row σ ∈ plus
      · unfold event; rw [Set.indicator_of_mem (Set.mem_inter he' h), Set.indicator_of_mem h]
      · have h' : row σ ∉ cell (window r) ((window r).restrict (exterior (row σ))) ∩ plus :=
          fun hx => h hx.2
        unfold event; rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]
    · intro z hz
      have he' : row σ ∉ cell (window r) z ∩ plus := fun h => hz (Eq.symm h.1)
      unfold event; rw [Set.indicator_of_notMem he', mul_zero]

  have observe_int (ν : Measure LineConfiguration) [IsProbabilityMeasure ν] (A : Finset {i : ℤ // i ≠ 0})
      (f : (↥A → Bool) → ℝ) : Integrable (observe A f) ν := by
    obtain ⟨C, hC⟩ := Finite.bddAbove_range (fun z => ‖f z‖)
    have hm : Measurable (observe A f) :=
      (measurable_of_finite f).comp (A.measurable_restrict.comp measurable_exterior)
    exact Integrable.of_bound hm.aestronglyMeasurable C
      (Eventually.of_forall fun σ => hC (Set.mem_range_self (A.restrict (exterior σ))))

  have integral_observe (A : Finset {i : ℤ // i ≠ 0}) (f : (↥A → Bool) → ℝ) :
      (∫ σ, observe A f σ ∂ν) = ∑ z, ν.real (cell A z) * f z := by
    classical
    have hm (z) : MeasurableSet (cell A z) :=
      (A.measurable_restrict.comp measurable_exterior) (measurableSet_singleton z)
    have hd : Pairwise (Function.onFun Disjoint (cell A)) := by
      intro z w hzw
      refine Set.disjoint_left.mpr fun σ hz hw => hzw ?_
      exact (show A.restrict (exterior σ) = z from hz).symm.trans hw
    have he : Set.univ = ⋃ z, cell A z := by
      ext σ
      exact ⟨fun _ => Set.mem_iUnion.mpr ⟨A.restrict (exterior σ), rfl⟩, fun _ => trivial⟩
    rw [← setIntegral_univ, he,
      integral_iUnion_fintype hm hd (fun _ => (observe_int ν A f).integrableOn)]
    apply Finset.sum_congr rfl
    intro z _
    have hx : Set.EqOn (observe A f) (fun _ => f z) (cell A z) :=
      fun _ h => congrArg f h
    rw [setIntegral_congr_fun (hm z) hx, setIntegral_const, smul_eq_mul]

  have q_expectation (hb : 0 ≤ β) (r : ℕ) :
      (∫ σ, observe (window r) (q β r) σ ∂ν) ≤ prob β r plus := by
    classical
    have hl : Tendsto (fun n => avg β n (observe (window r) (q β r))) atTop
        (𝓝 (∫ σ, observe (window r) (q β r) σ ∂ν)) := by
      simp only [avg_observe, integral_observe]
      exact tendsto_finsetSum _ fun z _ =>
        (cell_lim (window r) z).mul tendsto_const_nhds
    apply le_of_tendsto hl
    filter_upwards [eventually_ge_atTop r] with n hn
    rw [← avg_q]
    apply avg_mono hn hb
    · exact fun σ => div_nonneg (prob_nn _ _ _) (prob_nn _ _ _)
    · exact fun x y h => q_mono hb r (fun i => h i.val.val)

  have p_int (A : Finset {i : ℤ // i ≠ 0}) : Integrable (fun σ => p ν A (exterior σ)) ν :=
    observe_int ν A (fun z => ν.real (cell A z ∩ plus) / ν.real (cell A z))

  have p_expectation (A : Finset {i : ℤ // i ≠ 0}) :
      (∫ σ, p ν A (exterior σ) ∂ν) = ν.real plus := by
    have h := finite_identity (p ν) (fun _ _ => rfl) (Finset.Subset.refl A) Set.univ
      MeasurableSet.univ (fun _ _ _ _ => Set.mem_univ _) (p_int A)
    rw [indicator_mass] at h
    simpa [plus] using h

  have upper_tail (hb : 0 ≤ β) (ε : ℝ) (hε : 0 < ε) (δ : ℝ≥0∞) (hδ : 0 < δ) :
      ∀ᶠ A in (atTop : Filter (Finset {i : ℤ // i ≠ 0})),
        ν {σ | ∃ B, A ⊆ B ∧ ∃ η : ExteriorConfiguration, A.restrict η = A.restrict (exterior σ) ∧
          p ν A (exterior σ) + ε < p ν B η} < δ := by
    by_cases ht : δ = ⊤
    · subst δ
      exact Eventually.of_forall fun _ => measure_lt_top _ _
    have hpos := mul_pos hε (ENNReal.toReal_pos hδ.ne' ht)
    obtain ⟨r, hr⟩ := ((origin_lim).eventually
      (gt_mem_nhds (lt_add_of_pos_right (ν.real plus) hpos))).exists
    change prob β r plus < ν.real plus + ε * δ.toReal at hr
    filter_upwards [eventually_ge_atTop (window r)] with A hA
    let F := observe (window r) (q β r)
    let G := fun σ => p ν A (exterior σ)
    have hn : 0 ≤ᵐ[ν] (fun σ => F σ - G σ) :=
      Eventually.of_forall fun σ => sub_nonneg.mpr
        (upper_bound hb hA (exterior σ) (exterior σ) (fun _ _ => rfl))
    have hi : Integrable F ν := observe_int ν _ _
    have hj : Integrable G ν := p_int A
    have hm := mul_meas_ge_le_integral_of_nonneg hn (hi.sub hj) ε
    rw [integral_sub hi hj, show (∫ σ, G σ ∂ν) = ν.real plus from p_expectation A] at hm
    have hu : (∫ σ, F σ ∂ν) ≤ prob β r plus := q_expectation hb r
    have hh : ν.real {σ | ε ≤ F σ - G σ} < δ.toReal :=
      (mul_lt_mul_iff_right₀ hε).mp (hm.trans_lt (by linarith))
    refine lt_of_le_of_lt (measure_mono ?_) ((ENNReal.toReal_lt_toReal
      (measure_ne_top ν {σ | ε ≤ F σ - G σ}) ht).mp hh)
    rintro σ ⟨B,hB,η,he,hbad⟩
    have hu' : p ν B η ≤ F σ :=
      upper_bound hb (Finset.Subset.trans hA hB) η (exterior σ)
        (fun i hi => congrFun he ⟨i,hA hi⟩)
    exact le_sub_iff_add_le.mpr ((add_comm _ _).le.trans (hbad.le.trans hu'))
  intro _p₀ ε hε δ hδ
  have hb : 0 ≤ β := by
    have hlog : 0 ≤ Real.log (1 + Real.sqrt 2) := Real.log_nonneg (by simp)
    linarith
  exact upper_tail hb ε hε δ hδ

/- A boundary bound at the two ends of the observation sequence controls
the mean effect of changing one coordinate in a row of t^4 separated sites. -/
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma row_estimate :
  ∀ (Ω I : Type) [Fintype Ω] [Fintype I] (n : ℕ) [NeZero n],
  let E := fun (w f : Ω → ℝ) => ∑ x, w x * f x
  let d := fun (P N : I → Ω → Ω) (R : Ω → ℝ) (i : I) (x : Ω) =>
    R (P i x) - R (N i x)
  let m := fun (w : Ω → ℝ) (b : Ω → Ω) (x : Ω) => ∑ y, @ite ℝ (b y = b x) (Classical.propDecidable _) (w y) 0
  let l := fun (w q : Ω → ℝ) (b : Ω → Ω) (x : Ω) => Real.log (m w b x / m q b x)
  ∀ (w q₁ q₂ : Ω → ℝ), (∀ x, 0 < w x) → (∑ x, w x) = 1 →
    (∀ x, 0 < q₁ x) → (∀ x, 0 < q₂ x) →
    ∀ a : ℕ → Ω → Ω, (∀ j : Fin n, ∀ x y, a (j.val+1) x = a (j.val+1) y →
      a j.val x = a j.val y) →
    ∀ D V M t g : ℝ, 0 < t → (Fintype.card I : ℝ) = t ^ 4 →
    0 ≤ M → M ≤ t →
    (∀ x, l w q₁ (a n) x - l w q₁ (a 0) x ≤ D * n) →
    (∀ x, l w q₂ (a n) x - l w q₂ (a 0) x ≤ D * n) →
    ∀ P N : Fin n → I → Ω → Ω,
    (∀ j, ∃ Z : I → Ω → ℝ,
      (∀ i G, E w (d (P j) (N j) G i) = E w (fun x => Z i x * G x)) ∧
      (∀ i x, d (P j) (N j) (Z i) i x ≤ V) ∧
      (∀ i k, i ≠ k → ∀ x, Z k (P j i x) = Z k (N j i x))) →
    (∀ j : Fin n, let R := fun x => l q₂ q₁ (a (j.val+1)) x - l q₂ q₁ (a j.val) x
      (∀ i x, R (N j i x) ≤ R x ∧ R x ≤ R (P j i x)) ∧
      (∀ i x, d (P j) (N j) R i x ≤ M) ∧
      (∀ i, g ≤ E w (d (P j) (N j) R i))) →
    t * g ≤ 1 + V + M * (2 * D + 4) := by
  intro Ω I hΩ hI
  classical
  let mean (w f : Ω → ℝ) : ℝ := ∑ x, w x * f x

  have mono {w f g : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (h : ∀ x, f x ≤ g x) :
      mean w f ≤ mean w g :=
    Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (hw x))

  have add (w f g : Ω → ℝ) : mean w (fun x => f x + g x) = mean w f + mean w g := by
    simp only [mean, mul_add, Finset.sum_add_distrib]

  have scale (w f : Ω → ℝ) (a : ℝ) : mean w (fun x => a * f x) = a * mean w f := by
    unfold mean
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

  have constant {w : Ω → ℝ} (hone : ∑ x, w x = 1) (a : ℝ) :
      mean w (fun _ => a) = a := by
    unfold mean; rw [← Finset.sum_mul, hone, one_mul]

  have swap {I : Type} [Fintype I] (w : Ω → ℝ) (F : I → Ω → ℝ) :
      mean w (fun x => ∑ i, F i x) = ∑ i, mean w (F i) := by
    unfold mean
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]

  have abs_log_bound (t : ℝ) : |t| ≤ t + 2 * Real.exp (-t) := by
    have he := Real.add_one_le_exp (-t)
    exact abs_le.mpr ⟨by linarith, by linarith [Real.exp_pos (-t)]⟩

  /- The sum of absolute conditional log likelihoods is controlled by the
  log likelihood of the entire configuration plus twice the number of rows. -/
  have log_sum {J : Type} [Fintype J] {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (hone : ∑ x, w x = 1)
      (L : J → Ω → ℝ) (D : ℝ) (hd : ∀ x, ∑ j, L j x ≤ D)
      (he : ∀ j, mean w (fun x => Real.exp (- L j x)) = 1) :
      ∑ j, mean w (fun x => |L j x|) ≤ D + 2 * Fintype.card J := by
    calc
      _ ≤ ∑ j, (mean w (L j) + 2) := by
        apply Finset.sum_le_sum
        intro j _
        have h := mono hw (fun x => abs_log_bound (L j x))
        rw [add, scale, he, mul_one] at h
        exact h
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← swap]
        have h := mono hw hd
        rw [constant hone] at h
        simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm _ (2 : ℝ)]
          using add_le_add_left h ((Fintype.card J : ℝ) * 2)

  have good_row {J : Type} [Fintype J] [Nonempty J] {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (hone : ∑ x, w x = 1)
      (L U : J → Ω → ℝ) (D : ℝ)
      (hL : ∀ x, ∑ j, L j x ≤ D * Fintype.card J)
      (hU : ∀ x, ∑ j, U j x ≤ D * Fintype.card J)
      (heL : ∀ j, mean w (fun x => Real.exp (- L j x)) = 1)
      (heU : ∀ j, mean w (fun x => Real.exp (- U j x)) = 1) :
      ∃ j, mean w (fun x => |L j x - U j x|) ≤ 2 * D + 4 := by
    by_contra! h
    have h₁ := log_sum hw hone L _ hL heL
    have h₂ := log_sum hw hone U _ hU heU
    have hh : ∑ _j : J, (2 * D + 4) <
        ∑ j, (mean w (fun x => |L j x|) + mean w (fun x => |U j x|)) := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty ?_
      intro j _
      rw [← add]
      exact (h j).trans_le (mono hw fun x => abs_sub _ _)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib] at hh
    linarith

  let clip (K a : ℝ) := max (-K) (min K a)

  have clip_mono (K : ℝ) : Monotone (clip K) :=
    fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

  have clip_abs {K : ℝ} (hK : 0 ≤ K) (a : ℝ) : |clip K a| ≤ K :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

  have clip_fixed {K a : ℝ} (h : |a| ≤ K) : clip K a = a := by
    unfold clip; rw [min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

  have clip_loss {a b x M t : ℝ} (ht : 0 < t) (hM : 0 ≤ M) (h : b ≤ a)
      (hd : a - b ≤ M) (hx : b ≤ x ∧ x ≤ a) :
      t * (a - b) ≤ t * (clip (t+M) a - clip (t+M) b) + M * |x| := by
    by_cases hh : |x| ≤ t
    · have ha : |a| ≤ t+M := abs_le.mpr ⟨by linarith [(abs_le.mp hh).1],
        by linarith [(abs_le.mp hh).2]⟩
      have hb : |b| ≤ t+M := abs_le.mpr ⟨by linarith [(abs_le.mp hh).1],
        by linarith [(abs_le.mp hh).2]⟩
      rw [clip_fixed ha, clip_fixed hb]
      exact le_add_of_nonneg_right (mul_nonneg hM (abs_nonneg _))
    · have hm := clip_mono (t+M) h
      apply le_add_of_nonneg_of_le (mul_nonneg ht.le (sub_nonneg.mpr hm))
      exact (mul_le_mul_of_nonneg_left hd ht.le).trans
        ((mul_comm t M).le.trans (mul_le_mul_of_nonneg_left (le_of_not_ge hh) hM))

  /- The change of a function between the two assignments at a site. -/
  let diff (P N : I → Ω → Ω) (R : Ω → ℝ) (i : I) (x : Ω) :=
    R (P i x) - R (N i x)

  have mean_loss {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
      (P N : I → Ω → Ω) (R : Ω → ℝ) (M t : ℝ) (ht : 0 < t) (hM : 0 ≤ M)
      (hh : ∀ i x, R (N i x) ≤ R x ∧ R x ≤ R (P i x))
      (hd : ∀ i x, diff P N R i x ≤ M) (i : I) :
      t * mean w (diff P N R i) ≤
        t * mean w (diff P N (clip (t+M) ∘ R) i) + M * mean w (fun x => |R x|) := by
    rw [← scale, ← scale, ← scale, ← add]
    exact mono hw fun x => clip_loss ht hM ((hh i x).1.trans (hh i x).2) (hd i x) (hh i x)

  have clipped_score {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (hone : ∑ x, w x = 1)
      (S R : Ω → ℝ) (V M t : ℝ) (ht : 0 < t) (hM : 0 ≤ M) (hMt : M ≤ t)
      (hv : mean w (fun x => S x ^ 2) ≤ V * t ^ 4) :
      t * mean w (fun x => S x * clip (t+M) (R x)) ≤ (1+V) * t ^ 4 := by
    have hp (x : Ω) : t * (S x * clip (t+M) (R x)) ≤ t ^ 4 + S x ^ 2 := by
      have hc : |clip (t+M) (R x)| ≤ 2*t :=
        (clip_abs (add_nonneg ht.le hM) _).trans (by linarith)
      have h := mul_le_mul_of_nonneg_left hc (abs_nonneg (S x))
      rw [← abs_mul] at h
      have h' := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) ht.le
      nlinarith [sq_nonneg (t^2 - |S x|), sq_abs (S x)]
    have he := mono hw hp
    rw [scale, add, constant hone] at he
    linarith

  /- A deterministic mean gap g controlled by each of the expected spin
  differences has an explicit upper bound of order one over t for t^4 sites. -/
  have gap_bound {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (hone : ∑ x, w x = 1)
      (P N : I → Ω → Ω) (R S : Ω → ℝ) (g V M C t : ℝ)
      (ht : 0 < t) (hcard : (Fintype.card I : ℝ) = t ^ 4)
      (hM : 0 ≤ M) (hMt : M ≤ t)
      (hR : mean w (fun x => |R x|) ≤ C)
      (hh : ∀ i x, R (N i x) ≤ R x ∧ R x ≤ R (P i x))
      (hd : ∀ i x, diff P N R i x ≤ M)
      (hv : mean w (fun x => S x ^ 2) ≤ V * t ^ 4)
      (hs : ∀ G, (∑ i, mean w (diff P N G i)) = mean w (fun x => S x * G x))
      (hg : ∀ i, g ≤ mean w (diff P N R i)) :
      t * g ≤ 1 + V + M * C := by
    let G := clip (t+M) ∘ R
    have hb (i : I) : t * g ≤ t * mean w (diff P N G i) + M * C := by
      have hi := mean_loss hw P N R M t ht hM hh hd i
      exact (mul_le_mul_of_nonneg_left (hg i) ht.le).trans
        (hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hR hM)))
    have ha := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
    rw [Finset.sum_const, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, nsmul_eq_mul, hcard, ← Finset.mul_sum, hs] at ha
    have hsc : t * mean w (fun x => S x * G x) ≤ (1+V) * t ^ 4 :=
      clipped_score hw hone S R V M t ht hM hMt hv
    apply (mul_le_mul_iff_right₀ (pow_pos ht 4)).mp
    linarith

  have residual_bound {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (hone : ∑ x, w x = 1)
      (P N : I → Ω → Ω) (Z : I → Ω → ℝ) (V : ℝ)
      (hs : ∀ i G, mean w (diff P N G i) = mean w (fun x => Z i x * G x))
      (hz : ∀ i x, diff P N (Z i) i x ≤ V)
      (hi : ∀ i k, i ≠ k → ∀ x, Z k (P i x) = Z k (N i x)) :
      let S := fun x => ∑ i, Z i x
      (∀ G, (∑ i, mean w (diff P N G i)) = mean w (fun x => S x * G x)) ∧
      mean w (fun x => S x ^ 2) ≤ V * Fintype.card I := by
    classical
    intro S
    have he (G) : (∑ i, mean w (diff P N G i)) = mean w (fun x => S x * G x) := by
      simp only [hs, S, Finset.sum_mul, swap]
    refine ⟨he, ?_⟩
    simp only [sq, ← he]
    calc
      _ ≤ ∑ _i : I, V := by
        apply Finset.sum_le_sum
        intro i _
        rw [← constant hone V]
        apply mono hw
        intro x
        simp only [diff, S, ← Finset.sum_sub_distrib]
        rw [Fintype.sum_eq_single i]
        · exact hz i x
        · exact fun k hk => sub_eq_zero.mpr (hi i k (Ne.symm hk) x)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

  let mass (w : Ω → ℝ) (a : Ω → Ω) (x : Ω) :=
    ∑ y, if a y = a x then w y else 0

  have mass_pos {w : Ω → ℝ} (hw : ∀ x, 0 < w x) (a : Ω → Ω) (x : Ω) :
      0 < mass w a x := by
    classical
    unfold mass
    apply Finset.sum_pos'
    · intro y _
      split
      · exact (hw y).le
      · exact le_rfl
    · exact ⟨x, Finset.mem_univ _, by simpa using hw x⟩

  have mass_eq (w : Ω → ℝ) (a : Ω → Ω) {x y : Ω} (h : a x = a y) :
      mass w a x = mass w a y := by
    unfold mass
    rw [h]

  have exchange {w : Ω → ℝ} (hw : ∀ x, 0 < w x) (q : Ω → ℝ) (a : Ω → Ω)
      (f : Ω → ℝ) (hf : ∀ x y, a x = a y → f x = f y) :
      mean w (fun x => mass q a x / mass w a x * f x) = mean q f := by
    classical
    have hh (x : Ω) : w x * (mass q a x / mass w a x * f x) =
        ∑ y, if a y = a x then w x * (q y / mass w a x * f x) else 0 := by
      conv_lhs => arg 2; arg 1; arg 1; unfold mass
      rw [Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by split <;> simp
    unfold mean
    simp_rw [hh]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    calc
      _ = ∑ x, (if a x = a y then w x else 0) * (q y / mass w a y * f y) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases h : a x = a y
        · rw [if_pos h.symm, if_pos h, mass_eq w a h, hf _ _ h]
        · rw [if_neg (Ne.symm h), if_neg h, zero_mul]
      _ = _ := by
        rw [← Finset.sum_mul]
        change mass w a y * (q y / mass w a y * f y) = q y * f y
        rw [← mul_assoc, mul_div_cancel₀ _ (mass_pos hw a y).ne']

  let logRatio (w q : Ω → ℝ) (a : Ω → Ω) (x : Ω) :=
    Real.log (mass w a x / mass q a x)

  have increment_exp {w q : Ω → ℝ} (hw : ∀ x, 0 < w x) (hq : ∀ x, 0 < q x)
      (hone : ∑ x, w x = 1) (a b : Ω → Ω) (hab : ∀ x y, b x = b y → a x = a y) :
      mean w (fun x => Real.exp (-(logRatio w q b x - logRatio w q a x))) = 1 := by
    let f := fun x => mass w a x / mass q a x
    have he (x) : Real.exp (-(logRatio w q b x - logRatio w q a x)) =
        mass q b x / mass w b x * f x := by
      unfold logRatio
      rw [neg_sub, Real.exp_sub,
        Real.exp_log (div_pos (mass_pos hw a x) (mass_pos hq a x)),
        Real.exp_log (div_pos (mass_pos hw b x) (mass_pos hq b x)),
        div_eq_mul_inv _ (_ / _), inv_div, mul_comm]
    have hf (x y) (h : b x = b y) : f x = f y := by
      unfold f
      rw [mass_eq w a (hab x y h), mass_eq q a (hab x y h)]
    simp_rw [he]
    rw [exchange hw q b f hf]
    have hh := exchange hq w a (fun _ => 1) (fun _ _ _ => rfl)
    simpa only [mul_one, constant hone] using hh

  let inc (w q : Ω → ℝ) (a : ℕ → Ω → Ω) (j : ℕ) (x : Ω) :=
    logRatio w q (a (j+1)) x - logRatio w q (a j) x

  have telescope_bound {n : ℕ} (w q : Ω → ℝ)
      (a : ℕ → Ω → Ω) (D : ℝ)
      (h : ∀ x, logRatio w q (a n) x - logRatio w q (a 0) x ≤ D * n)
      (x : Ω) : ∑ j : Fin n, inc w q a j.val x ≤ D * Fintype.card (Fin n) := by
    unfold inc
    rw [← Finset.sum_range (fun j => logRatio w q (a (j+1)) x - logRatio w q (a j) x),
      Finset.sum_range_sub (fun j => logRatio w q (a j) x), Fintype.card_fin]
    exact h x

  have cancel_inc {w q₁ q₂ : Ω → ℝ} (hw : ∀ x, 0 < w x)
      (hq₁ : ∀ x, 0 < q₁ x) (hq₂ : ∀ x, 0 < q₂ x)
      (a : ℕ → Ω → Ω) (j : ℕ) (x : Ω) :
      inc w q₁ a j x - inc w q₂ a j x = inc q₂ q₁ a j x := by
    unfold inc logRatio
    simp only [Real.log_div (mass_pos hw _ _).ne' (mass_pos hq₁ _ _).ne',
      Real.log_div (mass_pos hw _ _).ne' (mass_pos hq₂ _ _).ne',
      Real.log_div (mass_pos hq₂ _ _).ne' (mass_pos hq₁ _ _).ne']
    ring

  /- Two comparison laws on a common space. The reference law is arbitrary
  provided its two endpoint likelihood ratios have a boundary-order bound. -/
  have row_gap {n : ℕ} [NeZero n] {w q₁ q₂ : Ω → ℝ}
      (hw : ∀ x, 0 < w x) (hone : ∑ x, w x = 1)
      (hq₁ : ∀ x, 0 < q₁ x) (hq₂ : ∀ x, 0 < q₂ x)
      (a : ℕ → Ω → Ω) (ha : ∀ j : Fin n, ∀ x y, a (j.val+1) x = a (j.val+1) y →
        a j.val x = a j.val y)
      (D V M t g : ℝ) (ht : 0 < t) (hcard : (Fintype.card I : ℝ) = t ^ 4)
      (hM : 0 ≤ M) (hMt : M ≤ t)
      (h₁ : ∀ x, logRatio w q₁ (a n) x - logRatio w q₁ (a 0) x ≤ D * n)
      (h₂ : ∀ x, logRatio w q₂ (a n) x - logRatio w q₂ (a 0) x ≤ D * n)
      (P N : Fin n → I → Ω → Ω)
      (hs : ∀ j, ∃ Z : I → Ω → ℝ,
        (∀ i G, mean w (diff (P j) (N j) G i) = mean w (fun x => Z i x * G x)) ∧
        (∀ i x, diff (P j) (N j) (Z i) i x ≤ V) ∧
        (∀ i k, i ≠ k → ∀ x, Z k (P j i x) = Z k (N j i x)))
      (hr : ∀ j : Fin n, let R := inc q₂ q₁ a j.val
        (∀ i x, R (N j i x) ≤ R x ∧ R x ≤ R (P j i x)) ∧
        (∀ i x, diff (P j) (N j) R i x ≤ M) ∧
        (∀ i, g ≤ mean w (diff (P j) (N j) R i))) :
      t * g ≤ 1 + V + M * (2 * D + 4) := by
    let L := fun j : Fin n => inc w q₁ a j.val
    let U := fun j : Fin n => inc w q₂ a j.val
    have hw' := fun x => (hw x).le
    obtain ⟨j,hj⟩ := good_row hw' hone L U D (telescope_bound w q₁ a D h₁)
      (telescope_bound w q₂ a D h₂)
      (fun j => increment_exp hw hq₁ hone _ _ (ha j))
      (fun j => increment_exp hw hq₂ hone _ _ (ha j))
    obtain ⟨Z,hZ,hV,hI⟩ := hs j
    obtain ⟨he,hv⟩ := residual_bound hw' hone (P j) (N j) Z V hZ hV hI
    rw [hcard] at hv
    have heq (x) : L j x - U j x = inc q₂ q₁ a j.val x := cancel_inc hw hq₁ hq₂ a j.val x
    simp_rw [heq] at hj
    obtain ⟨hh,hd,hg⟩ := hr j
    exact gap_bound hw' hone (P j) (N j) (inc q₂ q₁ a j.val)
      (fun x => ∑ i, Z i x) g V M _ t ht hcard hM hMt hj hh hd hv he hg
  intro n hn E d m l w q₁ q₂ hw hone hq₁ hq₂ a ha D V M t g ht hc hM hMt h₁ h₂ P N hs hr
  exact row_gap hw hone hq₁ hq₂ a ha D V M t g ht hc hM hMt h₁ h₂ P N hs hr

lemma tail_bound {ν : Measure LineConfiguration} [IsProbabilityMeasure ν]
    {F : LineConfiguration → ℝ} (hi : Integrable F ν) (hn : ∀ σ, 0 ≤ F σ)
    (ε : ℝ) (D : Set LineConfiguration) (hd : ∀ σ ∈ D, ε ≤ F σ) (hε : 0 < ε) :
    ε * ν.real D ≤ ∫ σ, F σ ∂ν := by
  have hh : D ⊆ {σ | ε ≤ F σ} := hd
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hh) hε.le).trans
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hn) hi ε)

set_option maxHeartbeats 320000 in
lemma lower_done (h₂ : H1) (h₃ : H2) :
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
            p B η + ε < p A (exterior σ)} < δ := by
  intro β hb ν hν hlim p ε hε δ hδ
  have hβ : 0 ≤ β := by
    have hh : 0 ≤ Real.log (1 + Real.sqrt 2) := Real.log_nonneg (by simp)
    linarith
  by_cases ht : δ = ⊤
  · subst δ
    exact Eventually.of_forall fun _ => measure_lt_top _ _
  let M := 16 * β
  let V := 2 + 2 * Real.exp (8 * β)
  let D := 96 * β
  let C := 1 + V + M * (2 * D + 4)
  have heδ := mul_pos hε (ENNReal.toReal_pos hδ.ne' ht)
  obtain ⟨k,hk⟩ := exists_nat_gt (max M (C / (ε * δ.toReal)))
  have hM : 0 ≤ M := mul_nonneg (by norm_num) hβ
  have hMt : M ≤ (k : ℝ) := (le_max_left _ _).trans hk.le
  have hk' : (0 : ℝ) < k := (hM.trans (le_max_left _ _)).trans_lt hk
  have hkn : 0 < k := by exact_mod_cast hk'
  have hc : C < k * (ε * δ.toReal) :=
    (div_lt_iff₀ heδ).mp ((le_max_right _ _).trans_lt hk)
  let u := k ^ 4
  let r := u + 1
  let n := 2*u + 1
  let Ω := BoxConfiguration r
  let I := Fin u
  let x₀ := fun i : I => 2 * (i.val : ℤ) - u + 1
  let y₀ := fun j : Fin n => (j.val : ℤ) - u
  let setSpin := fun (b : Bool) (j : Fin n) (i : I) (x : Ω) (z : ↥(box r)) =>
    if z.val = (x₀ i, y₀ j) then b else x z
  let P := setSpin true
  let N := setSpin false
  let a := fun (v : ℕ) (x : Ω) (z : ↥(box r)) =>
    if z.val.2 < (v : ℤ) - u then x z else true
  let q₁ := fun x : Ω => boltzmannWeight β (fun z : ↥(box r) => !(x z))
  let q₂ := fun x : Ω => boltzmannWeight β x
  let paint := fun (i : I) (σ : LineConfiguration) (z : ↥(box r)) => σ (z.val.1 - x₀ i)
  let W := (Finset.Icc (-(2 * (r : ℤ))) (2 * (r : ℤ))).subtype (· ≠ 0)
  let hn : NeZero n := ⟨by unfold n; omega⟩
  have hcard : (Fintype.card I : ℝ) = (k : ℝ)^4 := by simp [I, u]
  have ha (j : Fin n) (x y : Ω) (h : a (j.val+1) x = a (j.val+1) y) :
      a j.val x = a j.val y := by
    funext z
    by_cases hz : z.val.2 < (j.val : ℤ) - u
    · have h' : z.val.2 < ((j.val+1 : ℕ) : ℤ) - u := by omega
      have hh := congrFun h z
      unfold a at hh ⊢
      rw [if_pos h', if_pos h'] at hh
      rw [if_pos hz, if_pos hz]
      exact hh
    · simp [a, hz]
  have hq₁ (x) : 0 < q₁ x := Real.exp_pos _
  have hq₂ (x) : 0 < q₂ x := Real.exp_pos _
  obtain ⟨w, hw, hw', hq, hq', hrow, hs⟩ := h₂ β hβ ν hlim k hkn
  filter_upwards [eventually_ge_atTop W] with A hA
  let Bads := {σ : LineConfiguration | ∃ B, A ⊆ B ∧ ∃ η : ExteriorConfiguration,
    A.restrict η = A.restrict (exterior σ) ∧ p B η + ε < p A (exterior σ)}
  have bound : k * (ε * ν.real Bads) ≤ C := by
    refine row_estimate Ω I n w q₁ q₂ hw hw' hq₁ hq₂ a ha D V M k (ε * ν.real Bads)
      hk' hcard hM hMt hq hq' P N hs ?_
    intro j R
    obtain ⟨hmono, hmax, hdep, hpin⟩ := h₃ β hβ ν hlim k hkn j
    refine ⟨hmono, hmax, ?_⟩
    intro i
    let F := fun x => R (P j i x) - R (N j i x)
    obtain ⟨hi, he⟩ := hrow j i F (hdep i)
    refine le_trans ?_ he.le
    apply tail_bound hi _ ε Bads _ hε
    · intro σ
      have hh := hmono i (paint i σ)
      exact sub_nonneg.mpr (hh.1.trans hh.2)
    · rintro σ ⟨B,hB,η,hη,hbad⟩
      exact (le_sub_iff_add_le.mpr ((add_comm _ _).le.trans hbad.le)).trans
        (hpin i σ A hA B hB η hη)
  have hδ' := (mul_lt_mul_iff_right₀ hk').mp (bound.trans_lt hc)
  exact (ENNReal.toReal_lt_toReal (measure_ne_top ν Bads) ht).mp
    ((mul_lt_mul_iff_right₀ hε).mp hδ')

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1802_02059.main := by
  intro hmarg hgeom
  have h₁ := upper_done
  have h₂ := lower_done hmarg hgeom
  intro β hβ ν hν hlim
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

end OMA.R_arxiv_1802_02059_R1
end
