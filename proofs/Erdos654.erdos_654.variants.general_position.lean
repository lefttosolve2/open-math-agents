import FormalConjectures.ErdosProblems.«654»
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Geometry.Euclidean.Circumcenter
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.Compact

-- Ported from the solved-conjectures collection (Cinna Davis and GPT-6.2 Astra; MIT License,
-- Copyright (c) 2026 Repository contributors): Erdős’s one-third pinned-distance conjecture
-- (general-position case: no three points collinear, arbitrary circle multiplicities).
-- Result page: https://github.com/1337isnot1337/solved-conjectures/tree/54b1ba4fdea0d6164e42e86054d998f681f53223/results/erdos-general-position-pinned-distances
-- Lean source: lean/Conjectures/ErdosPinnedDistance.lean and its 21 imported project modules
-- (ErdosPinnedDistances, ErdosPinnedDistanceQuadruples, ... ErdosPinnedDistanceSequence; same commit),
-- theorem ErdosPinnedDistances.erdos_1987_general_position, adapted to the pinned Mathlib and bridged to this statement.
-- Credits: the Solved Conjectures research team in Cinna Davis’s repository developed the general-position proof
-- and its Lean formalization; independent project reviewers checked the written argument (see the result page).
-- Conjecture: P. Erdős, Some combinatorial and metric problems in geometry, Intuitive geometry (Siófok, 1985),
-- 1987, 167-177; P. Erdős and J. Pach, Variations on the theme of repeated distances, Combinatorica 10 (1990),
-- 261-269; https://www.erdosproblems.com/654

namespace OMA.Port

-- module Conjectures.ErdosPinnedDistances
/- Finite counting and stability for Erdős's one-third pinned-distance problem. -/

namespace ErdosPinnedDistances

open Finset AffineSubspace
open scoped BigOperators

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable section
open Classical

def radii (P : Finset Plane) (x : Plane) := (P.erase x).image (dist x)

def pinnedCount (P : Finset Plane) (x : Plane) := (radii P x).card

def fiber (P : Finset Plane) (x : Plane) (r : ℝ) :=
  (P.erase x).filter (fun y => dist x y = r)

def NoThreeCollinear (P : Finset Plane) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c →
    ¬ Collinear ℝ ({a, b, c} : Set Plane)

def NoFourCocircular (P : Finset Plane) : Prop :=
  ∀ (c : Plane) (r : ℝ), (P.filter (fun p => dist c p = r)).card ≤ 3

/-- A fixed ordered pair of distinct bases has at most two equidistant pins. -/
theorem bisector_card_le_two {P : Finset Plane} (h : NoThreeCollinear P)
    {a b : Plane} (hab : a ≠ b) :
    (P.filter (fun x => dist x a = dist x b)).card ≤ 2 := by
  let L := perpBisector a b
  have hL : L.direction ≠ ⊤ := by
    rw [Ne, AffineSubspace.direction_eq_top_iff_of_nonempty perpBisector_nonempty]
    exact mt perpBisector_eq_top.mp hab
  have hd := Submodule.finrank_lt hL
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  rw [hdim] at hd
  have hc : Collinear ℝ (L : Set Plane) := by
    rw [collinear_iff_finrank_le_one, ← L.direction_eq_vectorSpan]
    omega
  by_contra! H
  obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩ := Finset.two_lt_card_iff.mp H
  simp only [mem_filter] at hu hv hw
  apply h u hu.1 v hv.1 w hw.1 huv huw hvw
  apply hc.subset
  exact Set.insert_subset (mem_perpBisector_iff_dist_eq.mpr hu.2)
    (Set.insert_subset (mem_perpBisector_iff_dist_eq.mpr hv.2)
      (Set.singleton_subset_iff.mpr (mem_perpBisector_iff_dist_eq.mpr hw.2)))

theorem sum_fiber_card (P : Finset Plane) (x : Plane) :
    ∑ r ∈ radii P x, (fiber P x r).card = (P.erase x).card :=
  (card_eq_sum_card_image (dist x) (P.erase x)).symm

/-- Sum a statistic once per base by first grouping bases by their distance. -/
private theorem group_by_radius (P : Finset Plane) (x : Plane) (f : ℝ → ℝ) :
    ∑ r ∈ radii P x, ((fiber P x r).card : ℝ) * f r =
      ∑ a ∈ P.erase x, f (dist x a) := by
  calc
    _ = ∑ r ∈ radii P x, ∑ a ∈ fiber P x r, f (dist x a) := by
      apply sum_congr rfl
      intro r _
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl (fun a ha => congrArg f (mem_filter.mp ha).2.symm)
    _ = _ := sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem (dist x) ha) _

/-- Centered ordered isosceles triangles, counted first by pin and then by base pair. -/
theorem isosceles_double_count (P : Finset Plane) :
    ∑ x ∈ P, ∑ r ∈ radii P x, ((fiber P x r).card : ℝ) * ((fiber P x r).card - 1 : ℝ) =
      ∑ a ∈ P, ∑ b ∈ P.erase a, ((P.filter (fun x => dist x a = dist x b)).card : ℝ) := by
  let I (x a b : Plane) : ℝ := if b ≠ a ∧ dist x b = dist x a then 1 else 0
  have atBase (x a : Plane) (ha : a ∈ P.erase x) :
      ((fiber P x (dist x a)).card : ℝ) - 1 = ∑ b ∈ P, I x a b := by
    have hm : a ∈ fiber P x (dist x a) := mem_filter.mpr ⟨ha, rfl⟩
    have he : (fiber P x (dist x a)).erase a =
        P.filter (fun b => b ≠ a ∧ dist x b = dist x a) := by
      ext b
      simp only [fiber, mem_erase, mem_filter]
      by_cases hb : b = x
      · subst b
        simp
      · tauto
    have H := congrArg (fun s : Finset Plane => (s.card : ℝ)) he
    rw [card_erase_of_mem hm, Nat.cast_sub (card_pos.mpr ⟨a, hm⟩), Nat.cast_one] at H
    simpa [I, Finset.sum_boole] using H
  have atPin (x : Plane) :
      ∑ r ∈ radii P x, ((fiber P x r).card : ℝ) * ((fiber P x r).card - 1 : ℝ) =
        ∑ a ∈ P, ∑ b ∈ P, I x a b := by
    rw [group_by_radius P x (fun r => ((fiber P x r).card : ℝ) - 1)]
    rw [sum_congr rfl (fun a ha => atBase x a ha)]
    apply sum_erase
    simp [I, ne_comm]
  simp_rw [atPin]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  have hz : ∑ x ∈ P, I x a a = 0 := by simp [I]
  rw [← sum_erase P hz]
  apply sum_congr rfl
  intro b hb
  have hne : b ≠ a := (mem_erase.mp hb).1
  simp only [I, Finset.sum_boole]
  congr 2
  ext x
  simp only [mem_filter]
  tauto

def totalCount (P : Finset Plane) : ℝ := ∑ x ∈ P, (pinnedCount P x : ℝ)

def pairMass (P : Finset Plane) : ℝ := (P.card : ℝ) * (P.card - 1 : ℝ)

/-- Ordered pin–base pairs whose radius class does not have exactly three sites. -/
def exceptionalPairs (P : Finset Plane) : ℝ :=
  ∑ x ∈ P, ∑ a ∈ P.erase x, if (fiber P x (dist x a)).card = 3 then 0 else 1

private theorem erase_card_real {P : Finset Plane} {x : Plane} (hx : x ∈ P) :
    ((P.erase x).card : ℝ) = (P.card : ℝ) - 1 := by
  rw [card_erase_of_mem hx, Nat.cast_sub (card_pos.mpr ⟨x, hx⟩), Nat.cast_one]

theorem fiber_mass (P : Finset Plane) :
    ∑ x ∈ P, ∑ r ∈ radii P x, ((fiber P x r).card : ℝ) = pairMass P := by
  calc
    _ = ∑ x ∈ P, ((P.card : ℝ) - 1) := by
      apply sum_congr rfl
      intro x hx
      rw [← Nat.cast_sum, sum_fiber_card, erase_card_real hx]
    _ = _ := by simp [pairMass]; ring

theorem isosceles_le {P : Finset Plane} (h : NoThreeCollinear P) :
    ∑ x ∈ P, ∑ r ∈ radii P x, ((fiber P x r).card : ℝ) * ((fiber P x r).card - 1 : ℝ) ≤
      2 * pairMass P := by
  rw [isosceles_double_count]
  calc
    _ ≤ ∑ a ∈ P, ∑ _b ∈ P.erase a, (2 : ℝ) := by
      gcongr with a ha b hb
      exact_mod_cast bisector_card_le_two h (mem_erase.mp hb).1.symm
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul]
      rw [sum_congr rfl (fun a ha => congrArg (· * (2 : ℝ)) (erase_card_real ha))]
      simp [pairMass]
      ring

/-- The quadratic stability inequality in the no-three-collinear proof. -/
theorem squared_defect_le {P : Finset Plane} (h : NoThreeCollinear P) :
    ∑ x ∈ P, ∑ r ∈ radii P x, ((fiber P x r).card - 3 : ℝ)^2 ≤
      9 * totalCount P - 3 * pairMass P := by
  have hpoly (t : ℝ) : (t-3)^2 = t*(t-1) - 5*t + 9 := by ring
  simp_rw [hpoly, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  simp only [sum_const, nsmul_eq_mul]
  rw [fiber_mass]
  have hc : ∑ x ∈ P, ((radii P x).card : ℝ) * 9 = totalCount P * 9 := by
    rw [← sum_mul]; rfl
  rw [hc]
  linarith [isosceles_le h]

private theorem bad_weight_sq (t : ℕ) :
    (t : ℝ) * (if t = 3 then 0 else 1) ≤ 4 * ((t : ℝ)-3)^2 := by
  rcases le_or_gt t 3 with h | h
  · interval_cases t <;> norm_num
  · have ht : (4 : ℝ) ≤ t := by exact_mod_cast h
    simp [Nat.ne_of_gt h]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show (0 : ℝ) ≤ 4 * t - 9 by linarith)]

theorem exceptionalPairs_le_of_noThree {P : Finset Plane} (h : NoThreeCollinear P) :
    exceptionalPairs P ≤ 12 * (3 * totalCount P - pairMass P) := by
  unfold exceptionalPairs
  calc
    _ = ∑ x ∈ P, ∑ r ∈ radii P x, ((fiber P x r).card : ℝ) *
        (if (fiber P x r).card = 3 then 0 else 1) := by
      apply sum_congr rfl
      intro x _
      exact (group_by_radius P x (fun r => if (fiber P x r).card = 3 then 0 else 1)).symm
    _ ≤ ∑ x ∈ P, ∑ r ∈ radii P x, 4 * ((fiber P x r).card - 3 : ℝ)^2 := by
      apply sum_le_sum fun x _ => sum_le_sum fun r _ => ?_
      exact bad_weight_sq _
    _ ≤ _ := by
      simp_rw [← mul_sum]
      linarith [squared_defect_le h]

theorem fiber_card_le_three {P : Finset Plane} (h : NoFourCocircular P) (x : Plane) (r : ℝ) :
    (fiber P x r).card ≤ 3 := by
  exact (card_le_card (filter_subset_filter _ (erase_subset x P))).trans (h x r)

theorem exceptionalPairs_le_of_noFour {P : Finset Plane} (h : NoFourCocircular P) :
    exceptionalPairs P ≤ 2 * (3 * totalCount P - pairMass P) := by
  unfold exceptionalPairs
  calc
    _ = ∑ x ∈ P, ∑ r ∈ radii P x, ((fiber P x r).card : ℝ) *
        (if (fiber P x r).card = 3 then 0 else 1) := by
      apply sum_congr rfl
      intro x _
      exact (group_by_radius P x (fun r => if (fiber P x r).card = 3 then 0 else 1)).symm
    _ ≤ ∑ x ∈ P, ∑ r ∈ radii P x, (6 - 2 * ((fiber P x r).card : ℝ)) := by
      gcongr with x hx r hr
      generalize ht : (fiber P x r).card = t
      have hle := ht ▸ fiber_card_le_three h x r
      interval_cases t <;> norm_num
    _ = _ := by
      simp_rw [sum_sub_distrib, ← mul_sum]
      simp only [sum_const, nsmul_eq_mul]
      rw [fiber_mass, ← sum_mul]
      change totalCount P * 6 - 2 * pairMass P = _
      ring

theorem finite_one_third {P : Finset Plane} (h : NoThreeCollinear P ∨ NoFourCocircular P) :
    pairMass P ≤ 3 * totalCount P := by
  have h0 : 0 ≤ exceptionalPairs P := by
    unfold exceptionalPairs
    exact sum_nonneg fun x _ => sum_nonneg fun a _ => by split <;> norm_num
  rcases h with h | h
  · linarith [exceptionalPairs_le_of_noThree h]
  · linarith [exceptionalPairs_le_of_noFour h]

/-- Number of pin–radius classes of a specified size. -/
def classCount (P : Finset Plane) (j : ℕ) : ℝ :=
  ∑ x ∈ P, ∑ r ∈ radii P x, if (fiber P x r).card = j then 1 else 0

/-- The exact slack identity in the arbitrary-collinearity proof. -/
theorem noFour_slack_identity {P : Finset Plane} (h : NoFourCocircular P) :
    3 * totalCount P - pairMass P = 2 * classCount P 1 + classCount P 2 := by
  have oneSum : totalCount P = ∑ x ∈ P, ∑ _r ∈ radii P x, (1 : ℝ) := by
    simp [totalCount, pinnedCount]
  rw [oneSum, ← fiber_mass]
  unfold classCount
  simp_rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro r hr
  have hp : 0 < (fiber P x r).card := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hr
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  have hc := fiber_card_le_three h x r
  generalize (fiber P x r).card = t at *
  interval_cases t <;> norm_num

/-- Under either geometric hypothesis, a single estimate controls exceptional pairs. -/
theorem exceptionalPairs_le {P : Finset Plane} (h : NoThreeCollinear P ∨ NoFourCocircular P) :
    exceptionalPairs P ≤ 12 * (3 * totalCount P - pairMass P) := by
  have hslack := finite_one_third h
  rcases h with h | h
  · exact exceptionalPairs_le_of_noThree h
  · linarith [exceptionalPairs_le_of_noFour h]

/-- The converse estimate uses only the partition of the other sites into radii. -/
theorem slack_le_exceptionalPairs (P : Finset Plane) :
    3 * totalCount P - pairMass P ≤ 2 * exceptionalPairs P := by
  have hmass := fiber_mass P
  have oneSum : totalCount P = ∑ x ∈ P, ∑ _r ∈ radii P x, (1 : ℝ) := by
    simp [totalCount, pinnedCount]
  rw [oneSum, ← hmass]
  unfold exceptionalPairs
  conv_rhs =>
    enter [2, 2, x]
    rw [← group_by_radius P x (fun r => if (fiber P x r).card = 3 then 0 else 1)]
  simp_rw [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum fun x _ => sum_le_sum fun r hr => ?_
  have hp : 0 < (fiber P x r).card := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hr
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  split
  · rename_i he
    norm_num [he]
  · have : (1 : ℝ) ≤ (fiber P x r).card := by exact_mod_cast hp
    linarith

/-- The headline theorem with its original absolute constants and disjunctive hypothesis. -/
def MeanGap : Prop :=
  ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ P : Finset Plane, N ≤ P.card →
    (NoThreeCollinear P ∨ NoFourCocircular P) →
      (1 / 3 + η) * (P.card : ℝ)^2 < totalCount P

/-- The geometric obstruction needed by both proofs, expressed as a fraction of all ordered pairs. -/
def ExceptionalDensityGap : Prop :=
  ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧ ∀ P : Finset Plane, N ≤ P.card →
    (NoThreeCollinear P ∨ NoFourCocircular P) →
      δ * (P.card : ℝ)^2 ≤ exceptionalPairs P

theorem meanGap_iff_exceptionalDensityGap : MeanGap ↔ ExceptionalDensityGap := by
  constructor
  · rintro ⟨η, N, hη, h⟩
    refine ⟨η, N, hη, fun P hN hg => ?_⟩
    have hd := h P hN hg
    have he := slack_le_exceptionalPairs P
    unfold pairMass at he
    nlinarith [mul_nonneg hη.le (sq_nonneg (P.card : ℝ))]
  · rintro ⟨δ, N, hδ, h⟩
    obtain ⟨M : ℕ, hM⟩ := exists_nat_gt (24 / δ)
    refine ⟨δ/72, max N M, by positivity, fun P hN hg => ?_⟩
    have hd := h P (le_trans (le_max_left _ _) hN) hg
    have he := exceptionalPairs_le hg
    have hm : M ≤ P.card := le_trans (le_max_right _ _) hN
    have hn : 24 / δ < (P.card : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hm)
    have hpos : (0 : ℝ) < P.card := lt_trans (by positivity : 0 < 24 / δ) hn
    have hlarge := mul_pos (sub_pos.mpr ((div_lt_iff₀ hδ).mp hn)) hpos
    unfold pairMass at he
    nlinarith

/-- Passing from the average to Erdős's single-pin conclusion preserves the same constant. -/
theorem large_pin_of_mean {P : Finset Plane} {c : ℝ}
    (h : c * (P.card : ℝ)^2 < totalCount P) :
    ∃ x ∈ P, c * P.card < pinnedCount P x := by
  by_contra! hf
  have hle := sum_le_sum hf
  simp only [sum_const, nsmul_eq_mul] at hle
  unfold totalCount at h
  nlinarith

end
end ErdosPinnedDistances

-- module Conjectures.ErdosPinnedDistanceQuadruples
/- Counting the ordered quadruples in the first section of the pinned-distance proofs. -/

namespace ErdosPinnedDistances
open Finset
open scoped BigOperators
noncomputable section
open Classical

/-- Three distinct bases listing the entire radius class about the pin. -/
def GoodTriple (P : Finset Plane) (x a b c : Plane) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ fiber P x (dist x a) = {a,b,c}

theorem GoodTriple.swap_first {P : Finset Plane} {x a b c : Plane}
    (h : GoodTriple P x a b c) : GoodTriple P x b a c := by
  obtain ⟨hab,hac,hbc,hF⟩ := h
  have hb : b ∈ fiber P x (dist x a) := hF ▸ by simp
  have hd : dist x b = dist x a := (mem_filter.mp hb).2
  exact ⟨hab.symm, hbc, hac, by rw [hd,hF,insert_comm]⟩

theorem GoodTriple.swap_last {P : Finset Plane} {x a b c : Plane}
    (h : GoodTriple P x a b c) : GoodTriple P x a c b := by
  exact ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.trans (by rw [pair_comm])⟩

theorem GoodTriple.equal_distances {P : Finset Plane} {x a b c : Plane}
    (h : GoodTriple P x a b c) : dist x a = dist x b ∧ dist x a = dist x c := by
  have hb : b ∈ fiber P x (dist x a) := h.2.2.2 ▸ by simp
  have hc : c ∈ fiber P x (dist x a) := h.2.2.2 ▸ by simp
  exact ⟨(mem_filter.mp hb).2.symm, (mem_filter.mp hc).2.symm⟩

/-- Number of choices for the last base when the pin and the first two bases are fixed. -/
def completions (P : Finset Plane) (x a b : Plane) : ℕ :=
  (P.filter (GoodTriple P x a b)).card

theorem completions_eq (P : Finset Plane) (x a b : Plane) :
    completions P x a b =
      if (fiber P x (dist x a)).card = 3 ∧ a ∈ P.erase x ∧
        b ∈ (fiber P x (dist x a)).erase a then 1 else 0 := by
  let F := fiber P x (dist x a)
  have hmem (c : Plane) (hc : GoodTriple P x a b c) :
      a ∈ F ∧ b ∈ F ∧ c ∈ F := by
    change a ∈ fiber P x (dist x a) ∧ _ ∧ _
    dsimp [F]
    rw [hc.2.2.2]
    simp
  split
  · rename_i H
    obtain ⟨hcard, ha, hb⟩ := H
    have haF : a ∈ F := mem_filter.mpr ⟨ha, rfl⟩
    have he : ((F.erase a).erase b).card = 1 := by
      rw [card_erase_of_mem hb, card_erase_of_mem haF, show F.card = 3 from hcard]
    obtain ⟨c, hc⟩ := card_eq_one.mp he
    have hcm : c ∈ (F.erase a).erase b := hc ▸ mem_singleton_self _
    obtain ⟨hcb,hca,hcF⟩ := (by simpa only [mem_erase] using hcm : c ≠ b ∧ c ≠ a ∧ c ∈ F)
    have hF : F = {a,b,c} := by
      calc
        F = insert a (F.erase a) := (insert_erase haF).symm
        _ = insert a (insert b ((F.erase a).erase b)) := by rw [insert_erase hb]
        _ = _ := by rw [hc]
    apply card_eq_one.mpr
    refine ⟨c, ?_⟩
    ext d
    constructor
    · intro hd
      have hg := (mem_filter.mp hd).2
      have hdF := (hmem d hg).2.2
      have hd' : d ∈ (F.erase a).erase b := mem_erase.mpr ⟨hg.2.2.1.symm,
        mem_erase.mpr ⟨hg.2.1.symm, hdF⟩⟩
      rwa [hc] at hd'
    · intro hd
      obtain rfl := mem_singleton.mp hd
      exact mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hcF).1,
        (mem_erase.mp hb).1.symm, hca.symm, hcb.symm, hF⟩
  · rename_i H
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro c hc
    have hg := (mem_filter.mp hc).2
    obtain ⟨ha,hb,_⟩ := hmem c hg
    apply H
    refine ⟨?_, (mem_filter.mp ha).1, mem_erase.mpr ⟨hg.1.symm, hb⟩⟩
    rw [hg.2.2.2]
    simp [hg.1, hg.2.1, hg.2.2.1]

theorem pin_base_multiplicity (P : Finset Plane) (x a : Plane) :
    ∑ b ∈ P, completions P x a b =
      if a ∈ P.erase x ∧ (fiber P x (dist x a)).card = 3 then 2 else 0 := by
  let F := fiber P x (dist x a)
  simp_rw [completions_eq]
  split
  · rename_i H
    simp only [H.1, H.2, true_and, sum_boole]
    have hsub : F.erase a ⊆ P := fun b hb =>
      mem_of_mem_erase (mem_filter.mp (mem_of_mem_erase hb : b ∈ F)).1
    have hf : P.filter (fun b => b ∈ F.erase a) = F.erase a := by
      ext b; simp only [mem_filter]; exact and_iff_right_of_imp (fun hb => hsub hb)
    change (P.filter (fun b => b ∈ F.erase a)).card = 2
    rw [hf, card_erase_of_mem (show a ∈ F from mem_filter.mpr ⟨H.1, rfl⟩), H.2]
  · rename_i H
    apply sum_eq_zero
    intro b _
    rw [ite_eq_right_iff]
    tauto

/-- For two fixed ordered bases there is at most one quadruple per equidistant pin. -/
theorem base_base_multiplicity {P : Finset Plane} (h : NoThreeCollinear P) (a b : Plane) :
    ∑ x ∈ P, completions P x a b ≤ 2 := by
  by_cases hab : a = b
  · subst b; simp [completions_eq]
  calc
    _ ≤ ∑ x ∈ P, (if dist x a = dist x b then 1 else 0 : ℕ) := by
      apply sum_le_sum
      intro x _
      rw [completions_eq]
      split
      · rename_i H
        rw [if_pos (mem_filter.mp (mem_of_mem_erase H.2.2)).2.symm]
      · exact Nat.zero_le _
    _ ≤ 2 := by simpa only [sum_boole, Nat.cast_id] using bisector_card_le_two h hab

def quadrupleCount (P : Finset Plane) : ℝ :=
  ∑ x ∈ P, ∑ a ∈ P, ∑ b ∈ P, (completions P x a b : ℝ)

theorem quadrupleCount_eq (P : Finset Plane) :
    quadrupleCount P = 2 * (pairMass P - exceptionalPairs P) := by
  unfold quadrupleCount exceptionalPairs
  have hc (x a : Plane) : ∑ b ∈ P, (completions P x a b : ℝ) =
      ((if a ∈ P.erase x ∧ (fiber P x (dist x a)).card = 3 then 2 else 0 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, pin_base_multiplicity]
  simp_rw [hc]
  have perPin (x : Plane) : ∑ a ∈ P, (↑(if a ∈ P.erase x ∧
      (fiber P x (dist x a)).card = 3 then 2 else 0 : ℕ) : ℝ) =
      2 * (((P.erase x).card : ℝ) - ∑ a ∈ P.erase x,
        if (fiber P x (dist x a)).card = 3 then 0 else 1) := by
    rw [← sum_erase P (a := x) (show (↑(if x ∈ P.erase x ∧
      (fiber P x (dist x x)).card = 3 then 2 else 0 : ℕ) : ℝ) = 0 by simp)]
    rw [show ((P.erase x).card : ℝ) = ∑ _a ∈ P.erase x, (1 : ℝ) by simp,
      ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro a ha
    by_cases H : (fiber P x (dist x a)).card = 3 <;> simp [ha,H]
  simp_rw [perPin, ← mul_sum, sum_sub_distrib]
  congr 2
  rw [← fiber_mass]
  simp only [← Nat.cast_sum, sum_fiber_card]

end
end ErdosPinnedDistances

-- module Conjectures.ErdosPinnedDistanceConcentration
/- Finite pair-marginal discrepancies and the threefold disk enlargement used for tightness. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

def pinBaseWeight (P : Finset Plane) (q : Plane × Plane) : ℝ :=
  ∑ b ∈ P, (completions P q.1 q.2 b : ℝ)

def baseBaseWeight (P : Finset Plane) (q : Plane × Plane) : ℝ :=
  ∑ x ∈ P, (completions P x q.1 q.2 : ℝ)

private theorem pinBaseWeight_le (P : Finset Plane) (x a : Plane) : pinBaseWeight P (x,a) ≤ 2 := by
  unfold pinBaseWeight
  rw [← Nat.cast_sum, pin_base_multiplicity]
  split <;> norm_num

private theorem baseBaseWeight_le {P : Finset Plane} (h : NoThreeCollinear P) (a b : Plane) :
    baseBaseWeight P (a,b) ≤ 2 := by
  unfold baseBaseWeight
  rw [← Nat.cast_sum]
  exact_mod_cast base_base_multiplicity h a b

private theorem discrepancy {P : Finset Plane} {w : Plane × Plane → ℝ}
    (hle : ∀ q ∈ P ×ˢ P, w q ≤ 2) (ht : ∑ q ∈ P ×ˢ P, w q = quadrupleCount P)
    (S : Finset (Plane × Plane)) (hS : S ⊆ P ×ˢ P) :
    0 ≤ 2 * (S.card : ℝ) - ∑ q ∈ S, w q ∧
      2 * (S.card : ℝ) - ∑ q ∈ S, w q ≤ 2 * ((P.card : ℝ) + exceptionalPairs P) := by
  have diff (T : Finset (Plane × Plane)) :
      ∑ q ∈ T, (2-w q) = 2 * (T.card : ℝ) - ∑ q ∈ T, w q := by
    rw [sum_sub_distrib]; simp [mul_comm]
  rw [← diff]
  constructor
  · exact sum_nonneg fun q hq => sub_nonneg.mpr (hle q (hS hq))
  · calc
      _ ≤ ∑ q ∈ P ×ˢ P, (2 - w q) :=
        sum_le_sum_of_subset_of_nonneg hS fun q hq _ => sub_nonneg.mpr (hle q hq)
      _ = _ := by rw [diff, ht, quadrupleCount_eq]; simp [pairMass]; ring

/-- The unnormalized pair law is obtained from constant multiplicity two by deleting
at most twice the sum of the diagonal count and the exceptional-pair count. -/
theorem pinBase_discrepancy (P : Finset Plane) (S : Finset (Plane × Plane)) (hS : S ⊆ P ×ˢ P) :
    0 ≤ 2 * (S.card : ℝ) - ∑ q ∈ S, pinBaseWeight P q ∧
      2 * (S.card : ℝ) - ∑ q ∈ S, pinBaseWeight P q ≤
        2 * ((P.card : ℝ) + exceptionalPairs P) := by
  apply discrepancy (fun q _ => pinBaseWeight_le P q.1 q.2) _ S hS
  rw [sum_product]; rfl

theorem baseBase_discrepancy {P : Finset Plane} (h : NoThreeCollinear P)
    (S : Finset (Plane × Plane)) (hS : S ⊆ P ×ˢ P) :
    0 ≤ 2 * (S.card : ℝ) - ∑ q ∈ S, baseBaseWeight P q ∧
      2 * (S.card : ℝ) - ∑ q ∈ S, baseBaseWeight P q ≤
        2 * ((P.card : ℝ) + exceptionalPairs P) := by
  apply discrepancy (fun q _ => baseBaseWeight_le h q.1 q.2) _ S hS
  rw [sum_product]
  unfold baseBaseWeight quadrupleCount
  simp only
  conv_lhs => enter [2,a]; rw [sum_comm]
  rw [sum_comm]

private theorem completions_zero_of_far {P : Finset Plane} {o x a b : Plane} {R : ℝ}
    (hx : dist x o ≤ R) (hb : dist b o ≤ R) (ha : 3 * R < dist a o) :
    completions P x a b = 0 := by
  rw [completions_eq, ite_eq_right_iff]
  rintro ⟨_,_,hm⟩
  have hd : dist x b = dist x a := (mem_filter.mp (mem_of_mem_erase hm)).2
  have h₁ := dist_triangle_left a o x
  have h₂ := dist_triangle_right x b o
  linarith [dist_comm a x, dist_comm b o, dist_comm x o, dist_comm b x, dist_comm o a]

/-- If a disk contains at least two thirds of the sites, the mass outside its threefold
enlargement is bounded in terms of the exceptional ordered pairs. Uniform in center and radius. -/
theorem threefold_disk_tail {P : Finset Plane} (h : NoThreeCollinear P) (o : Plane) (R : ℝ)
    (hmass : 2 * P.card ≤ 3 * (P.filter (fun x => dist x o ≤ R)).card) :
    (P.card : ℝ) * ((P.filter (fun a => 3 * R < dist a o)).card : ℝ) ≤
      3 * ((P.card : ℝ) + exceptionalPairs P) := by
  let B := P.filter (fun x => dist x o ≤ R)
  let A := P.filter (fun a => 3 * R < dist a o)
  let C := P \ B
  have hB : B ⊆ P := filter_subset ..
  have hA : A ⊆ P := filter_subset ..
  have hC : C ⊆ P := sdiff_subset
  have near (x a : Plane) (hx : x ∈ B) (ha : a ∈ A) :
      pinBaseWeight P (x,a) = ∑ b ∈ C, (completions P x a b : ℝ) := by
    symm
    apply sum_subset hC
    intro b hb hbC
    have hbB : b ∈ B := by by_contra hn; exact hbC (mem_sdiff.mpr ⟨hb,hn⟩)
    rw [completions_zero_of_far (mem_filter.mp hx).2 (mem_filter.mp hbB).2 (mem_filter.mp ha).2]
    norm_num
  have perBase (a : Plane) (ha : a ∈ A) :
      ∑ x ∈ P, pinBaseWeight P (x,a) ≤ 4 * (C.card : ℝ) := by
    have h₁ : ∑ x ∈ C, pinBaseWeight P (x,a) ≤ ∑ _x ∈ C, (2 : ℝ) :=
      sum_le_sum fun x _ => pinBaseWeight_le P x a
    have h₂ : ∑ x ∈ B, pinBaseWeight P (x,a) ≤ ∑ _b ∈ C, (2 : ℝ) := by
      rw [sum_congr rfl (fun x hx => near x a hx ha), sum_comm]
      apply sum_le_sum
      intro b _
      exact (sum_le_sum_of_subset_of_nonneg hB (fun x _ _ => Nat.cast_nonneg _)).trans
        (baseBaseWeight_le h a b)
    have hpart := sum_sdiff (f := fun x => pinBaseWeight P (x,a)) hB
    change ∑ x ∈ C, _ + ∑ x ∈ B, _ = _ at hpart
    simp only [sum_const, nsmul_eq_mul] at h₁ h₂
    linarith
  have low := (pinBase_discrepancy P (P ×ˢ A) (product_subset_product (by rfl) hA)).2
  rw [sum_product, sum_comm] at low
  have high := sum_le_sum (s := A) perBase
  simp only [sum_const, nsmul_eq_mul] at high
  simp only [card_product, Nat.cast_mul] at low
  have hcc : (C.card : ℝ) = (P.card : ℝ) - B.card := by
    rw [show C = P \ B from rfl,card_sdiff_of_subset hB,Nat.cast_sub (card_le_card hB)]
  have hm : (2 : ℝ) * P.card ≤ 3 * B.card := by exact_mod_cast hmass
  have hmul := mul_nonneg (sub_nonneg.mpr hm) (Nat.cast_nonneg (α := ℝ) A.card)
  change (P.card : ℝ) * A.card ≤ _
  rw [hcc] at high
  nlinarith

end
end ErdosPinnedDistances

-- module Conjectures.ErdosPinnedDistanceWeakCounts
/- Counts for ordered quadruples with three good bases, including all ordered projections. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

abbrev SamplePoint := Plane × Plane × Plane × Plane

def sampleCoord (q : SamplePoint) : Fin 4 → Plane :=
  ![q.1,q.2.1,q.2.2.1,q.2.2.2]

def goodSamples (P : Finset Plane) : Finset SamplePoint :=
  (P ×ˢ P ×ˢ P ×ˢ P).filter fun q => GoodTriple P q.1 q.2.1 q.2.2.1 q.2.2.2

theorem goodSamples_card (P : Finset Plane) : ((goodSamples P).card : ℝ) = quadrupleCount P := by
  unfold goodSamples quadrupleCount completions
  rw [← Finset.sum_boole]
  simp only [sum_product, ← Finset.sum_boole]

private theorem swap_first_sum (P : Finset Plane) (F : Plane → Plane → Plane → Plane → ℝ) :
    ∑ q ∈ goodSamples P, F q.1 q.2.1 q.2.2.1 q.2.2.2 =
      ∑ q ∈ goodSamples P, F q.1 q.2.2.1 q.2.1 q.2.2.2 := by
  let T (q : SamplePoint) : SamplePoint := (q.1,q.2.2.1,q.2.1,q.2.2.2)
  have inv (q : SamplePoint) : T (T q) = q := rfl
  have mem (q : SamplePoint) (hq : q ∈ goodSamples P) : T q ∈ goodSamples P := by
    simp only [goodSamples, mem_filter, mem_product] at hq ⊢
    obtain ⟨⟨hx,ha,hb,hc⟩,hg⟩ := hq
    exact ⟨⟨hx,hb,ha,hc⟩,hg.swap_first⟩
  exact sum_nbij' T T (fun q hq => mem q hq) (fun q hq => mem q hq)
    (fun q _ => inv q) (fun q _ => inv q) (fun _ _ => rfl)

private theorem swap_last_sum (P : Finset Plane) (F : Plane → Plane → Plane → Plane → ℝ) :
    ∑ q ∈ goodSamples P, F q.1 q.2.1 q.2.2.1 q.2.2.2 =
      ∑ q ∈ goodSamples P, F q.1 q.2.1 q.2.2.2 q.2.2.1 := by
  let T (q : SamplePoint) : SamplePoint := (q.1,q.2.1,q.2.2.2,q.2.2.1)
  have inv (q : SamplePoint) : T (T q) = q := rfl
  have mem (q : SamplePoint) (hq : q ∈ goodSamples P) : T q ∈ goodSamples P := by
    simp only [goodSamples, mem_filter, mem_product] at hq ⊢
    obtain ⟨⟨hx,ha,hb,hc⟩,hg⟩ := hq
    exact ⟨⟨hx,ha,hc,hb⟩,hg.swap_last⟩
  exact sum_nbij' T T (fun q hq => mem q hq) (fun q hq => mem q hq)
    (fun q _ => inv q) (fun q _ => inv q) (fun _ _ => rfl)

private theorem sum_two_base (P : Finset Plane) (F : Plane → Plane → Plane → ℝ) :
    ∑ q ∈ goodSamples P, F q.1 q.2.1 q.2.2.1 =
      ∑ x ∈ P, ∑ a ∈ P, ∑ b ∈ P, (completions P x a b : ℝ) * F x a b := by
  unfold goodSamples completions
  rw [sum_filter]
  simp only [sum_product]
  apply sum_congr rfl fun x _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]

/-- For any distinct two coordinates, the unnormalized projected law is dominated by
twice the uniform counting measure on all ordered pairs. -/
theorem good_projection_le {P : Finset Plane} (h : NoThreeCollinear P) (i j : Fin 4) (hij : i ≠ j)
    (f : Plane → Plane → ℝ) (hf : ∀ x y, 0 ≤ f x y) :
    ∑ q ∈ goodSamples P, f (sampleCoord q i) (sampleCoord q j) ≤
      2 * ∑ x ∈ P, ∑ y ∈ P, f x y := by
  let Q (i j : Fin 4) (g : Plane → Plane → ℝ) :=
    ∑ q ∈ goodSamples P, g (sampleCoord q i) (sampleCoord q j)
  let B (g : Plane → Plane → ℝ) := 2 * ∑ x ∈ P, ∑ y ∈ P, g x y
  have h01 (g : Plane → Plane → ℝ) (hg : ∀ x y, 0 ≤ g x y) : Q 0 1 g ≤ B g := by
    change (∑ q ∈ goodSamples P, (fun x a _ => g x a) q.1 q.2.1 q.2.2.1) ≤ _
    rw [sum_two_base P (fun x a _ => g x a)]
    unfold B
    simp_rw [← sum_mul, ← Nat.cast_sum, pin_base_multiplicity, mul_sum]
    apply sum_le_sum fun x _ => sum_le_sum fun a _ => ?_
    split <;> simp [hg]
  have h12 (g : Plane → Plane → ℝ) (hg : ∀ x y, 0 ≤ g x y) : Q 1 2 g ≤ B g := by
    change (∑ q ∈ goodSamples P, (fun _ a b => g a b) q.1 q.2.1 q.2.2.1) ≤ _
    rw [sum_two_base P (fun _ a b => g a b),sum_comm]
    conv_lhs => enter [2,a]; rw [sum_comm]
    unfold B
    simp_rw [← sum_mul, ← Nat.cast_sum, mul_sum]
    exact sum_le_sum fun a _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast base_base_multiplicity h a b) (hg a b)
  have forward (u v : Fin 4) (huv : u < v) (g : Plane → Plane → ℝ) (hg : ∀ x y, 0 ≤ g x y) :
      Q u v g ≤ B g := by
    have e02 : Q 0 2 g = Q 0 1 g := swap_first_sum P (fun x _ b _ => g x b)
    have e03 : Q 0 3 g = Q 0 2 g := swap_last_sum P (fun x _ _ c => g x c)
    have e13 : Q 1 3 g = Q 1 2 g := swap_last_sum P (fun _ a _ c => g a c)
    have e23 : Q 2 3 g = Q 1 3 g := swap_first_sum P (fun _ _ b c => g b c)
    fin_cases u <;> fin_cases v <;> first
      | exact h01 g hg | exact h12 g hg | exact e02.trans_le (h01 g hg)
      | exact (e03.trans e02).trans_le (h01 g hg) | exact e13.trans_le (h12 g hg)
      | exact (e23.trans e13).trans_le (h12 g hg) | contradiction
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact forward i j hlt f hf
  · have hh := forward j i hgt (fun a b => f b a) (fun a b => hf b a)
    change Q j i (fun a b => f b a) ≤ B f
    unfold B at hh ⊢
    rwa [sum_comm] at hh

def nearSamples (P A : Finset Plane) := (goodSamples P).filter fun q => ∀ i, sampleCoord q i ∈ A

theorem goodSamples_coord_mem {P : Finset Plane} {q : SamplePoint} (hq : q ∈ goodSamples P)
    (i : Fin 4) : sampleCoord q i ∈ P := by
  obtain ⟨x,a,b,c⟩ := q
  obtain ⟨hx,ha,hb,hc⟩ := (show x∈P ∧ a∈P ∧ b∈P ∧ c∈P by
    simpa only [mem_product] using (mem_filter.mp hq).1)
  fin_cases i <;> assumption

theorem discarded_samples_le {P : Finset Plane} (h : NoThreeCollinear P) (A : Finset Plane) :
    ((goodSamples P).card : ℝ) - (nearSamples P A).card ≤
      8 * P.card * ((P \ A).card : ℝ) := by
  let G := goodSamples P
  let Q := nearSamples P A
  have hsub : Q ⊆ G := filter_subset ..
  have hdiff : ((G \ Q).card : ℝ) = (G.card : ℝ) - Q.card := by
    rw [card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub)]
  change (G.card : ℝ) - Q.card ≤ _
  have hfilter : G \ Q = G.filter (fun q => q ∉ Q) := by ext; simp
  rw [← hdiff,hfilter, ← sum_boole (s := G) (p := fun q => q ∉ Q)]
  let bad (i : Fin 4) (q : SamplePoint) : ℝ := if sampleCoord q i ∈ P \ A then 1 else 0
  have coord (i : Fin 4) : ∑ q ∈ G, bad i q ≤ 2 * P.card * ((P \ A).card : ℝ) := by
    obtain ⟨j,hj⟩ := exists_ne i
    have hh := good_projection_le h i j hj.symm
      (fun x _ => if x ∈ P \ A then 1 else 0) (fun x _ => by split <;> norm_num)
    change _ ≤ 2 * (∑ x ∈ P, ∑ _y ∈ P, (if x ∈ P \ A then 1 else 0 : ℝ)) at hh
    have hf : P.filter (fun x => x ∈ P \ A) = P \ A := by
      ext; simp
    refine hh.trans_eq ?_
    simp only [sum_const, nsmul_eq_mul, ← mul_sum, sum_boole, hf]
    ring
  calc
    _ ≤ ∑ q ∈ G, ∑ i, bad i q := by
      apply sum_le_sum
      intro q hq
      split
      · rename_i hn
        have badQ : ¬ ∀ i, sampleCoord q i ∈ A := fun hh => hn (mem_filter.mpr ⟨hq,hh⟩)
        obtain ⟨i,hi⟩ := not_forall.mp badQ
        have hb : bad i q = 1 := by simp [bad,goodSamples_coord_mem hq i,hi]
        exact hb ▸ single_le_sum (f := fun k => bad k q)
          (fun _ _ => by unfold bad; split <;> norm_num) (mem_univ i)
      · exact sum_nonneg (fun _ _ => by unfold bad; split <;> norm_num)
    _ = ∑ i, ∑ q ∈ G, bad i q := sum_comm
    _ ≤ ∑ _i : Fin 4, 2 * P.card * ((P \ A).card : ℝ) := sum_le_sum (fun i _ => coord i)
    _ = _ := by simp; ring

theorem near_projection_le {P A : Finset Plane} (h : NoThreeCollinear P) (hA : A ⊆ P)
    (i j : Fin 4) (hij : i ≠ j) (f : Plane → Plane → ℝ) (hf : ∀ x y, 0 ≤ f x y) :
    ∑ q ∈ nearSamples P A, f (sampleCoord q i) (sampleCoord q j) ≤
      2 * ∑ x ∈ A, ∑ y ∈ A, f x y := by
  let f' (x y : Plane) : ℝ := if x ∈ A ∧ y ∈ A then f x y else 0
  have hpos (x y : Plane) : 0 ≤ f' x y := by dsimp [f']; split <;> simp [hf]
  have hsub : nearSamples P A ⊆ goodSamples P := filter_subset ..
  calc
    _ = ∑ q ∈ nearSamples P A, f' (sampleCoord q i) (sampleCoord q j) := by
      apply sum_congr rfl
      intro q hq
      simp [f',(mem_filter.mp hq).2 i,(mem_filter.mp hq).2 j]
    _ ≤ ∑ q ∈ goodSamples P, f' (sampleCoord q i) (sampleCoord q j) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hpos ..)
    _ ≤ _ := by
      refine (good_projection_le h i j hij f' hpos).trans_eq ?_
      congr 1
      symm
      calc
        _ = ∑ x ∈ A, ∑ y ∈ A, f' x y := by
          apply sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
          simp [f',hx,hy]
        _ = _ := by
          have inner (x : Plane) : ∑ y ∈ A, f' x y = ∑ y ∈ P, f' x y :=
            sum_subset hA (fun y _ hy => by simp [f',hy])
          simp_rw [inner]
          exact sum_subset hA (fun x _ hx => by simp [f',hx])
end
end ErdosPinnedDistances

-- module Conjectures.ErdosPinnedDistanceDisks
/- Existence and nondegeneracy of the smallest disk covering a prescribed number of sites. -/

namespace ErdosPinnedDistances
open Finset Set
noncomputable section
open Classical

def inDisk (P : Finset Plane) (o : Plane) (R : ℝ) := P.filter (fun p => dist p o ≤ R)

private theorem closed_disk_constraint (P : Finset Plane) (k : ℕ) :
    IsClosed {p : Plane × ℝ | k ≤ (inDisk P p.1 p.2).card} := by
  let admissible (S : Finset Plane) := {p : Plane × ℝ | ∀ x ∈ S, dist x p.1 ≤ p.2}
  have hf (S : Finset Plane) : IsClosed (admissible S) := by
    change IsClosed {p : Plane × ℝ | ∀ x ∈ S, dist x p.1 ≤ p.2}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le (continuous_const.dist continuous_fst) continuous_snd
  have he : {p : Plane × ℝ | k ≤ (inDisk P p.1 p.2).card} =
      ⋃ S ∈ P.powersetCard k, admissible S := by
    ext p
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨S,hS⟩ := powersetCard_nonempty.mpr h
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
      exact ⟨S,mem_powersetCard.mpr ⟨hs.trans (filter_subset ..),hc⟩,
        fun x hx => (mem_filter.mp (hs hx)).2⟩
    · rintro ⟨S,hS,hs⟩
      obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hS
      rw [← hc]
      exact card_le_card fun x hx => mem_filter.mpr ⟨hsub hx,hs x hx⟩
  rw [he]
  exact (P.powersetCard k).finite_toSet.isClosed_biUnion (fun S _ => hf S)

/-- There is a positive-radius disk containing at least k sites whose radius is minimal
over every center. This is valid for both small and large covering fractions. -/
theorem smallest_covering_disk (P : Finset Plane) (k : ℕ) (hk : 2 ≤ k) (hP : k ≤ P.card) :
    ∃ o : Plane, ∃ R : ℝ, 0 < R ∧ k ≤ (inDisk P o R).card ∧
      ∀ c r, k ≤ (inDisk P c r).card → R ≤ r := by
  have hne : P.Nonempty := card_pos.mp (by omega)
  obtain ⟨z,hz,hub⟩ := P.exists_max_image (fun x => dist x 0) hne
  let U := dist z 0
  have hu : 0 ≤ U := dist_nonneg
  let box := Metric.closedBall (0 : Plane) (2*U) ×ˢ Set.Icc 0 U
  let K := box ∩ {p : Plane × ℝ | k ≤ (inDisk P p.1 p.2).card}
  have initial : inDisk P 0 U = P := filter_eq_self.mpr hub
  have h₀ : ((0 : Plane),U) ∈ K :=
    ⟨⟨Metric.mem_closedBall.mpr (by simpa using (by linarith : 0 ≤ 2*U)), hu,le_rfl⟩,
      by change k ≤ (inDisk P 0 U).card; rwa [initial]⟩
  have hcompact : IsCompact K :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).inter_right (closed_disk_constraint P k)
  obtain ⟨⟨o,R⟩,hmem,hmin⟩ := hcompact.exists_isMinOn ⟨_,h₀⟩ continuous_snd.continuousOn
  have hc : k ≤ (inDisk P o R).card := hmem.2
  have hR : 0 < R := by
    obtain ⟨a,ha,b,hb,hab⟩ := (one_lt_card (s := inDisk P o R)).mp (by omega)
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    have := dist_triangle_right a b o
    linarith [dist_pos.mpr hab]
  refine ⟨o,R,hR,hc,fun c r hcr => ?_⟩
  have hRU : R ≤ U := hmem.1.2.2
  by_cases hr : r ≤ U
  · obtain ⟨a,ha⟩ := (card_pos (s := inDisk P c r)).mp (by omega)
    obtain ⟨haP,har⟩ := mem_filter.mp ha
    have hbound : dist c 0 ≤ 2*U := by
      linarith [dist_triangle_left c 0 a,dist_comm a c,dist_comm a 0,hub a haP]
    have hr₀ : 0 ≤ r := le_trans dist_nonneg har
    exact hmin (show (c,r) ∈ K from ⟨⟨hbound,hr₀,hr⟩,hcr⟩)
  · linarith

end
end ErdosPinnedDistances

-- module Conjectures.ErdosPinnedDistanceWeakNormalize
/- Crop after normalization at the smallest two-thirds disk. The discarded quadruples have
vanishing density; every disk of half the normalizing radius still contains at most three
quarters of the retained sites. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

def NoThreeMeanGap : Prop :=
  ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ P : Finset Plane, N ≤ P.card → NoThreeCollinear P →
    (1/3+η) * (P.card : ℝ)^2 < totalCount P

/-- Finite configurations retained by the compactness argument. -/
theorem crop_of_no_gap (hn : ¬NoThreeMeanGap) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) :
    ∃ (P A : Finset Plane) (o : Plane) (R : ℝ),
      NoThreeCollinear P ∧ 0 < R ∧ A ⊆ P ∧ A.Nonempty ∧ (nearSamples P A).Nonempty ∧
      (∀ p ∈ A, dist p o ≤ 3*R) ∧
      (∀ z, 4 * ((inDisk A z (R/2)).card) ≤ 3 * A.card) ∧
      (1-t)*2*(A.card : ℝ)^2 ≤ (nearSamples P A).card := by
  unfold NoThreeMeanGap at hn
  push Not at hn
  obtain ⟨N : ℕ,hN⟩ := exists_nat_gt (10000/t)
  obtain ⟨P,hP,hgeo,hD⟩ := hn (t/10000) (max N 3) (by positivity)
  let n := P.card
  have hn₃ : 3 ≤ n := le_trans (le_max_right _ _) hP
  have hnR : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) hn₃)
  have hN' : (N:ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hP
  have hBig : 10000 < (n:ℝ)*t := (div_lt_iff₀ ht).mp (hN.trans_le hN')
  have hnSmall := mul_pos hnR (sub_pos.mpr hBig)
  have hExc := exceptionalPairs_le_of_noThree hgeo
  change exceptionalPairs P ≤ 12*(3*totalCount P - (n:ℝ)*(n-1)) at hExc
  change totalCount P ≤ (1/3+t/10000)*(n:ℝ)^2 at hD
  have hdef : (n:ℝ) + exceptionalPairs P ≤ t/100*(n:ℝ)^2 := by nlinarith
  let m := (2*n+2)/3
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hmn : m ≤ n := by dsimp [m]; omega
  obtain ⟨o,R,hR,hcover,hmin⟩ := smallest_covering_disk P m hm hmn
  let A := inDisk P o (3*R)
  have hsub : A ⊆ P := filter_subset ..
  have hmass : 2 * P.card ≤ 3 * (inDisk P o R).card := by change 2*n ≤ _; dsimp [m] at hcover; omega
  have htail := threefold_disk_tail hgeo o R hmass
  have hfar : P \ A = P.filter (fun x => 3*R < dist x o) := by
    ext x; simp [A,inDisk]; tauto
  change (n:ℝ)*(_ : ℝ) ≤ 3*((n:ℝ)+exceptionalPairs P) at htail
  rw [← hfar] at htail
  have hdiff : ((P \ A).card : ℝ) = (n:ℝ) - A.card := by
    rw [card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub)]
  have hsmall : ((P \ A).card : ℝ) ≤ (3*t/100)*n := by
    apply le_of_mul_le_mul_left (a := (n:ℝ)) _ hnR
    nlinarith only [htail,hdef]
  have hA : (8:ℝ)*n ≤ 9*A.card := by
    rw [hdiff] at hsmall
    nlinarith [mul_nonneg (sub_nonneg.mpr ht') hnR.le]
  have hApos : A.Nonempty := card_pos.mp (by exact_mod_cast (show (0:ℝ)<A.card by linarith))
  have hQ := discarded_samples_le hgeo A
  rw [goodSamples_card,quadrupleCount_eq] at hQ
  change 2*((n:ℝ)*(n-1)-exceptionalPairs P) - _ ≤ 8*(n:ℝ)*(P \ A).card at hQ
  have hweight : (1-t)*2*(n:ℝ)^2 ≤ (nearSamples P A).card := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsmall) hnR.le,mul_pos ht (sq_pos_of_pos hnR)]
  have hQpos : (nearSamples P A).Nonempty := by
    apply card_pos.mp
    exact_mod_cast (show (0:ℝ) < (nearSamples P A).card from lt_of_lt_of_le
      (mul_pos (mul_pos (by linarith) (by norm_num)) (sq_pos_of_pos hnR)) hweight)
  refine ⟨P,A,o,R,hgeo,hR,hsub,hApos,hQpos,fun p hp => (mem_filter.mp hp).2,?_,?_⟩
  · intro z
    have htiny : (inDisk P z (R/2)).card < m := by
      by_contra! H
      linarith [hmin z (R/2) H]
    have hsub' : (inDisk A z (R/2)).card ≤ (inDisk P z (R/2)).card :=
      card_le_card (filter_subset_filter _ hsub)
    have hnum : 3*(inDisk A z (R/2)).card < 2*n := by dsimp [m] at htiny; omega
    have hA' : 8*n ≤ 9*A.card := by exact_mod_cast hA
    omega
  · have hc : (A.card : ℝ) ≤ n := by exact_mod_cast card_le_card hsub
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2)
      (by linarith)) hweight

end
end ErdosPinnedDistances

-- module Conjectures.ErdosPinnedDistanceWeakEmpirical
/- Uniform sampling of a finite indexed family, allowing repeated values. -/

namespace ErdosPinnedDistances
open Finset MeasureTheory
open scoped ENNReal BoundedContinuousFunction
noncomputable section
open Classical

def empirical {I X : Type*} [MeasurableSpace X] (S : Finset I) (hS : S.Nonempty)
    (g : I → X) : ProbabilityMeasure X :=
  ⟨(S.card : ℝ≥0∞)⁻¹ • ∑ i ∈ S, Measure.dirac (g i), ⟨by
    rw [Measure.smul_apply,Measure.finsetSum_apply]
    simp [smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast card_ne_zero.mpr hS) (by simp)⟩⟩

theorem empirical_integral {I X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (S : Finset I) (hS : S.Nonempty) (g : I → X) (f : X → ℝ) :
    ∫ x, f x ∂(empirical S hS g : Measure X) = (∑ i ∈ S, f (g i)) / S.card := by
  change (∫ x, f x ∂((S.card : ℝ≥0∞)⁻¹ • ∑ i ∈ S, Measure.dirac (g i))) = _
  rw [integral_smul_measure,integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp [div_eq_mul_inv,mul_comm]

theorem empirical_prod_integral {I X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X]
    (S : Finset I) (hS : S.Nonempty) (g : I → X) (f : X × X →ᵇ ℝ) :
    ∫ z, f z ∂((empirical S hS g : Measure X).prod (empirical S hS g : Measure X)) =
      (∑ x ∈ S, ∑ y ∈ S, f (g x,g y)) / (S.card : ℝ)^2 := by
  rw [integral_prod (μ := (empirical S hS g : Measure X)) (ν := (empirical S hS g : Measure X)) f (f.integrable _)]
  rw [empirical_integral]
  simp_rw [empirical_integral S hS g (fun y => f (_,y))]
  rw [← sum_div]
  ring

theorem empirical_apply {I X : Type*} [MeasurableSpace X] (S : Finset I)
    (hS : S.Nonempty) (g : I → X) (B : Set X) (hB : MeasurableSet B) :
    (empirical S hS g : Measure X) B = ((S.filter (fun i => g i ∈ B)).card : ℝ≥0∞) / S.card := by
  change ((S.card : ℝ≥0∞)⁻¹ • ∑ i ∈ S, Measure.dirac (g i)) B = _
  rw [Measure.smul_apply,Measure.finsetSum_apply]
  simp only [Measure.dirac_apply' _ hB,Set.indicator_apply,Pi.one_apply,smul_eq_mul,
    sum_boole,div_eq_mul_inv]
  rw [mul_comm]

theorem empirical_ae {I X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (S : Finset I) (hS : S.Nonempty) (g : I → X) {p : X → Prop}
    (hp : ∀ i ∈ S, p (g i)) : ∀ᵐ x ∂(empirical S hS g : Measure X), p x := by
  change ∀ᵐ x ∂((S.card : ℝ≥0∞)⁻¹ • ∑ i ∈ S, Measure.dirac (g i)), p x
  apply Measure.ae_smul_measure
  rw [ae_finsetSum_measure_iff]
  exact fun i hi => by simpa using hp i hi

end
end ErdosPinnedDistances

-- module Conjectures.ErdosPinnedDistanceWeakLaws
/- Push the retained sites and quadruples into the radius-three disk and compare their laws. -/

namespace ErdosPinnedDistances
open Finset MeasureTheory
open scoped ENNReal BoundedContinuousFunction
noncomputable section
open Classical

private abbrev D := ↥(Metric.closedBall (0 : Plane) 3)

private theorem normalized_sum_bound {t N M S W : ℝ} (ht : 0 ≤ 1-t)
    (hN : 0 < N) (hM : 0 < M) (hW : 0 ≤ W)
    (hmass : (1-t)*2*N^2 ≤ M) (hcounts : S ≤ 2*W) :
    (1-t)*(S/M) ≤ W/N^2 := by
  rw [← mul_div_assoc, div_le_div_iff₀ hM (sq_pos_of_pos hN)]
  calc
    (1-t)*S*N^2 ≤ (1-t)*(2*W)*N^2 := by gcongr
    _ = W*((1-t)*2*N^2) := by ring
    _ ≤ W*M := mul_le_mul_of_nonneg_left hmass hW

theorem noThree_disk_laws (hn : ¬NoThreeMeanGap) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) :
    ∃ (s : ProbabilityMeasure D) (q : ProbabilityMeasure (Fin 4 → D)),
      (∀ᵐ z ∂(q : Measure (Fin 4 → D)),
        dist (z 0 : Plane) (z 1) = dist (z 0) (z 2) ∧
        dist (z 0 : Plane) (z 1) = dist (z 0) (z 3)) ∧
      (∀ i j : Fin 4, i ≠ j → ∀ f : (D × D) →ᵇ ℝ, (∀ z, 0 ≤ f z) →
        (1-t)*(∫ z, f (z i,z j) ∂(q : Measure (Fin 4 → D))) ≤
        ∫ z, f z ∂((s : Measure D).prod (s : Measure D))) ∧
      (∀ x : Plane, (s : Measure D) {z | dist (z : Plane) x < 1/2} ≤ (3/4 : ℝ≥0∞)) := by
  obtain ⟨P,A,o,R,hgeo,hR,hsub,hA,hQ,hcover,hsmall,hmass⟩ := crop_of_no_gap hn ht ht'
  let g (x : Plane) := R⁻¹ • (x-o)
  have gd (x y : Plane) : dist (g x) (g y) = R⁻¹ * dist x y := by
    simp [g,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos hR]
  have go : g o = 0 := by simp [g]
  let F (x : Plane) : D := if hx : x ∈ A then ⟨g x, by
    apply Metric.mem_closedBall.mpr
    rw [← go, gd, inv_mul_eq_div, div_le_iff₀ hR]
    exact hcover x hx⟩ else ⟨0, by simp⟩
  have hF {x : Plane} (hx : x ∈ A) : (F x : Plane) = g x := by simp [F,hx]
  let G (q : SamplePoint) (i : Fin 4) := F (sampleCoord q i)
  refine ⟨empirical A hA F, empirical _ hQ G, ?_, ?_, ?_⟩
  · apply empirical_ae
    intro q hq
    have hm := (mem_filter.mp hq).2
    have hgood : GoodTriple P q.1 q.2.1 q.2.2.1 q.2.2.2 := (mem_filter.mp (mem_filter.mp hq).1).2
    obtain ⟨h₁,h₂⟩ := hgood.equal_distances
    dsimp only [G]
    simp only [Subtype.dist_eq]
    rw [hF (hm 0),hF (hm 1),hF (hm 2),hF (hm 3),gd,gd,gd]
    exact ⟨congrArg (R⁻¹ * ·) h₁,congrArg (R⁻¹ * ·) h₂⟩
  · intro i j hij f hf
    rw [empirical_integral, empirical_prod_integral]
    apply normalized_sum_bound (by linarith)
      (by exact_mod_cast card_pos.mpr hA) (by exact_mod_cast card_pos.mpr hQ)
      (sum_nonneg (fun x _ => sum_nonneg (fun y _ => hf (F x,F y)))) hmass
    exact near_projection_le hgeo hsub i j hij (fun x y => f (F x,F y)) (fun x y => hf _)
  · intro x
    let o' := R • x + o
    have hInv : g o' = x := by simp [g,o',smul_smul,hR.ne']
    let B : Set D := {z | dist (z : Plane) x < 1/2}
    have hB : MeasurableSet B := (isOpen_lt (continuous_subtype_val.dist continuous_const)
      continuous_const).measurableSet
    rw [empirical_apply A hA F B hB]
    have hinc : A.filter (fun a => F a ∈ B) ⊆ inDisk A o' (R/2) := by
      intro a ha
      obtain ⟨ha,hax⟩ := mem_filter.mp ha
      change dist (F a : Plane) x < 1/2 at hax
      rw [hF ha,← hInv,gd,inv_mul_eq_div,div_lt_iff₀ hR] at hax
      exact mem_filter.mpr ⟨ha,by linarith⟩
    have hc := hsmall o'
    have hc' := card_le_card hinc
    have hcnt : 4 * (A.filter fun a => F a ∈ B).card ≤ 3 * A.card := by omega
    have hA' : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
    have hA'' : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast card_ne_zero.mpr hA
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simp only [ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_ofNat]
    rw [div_le_div_iff₀ hA' (by norm_num)]
    exact_mod_cast (show (A.filter fun a => F a ∈ B).card * 4 ≤ 3*A.card by omega)

end
end ErdosPinnedDistances

-- module Conjectures.ErdosPinnedDistanceDiameter
/- Finite-support obstruction from the general-position proof. The proof uses the Gram
identity for three vectors in the plane to avoid choosing a cyclic order on a convex hull. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

private def dot (A B : Plane) : ℝ := A 0 * B 0 + A 1 * B 1

private theorem squared_distance (a b : Plane) : dist a b ^ 2 = dot (a-b) (a-b) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs, dot, PiLp.sub_apply]
  ring

private theorem squared_distance_about (p a b : Plane) :
    dist a b ^ 2 = dot (a-p) (a-p) + dot (b-p) (b-p) - 2 * dot (a-p) (b-p) := by
  rw [squared_distance]
  simp only [dot, PiLp.sub_apply]
  ring

/-- Cramer's rule for three two-dimensional vectors, without dividing by the Gram determinant. -/
private theorem planar_gram (A B C Z : Plane) :
    (dot A A * dot C C - (dot A C)^2) * dot B Z =
      (dot C C * dot A B - dot A C * dot C B) * dot A Z +
      (dot A A * dot C B - dot A C * dot A B) * dot C Z := by
  unfold dot
  ring

/-- Among three diameter neighbors of a pin, choose two with the largest mutual distance.
The third neighbor has the original pin as its unique diameter neighbor. -/
theorem middle_diameter_neighbor {p a b c z : Plane} {R : ℝ}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : dist a p = R) (hb : dist b p = R) (hc : dist c p = R)
    (hacR : dist a c ≤ R) (habc : dist a b ≤ dist a c) (hcba : dist c b ≤ dist a c)
    (haz : dist a z ≤ R) (hcz : dist c z ≤ R) (hbz : dist b z = R) : z = p := by
  let A := a-p
  let B := b-p
  let C := c-p
  let Z := z-p
  let r := R^2
  have hR : 0 < R := lt_of_lt_of_le (dist_pos.mpr hac) hacR
  have hr : 0 < r := sq_pos_of_pos hR
  have hA : dot A A = r := (squared_distance a p).symm.trans (congrArg (· ^ 2) ha)
  have hB : dot B B = r := (squared_distance b p).symm.trans (congrArg (· ^ 2) hb)
  have hC : dot C C = r := (squared_distance c p).symm.trans (congrArg (· ^ 2) hc)
  have across : dist a c ^ 2 = r + r - 2 * dot A C := by
    rw [squared_distance_about p]; change dot A A + dot C C - _ = _; rw [hA,hC]
  have left : dist a b ^ 2 = r + r - 2 * dot A B := by
    rw [squared_distance_about p]; change dot A A + dot B B - _ = _; rw [hA,hB]
  have right : dist c b ^ 2 = r + r - 2 * dot C B := by
    rw [squared_distance_about p]; change dot C C + dot B B - _ = _; rw [hC,hB]
  have hAC : 0 < dot A C := by
    have hs : dist a c ^ 2 ≤ r := pow_le_pow_left₀ dist_nonneg hacR 2
    linarith
  have hAB : dot A B < r := by linarith [sq_pos_of_pos (dist_pos.mpr hab)]
  have hCB : dot C B < r := by linarith [sq_pos_of_pos (dist_pos.mpr hbc.symm)]
  have h₁ : dot A C ≤ dot A B := by linarith [pow_le_pow_left₀ dist_nonneg habc 2]
  have h₂ : dot A C ≤ dot C B := by linarith [pow_le_pow_left₀ dist_nonneg hcba 2]
  let L := r * dot A B - dot A C * dot C B
  let M := r * dot C B - dot A C * dot A B
  let D := r*r - (dot A C)^2
  have hL : 0 < L := by
    dsimp [L]
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr h₁), mul_pos hAC (sub_pos.mpr hCB)]
  have hM : 0 < M := by
    dsimp [M]
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr h₂), mul_pos hAC (sub_pos.mpr hAB)]
  have gram (Y : Plane) : D * dot B Y = L * dot A Y + M * dot C Y := by
    simpa only [hA,hC,D,L,M] using planar_gram A B C Y
  have hD : D < L + M := by
    apply lt_of_mul_lt_mul_right (a := r) _ hr.le
    have he := gram B
    rw [hB] at he
    nlinarith [mul_pos hL (sub_pos.mpr hAB), mul_pos hM (sub_pos.mpr hCB)]
  have balls (v : Plane) (hv : dot (v-p) (v-p) = r) (hz : dist v z ≤ R) :
      dot Z Z ≤ 2 * dot (v-p) Z := by
    have hsq := squared_distance_about p v z
    rw [hv] at hsq
    have hle : dist v z ^ 2 ≤ r := pow_le_pow_left₀ dist_nonneg hz 2
    change _ = r + dot Z Z - 2 * dot (v-p) Z at hsq
    linarith
  have eqB : dot Z Z = 2 * dot B Z := by
    have hsq := squared_distance_about p b z
    change _ = dot B B + dot Z Z - 2 * dot B Z at hsq
    rw [hB,hbz] at hsq
    change r = _ at hsq
    linarith
  by_contra hzp
  have hZ : 0 < dot Z Z := (squared_distance z p) ▸ sq_pos_of_pos (dist_pos.mpr hzp)
  have impossible := mul_pos (sub_pos.mpr hD) hZ
  have g := gram Z
  have e := congrArg (D * ·) eqB
  nlinarith [mul_nonneg hL.le (sub_nonneg.mpr (balls a hA haz)),
    mul_nonneg hM.le (sub_nonneg.mpr (balls c hC hcz))]

private theorem exists_diameter_pair {P : Finset Plane} (hP : 1 < P.card) :
    ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ dist a b := by
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp hP
  obtain ⟨⟨a,b⟩,hab,hmax⟩ := (P ×ˢ P).exists_max_image (fun z => dist z.1 z.2)
    ⟨(p,q), mem_product.mpr ⟨hp,hq⟩⟩
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  have H (x : Plane) (hx : x ∈ P) (y : Plane) (hy : y ∈ P) : dist x y ≤ dist a b := hmax (x,y) (mem_product.mpr ⟨hx,hy⟩)
  exact ⟨a,ha,b,hb,dist_pos.mp (lt_of_lt_of_le (dist_pos.mpr hpq) (H p hp q hq)),H⟩

/-- Every nontrivial finite planar set has a diameter endpoint with at most two diameter
neighbors. This excludes precisely the finite support in the written limiting argument. -/
theorem finite_diameter_obstruction {P : Finset Plane} (hP : 1 < P.card) :
    ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ (∀ x ∈ P, ∀ y ∈ P, dist x y ≤ dist p q) ∧
      (P.filter (fun z => dist z p = dist p q)).card ≤ 2 := by
  obtain ⟨p,hp,q,hq,hpq,H⟩ := exists_diameter_pair hP
  let R := dist p q
  let N := P.filter (fun z => dist z p = R)
  by_cases hN : N.card ≤ 2
  · exact ⟨p,hp,q,hq,hpq,H,hN⟩
  obtain ⟨a,ha,c,hc,hac,hmax⟩ := exists_diameter_pair (P := N) (by omega)
  have hpos : 0 < R := dist_pos.mpr hpq
  have haP := (mem_filter.mp ha).1
  have hcP := (mem_filter.mp hc).1
  have hx : ∃ b ∈ N, b ≠ a ∧ b ≠ c := by
    by_contra! hn
    have hsub : N ⊆ {a,c} := by
      intro z hz
      by_cases hza : z = a
      · simp [hza]
      · simp [hn z hz hza]
    exact hN ((card_le_card hsub).trans card_le_two)
  obtain ⟨b,hb,hba,hbc⟩ := hx
  have hbP := (mem_filter.mp hb).1
  have hbR : dist b p = R := (mem_filter.mp hb).2
  refine ⟨b,hbP,p,hp,dist_pos.mp (hbR ▸ hpos), ?_, ?_⟩
  · rw [hbR]; exact H
  · rw [hbR]
    have hsub : (P.filter (fun z => dist z b = R)) ⊆ {p} := by
      intro z hz
      obtain ⟨hzP,hzR⟩ := mem_filter.mp hz
      apply mem_singleton.mpr
      exact middle_diameter_neighbor hba.symm hbc hac (mem_filter.mp ha).2 hbR
        (mem_filter.mp hc).2 (H a haP c hcP) (hmax a ha b hb) (hmax c hc b hb)
        (H a haP z hzP) (H c hcP z hzP) ((dist_comm b z).trans hzR)
    exact (card_le_card hsub).trans (by simp)

/-- A finite nontrivial support cannot supply three distinct bases for every off-diagonal
pin–base pair. The limiting argument needs this only on the finite-support branch. -/
theorem finite_support_no_triple_completion {P : Finset Plane} (hP : 1 < P.card) :
    ¬ (∀ x ∈ P, ∀ a ∈ P, x ≠ a →
      ∃ b ∈ P, ∃ c ∈ P, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        dist x a = dist x b ∧ dist x a = dist x c) := by
  intro hall
  obtain ⟨p,hp,a,ha,hpa,_,hcard⟩ := finite_diameter_obstruction hP
  obtain ⟨b,hb,c,hc,hab,hac,hbc,hb',hc'⟩ := hall p hp a ha hpa
  apply (not_lt_of_ge hcard)
  exact two_lt_card_iff.mpr ⟨a,b,c,mem_filter.mpr ⟨ha,dist_comm ..⟩,
    mem_filter.mpr ⟨hb,(dist_comm ..).trans hb'.symm⟩,
    mem_filter.mpr ⟨hc,(dist_comm ..).trans hc'.symm⟩,hab,hac,hbc⟩

end
end ErdosPinnedDistances

-- module Conjectures.ErdosPinnedDistanceGeometry
/- Carrier lines in the arbitrary-collinearity proof and the circle obstruction in the
general-position proof. -/

namespace ErdosPinnedDistances
open Finset AffineSubspace EuclideanGeometry
noncomputable section
open Classical

private theorem three_on_circle {a b c : Plane} (h : ¬Collinear ℝ ({a,b,c} : Set Plane)) :
    ∃ o : Plane, dist o a = dist o b ∧ dist o a = dist o c := by
  let T : Affine.Simplex ℝ Plane 2 := ⟨![a,b,c], affineIndependent_iff_not_collinear_set.mpr h⟩
  have h0 : dist T.circumcenter a = T.circumradius := T.dist_circumcenter_eq_circumradius' 0
  have h1 : dist T.circumcenter b = T.circumradius := T.dist_circumcenter_eq_circumradius' 1
  have h2 : dist T.circumcenter c = T.circumradius := T.dist_circumcenter_eq_circumradius' 2
  exact ⟨_, h0.trans h1.symm, h0.trans h2.symm⟩

/-- Four distinct endpoints reflected in a common axis share a carrier line when no four
sites are cocircular. The circumcenter of any noncollinear triple would serve all four. -/
theorem reflected_pairs_collinear {P : Finset Plane} (h : NoFourCocircular P)
    {a b c d : Plane} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (axis : perpBisector a b = perpBisector c d) : Collinear ℝ ({a,b,c,d} : Set Plane) := by
  have h4 (o : Plane) (h₁ : dist o a = dist o b) (h₂ : dist o a = dist o c)
      (h₃ : dist o c = dist o d) : False := by
    have hs : ({a,b,c,d} : Finset Plane) ⊆ P.filter (fun z => dist o z = dist o a) := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact mem_filter.mpr ⟨ha,rfl⟩
      · exact mem_filter.mpr ⟨hb,h₁.symm⟩
      · exact mem_filter.mpr ⟨hc,h₂.symm⟩
      · exact mem_filter.mpr ⟨hd,(h₂.trans h₃).symm⟩
    have hcard := (card_le_card hs).trans (h o (dist o a))
    simp [hab,hac,had,hbc,hbd,hcd] at hcard
  have same (o : Plane) (h₁ : dist o a = dist o b) : dist o c = dist o d := by
    apply mem_perpBisector_iff_dist_eq.mp
    rw [← axis]; exact mem_perpBisector_iff_dist_eq.mpr h₁
  have hc' : Collinear ℝ ({a,b,c} : Set Plane) := by
    by_contra hn
    obtain ⟨o,h₁,h₂⟩ := three_on_circle hn
    exact h4 o h₁ h₂ (same o h₁)
  have hd' : Collinear ℝ ({a,b,d} : Set Plane) := by
    by_contra hn
    obtain ⟨o,h₁,h₂⟩ := three_on_circle hn
    have h₃ := same o h₁
    exact h4 o h₁ (h₂.trans h₃.symm) h₃
  have h' := (hc'.collinear_insert_iff_of_ne (p₁ := d) (by simp : a ∈ _) (by simp : b ∈ _) hab)
  have e₃ : ({d,a,b} : Set Plane) = {a,b,d} := by ext z; simp; tauto
  have e₄ : ({d,a,b,c} : Set Plane) = {a,b,c,d} := by ext z; simp; tauto
  rw [e₃,e₄] at h'
  exact h'.mpr hd'

/-- Three distinct points on one circle cannot all be equidistant from a different center. -/
theorem three_bases_force_center {o x a b c : Plane} {R r : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : dist a o = R) (hb : dist b o = R) (hc : dist c o = R)
    (ha' : dist a x = r) (hb' : dist b x = r) (hc' : dist c x = r) : x = o := by
  by_contra h
  rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp [Plane]) h hab
    ha' hb' hc' ha hb hc with he | he
  · exact hac he.symm
  · exact hbc he.symm

/-- The circle-plus-center alternative in the general-position limit cannot supply three
distinct bases for a pin on the outer circle at a radius other than its distance to the center. -/
theorem circle_center_obstruction {K : Set Plane} {o x a b c : Plane} {R r : ℝ}
    (hK : ∀ z ∈ K, z = o ∨ dist z o = R)
    (hx : x ≠ o) (hr : r ≠ dist o x) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha' : dist a x = r) (hb' : dist b x = r) (hc' : dist c x = r) : False := by
  have outer (z : Plane) (hz : z ∈ K) (hd : dist z x = r) : dist z o = R := by
    rcases hK z hz with rfl | h
    · exact (hr hd.symm).elim
    · exact h
  exact hx (three_bases_force_center hab hac hbc (outer _ ha ha') (outer _ hb hb')
    (outer _ hc hc') ha' hb' hc')

end
end ErdosPinnedDistances

-- module Conjectures.ErdosPinnedDistanceLimit
/- Support obstructions for the equal-distance, pairwise independent limiting law. -/

namespace ErdosPinnedDistances
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
open Classical

/-- Coordinate 0 is the pin and coordinates 1, 2, 3 are the bases. A pair law is the
product of two copies of the same site law. -/
structure LimitLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ν : Measure Plane)
    (Z : Fin 4 → Ω → Plane) : Prop where
  pair : ∀ i j, i ≠ j → MeasurePreserving (fun ω => (Z i ω,Z j ω)) μ (ν.prod ν)
  radii : ∀ᵐ ω ∂μ, dist (Z 0 ω) (Z 1 ω) = dist (Z 0 ω) (Z 2 ω) ∧
    dist (Z 0 ω) (Z 1 ω) = dist (Z 0 ω) (Z 3 ω)

namespace LimitLaw
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure Plane}
variable [IsProbabilityMeasure ν] {Z : Fin 4 → Ω → Plane}

theorem marginal (H : LimitLaw μ ν Z) (i : Fin 4) : MeasurePreserving (Z i) μ ν := by
  obtain ⟨j,hj⟩ := exists_ne i
  exact (measurePreserving_fst (μ := ν) (ν := ν)).comp (H.pair i j hj.symm)

theorem in_support (H : LimitLaw μ ν Z) (i : Fin 4) : ∀ᵐ ω ∂μ, Z i ω ∈ ν.support :=
  (H.marginal i).quasiMeasurePreserving.ae ν.support_mem_ae

variable [IsProbabilityMeasure μ]

/-- Each diagonal has the same pair-law mass. Equality of pin and first base forces
equality of all four coordinates, exhausting that mass on every base diagonal. -/
theorem distinct_bases (H : LimitLaw μ ν Z) : ∀ᵐ ω ∂μ, Z 0 ω ≠ Z 1 ω →
    Z 1 ω ≠ Z 2 ω ∧ Z 1 ω ≠ Z 3 ω ∧ Z 2 ω ≠ Z 3 ω := by
  let D (i j : Fin 4) := {ω | Z i ω = Z j ω}
  have diagonal (i j : Fin 4) (hij : i ≠ j) :
      μ (D i j) = ν.prod ν (Set.diagonal Plane) :=
    (H.pair i j hij).measure_preimage isClosed_diagonal.measurableSet.nullMeasurableSet
  have allEq : ∀ᵐ ω ∂μ, Z 0 ω = Z 1 ω → ∀ i, Z i ω = Z 0 ω := by
    filter_upwards [H.radii] with ω h h01
    obtain ⟨h₂,h₃⟩ := h
    rw [← h01,dist_self,eq_comm,dist_eq_zero] at h₂ h₃
    intro i
    fin_cases i <;> first | rfl | exact h01.symm | exact h₂.symm | exact h₃.symm
  have eqD (i j : Fin 4) (hij : i ≠ j) : D 0 1 =ᵐ[μ] D i j := by
    apply ae_eq_of_ae_subset_of_measure_ge
    · filter_upwards [allEq] with ω h
      intro h01
      exact (h h01 i).trans (h h01 j).symm
    · rw [diagonal 0 1 (by decide),diagonal i j hij]
    · exact (measurableSet_eq_fun (H.marginal 0).measurable
        (H.marginal 1).measurable).nullMeasurableSet
    · exact measure_ne_top μ (D i j)
  filter_upwards [eqD 1 2 (by decide),eqD 1 3 (by decide),eqD 2 3 (by decide)] with ω h₁ h₂ h₃
  change (Z 0 ω = Z 1 ω) = (Z 1 ω = Z 2 ω) at h₁
  change (Z 0 ω = Z 1 ω) = (Z 1 ω = Z 3 ω) at h₂
  change (Z 0 ω = Z 1 ω) = (Z 2 ω = Z 3 ω) at h₃
  intro hn
  exact ⟨fun e => hn (h₁.mpr e), fun e => hn (h₂.mpr e), fun e => hn (h₃.mpr e)⟩

omit [IsProbabilityMeasure ν] in
private theorem atom_of_finite_support (hf : ν.support.Finite) {x : Plane} (hx : x ∈ ν.support) :
    ν {x} ≠ 0 := by
  intro hzero
  have hn : ∀ᵐ z ∂ν, z ≠ x := by simpa [ae_iff] using hzero
  have hs : ν.support \ {x} ∈ ae ν := by
    filter_upwards [ν.support_mem_ae,hn] with z hz hnz
    exact ⟨hz,hnz⟩
  exact (ν.support_subset_of_isClosed (hf.sdiff.isClosed) hs hx).2 rfl

theorem finite_support_impossible (H : LimitLaw μ ν Z) (hf : ν.support.Finite)
    (hK : ν.support.Nontrivial) : False := by
  let P := hf.toFinset
  have hmem (x : Plane) : x ∈ P ↔ x ∈ ν.support := hf.mem_toFinset
  have hcard : 1 < P.card := by
    obtain ⟨x,hx,a,ha,hxa⟩ := hK
    exact Finset.one_lt_card.mpr ⟨x,(hmem x).mpr hx,a,(hmem a).mpr ha,hxa⟩
  apply finite_support_no_triple_completion hcard
  intro x hx a ha hxa
  let E := (fun ω => (Z 0 ω,Z 1 ω)) ⁻¹' (({x} : Set Plane) ×ˢ {a})
  have hE : μ E ≠ 0 := by
    change μ ((fun ω => (Z 0 ω,Z 1 ω)) ⁻¹' _) ≠ 0
    rw [(H.pair 0 1 (by decide)).measure_preimage
      ((measurableSet_singleton x).prod (measurableSet_singleton a)).nullMeasurableSet,
      Measure.prod_prod]
    exact mul_ne_zero (atom_of_finite_support hf ((hmem x).mp hx))
      (atom_of_finite_support hf ((hmem a).mp ha))
  have regular : ∀ᵐ ω ∂μ, Z 2 ω ∈ ν.support ∧ Z 3 ω ∈ ν.support ∧
      (Z 0 ω ≠ Z 1 ω → Z 1 ω ≠ Z 2 ω ∧ Z 1 ω ≠ Z 3 ω ∧ Z 2 ω ≠ Z 3 ω) ∧
      dist (Z 0 ω) (Z 1 ω) = dist (Z 0 ω) (Z 2 ω) ∧
      dist (Z 0 ω) (Z 1 ω) = dist (Z 0 ω) (Z 3 ω) := by
    exact (H.in_support 2).and ((H.in_support 3).and (H.distinct_bases.and H.radii))
  obtain ⟨ω,hω,h₂,h₃,hd,hr⟩ := ((frequently_ae_mem_iff.mpr hE).and_eventually regular).exists
  obtain ⟨rfl,rfl⟩ := (hω : Z 0 ω = x ∧ Z 1 ω = a)
  obtain ⟨h₁₂,h₁₃,h₂₃⟩ := hd hxa
  exact ⟨_,(hmem _).mpr h₂,_,(hmem _).mpr h₃,h₁₂,h₁₃,h₂₃,hr⟩


private theorem support_pair {x y : Plane} (hx : x ∈ ν.support) (hy : y ∈ ν.support) :
    (x,y) ∈ (ν.prod ν).support := by
  apply (Measure.mem_support_iff_forall _).mpr
  intro S hS
  obtain ⟨U,V,hU,hxU,hV,hyV,hsub⟩ := mem_nhds_prod_iff'.mp hS
  have u := (Measure.mem_support_iff_forall _).mp hx U (hU.mem_nhds hxU)
  have v := (Measure.mem_support_iff_forall _).mp hy V (hV.mem_nhds hyV)
  exact lt_of_lt_of_le (by rw [Measure.prod_prod]; exact pos_iff_ne_zero.mpr (mul_ne_zero u.ne' v.ne')) (measure_mono hsub)

omit [IsProbabilityMeasure μ] in
/-- A relation which is closed in two coordinates and holds almost surely holds throughout
the product of the two supports. -/
theorem closed_pair {S : Set (Plane × Plane)} (H : LimitLaw μ ν Z) (hS : IsClosed S)
    (h : ∀ᵐ ω ∂μ, (Z 0 ω, Z 1 ω) ∈ S) {x y : Plane} (hx : x ∈ ν.support)
    (hy : y ∈ ν.support) : (x,y) ∈ S := by
  apply (ν.prod ν).support_subset_of_isClosed hS _ (support_pair hx hy)
  change (ν.prod ν) Sᶜ = 0
  rw [← (H.pair 0 1 (by decide)).measure_preimage hS.measurableSet.compl.nullMeasurableSet]
  exact h

/-- The remaining radial support from the critical-set classification is impossible even
when the limiting measure has atoms. -/
theorem infinite_circle_support_impossible (H : LimitLaw μ ν Z) (hfin : ν.support.Infinite)
    (o : Plane) (R : ℝ) (hK : ∀ z ∈ ν.support, z = o ∨ dist z o = R) : False := by
  let S := {q : Plane × Plane | q.1 = o ∨ q.1 = q.2 ∨ dist q.1 q.2 = dist o q.1}
  have hS : IsClosed S :=
    (isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_fst continuous_snd).union
        (isClosed_eq (continuous_fst.dist continuous_snd) (continuous_const.dist continuous_fst)))
  have aeS : ∀ᵐ ω ∂μ, (Z 0 ω, Z 1 ω) ∈ S := by
    filter_upwards [H.radii,H.distinct_bases,H.in_support 1,H.in_support 2,H.in_support 3]
      with ω hr hd ha hb hc
    by_contra hn
    change ¬(_ ∨ _ ∨ _) at hn
    push Not at hn
    obtain ⟨hxo,hxa,hr₀⟩ := hn
    obtain ⟨hab,hac,hbc⟩ := hd hxa
    exact circle_center_obstruction hK hxo hr₀ ha hb hc hab hac hbc
      (dist_comm ..) ((dist_comm ..).trans hr.1.symm) ((dist_comm ..).trans hr.2.symm)
  obtain ⟨x,hx,hxo⟩ := hfin.exists_notMem_finset {o}
  obtain ⟨a,ha,ha'⟩ := hfin.exists_notMem_finset {x,o}
  obtain ⟨b,hb,hb'⟩ := hfin.exists_notMem_finset {a,x,o}
  obtain ⟨c,hc,hc'⟩ := hfin.exists_notMem_finset {b,a,x,o}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxo ha' hb' hc'
  have equi (z : Plane) (hz : z ∈ ν.support) (hzx : z ≠ x) : dist z x = dist o x := by
    have he : (x,z) ∈ S := H.closed_pair hS aeS hx hz
    exact (dist_comm z x).trans ((he.resolve_left hxo).resolve_left hzx.symm)
  exact hxo (three_bases_force_center (Ne.symm hb'.1) (Ne.symm hc'.2.1) (Ne.symm hc'.1)
    ((hK _ ha).resolve_left ha'.2) ((hK _ hb).resolve_left hb'.2.2)
    ((hK _ hc).resolve_left hc'.2.2.2)
    (equi _ ha ha'.1) (equi _ hb hb'.2.1) (equi _ hc hc'.2.2.1))


omit [IsProbabilityMeasure μ] in
/-- The diagonal tuple over every support point belongs to every closed full-measure
quadruple relation. Only the pin and first base need to be independently close to the point. -/
theorem diagonal_of_closed (H : LimitLaw μ ν Z) {S : Set (Fin 4 → Plane)} (hS : IsClosed S)
    (h : ∀ᵐ ω ∂μ, (fun i => Z i ω) ∈ S) {p : Plane} (hp : p ∈ ν.support) :
    (fun _ => p) ∈ S := by
  rw [← hS.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  let B := Metric.ball p (ε/4)
  let E := (fun ω => (Z 0 ω,Z 1 ω)) ⁻¹' (B ×ˢ B)
  have hpB : 0 < ν B := (Measure.mem_support_iff_forall _).mp hp B (Metric.ball_mem_nhds _ (by positivity))
  have hE : μ E ≠ 0 := by
    change μ ((fun ω => (Z 0 ω,Z 1 ω)) ⁻¹' _) ≠ 0
    rw [(H.pair 0 1 (by decide)).measure_preimage
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet).nullMeasurableSet,
      Measure.prod_prod]
    exact mul_ne_zero hpB.ne' hpB.ne'
  obtain ⟨ω,hω,hωS,h₂,h₃⟩ := ((frequently_ae_mem_iff.mpr hE).and_eventually (h.and H.radii)).exists
  obtain ⟨h₀,h₁⟩ := (hω : dist (Z 0 ω) p < ε/4 ∧ dist (Z 1 ω) p < ε/4)
  change dist (Z 0 ω) p < ε/4 at h₀
  change dist (Z 1 ω) p < ε/4 at h₁
  refine ⟨fun i => Z i ω,hωS,(dist_pi_lt_iff hε).mpr ?_⟩
  intro i
  have near (j : Fin 4) (hj : dist (Z 0 ω) (Z 1 ω) = dist (Z 0 ω) (Z j ω)) :
      dist p (Z j ω) < ε := by
    have hh := dist_triangle (Z 0 ω) p (Z 1 ω)
    have ht := dist_triangle p (Z 0 ω) (Z j ω)
    linarith [dist_comm p (Z 1 ω),dist_comm p (Z 0 ω)]
  fin_cases i
  · change dist p (Z 0 ω) < ε
    rw [dist_comm]; linarith
  · exact near 1 rfl
  · exact near 2 h₂
  · exact near 3 h₃

end LimitLaw
end
end ErdosPinnedDistances

-- module Conjectures.ErdosPinnedDistanceWeakCompact
/- Weak extraction on the fixed compact disk after deleting escaping sites and quadruples. -/

namespace ErdosPinnedDistances
open MeasureTheory Filter Set
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
open Classical

abbrev Disk := ↥(Metric.closedBall (0 : Plane) 3)
abbrev DiskQuad := Fin 4 → Disk

private theorem eq_probability_of_test_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [HasOuterApproxClosed X] (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ f : X →ᵇ ℝ, (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  have leAll (f : X →ᵇ ℝ) : (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν := by
    have h' := h (f + BoundedContinuousFunction.const X ‖f‖) (fun x => by
      change 0 ≤ f x + ‖f‖
      linarith [(abs_le.mp (f.norm_coe_le_norm x)).1])
    change (∫ x, f x + ‖f‖ ∂μ) ≤ ∫ x, f x + ‖f‖ ∂ν at h'
    rw [integral_add (f.integrable μ) (integrable_const _),
      integral_add (f.integrable ν) (integrable_const _)] at h'
    simpa using h'
  intro f
  have hn := leAll (-f)
  change (∫ x, -(f x) ∂μ) ≤ ∫ x, -(f x) ∂ν at hn
  rw [integral_neg,integral_neg] at hn
  exact le_antisymm (leAll f) (neg_le_neg_iff.mp hn)

private def diskRelation : Set DiskQuad := {z |
  dist (z 0 : Plane) (z 1) = dist (z 0) (z 2) ∧ dist (z 0 : Plane) (z 1) = dist (z 0) (z 3)}

private theorem closed_diskRelation : IsClosed diskRelation := by
  apply IsClosed.inter <;> apply isClosed_eq <;> fun_prop

/-- Compactness, convergence of the product laws, and the positive-mass normalization
produce the exact limiting configuration in the general-position proof. -/
theorem noThree_compact_limit (s : ℕ → ProbabilityMeasure Disk)
    (q : ℕ → ProbabilityMeasure DiskQuad) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 1))
    (hrad : ∀ n, ∀ᵐ z ∂(q n : Measure DiskQuad),
      dist (z 0 : Plane) (z 1) = dist (z 0) (z 2) ∧ dist (z 0 : Plane) (z 1) = dist (z 0) (z 3))
    (hdom : ∀ n (i j : Fin 4), i ≠ j → ∀ f : (Disk × Disk) →ᵇ ℝ, (∀ z, 0 ≤ f z) →
      r n * (∫ z, f (z i,z j) ∂(q n : Measure DiskQuad)) ≤
        ∫ z, f z ∂((s n : Measure Disk).prod (s n : Measure Disk)))
    (hsmall : ∀ n (x : Plane), (s n : Measure Disk) {z | dist (z : Plane) x < 1/2} ≤
      (3/4 : ℝ≥0∞)) :
    ∃ (μ : ProbabilityMeasure (Fin 4 → Plane)) (ν : ProbabilityMeasure Plane),
      IsCompact (ν : Measure Plane).support ∧ (ν : Measure Plane).support.Nontrivial ∧
      LimitLaw (μ : Measure (Fin 4 → Plane)) (ν : Measure Plane) (fun i ω => ω i) := by
  let : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨⟨s₀,q₀⟩,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq (fun n => (s n,q n))
  have hs : Tendsto (s ∘ φ) atTop (𝓝 s₀) := continuous_fst.continuousAt.tendsto.comp hlim
  have hq : Tendsto (q ∘ φ) atTop (𝓝 q₀) := continuous_snd.continuousAt.tendsto.comp hlim
  have hprod : Tendsto (fun n => (s (φ n)).prod (s (φ n))) atTop (𝓝 (s₀.prod s₀)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hs.prodMk_nhds hs)
  have pair (i j : Fin 4) (hij : i ≠ j) : MeasurePreserving (fun z : DiskQuad => (z i,z j))
      (q₀ : Measure DiskQuad) ((s₀ : Measure Disk).prod (s₀ : Measure Disk)) := by
    let pairMap : C(DiskQuad,Disk × Disk) := ⟨fun z => (z i,z j),by fun_prop⟩
    refine ⟨pairMap.continuous.measurable,?_⟩
    haveI := Measure.isProbabilityMeasure_map (μ := (q₀ : Measure DiskQuad)) pairMap.continuous.measurable.aemeasurable
    apply eq_probability_of_test_le
    intro f hf
    change (∫ z, f z ∂Measure.map pairMap (q₀ : Measure DiskQuad)) ≤ _
    rw [MeasureTheory.integral_map pairMap.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    have hfq := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hq (f.compContinuous pairMap)
    have hfs := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hprod f
    have hl := le_of_tendsto_of_tendsto' ((hr.comp hφ.tendsto_atTop).mul hfq) hfs
      (fun n => hdom (φ n) i j hij f hf)
    simpa [pairMap] using hl
  have qrad : diskRelation ∈ ae (q₀ : Measure DiskQuad) := by
    have h0 (n : ℕ) : (q (φ n) : Measure DiskQuad) diskRelationᶜ = 0 := hrad (φ n)
    have hp := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hq closed_diskRelation.isOpen_compl
    change _ ≤ atTop.liminf (fun n => (q (φ n) : Measure DiskQuad) diskRelationᶜ) at hp
    change (q₀ : Measure DiskQuad) diskRelationᶜ = 0
    simpa [h0] using hp
  let lift (z : DiskQuad) (i : Fin 4) := (z i : Plane)
  have liftC : Continuous lift := continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  let μ := q₀.map liftC.measurable.aemeasurable
  let ν := s₀.map (measurable_subtype_coe (p := fun z : Plane => z ∈ Metric.closedBall (0 : Plane) 3)).aemeasurable
  have emb : MeasurePreserving (Subtype.val : Disk → Plane) (s₀ : Measure Disk) (ν : Measure Plane) :=
    ⟨measurable_subtype_coe,rfl⟩
  have diskAE : Metric.closedBall (0 : Plane) 3 ∈ ae (ν : Measure Plane) := by
    apply (mem_ae_map_iff measurable_subtype_coe.aemeasurable Metric.isClosed_closedBall.measurableSet).mpr
    exact ae_of_all _ (fun z => z.property)
  refine ⟨μ,ν,(isCompact_closedBall (0 : Plane) 3).of_isClosed_subset
    Measure.isClosed_support ((ν : Measure Plane).support_subset_of_isClosed Metric.isClosed_closedBall diskAE),?_,?_⟩
  · by_contra! hn
    obtain ⟨x,hx⟩ := (ν : Measure Plane).nonempty_support (NeZero.ne _)
    let U := Metric.ball x (1/2)
    have hfull : U ∈ ae (ν : Measure Plane) := by
      filter_upwards [(ν : Measure Plane).support_mem_ae] with y hy
      have he : y = x := hn hy hx
      rw [he]; exact Metric.mem_ball_self (by norm_num)
    have h1 : (ν : Measure Plane) U = 1 := by
      rw [← measure_univ (μ := (ν : Measure Plane))]
      exact measure_congr (Filter.eventuallyEq_univ.mpr hfull)
    have hop : IsOpen ((Subtype.val : Disk → Plane) ⁻¹' U) := Metric.isOpen_ball.preimage continuous_subtype_val
    have hp := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hs hop
    have hlimSup : atTop.liminf (fun n => (s (φ n) : Measure Disk) (Subtype.val ⁻¹' U)) ≤ (3/4 : ℝ≥0∞) :=
      liminf_le_of_le (by isBoundedDefault) (fun b hb => by
        obtain ⟨n,hn⟩ := hb.exists
        exact hn.trans (hsmall (φ n) x))
    have hle := hp.trans hlimSup
    rw [emb.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet,h1] at hle
    have hreal := ENNReal.toReal_mono (by finiteness) hle
    norm_num [ENNReal.toReal_div] at hreal
  · constructor
    · intro i j hij
      have he := (emb.prod emb).comp (pair i j hij)
      refine ⟨by fun_prop,?_⟩
      change Measure.map _ (Measure.map lift (q₀ : Measure DiskQuad)) = _
      rw [Measure.map_map (by fun_prop) liftC.measurable]
      exact he.map_eq
    · let R : Set (Fin 4 → Plane) := {z | dist (z 0) (z 1) = dist (z 0) (z 2) ∧
          dist (z 0) (z 1) = dist (z 0) (z 3)}
      have hR : IsClosed R := by apply IsClosed.inter <;> apply isClosed_eq <;> fun_prop
      change R ∈ ae (Measure.map lift (q₀ : Measure DiskQuad))
      exact (mem_ae_map_iff liftC.measurable.aemeasurable hR.measurableSet).mpr qrad

end
end ErdosPinnedDistances

-- module Conjectures.ErdosPinnedDistanceCritical
/- Classification of the critical set after translation and orthogonal diagonalization of the
quartic in the paraboloid-lift proof. Coordinates are the two real entries after that change. -/

namespace ErdosPinnedDistances
open Polynomial
open scoped Polynomial

def radiusSq (p : ℝ × ℝ) : ℝ := p.1^2 + p.2^2

/-- Divide the two critical equations by their common, nonzero leading coefficient. -/
def criticalSet (b c u v : ℝ) : Set (ℝ × ℝ) :=
  {p | (radiusSq p - b) * p.1 = u ∧ (radiusSq p - c) * p.2 = v}

private noncomputable def radialPolynomial (b c u v : ℝ) : ℝ[X] :=
  X * (X - C b)^2 * (X - C c)^2 - C (u^2) * (X - C c)^2 - C (v^2) * (X - C b)^2

private theorem radialPolynomial_ne_zero (b c u v : ℝ) : radialPolynomial b c u v ≠ 0 := by
  have hd : (radialPolynomial b c u v).natDegree = 5 := by
    unfold radialPolynomial
    compute_degree!
  intro he
  simp [he] at hd

theorem critical_radius_isRoot {b c u v : ℝ} {p : ℝ × ℝ} (h : p ∈ criticalSet b c u v) :
    (radialPolynomial b c u v).IsRoot (radiusSq p) := by
  obtain ⟨h₁,h₂⟩ := h
  simp only [Polynomial.IsRoot.def, radialPolynomial, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  rw [← h₁, ← h₂]
  unfold radiusSq
  ring

private theorem finite_square_fiber (r : ℝ) : Set.Finite {x : ℝ | x^2 = r} := by
  let q : ℝ[X] := X^2 - C r
  have hd : q.natDegree = 2 := by dsimp [q]; compute_degree!
  have hq : q ≠ 0 := by intro he; simp [he] at hd
  apply (finite_setOfPred_isRoot hq).subset
  intro x hx
  simp [Polynomial.IsRoot.def, q, show x^2 = r from hx]

private theorem finite_critical_slice {b c u v s : ℝ} (h : s ≠ b ∨ s ≠ c) :
    Set.Finite {p ∈ criticalSet b c u v | radiusSq p = s} := by
  rcases h with hb | hc
  · let k := u / (s - b)
    apply ((Set.finite_singleton k).prod (finite_square_fiber (s-k^2))).subset
    rintro ⟨x,y⟩ ⟨⟨hx,_⟩,hs⟩
    rw [hs] at hx
    have hk : x = k := (eq_div_iff (sub_ne_zero.mpr hb)).mpr (by simpa only [mul_comm] using hx)
    exact ⟨hk, by change y^2 = s-k^2; change x^2+y^2 = s at hs; rw [← hk]; linarith⟩
  · let k := v / (s - c)
    apply ((finite_square_fiber (s-k^2)).prod (Set.finite_singleton k)).subset
    rintro ⟨x,y⟩ ⟨⟨_,hy⟩,hs⟩
    rw [hs] at hy
    have hk : y = k := (eq_div_iff (sub_ne_zero.mpr hc)).mpr (by simpa only [mul_comm] using hy)
    exact ⟨by change x^2 = s-k^2; change x^2+y^2 = s at hs; rw [← hk]; linarith, hk⟩

/-- An infinite critical set forces equal quadratic coefficients and vanishing linear part.
In this case all critical points lie at the origin or at one squared radius. -/
theorem criticalSet_finite_or_radial (b c u v : ℝ) :
    (criticalSet b c u v).Finite ∨
      (b = c ∧ u = 0 ∧ v = 0 ∧ ∀ p ∈ criticalSet b c u v, p = (0,0) ∨ radiusSq p = b) := by
  by_cases deg : b = c ∧ u = 0 ∧ v = 0
  · right
    refine ⟨deg.1,deg.2.1,deg.2.2, ?_⟩
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases hs : radiusSq (x,y) = b
    · exact Or.inr hs
    apply Or.inl
    rw [deg.2.1] at hx
    rw [← deg.1,deg.2.2] at hy
    exact Prod.ext ((mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr hs))
      ((mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr hs))
  left
  have roots := finite_setOfPred_isRoot (radialPolynomial_ne_zero b c u v)
  let S (s : ℝ) := {p ∈ criticalSet b c u v | radiusSq p = s}
  have hf (s : ℝ) : (S s).Finite := by
    by_cases h : s ≠ b ∨ s ≠ c
    · exact finite_critical_slice h
    push Not at h
    apply Set.finite_empty.subset
    rintro p ⟨⟨hx,hy⟩,hs⟩
    rw [hs,h.1] at hx
    rw [hs,h.2] at hy
    simp only [sub_self, zero_mul] at hx hy
    exact (deg ⟨h.1.symm.trans h.2, hx.symm, hy.symm⟩).elim
  apply (roots.biUnion (fun s _ => hf s)).subset
  intro p hp
  exact Set.mem_iUnion₂.mpr ⟨radiusSq p, critical_radius_isRoot hp, hp, rfl⟩

end ErdosPinnedDistances

-- module Conjectures.ErdosPinnedDistanceParaboloid
/- Criticality in the original coordinates. Elimination also handles a nondiagonal quadratic
part, so diagonalizing the quadratic part is unnecessary in the algebraic proof. -/

namespace ErdosPinnedDistances
open Polynomial
open scoped Polynomial
noncomputable section

private def mixedSet (b c m u v : ℝ) : Set (ℝ × ℝ) :=
  {p | (radiusSq p - b) * p.1 + m*p.2 = u ∧ m*p.1 + (radiusSq p - c)*p.2 = v}

private theorem mixedSet_finite (b c m u v : ℝ) (hm : m ≠ 0) : (mixedSet b c m u v).Finite := by
  let det : ℝ[X] := (X-C b)*(X-C c)-C (m^2)
  let f : ℝ[X] := C u * (X-C c) - C (m*v)
  let g : ℝ[X] := C v * (X-C b) - C (m*u)
  let q : ℝ[X] := X * det^2 - f^2 - g^2
  have hd : q.natDegree = 5 := by dsimp [q,det,f,g]; compute_degree!
  have hq : q ≠ 0 := by intro he; simp [he] at hd
  have root {p : ℝ × ℝ} (hp : p ∈ mixedSet b c m u v) : q.IsRoot (radiusSq p) := by
    obtain ⟨h₁,h₂⟩ := hp
    simp only [IsRoot.def,q,det,f,g,eval_sub,eval_mul,eval_pow,eval_C,eval_X]
    rw [← h₁, ← h₂]
    unfold radiusSq
    ring
  let S (s : ℝ) := {p ∈ mixedSet b c m u v | radiusSq p = s}
  have slice (s : ℝ) : (S s).Finite := by
    let poly : ℝ[X] := C (m^2)*X^2 + (C u - C (s-b)*X)^2 - C (m^2*s)
    have hp : poly ≠ 0 := by
      intro h
      have coeff := congrArg (fun t : ℝ[X] => t.coeff 2) h
      have ident : poly.coeff 2 = m^2 + (s-b)^2 := by
        dsimp only [poly]
        compute_degree!
        ring
      rw [ident,coeff_zero] at coeff
      nlinarith [sq_pos_of_ne_zero hm,sq_nonneg (s-b)]
    apply ((finite_setOfPred_isRoot hp).image (fun x => (x,(u-(s-b)*x)/m))).subset
    rintro ⟨x,y⟩ ⟨⟨hx,_⟩,hs⟩
    rw [hs] at hx
    change (s-b)*x + m*y = u at hx
    change x^2+y^2 = s at hs
    refine ⟨x, ?_, Prod.ext rfl ?_⟩
    · change poly.IsRoot x
      simp only [IsRoot.def,poly,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C]
      rw [← hx, ← hs]
      ring
    · apply (div_eq_iff hm).mpr; linarith [mul_comm m y]
  apply ((finite_setOfPred_isRoot hq).biUnion (fun s _ => slice s)).subset
  intro p hp
  exact Set.mem_iUnion₂.mpr ⟨radiusSq p,root hp,hp,rfl⟩

/-- The two tangent components of the normality equation for the lifted paraboloid.
The six quadratic coefficients are the entries of a symmetric three-by-three matrix,
and the remaining three coefficients are the constant vector from centering. -/
def normalSet (a b c d e f l m n : ℝ) : Set (ℝ × ℝ) :=
  {p | let x := p.1; let y := p.2; let s := radiusSq p
       let t := d*x + e*y + f*s + n
       (a*x + b*y + d*s + l) + 2*x*t = 0 ∧ (b*x + c*y + e*s + m) + 2*y*t = 0}

/-- The normality condition from the covariance argument forces finitely many points
or one circle together with its center, in the original coordinates. -/
theorem normalSet_finite_or_circle (a b c d e f l m n : ℝ) (hf : f ≠ 0) :
    (normalSet a b c d e f l m n).Finite ∨ ∃ o : ℝ × ℝ, ∃ s : ℝ,
      ∀ p ∈ normalSet a b c d e f l m n, p = o ∨ radiusSq (p-o) = s := by
  let i := -d/(2*f)
  let j := -e/(2*f)
  let k := n - f*(i^2+j^2)
  let B := -(a-4*f*i^2+2*k)/(2*f)
  let C := -(c-4*f*j^2+2*k)/(2*f)
  let M := (b-4*f*i*j)/(2*f)
  let U := -(a*i+b*j-2*f*i*(i^2+j^2)+l+2*i*k)/(2*f)
  let V := -(b*i+c*j-2*f*j*(i^2+j^2)+m+2*j*k)/(2*f)
  have hi : d = -2*f*i := by dsimp [i]; field_simp
  have hj : e = -2*f*j := by dsimp [j]; field_simp
  let shift (p : ℝ × ℝ) := p - (i,j)
  have hs {p : ℝ × ℝ} (hp : p ∈ normalSet a b c d e f l m n) :
      shift p ∈ mixedSet B C M U V := by
    rcases p with ⟨x,y⟩
    obtain ⟨h₁,h₂⟩ := hp
    dsimp [radiusSq] at h₁ h₂
    rw [hi,hj] at h₁ h₂
    constructor
    · dsimp [shift,radiusSq,B,M,U,k]
      field_simp
      linear_combination h₁
    · dsimp [shift,radiusSq,C,M,V,k]
      field_simp
      linear_combination h₂
  have hinj : Function.Injective shift := fun _ _ h => sub_left_inj.mp h
  have transfer (h : (mixedSet B C M U V).Finite) : (normalSet a b c d e f l m n).Finite :=
    (h.preimage hinj.injOn).subset (fun _ h => hs h)
  by_cases hM : M = 0
  · have same : mixedSet B C M U V = criticalSet B C U V := by
      ext p; simp [mixedSet,criticalSet,hM]
    rcases criticalSet_finite_or_radial B C U V with h | h
    · exact Or.inl (transfer (same ▸ h))
    · refine Or.inr ⟨(i,j),B,fun p hp => ?_⟩
      rcases h.2.2.2 (shift p) (same ▸ hs hp) with hz | hr
      · exact Or.inl (sub_eq_zero.mp (show p - (i,j) = 0 from hz))
      · exact Or.inr hr
  · exact Or.inl (transfer (mixedSet_finite B C M U V hM))

end
end ErdosPinnedDistances

-- module Conjectures.ErdosPinnedDistanceSupport
/- The critical point identity from the whitened paraboloid lift suffices for the
contradiction, including singularities of the quartic critical equations. -/

namespace ErdosPinnedDistances
open MeasureTheory
noncomputable section
open Classical

def coordinates (p : Plane) : ℝ × ℝ := (p 0,p 1)

private theorem coordinates_injective : Function.Injective coordinates := by
  intro x y h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

theorem LimitLaw.normality_impossible {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ν : Measure Plane} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Z : Fin 4 → Ω → Plane} (H : LimitLaw μ ν Z) (hK : ν.support.Nontrivial)
    {a b c d e f l m n : ℝ} (hf : f ≠ 0)
    (hn : ∀ p ∈ ν.support, coordinates p ∈ normalSet a b c d e f l m n) : False := by
  by_cases hfin : ν.support.Finite
  · exact H.finite_support_impossible hfin hK
  rcases normalSet_finite_or_circle a b c d e f l m n hf with h | ⟨o,s,h⟩
  · exact hfin ((h.preimage coordinates_injective.injOn).subset (fun p hp => hn p hp))
  let center : Plane := (WithLp.toLp 2 ![o.1,o.2])
  have hcenter : coordinates center = o := by cases o; rfl
  apply H.infinite_circle_support_impossible hfin center (Real.sqrt s)
  intro z hz
  rcases h _ (hn z hz) with he | he
  · exact Or.inl (coordinates_injective (he.trans hcenter.symm))
  · right
    have hsq : dist z center ^ 2 = s := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp only [Real.dist_eq,sq_abs]
      change (z 0-o.1)^2 + (z 1-o.2)^2 = s
      exact he
    exact hsq ▸ (Real.sqrt_sq dist_nonneg).symm

end
end ErdosPinnedDistances

-- module Conjectures.ErdosPinnedDistanceLiftSpan
/- A nontrivial limiting law cannot have its paraboloid lift contained in an affine plane.
This removes the singular covariance case before whitening. -/

namespace ErdosPinnedDistances
open MeasureTheory Set
noncomputable section
open Classical

theorem distance_sq_coordinates (x y : Plane) :
    dist x y ^ 2 = (x 0-y 0)^2 + (x 1-y 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]; simp [Real.dist_eq]

private theorem two_centers_of_linear_fiber {u v t : ℝ} {x a b c : Plane}
    (ha : u*a 0 + v*a 1 = t) (hb : u*b 0 + v*b 1 = t) (hc : u*c 0 + v*c 1 = t)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hdr : dist x a = dist x b) (hdr' : dist x a = dist x c) : u = 0 ∧ v = 0 := by
  let y : Plane := WithLp.toLp 2 ![x 0+u,x 1+v]
  have hy₀ : y 0 = x 0+u := rfl
  have hy₁ : y 1 = x 1+v := rfl
  have hdist (z : Plane) (hz : u*z 0 + v*z 1 = t) :
      dist z y ^ 2 = dist z x ^ 2 - 2*t + 2*(u*x 0+v*x 1) + u^2+v^2 := by
    rw [distance_sq_coordinates,distance_sq_coordinates,hy₀,hy₁,← hz]; ring
  have he (z : Plane) (hz : u*z 0 + v*z 1 = t) (h : dist x a = dist x z) :
      dist z y = dist a y := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [hdist z hz,hdist a ha,dist_comm z x,dist_comm a x,h]
  have heq := three_bases_force_center (o := x) (x := y) hab hac hbc
    (dist_comm a x) ((dist_comm b x).trans hdr.symm) ((dist_comm c x).trans hdr'.symm)
    rfl (he b hb hdr) (he c hc hdr')
  have e₀ := congrArg (fun p : Plane => p 0) heq
  have e₁ := congrArg (fun p : Plane => p 1) heq
  change x 0+u = x 0 at e₀
  change x 1+v = x 1 at e₁
  exact ⟨by linarith,by linarith⟩

theorem LimitLaw.lift_affinely_spans {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure Plane} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Z : Fin 4 → Ω → Plane}
    (H : LimitLaw μ ν Z) (hK : ν.support.Nontrivial) {u v w t : ℝ}
    (h : ∀ p ∈ ν.support, u*p 0 + v*p 1 + w*(p 0^2+p 1^2) = t) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  by_cases hw : w = 0
  · subst w
    have linear (p : Plane) (hp : p ∈ ν.support) : u*p 0 + v*p 1 = t := by simpa using h p hp
    suffices u = 0 ∧ v = 0 from ⟨this.1,this.2,rfl⟩
    by_contra hn
    have aeD : ∀ᵐ ω ∂μ, (Z 0 ω,Z 1 ω) ∈ diagonal Plane := by
      filter_upwards [H.in_support 1,H.in_support 2,H.in_support 3,H.distinct_bases,H.radii]
        with ω ha hb hc hd hr
      by_contra hne
      obtain ⟨hab,hac,hbc⟩ := hd hne
      exact hn (two_centers_of_linear_fiber (linear _ ha) (linear _ hb) (linear _ hc)
        hab hac hbc hr.1 hr.2)
    obtain ⟨x,hx,y,hy,hxy⟩ := hK
    exact hxy (H.closed_pair isClosed_diagonal aeD hx hy)
  · exfalso
    by_cases hf : ν.support.Finite
    · exact H.finite_support_impossible hf hK
    let o : Plane := WithLp.toLp 2 ![-u/(2*w),-v/(2*w)]
    let s := t/w + (u/(2*w))^2 + (v/(2*w))^2
    apply H.infinite_circle_support_impossible hf o (Real.sqrt s)
    intro z hz
    right
    have hh := h z hz
    have he : dist z o ^ 2 = s := by
      rw [distance_sq_coordinates]
      change (z 0-(-u/(2*w)))^2+(z 1-(-v/(2*w)))^2 = _
      dsimp [s]; field_simp; linear_combination 4*w*hh
    exact he ▸ (Real.sqrt_sq dist_nonneg).symm

end
end ErdosPinnedDistances

-- module Conjectures.ErdosPinnedDistanceMoments
/- The projection calculation for an isotropic continuous lift of the limiting site law. -/

namespace ErdosPinnedDistances
open MeasureTheory Finset
open scoped RealInnerProductSpace
noncomputable section

private theorem integrable_on_compact_range {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → X} (hY : Measurable Y)
    {K : Set X} (hK : IsCompact K) (hk : ∀ᵐ ω ∂μ, Y ω ∈ K) (f : C(X,ℝ)) :
    Integrable (fun ω => f (Y ω)) μ := by
  obtain ⟨M,hM⟩ := (hK.image (continuous_norm.comp f.continuous)).bddAbove
  apply Integrable.of_bound ((f.continuous.measurable.comp hY).aestronglyMeasurable) M
  exact hk.mono fun ω hω => hM ⟨_,hω,rfl⟩

private def expectation {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Y : Ω → X) (hY : Measurable Y)
    {K : Set X} (hK : IsCompact K) (hk : ∀ᵐ ω ∂μ, Y ω ∈ K) : C(X,ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ ω, f (Y ω) ∂μ
  map_add' f g := integral_add (integrable_on_compact_range hY hK hk f)
    (integrable_on_compact_range hY hK hk g)
  map_smul' c _ := integral_const_mul c _

abbrev QuadSpace := Fin 4 → Plane

def atCoordinate (i : Fin 4) (f : C(Plane,ℝ)) : C(QuadSpace,ℝ) :=
  f.comp ⟨fun z => z i, continuous_apply i⟩

namespace LimitLaw
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure Plane}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Z : Fin 4 → Ω → Plane}

private def jointExpectation (H : LimitLaw μ ν Z) (hc : IsCompact ν.support) :
    C(QuadSpace,ℝ) →ₗ[ℝ] ℝ :=
  expectation μ (fun ω i => Z i ω) (measurable_pi_lambda _ (fun i => (H.marginal i).measurable))
    (isCompact_univ_pi fun _ => hc)
    ((ae_all_iff.mpr H.in_support).mono fun _ h i _ => h i)

def siteExpectation (ν : Measure Plane) [IsProbabilityMeasure ν]
    (hc : IsCompact ν.support) : C(Plane,ℝ) →ₗ[ℝ] ℝ :=
  expectation ν id measurable_id hc ν.support_mem_ae

private theorem expect_one (H : LimitLaw μ ν Z) (hc : IsCompact ν.support) (i : Fin 4)
    (f : C(Plane,ℝ)) :
    H.jointExpectation hc (atCoordinate i f) = siteExpectation ν hc f := by
  change ∫ ω, f (Z i ω) ∂μ = ∫ z, f z ∂ν
  rw [← (H.marginal i).map_eq, integral_map (H.marginal i).measurable.aemeasurable
    f.continuous.aestronglyMeasurable]

private theorem expect_two (H : LimitLaw μ ν Z) (hc : IsCompact ν.support) (i j : Fin 4)
    (hij : i ≠ j) (f g : C(Plane,ℝ)) :
    H.jointExpectation hc (atCoordinate i f * atCoordinate j g) =
      siteExpectation ν hc f * siteExpectation ν hc g := by
  let F (p : Plane × Plane) : ℝ := f p.1 * g p.2
  have hF : Continuous F := (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)
  change ∫ ω, F (Z i ω,Z j ω) ∂μ = _
  rw [← integral_map (H.pair i j hij).measurable.aemeasurable hF.aestronglyMeasurable,
    (H.pair i j hij).map_eq]
  exact integral_prod_mul f g

/-- The three whitened bases have a mean whose expected squared norm is exactly k/3.
The bases only need pairwise independence. -/
theorem whitened_mean_energy (H : LimitLaw μ ν Z) (hc : IsCompact ν.support) {k : ℕ}
    (G : Fin k → C(Plane,ℝ)) (hmean : ∀ i, ∫ z, G i z ∂ν = 0)
    (hunit : ∀ i, ∫ z, (G i z)^2 ∂ν = 1) :
    ∫ ω, ∑ i, ((G i (Z 1 ω) + G i (Z 2 ω) + G i (Z 3 ω))/3)^2 ∂μ = (k:ℝ)/3 := by
  let J := H.jointExpectation hc
  let M (i : Fin k) : C(QuadSpace,ℝ) := (1/3 : ℝ) •
    (atCoordinate 1 (G i) + atCoordinate 2 (G i) + atCoordinate 3 (G i))
  have heq : (∫ ω, ∑ i, ((G i (Z 1 ω) + G i (Z 2 ω) + G i (Z 3 ω))/3)^2 ∂μ) =
      J (∑ i, (M i)^2) := by
    apply integral_congr_ae
    filter_upwards with ω
    simp [M,ContinuousMap.sum_apply,atCoordinate,div_eq_mul_inv,mul_comm,mul_add]
  rw [heq]
  rw [map_sum]
  have perCoord (i : Fin k) : J ((M i)^2) = 1/3 := by
    let A (j : Fin 4) := atCoordinate j (G i)
    have diag (j : Fin 4) : J (A j ^ 2) = 1 := by
      have he : A j ^ 2 = atCoordinate j ((G i)^2) := rfl
      rw [he,H.expect_one]; exact hunit i
    have cross (j l : Fin 4) (hjl : j ≠ l) : J (A j * A l) = 0 := by
      rw [H.expect_two hc j l hjl (G i) (G i)]
      change (∫ z, G i z ∂ν) * _ = _
      rw [hmean,zero_mul]
    have he : M i ^ 2 = (1/9 : ℝ) • (A 1^2 + A 2^2 + A 3^2 +
        (2:ℝ) • (A 1 * A 2 + A 1 * A 3 + A 2 * A 3)) := by
      ext z
      simp only [M,A,ContinuousMap.pow_apply,ContinuousMap.smul_apply,
        ContinuousMap.add_apply,ContinuousMap.mul_apply,smul_eq_mul]
      ring
    rw [he]
    simp only [map_smul,map_add,smul_eq_mul,diag,cross 1 2 (by decide),cross 1 3 (by decide),
      cross 2 3 (by decide)]
    norm_num
  simp_rw [perCoord]
  simp
  ring

/-- The common projection on a unit direction determined by the pin has second moment one. -/
theorem whitened_projection_energy (H : LimitLaw μ ν Z) (hc : IsCompact ν.support) {k : ℕ}
    (G e : Fin k → C(Plane,ℝ)) (hcov : ∀ i j, ∫ z, G i z * G j z ∂ν = if i=j then 1 else 0)
    (he : ∀ z ∈ ν.support, ∑ i, (e i z)^2 = 1) :
    ∫ ω, (∑ i, e i (Z 0 ω) * G i (Z 1 ω))^2 ∂μ = 1 := by
  let J := H.jointExpectation hc
  let E := siteExpectation ν hc
  let A (i : Fin k) := atCoordinate 0 (e i) * atCoordinate 1 (G i)
  have heq : (∫ ω, (∑ i, e i (Z 0 ω) * G i (Z 1 ω))^2 ∂μ) = J ((∑ i, A i)^2) := by
    apply integral_congr_ae
    filter_upwards with ω
    simp [A,ContinuousMap.sum_apply,atCoordinate]
  rw [heq]
  rw [sq,Fintype.sum_mul_sum,map_sum]
  simp_rw [map_sum]
  have hterm (i j : Fin k) : J (A i * A j) = if i=j then E ((e i)^2) else 0 := by
    have hmul : A i * A j = atCoordinate 0 (e i * e j) * atCoordinate 1 (G i * G j) := by
      ext z
      change (e i (z 0) * G i (z 1)) * (e j (z 0) * G j (z 1)) =
        (e i (z 0) * e j (z 0)) * (G i (z 1) * G j (z 1))
      ring
    rw [hmul,H.expect_two hc 0 1 (by decide)]
    have hc' : siteExpectation ν hc (G i * G j) = if i=j then 1 else 0 := hcov i j
    rw [hc']
    split
    · rename_i hij; subst j; simp [sq,E]
    · simp
  simp_rw [hterm]
  simp only [sum_ite_eq,mem_univ,ite_true]
  rw [← map_sum]
  change ∫ z, (∑ i, (e i)^2 : C(Plane,ℝ)) z ∂ν = 1
  calc
    _ = ∫ _ : Plane, (1:ℝ) ∂ν := integral_congr_ae ((show ∀ᵐ z ∂ν, z ∈ ν.support from ν.support_mem_ae).mono fun z hz => by
      simpa only [ContinuousMap.sum_apply,ContinuousMap.pow_apply] using he z hz)
    _ = 1 := by simp

/-- Dimension saturation in the whitened lift. Equality in the mean squared projection
forces the support lift to be parallel to the pin direction at every support point. -/
theorem whitened_support_parallel (H : LimitLaw μ ν Z) (hc : IsCompact ν.support)
    {k : ℕ} (hk : k ≤ 3) (G e : Fin k → C(Plane,ℝ))
    (hmean : ∀ i, ∫ z, G i z ∂ν = 0)
    (hcov : ∀ i j, ∫ z, G i z * G j z ∂ν = if i=j then 1 else 0)
    (he : ∀ z ∈ ν.support, ∑ i, (e i z)^2 = 1)
    (hproj : ∀ᵐ ω ∂μ, ∀ j : Fin 3, ∑ i, e i (Z 0 ω) * G i (Z j.succ ω) =
      ∑ i, e i (Z 0 ω) * G i (Z 1 ω)) :
    k = 3 ∧ ∀ z ∈ ν.support, ∀ i, G i z = (∑ j, e j z * G j z) * e i z := by
  let M (i : Fin k) (z : QuadSpace) := (G i (z 1)+G i (z 2)+G i (z 3))/3
  let t (z : QuadSpace) := ∑ i, e i (z 0) * M i z
  let E (z : QuadSpace) := ∑ i, (M i z)^2
  let D (z : QuadSpace) := ∑ i, (M i z - t z * e i (z 0))^2
  let tuple (ω : Ω) (j : Fin 4) := Z j ω
  have hM (i : Fin k) : Continuous (M i) := by unfold M; fun_prop
  have ht : Continuous t := by unfold t; fun_prop
  have hE : Continuous E := by unfold E; fun_prop
  have integr (f : QuadSpace → ℝ) (hf : Continuous f) : Integrable (fun ω => f (tuple ω)) μ :=
    integrable_on_compact_range (measurable_pi_lambda _ (fun i => (H.marginal i).measurable))
      (isCompact_univ_pi fun _ => hc) ((ae_all_iff.mpr H.in_support).mono fun _ h i _ => h i) ⟨f,hf⟩
  have hunit (i : Fin k) : ∫ z, (G i z)^2 ∂ν = 1 := by simpa [sq] using hcov i i
  have enE : ∫ ω, E (tuple ω) ∂μ = (k : ℝ)/3 := H.whitened_mean_energy hc G hmean hunit
  have teq : ∀ᵐ ω ∂μ, t (tuple ω) = ∑ i, e i (Z 0 ω) * G i (Z 1 ω) := by
    filter_upwards [hproj] with ω h
    change ∑ i, e i (Z 0 ω) * ((G i (Z 1 ω)+G i (Z 2 ω)+G i (Z 3 ω))/3) = _
    simp_rw [← mul_div_assoc,mul_add,← sum_div,sum_add_distrib]
    have h₂ := h 1; have h₃ := h 2
    change (∑ i, e i (Z 0 ω) * G i (Z 2 ω)) = _ at h₂
    change (∑ i, e i (Z 0 ω) * G i (Z 3 ω)) = _ at h₃
    rw [h₂,h₃]; ring
  have enT : ∫ ω, (t (tuple ω))^2 ∂μ = 1 :=
    (integral_congr_ae (teq.mono (fun _ h => congrArg (·^2) h))).trans
      (H.whitened_projection_energy hc G e hcov he)
  have diff : ∀ᵐ ω ∂μ, D (tuple ω) = E (tuple ω) - (t (tuple ω))^2 := by
    filter_upwards [H.in_support 0] with ω hω
    let z := tuple ω
    change ∑ i, (M i z - t z * e i (z 0))^2 = ∑ i, (M i z)^2 - (t z)^2
    have identity (i : Fin k) : (M i z - t z*e i (z 0))^2 =
        (M i z)^2 - (2*t z)*(e i (z 0)*M i z) + (t z)^2*(e i (z 0))^2 := by ring
    simp_rw [identity,sum_add_distrib,sum_sub_distrib,← mul_sum]
    rw [he _ hω]
    change _ - (2 * t z) * t z + (t z)^2 * 1 = _
    ring
  have hD : Continuous D := by unfold D; fun_prop
  have dint := integr D hD
  have integralD : ∫ ω, D (tuple ω) ∂μ = (k:ℝ)/3-1 := by
    rw [integral_congr_ae diff,integral_sub (integr E hE) (integr (fun z => (t z)^2) (ht.pow 2)),enE,enT]
  have hpos (z : QuadSpace) : 0 ≤ D z := sum_nonneg fun _ _ => sq_nonneg _
  have hval : 0 ≤ ∫ ω, D (tuple ω) ∂μ := integral_nonneg (fun ω => hpos (tuple ω))
  rw [integralD] at hval
  have h3 : 3 ≤ k := by exact_mod_cast (show (3:ℝ) ≤ k by linarith)
  have heq := le_antisymm hk h3
  refine ⟨heq, fun z hz i => ?_⟩
  have hzero : ∀ᵐ ω ∂μ, D (tuple ω) = 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall (fun ω => hpos (tuple ω))) dint).mp
    rw [integralD,heq]; norm_num
  have hdiag := H.diagonal_of_closed (S := {q | D q = 0}) (isClosed_eq hD continuous_const) hzero hz
  change ∑ j, (M j (fun _ => z) - t (fun _ => z)*e j z)^2 = 0 at hdiag
  have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hdiag i (mem_univ i)
  have hm (j : Fin k) : M j (fun _ => z) = G j z := by dsimp [M]; ring
  dsimp only [t] at hi
  simp_rw [hm] at hi
  exact sub_eq_zero.mp ((sq_eq_zero_iff).mp hi)

end LimitLaw
end
end ErdosPinnedDistances

-- module Conjectures.ErdosPinnedDistanceCovariance
/- Nondegeneracy and whitening of the actual centered paraboloid lift. -/

namespace ErdosPinnedDistances
open MeasureTheory Matrix Finset
open scoped MatrixOrder
noncomputable section
open Classical

abbrev Vec3 := Fin 3 → ℝ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

def paraboloidLift : Fin 3 → C(Plane,ℝ) :=
  let x : C(Plane,ℝ) := ⟨fun p => p 0, PiLp.continuous_apply 2 _ 0⟩
  let y : C(Plane,ℝ) := ⟨fun p => p 1, PiLp.continuous_apply 2 _ 1⟩
  ![x,y,x^2+y^2]

def linearTest (F : Fin 3 → C(Plane,ℝ)) (v : Vec3) : C(Plane,ℝ) := ∑ i, v i • F i

def gramMatrix (E : C(Plane,ℝ) →ₗ[ℝ] ℝ) (F : Fin 3 → C(Plane,ℝ)) : Mat3 :=
  fun i j => E (F i * F j)

theorem linearTest_apply (F : Fin 3 → C(Plane,ℝ)) (v : Vec3) (p : Plane) :
    linearTest F v p = v ⬝ᵥ (fun i => F i p) := by
  simp [linearTest,dotProduct,ContinuousMap.sum_apply]

theorem gramMatrix_form (E : C(Plane,ℝ) →ₗ[ℝ] ℝ) (F : Fin 3 → C(Plane,ℝ)) (u v : Vec3) :
    E (linearTest F u * linearTest F v) = u ⬝ᵥ (gramMatrix E F *ᵥ v) := by
  unfold linearTest
  rw [Fintype.sum_mul_sum,map_sum]
  simp_rw [map_sum]
  unfold dotProduct mulVec gramMatrix
  simp only [dotProduct,Finset.mul_sum]
  apply sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he : (u i • F i)*(v j • F j) = (u i * v j) • (F i * F j) := by
    ext p; simp; ring
  rw [he,map_smul,smul_eq_mul]
  ring

def centeredLift (E : C(Plane,ℝ) →ₗ[ℝ] ℝ) (i : Fin 3) : C(Plane,ℝ) :=
  paraboloidLift i - ContinuousMap.const Plane (E (paraboloidLift i))

namespace LimitLaw
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure Plane}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Z : Fin 4 → Ω → Plane}

omit [IsProbabilityMeasure μ] in
theorem centeredLift_mean (hc : IsCompact ν.support) (i : Fin 3) :
    siteExpectation ν hc (centeredLift (siteExpectation ν hc) i) = 0 := by
  unfold centeredLift
  rw [map_sub]
  have he (r : ℝ) : siteExpectation ν hc (ContinuousMap.const Plane r) = r := by
    change ∫ _ : Plane, r ∂ν = r
    simp
  rw [he,sub_self]

/-- The geometric support obstructions force positive definiteness of the covariance of
the three actual centered lift coordinates, including for atomic or mixed limiting laws. -/
theorem covariance_posDef (H : LimitLaw μ ν Z) (hc : IsCompact ν.support)
    (hK : ν.support.Nontrivial) :
    (gramMatrix (siteExpectation ν hc) (centeredLift (siteExpectation ν hc))).PosDef := by
  let E := siteExpectation ν hc
  let F := centeredLift E
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact Matrix.IsHermitian.ext (fun i j => by simp [gramMatrix,mul_comm])
  intro v hv
  simp only [star_trivial]
  rw [← gramMatrix_form]
  let f := linearTest F v
  change 0 < ∫ p, f p * f p ∂ν
  have hnon : ∀ p, 0 ≤ f p * f p := fun _ => mul_self_nonneg _
  by_contra! hle
  have hz : ∫ p, f p * f p ∂ν = 0 := le_antisymm hle (integral_nonneg hnon)
  have hi : Integrable (fun p => f p * f p) ν := by
    obtain ⟨M,hM⟩ := (hc.image (continuous_norm.comp (f*f).continuous)).bddAbove
    exact Integrable.of_bound (f*f).continuous.aestronglyMeasurable M
      ((show ∀ᵐ p ∂ν, p ∈ ν.support from ν.support_mem_ae).mono fun p hp => hM ⟨p,hp,rfl⟩)
  have hae := (integral_eq_zero_iff_of_nonneg hnon hi).mp hz
  have hs : ν.support ⊆ {p | f p = 0} := by
    apply ν.support_subset_of_isClosed (isClosed_eq f.continuous continuous_const)
    filter_upwards [hae] with p hp
    exact mul_self_eq_zero.mp hp
  have hspan := H.lift_affinely_spans hK (u := v 0) (v := v 1) (w := v 2)
    (t := ∑ i, v i * E (paraboloidLift i)) (by
      intro p hp
      have h := hs hp
      change linearTest F v p = 0 at h
      rw [linearTest_apply] at h
      simp only [dotProduct,Fin.sum_univ_three,F,centeredLift,ContinuousMap.sub_apply,
        ContinuousMap.const_apply,paraboloidLift] at h ⊢
      change v 0 * (p 0 - _) + v 1 * (p 1 - _) + v 2 * (p 0^2+p 1^2 - _) = 0 at h
      linarith only [h])
  apply hv
  ext i; fin_cases i <;> first | exact hspan.1 | exact hspan.2.1 | exact hspan.2.2

end LimitLaw

/-- Symmetric whitening and dewhitening matrices for a positive definite real covariance. -/
theorem exists_whitening {S : Mat3} (hS : S.PosDef) :
    ∃ T W : Mat3, Tᵀ = T ∧ Wᵀ = W ∧ T * T = S ∧ T * W = 1 ∧ W * T = 1 ∧
      W * S * Wᵀ = 1 := by
  let T := CFC.sqrt S
  have hs : T * T = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have ht : Tᵀ = T := (CFC.sqrt_nonneg S)|> fun h => Matrix.isHermitian_iff_isSymm.mp h.posSemidef.isHermitian
  have hu : IsUnit T.det := by
    have hh : IsUnit (T.det * T.det) := by rw [← Matrix.det_mul,hs]; exact hS.isUnit.map Matrix.detMonoidHom
    exact isUnit_of_mul_isUnit_left hh
  let W := T⁻¹
  have hw : Wᵀ = W := by change T⁻¹ᵀ = T⁻¹; rw [Matrix.transpose_nonsing_inv,ht]
  have h₁ : T * W = 1 := Matrix.mul_nonsing_inv T hu
  have h₂ : W * T = 1 := Matrix.nonsing_inv_mul T hu
  exact ⟨T,W,ht,hw,hs,h₁,h₂,by rw [hw,← hs,← Matrix.mul_assoc,h₂,Matrix.one_mul,h₁]⟩

end
end ErdosPinnedDistances

-- module Conjectures.ErdosPinnedDistanceRigidity
/- Impossibility of the nontrivial compact equal-distance limit with all six pair laws
equal to the product of the site law. This proves the continuous part of the first branch. -/

namespace ErdosPinnedDistances
open Matrix MeasureTheory Finset
noncomputable section
open Classical

private def normal (p : Plane) : Vec3 := ![-2*p 0,-2*p 1,1]

private theorem normal_variation {x y z : Plane} (m : Vec3) (h : dist x y = dist x z) :
    normal x ⬝ᵥ (fun i => paraboloidLift i y - m i) =
      normal x ⬝ᵥ (fun i => paraboloidLift i z - m i) := by
  have he := congrArg (·^2) h
  change dist x y ^ 2 = dist x z ^ 2 at he
  rw [distance_sq_coordinates,distance_sq_coordinates] at he
  simp only [dotProduct,Fin.sum_univ_three]
  change (-2*x 0)*(y 0-m 0) + (-2*x 1)*(y 1-m 1) + 1*(y 0^2+y 1^2-m 2) =
    (-2*x 0)*(z 0-m 0) + (-2*x 1)*(z 1-m 1) + 1*(z 0^2+z 1^2-m 2)
  linarith only [he]

private theorem row_covariance (S W : Mat3) (i j : Fin 3) :
    W i ⬝ᵥ (S *ᵥ W j) = (W*S*Wᵀ) i j := by
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  rfl

private theorem normalSet_of_matrix {Q : Mat3} (hs : Qᵀ = Q) (m : Vec3) {x : Plane}
    {t : ℝ} (h : Q *ᵥ (fun i => paraboloidLift i x - m i) = t • normal x) :
    coordinates x ∈ normalSet (Q 0 0) (Q 0 1) (Q 1 1) (Q 0 2) (Q 1 2) (Q 2 2)
      (-(Q *ᵥ m) 0) (-(Q *ᵥ m) 1) (-(Q *ᵥ m) 2) := by
  have symm (i j : Fin 3) : Q j i = Q i j := congrFun (congrFun hs i) j
  have rows (i : Fin 3) : Q i 0*x 0 + Q i 1*x 1 + Q i 2*(x 0^2+x 1^2) -
      (Q *ᵥ m) i = t * normal x i := by
    have hi := congrFun h i
    change ∑ j, Q i j * (paraboloidLift j x - m j) = _ at hi
    simp only [mul_sub, sum_sub_distrib] at hi
    rw [Fin.sum_univ_three] at hi
    exact hi
  have h0 := rows 0; have h1 := rows 1; have h2 := rows 2
  rw [symm 0 1] at h1
  rw [symm 0 2,symm 1 2] at h2
  change _ = t*(-2*x 0) at h0
  change _ = t*(-2*x 1) at h1
  change _ = t*1 at h2
  change (_ + -(Q *ᵥ m) 0) + 2*x 0*(_ + -(Q *ᵥ m) 2) = 0 ∧
    (_ + -(Q *ᵥ m) 1) + 2*x 1*(_ + -(Q *ᵥ m) 2) = 0
  dsimp only [coordinates,radiusSq]
  constructor
  · linear_combination h0 + 2 * x 0 * h2
  · linear_combination h1 + 2 * x 1 * h2

/-- No compactly supported, nontrivial site law admits the limiting configuration in the
general-position proof. All covariance, normalization and support hypotheses are discharged. -/
theorem LimitLaw.impossible_of_compact_support {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ν : Measure Plane} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Z : Fin 4 → Ω → Plane} (H : LimitLaw μ ν Z) (hc : IsCompact ν.support)
    (hK : ν.support.Nontrivial) : False := by
  let E := LimitLaw.siteExpectation ν hc
  let F := centeredLift E
  let S := gramMatrix E F
  have hS : S.PosDef := H.covariance_posDef hc hK
  obtain ⟨T,W,_,hW,_,hTW,hWT,hcov⟩ := exists_whitening hS
  let G (i : Fin 3) := linearTest F (W i)
  let d (x : Plane) := T *ᵥ normal x
  have hd (i : Fin 3) : Continuous (fun x => d x i) := by
    change Continuous (fun x => ∑ j, T i j * normal x j)
    simp only [Fin.sum_univ_three]
    change Continuous (fun x : Plane => T i 0*(-2*x 0)+T i 1*(-2*x 1)+T i 2*1)
    fun_prop
  let length (x : Plane) := Real.sqrt (∑ i, (d x i)^2)
  have hlen (x : Plane) : 0 < length x := by
    apply Real.sqrt_pos.mpr
    by_contra! hn
    have hz := le_antisymm hn (sum_nonneg (fun _ _ => sq_nonneg _))
    have hd0 : d x = 0 := by
      funext i
      exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz i (mem_univ _))
    have he := congrArg W.mulVec hd0
    change W *ᵥ T *ᵥ normal x = W *ᵥ 0 at he
    rw [mulVec_mulVec,hWT,one_mulVec,mulVec_zero] at he
    exact one_ne_zero (congrFun he 2)
  have lenC : Continuous length := by unfold length; fun_prop
  let e (i : Fin 3) : C(Plane,ℝ) := ⟨fun x => d x i / length x, (hd i).div lenC (fun x => (hlen x).ne')⟩
  have hmean (i : Fin 3) : ∫ z, G i z ∂ν = 0 := by
    change E (∑ j, W i j • F j) = 0
    rw [map_sum]
    simp only [map_smul, show ∀ j, E (F j) = 0 from LimitLaw.centeredLift_mean hc, smul_zero, sum_const_zero]
  have hcov' (i j : Fin 3) : ∫ z, G i z * G j z ∂ν = if i=j then 1 else 0 := by
    change E (linearTest F (W i) * linearTest F (W j)) = _
    rw [gramMatrix_form,row_covariance,show W * gramMatrix E F * Wᵀ = 1 from hcov]
    rfl
  have he (x : Plane) (_ : x ∈ ν.support) : ∑ i, (e i x)^2 = 1 := by
    change ∑ i, (d x i / length x)^2 = 1
    simp_rw [div_pow,← sum_div]
    have hsq : (length x)^2 = ∑ i, (d x i)^2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    exact (div_eq_one_iff_eq (pow_ne_zero _ (hlen x).ne')).mpr hsq.symm
  let m (i : Fin 3) := E (paraboloidLift i)
  have pairing (x y : Plane) :
      ∑ i, e i x * G i y = (normal x ⬝ᵥ (fun i => paraboloidLift i y - m i)) / length x := by
    change (∑ i, (d x i / length x) * linearTest F (W i) y) = _
    simp_rw [div_mul_eq_mul_div,← sum_div,linearTest_apply]
    congr 1
    change (T *ᵥ normal x) ⬝ᵥ (W *ᵥ (fun i => F i y)) = _
    rw [dotProduct_mulVec,← mulVec_transpose,hW,mulVec_mulVec,hWT,one_mulVec]
    rfl
  have hp : ∀ᵐ ω ∂μ, ∀ j : Fin 3, ∑ i, e i (Z 0 ω) * G i (Z j.succ ω) =
      ∑ i, e i (Z 0 ω) * G i (Z 1 ω) := by
    filter_upwards [H.radii] with ω hr
    intro j
    rw [pairing,pairing]
    congr 1
    apply normal_variation
    fin_cases j <;> first | rfl | exact hr.1.symm | exact hr.2.symm
  have hpar := (H.whitened_support_parallel hc (by decide) G e hmean hcov' he hp).2
  let Q := Wᵀ * W
  have hinj : Function.Injective W.mulVec := by
    intro v w h
    have hh := congrArg T.mulVec h
    simpa only [mulVec_mulVec,hTW,one_mulVec] using hh
  have hpos : Q.PosDef := by
    simpa [Q] using Matrix.PosDef.conjTranspose_mul_self W hinj
  apply H.normality_impossible hK (hf := (hpos.diag_pos (i := 2)).ne')
  intro x hx
  let c := (∑ j, e j x * G j x) / length x
  have proj : W *ᵥ (fun i => F i x) = c • (T *ᵥ normal x) := by
    funext i
    have hh := hpar x hx i
    change linearTest F (W i) x = _ at hh
    rw [linearTest_apply] at hh
    exact hh.trans (by change _ * (d x i / length x) = c * d x i; dsimp [c]; ring)
  apply normalSet_of_matrix (Q := Q) (m := m) (Matrix.isHermitian_iff_isSymm.mp hpos.isHermitian)
  have hh := congrArg W.mulVec proj
  simpa only [Q,hW,mulVec_smul,mulVec_mulVec,hWT,one_mulVec,F,m,centeredLift,ContinuousMap.sub_apply,ContinuousMap.const_apply] using hh

end
end ErdosPinnedDistances

-- module Conjectures.ErdosPinnedDistanceWeakConclusion
/- The finite near-extremizers yield the impossible compact limiting law. -/

namespace ErdosPinnedDistances
open MeasureTheory Filter
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section

theorem noThree_meanGap_of_no_limit
    (h : ∀ (μ : ProbabilityMeasure (Fin 4 → Plane)) (ν : ProbabilityMeasure Plane),
      IsCompact (ν : Measure Plane).support → (ν : Measure Plane).support.Nontrivial →
      ¬ LimitLaw (μ : Measure (Fin 4 → Plane)) (ν : Measure Plane) (fun i ω => ω i)) :
    NoThreeMeanGap := by
  by_contra hn
  let t (n : ℕ) : ℝ := (1 / ((n : ℝ)+1))/2
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have ht' (n : ℕ) : t n ≤ 1/2 := by
    dsimp [t]
    gcongr
    exact (one_div_le_one_div_of_le (by norm_num : 0 < (1:ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n:ℝ)+1)).trans (by norm_num)
  choose s q hrad hdom hsmall using fun n => noThree_disk_laws hn (ht n) (ht' n)
  have h₀ : Tendsto t atTop (𝓝 0) := by
    simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
  have hr : Tendsto (fun n => 1-t n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h₀
  obtain ⟨μ,ν,hc,hnt,hLaw⟩ := noThree_compact_limit s q _ hr hrad hdom hsmall
  exact h μ ν hc hnt hLaw

/-- A uniform strict gap above one third for all sufficiently large sets with no three collinear. -/
theorem noThree_meanGap : NoThreeMeanGap :=
  noThree_meanGap_of_no_limit fun _ _ hc hnt hLaw => hLaw.impossible_of_compact_support hc hnt

end
end ErdosPinnedDistances

-- module Conjectures.ErdosPinnedDistanceSequence
/- Extracting a near-extremal sequence from failure of the exact headline statement. -/

namespace ErdosPinnedDistances
open Filter
open scoped Topology
noncomputable section
open Classical

/-- The negated headline supplies finite sets of growing size with vanishing exceptional-pair
density. This retains both geometric branches in the exact counterexample quantifiers. -/
theorem counterexample_sequence (h : ¬MeanGap) :
    ∃ P : ℕ → Finset Plane,
      (∀ k, k+1 ≤ (P k).card ∧ (NoThreeCollinear (P k) ∨ NoFourCocircular (P k))) ∧
      Tendsto (fun k => exceptionalPairs (P k) / ((P k).card : ℝ)^2) atTop (𝓝 0) := by
  have hn := mt meanGap_iff_exceptionalDensityGap.mpr h
  unfold ExceptionalDensityGap at hn
  push Not at hn
  have hs (k : ℕ) := hn (1 / ((k:ℝ)+1)) (k+1) (by positivity)
  choose P hcard hgeo he using hs
  refine ⟨P,fun k => ⟨hcard k,hgeo k⟩,?_⟩
  apply squeeze_zero (g := fun k : ℕ => 1 / ((k:ℝ)+1))
  · intro k
    have h0 : 0 ≤ exceptionalPairs (P k) := by
      unfold exceptionalPairs
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num
    positivity
  · intro k
    have hn' : 0 < (P k).card := lt_of_lt_of_le (Nat.succ_pos k) (hcard k)
    apply (div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hn'))).mpr
    exact (he k).le
  · exact tendsto_one_div_add_atTop_nhds_zero_nat

end
end ErdosPinnedDistances

-- module Conjectures.ErdosPinnedDistance
/- Erdős's 1987 general-position assertions (3) and (5), with no restriction on circles. -/

namespace ErdosPinnedDistances

/-- The same absolute positive gap works for both the average and a single pin. -/
theorem erdos_1987_general_position :
    ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ P : Finset Plane, N ≤ P.card → NoThreeCollinear P →
      (1/3 + η) * (P.card : ℝ)^2 < ∑ x ∈ P, (pinnedCount P x : ℝ) ∧
      ∃ x ∈ P, (1/3 + η) * P.card < pinnedCount P x := by
  obtain ⟨η,N,hη,h⟩ := noThree_meanGap
  exact ⟨η,N,hη,fun P hN hg => ⟨h P hN hg,large_pin_of_mean (h P hN hg)⟩⟩

/-- The remaining disjunct allows arbitrary collinearities. -/
def NoFourMeanGap : Prop :=
  ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ P : Finset Plane, N ≤ P.card → NoFourCocircular P →
    (1/3 + η) * (P.card : ℝ)^2 < totalCount P

theorem meanGap_iff_noFour : MeanGap ↔ NoFourMeanGap := by
  constructor
  · rintro ⟨η,N,hη,h⟩
    exact ⟨η,N,hη,fun P hN hg => h P hN (Or.inr hg)⟩
  · rintro ⟨c,M,hc,h⟩
    obtain ⟨b,N,hb,h'⟩ := noThree_meanGap
    refine ⟨min b c,max N M,lt_min hb hc,fun P hP hg => ?_⟩
    rcases hg with h3 | h4
    · exact lt_of_le_of_lt (by gcongr; exact min_le_left _ _)
        (h' P ((le_max_left ..).trans hP) h3)
    · exact lt_of_le_of_lt (by gcongr; exact min_le_right _ _)
        (h P ((le_max_right ..).trans hP) h4)

end ErdosPinnedDistances

end OMA.Port

open OMA.Port.ErdosPinnedDistances in
theorem OMA.solution : type_of% @Erdos654.erdos_654.variants.general_position := by
  obtain ⟨η, N, hη, h⟩ := erdos_1987_general_position
  refine ⟨η, hη, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N] with n hn A hA hgp
  have h3 : NoThreeCollinear A := fun a ha b hb c hc hab hac hbc =>
    hgp.1 (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) (Finset.mem_coe.mpr hc) hab hbc hac
  obtain ⟨x, hx, hlt⟩ := (h A (hA ▸ hn) h3).2
  refine ⟨x, hx, ?_⟩
  have hc : pinnedCount A x = distinctDistancesFrom A x := by
    unfold pinnedCount radii distinctDistancesFrom
    congr 1
    ext r
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, hy, dist_comm _ _⟩
  rw [← hA, ← hc]
  exact hlt
