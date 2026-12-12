import OMAStatements.S_mo_98860
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
open OMA.S_mo_98860
namespace Stroke
open Polynomial

theorem tilt (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
    (ε : ℝ) (hε : 0 < ε) (D : Set ℝ) (hD : D.Finite) :
    ∃ p : ℝ[X], (∀ t ∈ Set.Icc (0 : ℝ) 1, |p.eval t - f t| < ε) ∧
      ∀ t ∈ D, (derivative p).eval t ≠ 0 := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf (ε/2) (half_pos hε)
  let bad (t : ℝ) := -(derivative p).eval t
  have hn : ¬Set.Ioo 0 (ε/2) ⊆ bad '' D :=
    fun h => Set.Ioo_infinite (half_pos hε) ((hD.image bad).subset h)
  obtain ⟨a, ⟨ha, he⟩, hbad⟩ := Set.not_subset.mp hn
  refine ⟨p + C a * X, ?_, ?_⟩
  · intro t ht
    have h := abs_lt.mp (hp t ht)
    simp only [eval_add, eval_mul, eval_C, eval_X]
    have h1 := mul_nonneg ha.le ht.1
    have h2 := mul_le_of_le_one_right ha.le ht.2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · intro t ht h
    simp at h
    exact hbad ⟨t, ht, show -(derivative p).eval t = a by linarith⟩

section
open MvPolynomial
theorem dep (r : Bool → ℝ[X]) :
    ∃ F : Curve, F ≠ 0 ∧ MvPolynomial.aeval r F = 0 := by
  by_contra! h
  have hi : AlgebraicIndependent ℝ r := by
    apply algebraicIndependent_iff_injective_aeval.mpr
    intro f g e
    by_contra hfg
    exact h (f-g) (sub_ne_zero.mpr hfg) (by rw [map_sub, e, sub_self])
  have hle := hi.cardinalMk_le_trdeg
  rw [Polynomial.trdeg_of_isDomain] at hle
  norm_num at hle

theorem drops {F : Curve} (hp : 0 < F.totalDegree) (i : Bool) :
    (pderiv i F).totalDegree < F.totalDegree := by
  rw [totalDegree, Finset.sup_lt_iff hp]
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
  have hh := le_totalDegree (MvPolynomial.mem_support_iff.mpr
    (left_ne_zero_of_mul hm))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index (by simp)] at hh
  exact hh

theorem partialNonzero {F : Curve} (hp : 0 < F.totalDegree) :
    ∃ i, pderiv i F ≠ 0 := by
  by_contra! h
  apply hp.ne'
  apply totalDegree_eq_zero_iff_eq_C.mpr
  ext m
  by_cases hm : m = 0
  · simp [hm]
  rw [MvPolynomial.coeff_C_of_ne_zero hm]
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm
  have hle : Finsupp.single i 1 ≤ m :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  have hh := MvPolynomial.coeff_pderiv (i := i) F (m - Finsupp.single i 1)
  rw [h, MvPolynomial.coeff_zero, tsub_add_cancel_of_le hle] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_right (by positivity)

theorem implicit (r : Bool → ℝ[X]) :
    ∃ (F : Curve) (i : Bool), F ≠ 0 ∧ MvPolynomial.aeval r F = 0 ∧
      MvPolynomial.aeval r (pderiv i F) ≠ 0 := by
  classical
  obtain ⟨G, hg, he⟩ := dep r
  have ex : ∃ n, ∃ F : Curve, F ≠ 0 ∧ MvPolynomial.aeval r F = 0 ∧ F.totalDegree = n :=
    ⟨_, G, hg, he, rfl⟩
  obtain ⟨F, hf, hz, hd⟩ := Nat.find_spec ex
  have hp : 0 < F.totalDegree := by
    by_contra! h
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    rw [hc, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.C_eq_zero] at hz
    exact hf (hc.trans (by rw [hz, map_zero]))
  obtain ⟨i, hi⟩ := partialNonzero hp
  refine ⟨F, i, hf, hz, fun h => ?_⟩
  have hh := Nat.find_min' ex (m := (pderiv i F).totalDegree) ⟨_, hi, h, rfl⟩
  exact (drops hp i).not_ge (hd.le.trans hh)

theorem subeval (p q : ℝ[X]) (t : ℝ) (F : Curve) :
    MvPolynomial.eval (xy p q t) F =
      (MvPolynomial.aeval (fun i : Bool => if i then q else p) F).eval t := by
  rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply,
    MvPolynomial.aeval_eq_eval]
  congr 2
  funext i
  cases i <;> simp [xy]
end
end Stroke


open Polynomial
theorem OMA.solution : type_of% @OMA.S_mo_98860.main := by
  intro f g hf hg ε he
  obtain ⟨p, hp, hp0⟩ := Stroke.tilt f hf ε he {0} (Set.finite_singleton _)
  have hn : derivative p ≠ 0 := by
    intro hz
    exact hp0 0 rfl (by rw [hz, eval_zero])
  obtain ⟨q, hq, hq0⟩ := Stroke.tilt g hg ε he _ (finite_setOfPred_isRoot hn)
  obtain ⟨F, i, hF, hrel, hne⟩ := Stroke.implicit (fun i : Bool => if i then q else p)
  refine ⟨p, q, F, hF, fun t ht => ⟨hp t ht, hq t ht⟩, ?_, ?_, ?_⟩
  · intro t
    by_cases h : (derivative p).eval t = 0
    · exact Or.inr (hq0 t h)
    · exact Or.inl h
  · intro t
    rw [Stroke.subeval, hrel, eval_zero]
  · apply (finite_setOfPred_isRoot hne).subset
    intro t ht
    have hz := ht i
    rw [Stroke.subeval] at hz
    exact hz

