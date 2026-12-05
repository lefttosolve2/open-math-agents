import OMAStatements.S_mo_74020
import Mathlib

namespace OMA.Aux74020

open OMA.S_mo_74020

theorem lin_fderiv (α K : ℝ) (p : P) :
    HasFDerivAt (fun q : P => α * q.1 + q.2 + K)
      (α • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 : HasFDerivAt (fun q : P => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : P => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  exact ((h1.const_mul α).add h2).add_const K

theorem lin_dx (α K : ℝ) (p : P) : dx (fun q : P => α * q.1 + q.2 + K) p = α := by
  rw [dx, (lin_fderiv α K p).fderiv]; simp

theorem lin_dy (α K : ℝ) (p : P) : dy (fun q : P => α * q.1 + q.2 + K) p = 1 := by
  rw [dy, (lin_fderiv α K p).fderiv]; simp

theorem lin_ratio (α K : ℝ) (p : P) : ratio (fun q : P => α * q.1 + q.2 + K) p = α := by
  rw [ratio, lin_dx, lin_dy, div_one]

theorem lin_smooth (α K : ℝ) : ContDiff ℝ ⊤ (fun q : P => α * q.1 + q.2 + K) := by
  fun_prop

theorem solves_lin (a b c d : P → ℝ) (α K : ℝ) (p : P)
    (h1 : c p * (α * p.1 + p.2 + K) + d p ≠ 0)
    (h2 : a p * (α * p.1 + p.2 + K) + b p = α * (c p * (α * p.1 + p.2 + K) + d p)) :
    SolvesAt a b c d (fun q : P => α * q.1 + q.2 + K) p := by
  unfold SolvesAt
  refine ⟨(lin_fderiv α K p).differentiableAt, h1, ?_, ?_⟩
  · rw [lin_dy]; exact one_ne_zero
  · rw [lin_ratio]; exact (div_eq_iff h1).mpr h2

theorem fderiv_pair (z : P → ℝ) (p : P) (u v : ℝ) :
    fderiv ℝ z p (u, v) = u * dx z p + v * dy z p := by
  have h : ((u, v) : P) = u • ((1, 0) : P) + v • ((0, 1) : P) := by
    ext <;> simp
  rw [h, map_add, map_smul, map_smul]; rfl

theorem part1 (a b c d : P → ℝ) (g : ℝ → ℝ) (X : P → P) (L : P → ℝ) (U : Set P)
    (hU : IsOpen U) (hg : Differentiable ℝ g) (hL : ∀ q ∈ U, DifferentiableAt ℝ L (X q))
    (hLX : ∀ q ∈ U, L (X q) = q.1)
    (hX : ∀ q ∈ U, HasDerivAt (fun t => X (q.1, t))
        (c (X q) * g q.1 + d (X q), -(a (X q) * g q.1 + b (X q))) q.2)
    (q : P) (hq : q ∈ U) :
    DifferentiableAt ℝ (fun p => g (L p)) (X q) ∧ g (L (X q)) = g q.1 ∧
      (c (X q) * g (L (X q)) + d (X q) ≠ 0 → dy (fun p => g (L p)) (X q) ≠ 0 →
        SolvesAt a b c d (fun p => g (L p)) (X q)) := by
  have hzq : g (L (X q)) = g q.1 := congrArg g (hLX q hq)
  have hdz : DifferentiableAt ℝ (fun p => g (L p)) (X q) :=
    (hg (L (X q))).comp (X q) (hL q hq)
  refine ⟨hdz, hzq, fun h1 h2 => ?_⟩
  unfold SolvesAt
  refine ⟨hdz, h1, h2, ?_⟩
  have hF : HasFDerivAt (fun p => g (L p)) (fderiv ℝ (fun p => g (L p)) (X q)) (X q) :=
    hdz.hasFDerivAt
  have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun t => X (q.1, t)) (x := q.2) hF (hX q hq)
  have hev : ((fun p => g (L p)) ∘ fun t => X (q.1, t)) =ᶠ[nhds q.2] fun _ => g q.1 := by
    have hcont : Continuous (fun t : ℝ => ((q.1, t) : P)) := by fun_prop
    have hmem : (fun t : ℝ => ((q.1, t) : P)) ⁻¹' U ∈ nhds q.2 :=
      (hU.preimage hcont).mem_nhds hq
    filter_upwards [hmem] with t ht
    exact congrArg g (hLX _ ht)
  have hconst : HasDerivAt (fun _ : ℝ => g q.1) 0 q.2 := hasDerivAt_const (x := q.2) (c := g q.1)
  have h0 := hcomp.unique (hconst.congr_of_eventuallyEq hev)
  rw [fderiv_pair] at h0
  show (a (X q) * g (L (X q)) + b (X q)) / (c (X q) * g (L (X q)) + d (X q)) =
    ratio (fun p => g (L p)) (X q)
  rw [ratio, div_eq_div_iff h1 h2, hzq]
  linear_combination (-1 : ℝ) * h0

end OMA.Aux74020

open OMA.S_mo_74020 OMA.Aux74020

theorem OMA.solution : type_of% @OMA.S_mo_74020.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c d g X L U hU hg hL hLX hX
    refine ⟨fun p => g (L p), fun s hs => congrArg g (hLX _ hs), ?_⟩
    intro q hq
    exact part1 a b c d g X L U hU hg hL hLX hX q hq
  · refine ⟨fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 1, by fun_prop, by fun_prop,
      by fun_prop, by fun_prop, fun K => ⟨fun q => 1 * q.1 + q.2 + 0, fun q => 1 * q.1 + q.2 + K,
        lin_smooth 1 0, lin_smooth 1 K, fun p => ⟨solves_lin _ _ _ _ 1 0 p (by simp) (by simp),
          solves_lin _ _ _ _ 1 K p (by simp) (by simp), by rw [lin_ratio, lin_ratio], ?_⟩⟩⟩
    show (1 * p.1 + p.2 + K) - (1 * p.1 + p.2 + 0) = K
    ring
  · intro ε hε
    have hη : 0 < min ε 1 / 2 := by positivity
    have hη1 : min ε 1 / 2 < ε := by
      have := min_le_left ε 1
      linarith
    have hη2 : min ε 1 / 2 ≤ 1 / 2 := by
      have := min_le_right ε 1
      linarith
    generalize min ε 1 / 2 = η at hη hη1 hη2
    refine ⟨fun _ => η, fun q => 2 - η * q.2, fun _ => 0, fun q => η * q.1 + 2,
      fun q => 1 * q.1 + q.2 + 0, fun q => (1 + η) * q.1 + q.2 + 2,
      by fun_prop, by fun_prop, by fun_prop, by fun_prop, lin_smooth 1 0, lin_smooth (1 + η) 2, ?_⟩
    intro p hp
    simp only [square, Set.mem_prod, Set.mem_Icc] at hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    have hD1 : 1 ≤ η * p.1 + 2 := by
      nlinarith [mul_nonneg hη.le (show (0 : ℝ) ≤ p.1 + 1 by linarith)]
    have hD : 0 < η * p.1 + 2 := by linarith
    refine ⟨?_, solves_lin _ _ _ _ 1 0 p ?_ ?_, solves_lin _ _ _ _ (1 + η) 2 p ?_ ?_, ?_, ?_⟩
    · show η * (η * p.1 + 2) - (2 - η * p.2) * 0 ≠ 0
      rw [mul_zero, sub_zero]
      exact (mul_pos hη hD).ne'
    · show (0 : ℝ) * (1 * p.1 + p.2 + 0) + (η * p.1 + 2) ≠ 0
      rw [zero_mul, zero_add]
      exact hD.ne'
    · show η * (1 * p.1 + p.2 + 0) + (2 - η * p.2) =
        1 * (0 * (1 * p.1 + p.2 + 0) + (η * p.1 + 2))
      ring
    · show (0 : ℝ) * ((1 + η) * p.1 + p.2 + 2) + (η * p.1 + 2) ≠ 0
      rw [zero_mul, zero_add]
      exact hD.ne'
    · show η * ((1 + η) * p.1 + p.2 + 2) + (2 - η * p.2) =
        (1 + η) * (0 * ((1 + η) * p.1 + p.2 + 2) + (η * p.1 + 2))
      ring
    · rw [lin_ratio, lin_ratio]
      have h5 : (1 : ℝ) - (1 + η) = -η := by ring
      rw [h5, abs_neg, abs_of_pos hη]
      exact hη1
    · show 1 ≤ |(1 * p.1 + p.2 + 0) - ((1 + η) * p.1 + p.2 + 2)|
      have h5 : (1 * p.1 + p.2 + 0) - ((1 + η) * p.1 + p.2 + 2) = -(η * p.1 + 2) := by ring
      rw [h5, abs_neg, abs_of_pos hD]
      exact hD1
  · refine ⟨fun _ => 0, fun q => q.1 ^ 2 + q.2 ^ 2, fun _ => 0, fun q => q.1 ^ 2 + q.2 ^ 2,
      fun q => 1 * q.1 + q.2 + 0, by fun_prop, by fun_prop, by fun_prop, by fun_prop,
      lin_smooth 1 0, ?_, ?_⟩
    · intro p hp
      have hD : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by
        intro h
        apply hp
        have e1 := sq_nonneg p.1
        have e2 := sq_nonneg p.2
        have h1 : p.1 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
        have h2 : p.2 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
        exact Prod.ext h1 h2
      refine solves_lin _ _ _ _ 1 0 p ?_ ?_
      · show (0 : ℝ) * (1 * p.1 + p.2 + 0) + (p.1 ^ 2 + p.2 ^ 2) ≠ 0
        rw [zero_mul, zero_add]
        exact hD
      · show (0 : ℝ) * (1 * p.1 + p.2 + 0) + (p.1 ^ 2 + p.2 ^ 2) =
          1 * (0 * (1 * p.1 + p.2 + 0) + (p.1 ^ 2 + p.2 ^ 2))
        ring
    · intro w hw
      rcases hw with ⟨-, h2, -⟩
      exact h2 (by simp)
