import OMAStatements.S_mo_448914
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Instances.Real.Lemmas

-- Problem: mo-448914 (statement written in this run, statements/mo-448914.lean)
-- Credit: @julianibarz

open Filter Set Topology

-- The normalized cosine decreases on the nonnegative half of the interval.
private lemma normalized_cos_upper (x : ℝ) (hx : |x| ≤ 1) :
    Real.cos x * Real.exp (x ^ 2 / 2) ≤ 1 := by
  have hderiv (y : ℝ) : HasDerivAt
      (fun z : ℝ => Real.cos z * Real.exp (z ^ 2 / 2))
      ((y * Real.cos y - Real.sin y) * Real.exp (y ^ 2 / 2)) y := by
    have hquad : HasDerivAt (fun z : ℝ => z ^ 2 / 2) y y := by
      convert (hasDerivAt_pow 2 y).div_const 2 using 1 <;> first
      | rfl
      | push_cast; ring
    convert (Real.hasDerivAt_cos y).mul ((Real.hasDerivAt_exp _).comp y hquad) using 1 <;> first
    | rfl
    | simp only [Function.comp_apply]; ring
  have hanti : AntitoneOn (fun y : ℝ => Real.cos y * Real.exp (y ^ 2 / 2))
      (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) (by fun_prop)
      (fun y _ => (hderiv y).hasDerivWithinAt) ?_
    intro y hy
    rw [interior_Icc] at hy
    have hyπ : y < Real.pi / 2 := by linarith [hy.2, Real.pi_gt_three]
    have hcos : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hy.1, Real.pi_pos], hyπ⟩
    have htan := Real.le_tan hy.1.le hyπ
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos] at htan
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htan) (Real.exp_nonneg _)
  have h := hanti (show (0 : ℝ) ∈ Icc 0 1 by simp)
    (show |x| ∈ Icc (0 : ℝ) 1 from ⟨abs_nonneg x, hx⟩) (abs_nonneg x)
  simpa [Real.cos_abs, sq_abs] using h

private lemma normalized_cos_bounds (x : ℝ) (hx : |x| ≤ 1) :
    0 ≤ Real.cos x * Real.exp (x ^ 2 / 2) ∧
    1 - (x ^ 2 / 2) ^ 2 ≤ Real.cos x * Real.exp (x ^ 2 / 2) ∧
    Real.cos x * Real.exp (x ^ 2 / 2) ≤ 1 := by
  have hsq : x ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hbase : 0 ≤ 1 - x ^ 2 / 2 := by linarith
  have hcos := Real.one_sub_sq_div_two_le_cos (x := x)
  refine ⟨mul_nonneg (hbase.trans hcos) (Real.exp_nonneg _), ?_, normalized_cos_upper x hx⟩
  calc
    1 - (x ^ 2 / 2) ^ 2 = (1 - x ^ 2 / 2) * (x ^ 2 / 2 + 1) := by ring
    _ ≤ (1 - x ^ 2 / 2) * Real.exp (x ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hbase
    _ ≤ Real.cos x * Real.exp (x ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right hcos (Real.exp_nonneg _)

private lemma gaussian_scale (v : ℝ) (hv : 0 ≤ v) :
    v ^ 2 * Real.exp (-v / 2) ≤ 4 := by
  have h : v / 2 ≤ Real.exp (v / 4) := by
    have he := Real.quadratic_le_exp_of_nonneg (show 0 ≤ v / 4 by positivity)
    nlinarith [sq_nonneg (v / 4 - 1)]
  have hs := pow_le_pow_left₀ (show 0 ≤ v / 2 by positivity) h 2
  rw [pow_two (Real.exp _), ← Real.exp_add] at hs
  rw [show v / 4 + v / 4 = v / 2 by ring] at hs
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

-- Finite products of factors in the unit interval lose at most the sum of their defects.
private lemma product_defect (f d : ℕ → ℝ) (hf₀ : ∀ i, 0 ≤ f i)
    (hf₁ : ∀ i, f i ≤ 1) (hd : ∀ i, 1 - f i ≤ d i) (hs : Summable d) :
    Multipliable f ∧ (∏' i, f i) ≤ 1 ∧ 1 - (∏' i, f i) ≤ ∑' i, d i := by
  classical
  have hp : Multipliable f := by
    refine ⟨_, tendsto_atTop_ciInf (Finset.prod_anti_set_of_le_one hf₀ hf₁) ?_⟩
    exact ⟨0, by rintro _ ⟨s, rfl⟩; exact Finset.prod_nonneg (fun i _ => hf₀ i)⟩
  refine ⟨hp, ?_, ?_⟩
  · exact le_of_tendsto' hp.hasProd fun s =>
      Finset.prod_le_one (fun i _ => hf₀ i) (fun i _ => hf₁ i)
  · have hfin (s : Finset ℕ) :
        1 - (∏ i ∈ s, f i) ≤ ∑ i ∈ s, d i := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi]
        calc
          1 - f i * (∏ j ∈ s, f j) =
              1 - f i + f i * (1 - (∏ j ∈ s, f j)) := by ring
          _ ≤ d i + (1 - (∏ j ∈ s, f j)) := by
            refine add_le_add (hd i) (mul_le_of_le_one_left (sub_nonneg.mpr ?_) (hf₁ i))
            exact Finset.prod_le_one (fun j _ => hf₀ j) (fun j _ => hf₁ j)
          _ ≤ d i + ∑ j ∈ s, d j := add_le_add_right ih _
    exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub hp.hasProd) hs.hasSum hfin

theorem OMA.solution : type_of% @OMA.S_mo_448914.main := by
  intro a t ha ht
  let s := ∑' i, a i ^ 2
  let q := ∑' i, a i ^ 4
  have hs : 0 ≤ s := tsum_nonneg (fun i => sq_nonneg (a i))
  have hq : 0 ≤ q := tsum_nonneg (fun i => by positivity)
  -- Zero variance forces every weight to vanish.
  by_cases hsz : s = 0
  · have haz (i : ℕ) : a i = 0 := by
      have h : a i ^ 2 ≤ s := ha.le_tsum i (fun j _ => sq_nonneg (a j))
      rw [hsz] at h
      nlinarith
    simp [haz]
  let v := s * t ^ 2
  let u (i : ℕ) := (a i * t) ^ 2 / 2
  let r (i : ℕ) := Real.cos (a i * t) * Real.exp (u i)
  have hv : 0 ≤ v := mul_nonneg hs (sq_nonneg t)
  have hu_term (i : ℕ) : u i = a i ^ 2 * (t ^ 2 / 2) := by
    dsimp [u]
    ring
  have hu : Summable u := (ha.mul_right _).congr fun i => (hu_term i).symm
  have hu_sum : ∑' i, u i = v / 2 := by
    rw [tsum_congr hu_term, tsum_mul_right]
    dsimp [s, v]
    ring
  have hu_sq : Summable (fun i => u i ^ 2) := by
    refine hu.of_nonneg_of_le (fun i => sq_nonneg (u i)) ?_
    intro i
    have hsq : (a i * t) ^ 2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (a i * t)) (ht i) 2
    have hu₀ : 0 ≤ u i := by dsimp [u]; positivity
    have hu₁ : u i ≤ 1 := by dsimp [u]; linarith
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hu₁ hu₀
  have hr (i : ℕ) := normalized_cos_bounds (a i * t) (ht i)
  obtain ⟨hrprod, hrle, hrdefect⟩ :=
    product_defect r (fun i => u i ^ 2) (fun i => (hr i).1) (fun i => (hr i).2.2)
      (fun i => sub_le_comm.mp (hr i).2.1) hu_sq
  -- Put the Gaussian factors back to identify the original cosine product.
  have hgaussian : HasProd (fun i => Real.exp (-u i)) (Real.exp (-v / 2)) := by
    simpa only [Function.comp_def, hu_sum, neg_div] using hu.hasSum.neg.rexp
  have hpcos : HasProd (fun i => Real.cos (a i * t))
        ((∏' i, r i) * Real.exp (-v / 2)) := by
    refine (hrprod.hasProd.mul hgaussian).congr_fun ?_
    intro i
    change Real.cos (a i * t) = r i * Real.exp (-u i)
    dsimp only [r]
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hu4 : ∑' i, u i ^ 2 = q * (t ^ 4 / 4) := by
    have hterm (i : ℕ) : u i ^ 2 = a i ^ 4 * (t ^ 4 / 4) := by
      dsimp [u]
      ring
    rw [tsum_congr hterm, tsum_mul_right]
  change |(∏' i, Real.cos (a i * t)) - Real.exp (-s * t ^ 2 / 2)| ≤ q / s ^ 2
  rw [show -s * t ^ 2 / 2 = -v / 2 by dsimp [v]; ring, hpcos.tprod_eq]
  have hdiff : (∏' i, r i) * Real.exp (-v / 2) - Real.exp (-v / 2) ≤ 0 := by
    simpa only [sub_nonpos, one_mul] using mul_le_mul_of_nonneg_right hrle (Real.exp_nonneg _)
  rw [abs_of_nonpos hdiff, le_div_iff₀ (sq_pos_of_ne_zero hsz)]
  rw [hu4] at hrdefect
  calc
    -((∏' i, r i) * Real.exp (-v / 2) - Real.exp (-v / 2)) * s ^ 2 =
        (1 - (∏' i, r i)) * (Real.exp (-v / 2) * s ^ 2) := by ring
    _ ≤ (q * (t ^ 4 / 4)) * (Real.exp (-v / 2) * s ^ 2) :=
      mul_le_mul_of_nonneg_right hrdefect (by positivity)
    _ = (q / 4) * (v ^ 2 * Real.exp (-v / 2)) := by dsimp [v]; ring
    _ ≤ (q / 4) * 4 := mul_le_mul_of_nonneg_left (gaussian_scale v hv) (by positivity)
    _ = q := by ring
