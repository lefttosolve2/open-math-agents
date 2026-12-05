import OMAStatements.S_mo_404443
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Dimension.Finrank

-- Problem: Are all multivariable entire functions obtainable in finitely many steps?
-- Upstream: formal-conjectures statements/mo-404443.lean:0 (declaration OMA.S_mo_404443.main)
-- Credit: @JuliBD
-- Refute EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_404443.Disproof

open scoped BigOperators
open Filter Topology

/-! ### Section 1: Bivariate Entire Power Series -/

private def EntireSeries (f : (Fin 2 → ℂ) → ℂ) (c : ℕ × ℕ → ℂ) : Prop :=
  (∀ R : ℝ, 0 ≤ R → Summable (fun pq : ℕ × ℕ => ‖c pq‖ * R ^ (pq.1 + pq.2))) ∧
  (∀ z : Fin 2 → ℂ, HasSum (fun pq : ℕ × ℕ => c pq * z 0 ^ pq.1 * z 1 ^ pq.2) (f z))

private lemma summable_term_of_entire {f c} (h : EntireSeries f c) (z : Fin 2 → ℂ) :
    Summable (fun pq : ℕ × ℕ => ‖c pq * z 0 ^ pq.1 * z 1 ^ pq.2‖) := by
  let R : ℝ := max ‖z 0‖ ‖z 1‖
  have hR : 0 ≤ R := le_trans (norm_nonneg _) (le_max_left _ _)
  refine (h.1 R hR).of_nonneg_of_le (fun _ => norm_nonneg _) fun pq => ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_add, mul_assoc]
  gcongr
  · exact le_max_left _ _
  · exact le_max_right _ _

private lemma powerSeries1D_eq_zero (a : ℕ → ℂ)
    (hsum : ∀ R : ℝ, 0 ≤ R → Summable (fun n : ℕ => ‖a n‖ * R ^ n))
    (hzero : ∀ w : ℂ, HasSum (fun n : ℕ => a n * w ^ n) 0) :
    ∀ n : ℕ, a n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hnorm : ∀ r : ℝ, 0 < r → r ≤ 1 →
        ‖a n‖ ≤ r * ∑' m : ℕ, ‖a (n + 1 + m)‖ := by
      intro r hr hr1
      have hw0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have h1 : HasSum (fun k : ℕ => a k * (r : ℂ) ^ k) 0 := hzero r
      have hshift : HasSum (fun k : ℕ => a (k + n) * (r : ℂ) ^ (k + n)) 0 := by
        have hfin : ∑ i ∈ Finset.range n, a i * (r : ℂ) ^ i = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
        have h2 := (hasSum_nat_add_iff' n).mpr h1
        simpa [hfin] using h2
      have hdiv : HasSum (fun k : ℕ => a (k + n) * (r : ℂ) ^ k) 0 := by
        have := hshift.mul_right (((r : ℂ) ^ n)⁻¹)
        simp only [zero_mul] at this
        refine this.congr_fun fun k => ?_
        rw [pow_add, mul_assoc, mul_inv_cancel_right₀ (pow_ne_zero n hw0)]
      have htail : HasSum (fun m : ℕ => a (m + 1 + n) * (r : ℂ) ^ (m + 1)) (-a n) := by
        have h2 := (hasSum_nat_add_iff' 1).mpr hdiv
        simpa [Finset.sum_range_one] using h2
      have htail_eq : HasSum (fun m : ℕ => a (n + 1 + m) * (r : ℂ) ^ (m + 1)) (-a n) :=
        htail.congr_fun fun m => by rw [show m + 1 + n = n + 1 + m by omega]
      have hs1 : Summable (fun m : ℕ => ‖a (n + 1 + m)‖) := by
        have hcomp : Summable (fun m : ℕ => ‖a (n + 1 + m)‖ * (1 : ℝ) ^ (n + 1 + m)) :=
          (hsum 1 zero_le_one).comp_injective
            (fun x y (hxy : n + 1 + x = n + 1 + y) => by omega)
        simpa using hcomp
      have hle : ∀ m : ℕ, ‖a (n + 1 + m) * (r : ℂ) ^ (m + 1)‖ ≤ r * ‖a (n + 1 + m)‖ := by
        intro m
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le, pow_succ']
        have hpow : r ^ m ≤ 1 := pow_le_one₀ hr.le hr1
        calc ‖a (n + 1 + m)‖ * (r * r ^ m) ≤ ‖a (n + 1 + m)‖ * (r * 1) := by gcongr
          _ = r * ‖a (n + 1 + m)‖ := by ring
      have hnorm_le : ‖-a n‖ ≤ ∑' m : ℕ, ‖a (n + 1 + m) * (r : ℂ) ^ (m + 1)‖ := by
        rw [← htail_eq.tsum_eq]
        exact norm_tsum_le_tsum_norm
          ((hs1.mul_left r).of_nonneg_of_le (fun _ => norm_nonneg _) hle)
      rw [norm_neg] at hnorm_le
      calc ‖a n‖ ≤ ∑' m : ℕ, ‖a (n + 1 + m) * (r : ℂ) ^ (m + 1)‖ := hnorm_le
        _ ≤ ∑' m : ℕ, r * ‖a (n + 1 + m)‖ :=
          ((hs1.mul_left r).of_nonneg_of_le (fun _ => norm_nonneg _) hle).tsum_le_tsum
            hle (hs1.mul_left r)
        _ = r * ∑' m : ℕ, ‖a (n + 1 + m)‖ := tsum_mul_left
    by_contra hne
    have hpos : 0 < ‖a n‖ := norm_pos_iff.mpr hne
    set M : ℝ := ∑' m : ℕ, ‖a (n + 1 + m)‖
    have hM0 : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
    let r : ℝ := min 1 (‖a n‖ / (2 * (M + 1)))
    have hr_pos : 0 < r := lt_min zero_lt_one (div_pos hpos (by linarith))
    have hr_le1 : r ≤ 1 := min_le_left _ _
    have hbound := hnorm r hr_pos hr_le1
    have hr_le2 : r ≤ ‖a n‖ / (2 * (M + 1)) := min_le_right _ _
    have : r * M ≤ ‖a n‖ / 2 := by
      calc r * M ≤ (‖a n‖ / (2 * (M + 1))) * M := by gcongr
        _ = (‖a n‖ * M) / (2 * (M + 1)) := by ring
        _ ≤ ‖a n‖ / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    linarith

private lemma summable_tsum_prod_fst {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    Summable (fun k : ℕ => ∑' q : ℕ, f (k, q)) := by
  have hsig : HasSum (fun x : (k : ℕ) × ℕ => f (x.1, x.2)) (∑' x, f x) :=
    (Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff.mpr hf.hasSum
  exact (hsig.sigma fun k => (hf.comp_injective (fun x y h => by simpa using h)).hasSum).summable

private lemma EntireSeries.unique {f c₁ c₂} (h₁ : EntireSeries f c₁) (h₂ : EntireSeries f c₂) :
    c₁ = c₂ := by
  let d : ℕ × ℕ → ℂ := fun pq => c₁ pq - c₂ pq
  have hd_sum : ∀ R : ℝ, 0 ≤ R → Summable (fun pq : ℕ × ℕ => ‖d pq‖ * R ^ (pq.1 + pq.2)) := by
    intro R hR
    refine ((h₁.1 R hR).add (h₂.1 R hR)).of_nonneg_of_le
      (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR _)) fun pq => ?_
    calc ‖c₁ pq - c₂ pq‖ * R ^ (pq.1 + pq.2)
        ≤ (‖c₁ pq‖ + ‖c₂ pq‖) * R ^ (pq.1 + pq.2) := by gcongr; exact norm_sub_le _ _
      _ = ‖c₁ pq‖ * R ^ (pq.1 + pq.2) + ‖c₂ pq‖ * R ^ (pq.1 + pq.2) := add_mul _ _ _
  have hd_zero : ∀ z : Fin 2 → ℂ, HasSum (fun pq : ℕ × ℕ => d pq * z 0 ^ pq.1 * z 1 ^ pq.2) 0 := by
    intro z
    have := (h₁.2 z).sub (h₂.2 z)
    rw [sub_self] at this
    exact this.congr_fun fun pq => by dsimp [d]; ring
  have hd_row_sum : ∀ (p : ℕ) (R : ℝ), 0 ≤ R → Summable (fun q : ℕ => ‖d (p, q)‖ * R ^ q) := by
    intro p R hR
    let M : ℝ := max 1 R
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM0 : 0 ≤ M := le_trans zero_le_one hM1
    have hcomp : Summable (fun q : ℕ => ‖d (p, q)‖ * M ^ (p + q)) :=
      (hd_sum M hM0).comp_injective (fun x y h => by simpa using h)
    refine hcomp.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR _)) fun q => ?_
    rw [pow_add]
    have h1 : 1 ≤ M ^ p := one_le_pow₀ hM1
    have h2 : R ^ q ≤ M ^ q := pow_le_pow_left₀ hR (le_max_right _ _) q
    calc ‖d (p, q)‖ * R ^ q = ‖d (p, q)‖ * (1 * R ^ q) := by ring
      _ ≤ ‖d (p, q)‖ * (M ^ p * M ^ q) := by gcongr
  have hrow_zero : ∀ (p : ℕ) (w : ℂ), HasSum (fun q : ℕ => d (p, q) * w ^ q) 0 := by
    intro p w
    let a : ℕ → ℂ := fun k => ∑' q : ℕ, d (k, q) * w ^ q
    have ha_sum : ∀ R : ℝ, 0 ≤ R → Summable (fun k : ℕ => ‖a k‖ * R ^ k) := by
      intro R hR
      let M : ℝ := max 1 (max R ‖w‖)
      have hM1 : 1 ≤ M := le_max_left _ _
      have hM0 : 0 ≤ M := le_trans zero_le_one hM1
      have hprod : Summable (fun pq : ℕ × ℕ => ‖d pq‖ * M ^ (pq.1 + pq.2)) := hd_sum M hM0
      have houter : Summable (fun k : ℕ => ∑' q : ℕ, ‖d (k, q)‖ * M ^ (k + q)) :=
        summable_tsum_prod_fst hprod
      refine houter.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR _)) fun k => ?_
      have hs_row : Summable (fun q : ℕ => ‖d (k, q)‖ * ‖w‖ ^ q) := hd_row_sum k ‖w‖ (norm_nonneg _)
      have hnorm_ak : ‖a k‖ ≤ ∑' q : ℕ, ‖d (k, q)‖ * ‖w‖ ^ q := by
        calc ‖∑' q : ℕ, d (k, q) * w ^ q‖
            ≤ ∑' q : ℕ, ‖d (k, q) * w ^ q‖ :=
              norm_tsum_le_tsum_norm (hs_row.congr fun q => by rw [norm_mul, norm_pow])
          _ = ∑' q : ℕ, ‖d (k, q)‖ * ‖w‖ ^ q := by
              congr 1; ext q; rw [norm_mul, norm_pow]
      have hs_k : Summable (fun q : ℕ => ‖d (k, q)‖ * M ^ (k + q)) :=
        hprod.comp_injective (fun x y h => by simpa using h)
      calc ‖a k‖ * R ^ k ≤ (∑' q : ℕ, ‖d (k, q)‖ * ‖w‖ ^ q) * R ^ k := by gcongr
        _ = ∑' q : ℕ, (‖d (k, q)‖ * ‖w‖ ^ q) * R ^ k := tsum_mul_right.symm
        _ ≤ ∑' q : ℕ, ‖d (k, q)‖ * M ^ (k + q) := by
            refine (hs_row.mul_right (R ^ k)).tsum_le_tsum (fun q => ?_) hs_k
            rw [pow_add]
            have hR_le : R ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
            have hw_le : ‖w‖ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
            calc (‖d (k, q)‖ * ‖w‖ ^ q) * R ^ k
                = ‖d (k, q)‖ * (R ^ k * ‖w‖ ^ q) := by ring
              _ ≤ ‖d (k, q)‖ * (M ^ k * M ^ q) := by gcongr
    have ha_zero : ∀ u : ℂ, HasSum (fun k : ℕ => a k * u ^ k) 0 := by
      intro u
      let z : Fin 2 → ℂ := ![u, w]
      have hz0 : HasSum (fun pq : ℕ × ℕ => d pq * u ^ pq.1 * w ^ pq.2) 0 := by
        simpa [z] using hd_zero z
      have hs_norm : Summable (fun pq : ℕ × ℕ => ‖d pq * u ^ pq.1 * w ^ pq.2‖) :=
        summable_term_of_entire ⟨hd_sum, hd_zero⟩ z
      have hs_val : Summable (fun pq : ℕ × ℕ => d pq * u ^ pq.1 * w ^ pq.2) :=
        hs_norm.of_norm
      have hsig : HasSum (fun x : (k : ℕ) × ℕ => d (x.1, x.2) * u ^ x.1 * w ^ x.2) 0 :=
        (Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff.mpr hz0
      have hsum_rows : HasSum (fun k : ℕ => ∑' q : ℕ, d (k, q) * u ^ k * w ^ q) 0 :=
        hsig.sigma (fun k => (hs_val.comp_injective (fun x y h => by simpa using h)).hasSum)
      refine hsum_rows.congr_fun fun k => ?_
      dsimp [a]
      rw [← tsum_mul_right]
      congr 1; ext q; ring
    have hap0 : a p = 0 := powerSeries1D_eq_zero a ha_sum ha_zero p
    have hs_p : Summable (fun q : ℕ => d (p, q) * w ^ q) :=
      ((hd_row_sum p ‖w‖ (norm_nonneg _)).congr fun q => by rw [norm_mul, norm_pow]).of_norm
    rw [← hap0]
    exact hs_p.hasSum
  funext ⟨p, q⟩
  have hdpq : d (p, q) = 0 := powerSeries1D_eq_zero (fun q => d (p, q)) (hd_row_sum p) (hrow_zero p) q
  exact sub_eq_zero.mp hdpq

/-! ### Section 2: Factorial-Bounded Entire Functions are Differentiable -/

private lemma summable_factorial_pairs (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun pq : ℕ × ℕ => R ^ (pq.1 + pq.2) / ((pq.1 + pq.2).factorial : ℝ)) := by
  have h1d : Summable (fun k : ℕ => (k + 1 : ℝ) * (R ^ k / (k.factorial : ℝ))) := by
    refine (Real.summable_pow_div_factorial (2 * R)).of_nonneg_of_le
      (fun k => by positivity) fun k => ?_
    have hk : (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        push_cast
        rw [pow_succ]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        linarith
    rw [mul_pow]
    calc (k + 1 : ℝ) * (R ^ k / (k.factorial : ℝ))
        ≤ (2 : ℝ) ^ k * (R ^ k / (k.factorial : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ k * R ^ k / (k.factorial : ℝ) := by ring
  let e : ℕ × ℕ ≃ Σ k : ℕ, Fin (k + 1) :=
    { toFun := fun pq => ⟨pq.1 + pq.2, ⟨pq.1, by omega⟩⟩
      invFun := fun ⟨k, i⟩ => (i.val, k - i.val)
      left_inv := fun ⟨p, q⟩ => by ext <;> simp
      right_inv := fun ⟨k, ⟨i, hi⟩⟩ => by
        refine Sigma.ext (by dsimp; omega) ?_
        exact (Fin.heq_ext_iff (by dsimp; omega)).mpr rfl }
  refine e.symm.summable_iff.mp ?_
  refine (summable_sigma_of_nonneg (f := fun x : Σ k : ℕ, Fin (k + 1) =>
      R ^ ((e.symm x).1 + (e.symm x).2) / (((e.symm x).1 + (e.symm x).2).factorial : ℝ))
      (fun x => div_nonneg (pow_nonneg hR _) (Nat.cast_nonneg _))).mpr ?_
  constructor
  · intro k
    exact summable_of_hasFiniteSupport (Set.toFinite _)
  · refine h1d.congr fun k => ?_
    rw [tsum_fintype]
    have hterm : ∀ i : Fin (k + 1),
        R ^ ((e.symm ⟨k, i⟩).1 + (e.symm ⟨k, i⟩).2) /
          (((e.symm ⟨k, i⟩).1 + (e.symm ⟨k, i⟩).2).factorial : ℝ) =
        R ^ k / (k.factorial : ℝ) := by
      intro ⟨i, hi⟩
      have hsum : i + (k - i) = k := by omega
      simp [e, hsum]
    simp [hterm]

private lemma norm_pow_sub_linear_le (z h : ℂ) (R : ℝ) (hz : ‖z‖ + 1 ≤ R) (hh : ‖h‖ ≤ 1) (n : ℕ) :
    ‖(z + h) ^ n - z ^ n - (n : ℂ) * z ^ (n - 1) * h‖ ≤
      ((n : ℝ) ^ 2 * R ^ n) * ‖h‖ ^ 2 := by
  have hR1 : 1 ≤ R := le_trans (by linarith [norm_nonneg z]) hz
  have hR0 : 0 ≤ R := le_trans zero_le_one hR1
  have hzR : ‖z‖ ≤ R := by linarith
  have hzhR : ‖z + h‖ ≤ R := le_trans (norm_add_le z h) (by linarith)
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp; positivity
    | succ n =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      have hsplit : (z + h) ^ (n + 2) - z ^ (n + 2) - ((n + 2 : ℕ) : ℂ) * z ^ (n + 1) * h =
          (z + h) * ((z + h) ^ (n + 1) - z ^ (n + 1) - ((n + 1 : ℕ) : ℂ) * z ^ n * h) +
          ((n + 1 : ℕ) : ℂ) * z ^ n * h ^ 2 := by
        push_cast
        ring
      change ‖(z + h) ^ (n + 2) - z ^ (n + 2) - ((n + 2 : ℕ) : ℂ) * z ^ (n + 1) * h‖ ≤
        (((n + 2 : ℕ) : ℝ) ^ 2 * R ^ (n + 2)) * ‖h‖ ^ 2
      rw [hsplit]
      have h1 : ‖(z + h) * ((z + h) ^ (n + 1) - z ^ (n + 1) - ((n + 1 : ℕ) : ℂ) * z ^ n * h)‖ ≤
          R * (((n + 1 : ℕ) : ℝ) ^ 2 * R ^ (n + 1) * ‖h‖ ^ 2) := by
        rw [norm_mul]
        exact mul_le_mul hzhR ih (norm_nonneg _) hR0
      have h2 : ‖((n + 1 : ℕ) : ℂ) * z ^ n * h ^ 2‖ ≤
          ((n + 1 : ℕ) : ℝ) * R ^ (n + 2) * ‖h‖ ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
        have hpow : ‖z‖ ^ n ≤ R ^ (n + 2) :=
          le_trans (pow_le_pow_left₀ (norm_nonneg _) hzR n)
            (pow_le_pow_right₀ hR1 (by omega))
        gcongr
      calc ‖(z + h) * ((z + h) ^ (n + 1) - z ^ (n + 1) - ((n + 1 : ℕ) : ℂ) * z ^ n * h) +
              ((n + 1 : ℕ) : ℂ) * z ^ n * h ^ 2‖
          ≤ ‖(z + h) * ((z + h) ^ (n + 1) - z ^ (n + 1) - ((n + 1 : ℕ) : ℂ) * z ^ n * h)‖ +
              ‖((n + 1 : ℕ) : ℂ) * z ^ n * h ^ 2‖ := norm_add_le _ _
        _ ≤ R * (((n + 1 : ℕ) : ℝ) ^ 2 * R ^ (n + 1) * ‖h‖ ^ 2) +
              ((n + 1 : ℕ) : ℝ) * R ^ (n + 2) * ‖h‖ ^ 2 := add_le_add h1 h2
        _ = ((((n + 1 : ℕ) : ℝ) ^ 2 + ((n + 1 : ℕ) : ℝ)) * R ^ (n + 2)) * ‖h‖ ^ 2 := by
            rw [pow_succ' R (n + 1)]; ring
        _ ≤ (((n + 2 : ℕ) : ℝ) ^ 2 * R ^ (n + 2)) * ‖h‖ ^ 2 := by
            gcongr
            push_cast
            nlinarith

private lemma norm_bivar_sub_linear_le (z h : Fin 2 → ℂ) (R : ℝ)
    (hz : ‖z‖ + 1 ≤ R) (hh : ‖h‖ ≤ 1) (p q : ℕ) :
    ‖(z 0 + h 0) ^ p * (z 1 + h 1) ^ q - z 0 ^ p * z 1 ^ q -
        ((p : ℂ) * z 0 ^ (p - 1) * z 1 ^ q * h 0 + (q : ℂ) * z 0 ^ p * z 1 ^ (q - 1) * h 1)‖ ≤
      (4 * ((p + q + 1 : ℕ) : ℝ) ^ 2 * R ^ (p + q)) * ‖h‖ ^ 2 := by
  have hz0 : ‖z 0‖ + 1 ≤ R := by linarith [norm_le_pi_norm z 0]
  have hz1 : ‖z 1‖ + 1 ≤ R := by linarith [norm_le_pi_norm z 1]
  have hh0 : ‖h 0‖ ≤ 1 := le_trans (norm_le_pi_norm h 0) hh
  have hh1 : ‖h 1‖ ≤ 1 := le_trans (norm_le_pi_norm h 1) hh
  have hR1 : 1 ≤ R := le_trans (by linarith [norm_nonneg (z 0)]) hz0
  have hR0 : 0 ≤ R := le_trans zero_le_one hR1
  have hz0R : ‖z 0‖ ≤ R := by linarith
  have hz1R : ‖z 1‖ ≤ R := by linarith
  have hzh0R : ‖z 0 + h 0‖ ≤ R := le_trans (norm_add_le _ _) (by linarith)
  have hzh1R : ‖z 1 + h 1‖ ≤ R := le_trans (norm_add_le _ _) (by linarith)
  let A := (z 0 + h 0) ^ p - z 0 ^ p - (p : ℂ) * z 0 ^ (p - 1) * h 0
  let B := (z 1 + h 1) ^ q - z 1 ^ q - (q : ℂ) * z 1 ^ (q - 1) * h 1
  have hA : ‖A‖ ≤ ((p : ℝ) ^ 2 * R ^ p) * ‖h‖ ^ 2 := by
    calc ‖A‖ ≤ ((p : ℝ) ^ 2 * R ^ p) * ‖h 0‖ ^ 2 := norm_pow_sub_linear_le (z 0) (h 0) R hz0 hh0 p
      _ ≤ ((p : ℝ) ^ 2 * R ^ p) * ‖h‖ ^ 2 := by gcongr; exact norm_le_pi_norm h 0
  have hB : ‖B‖ ≤ ((q : ℝ) ^ 2 * R ^ q) * ‖h‖ ^ 2 := by
    calc ‖B‖ ≤ ((q : ℝ) ^ 2 * R ^ q) * ‖h 1‖ ^ 2 := norm_pow_sub_linear_le (z 1) (h 1) R hz1 hh1 q
      _ ≤ ((q : ℝ) ^ 2 * R ^ q) * ‖h‖ ^ 2 := by gcongr; exact norm_le_pi_norm h 1
  have hdiff1 : ‖(z 1 + h 1) ^ q - z 1 ^ q‖ ≤ (q : ℝ) * R ^ q * ‖h‖ := by
    clear B hB
    induction q with
    | zero => simp
    | succ q ihq =>
      have ht : (z 1 + h 1) ^ (q + 1) - z 1 ^ (q + 1) =
          (z 1 + h 1) * ((z 1 + h 1) ^ q - z 1 ^ q) + z 1 ^ q * h 1 := by ring
      rw [ht]
      have h1 : ‖(z 1 + h 1) * ((z 1 + h 1) ^ q - z 1 ^ q)‖ ≤ R * ((q : ℝ) * R ^ q * ‖h‖) := by
        rw [norm_mul]
        exact mul_le_mul hzh1R ihq (norm_nonneg _) hR0
      have h2 : ‖z 1 ^ q * h 1‖ ≤ R ^ (q + 1) * ‖h‖ := by
        rw [norm_mul, norm_pow]
        have : ‖z 1‖ ^ q ≤ R ^ (q + 1) :=
          le_trans (pow_le_pow_left₀ (norm_nonneg _) hz1R q) (pow_le_pow_right₀ hR1 (by omega))
        exact mul_le_mul this (norm_le_pi_norm h 1) (norm_nonneg _) (pow_nonneg hR0 _)
      calc ‖(z 1 + h 1) * ((z 1 + h 1) ^ q - z 1 ^ q) + z 1 ^ q * h 1‖
          ≤ ‖(z 1 + h 1) * ((z 1 + h 1) ^ q - z 1 ^ q)‖ + ‖z 1 ^ q * h 1‖ := norm_add_le _ _
        _ ≤ R * ((q : ℝ) * R ^ q * ‖h‖) + R ^ (q + 1) * ‖h‖ := add_le_add h1 h2
        _ = ((q + 1 : ℕ) : ℝ) * R ^ (q + 1) * ‖h‖ := by push_cast; rw [pow_succ' R q]; ring
  have hident : (z 0 + h 0) ^ p * (z 1 + h 1) ^ q - z 0 ^ p * z 1 ^ q -
      ((p : ℂ) * z 0 ^ (p - 1) * z 1 ^ q * h 0 + (q : ℂ) * z 0 ^ p * z 1 ^ (q - 1) * h 1) =
      A * (z 1 + h 1) ^ q + z 0 ^ p * B +
      ((p : ℂ) * z 0 ^ (p - 1) * h 0) * ((z 1 + h 1) ^ q - z 1 ^ q) := by
    dsimp [A, B]; ring
  rw [hident]
  have t1 : ‖A * (z 1 + h 1) ^ q‖ ≤ ((p : ℝ) ^ 2 * R ^ (p + q)) * ‖h‖ ^ 2 := by
    rw [norm_mul, norm_pow, pow_add]
    calc ‖A‖ * ‖z 1 + h 1‖ ^ q ≤ (((p : ℝ) ^ 2 * R ^ p) * ‖h‖ ^ 2) * R ^ q := by gcongr
      _ = ((p : ℝ) ^ 2 * (R ^ p * R ^ q)) * ‖h‖ ^ 2 := by ring
  have t2 : ‖z 0 ^ p * B‖ ≤ ((q : ℝ) ^ 2 * R ^ (p + q)) * ‖h‖ ^ 2 := by
    rw [norm_mul, norm_pow, pow_add]
    calc ‖z 0‖ ^ p * ‖B‖ ≤ R ^ p * (((q : ℝ) ^ 2 * R ^ q) * ‖h‖ ^ 2) := by gcongr
      _ = ((q : ℝ) ^ 2 * (R ^ p * R ^ q)) * ‖h‖ ^ 2 := by ring
  have t3 : ‖((p : ℂ) * z 0 ^ (p - 1) * h 0) * ((z 1 + h 1) ^ q - z 1 ^ q)‖ ≤
      ((p : ℝ) * (q : ℝ) * R ^ (p + q)) * ‖h‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, pow_add]
    have hpz : ‖z 0‖ ^ (p - 1) ≤ R ^ p :=
      le_trans (pow_le_pow_left₀ (norm_nonneg _) hz0R (p - 1))
        (pow_le_pow_right₀ hR1 (Nat.sub_le p 1))
    calc (p : ℝ) * ‖z 0‖ ^ (p - 1) * ‖h 0‖ * ‖(z 1 + h 1) ^ q - z 1 ^ q‖
        ≤ (p : ℝ) * R ^ p * ‖h‖ * ((q : ℝ) * R ^ q * ‖h‖) := by
          gcongr; exact norm_le_pi_norm h 0
      _ = ((p : ℝ) * (q : ℝ) * (R ^ p * R ^ q)) * ‖h‖ ^ 2 := by ring
  calc ‖A * (z 1 + h 1) ^ q + z 0 ^ p * B +
          ((p : ℂ) * z 0 ^ (p - 1) * h 0) * ((z 1 + h 1) ^ q - z 1 ^ q)‖
      ≤ ‖A * (z 1 + h 1) ^ q + z 0 ^ p * B‖ +
          ‖((p : ℂ) * z 0 ^ (p - 1) * h 0) * ((z 1 + h 1) ^ q - z 1 ^ q)‖ := norm_add_le _ _
    _ ≤ (‖A * (z 1 + h 1) ^ q‖ + ‖z 0 ^ p * B‖) +
          ‖((p : ℂ) * z 0 ^ (p - 1) * h 0) * ((z 1 + h 1) ^ q - z 1 ^ q)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ((p : ℝ) ^ 2 * R ^ (p + q)) * ‖h‖ ^ 2 + ((q : ℝ) ^ 2 * R ^ (p + q)) * ‖h‖ ^ 2 +
          ((p : ℝ) * (q : ℝ) * R ^ (p + q)) * ‖h‖ ^ 2 :=
        add_le_add (add_le_add t1 t2) t3
    _ = (((p : ℝ) ^ 2 + (q : ℝ) ^ 2 + (p : ℝ) * (q : ℝ)) * R ^ (p + q)) * ‖h‖ ^ 2 := by ring
    _ ≤ (4 * ((p + q + 1 : ℕ) : ℝ) ^ 2 * R ^ (p + q)) * ‖h‖ ^ 2 := by
        gcongr
        push_cast
        nlinarith

private lemma entireSeries_and_differentiable_of_factorial_bound (c : ℕ × ℕ → ℂ)
    (hbound : ∀ pq : ℕ × ℕ, ‖c pq‖ ≤ 1 / ((pq.1 + pq.2).factorial : ℝ)) :
    let F : (Fin 2 → ℂ) → ℂ := fun z => ∑' pq : ℕ × ℕ, c pq * z 0 ^ pq.1 * z 1 ^ pq.2
    EntireSeries F c ∧ Differentiable ℂ F := by
  intro F
  have hsum_R : ∀ R : ℝ, 0 ≤ R → Summable (fun pq : ℕ × ℕ => ‖c pq‖ * R ^ (pq.1 + pq.2)) := by
    intro R hR
    refine (summable_factorial_pairs R hR).of_nonneg_of_le
      (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR _)) fun pq => ?_
    calc ‖c pq‖ * R ^ (pq.1 + pq.2)
        ≤ (1 / ((pq.1 + pq.2).factorial : ℝ)) * R ^ (pq.1 + pq.2) := by gcongr; exact hbound pq
      _ = R ^ (pq.1 + pq.2) / ((pq.1 + pq.2).factorial : ℝ) := by ring
  have hF_ent : EntireSeries F c := by
    refine ⟨hsum_R, fun z => ?_⟩
    have hs : Summable (fun pq : ℕ × ℕ => ‖c pq * z 0 ^ pq.1 * z 1 ^ pq.2‖) := by
      let R : ℝ := max ‖z 0‖ ‖z 1‖
      have hR : 0 ≤ R := le_trans (norm_nonneg _) (le_max_left _ _)
      refine (hsum_R R hR).of_nonneg_of_le (fun _ => norm_nonneg _) fun pq => ?_
      rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_add, mul_assoc]
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact hs.of_norm.hasSum
  refine ⟨hF_ent, fun z => ?_⟩
  let R : ℝ := ‖z‖ + 1
  have hR1 : 1 ≤ R := by linarith [norm_nonneg z]
  have hR0 : 0 ≤ R := le_trans zero_le_one hR1
  have hdom : Summable (fun pq : ℕ × ℕ =>
      ‖c pq‖ * (4 * ((pq.1 + pq.2 + 1 : ℕ) : ℝ) ^ 2 * R ^ (pq.1 + pq.2))) := by
    refine ((summable_factorial_pairs (4 * R) (by positivity)).mul_left 16).of_nonneg_of_le
      (fun _ => by positivity) fun pq => ?_
    have hk : ((pq.1 + pq.2 + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (4 : ℝ) ^ (pq.1 + pq.2) := by
      have hstep : ∀ n : ℕ, (n + 1 : ℝ) ≤ (2 : ℝ) ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          push_cast; rw [pow_succ]; linarith [one_le_pow₀ (a := (2 : ℝ)) (by norm_num) (n := n)]
      have h2 : ((pq.1 + pq.2 + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (pq.1 + pq.2) := by
        have := hstep (pq.1 + pq.2)
        push_cast at this ⊢
        linarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (pq.1 + pq.2)]
      calc ((pq.1 + pq.2 + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * (2 : ℝ) ^ (pq.1 + pq.2)) ^ 2 := by gcongr
        _ = 4 * ((2 : ℝ) ^ 2) ^ (pq.1 + pq.2) := by
            rw [mul_pow, ← pow_mul, mul_comm (pq.1 + pq.2) 2, pow_mul]; norm_num
        _ = 4 * (4 : ℝ) ^ (pq.1 + pq.2) := by norm_num
    calc ‖c pq‖ * (4 * ((pq.1 + pq.2 + 1 : ℕ) : ℝ) ^ 2 * R ^ (pq.1 + pq.2))
        ≤ (1 / ((pq.1 + pq.2).factorial : ℝ)) *
            (4 * (4 * (4 : ℝ) ^ (pq.1 + pq.2)) * R ^ (pq.1 + pq.2)) := by
          gcongr; exact hbound pq
      _ = 16 * ((4 * R) ^ (pq.1 + pq.2) / ((pq.1 + pq.2).factorial : ℝ)) := by
          rw [mul_pow]; ring
  have hs_d0 : Summable (fun pq : ℕ × ℕ => c pq * (pq.1 : ℂ) * z 0 ^ (pq.1 - 1) * z 1 ^ pq.2) := by
    apply Summable.of_norm
    refine hdom.of_nonneg_of_le (fun _ => norm_nonneg _) fun pq => ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
    have hp : ‖z 0‖ ^ (pq.1 - 1) ≤ R ^ pq.1 :=
      le_trans (pow_le_pow_left₀ (norm_nonneg _) (le_trans (norm_le_pi_norm z 0) (by linarith)) _)
        (pow_le_pow_right₀ hR1 (Nat.sub_le _ 1))
    have hq : ‖z 1‖ ^ pq.2 ≤ R ^ pq.2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_trans (norm_le_pi_norm z 1) (by linarith)) _
    have hlin : (pq.1 : ℝ) ≤ 4 * ((pq.1 + pq.2 + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) pq.1, Nat.cast_nonneg (α := ℝ) pq.2]
    calc ‖c pq‖ * (pq.1 : ℝ) * ‖z 0‖ ^ (pq.1 - 1) * ‖z 1‖ ^ pq.2
        ≤ ‖c pq‖ * (4 * ((pq.1 + pq.2 + 1 : ℕ) : ℝ) ^ 2) * R ^ pq.1 * R ^ pq.2 := by gcongr
      _ = ‖c pq‖ * (4 * ((pq.1 + pq.2 + 1 : ℕ) : ℝ) ^ 2 * R ^ (pq.1 + pq.2)) := by
          rw [pow_add]; ring
  have hs_d1 : Summable (fun pq : ℕ × ℕ => c pq * (pq.2 : ℂ) * z 0 ^ pq.1 * z 1 ^ (pq.2 - 1)) := by
    apply Summable.of_norm
    refine hdom.of_nonneg_of_le (fun _ => norm_nonneg _) fun pq => ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
    have hp : ‖z 0‖ ^ pq.1 ≤ R ^ pq.1 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_trans (norm_le_pi_norm z 0) (by linarith)) _
    have hq : ‖z 1‖ ^ (pq.2 - 1) ≤ R ^ pq.2 :=
      le_trans (pow_le_pow_left₀ (norm_nonneg _) (le_trans (norm_le_pi_norm z 1) (by linarith)) _)
        (pow_le_pow_right₀ hR1 (Nat.sub_le _ 1))
    have hlin : (pq.2 : ℝ) ≤ 4 * ((pq.1 + pq.2 + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) pq.1, Nat.cast_nonneg (α := ℝ) pq.2]
    calc ‖c pq‖ * (pq.2 : ℝ) * ‖z 0‖ ^ pq.1 * ‖z 1‖ ^ (pq.2 - 1)
        ≤ ‖c pq‖ * (4 * ((pq.1 + pq.2 + 1 : ℕ) : ℝ) ^ 2) * R ^ pq.1 * R ^ pq.2 := by gcongr
      _ = ‖c pq‖ * (4 * ((pq.1 + pq.2 + 1 : ℕ) : ℝ) ^ 2 * R ^ (pq.1 + pq.2)) := by
          rw [pow_add]; ring
  set d0 : ℂ := ∑' pq : ℕ × ℕ, c pq * (pq.1 : ℂ) * z 0 ^ (pq.1 - 1) * z 1 ^ pq.2
  set d1 : ℂ := ∑' pq : ℕ × ℕ, c pq * (pq.2 : ℂ) * z 0 ^ pq.1 * z 1 ^ (pq.2 - 1)
  let L : (Fin 2 → ℂ) →L[ℂ] ℂ :=
    d0 • ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2) +
    d1 • ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)
  refine ⟨L, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  set M : ℝ := ∑' pq : ℕ × ℕ, ‖c pq‖ * (4 * ((pq.1 + pq.2 + 1 : ℕ) : ℝ) ^ 2 * R ^ (pq.1 + pq.2))
  have hM : 0 ≤ M := tsum_nonneg fun _ => by positivity
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℂ)
    (lt_min zero_lt_one (div_pos hε (by linarith : 0 < M + 1)))] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ 1 := (lt_of_lt_of_le hh (min_le_left _ _)).le
  have hh_eps : ‖h‖ * M ≤ ε := by
    have hh2 : ‖h‖ ≤ ε / (M + 1) := (lt_of_lt_of_le hh (min_le_right _ _)).le
    calc ‖h‖ * M ≤ (ε / (M + 1)) * M := by gcongr
      _ = (ε * M) / (M + 1) := by ring
      _ ≤ ε := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hrem_sum : HasSum (fun pq : ℕ × ℕ =>
      c pq * ((z 0 + h 0) ^ pq.1 * (z 1 + h 1) ^ pq.2 - z 0 ^ pq.1 * z 1 ^ pq.2 -
        ((pq.1 : ℂ) * z 0 ^ (pq.1 - 1) * z 1 ^ pq.2 * h 0 +
         (pq.2 : ℂ) * z 0 ^ pq.1 * z 1 ^ (pq.2 - 1) * h 1)))
      (F (z + h) - F z - L h) := by
    have h1 := hF_ent.2 (z + h)
    have h2 := hF_ent.2 z
    have h3 := (hs_d0.hasSum.mul_right (h 0)).add (hs_d1.hasSum.mul_right (h 1))
    have h4 := (h1.sub h2).sub h3
    have hL : L h = d0 * h 0 + d1 * h 1 := by
      simp [L]
    rw [← hL] at h4
    exact h4.congr_fun fun pq => by simp only [Pi.add_apply]; ring
  have hrem_le : ∀ pq : ℕ × ℕ,
      ‖c pq * ((z 0 + h 0) ^ pq.1 * (z 1 + h 1) ^ pq.2 - z 0 ^ pq.1 * z 1 ^ pq.2 -
        ((pq.1 : ℂ) * z 0 ^ (pq.1 - 1) * z 1 ^ pq.2 * h 0 +
         (pq.2 : ℂ) * z 0 ^ pq.1 * z 1 ^ (pq.2 - 1) * h 1))‖ ≤
      (‖c pq‖ * (4 * ((pq.1 + pq.2 + 1 : ℕ) : ℝ) ^ 2 * R ^ (pq.1 + pq.2))) * ‖h‖ ^ 2 := by
    intro pq
    rw [norm_mul, mul_assoc (‖c pq‖)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (c pq))
    exact norm_bivar_sub_linear_le z h R (le_refl R) hh1 pq.1 pq.2
  have hs_rem : Summable (fun pq : ℕ × ℕ =>
      ‖c pq * ((z 0 + h 0) ^ pq.1 * (z 1 + h 1) ^ pq.2 - z 0 ^ pq.1 * z 1 ^ pq.2 -
        ((pq.1 : ℂ) * z 0 ^ (pq.1 - 1) * z 1 ^ pq.2 * h 0 +
         (pq.2 : ℂ) * z 0 ^ pq.1 * z 1 ^ (pq.2 - 1) * h 1))‖) :=
    (hdom.mul_right (‖h‖ ^ 2)).of_nonneg_of_le (fun _ => norm_nonneg _) hrem_le
  have hnorm_rem : ‖F (z + h) - F z - L h‖ ≤ M * ‖h‖ ^ 2 := by
    rw [← hrem_sum.tsum_eq]
    calc ‖∑' pq, _‖ ≤ ∑' pq, ‖_‖ := norm_tsum_le_tsum_norm hs_rem
      _ ≤ ∑' pq, (‖c pq‖ * (4 * ((pq.1 + pq.2 + 1 : ℕ) : ℝ) ^ 2 * R ^ (pq.1 + pq.2))) * ‖h‖ ^ 2 :=
        hs_rem.tsum_le_tsum hrem_le (hdom.mul_right (‖h‖ ^ 2))
      _ = M * ‖h‖ ^ 2 := tsum_mul_right
  calc ‖F (z + h) - F z - L h‖ ≤ M * ‖h‖ ^ 2 := hnorm_rem
    _ = (‖h‖ * M) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := by gcongr

/-! ### Section 3: Operations on EntireSeries, Expression Trees, and Polynomial Jets -/

private def cauchyMul {R : Type*} [Semiring R] (c₁ c₂ : ℕ × ℕ → R) (pq : ℕ × ℕ) : R :=
  ∑ p₁ ∈ Finset.range (pq.1 + 1), ∑ q₁ ∈ Finset.range (pq.2 + 1),
    c₁ (p₁, q₁) * c₂ (pq.1 - p₁, pq.2 - q₁)

private def cauchyPow {R : Type*} [Semiring R] (c : ℕ × ℕ → R) : ℕ → (ℕ × ℕ → R)
  | 0 => fun pq => if pq = (0, 0) then 1 else 0
  | j + 1 => cauchyMul (cauchyPow c j) c

private lemma cauchyPow_eq_zero_of_lt {R : Type*} [Semiring R] (c : ℕ × ℕ → R)
    (hc0 : c (0, 0) = 0) :
    ∀ (j : ℕ) (pq : ℕ × ℕ), pq.1 + pq.2 < j → cauchyPow c j pq = 0 := by
  intro j
  induction j with
  | zero => intro pq hpq; omega
  | succ j ih =>
    intro pq hpq
    simp only [cauchyPow, cauchyMul]
    refine Finset.sum_eq_zero fun p₁ hp₁ => Finset.sum_eq_zero fun q₁ hq₁ => ?_
    have hp₁' : p₁ ≤ pq.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp₁)
    have hq₁' : q₁ ≤ pq.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq₁)
    by_cases hzero : pq.1 - p₁ = 0 ∧ pq.2 - q₁ = 0
    · have hpair : (pq.1 - p₁, pq.2 - q₁) = (0, 0) := Prod.ext hzero.1 hzero.2
      rw [hpair, hc0, mul_zero]
    · have hlt : p₁ + q₁ < j := by omega
      rw [ih (p₁, q₁) hlt, zero_mul]

private def cauchyEquiv : (ℕ × ℕ) × (ℕ × ℕ) ≃ Σ pq : ℕ × ℕ, Fin (pq.1 + 1) × Fin (pq.2 + 1) where
  toFun x := ⟨(x.1.1 + x.2.1, x.1.2 + x.2.2), (⟨x.1.1, by omega⟩, ⟨x.1.2, by omega⟩)⟩
  invFun y := ((y.2.1.val, y.2.2.val), (y.1.1 - y.2.1.val, y.1.2 - y.2.2.val))
  left_inv x := by
    rcases x with ⟨⟨p₁, q₁⟩, ⟨p₂, q₂⟩⟩
    ext <;> simp
  right_inv y := by
    rcases y with ⟨⟨p, q⟩, ⟨⟨p₁, hp₁⟩, ⟨q₁, hq₁⟩⟩⟩
    dsimp only
    have hgen : ∀ (a b c d : ℕ) (ha : a = c) (hb : b = d)
        (p₁ : ℕ) (h1 : p₁ < a + 1) (h1' : p₁ < c + 1)
        (q₁ : ℕ) (h2 : q₁ < b + 1) (h2' : q₁ < d + 1),
        (⟨(a, b), (⟨p₁, h1⟩, ⟨q₁, h2⟩)⟩ : Σ pq : ℕ × ℕ, Fin (pq.1 + 1) × Fin (pq.2 + 1)) =
        ⟨(c, d), (⟨p₁, h1'⟩, ⟨q₁, h2'⟩)⟩ := by
      rintro a b _ _ rfl rfl p₁ _ _ q₁ _ _
      rfl
    exact hgen _ _ _ _ (by omega) (by omega) p₁ _ hp₁ q₁ _ hq₁

private lemma sum_fin_prod_eq_range {M : Type*} [AddCommMonoid M]
    (m n : ℕ) (f : ℕ → ℕ → M) :
    (∑ x : Fin m × Fin n, f x.1.val x.2.val) =
      ∑ p ∈ Finset.range m, ∑ q ∈ Finset.range n, f p q := by
  rw [Fintype.sum_prod_type]
  rw [Fin.sum_univ_eq_sum_range (fun p => ∑ y : Fin n, f p y.val)]
  refine Finset.sum_congr rfl fun p _ => Fin.sum_univ_eq_sum_range (fun q => f p q) n

private lemma summable_cauchyMul_norm {c₁ c₂ : ℕ × ℕ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (h₁ : Summable (fun pq : ℕ × ℕ => ‖c₁ pq‖ * R ^ (pq.1 + pq.2)))
    (h₂ : Summable (fun pq : ℕ × ℕ => ‖c₂ pq‖ * R ^ (pq.1 + pq.2))) :
    Summable (fun pq : ℕ × ℕ => ‖cauchyMul c₁ c₂ pq‖ * R ^ (pq.1 + pq.2)) ∧
      (∑' pq : ℕ × ℕ, ‖cauchyMul c₁ c₂ pq‖ * R ^ (pq.1 + pq.2)) ≤
        (∑' pq : ℕ × ℕ, ‖c₁ pq‖ * R ^ (pq.1 + pq.2)) *
          (∑' pq : ℕ × ℕ, ‖c₂ pq‖ * R ^ (pq.1 + pq.2)) := by
  have hprod : Summable (fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
      (‖c₁ x.1‖ * R ^ (x.1.1 + x.1.2)) * (‖c₂ x.2‖ * R ^ (x.2.1 + x.2.2))) :=
    h₁.mul_of_nonneg h₂ (fun _ => by positivity) (fun _ => by positivity)
  have hprod_eq : ∑' x : (ℕ × ℕ) × (ℕ × ℕ),
      (‖c₁ x.1‖ * R ^ (x.1.1 + x.1.2)) * (‖c₂ x.2‖ * R ^ (x.2.1 + x.2.2)) =
      (∑' pq, ‖c₁ pq‖ * R ^ (pq.1 + pq.2)) * (∑' pq, ‖c₂ pq‖ * R ^ (pq.1 + pq.2)) :=
    (h₁.hasSum.mul h₂.hasSum hprod).tsum_eq
  have hsig : HasSum (fun y : Σ pq : ℕ × ℕ, Fin (pq.1 + 1) × Fin (pq.2 + 1) =>
      (‖c₁ (cauchyEquiv.symm y).1‖ * R ^ ((cauchyEquiv.symm y).1.1 + (cauchyEquiv.symm y).1.2)) *
        (‖c₂ (cauchyEquiv.symm y).2‖ * R ^ ((cauchyEquiv.symm y).2.1 + (cauchyEquiv.symm y).2.2)))
      ((∑' pq, ‖c₁ pq‖ * R ^ (pq.1 + pq.2)) * (∑' pq, ‖c₂ pq‖ * R ^ (pq.1 + pq.2))) := by
    rw [← hprod_eq]
    exact cauchyEquiv.symm.hasSum_iff.mpr hprod.hasSum
  have hfib : HasSum (fun pq : ℕ × ℕ =>
      ∑ p₁ ∈ Finset.range (pq.1 + 1), ∑ q₁ ∈ Finset.range (pq.2 + 1),
        (‖c₁ (p₁, q₁)‖ * R ^ (p₁ + q₁)) * (‖c₂ (pq.1 - p₁, pq.2 - q₁)‖ * R ^ ((pq.1 - p₁) + (pq.2 - q₁))))
      ((∑' pq, ‖c₁ pq‖ * R ^ (pq.1 + pq.2)) * (∑' pq, ‖c₂ pq‖ * R ^ (pq.1 + pq.2))) := by
    have h0 := hsig.sigma fun pq => hasSum_fintype _
    refine h0.congr_fun fun pq => ?_
    dsimp only [cauchyEquiv, Equiv.coe_fn_symm_mk]
    exact (sum_fin_prod_eq_range (pq.1 + 1) (pq.2 + 1) fun p₁ q₁ =>
      (‖c₁ (p₁, q₁)‖ * R ^ (p₁ + q₁)) *
        (‖c₂ (pq.1 - p₁, pq.2 - q₁)‖ * R ^ ((pq.1 - p₁) + (pq.2 - q₁)))).symm
  have hle : ∀ pq : ℕ × ℕ,
      ‖cauchyMul c₁ c₂ pq‖ * R ^ (pq.1 + pq.2) ≤
        ∑ p₁ ∈ Finset.range (pq.1 + 1), ∑ q₁ ∈ Finset.range (pq.2 + 1),
          (‖c₁ (p₁, q₁)‖ * R ^ (p₁ + q₁)) *
            (‖c₂ (pq.1 - p₁, pq.2 - q₁)‖ * R ^ ((pq.1 - p₁) + (pq.2 - q₁))) := by
    intro pq
    calc ‖cauchyMul c₁ c₂ pq‖ * R ^ (pq.1 + pq.2)
        ≤ (∑ p₁ ∈ Finset.range (pq.1 + 1), ∑ q₁ ∈ Finset.range (pq.2 + 1),
            ‖c₁ (p₁, q₁) * c₂ (pq.1 - p₁, pq.2 - q₁)‖) * R ^ (pq.1 + pq.2) := by
          gcongr
          exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ = ∑ p₁ ∈ Finset.range (pq.1 + 1), ∑ q₁ ∈ Finset.range (pq.2 + 1),
            ‖c₁ (p₁, q₁) * c₂ (pq.1 - p₁, pq.2 - q₁)‖ * R ^ (pq.1 + pq.2) := by
          simp only [Finset.sum_mul]
      _ = ∑ p₁ ∈ Finset.range (pq.1 + 1), ∑ q₁ ∈ Finset.range (pq.2 + 1),
            (‖c₁ (p₁, q₁)‖ * R ^ (p₁ + q₁)) *
              (‖c₂ (pq.1 - p₁, pq.2 - q₁)‖ * R ^ ((pq.1 - p₁) + (pq.2 - q₁))) := by
          refine Finset.sum_congr rfl fun p₁ hp₁ => Finset.sum_congr rfl fun q₁ hq₁ => ?_
          have hp₁' : p₁ ≤ pq.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp₁)
          have hq₁' : q₁ ≤ pq.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq₁)
          have hexp : pq.1 + pq.2 = (p₁ + q₁) + ((pq.1 - p₁) + (pq.2 - q₁)) := by omega
          rw [norm_mul, hexp, pow_add]; ring
  have hs := hfib.summable.of_nonneg_of_le (fun _ => by positivity) hle
  refine ⟨hs, ?_⟩
  rw [← hfib.tsum_eq]
  exact hs.tsum_le_tsum hle hfib.summable

private lemma summable_of_ite_mul {α : Type*} [DecidableEq α] (a : α) (c : ℂ) (w : α → ℝ) :
    Summable (fun x : α => ‖(if x = a then c else 0)‖ * w x) := by
  refine ((hasSum_ite_eq a (‖c‖ * w a)).summable).congr fun x => ?_
  split_ifs with h
  · subst h; rfl
  · simp

private lemma EntireSeries.coord (i : Fin 2) :
    EntireSeries (fun z : Fin 2 → ℂ => z i)
      (fun pq => if pq = (if i = 0 then (1, 0) else (0, 1)) then 1 else 0) := by
  fin_cases i
  · refine ⟨fun R _ => by simpa using summable_of_ite_mul (1, 0) (1 : ℂ) (fun pq : ℕ × ℕ => R ^ (pq.1 + pq.2)), fun z => ?_⟩
    have : HasSum (fun pq : ℕ × ℕ => (if pq = (1, 0) then (1 : ℂ) else 0) * z 0 ^ pq.1 * z 1 ^ pq.2)
        ((1 : ℂ) * z 0 ^ 1 * z 1 ^ 0) := by
      refine (hasSum_ite_eq (1, 0) ((1 : ℂ) * z 0 ^ 1 * z 1 ^ 0)).congr_fun fun pq => ?_
      split_ifs with h
      · subst h; rfl
      · simp
    simpa using this
  · refine ⟨fun R _ => by simpa using summable_of_ite_mul (0, 1) (1 : ℂ) (fun pq : ℕ × ℕ => R ^ (pq.1 + pq.2)), fun z => ?_⟩
    have : HasSum (fun pq : ℕ × ℕ => (if pq = (0, 1) then (1 : ℂ) else 0) * z 0 ^ pq.1 * z 1 ^ pq.2)
        ((1 : ℂ) * z 0 ^ 0 * z 1 ^ 1) := by
      refine (hasSum_ite_eq (0, 1) ((1 : ℂ) * z 0 ^ 0 * z 1 ^ 1)).congr_fun fun pq => ?_
      split_ifs with h
      · subst h; rfl
      · simp
    simpa using this

private lemma EntireSeries.const (a : ℂ) :
    EntireSeries (fun _ : Fin 2 → ℂ => a) (fun pq => if pq = (0, 0) then a else 0) := by
  refine ⟨fun R _ => summable_of_ite_mul (0, 0) a (fun pq : ℕ × ℕ => R ^ (pq.1 + pq.2)), fun z => ?_⟩
  have : HasSum (fun pq : ℕ × ℕ => (if pq = (0, 0) then a else 0) * z 0 ^ pq.1 * z 1 ^ pq.2)
      (a * z 0 ^ 0 * z 1 ^ 0) := by
    refine (hasSum_ite_eq (0, 0) (a * z 0 ^ 0 * z 1 ^ 0)).congr_fun fun pq => ?_
    split_ifs with h
    · subst h; rfl
    · simp
  simpa using this

private lemma EntireSeries.add {f₁ f₂ c₁ c₂}
    (h₁ : EntireSeries f₁ c₁) (h₂ : EntireSeries f₂ c₂) :
    EntireSeries (fun z => f₁ z + f₂ z) (fun pq => c₁ pq + c₂ pq) := by
  refine ⟨fun R hR => ?_, fun z => ?_⟩
  · refine ((h₁.1 R hR).add (h₂.1 R hR)).of_nonneg_of_le (fun _ => by positivity) fun pq => ?_
    calc ‖c₁ pq + c₂ pq‖ * R ^ (pq.1 + pq.2)
        ≤ (‖c₁ pq‖ + ‖c₂ pq‖) * R ^ (pq.1 + pq.2) := by gcongr; exact norm_add_le _ _
      _ = ‖c₁ pq‖ * R ^ (pq.1 + pq.2) + ‖c₂ pq‖ * R ^ (pq.1 + pq.2) := add_mul _ _ _
  · exact ((h₁.2 z).add (h₂.2 z)).congr_fun fun pq => by ring

private lemma mul_bivar_term (a b z₀ z₁ : ℂ) {p p₁ q q₁ : ℕ} (hp : p₁ ≤ p) (hq : q₁ ≤ q) :
    a * z₀ ^ p₁ * z₁ ^ q₁ * (b * z₀ ^ (p - p₁) * z₁ ^ (q - q₁)) =
      a * b * z₀ ^ p * z₁ ^ q := by
  have hp' : p₁ + (p - p₁) = p := by omega
  have hq' : q₁ + (q - q₁) = q := by omega
  calc a * z₀ ^ p₁ * z₁ ^ q₁ * (b * z₀ ^ (p - p₁) * z₁ ^ (q - q₁))
      = a * b * (z₀ ^ p₁ * z₀ ^ (p - p₁)) * (z₁ ^ q₁ * z₁ ^ (q - q₁)) := by ring
    _ = a * b * z₀ ^ p * z₁ ^ q := by rw [← pow_add, ← pow_add, hp', hq']

private lemma cauchyMul_bivar_eq (c₁ c₂ : ℕ × ℕ → ℂ) (z : Fin 2 → ℂ) (pq : ℕ × ℕ) :
    (∑ b : Fin (pq.1 + 1) × Fin (pq.2 + 1),
      (c₁ (cauchyEquiv.symm ⟨pq, b⟩).1 * z 0 ^ (cauchyEquiv.symm ⟨pq, b⟩).1.1 *
          z 1 ^ (cauchyEquiv.symm ⟨pq, b⟩).1.2) *
        (c₂ (cauchyEquiv.symm ⟨pq, b⟩).2 * z 0 ^ (cauchyEquiv.symm ⟨pq, b⟩).2.1 *
          z 1 ^ (cauchyEquiv.symm ⟨pq, b⟩).2.2)) =
    cauchyMul c₁ c₂ pq * z 0 ^ pq.1 * z 1 ^ pq.2 := by
  dsimp only [cauchyEquiv, Equiv.coe_fn_symm_mk]
  rw [sum_fin_prod_eq_range (pq.1 + 1) (pq.2 + 1) fun p₁ q₁ =>
    c₁ (p₁, q₁) * z 0 ^ p₁ * z 1 ^ q₁ *
      (c₂ (pq.1 - p₁, pq.2 - q₁) * z 0 ^ (pq.1 - p₁) * z 1 ^ (pq.2 - q₁))]
  simp only [cauchyMul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p₁ hp₁ => Finset.sum_congr rfl fun q₁ hq₁ => ?_
  exact mul_bivar_term _ _ _ _
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp₁))
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq₁))

private lemma EntireSeries.mul {f₁ f₂ c₁ c₂}
    (h₁ : EntireSeries f₁ c₁) (h₂ : EntireSeries f₂ c₂) :
    EntireSeries (fun z => f₁ z * f₂ z) (cauchyMul c₁ c₂) := by
  refine ⟨fun R hR => (summable_cauchyMul_norm hR (h₁.1 R hR) (h₂.1 R hR)).1, fun z => ?_⟩
  have hs₁ : Summable (fun pq => ‖c₁ pq * z 0 ^ pq.1 * z 1 ^ pq.2‖) := summable_term_of_entire h₁ z
  have hs₂ : Summable (fun pq => ‖c₂ pq * z 0 ^ pq.1 * z 1 ^ pq.2‖) := summable_term_of_entire h₂ z
  have hprod_norm : Summable (fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
      ‖(c₁ x.1 * z 0 ^ x.1.1 * z 1 ^ x.1.2) * (c₂ x.2 * z 0 ^ x.2.1 * z 1 ^ x.2.2)‖) := by
    refine (hs₁.mul_of_nonneg hs₂ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr fun x => ?_
    rw [← norm_mul]
  have hprod_sum : Summable (fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
      (c₁ x.1 * z 0 ^ x.1.1 * z 1 ^ x.1.2) * (c₂ x.2 * z 0 ^ x.2.1 * z 1 ^ x.2.2)) :=
    hprod_norm.of_norm
  have hprod : HasSum (fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
      (c₁ x.1 * z 0 ^ x.1.1 * z 1 ^ x.1.2) * (c₂ x.2 * z 0 ^ x.2.1 * z 1 ^ x.2.2))
      (f₁ z * f₂ z) := by
    have htot := hprod_sum.hasSum
    have hsig_p := ((Equiv.sigmaEquivProd (ℕ × ℕ) (ℕ × ℕ)).hasSum_iff.mpr htot).sigma
      (fun p => (hprod_sum.comp_injective (i := fun q => (p, q)) (fun x y h => (Prod.mk.inj h).2)).hasSum)
    have hiter : HasSum (fun p : ℕ × ℕ =>
        ∑' q : ℕ × ℕ, (c₁ p * z 0 ^ p.1 * z 1 ^ p.2) * (c₂ q * z 0 ^ q.1 * z 1 ^ q.2))
        (f₁ z * f₂ z) := by
      refine ((h₁.2 z).mul_right (f₂ z)).congr_fun fun p => ?_
      exact ((h₂.2 z).mul_left (c₁ p * z 0 ^ p.1 * z 1 ^ p.2)).tsum_eq
    rw [hsig_p.unique hiter] at htot
    exact htot
  have hsig : HasSum (fun y : Σ pq : ℕ × ℕ, Fin (pq.1 + 1) × Fin (pq.2 + 1) =>
      (c₁ (cauchyEquiv.symm y).1 * z 0 ^ (cauchyEquiv.symm y).1.1 * z 1 ^ (cauchyEquiv.symm y).1.2) *
        (c₂ (cauchyEquiv.symm y).2 * z 0 ^ (cauchyEquiv.symm y).2.1 * z 1 ^ (cauchyEquiv.symm y).2.2))
      (f₁ z * f₂ z) :=
    cauchyEquiv.symm.hasSum_iff.mpr hprod
  have hfib : HasSum (fun pq : ℕ × ℕ =>
      ∑ b : Fin (pq.1 + 1) × Fin (pq.2 + 1),
        (c₁ (cauchyEquiv.symm ⟨pq, b⟩).1 * z 0 ^ (cauchyEquiv.symm ⟨pq, b⟩).1.1 *
            z 1 ^ (cauchyEquiv.symm ⟨pq, b⟩).1.2) *
          (c₂ (cauchyEquiv.symm ⟨pq, b⟩).2 * z 0 ^ (cauchyEquiv.symm ⟨pq, b⟩).2.1 *
            z 1 ^ (cauchyEquiv.symm ⟨pq, b⟩).2.2))
      (f₁ z * f₂ z) :=
    hsig.sigma fun pq => hasSum_fintype _
  exact hfib.congr_fun fun pq => (cauchyMul_bivar_eq c₁ c₂ z pq).symm

private lemma EntireSeries.pow {f c} (h : EntireSeries f c) (j : ℕ) :
    EntireSeries (fun z => f z ^ j) (cauchyPow c j) := by
  induction j with
  | zero => simpa [cauchyPow] using EntireSeries.const 1
  | succ j ih =>
    simpa [cauchyPow, pow_succ] using ih.mul h

private lemma tsum_cauchyPow_norm_le {c : ℕ × ℕ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hc : Summable (fun pq : ℕ × ℕ => ‖c pq‖ * R ^ (pq.1 + pq.2))) (j : ℕ) :
    Summable (fun pq : ℕ × ℕ => ‖cauchyPow c j pq‖ * R ^ (pq.1 + pq.2)) ∧
      (∑' pq : ℕ × ℕ, ‖cauchyPow c j pq‖ * R ^ (pq.1 + pq.2)) ≤
        (∑' pq : ℕ × ℕ, ‖c pq‖ * R ^ (pq.1 + pq.2)) ^ j := by
  induction j with
  | zero =>
    refine ⟨summable_of_ite_mul (0, 0) (1 : ℂ) (fun pq : ℕ × ℕ => R ^ (pq.1 + pq.2)), ?_⟩
    have hsum : HasSum (fun pq : ℕ × ℕ => ‖cauchyPow c 0 pq‖ * R ^ (pq.1 + pq.2)) 1 := by
      refine (hasSum_ite_eq (0, 0) (1 : ℝ)).congr_fun fun pq => ?_
      dsimp [cauchyPow]
      split_ifs with h
      · subst h; simp
      · simp
    rw [hsum.tsum_eq, pow_zero]
  | succ j ih =>
    have hstep := summable_cauchyMul_norm hR ih.1 hc
    refine ⟨hstep.1, ?_⟩
    calc ∑' pq, ‖cauchyPow c (j + 1) pq‖ * R ^ (pq.1 + pq.2)
        ≤ (∑' pq, ‖cauchyPow c j pq‖ * R ^ (pq.1 + pq.2)) *
            (∑' pq, ‖c pq‖ * R ^ (pq.1 + pq.2)) := hstep.2
      _ ≤ (∑' pq, ‖c pq‖ * R ^ (pq.1 + pq.2)) ^ j *
            (∑' pq, ‖c pq‖ * R ^ (pq.1 + pq.2)) :=
          mul_le_mul_of_nonneg_right ih.2 (tsum_nonneg fun _ => by positivity)
      _ = (∑' pq, ‖c pq‖ * R ^ (pq.1 + pq.2)) ^ (j + 1) := (pow_succ _ j).symm

private lemma EntireSeries.compose {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {f : (Fin 2 → ℂ) → ℂ} {c : ℕ × ℕ → ℂ} (hf : EntireSeries f c) :
    ∃ γ : ℕ → ℂ,
      let cTilde : ℕ × ℕ → ℂ := fun pq => if pq = (0, 0) then 0 else c pq
      EntireSeries (fun z => g (f z))
        (fun pq => ∑ j ∈ Finset.range (pq.1 + pq.2 + 1), γ j * cauchyPow cTilde j pq) := by
  let a : ℂ := c (0, 0)
  have hf0 : f 0 = a := by
    have h0 := hf.2 0
    have h1 : HasSum (fun pq : ℕ × ℕ => c pq * (0 : ℂ) ^ pq.1 * (0 : ℂ) ^ pq.2) a := by
      refine (hasSum_ite_eq (0, 0) a).congr_fun fun pq => ?_
      rcases pq with ⟨p, q⟩
      cases p <;> cases q <;> simp [a]
    exact h0.unique h1
  let cTilde : ℕ × ℕ → ℂ := fun pq => if pq = (0, 0) then 0 else c pq
  have hcTilde0 : cTilde (0, 0) = 0 := if_pos rfl
  have hcTilde_eq : cTilde = fun pq => c pq + (if pq = (0, 0) then -a else 0) := by
    funext pq
    dsimp [cTilde]
    split_ifs with h
    · subst h; simp [a]
    · simp
  have hfTilde_ent : EntireSeries (fun z => f z - a) cTilde := by
    rw [hcTilde_eq]
    simpa [sub_eq_add_neg] using hf.add (EntireSeries.const (-a))
  let p := cauchyPowerSeries g a (1 : NNReal)
  have hp : HasFPowerSeriesOnBall g p a ⊤ := hg.hasFPowerSeriesOnBall a zero_lt_one
  let γ : ℕ → ℂ := fun j => p j (fun _ => 1)
  have hγ_sum : ∀ M : ℝ, 0 ≤ M → Summable (fun j : ℕ => ‖γ j‖ * M ^ j) := by
    intro M hM
    let r : NNReal := ⟨M, hM⟩
    have hr_lt : (r : ENNReal) < p.radius := by
      rw [top_le_iff.mp hp.r_le]
      exact ENNReal.coe_lt_top
    have hs := p.summable_norm_mul_pow hr_lt
    refine hs.of_nonneg_of_le (fun _ => by positivity) fun j => ?_
    have hle : ‖γ j‖ ≤ ‖p j‖ := by
      have h0 := (p j).le_opNorm (fun _ : Fin j => (1 : ℂ))
      simpa only [γ, norm_one, Finset.prod_const_one, mul_one] using h0
    exact mul_le_mul_of_nonneg_right hle (pow_nonneg hM j)
  have hg_hasSum : ∀ w : ℂ, HasSum (fun j : ℕ => γ j * w ^ j) (g (a + w)) := by
    intro w
    have hw : w ∈ Metric.eball (0 : ℂ) ⊤ := by simp
    have hs := hp.hasSum hw
    refine hs.congr_fun fun j => ?_
    have hsmul : (fun _ : Fin j => w) = fun _ => w • (1 : ℂ) := by ext; simp
    rw [hsmul, (p j).map_smul_univ]
    simp [γ, mul_comm]
  refine ⟨γ, ?_⟩
  let cout : ℕ × ℕ → ℂ := fun pq =>
    ∑ j ∈ Finset.range (pq.1 + pq.2 + 1), γ j * cauchyPow cTilde j pq
  have hcout_eq : ∀ pq : ℕ × ℕ, HasSum (fun j : ℕ => γ j * cauchyPow cTilde j pq) (cout pq) := by
    intro pq
    refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
    have hlt : pq.1 + pq.2 < j := by
      rw [Finset.mem_range] at hj
      omega
    rw [cauchyPow_eq_zero_of_lt cTilde hcTilde0 j pq hlt, mul_zero]
  have hdouble : ∀ R : ℝ, 0 ≤ R →
      Summable (fun x : ℕ × (ℕ × ℕ) => ‖γ x.1 * cauchyPow cTilde x.1 x.2‖ * R ^ (x.2.1 + x.2.2)) := by
    intro R hR
    set M : ℝ := ∑' pq : ℕ × ℕ, ‖cTilde pq‖ * R ^ (pq.1 + pq.2)
    have hM : 0 ≤ M := tsum_nonneg fun _ => by positivity
    refine (Equiv.sigmaEquivProd ℕ (ℕ × ℕ)).summable_iff.mp ?_
    refine (summable_sigma_of_nonneg (f := fun x : Σ j : ℕ, ℕ × ℕ =>
        ‖γ x.1 * cauchyPow cTilde x.1 x.2‖ * R ^ (x.2.1 + x.2.2))
        (fun _ => by positivity)).mpr ?_
    constructor
    · intro j
      have hj := (tsum_cauchyPow_norm_le hR (hfTilde_ent.1 R hR) j).1
      refine (hj.mul_left ‖γ j‖).congr fun pq => ?_
      rw [norm_mul, mul_assoc]
    · refine (hγ_sum M hM).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity) fun j => ?_
      have hj := tsum_cauchyPow_norm_le hR (hfTilde_ent.1 R hR) j
      have heq : (∑' pq : ℕ × ℕ, ‖γ j * cauchyPow cTilde j pq‖ * R ^ (pq.1 + pq.2)) =
          ‖γ j‖ * ∑' pq : ℕ × ℕ, ‖cauchyPow cTilde j pq‖ * R ^ (pq.1 + pq.2) := by
        rw [← tsum_mul_left]
        congr 1; ext pq; rw [norm_mul, mul_assoc]
      rw [heq]
      exact mul_le_mul_of_nonneg_left hj.2 (norm_nonneg _)
  refine ⟨fun R hR => ?_, fun z => ?_⟩
  · have hswap : Summable (fun x : (ℕ × ℕ) × ℕ =>
        ‖γ x.2 * cauchyPow cTilde x.2 x.1‖ * R ^ (x.1.1 + x.1.2)) :=
      (Equiv.prodComm ℕ (ℕ × ℕ)).summable_iff.mp (hdouble R hR)
    have hsig : HasSum (fun x : Σ pq : ℕ × ℕ, ℕ =>
        ‖γ x.2 * cauchyPow cTilde x.2 x.1‖ * R ^ (x.1.1 + x.1.2))
        (∑' x : (ℕ × ℕ) × ℕ, ‖γ x.2 * cauchyPow cTilde x.2 x.1‖ * R ^ (x.1.1 + x.1.2)) :=
      (Equiv.sigmaEquivProd (ℕ × ℕ) ℕ).hasSum_iff.mpr hswap.hasSum
    have houter : Summable (fun pq : ℕ × ℕ =>
        ∑' j : ℕ, ‖γ j * cauchyPow cTilde j pq‖ * R ^ (pq.1 + pq.2)) :=
      (hsig.sigma fun pq =>
        (hswap.comp_injective (i := fun j => (pq, j)) (fun x y h => (Prod.mk.inj h).2)).hasSum).summable
    refine houter.of_nonneg_of_le (fun _ => by positivity) fun pq => ?_
    have hfin_le : ‖cout pq‖ * R ^ (pq.1 + pq.2) ≤
        ∑ j ∈ Finset.range (pq.1 + pq.2 + 1), ‖γ j * cauchyPow cTilde j pq‖ * R ^ (pq.1 + pq.2) := by
      rw [← Finset.sum_mul]
      gcongr
      exact norm_sum_le _ _
    have hsj : Summable (fun j : ℕ => ‖γ j * cauchyPow cTilde j pq‖ * R ^ (pq.1 + pq.2)) :=
      hswap.comp_injective (i := fun j => (pq, j)) (fun x y h => (Prod.mk.inj h).2)
    exact le_trans hfin_le (hsj.sum_le_tsum (Finset.range (pq.1 + pq.2 + 1)) fun _ _ => by positivity)
  · let R : ℝ := max ‖z 0‖ ‖z 1‖
    have hR : 0 ≤ R := le_trans (norm_nonneg _) (le_max_left _ _)
    have hterm_sum : Summable (fun x : ℕ × (ℕ × ℕ) =>
        γ x.1 * cauchyPow cTilde x.1 x.2 * z 0 ^ x.2.1 * z 1 ^ x.2.2) := by
      apply Summable.of_norm
      refine (hdouble R hR).of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
      rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_add, mul_assoc]
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    have h1 : HasSum (fun j : ℕ => ∑' pq : ℕ × ℕ, γ j * cauchyPow cTilde j pq * z 0 ^ pq.1 * z 1 ^ pq.2)
        (g (f z)) := by
      have hg0 := hg_hasSum (f z - a)
      rw [add_sub_cancel] at hg0
      refine hg0.congr_fun fun j => ?_
      have hj := ((hfTilde_ent.pow j).2 z).mul_left (γ j)
      rw [← hj.tsum_eq]
      congr 1; ext pq; ring
    have hsig1 : HasSum (fun x : ℕ × (ℕ × ℕ) =>
        γ x.1 * cauchyPow cTilde x.1 x.2 * z 0 ^ x.2.1 * z 1 ^ x.2.2) (g (f z)) := by
      have htot := hterm_sum.hasSum
      have hsig_eq := ((Equiv.sigmaEquivProd ℕ (ℕ × ℕ)).hasSum_iff.mpr htot).sigma
        (fun j => (hterm_sum.comp_injective (i := fun pq => (j, pq)) (fun x y h => (Prod.mk.inj h).2)).hasSum)
      rw [hsig_eq.unique h1] at htot
      exact htot
    have hswap : HasSum (fun x : (ℕ × ℕ) × ℕ =>
        γ x.2 * cauchyPow cTilde x.2 x.1 * z 0 ^ x.1.1 * z 1 ^ x.1.2) (g (f z)) :=
      (Equiv.prodComm ℕ (ℕ × ℕ)).hasSum_iff.mp hsig1
    have h2 := ((Equiv.sigmaEquivProd (ℕ × ℕ) ℕ).hasSum_iff.mpr hswap).sigma
      (fun pq => (hswap.summable.comp_injective (i := fun j => (pq, j)) (fun x y h => (Prod.mk.inj h).2)).hasSum)
    refine h2.congr_fun fun pq => ?_
    have hmul := ((hcout_eq pq).mul_right (z 0 ^ pq.1)).mul_right (z 1 ^ pq.2)
    exact hmul.tsum_eq.symm

private lemma intervalIntegral_cpow_nat (n : ℕ) :
    ∫ t in (0 : ℝ)..1, (t : ℂ) ^ n = (1 : ℂ) / ((n + 1 : ℕ) : ℂ) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => (x : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) ((t : ℂ) ^ n) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h2 := h1.pow (n + 1)
    have h3 := h2.div_const ((n + 1 : ℕ) : ℂ)
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    refine h3.congr_deriv ?_
    rw [Nat.add_sub_cancel, mul_one]
    exact mul_div_cancel_left₀ _ hne
  have hint : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ n) MeasureTheory.volume 0 1 :=
    (Continuous.pow Complex.continuous_ofReal n).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

private noncomputable def integCoeff (i : Fin 2) (c : ℕ × ℕ → ℂ) (pq : ℕ × ℕ) : ℂ :=
  if i = 0 then
    if pq.1 = 0 then 0 else c (pq.1 - 1, pq.2) / (pq.1 : ℂ)
  else
    if pq.2 = 0 then 0 else c (pq.1, pq.2 - 1) / (pq.2 : ℂ)

private lemma EntireSeries.integrate (i : Fin 2) {f : (Fin 2 → ℂ) → ℂ} {c : ℕ × ℕ → ℂ}
    (hf : EntireSeries f c) :
    EntireSeries (coordinatePrimitive i f) (integCoeff i c) := by
  fin_cases i
  · have hmap : Function.Injective (fun pq : ℕ × ℕ => (pq.1 + 1, pq.2)) := by
      rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h
      simp only [Prod.mk.injEq, add_left_inj] at h
      exact Prod.ext h.1 h.2
    refine ⟨fun R hR => ?_, fun z => ?_⟩
    · have hs : Summable (fun pq : ℕ × ℕ => (‖c pq‖ * R ^ (pq.1 + pq.2)) * R) :=
        (hf.1 R hR).mul_right R
      have hcomp : Summable (fun pq : ℕ × ℕ => ‖c pq / ((pq.1 + 1 : ℕ) : ℂ)‖ * R ^ (pq.1 + 1 + pq.2)) := by
        refine hs.of_nonneg_of_le (fun _ => by positivity) fun pq => ?_
        rw [norm_div, Complex.norm_natCast]
        have h1 : (1 : ℝ) ≤ ((pq.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos pq.1
        have hdiv : ‖c pq‖ / ((pq.1 + 1 : ℕ) : ℝ) ≤ ‖c pq‖ := div_le_self (norm_nonneg _) h1
        have hexp : pq.1 + 1 + pq.2 = (pq.1 + pq.2) + 1 := by omega
        rw [hexp, pow_succ]
        calc ‖c pq‖ / ((pq.1 + 1 : ℕ) : ℝ) * (R ^ (pq.1 + pq.2) * R)
            ≤ ‖c pq‖ * (R ^ (pq.1 + pq.2) * R) := by gcongr
          _ = (‖c pq‖ * R ^ (pq.1 + pq.2)) * R := by ring
      refine (hmap.summable_iff (f := fun pq : ℕ × ℕ => ‖integCoeff 0 c pq‖ * R ^ (pq.1 + pq.2)) ?_).mp ?_
      · rintro ⟨p, q⟩ hpq
        cases p with
        | zero => simp [integCoeff]
        | succ p => exact absurd ⟨(p, q), rfl⟩ hpq
      · refine hcomp.congr fun pq => ?_
        simp [integCoeff]
    · let R : ℝ := max 1 (max ‖z 0‖ ‖z 1‖)
      have hR1 : 1 ≤ R := le_max_left _ _
      have hR0 : 0 ≤ R := le_trans zero_le_one hR1
      have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
        (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume)
        (F := fun (pq : ℕ × ℕ) (t : ℝ) => c pq * ((t : ℂ) * z 0) ^ pq.1 * z 1 ^ pq.2)
        (f := fun t : ℝ => f (Function.update z 0 ((t : ℂ) * z 0)))
        (bound := fun (pq : ℕ × ℕ) (_ : ℝ) => ‖c pq‖ * R ^ (pq.1 + pq.2))
        (fun pq => ((Continuous.mul (continuous_const)
          ((Complex.continuous_ofReal.mul continuous_const).pow pq.1)).mul continuous_const).aestronglyMeasurable)
        (fun pq => Filter.Eventually.of_forall fun t ht => by
          rw [Set.uIoc_of_le zero_le_one] at ht
          have ht1 : ‖(t : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
          rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_pow, pow_add, mul_assoc]
          have hz0 : ‖(t : ℂ)‖ * ‖z 0‖ ≤ R :=
            le_trans (mul_le_of_le_one_left (norm_nonneg _) ht1)
              (le_trans (le_max_left _ _) (le_max_right _ _))
          have hz1 : ‖z 1‖ ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
          gcongr)
        (Filter.Eventually.of_forall fun _ _ => hf.1 R hR0)
        (intervalIntegrable_const)
        (Filter.Eventually.of_forall fun t _ => by
          have := hf.2 (Function.update z 0 ((t : ℂ) * z 0))
          simpa [Function.update] using this)
      have hmul := hdom.mul_left (z 0)
      have hcalc : HasSum (fun pq : ℕ × ℕ =>
          c pq / ((pq.1 + 1 : ℕ) : ℂ) * z 0 ^ (pq.1 + 1) * z 1 ^ pq.2)
          (coordinatePrimitive 0 f z) := by
        refine hmul.congr_fun fun pq => ?_
        have hpull : (∫ t in (0 : ℝ)..1, c pq * ((t : ℂ) * z 0) ^ pq.1 * z 1 ^ pq.2) =
            (c pq * z 0 ^ pq.1 * z 1 ^ pq.2) * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ pq.1 := by
          rw [← intervalIntegral.integral_const_mul]
          congr 1; ext t; rw [mul_pow]; ring
        rw [hpull, intervalIntegral_cpow_nat]
        rw [pow_succ]; ring
      refine (hmap.hasSum_iff (f := fun pq : ℕ × ℕ =>
          integCoeff 0 c pq * z 0 ^ pq.1 * z 1 ^ pq.2) ?_).mp ?_
      · rintro ⟨p, q⟩ hpq
        cases p with
        | zero => simp [integCoeff]
        | succ p => exact absurd ⟨(p, q), rfl⟩ hpq
      · refine hcalc.congr_fun fun pq => ?_
        simp [integCoeff]
  · -- Symmetric case i = 1
    have hmap : Function.Injective (fun pq : ℕ × ℕ => (pq.1, pq.2 + 1)) := by
      rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h
      simp only [Prod.mk.injEq, add_left_inj] at h
      exact Prod.ext h.1 h.2
    refine ⟨fun R hR => ?_, fun z => ?_⟩
    · have hs : Summable (fun pq : ℕ × ℕ => (‖c pq‖ * R ^ (pq.1 + pq.2)) * R) :=
        (hf.1 R hR).mul_right R
      have hcomp : Summable (fun pq : ℕ × ℕ => ‖c pq / ((pq.2 + 1 : ℕ) : ℂ)‖ * R ^ (pq.1 + (pq.2 + 1))) := by
        refine hs.of_nonneg_of_le (fun _ => by positivity) fun pq => ?_
        rw [norm_div, Complex.norm_natCast]
        have h1 : (1 : ℝ) ≤ ((pq.2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos pq.2
        have hdiv : ‖c pq‖ / ((pq.2 + 1 : ℕ) : ℝ) ≤ ‖c pq‖ := div_le_self (norm_nonneg _) h1
        have hexp : pq.1 + (pq.2 + 1) = (pq.1 + pq.2) + 1 := by omega
        rw [hexp, pow_succ]
        calc ‖c pq‖ / ((pq.2 + 1 : ℕ) : ℝ) * (R ^ (pq.1 + pq.2) * R)
            ≤ ‖c pq‖ * (R ^ (pq.1 + pq.2) * R) := by gcongr
          _ = (‖c pq‖ * R ^ (pq.1 + pq.2)) * R := by ring
      refine (hmap.summable_iff (f := fun pq : ℕ × ℕ => ‖integCoeff 1 c pq‖ * R ^ (pq.1 + pq.2)) ?_).mp ?_
      · rintro ⟨p, q⟩ hpq
        cases q with
        | zero => simp [integCoeff]
        | succ q => exact absurd ⟨(p, q), rfl⟩ hpq
      · refine hcomp.congr fun pq => ?_
        simp [integCoeff]
    · let R : ℝ := max 1 (max ‖z 0‖ ‖z 1‖)
      have hR1 : 1 ≤ R := le_max_left _ _
      have hR0 : 0 ≤ R := le_trans zero_le_one hR1
      have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
        (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume)
        (F := fun (pq : ℕ × ℕ) (t : ℝ) => c pq * z 0 ^ pq.1 * ((t : ℂ) * z 1) ^ pq.2)
        (f := fun t : ℝ => f (Function.update z 1 ((t : ℂ) * z 1)))
        (bound := fun (pq : ℕ × ℕ) (_ : ℝ) => ‖c pq‖ * R ^ (pq.1 + pq.2))
        (fun pq => (continuous_const.mul
          ((Complex.continuous_ofReal.mul continuous_const).pow pq.2)).aestronglyMeasurable)
        (fun pq => Filter.Eventually.of_forall fun t ht => by
          rw [Set.uIoc_of_le zero_le_one] at ht
          have ht1 : ‖(t : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
          rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_mul, pow_add, mul_assoc]
          have hz0 : ‖z 0‖ ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
          have hz1 : ‖(t : ℂ)‖ * ‖z 1‖ ≤ R :=
            le_trans (mul_le_of_le_one_left (norm_nonneg _) ht1)
              (le_trans (le_max_right _ _) (le_max_right _ _))
          gcongr)
        (Filter.Eventually.of_forall fun _ _ => hf.1 R hR0)
        (intervalIntegrable_const)
        (Filter.Eventually.of_forall fun t _ => by
          have := hf.2 (Function.update z 1 ((t : ℂ) * z 1))
          simpa [Function.update] using this)
      have hmul := hdom.mul_left (z 1)
      have hcalc : HasSum (fun pq : ℕ × ℕ =>
          c pq / ((pq.2 + 1 : ℕ) : ℂ) * z 0 ^ pq.1 * z 1 ^ (pq.2 + 1))
          (coordinatePrimitive 1 f z) := by
        refine hmul.congr_fun fun pq => ?_
        have hpull : (∫ t in (0 : ℝ)..1, c pq * z 0 ^ pq.1 * ((t : ℂ) * z 1) ^ pq.2) =
            (c pq * z 0 ^ pq.1 * z 1 ^ pq.2) * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ pq.2 := by
          rw [← intervalIntegral.integral_const_mul]
          congr 1; ext t; rw [mul_pow]; ring
        rw [hpull, intervalIntegral_cpow_nat]
        rw [pow_succ]; ring
      refine (hmap.hasSum_iff (f := fun pq : ℕ × ℕ =>
          integCoeff 1 c pq * z 0 ^ pq.1 * z 1 ^ pq.2) ?_).mp ?_
      · rintro ⟨p, q⟩ hpq
        cases q with
        | zero => simp [integCoeff]
        | succ q => exact absurd ⟨(p, q), rfl⟩ hpq
      · refine hcalc.congr_fun fun pq => ?_
        simp [integCoeff]

/-! ### Section 4: Expression Trees and Polynomial Jets -/

private inductive Tree : Type
  | coord (i : Fin 2)
  | const
  | add (t₁ t₂ : Tree)
  | mul (t₁ t₂ : Tree)
  | comp (t : Tree)
  | integ (i : Fin 2) (t : Tree)

private instance : Nonempty Tree := ⟨.const⟩

private def Tree.encode : Tree → ℕ
  | .coord i => Nat.pair 0 i.val
  | .const => Nat.pair 1 0
  | .add t₁ t₂ => Nat.pair 2 (Nat.pair t₁.encode t₂.encode)
  | .mul t₁ t₂ => Nat.pair 3 (Nat.pair t₁.encode t₂.encode)
  | .comp t => Nat.pair 4 t.encode
  | .integ i t => Nat.pair 5 (Nat.pair i.val t.encode)

private lemma Tree.encode_injective : Function.Injective Tree.encode := by
  intro t₁
  induction t₁ with
  | coord i₁ =>
    intro t₂ h
    cases t₂ <;> simp only [Tree.encode, Nat.pair_eq_pair] at h <;> try omega
    congr 1; exact Fin.ext h.2
  | const =>
    intro t₂ h
    cases t₂ <;> simp only [Tree.encode, Nat.pair_eq_pair] at h <;> try omega
    rfl
  | add a₁ b₁ iha ihb =>
    intro t₂ h
    cases t₂ <;> simp only [Tree.encode, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg₂ Tree.add (iha h.2.1) (ihb h.2.2)
  | mul a₁ b₁ iha ihb =>
    intro t₂ h
    cases t₂ <;> simp only [Tree.encode, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg₂ Tree.mul (iha h.2.1) (ihb h.2.2)
  | comp a₁ iha =>
    intro t₂ h
    cases t₂ <;> simp only [Tree.encode, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg Tree.comp (iha h.2)
  | integ i₁ a₁ iha =>
    intro t₂ h
    cases t₂ <;> simp only [Tree.encode, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg₂ Tree.integ (Fin.ext h.2.1) (iha h.2.2)

private def constCount : Tree → ℕ
  | .coord _ => 0
  | .const => 1
  | .add t₁ t₂ => constCount t₁ + constCount t₂
  | .mul t₁ t₂ => constCount t₁ + constCount t₂
  | .comp t => constCount t
  | .integ _ t => constCount t

private def compCount : Tree → ℕ
  | .coord _ => 0
  | .const => 0
  | .add t₁ t₂ => compCount t₁ + compCount t₂
  | .mul t₁ t₂ => compCount t₁ + compCount t₂
  | .comp t => 1 + compCount t
  | .integ _ t => compCount t

private def numParams (D : ℕ) : Tree → ℕ
  | .coord _ => 0
  | .const => 1
  | .add t₁ t₂ => numParams D t₁ + numParams D t₂
  | .mul t₁ t₂ => numParams D t₁ + numParams D t₂
  | .comp t => (D + 1) + numParams D t
  | .integ _ t => numParams D t

private lemma numParams_eq (D : ℕ) (t : Tree) :
    numParams D t = constCount t + compCount t * (D + 1) := by
  induction t with
  | coord _ => simp [numParams, constCount, compCount]
  | const => simp [numParams, constCount, compCount]
  | add t₁ t₂ ih₁ ih₂ => simp only [numParams, constCount, compCount, ih₁, ih₂]; ring
  | mul t₁ t₂ ih₁ ih₂ => simp only [numParams, constCount, compCount, ih₁, ih₂]; ring
  | comp t ih => simp only [numParams, constCount, compCount, ih]; ring
  | integ _ t ih => simp only [numParams, constCount, compCount, ih]

private noncomputable def polyJet (D : ℕ) :
    (t : Tree) → ℕ × ℕ → MvPolynomial (Fin (numParams D t)) ℂ
  | .coord i, pq => if pq = (if i = 0 then (1, 0) else (0, 1)) then 1 else 0
  | .const, pq => if pq = (0, 0) then MvPolynomial.X ⟨0, by simp [numParams]⟩ else 0
  | .add t₁ t₂, pq =>
      MvPolynomial.rename (Fin.castAdd (numParams D t₂)) (polyJet D t₁ pq) +
        MvPolynomial.rename (Fin.natAdd (numParams D t₁)) (polyJet D t₂ pq)
  | .mul t₁ t₂, pq =>
      cauchyMul
        (fun a => MvPolynomial.rename (Fin.castAdd (numParams D t₂)) (polyJet D t₁ a))
        (fun a => MvPolynomial.rename (Fin.natAdd (numParams D t₁)) (polyJet D t₂ a))
        pq
  | .comp t, pq =>
      let fTilde : ℕ × ℕ → MvPolynomial (Fin ((D + 1) + numParams D t)) ℂ :=
        fun a => if a = (0, 0) then 0 else MvPolynomial.rename (Fin.natAdd (D + 1)) (polyJet D t a)
      ∑ j : Fin (D + 1),
        MvPolynomial.X (Fin.castAdd (numParams D t) j) * cauchyPow fTilde j.val pq
  | .integ i t, pq =>
      if i = 0 then
        if pq.1 = 0 then 0 else MvPolynomial.C (1 / (pq.1 : ℂ)) * polyJet D t (pq.1 - 1, pq.2)
      else
        if pq.2 = 0 then 0 else MvPolynomial.C (1 / (pq.2 : ℂ)) * polyJet D t (pq.1, pq.2 - 1)

private lemma cauchyMul_congr {R : Type*} [Semiring R] {a₁ a₂ b₁ b₂ : ℕ × ℕ → R} {pq : ℕ × ℕ}
    (ha : ∀ x : ℕ × ℕ, x.1 ≤ pq.1 → x.2 ≤ pq.2 → a₁ x = a₂ x)
    (hb : ∀ x : ℕ × ℕ, x.1 ≤ pq.1 → x.2 ≤ pq.2 → b₁ x = b₂ x) :
    cauchyMul a₁ b₁ pq = cauchyMul a₂ b₂ pq := by
  dsimp [cauchyMul]
  refine Finset.sum_congr rfl fun p₁ hp₁ => Finset.sum_congr rfl fun q₁ hq₁ => ?_
  have hp₁' : p₁ ≤ pq.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp₁)
  have hq₁' : q₁ ≤ pq.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq₁)
  rw [ha (p₁, q₁) hp₁' hq₁', hb (pq.1 - p₁, pq.2 - q₁) (Nat.sub_le _ _) (Nat.sub_le _ _)]

private lemma cauchyPow_congr {R : Type*} [Semiring R] {a₁ a₂ : ℕ × ℕ → R} {D : ℕ}
    (ha : ∀ x : ℕ × ℕ, x.1 + x.2 ≤ D → a₁ x = a₂ x) :
    ∀ (j : ℕ) (pq : ℕ × ℕ), pq.1 + pq.2 ≤ D → cauchyPow a₁ j pq = cauchyPow a₂ j pq := by
  intro j
  induction j with
  | zero => intro pq _; rfl
  | succ j ih =>
    intro pq hpq
    exact cauchyMul_congr
      (fun x hx1 hx2 => ih x (by omega))
      (fun x hx1 hx2 => ha x (by omega))

private lemma map_cauchyMul {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (a b : ℕ × ℕ → R) (pq : ℕ × ℕ) :
    φ (cauchyMul a b pq) = cauchyMul (fun x => φ (a x)) (fun x => φ (b x)) pq := by
  simp [cauchyMul, map_sum, map_mul]

private lemma map_cauchyPow {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (a : ℕ × ℕ → R) (j : ℕ) (pq : ℕ × ℕ) :
    φ (cauchyPow a j pq) = cauchyPow (fun x => φ (a x)) j pq := by
  induction j generalizing pq with
  | zero =>
    dsimp [cauchyPow]
    split_ifs <;> simp
  | succ j ih =>
    dsimp [cauchyPow]
    rw [map_cauchyMul]
    exact cauchyMul_congr (fun x _ _ => ih x) (fun _ _ _ => rfl)

private lemma reachable_has_jet {f : (Fin 2 → ℂ) → ℂ} (hf : Reachable 2 f) :
    ∃ (c : ℕ × ℕ → ℂ) (t : Tree),
      EntireSeries f c ∧
      ∀ D : ℕ, ∃ x : Fin (numParams D t) → ℂ,
        ∀ pq : ℕ × ℕ, pq.1 + pq.2 ≤ D → c pq = MvPolynomial.eval x (polyJet D t pq) := by
  induction hf with
  | coordinate i =>
    refine ⟨_, .coord i, EntireSeries.coord i, fun D => ⟨Fin.elim0, fun pq _ => ?_⟩⟩
    dsimp [polyJet]
    split_ifs <;> simp
  | constant a =>
    refine ⟨_, .const, EntireSeries.const a, fun D => ⟨fun _ => a, fun pq _ => ?_⟩⟩
    dsimp [polyJet]
    split_ifs <;> simp
  | add _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨c₁, t₁, he₁, hj₁⟩
    rcases ih₂ with ⟨c₂, t₂, he₂, hj₂⟩
    refine ⟨fun pq => c₁ pq + c₂ pq, .add t₁ t₂, he₁.add he₂, fun D => ?_⟩
    rcases hj₁ D with ⟨x₁, hx₁⟩
    rcases hj₂ D with ⟨x₂, hx₂⟩
    refine ⟨Fin.append x₁ x₂, fun pq hpq => ?_⟩
    change c₁ pq + c₂ pq = MvPolynomial.eval (Fin.append x₁ x₂)
      (MvPolynomial.rename (Fin.castAdd (numParams D t₂)) (polyJet D t₁ pq) +
        MvPolynomial.rename (Fin.natAdd (numParams D t₁)) (polyJet D t₂ pq))
    simp only [map_add, MvPolynomial.eval_rename, Function.comp_def,
      Fin.append_left, Fin.append_right]
    rw [hx₁ pq hpq, hx₂ pq hpq]
  | mul _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨c₁, t₁, he₁, hj₁⟩
    rcases ih₂ with ⟨c₂, t₂, he₂, hj₂⟩
    refine ⟨cauchyMul c₁ c₂, .mul t₁ t₂, he₁.mul he₂, fun D => ?_⟩
    rcases hj₁ D with ⟨x₁, hx₁⟩
    rcases hj₂ D with ⟨x₂, hx₂⟩
    refine ⟨Fin.append x₁ x₂, fun pq hpq => ?_⟩
    change cauchyMul c₁ c₂ pq = MvPolynomial.eval (Fin.append x₁ x₂)
      (cauchyMul
        (fun a => MvPolynomial.rename (Fin.castAdd (numParams D t₂)) (polyJet D t₁ a))
        (fun a => MvPolynomial.rename (Fin.natAdd (numParams D t₁)) (polyJet D t₂ a))
        pq)
    rw [map_cauchyMul]
    exact cauchyMul_congr
      (fun a ha1 ha2 => by
        simp only [MvPolynomial.eval_rename, Function.comp_def, Fin.append_left]
        exact hx₁ a (by omega))
      (fun a ha1 ha2 => by
        simp only [MvPolynomial.eval_rename, Function.comp_def, Fin.append_right]
        exact hx₂ a (by omega))
  | compose g hg _ ih =>
    rcases ih with ⟨c, t, he, hj⟩
    rcases EntireSeries.compose hg he with ⟨γ, hcomp⟩
    let cTilde : ℕ × ℕ → ℂ := fun pq => if pq = (0, 0) then 0 else c pq
    have hcTilde0 : cTilde (0, 0) = 0 := if_pos rfl
    refine ⟨fun pq => ∑ j ∈ Finset.range (pq.1 + pq.2 + 1), γ j * cauchyPow cTilde j pq,
      .comp t, hcomp, fun D => ?_⟩
    rcases hj D with ⟨x, hx⟩
    let xγ : Fin (D + 1) → ℂ := fun j => γ j.val
    refine ⟨Fin.append xγ x, fun pq hpq => ?_⟩
    let fTilde : ℕ × ℕ → MvPolynomial (Fin ((D + 1) + numParams D t)) ℂ :=
      fun a => if a = (0, 0) then 0 else MvPolynomial.rename (Fin.natAdd (D + 1)) (polyJet D t a)
    change ∑ j ∈ Finset.range (pq.1 + pq.2 + 1), γ j * cauchyPow cTilde j pq =
      MvPolynomial.eval (Fin.append xγ x)
        (∑ j : Fin (D + 1), MvPolynomial.X (Fin.castAdd (numParams D t) j) * cauchyPow fTilde j.val pq)
    rw [map_sum]
    have hsum_ext : ∑ j ∈ Finset.range (pq.1 + pq.2 + 1), γ j * cauchyPow cTilde j pq =
        ∑ j ∈ Finset.range (D + 1), γ j * cauchyPow cTilde j pq := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj_not => ?_
      rw [Finset.mem_range] at hj_not
      rw [cauchyPow_eq_zero_of_lt cTilde hcTilde0 j pq (by omega), mul_zero]
    rw [hsum_ext, ← Fin.sum_univ_eq_sum_range (fun j => γ j * cauchyPow cTilde j pq) (D + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, MvPolynomial.eval_X, Fin.append_left]
    dsimp only [xγ]
    congr 1
    rw [map_cauchyPow]
    refine cauchyPow_congr (D := D) (fun a ha => ?_) j.val pq hpq
    dsimp only [cTilde, fTilde]
    split_ifs with h0
    · simp
    · simp only [MvPolynomial.eval_rename, Function.comp_def, Fin.append_right]
      exact hx a ha
  | integrate i _ ih =>
    rcases ih with ⟨c, t, he, hj⟩
    refine ⟨integCoeff i c, .integ i t, EntireSeries.integrate i he, fun D => ?_⟩
    rcases hj D with ⟨x, hx⟩
    refine ⟨x, fun pq hpq => ?_⟩
    change integCoeff i c pq = MvPolynomial.eval x
      (if i = 0 then
        if pq.1 = 0 then 0 else MvPolynomial.C (1 / (pq.1 : ℂ)) * polyJet D t (pq.1 - 1, pq.2)
      else
        if pq.2 = 0 then 0 else MvPolynomial.C (1 / (pq.2 : ℂ)) * polyJet D t (pq.1, pq.2 - 1))
    dsimp only [integCoeff]
    split_ifs with hi hp hq
    · simp
    · rw [map_mul, MvPolynomial.eval_C, ← hx (pq.1 - 1, pq.2) (by omega)]; ring
    · simp
    · rw [map_mul, MvPolynomial.eval_C, ← hx (pq.1, pq.2 - 1) (by omega)]; ring

/-! ### Section 5: Pure Linear Algebra Polydisk Avoidance Lemma -/

private lemma exists_nonzero_eval_on_polydisk :
    ∀ (N : ℕ) (P : MvPolynomial (Fin N) ℂ), P ≠ 0 → ∀ (ε : ℝ), 0 < ε →
      ∃ y : Fin N → ℂ, (∀ i, ‖y i‖ ≤ ε) ∧ MvPolynomial.eval y P ≠ 0 := by
  intro N
  induction N with
  | zero =>
    intro P hP ε _
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    intro hev
    apply hP
    have hconst : ∀ Q : MvPolynomial (Fin 0) ℂ, Q = MvPolynomial.C (MvPolynomial.eval Fin.elim0 Q) := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q ihp ihq => rw [map_add, map_add, ← ihp, ← ihq]
      | mul_X p i _ => exact Fin.elim0 i
    rw [hconst P, hev, map_zero]
  | succ N ih =>
    intro P hP ε hε
    let Q : Polynomial (MvPolynomial (Fin N) ℂ) := MvPolynomial.finSuccEquiv ℂ N P
    have hQ : Q ≠ 0 := fun h => hP ((MvPolynomial.finSuccEquiv ℂ N).map_eq_zero_iff.mp h)
    have hcoeff_ne : ∃ d : ℕ, Q.coeff d ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hQ (Polynomial.ext fun d => by simp [hall d])
    rcases hcoeff_ne with ⟨d₀, hd₀⟩
    rcases ih (Q.coeff d₀) hd₀ ε hε with ⟨y', hy', hQy'⟩
    let q : Polynomial ℂ := Q.map (MvPolynomial.eval y')
    have hq_ne : q ≠ 0 := by
      intro hq0
      have : q.coeff d₀ = 0 := by rw [hq0]; simp
      rw [Polynomial.coeff_map] at this
      exact hQy' this
    let M : ℕ := q.natDegree + 1
    let pts : Fin M → ℂ := fun k => Complex.ofReal ((k.val : ℝ) * ε / (M : ℝ))
    have hpts_inj : Function.Injective pts := by
      intro k₁ k₂ hk
      have hreal : (k₁.val : ℝ) * ε / (M : ℝ) = (k₂.val : ℝ) * ε / (M : ℝ) :=
        Complex.ofReal_injective hk
      have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.succ_pos _)
      have : (k₁.val : ℝ) = (k₂.val : ℝ) := by
        have h1 := congrArg (· * (M : ℝ)) hreal
        rw [div_mul_cancel₀ _ hMpos.ne', div_mul_cancel₀ _ hMpos.ne'] at h1
        exact mul_right_cancel₀ hε.ne' h1
      exact Fin.ext (Nat.cast_injective this)
    have hnot_all_roots : ∃ k : Fin M, q.eval (pts k) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsub : Finset.univ.image pts ⊆ q.roots.toFinset := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]
        exact hall k
      have hcard1 : (Finset.univ.image pts).card = M := by
        rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ, Fintype.card_fin]
      have hcard2 : (q.roots.toFinset).card ≤ q.natDegree :=
        le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' q)
      have hle := Finset.card_le_card hsub
      omega
    rcases hnot_all_roots with ⟨k, hk⟩
    refine ⟨Fin.cons (pts k) y', ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => hy' j) i
      rw [Fin.cons_zero]
      dsimp only [pts]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _))]
      have hk_le : (k.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast k.isLt.le
      nlinarith
    · have heval : MvPolynomial.eval (Fin.cons (pts k) y') P = q.eval (pts k) := by
        have h1 := MvPolynomial.eval_eq_eval_mv_eval' y' (pts k) P
        simpa only [q, Q, Polynomial.eval_map] using h1
      rw [heval]
      exact hk

private lemma totalDegree_aeval_monomial_le {N m : ℕ}
    (Φ : Fin N → MvPolynomial (Fin m) ℂ) (d : ℕ)
    (hd : ∀ i : Fin N, (Φ i).totalDegree ≤ d) (α : Fin N →₀ ℕ) :
    (MvPolynomial.aeval Φ (MvPolynomial.monomial α (1 : ℂ))).totalDegree ≤
      d * α.sum (fun _ k => k) := by
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
  have hprod : ∀ s : Finset (Fin N),
      (∏ i ∈ s, Φ i ^ α i).totalDegree ≤ d * ∑ i ∈ s, α i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_add]
      calc (Φ a ^ α a * ∏ i ∈ s, Φ i ^ α i).totalDegree
          ≤ (Φ a ^ α a).totalDegree + (∏ i ∈ s, Φ i ^ α i).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ α a * (Φ a).totalDegree + d * ∑ i ∈ s, α i :=
            add_le_add (MvPolynomial.totalDegree_pow _ _) ih
        _ ≤ d * α a + d * ∑ i ∈ s, α i := by
            rw [mul_comm d (α a)]
            exact add_le_add (Nat.mul_le_mul_left (α a) (hd a)) le_rfl
  exact hprod α.support

private lemma exists_annihilating_poly {m N : ℕ} (hmN : m < N)
    (Φ : Fin N → MvPolynomial (Fin m) ℂ) :
    ∃ P : MvPolynomial (Fin N) ℂ, P ≠ 0 ∧ MvPolynomial.aeval Φ P = 0 := by
  let d : ℕ := 1 + Finset.univ.sup (fun i : Fin N => (Φ i).totalDegree)
  have hd : ∀ i : Fin N, (Φ i).totalDegree ≤ d := fun i =>
    le_trans (Finset.le_sup (f := fun i => (Φ i).totalDegree) (Finset.mem_univ i)) (Nat.le_add_left _ 1)
  let K : ℕ := (d * N + 1) ^ m
  have hK1 : 1 ≤ K := Nat.one_le_pow m (d * N + 1) (Nat.succ_pos _)
  let L : ℕ := N * K
  have hcard_lt : (d * L + 1) ^ m < (K + 1) ^ N := by
    have h1 : d * L + 1 ≤ (d * N + 1) * K := by
      dsimp [L]; nlinarith
    calc (d * L + 1) ^ m ≤ ((d * N + 1) * K) ^ m := Nat.pow_le_pow_left h1 m
      _ = (d * N + 1) ^ m * K ^ m := Nat.mul_pow _ _ _
      _ = K * K ^ m := rfl
      _ = K ^ (m + 1) := (pow_succ' K m).symm
      _ < (K + 1) ^ (m + 1) := Nat.pow_lt_pow_left (Nat.lt_succ_self K) (Nat.succ_ne_zero m)
      _ ≤ (K + 1) ^ N := Nat.pow_le_pow_right (by omega) hmN
  let eN := (Finsupp.equivFunOnFinite (α := Fin N) (M := ℕ)).symm
  let eM := (Finsupp.equivFunOnFinite (α := Fin m) (M := ℕ)).symm
  let S_in : Finset (Fin N →₀ ℕ) :=
    (Fintype.piFinset fun _ : Fin N => Finset.range (K + 1)).image eN
  let S_out : Finset (Fin m →₀ ℕ) :=
    (Fintype.piFinset fun _ : Fin m => Finset.range (d * L + 1)).image eM
  have hcard_in : S_in.card = (K + 1) ^ N := by
    rw [Finset.card_image_of_injective _ eN.injective, Fintype.card_piFinset]
    simp
  have hcard_out : S_out.card = (d * L + 1) ^ m := by
    rw [Finset.card_image_of_injective _ eM.injective, Fintype.card_piFinset]
    simp
  have hsupp_sub : ∀ α ∈ S_in,
      (MvPolynomial.aeval Φ (MvPolynomial.monomial α (1 : ℂ))).support ⊆ S_out := by
    intro α hα β hβ
    rcases Finset.mem_image.mp hα with ⟨f, hf, rfl⟩
    have hf_le : ∀ i : Fin N, f i ≤ K := fun i =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hf i))
    have hsum_le : (eN f).sum (fun _ k => k) ≤ L := by
      have h1 : (eN f).sum (fun _ k => k) = ∑ i : Fin N, f i := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        rfl
      rw [h1]
      calc ∑ i : Fin N, f i ≤ ∑ _i : Fin N, K := Finset.sum_le_sum fun i _ => hf_le i
        _ = N * K := by simp
    have hdeg := le_trans (totalDegree_aeval_monomial_le Φ d hd (eN f))
      (Nat.mul_le_mul_left d hsum_le)
    have hβ_sum : β.sum (fun _ k => k) ≤ d * L :=
      le_trans (MvPolynomial.le_totalDegree hβ) hdeg
    refine Finset.mem_image.mpr ⟨β, Fintype.mem_piFinset.mpr fun j => ?_, by ext j; rfl⟩
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hj_le : β j ≤ β.sum (fun _ k => k) := by
      by_cases hj : j ∈ β.support
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
      · simp only [Finsupp.mem_support_iff, not_not] at hj
        rw [hj]; exact Nat.zero_le _
    exact le_trans hj_le hβ_sum
  let toPoly : (S_in → ℂ) →ₗ[ℂ] MvPolynomial (Fin N) ℂ :=
    { toFun := fun v => ∑ α : S_in, v α • MvPolynomial.monomial α.1 (1 : ℂ)
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum, RingHom.id_apply] }
  let Ψ : (S_in → ℂ) →ₗ[ℂ] (S_out → ℂ) :=
    { toFun := fun v β => (MvPolynomial.aeval Φ (toPoly v)).coeff β.1
      map_add' := fun u v => by ext β; simp
      map_smul' := fun r v => by ext β; simp }
  have hfin_lt : Module.finrank ℂ (S_out → ℂ) < Module.finrank ℂ (S_in → ℂ) := by
    simp [hcard_in, hcard_out, hcard_lt]
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker Ψ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Ψ
    have h2 : Module.finrank ℂ (LinearMap.range Ψ) ≤ Module.finrank ℂ (S_out → ℂ) :=
      Submodule.finrank_le _
    omega
  have hker_ne : LinearMap.ker Ψ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨toPoly v, ?_, ?_⟩
  · intro hP0
    apply hv_ne
    ext α
    have hc : (toPoly v).coeff α.1 = 0 := by rw [hP0]; simp
    change MvPolynomial.coeff α.1 (∑ α' : S_in, v α' • MvPolynomial.monomial α'.1 (1 : ℂ)) = 0 at hc
    rw [MvPolynomial.coeff_sum] at hc
    rw [Finset.sum_eq_single α] at hc
    · simpa [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] using hc
    · intro α' _ hne
      simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        show α'.1 ≠ α.1 from fun h => hne (Subtype.ext h)]
    · intro hnot; exact absurd (Finset.mem_univ α) hnot
  · ext β
    rw [MvPolynomial.coeff_zero]
    by_cases hβ : β ∈ S_out
    · exact congrFun hv_ker ⟨β, hβ⟩
    · change MvPolynomial.coeff β
        (MvPolynomial.aeval Φ (∑ α : S_in, v α • MvPolynomial.monomial α.1 (1 : ℂ))) = 0
      rw [map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun α _ => ?_
      rw [map_smul, MvPolynomial.coeff_smul, smul_eq_mul]
      have hnot : β ∉ (MvPolynomial.aeval Φ (MvPolynomial.monomial α.1 (1 : ℂ))).support :=
        fun hmem => hβ (hsupp_sub α.1 α.2 hmem)
      rw [MvPolynomial.notMem_support_iff.mp hnot, mul_zero]

private lemma exists_avoiding_polydisk {m N : ℕ} (hmN : m < N)
    (Φ : Fin N → MvPolynomial (Fin m) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Fin N → ℂ, (∀ i, ‖y i‖ ≤ ε) ∧
      ∀ x : Fin m → ℂ, (fun i => MvPolynomial.eval x (Φ i)) ≠ y := by
  rcases exists_annihilating_poly hmN Φ with ⟨P, hP_ne, hP_zero⟩
  rcases exists_nonzero_eval_on_polydisk N P hP_ne ε hε with ⟨y, hy_norm, hy_ne⟩
  refine ⟨y, hy_norm, fun x hx => hy_ne ?_⟩
  rw [← hx]
  have hev : ∀ Q : MvPolynomial (Fin N) ℂ,
      MvPolynomial.eval (fun i => MvPolynomial.eval x (Φ i)) Q =
        MvPolynomial.eval x (MvPolynomial.aeval Φ Q) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q ihp ihq => simp [ihp, ihq]
    | mul_X p i ihp => simp [ihp]
  rw [hev P, hP_zero, map_zero]

/-! ### Section 6: Shell-by-Shell Diagonalization and Final Disproof -/

private noncomputable def enumTree : ℕ → Tree :=
  Function.invFun Tree.encode

private lemma enumTree_surjective : Function.Surjective enumTree := by
  intro t
  exact ⟨Tree.encode t, Function.leftInverse_invFun Tree.encode_injective t⟩

private noncomputable def degCutoff : ℕ → ℕ
  | 0 => 0
  | s + 1 => degCutoff s + 2 * (constCount (enumTree s) + compCount (enumTree s) + 1) + 2

private lemma degCutoff_strictMono : StrictMono degCutoff := by
  refine strictMono_nat_of_lt_succ fun s => ?_
  dsimp [degCutoff]; omega

private noncomputable def shellFinset (s : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (degCutoff (s + 1) + 1) ×ˢ Finset.range (degCutoff (s + 1) + 1)).filter
    fun pq => degCutoff s < pq.1 + pq.2 ∧ pq.1 + pq.2 ≤ degCutoff (s + 1)

private lemma mem_shellFinset {s : ℕ} {pq : ℕ × ℕ} :
    pq ∈ shellFinset s ↔ degCutoff s < pq.1 + pq.2 ∧ pq.1 + pq.2 ≤ degCutoff (s + 1) := by
  simp only [shellFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨⟨by omega, by omega⟩, h⟩

private lemma card_shellFinset_gt (s : ℕ) :
    numParams (degCutoff (s + 1)) (enumTree s) < (shellFinset s).card := by
  let a := degCutoff s
  let K := constCount (enumTree s) + compCount (enumTree s) + 1
  let b := degCutoff (s + 1)
  have hb : b = a + 2 * K + 2 := rfl
  -- Count pairs with fixed sum k ∈ (a, b]: each k contributes k + 1 pairs!
  let fiber : ℕ → Finset (ℕ × ℕ) := fun k => (Finset.range (k + 1)).image (fun p => (p, k - p))
  have hfiber_card : ∀ k : ℕ, (fiber k).card = k + 1 := fun k => by
    rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), Finset.card_range]
  have hdisj : Set.PairwiseDisjoint (Finset.Ioc a b : Set ℕ) fiber := by
    intro k₁ _ k₂ _ hne
    change Disjoint (fiber k₁) (fiber k₂)
    rw [Finset.disjoint_left]
    intro pq h1 h2
    rcases Finset.mem_image.mp h1 with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨p₂, hp₂, heq⟩
    have hp₁' : p₁ ≤ k₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp₁)
    have hp₂' : p₂ ≤ k₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp₂)
    have h1' : p₁ = p₂ := (Prod.mk.inj heq).1.symm
    have h2' : k₁ - p₁ = k₂ - p₂ := (Prod.mk.inj heq).2.symm
    omega
  have hsub : (Finset.Ioc a b).biUnion fiber ⊆ shellFinset s := by
    intro pq hpq
    rcases Finset.mem_biUnion.mp hpq with ⟨k, hk, hmem⟩
    rcases Finset.mem_image.mp hmem with ⟨p, hp, rfl⟩
    have hp' : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    rw [Finset.mem_Ioc] at hk
    rw [mem_shellFinset]
    change a < p + (k - p) ∧ p + (k - p) ≤ b
    omega
  have hcard_ge : ∑ k ∈ Finset.Ioc a b, (k + 1) ≤ (shellFinset s).card := by
    calc ∑ k ∈ Finset.Ioc a b, (k + 1)
        = ∑ k ∈ Finset.Ioc a b, (fiber k).card := Finset.sum_congr rfl fun k _ => (hfiber_card k).symm
      _ = ((Finset.Ioc a b).biUnion fiber).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (shellFinset s).card := Finset.card_le_card hsub
  have hsum_val : 2 * ∑ k ∈ Finset.Ioc a b, (k + 1) = (b - a) * (a + b + 3) := by
    have h1 : ∑ k ∈ Finset.Ioc a b, (k + 1) = ∑ j ∈ Finset.range (b - a), (a + 2 + j) := by
      refine Finset.sum_bij (fun k _ => k - (a + 1)) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ioc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ioc] at hk₁ hk₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨a + 1 + j, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Ioc] at hk; omega
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_add]
    have htri : 2 * ∑ j ∈ Finset.range (b - a), j = (b - a) * (b - a - 1) := by
      rw [mul_comm]; exact Finset.sum_range_id_mul_two (b - a)
    clear h1
    have hba : 1 ≤ b - a := by omega
    zify [hba, show a ≤ b by omega] at htri ⊢
    linarith
  have hnp : numParams b (enumTree s) ≤ (K - 1) * (b + 1) := by
    rw [numParams_eq]
    have hKsub : K - 1 = constCount (enumTree s) + compCount (enumTree s) :=
      Nat.add_sub_cancel _ 1
    rw [hKsub]
    nlinarith
  have h2lt : 2 * numParams b (enumTree s) < 2 * (shellFinset s).card := by
    calc 2 * numParams b (enumTree s) ≤ 2 * ((K - 1) * (b + 1)) := by omega
      _ < (b - a) * (a + b + 3) := by
          have hba : b - a = 2 * K + 2 := by omega
          rw [hba]
          have hK1 : 1 ≤ K := by dsimp [K]; omega
          zify [hK1]
          nlinarith
      _ = 2 * ∑ k ∈ Finset.Ioc a b, (k + 1) := hsum_val.symm
      _ ≤ 2 * (shellFinset s).card := by omega
  exact Nat.lt_of_mul_lt_mul_left h2lt

private lemma exists_shell_of_pos {pq : ℕ × ℕ} (hpos : 0 < pq.1 + pq.2) :
    ∃! s : ℕ, pq ∈ shellFinset s := by
  have hunbd : ∃ s : ℕ, pq.1 + pq.2 ≤ degCutoff s :=
    ⟨pq.1 + pq.2, degCutoff_strictMono.id_le (pq.1 + pq.2)⟩
  let m := Nat.find hunbd
  have hm : pq.1 + pq.2 ≤ degCutoff m := Nat.find_spec hunbd
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hm
    dsimp [degCutoff] at hm
    omega
  refine ⟨m - 1, ?_, ?_⟩
  · dsimp only
    rw [mem_shellFinset]
    have hlt : ¬ (pq.1 + pq.2 ≤ degCutoff (m - 1)) := Nat.find_min hunbd (by omega)
    have hsucc : m - 1 + 1 = m := by omega
    rw [hsucc]
    exact ⟨by omega, hm⟩
  · intro s hs
    rw [mem_shellFinset] at hs
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : degCutoff (s + 1) ≤ degCutoff (m - 1) := degCutoff_strictMono.monotone (by omega)
      have hmin : ¬ (pq.1 + pq.2 ≤ degCutoff (m - 1)) := Nat.find_min hunbd (by omega)
      omega
    · have : degCutoff m ≤ degCutoff s := degCutoff_strictMono.monotone (by omega)
      omega

private noncomputable def shellAvoid (s : ℕ) :
    {y : shellFinset s → ℂ //
      (∀ i, ‖y i‖ ≤ 1 / ((degCutoff (s + 1)).factorial : ℝ)) ∧
      ∀ x : Fin (numParams (degCutoff (s + 1)) (enumTree s)) → ℂ,
        (fun i : shellFinset s => MvPolynomial.eval x (polyJet (degCutoff (s + 1)) (enumTree s) i.1)) ≠ y} := by
  let e : Fin (shellFinset s).card ≃ shellFinset s :=
    ((Fintype.equivFin (shellFinset s)).trans (finCongr (Fintype.card_coe (shellFinset s)))).symm
  let Φ : Fin (shellFinset s).card → MvPolynomial (Fin (numParams (degCutoff (s + 1)) (enumTree s))) ℂ :=
    fun i => polyJet (degCutoff (s + 1)) (enumTree s) (e i).1
  have hε : (0 : ℝ) < 1 / ((degCutoff (s + 1)).factorial : ℝ) := by
    positivity
  have hex := exists_avoiding_polydisk (card_shellFinset_gt s) Φ hε
  let y₀ := Classical.choose hex
  have hy₀ := Classical.choose_spec hex
  refine ⟨fun i => y₀ (e.symm i), fun i => hy₀.1 (e.symm i), fun x hx => hy₀.2 x ?_⟩
  ext j
  have := congrFun hx (e j)
  simpa [Φ] using this

private noncomputable def diagCoeff (pq : ℕ × ℕ) : ℂ :=
  if h : 0 < pq.1 + pq.2 then
    (shellAvoid (Classical.choose (exists_shell_of_pos h))).1
      ⟨pq, (Classical.choose_spec (exists_shell_of_pos h)).1⟩
  else 0

private lemma diagCoeff_shell (s : ℕ) (pq : shellFinset s) :
    diagCoeff pq.1 = (shellAvoid s).1 pq := by
  have hmem := mem_shellFinset.mp pq.2
  have hpos : 0 < pq.1.1 + pq.1.2 := by omega
  dsimp only [diagCoeff]
  rw [dif_pos hpos]
  have hs_eq : Classical.choose (exists_shell_of_pos hpos) = s :=
    ((Classical.choose_spec (exists_shell_of_pos hpos)).2 s pq.2).symm
  have hcast : ∀ (s₁ s₂ : ℕ) (hs : s₁ = s₂) (h₁ : pq.1 ∈ shellFinset s₁) (h₂ : pq.1 ∈ shellFinset s₂),
      (shellAvoid s₁).1 ⟨pq.1, h₁⟩ = (shellAvoid s₂).1 ⟨pq.1, h₂⟩ := by
    rintro s₁ _ rfl _ _; rfl
  exact hcast _ s hs_eq _ pq.2

private lemma diagCoeff_bound (pq : ℕ × ℕ) :
    ‖diagCoeff pq‖ ≤ 1 / ((pq.1 + pq.2).factorial : ℝ) := by
  by_cases hpos : 0 < pq.1 + pq.2
  · dsimp only [diagCoeff]
    rw [dif_pos hpos]
    let s := Classical.choose (exists_shell_of_pos hpos)
    have hs : pq ∈ shellFinset s := (Classical.choose_spec (exists_shell_of_pos hpos)).1
    have hle_deg : pq.1 + pq.2 ≤ degCutoff (s + 1) := (mem_shellFinset.mp hs).2
    have h1 := (shellAvoid s).2.1 ⟨pq, hs⟩
    have hfac : ((pq.1 + pq.2).factorial : ℝ) ≤ ((degCutoff (s + 1)).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hle_deg
    exact le_trans h1 (one_div_le_one_div_of_le (by positivity) hfac)
  · simp [diagCoeff, hpos]

private noncomputable def diagFun : (Fin 2 → ℂ) → ℂ :=
  fun z => ∑' pq : ℕ × ℕ, diagCoeff pq * z 0 ^ pq.1 * z 1 ^ pq.2

private lemma diagFun_differentiable : Differentiable ℂ diagFun :=
  (entireSeries_and_differentiable_of_factorial_bound diagCoeff diagCoeff_bound).2

private lemma diagFun_not_reachable : ¬ Reachable 2 diagFun := by
  intro hreach
  have hdiag_ent : EntireSeries diagFun diagCoeff :=
    (entireSeries_and_differentiable_of_factorial_bound diagCoeff diagCoeff_bound).1
  rcases reachable_has_jet hreach with ⟨c, t, hc_ent, hc_jet⟩
  have hc_eq : c = diagCoeff := hc_ent.unique hdiag_ent
  rcases enumTree_surjective t with ⟨s, rfl⟩
  rcases hc_jet (degCutoff (s + 1)) with ⟨x, hx⟩
  apply (shellAvoid s).2.2 x
  ext pq
  have hle : pq.1.1 + pq.1.2 ≤ degCutoff (s + 1) := (mem_shellFinset.mp pq.2).2
  rw [← hx pq.1 hle, hc_eq, diagCoeff_shell s pq]

end OMA.S_mo_404443.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_404443.main) := by
  intro hmain
  exact OMA.S_mo_404443.Disproof.diagFun_not_reachable
    (hmain 2 OMA.S_mo_404443.Disproof.diagFun OMA.S_mo_404443.Disproof.diagFun_differentiable)

