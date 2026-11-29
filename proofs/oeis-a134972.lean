import OMAStatements.S_oeis_a134972

/-!
# Proof of OEIS A134972: `2 / φ = ∑' k, A225701(k) * exp(-k * π)`

Let `q₀ = exp(-π)` and `q₁ = exp(-π / 5) = q₀ ^ (1 / 5)`.
1. Using the `ℓ¹(q₀)` majorant `∏ (1 + X^(2n+1))^5 * ∏ (1 - X^(5(2n+1)))⁻¹` and dominated
   convergence on truncated PowerSeries products, `∑' k, a k * q₀^k = χ(q₀)^5 / χ(q₀^5)`.
2. We prove Jacobi's triple product for `0 < q < 1`, `z ≠ 0` by comparing coefficients of the
   finite polynomial `P_N(X) = ∏_{n<N} (1 + q^(2n+1) X)(X + q^(2n+1))` via its functional
   equation and taking `N → ∞` by dominated convergence.
3. Explicit `ℤ × ℤ` lattice bijections (mod `2` and `ZMod 5` 4-rotations) yield Jacobi's
   quartic identity `θ₃(q)^4 = θ₂(q)^4 + θ₄(q)^4` and Ramanujan's two quintic Entry-10
   identities, multiplying via Jacobi triple product to
   `((a/A)^2 - 1)(1 - (b/B)^2)((c/C)^2 - 1) = 16`.
4. Poisson summation (`Real.tsum_exp_neg_mul_int_sq`) gives `θ₂(q₀) = θ₄(q₀)` (hence
   `χ(q₀)^24 = 64 * q₀`) and relates `(θ₃, θ₄, θ₂)` at `q₁` and `q₀^5`, reducing
   `u = (θ₃(q₀^5) / θ₃(q₀))^2` to `(25u^2 - 20u - 1)(25u^4 + 6u^2 + 1) = 0`, whence `5u = φ^3`
   and `(χ(q₀)^5 / χ(q₀^5))^24 = (2 / φ)^24`.
-/

noncomputable section

namespace OMA.A134972

open Finset Filter
open scoped Topology BigOperators
/-! ### Part 1: Infinite Products, Theta Functions, and Arithmetic-Progression Splits -/

private noncomputable def E (q : ℝ) : ℝ := ∏' n : ℕ, (1 - q ^ (n + 1))

private noncomputable def chi (q : ℝ) : ℝ := ∏' n : ℕ, (1 + q ^ (2 * n + 1))

private noncomputable def chiEven (q : ℝ) : ℝ := ∏' n : ℕ, (1 + q ^ (2 * (n + 1)))

private noncomputable def theta3 (q : ℝ) : ℝ := ∑' n : ℤ, q ^ (n.natAbs ^ 2)

private noncomputable def theta4 (q : ℝ) : ℝ := ∑' n : ℤ, (-1 : ℝ) ^ n * q ^ (n.natAbs ^ 2)

private noncomputable def theta2 (q : ℝ) : ℝ :=
  q ^ (1 / 4 : ℝ) * ∑' n : ℤ, q ^ (n * (n + 1)).toNat

private noncomputable def psi (q : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' n : ℤ, q ^ (n * (n + 1) / 2).toNat

private noncomputable def fAB (a b : ℝ) : ℝ :=
  ∑' n : ℤ, a ^ (n * (n + 1) / 2).toNat * b ^ (n * (n - 1) / 2).toNat

private lemma q_exp_neg_pi_bounds :
    0 < Real.exp (-Real.pi) ∧ Real.exp (-Real.pi) < 1 / 4 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
  have hpi : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (8 : ℝ) < Real.exp 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have : (2 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by gcongr
    linarith
  have hlt : Real.exp 3 < Real.exp Real.pi := Real.exp_lt_exp.mpr hpi
  linarith

private lemma multipliable_one_add_of_summable_norm {f : ℕ → ℝ} (hf : Summable (fun n => ‖f n‖)) :
    Multipliable (fun n => 1 + f n) :=
  multipliable_one_add_of_summable hf

private lemma multipliable_one_add_odd {q : ℝ} (hq : |q| < 1) :
    Multipliable (fun n : ℕ => 1 + q ^ (2 * n + 1)) := by
  refine multipliable_one_add_of_summable_norm ?_
  have hs : Summable (fun n : ℕ => |q| ^ (2 * n + 1)) := by
    have hg := summable_geometric_of_lt_one (abs_nonneg q) hq
    exact hg.comp_injective (fun a b h => by omega)
  refine hs.congr fun n => ?_
  rw [Real.norm_eq_abs, abs_pow]

private lemma multipliable_one_add_even {q : ℝ} (hq : |q| < 1) :
    Multipliable (fun n : ℕ => 1 + q ^ (2 * (n + 1))) := by
  refine multipliable_one_add_of_summable_norm ?_
  have hs : Summable (fun n : ℕ => |q| ^ (2 * (n + 1))) := by
    have hg := summable_geometric_of_lt_one (abs_nonneg q) hq
    exact hg.comp_injective (fun a b h => by omega)
  refine hs.congr fun n => ?_
  rw [Real.norm_eq_abs, abs_pow]

private lemma multipliable_one_add_all {q : ℝ} (hq : |q| < 1) :
    Multipliable (fun n : ℕ => 1 + q ^ (n + 1)) := by
  refine multipliable_one_add_of_summable_norm ?_
  have hs : Summable (fun n : ℕ => |q| ^ (n + 1)) :=
    (summable_geometric_of_lt_one (abs_nonneg q) hq).comp_injective (fun a b h => by omega)
  refine hs.congr fun n => ?_
  rw [Real.norm_eq_abs, abs_pow]

private lemma multipliable_one_sub_all {q : ℝ} (hq : |q| < 1) :
    Multipliable (fun n : ℕ => 1 - q ^ (n + 1)) := by
  simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable_norm (by
    have hs : Summable (fun n : ℕ => |q| ^ (n + 1)) :=
      (summable_geometric_of_lt_one (abs_nonneg q) hq).comp_injective (fun a b h => by omega)
    refine hs.congr fun n => ?_
    rw [Real.norm_eq_abs, abs_neg, abs_pow])

private lemma multipliable_one_sub_inv_all {q : ℝ} (hq : |q| < 1) :
    Multipliable (fun n : ℕ => (1 - q ^ (n + 1))⁻¹) := by
  have hinv_eq : ∀ n : ℕ, (1 - q ^ (n + 1))⁻¹ = 1 + q ^ (n + 1) / (1 - q ^ (n + 1)) := by
    intro n
    have hne : 1 - q ^ (n + 1) ≠ 0 := by
      have h1 : |q ^ (n + 1)| < 1 := by
        rw [abs_pow]
        exact pow_lt_one₀ (abs_nonneg q) hq (by omega)
      linarith [(abs_lt.mp h1).2]
    field_simp [hne]
    ring
  simp_rw [hinv_eq]
  refine multipliable_one_add_of_summable_norm ?_
  have hbd : 0 < 1 - |q| := by linarith
  have hs : Summable (fun n : ℕ => |q| ^ (n + 1) / (1 - |q|)) :=
    ((summable_geometric_of_lt_one (abs_nonneg q) hq).comp_injective
      (fun a b h => by omega)).div_const (1 - |q|)
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow]
  have hden : 1 - |q| ≤ |1 - q ^ (n + 1)| := by
    have h1 : |q ^ (n + 1)| ≤ |q| := by
      rw [abs_pow]
      exact pow_le_of_le_one (abs_nonneg q) (le_of_lt hq) (by omega)
    have h2 : q ^ (n + 1) ≤ |q| := (le_abs_self _).trans h1
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 - q ^ (n + 1) by linarith)]
    linarith
  exact div_le_div_of_nonneg_left (by positivity) hbd hden

private lemma tprod_one_sub_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : 0 < E q := by
  have hq : |q| < 1 := by rwa [abs_of_nonneg hq0]
  have hm1 := (multipliable_one_sub_all hq).hasProd
  have hm2 := (multipliable_one_sub_inv_all hq).hasProd
  have hmul := hm1.mul hm2
  have hprod1 : (fun n : ℕ => (1 - q ^ (n + 1)) * (1 - q ^ (n + 1))⁻¹) = fun _ => (1 : ℝ) := by
    ext n
    have hne : 1 - q ^ (n + 1) ≠ 0 := by
      have : q ^ (n + 1) < 1 := pow_lt_one₀ hq0 hq1 (by omega)
      linarith
    exact mul_inv_cancel₀ hne
  rw [hprod1] at hmul
  have h1 : E q * (∏' n : ℕ, (1 - q ^ (n + 1))⁻¹) = 1 :=
    hmul.unique hasProd_one
  have hne : E q ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hnonneg : 0 ≤ E q := by
    refine ge_of_tendsto hm1.tendsto_prod_nat ?_
    refine Filter.Eventually.of_forall fun N => Finset.prod_nonneg fun n _ => ?_
    have : q ^ (n + 1) ≤ 1 := pow_le_one₀ hq0 (le_of_lt hq1)
    linarith
  exact lt_of_le_of_ne hnonneg hne.symm

private lemma tprod_one_sub_ne_zero {q : ℝ} (hq : |q| < 1) : E q ≠ 0 := by
  have hm1 := (multipliable_one_sub_all hq).hasProd
  have hm2 := (multipliable_one_sub_inv_all hq).hasProd
  have hmul := hm1.mul hm2
  have hprod1 : (fun n : ℕ => (1 - q ^ (n + 1)) * (1 - q ^ (n + 1))⁻¹) = fun _ => (1 : ℝ) := by
    ext n
    have hne : 1 - q ^ (n + 1) ≠ 0 := by
      have h1 : |q ^ (n + 1)| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq (by omega)
      linarith [(abs_lt.mp h1).2]
    exact mul_inv_cancel₀ hne
  rw [hprod1] at hmul
  exact left_ne_zero_of_mul_eq_one (hmul.unique hasProd_one)

private lemma chi_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : 0 < chi q := by
  have hq : |q| < 1 := by rwa [abs_of_nonneg hq0]
  have hm := (multipliable_one_add_odd hq).hasProd
  have hge : 1 ≤ chi q := by
    refine ge_of_tendsto hm.tendsto_prod_nat ?_
    refine Filter.Eventually.of_forall fun N => Finset.one_le_prod fun n _ => ?_
    have : 0 ≤ q ^ (2 * n + 1) := by positivity
    linarith
  linarith

private lemma chiEven_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : 0 < chiEven q := by
  have hq : |q| < 1 := by rwa [abs_of_nonneg hq0]
  have hm := (multipliable_one_add_even hq).hasProd
  have hge : 1 ≤ chiEven q := by
    refine ge_of_tendsto hm.tendsto_prod_nat ?_
    refine Filter.Eventually.of_forall fun N => Finset.one_le_prod fun n _ => ?_
    have : 0 ≤ q ^ (2 * (n + 1)) := by positivity
    linarith
  linarith

private lemma chi_neg_ne_zero {q : ℝ} (hq : |q| < 1) : chi (-q) ≠ 0 := by
  have h1 : ∀ n : ℕ, 1 + (-q) ^ (2 * n + 1) = 1 - q ^ (2 * n + 1) := by
    intro n
    rw [pow_add, pow_one, pow_mul, neg_sq, mul_neg]
    ring
  have hne : ∀ n : ℕ, 1 - q ^ (2 * n + 1) ≠ 0 := by
    intro n
    have hlt : |q ^ (2 * n + 1)| < 1 := by
      rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq (by omega)
    linarith [(abs_lt.mp hlt).2]
  have hm1 := (multipliable_one_add_odd (by simpa using hq : |-q| < 1)).hasProd
  have hinv_eq : ∀ n : ℕ, (1 - q ^ (2 * n + 1))⁻¹ = 1 + q ^ (2 * n + 1) / (1 - q ^ (2 * n + 1)) := by
    intro n; field_simp [hne n]; ring
  have hm2 : Multipliable (fun n : ℕ => (1 - q ^ (2 * n + 1))⁻¹) := by
    simp_rw [hinv_eq]
    refine multipliable_one_add_of_summable_norm ?_
    have hbd : 0 < 1 - |q| := by linarith
    have hs : Summable (fun n : ℕ => |q| ^ (2 * n + 1) / (1 - |q|)) :=
      ((summable_geometric_of_lt_one (abs_nonneg q) hq).comp_injective
        (fun a b h => by omega)).div_const (1 - |q|)
    refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow]
    have hden : 1 - |q| ≤ |1 - q ^ (2 * n + 1)| := by
      have : q ^ (2 * n + 1) ≤ |q| := (le_abs_self _).trans
        (by rw [abs_pow]; exact pow_le_of_le_one (abs_nonneg q) (le_of_lt hq) (by omega))
      rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 - q ^ (2 * n + 1) by linarith)]; linarith
    exact div_le_div_of_nonneg_left (by positivity) hbd hden
  have hmul := hm1.mul hm2.hasProd
  have hprod1 : (fun n : ℕ => (1 + (-q) ^ (2 * n + 1)) * (1 - q ^ (2 * n + 1))⁻¹) =
      fun _ => (1 : ℝ) := by
    ext n; rw [h1 n, mul_inv_cancel₀ (hne n)]
  rw [hprod1] at hmul
  exact left_ne_zero_of_mul_eq_one (hmul.unique hasProd_one)

private lemma chi_neg_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : 0 < chi (-q) := by
  have hq : |q| < 1 := by rwa [abs_of_nonneg hq0]
  have hm := (multipliable_one_add_odd (by simpa using hq : |-q| < 1)).hasProd
  have hnonneg : 0 ≤ chi (-q) := by
    refine ge_of_tendsto hm.tendsto_prod_nat ?_
    refine Filter.Eventually.of_forall fun N => Finset.prod_nonneg fun n _ => ?_
    have h1 : 1 + (-q) ^ (2 * n + 1) = 1 - q ^ (2 * n + 1) := by
      rw [pow_add, pow_one, pow_mul, neg_sq]; ring
    rw [h1]
    have : q ^ (2 * n + 1) ≤ 1 := pow_le_one₀ hq0 (le_of_lt hq1)
    linarith
  exact lt_of_le_of_ne hnonneg (chi_neg_ne_zero hq).symm

private lemma prod_split_mod_five {f : ℕ → ℝ} (hf : Multipliable f)
    (h0 : Multipliable fun n => f (5 * n))
    (h1 : Multipliable fun n => f (5 * n + 1))
    (h2 : Multipliable fun n => f (5 * n + 2))
    (h3 : Multipliable fun n => f (5 * n + 3))
    (h4 : Multipliable fun n => f (5 * n + 4)) :
    ∏' m : ℕ, f m =
      (∏' n : ℕ, f (5 * n)) * (∏' n : ℕ, f (5 * n + 1)) *
      (∏' n : ℕ, f (5 * n + 2)) * (∏' n : ℕ, f (5 * n + 3)) *
      (∏' n : ℕ, f (5 * n + 4)) := by
  have hLHS : Filter.Tendsto (fun N : ℕ => ∏ m ∈ Finset.range (5 * N), f m)
      Filter.atTop (nhds (∏' m : ℕ, f m)) :=
    hf.hasProd.tendsto_prod_nat.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun _ hn => by omega⟩)
  have hRHS : Filter.Tendsto (fun N : ℕ =>
      (∏ n ∈ Finset.range N, f (5 * n)) * (∏ n ∈ Finset.range N, f (5 * n + 1)) *
      (∏ n ∈ Finset.range N, f (5 * n + 2)) * (∏ n ∈ Finset.range N, f (5 * n + 3)) *
      (∏ n ∈ Finset.range N, f (5 * n + 4))) Filter.atTop
      (nhds ((∏' n : ℕ, f (5 * n)) * (∏' n : ℕ, f (5 * n + 1)) *
        (∏' n : ℕ, f (5 * n + 2)) * (∏' n : ℕ, f (5 * n + 3)) *
        (∏' n : ℕ, f (5 * n + 4)))) :=
    (((h0.hasProd.tendsto_prod_nat.mul h1.hasProd.tendsto_prod_nat).mul
      h2.hasProd.tendsto_prod_nat).mul h3.hasProd.tendsto_prod_nat).mul
      h4.hasProd.tendsto_prod_nat
  have heq : ∀ N : ℕ, ∏ m ∈ Finset.range (5 * N), f m =
      (∏ n ∈ Finset.range N, f (5 * n)) * (∏ n ∈ Finset.range N, f (5 * n + 1)) *
      (∏ n ∈ Finset.range N, f (5 * n + 2)) * (∏ n ∈ Finset.range N, f (5 * n + 3)) *
      (∏ n ∈ Finset.range N, f (5 * n + 4)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ, Finset.prod_range_add, ih]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      ring
  simp_rw [heq] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

private lemma prod_split_mod_two {f : ℕ → ℝ} (hf : Multipliable f)
    (h0 : Multipliable fun n => f (2 * n))
    (h1 : Multipliable fun n => f (2 * n + 1)) :
    ∏' m : ℕ, f m = (∏' n : ℕ, f (2 * n)) * (∏' n : ℕ, f (2 * n + 1)) := by
  have hLHS : Filter.Tendsto (fun N : ℕ => ∏ m ∈ Finset.range (2 * N), f m)
      Filter.atTop (nhds (∏' m : ℕ, f m)) :=
    hf.hasProd.tendsto_prod_nat.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun _ hn => by omega⟩)
  have hRHS : Filter.Tendsto (fun N : ℕ =>
      (∏ n ∈ Finset.range N, f (2 * n)) * (∏ n ∈ Finset.range N, f (2 * n + 1)))
      Filter.atTop (nhds ((∏' n : ℕ, f (2 * n)) * (∏' n : ℕ, f (2 * n + 1)))) :=
    h0.hasProd.tendsto_prod_nat.mul h1.hasProd.tendsto_prod_nat
  have heq : ∀ N : ℕ, ∏ m ∈ Finset.range (2 * N), f m =
      (∏ n ∈ Finset.range N, f (2 * n)) * (∏ n ∈ Finset.range N, f (2 * n + 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ, Finset.prod_range_add, ih]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      ring
  simp_rw [heq] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

private lemma euler_one_add_all_eq_chi_neg_inv {q : ℝ} (hq : |q| < 1) :
    (∏' n : ℕ, (1 + q ^ (n + 1))) * chi (-q) = 1 := by
  have hall := multipliable_one_add_all hq
  have hsplit : ∏' n : ℕ, (1 + q ^ (n + 1)) = chiEven q * chi q := by
    have hev : Multipliable (fun n : ℕ => 1 + q ^ (2 * n + 1)) := multipliable_one_add_odd hq
    have hod : Multipliable (fun n : ℕ => 1 + q ^ (2 * n + 1 + 1)) := by
      simpa only [show ∀ n, 2 * n + 1 + 1 = 2 * (n + 1) by omega] using multipliable_one_add_even hq
    have hsp := prod_split_mod_two hall (by simpa only [add_assoc] using hev)
      (by simpa only [show ∀ n, 2 * n + 1 + 1 = 2 * (n + 1) by omega] using hod)
    dsimp only [chiEven, chi]
    rw [hsp, mul_comm]
    rfl
  -- Also `chi q * chi (-q) = E (q^2) / E (q^4)` and `chiEven q = E (q^4) / E (q^2)`,
  -- OR directly `∏' (1 + q^(n+1)) * ∏' (1 - q^(2n+1)) = 1` via `E(q^2) = E(q) * ∏' (1 + q^(n+1))`!
  have hE2 : E (q ^ 2) = E q * ∏' n : ℕ, (1 + q ^ (n + 1)) := by
    have hm := (multipliable_one_sub_all hq).hasProd.mul hall.hasProd
    have heq : (fun n : ℕ => (1 - q ^ (n + 1)) * (1 + q ^ (n + 1))) =
        fun n => 1 - (q ^ 2) ^ (n + 1) := by
      ext n; rw [← pow_mul]; ring
    rw [heq] at hm
    exact hm.tprod_eq
  have hq2 : |q ^ 2| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq (by norm_num)
  have hE_split : E q = E (q ^ 2) * chi (-q) := by
    have hs1 : Multipliable (fun n : ℕ => 1 - q ^ (2 * n + 1)) :=
      (multipliable_one_add_odd (by simpa using hq : |-q| < 1)).congr fun n => by
        rw [Odd.neg_pow ⟨n, rfl⟩]; ring
    have hs2 : Multipliable (fun n : ℕ => 1 - q ^ (2 * n + 1 + 1)) :=
      (multipliable_one_sub_all hq2).congr fun n => by ring
    have hsp := prod_split_mod_two (multipliable_one_sub_all hq) hs1 hs2
    dsimp only [E, chi]
    rw [hsp, mul_comm]
    congr 1
    · exact tprod_congr fun n => by ring
    · exact tprod_congr fun n => by rw [Odd.neg_pow ⟨n, rfl⟩]; ring
  apply mul_left_cancel₀ (tprod_one_sub_ne_zero hq2)
  linear_combination (-(∏' n : ℕ, (1 + q ^ (n + 1)))) * hE_split - hE2

private lemma chi_mul_chi_neg_mul_chiEven {q : ℝ} (hq : |q| < 1) :
    chi q * chi (-q) * chiEven q = 1 := by
  have hall := multipliable_one_add_all hq
  have hsplit : ∏' n : ℕ, (1 + q ^ (n + 1)) = chiEven q * chi q := by
    have hev : Multipliable (fun n : ℕ => 1 + q ^ (2 * n + 1)) := multipliable_one_add_odd hq
    have hod : Multipliable (fun n : ℕ => 1 + q ^ (2 * (n + 1))) := multipliable_one_add_even hq
    have hsp := prod_split_mod_two hall hev
      (by simpa only [show ∀ n, 2 * n + 1 + 1 = 2 * (n + 1) by omega] using hod)
    dsimp only [chiEven, chi]
    rw [hsp, mul_comm]
    congr 1
  have he := euler_one_add_all_eq_chi_neg_inv hq
  rw [hsplit] at he
  linear_combination he

private lemma E_div_E_sq_eq {q : ℝ} (hq : |q| < 1) :
    E q / E (q ^ 2) = chi (-q) := by
  have h1 := euler_one_add_all_eq_chi_neg_inv hq
  have hall := multipliable_one_add_all hq
  have hm := (multipliable_one_sub_all hq).hasProd.mul hall.hasProd
  have heq : (fun n : ℕ => (1 - q ^ (n + 1)) * (1 + q ^ (n + 1))) =
      fun n => 1 - (q ^ 2) ^ (n + 1) := by
    ext n; rw [← pow_mul]; ring
  rw [heq] at hm
  have hE2 : E (q ^ 2) = E q * ∏' n : ℕ, (1 + q ^ (n + 1)) := hm.tprod_eq
  have hE2_ne : E (q ^ 2) ≠ 0 :=
    tprod_one_sub_ne_zero (by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq (by norm_num))
  rw [div_eq_iff hE2_ne]
  calc E q = E q * ((∏' n : ℕ, (1 + q ^ (n + 1))) * chi (-q)) := by rw [h1, mul_one]
    _ = (E q * ∏' n : ℕ, (1 + q ^ (n + 1))) * chi (-q) := by ring
    _ = chi (-q) * E (q ^ 2) := by rw [← hE2, mul_comm]

/-! ### Part 2: Power Series Convergence of `OMA.S_oeis_a134972.a` at `q₀ = exp(-π)` -/

private noncomputable def geoPS (c : ℝ) (m : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => if m ∣ k then c ^ (k / m) else 0

private lemma geoPS_eq_inv {c : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    (1 + PowerSeries.C (-c) * PowerSeries.X ^ m)⁻¹ = geoPS c m := by
  let u : PowerSeries ℝ := 1 + PowerSeries.C (-c) * PowerSeries.X ^ m
  have hu : PowerSeries.constantCoeff u ≠ 0 := by
    dsimp only [u]
    rw [map_add, map_one, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (by omega), mul_zero, add_zero]
    exact one_ne_zero
  have hmul : u * geoPS c m = 1 := by
    ext k
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
    have hcoeff_u : ∀ j : ℕ, u.coeff j =
        (if j = 0 then (1 : ℝ) else 0) + (if j = m then -c else 0) := by
      intro j
      dsimp only [u]
      rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow]
    have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        u.coeff p.1 * (geoPS c m).coeff p.2 =
          (if p.1 = 0 then (geoPS c m).coeff p.2 else 0) +
          (if p.1 = m then -c * (geoPS c m).coeff p.2 else 0) := by
      intro p _
      rw [hcoeff_u p.1]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hs1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        (if p.1 = 0 then (geoPS c m).coeff p.2 else 0) = (geoPS c m).coeff k := by
      rw [Finset.sum_eq_single (0, k)]
      · simp
      · intro p hp hne
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [if_neg (fun h0 => hne (by ext <;> omega))]
      · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) h
    have hs2 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        (if p.1 = m then -c * (geoPS c m).coeff p.2 else 0) =
        if m ≤ k then -c * (geoPS c m).coeff (k - m) else 0 := by
      by_cases hmk : m ≤ k
      · rw [if_pos hmk, Finset.sum_eq_single (m, k - m)]
        · simp
        · intro p hp hne
          have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          rw [if_neg (fun h0 => hne (by ext <;> omega))]
        · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) h
      · rw [if_neg hmk]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [if_neg (by omega)]
    rw [hs1, hs2]
    dsimp only [geoPS]
    simp only [PowerSeries.coeff_mk]
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos (Nat.dvd_zero m), Nat.zero_div, pow_zero, if_neg (by omega), add_zero, if_pos rfl]
    · rw [if_neg hk0]
      by_cases hmk : m ≤ k
      · rw [if_pos hmk]
        by_cases hdvd : m ∣ k
        · obtain ⟨q, rfl⟩ := hdvd
          have hq1 : 1 ≤ q := by
            rcases q with _ | q'
            · simp at hk0
            · omega
          have hdvd2 : m ∣ m * q - m := ⟨q - 1, by rw [Nat.mul_sub_left_distrib, mul_one]⟩
          rw [if_pos (dvd_mul_right m q), if_pos hdvd2,
            Nat.mul_div_cancel_left q hm,
            show (m * q - m) / m = q - 1 by
              rw [show m * q - m = m * (q - 1) by rw [Nat.mul_sub_left_distrib, mul_one]]
              exact Nat.mul_div_cancel_left (q - 1) hm,
            show c ^ q = c * c ^ (q - 1) by
              calc c ^ q = c ^ ((q - 1) + 1) := by congr 1; omega
                _ = c * c ^ (q - 1) := pow_succ' c (q - 1)]
          ring
        · have hndvd2 : ¬ m ∣ k - m := by
            rintro ⟨q, hq⟩
            exact hdvd ⟨q + 1, by rw [mul_add, mul_one]; omega⟩
          rw [if_neg hdvd, if_neg hndvd2, mul_zero, add_zero]
      · rw [if_neg hmk, add_zero, if_neg (fun h => hmk (Nat.le_of_dvd (by omega) h))]
  calc u⁻¹ = u⁻¹ * (u * geoPS c m) := by rw [hmul, mul_one]
    _ = (u⁻¹ * u) * geoPS c m := (mul_assoc _ _ _).symm
    _ = geoPS c m := by rw [PowerSeries.inv_mul_cancel _ hu, one_mul]

private lemma geoPS_hasSum {c q : ℝ} {m : ℕ} (hm : 1 ≤ m) (hc : |c| ≤ 1) (hq : |q| < 1) :
    HasSum (fun k : ℕ => (geoPS c m).coeff k * q ^ k) ((1 - c * q ^ m)⁻¹) := by
  have hcq : |c * q ^ m| < 1 := by
    rw [abs_mul, abs_pow]
    have hqm : |q| ^ m < 1 := pow_lt_one₀ (abs_nonneg q) hq (by omega)
    calc |c| * |q| ^ m ≤ 1 * |q| ^ m := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = |q| ^ m := one_mul _
      _ < 1 := hqm
  have hgeom := hasSum_geometric_of_abs_lt_one hcq
  have hinj : Function.Injective (fun j : ℕ => m * j) := fun a b h => Nat.mul_left_cancel hm h
  rw [← hinj.hasSum_iff (f := fun k => (geoPS c m).coeff k * q ^ k)]
  · refine hgeom.congr_fun fun j => ?_
    dsimp only [Function.comp_apply, geoPS]
    rw [PowerSeries.coeff_mk, if_pos (dvd_mul_right m j), Nat.mul_div_cancel_left j hm,
      mul_pow, pow_mul]
  · intro k hk
    dsimp only [geoPS]
    rw [PowerSeries.coeff_mk, if_neg (fun ⟨j, hj⟩ => hk ⟨j, hj.symm⟩), zero_mul]

private lemma geoPS_norm_summable {c q : ℝ} {m : ℕ} (hm : 1 ≤ m) (hc : |c| ≤ 1) (hq : |q| < 1) :
    Summable (fun k : ℕ => ‖(geoPS c m).coeff k * q ^ k‖) := by
  have h1 := (geoPS_hasSum (c := 1) (q := |q|) (m := m) hm (by norm_num) (by simpa)).summable
  refine h1.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  dsimp only [geoPS]
  simp only [PowerSeries.coeff_mk]
  split_ifs with hd
  · rw [abs_pow, one_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg c) hc) (by positivity)
  · simp

private lemma hasSum_cauchy_mul {f g : PowerSeries ℝ} {q A B : ℝ}
    (hf : HasSum (fun k => f.coeff k * q ^ k) A)
    (hf_n : Summable (fun k => ‖f.coeff k * q ^ k‖))
    (hg : HasSum (fun k => g.coeff k * q ^ k) B)
    (hg_n : Summable (fun k => ‖g.coeff k * q ^ k‖)) :
    HasSum (fun k => (f * g).coeff k * q ^ k) (A * B) ∧
    Summable (fun k => ‖(f * g).coeff k * q ^ k‖) := by
  have hanti_eq : ∀ k : ℕ,
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        (f.coeff p.1 * q ^ p.1) * (g.coeff p.2 * q ^ p.2)) =
      (f * g).coeff k * q ^ k := by
    intro k
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]; ring
  have hanti_sum : Summable (fun k : ℕ => (f * g).coeff k * q ^ k) :=
    (summable_sum_mul_antidiagonal_of_summable_norm' hf_n hf.summable hg_n hg.summable).congr
      hanti_eq
  have htsum_eq : A * B = ∑' k : ℕ, (f * g).coeff k * q ^ k := by
    rw [← hf.tsum_eq, ← hg.tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_n hg_n]
    exact tsum_congr hanti_eq
  have hnorm_main : Summable (fun k => ‖(f * g).coeff k * q ^ k‖) :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hf_n hg_n).congr fun k =>
      congrArg norm (hanti_eq k)
  exact ⟨htsum_eq ▸ hanti_sum.hasSum, hnorm_main⟩

private lemma one_add_X_pow_hasSum (m : ℕ) (hm : 1 ≤ m) (q : ℝ) :
    HasSum (fun k : ℕ => ((1 + PowerSeries.X ^ m : PowerSeries ℝ).coeff k) * q ^ k)
      (1 + q ^ m) ∧
    Summable (fun k : ℕ => ‖((1 + PowerSeries.X ^ m : PowerSeries ℝ).coeff k) * q ^ k‖) := by
  have hf : ∀ k : ℕ, ((1 + PowerSeries.X ^ m : PowerSeries ℝ).coeff k) * q ^ k =
      (if k = 0 then (1 : ℝ) else 0) + (if k = m then q ^ m else 0) := by
    intro k
    rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    by_cases h0 : k = 0 <;> by_cases h1 : k = m
    · omega
    · subst h0; simp [h1]
    · subst h1; simp [h0]
    · simp [h0, h1]
  simp_rw [hf]
  have h1 : HasSum (fun k : ℕ => if k = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
  have h2 : HasSum (fun k : ℕ => if k = m then q ^ m else 0) (q ^ m) := hasSum_ite_eq m (q ^ m)
  have h2_abs : HasSum (fun k : ℕ => if k = m then |q ^ m| else 0) |q ^ m| :=
    hasSum_ite_eq m |q ^ m|
  refine ⟨h1.add h2, ?_⟩
  refine (h1.summable.add h2_abs.summable).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun k => ?_
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> split_ifs <;> simp

private lemma coeff_map_inv_one_add_X_pow (m : ℕ) (hm : 1 ≤ m) :
    PowerSeries.map (Rat.castHom ℝ) (1 + (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹ =
      (1 + (PowerSeries.X : PowerSeries ℝ) ^ m)⁻¹ := by
  let uQ : PowerSeries ℚ := 1 + PowerSeries.X ^ m
  let uR : PowerSeries ℝ := 1 + PowerSeries.X ^ m
  have huQ : PowerSeries.constantCoeff uQ ≠ 0 := by
    dsimp only [uQ]
    rw [map_add, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), add_zero]
    exact one_ne_zero
  have huR : PowerSeries.constantCoeff uR ≠ 0 := by
    dsimp only [uR]
    rw [map_add, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), add_zero]
    exact one_ne_zero
  have hmap : PowerSeries.map (Rat.castHom ℝ) uQ = uR := by
    ext k
    dsimp only [uQ, uR]
    simp
  have h1 := congrArg (PowerSeries.map (Rat.castHom ℝ)) (PowerSeries.mul_inv_cancel _ huQ)
  rw [map_mul, map_one, hmap] at h1
  calc PowerSeries.map (Rat.castHom ℝ) uQ⁻¹
      = (uR⁻¹ * uR) * PowerSeries.map (Rat.castHom ℝ) uQ⁻¹ := by
        rw [PowerSeries.inv_mul_cancel _ huR, one_mul]
    _ = uR⁻¹ * (uR * PowerSeries.map (Rat.castHom ℝ) uQ⁻¹) := mul_assoc _ _ _
    _ = uR⁻¹ := by rw [h1, mul_one]

private lemma coeff_add_factor_stable {m k : ℕ} (hm : k < m) (f : PowerSeries ℝ) :
    (f * (1 + PowerSeries.X ^ m)).coeff k = f.coeff k := by
  rw [mul_add, mul_one, map_add, PowerSeries.coeff_mul_X_pow', if_neg (by omega), add_zero]

private lemma coeff_inv_factor_stable {m k : ℕ} (hm : k < m) (f : PowerSeries ℝ) (c : ℝ) :
    (f * geoPS c m).coeff k = f.coeff k := by
  rw [PowerSeries.coeff_mul]
  have hsingle : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k, p ≠ (k, 0) →
      f.coeff p.1 * (geoPS c m).coeff p.2 = 0 := by
    intro p hp hne
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp2_pos : 0 < p.2 := by
      by_contra h0
      apply hne; ext <;> omega
    dsimp only [geoPS]
    rw [PowerSeries.coeff_mk, if_neg (Nat.not_dvd_of_pos_of_lt hp2_pos (by omega)), mul_zero]
  rw [Finset.sum_eq_single (k, 0) hsingle
    (fun h => absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) h)]
  dsimp only [geoPS]
  rw [PowerSeries.coeff_mk, if_pos (Nat.dvd_zero m), Nat.zero_div, pow_zero, mul_one]

private noncomputable def oddProdPS (M : ℕ) : PowerSeries ℝ :=
  ∏ n ∈ Finset.range M, (1 + (PowerSeries.X : PowerSeries ℝ) ^ (2 * n + 1))

private noncomputable def geoProdPS (c : ℝ) (M : ℕ) : PowerSeries ℝ :=
  ∏ n ∈ Finset.range M, geoPS c (5 * (2 * n + 1))

private noncomputable def prodPS (c : ℝ) (M : ℕ) : PowerSeries ℝ :=
  oddProdPS M ^ 5 * geoProdPS c M

private lemma hasSum_one_pow (q : ℝ) :
    HasSum (fun k : ℕ => (1 : PowerSeries ℝ).coeff k * q ^ k) 1 ∧
    Summable (fun k : ℕ => ‖(1 : PowerSeries ℝ).coeff k * q ^ k‖) := by
  have hf : ∀ k : ℕ, (1 : PowerSeries ℝ).coeff k * q ^ k =
      if k = 0 then (1 : ℝ) else 0 := by
    intro k; rw [PowerSeries.coeff_one]
    split_ifs with hk
    · subst hk; simp
    · simp
  simp_rw [hf]
  have h1 : HasSum (fun k : ℕ => if k = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
  refine ⟨h1, h1.summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_⟩
  rw [Real.norm_eq_abs]
  split_ifs <;> simp

private lemma hasSum_cauchy_pow {f : PowerSeries ℝ} {q A : ℝ}
    (hf : HasSum (fun k => f.coeff k * q ^ k) A)
    (hf_n : Summable (fun k => ‖f.coeff k * q ^ k‖)) (n : ℕ) :
    HasSum (fun k => (f ^ n).coeff k * q ^ k) (A ^ n) ∧
    Summable (fun k => ‖(f ^ n).coeff k * q ^ k‖) := by
  induction n with
  | zero => simp only [pow_zero]; exact hasSum_one_pow q
  | succ n ih => simp only [pow_succ]; exact hasSum_cauchy_mul ih.1 ih.2 hf hf_n

private lemma oddProdPS_hasSum (q : ℝ) (M : ℕ) :
    HasSum (fun k => (oddProdPS M).coeff k * q ^ k)
      (∏ n ∈ Finset.range M, (1 + q ^ (2 * n + 1))) ∧
    Summable (fun k => ‖(oddProdPS M).coeff k * q ^ k‖) := by
  induction M with
  | zero =>
    simp only [oddProdPS, Finset.range_zero, Finset.prod_empty]
    exact hasSum_one_pow q
  | succ M ih =>
    dsimp only [oddProdPS] at ih ⊢
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hf := one_add_X_pow_hasSum (2 * M + 1) (by omega) q
    exact hasSum_cauchy_mul ih.1 ih.2 hf.1 hf.2

private lemma geoProdPS_hasSum {c q : ℝ} (hc : |c| ≤ 1) (hq : |q| < 1) (M : ℕ) :
    HasSum (fun k => (geoProdPS c M).coeff k * q ^ k)
      (∏ n ∈ Finset.range M, (1 - c * q ^ (5 * (2 * n + 1)))⁻¹) ∧
    Summable (fun k => ‖(geoProdPS c M).coeff k * q ^ k‖) := by
  induction M with
  | zero =>
    simp only [geoProdPS, Finset.range_zero, Finset.prod_empty]
    exact hasSum_one_pow q
  | succ M ih =>
    dsimp only [geoProdPS] at ih ⊢
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hg := geoPS_hasSum (c := c) (q := q) (m := 5 * (2 * M + 1)) (by omega) hc hq
    have hgn := geoPS_norm_summable (c := c) (q := q) (m := 5 * (2 * M + 1)) (by omega) hc hq
    exact hasSum_cauchy_mul ih.1 ih.2 hg hgn

private lemma prodPS_neg_hasSum {q : ℝ} (hq : |q| < 1) (M : ℕ) :
    HasSum (fun k => (prodPS (-1) M).coeff k * q ^ k)
      ((∏ n ∈ Finset.range M, (1 + q ^ (2 * n + 1))) ^ 5 *
        ∏ n ∈ Finset.range M, (1 + q ^ (5 * (2 * n + 1)))⁻¹) ∧
    Summable (fun k => ‖(prodPS (-1) M).coeff k * q ^ k‖) := by
  have hA := oddProdPS_hasSum q M
  have hA5 := hasSum_cauchy_pow hA.1 hA.2 5
  have hB := geoProdPS_hasSum (c := -1) (q := q) (by norm_num) hq M
  simp only [neg_one_mul, sub_neg_eq_add] at hB
  exact hasSum_cauchy_mul hA5.1 hA5.2 hB.1 hB.2

private lemma prodPS_pos_hasSum {q : ℝ} (hq : |q| < 1) (M : ℕ) :
    HasSum (fun k => (prodPS 1 M).coeff k * q ^ k)
      ((∏ n ∈ Finset.range M, (1 + q ^ (2 * n + 1))) ^ 5 *
        ∏ n ∈ Finset.range M, (1 - q ^ (5 * (2 * n + 1)))⁻¹) := by
  have hA := oddProdPS_hasSum q M
  have hA5 := hasSum_cauchy_pow hA.1 hA.2 5
  have hB := geoProdPS_hasSum (c := 1) (q := q) (by norm_num) hq M
  simp only [one_mul] at hB
  exact (hasSum_cauchy_mul hA5.1 hA5.2 hB.1 hB.2).1

private lemma coeff_mul_add_pow_stable {m k : ℕ} (hm : k < m) (s : ℕ) (g : PowerSeries ℝ) :
    (g * (1 + PowerSeries.X ^ m) ^ s).coeff k = g.coeff k := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ, ← mul_assoc, coeff_add_factor_stable hm, ih]

private lemma prodPS_step (c : ℝ) (m : ℕ) :
    prodPS c (m + 1) =
      prodPS c m * (1 + (PowerSeries.X : PowerSeries ℝ) ^ (2 * m + 1)) ^ 5 *
        geoPS c (5 * (2 * m + 1)) := by
  dsimp only [prodPS, oddProdPS, geoProdPS]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_pow]
  ring

private lemma prodPS_coeff_stable (c : ℝ) {M k : ℕ} (hkM : k < M) :
    (prodPS c M).coeff k = (prodPS c (k + 1)).coeff k := by
  have hsplit : M = (k + 1) + (M - (k + 1)) := by omega
  conv_lhs => rw [hsplit]
  induction (M - (k + 1)) with
  | zero => simp
  | succ r ih =>
    rw [← add_assoc, prodPS_step, coeff_inv_factor_stable (by omega),
      coeff_mul_add_pow_stable (by omega), ih]

private lemma coeff_prodPS_neg_eq_a {M k : ℕ} (hkM : k < M) :
    (prodPS (-1) M).coeff k = ((OMA.S_oeis_a134972.a k : ℚ) : ℝ) := by
  rw [prodPS_coeff_stable (-1) hkM]
  unfold OMA.S_oeis_a134972.a
  have hcast : ∀ f : PowerSeries ℚ,
      ((f.coeff k : ℚ) : ℝ) = (PowerSeries.map (Rat.castHom ℝ) f).coeff k := by
    intro f; simp
  rw [hcast, map_mul, map_pow, map_prod]
  let prodQ := ∏ n ∈ Finset.range (k + 1), (1 + (PowerSeries.X : PowerSeries ℚ) ^ (5 * (2 * n + 1)))
  let prodR := ∏ n ∈ Finset.range (k + 1), (1 + (PowerSeries.X : PowerSeries ℝ) ^ (5 * (2 * n + 1)))
  have hprod1 : (∏ n ∈ Finset.range (k + 1),
      PowerSeries.map (Rat.castHom ℝ) (1 + (PowerSeries.X : PowerSeries ℚ) ^ (2 * n + 1))) =
      oddProdPS (k + 1) := by
    refine Finset.prod_congr rfl fun n _ => ?_
    ext j; simp
  have hconstQ : PowerSeries.constantCoeff prodQ ≠ 0 := by
    dsimp only [prodQ]
    rw [map_prod, Finset.prod_eq_one fun n _ => by
      rw [map_add, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), add_zero]]
    exact one_ne_zero
  have hmap_prod : PowerSeries.map (Rat.castHom ℝ) prodQ = prodR := by
    dsimp only [prodQ, prodR]
    rw [map_prod]
    refine Finset.prod_congr rfl fun n _ => by ext j; simp
  have hmul_geo : prodR * geoProdPS (-1) (k + 1) = 1 := by
    dsimp only [prodR, geoProdPS]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun n _ => ?_
    have hg := geoPS_eq_inv (c := -1) (m := 5 * (2 * n + 1)) (by omega)
    rw [neg_neg, map_one, one_mul] at hg
    have hc : PowerSeries.constantCoeff (1 + (PowerSeries.X : PowerSeries ℝ) ^ (5 * (2 * n + 1))) ≠ 0 := by
      rw [map_add, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), add_zero]
      exact one_ne_zero
    rw [← hg, PowerSeries.mul_inv_cancel _ hc]
  have h1 := congrArg (PowerSeries.map (Rat.castHom ℝ)) (PowerSeries.inv_mul_cancel _ hconstQ)
  rw [map_mul, map_one, hmap_prod] at h1
  have hinv_prod : PowerSeries.map (Rat.castHom ℝ)
      (∏ n ∈ Finset.range (k + 1), (1 + (PowerSeries.X : PowerSeries ℚ) ^ (5 * (2 * n + 1))))⁻¹ =
      geoProdPS (-1) (k + 1) := by
    calc PowerSeries.map (Rat.castHom ℝ) prodQ⁻¹
        = (PowerSeries.map (Rat.castHom ℝ) prodQ⁻¹) * (prodR * geoProdPS (-1) (k + 1)) := by
          rw [hmul_geo, mul_one]
      _ = (PowerSeries.map (Rat.castHom ℝ) prodQ⁻¹ * prodR) * geoProdPS (-1) (k + 1) :=
          (mul_assoc _ _ _).symm
      _ = geoProdPS (-1) (k + 1) := by rw [h1, one_mul]
  dsimp only [prodPS]
  rw [hprod1, hinv_prod]

private lemma abs_coeff_mul_le {f₁ f₂ g₁ g₂ : PowerSeries ℝ}
    (h1 : ∀ j, |f₁.coeff j| ≤ g₁.coeff j) (h2 : ∀ j, |f₂.coeff j| ≤ g₂.coeff j) (j : ℕ) :
    |(f₁ * f₂).coeff j| ≤ (g₁ * g₂).coeff j := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (h1 p.1) (h2 p.2) (abs_nonneg _) (le_trans (abs_nonneg _) (h1 p.1))

private lemma coeff_nonneg_mul {f g : PowerSeries ℝ}
    (hf : ∀ j, 0 ≤ f.coeff j) (hg : ∀ j, 0 ≤ g.coeff j) (j : ℕ) :
    0 ≤ (f * g).coeff j := by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf p.1) (hg p.2)

private lemma coeff_nonneg_pow {f : PowerSeries ℝ} (hf : ∀ j, 0 ≤ f.coeff j) (s j : ℕ) :
    0 ≤ (f ^ s).coeff j := by
  induction s generalizing j with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | succ s ih =>
    rw [pow_succ]
    exact coeff_nonneg_mul ih hf j

private lemma coeff_oddProdPS_nonneg (M j : ℕ) : 0 ≤ (oddProdPS M).coeff j := by
  induction M generalizing j with
  | zero =>
    simp only [oddProdPS, Finset.range_zero, Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | succ M ih =>
    dsimp only [oddProdPS] at ih ⊢
    rw [Finset.prod_range_succ]
    refine coeff_nonneg_mul ih (fun j' => ?_) j
    rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    split_ifs <;> norm_num

private lemma abs_coeff_geoProdPS_le (M j : ℕ) :
    |(geoProdPS (-1) M).coeff j| ≤ (geoProdPS 1 M).coeff j := by
  induction M generalizing j with
  | zero =>
    simp only [geoProdPS, Finset.range_zero, Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | succ M ih =>
    dsimp only [geoProdPS] at ih ⊢
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    refine abs_coeff_mul_le ih (fun j' => ?_) j
    dsimp only [geoPS]
    simp only [PowerSeries.coeff_mk]
    split_ifs <;> simp

private lemma abs_coeff_prodPS_neg_le (M j : ℕ) :
    |(prodPS (-1) M).coeff j| ≤ (prodPS 1 M).coeff j :=
  abs_coeff_mul_le (fun j' => by
      rw [abs_of_nonneg (coeff_nonneg_pow (coeff_oddProdPS_nonneg M) 5 j')])
    (abs_coeff_geoProdPS_le M) j

private lemma coeff_prodPS_one_nonneg (M j : ℕ) : 0 ≤ (prodPS 1 M).coeff j :=
  (abs_nonneg _).trans (abs_coeff_prodPS_neg_le M j)

private lemma coeff_mul_add_nonneg_ge {g : PowerSeries ℝ} {r k : ℕ}
    (hg : ∀ j, 0 ≤ g.coeff j) : g.coeff k ≤ (g * (1 + PowerSeries.X ^ r)).coeff k := by
  rw [mul_add, mul_one, map_add, PowerSeries.coeff_mul_X_pow']
  split_ifs with h
  · linarith [hg (k - r)]
  · linarith

private lemma coeff_mul_add_pow_nonneg_ge {g : PowerSeries ℝ} {r k : ℕ}
    (hg : ∀ j, 0 ≤ g.coeff j) (s : ℕ) :
    (∀ j, 0 ≤ (g * (1 + PowerSeries.X ^ r) ^ s).coeff j) ∧
    g.coeff k ≤ (g * (1 + PowerSeries.X ^ r) ^ s).coeff k := by
  induction s with
  | zero => simpa using hg
  | succ s ih =>
    refine ⟨fun j => ?_, ?_⟩
    · rw [pow_succ, ← mul_assoc]
      refine coeff_nonneg_mul ih.1 (fun j' => ?_) j
      rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
      split_ifs <;> norm_num
    · rw [pow_succ, ← mul_assoc]
      exact ih.2.trans (coeff_mul_add_nonneg_ge ih.1)

private lemma coeff_mul_geoPS_one_ge {g : PowerSeries ℝ} {r k : ℕ}
    (hg : ∀ j, 0 ≤ g.coeff j) : g.coeff k ≤ (g * geoPS 1 r).coeff k := by
  rw [PowerSeries.coeff_mul]
  have hmem : (k, 0) ∈ Finset.HasAntidiagonal.antidiagonal k :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  have ht0 : g.coeff k = g.coeff k * (geoPS 1 r).coeff 0 := by
    dsimp only [geoPS]
    rw [PowerSeries.coeff_mk, if_pos (Nat.dvd_zero r), Nat.zero_div, pow_zero, mul_one]
  have hgeo_nn : ∀ j, 0 ≤ (geoPS 1 r).coeff j := by
    intro j; dsimp only [geoPS]; rw [PowerSeries.coeff_mk]; split_ifs <;> positivity
  rw [ht0]
  simpa using Finset.single_le_sum (f := fun p : ℕ × ℕ => g.coeff p.1 * (geoPS 1 r).coeff p.2)
    (fun p _ => mul_nonneg (hg p.1) (hgeo_nn p.2)) hmem

private lemma coeff_prodPS_one_mono {a b k : ℕ} (hab : a ≤ b) :
    (prodPS 1 a).coeff k ≤ (prodPS 1 b).coeff k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    refine (ih (by omega)).trans ?_
    rw [← add_assoc, prodPS_step]
    have h5 := coeff_mul_add_pow_nonneg_ge (r := 2 * (a + d) + 1) (k := k)
      (coeff_prodPS_one_nonneg (a + d)) 5
    exact h5.2.trans (coeff_mul_geoPS_one_ge h5.1)

private lemma multipliable_five_inv_neg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Multipliable (fun n : ℕ => (1 - q ^ (5 * (2 * n + 1)))⁻¹) := by
  have hinv_eq : ∀ n : ℕ, (1 - q ^ (5 * (2 * n + 1)))⁻¹ =
      1 + q ^ (5 * (2 * n + 1)) / (1 - q ^ (5 * (2 * n + 1))) := by
    intro n
    have hne : 1 - q ^ (5 * (2 * n + 1)) ≠ 0 := by
      have : q ^ (5 * (2 * n + 1)) < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega)
      linarith
    field_simp [hne]; ring
  simp_rw [hinv_eq]
  refine multipliable_one_add_of_summable_norm ?_
  have hbd : 0 < 1 - q := by linarith
  have hs : Summable (fun n : ℕ => q ^ (5 * (2 * n + 1)) / (1 - q)) :=
    ((summable_geometric_of_lt_one (le_of_lt hq0) hq1).comp_injective
      (fun a b h => by omega)).div_const (1 - q)
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hq0 _)]
  have hden : 1 - q ≤ |1 - q ^ (5 * (2 * n + 1))| := by
    have hle : q ^ (5 * (2 * n + 1)) ≤ q :=
      pow_le_of_le_one (le_of_lt hq0) (le_of_lt hq1) (by omega)
    rw [abs_of_nonneg (by linarith)]; linarith
  exact div_le_div_of_nonneg_left (by positivity) hbd hden

private lemma multipliable_five_inv_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Multipliable (fun n : ℕ => (1 + q ^ (5 * (2 * n + 1)))⁻¹) := by
  have hinv_eq : ∀ n : ℕ, (1 + q ^ (5 * (2 * n + 1)))⁻¹ =
      1 + (-(q ^ (5 * (2 * n + 1)) / (1 + q ^ (5 * (2 * n + 1))))) := by
    intro n; have : 0 < 1 + q ^ (5 * (2 * n + 1)) := by positivity
    field_simp [ne_of_gt this]; ring
  simp_rw [hinv_eq]
  refine multipliable_one_add_of_summable_norm ?_
  have hs : Summable (fun n : ℕ => q ^ (5 * (2 * n + 1))) :=
    (summable_geometric_of_lt_one (le_of_lt hq0) hq1).comp_injective (fun a b h => by omega)
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos (pow_pos hq0 _)]
  have h1 : 1 ≤ |1 + q ^ (5 * (2 * n + 1))| := by
    rw [abs_of_nonneg (by positivity)]; linarith [pow_pos hq0 (5 * (2 * n + 1))]
  exact div_le_self (by positivity) h1

private lemma a_hasSum_chi_ratio :
    let q₀ := Real.exp (-Real.pi)
    HasSum (fun k : ℕ => ((OMA.S_oeis_a134972.a k : ℚ) : ℝ) * q₀ ^ k)
      (chi q₀ ^ 5 / chi (q₀ ^ 5)) := by
  intro q₀
  have hq0_pos : 0 < q₀ := q_exp_neg_pi_bounds.1
  have hq0_lt : q₀ < 1 := by linarith [q_exp_neg_pi_bounds.2]
  have hq0_abs : |q₀| < 1 := by rw [abs_of_pos hq0_pos]; exact hq0_lt
  have hq5_abs : |q₀ ^ 5| < 1 := by
    rw [abs_pow, abs_of_pos hq0_pos]; exact pow_lt_one₀ (le_of_lt hq0_pos) hq0_lt (by omega)
  have hm_odd : Multipliable (fun n : ℕ => 1 + q₀ ^ (2 * n + 1)) :=
    multipliable_one_add_odd hq0_abs
  have hm_5pos : Multipliable (fun n : ℕ => 1 + q₀ ^ (5 * (2 * n + 1))) := by
    have h5_eq : (fun n : ℕ => 1 + q₀ ^ (5 * (2 * n + 1))) =
        fun n => 1 + (q₀ ^ 5) ^ (2 * n + 1) := by
      ext n; rw [← pow_mul]
    rw [h5_eq]
    exact multipliable_one_add_odd hq5_abs
  have hm_5inv_neg := multipliable_five_inv_neg hq0_pos hq0_lt
  have hm_5inv_pos := multipliable_five_inv_pos hq0_pos hq0_lt
  let B : ℝ := chi q₀ ^ 5 * ∏' n : ℕ, (1 - q₀ ^ (5 * (2 * n + 1)))⁻¹
  have hP_le_B : ∀ M : ℕ,
      (∏ n ∈ Finset.range M, (1 + q₀ ^ (2 * n + 1))) ^ 5 *
        ∏ n ∈ Finset.range M, (1 - q₀ ^ (5 * (2 * n + 1)))⁻¹ ≤ B := by
    intro M
    have h1 : ∏ n ∈ Finset.range M, (1 + q₀ ^ (2 * n + 1)) ≤ chi q₀ := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hm_odd.hasProd.tendsto_prod_nat ?_
      refine Filter.eventually_atTop.mpr ⟨M, fun N hMN => ?_⟩
      dsimp only
      rw [show N = M + (N - M) by omega, Finset.prod_range_add]
      exact le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ => by positivity)
        (Finset.one_le_prod fun i _ => by
          have hqpow : 0 ≤ q₀ ^ (2 * (M + i) + 1) := by positivity
          linarith)
    have h2 : ∏ n ∈ Finset.range M, (1 - q₀ ^ (5 * (2 * n + 1)))⁻¹ ≤
        ∏' n : ℕ, (1 - q₀ ^ (5 * (2 * n + 1)))⁻¹ := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hm_5inv_neg.hasProd.tendsto_prod_nat ?_
      refine Filter.eventually_atTop.mpr ⟨M, fun N hMN => ?_⟩
      dsimp only
      rw [show N = M + (N - M) by omega, Finset.prod_range_add]
      refine le_mul_of_one_le_right (Finset.prod_nonneg fun n _ => by
        have : q₀ ^ (5 * (2 * n + 1)) < 1 := pow_lt_one₀ (le_of_lt hq0_pos) hq0_lt (by omega)
        exact inv_nonneg.mpr (by linarith))
        (Finset.one_le_prod fun i _ => ?_)
      have hpos : 0 < 1 - q₀ ^ (5 * (2 * (M + i) + 1)) := by
        have : q₀ ^ (5 * (2 * (M + i) + 1)) < 1 := pow_lt_one₀ (le_of_lt hq0_pos) hq0_lt (by omega)
        linarith
      rw [← one_div, one_le_div hpos]
      linarith [pow_pos hq0_pos (5 * (2 * (M + i) + 1))]
    have hnonneg1 : 0 ≤ ∏ n ∈ Finset.range M, (1 + q₀ ^ (2 * n + 1)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hnonneg2 : 0 ≤ ∏ n ∈ Finset.range M, (1 - q₀ ^ (5 * (2 * n + 1)))⁻¹ :=
      Finset.prod_nonneg fun n _ => by
        have : q₀ ^ (5 * (2 * n + 1)) < 1 := pow_lt_one₀ (le_of_lt hq0_pos) hq0_lt (by omega)
        exact inv_nonneg.mpr (by linarith)
    exact mul_le_mul (pow_le_pow_left₀ hnonneg1 h1 5) h2 hnonneg2
      (pow_nonneg (chi_pos (le_of_lt hq0_pos) hq0_lt).le 5)
  have ha_sum_norm : Summable (fun k : ℕ => (prodPS 1 (k + 1)).coeff k * q₀ ^ k) := by
    refine summable_of_sum_range_le (c := B)
      (fun k => mul_nonneg (coeff_prodPS_one_nonneg (k + 1) k) (by positivity)) fun N => ?_
    calc ∑ k ∈ Finset.range N, (prodPS 1 (k + 1)).coeff k * q₀ ^ k
        = ∑ k ∈ Finset.range N, (prodPS 1 (N + 1)).coeff k * q₀ ^ k :=
          Finset.sum_congr rfl fun k hk => by
            rw [prodPS_coeff_stable 1 (M := N + 1) (k := k) (by have := Finset.mem_range.mp hk; omega)]
      _ ≤ ∑' k : ℕ, (prodPS 1 (N + 1)).coeff k * q₀ ^ k :=
          (prodPS_pos_hasSum hq0_abs (N + 1)).summable.sum_le_tsum (Finset.range N) fun k _ =>
            mul_nonneg (coeff_prodPS_one_nonneg (N + 1) k) (by positivity)
      _ ≤ B := by
          rw [(prodPS_pos_hasSum hq0_abs (N + 1)).tsum_eq]
          exact hP_le_B (N + 1)
  have hF_dom : ∀ (M k : ℕ), ‖(prodPS (-1) M).coeff k * q₀ ^ k‖ ≤ (prodPS 1 (k + 1)).coeff k * q₀ ^ k := by
    intro M k
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hq0_pos]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rcases le_or_gt (k + 1) M with hle | hlt
    · rw [prodPS_coeff_stable (-1) (by omega)]
      exact abs_coeff_prodPS_neg_le (k + 1) k
    · exact (abs_coeff_prodPS_neg_le M k).trans (coeff_prodPS_one_mono (by omega))
  have ht_dom := tendsto_tsum_of_dominated_convergence (𝓕 := Filter.atTop)
    (g := fun k => ((OMA.S_oeis_a134972.a k : ℚ) : ℝ) * q₀ ^ k)
    ha_sum_norm (fun k => tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨k + 1,
      fun M hM => by dsimp only; rw [coeff_prodPS_neg_eq_a (by omega)]⟩))
    (Filter.Eventually.of_forall hF_dom)
  have hF_tsum : ∀ M : ℕ, ∑' k : ℕ, (prodPS (-1) M).coeff k * q₀ ^ k =
      (∏ n ∈ Finset.range M, (1 + q₀ ^ (2 * n + 1))) ^ 5 *
        ∏ n ∈ Finset.range M, (1 + q₀ ^ (5 * (2 * n + 1)))⁻¹ :=
    fun M => (prodPS_neg_hasSum hq0_abs M).1.tsum_eq
  simp_rw [hF_tsum] at ht_dom
  have hprod_lim : Filter.Tendsto (fun M : ℕ =>
      (∏ n ∈ Finset.range M, (1 + q₀ ^ (2 * n + 1))) ^ 5 *
        ∏ n ∈ Finset.range M, (1 + q₀ ^ (5 * (2 * n + 1)))⁻¹)
      Filter.atTop (nhds (chi q₀ ^ 5 / chi (q₀ ^ 5))) := by
    have h1 : Filter.Tendsto (fun M : ℕ => (∏ n ∈ Finset.range M, (1 + q₀ ^ (2 * n + 1))) ^ 5)
        Filter.atTop (nhds (chi q₀ ^ 5)) :=
      (hm_odd.hasProd.tendsto_prod_nat.pow 5)
    have h2_prod : (∏' n : ℕ, (1 + q₀ ^ (5 * (2 * n + 1)))⁻¹) = (chi (q₀ ^ 5))⁻¹ := by
      have hchi5 : chi (q₀ ^ 5) = ∏' n : ℕ, (1 + q₀ ^ (5 * (2 * n + 1))) := by
        dsimp only [chi]
        refine tprod_congr fun n => ?_
        rw [← pow_mul, mul_comm 5 (2 * n + 1)]
      have hmul := hm_5pos.hasProd.mul hm_5inv_pos.hasProd
      have h1_eq : (fun n : ℕ => (1 + q₀ ^ (5 * (2 * n + 1))) * (1 + q₀ ^ (5 * (2 * n + 1)))⁻¹) =
          fun _ => (1 : ℝ) := by
        ext n; exact mul_inv_cancel₀ (by positivity)
      rw [h1_eq] at hmul
      have heq1 := hmul.unique hasProd_one
      rw [← hchi5] at heq1
      exact eq_inv_of_mul_eq_one_right heq1
    have h2 : Filter.Tendsto (fun M : ℕ => ∏ n ∈ Finset.range M, (1 + q₀ ^ (5 * (2 * n + 1)))⁻¹)
        Filter.atTop (nhds ((chi (q₀ ^ 5))⁻¹)) := by
      rw [← h2_prod]
      exact hm_5inv_pos.hasProd.tendsto_prod_nat
    simpa only [div_eq_mul_inv] using h1.mul h2
  have htsum_eq : ∑' k : ℕ, ((OMA.S_oeis_a134972.a k : ℚ) : ℝ) * q₀ ^ k =
      chi q₀ ^ 5 / chi (q₀ ^ 5) :=
    tendsto_nhds_unique ht_dom hprod_lim
  have ha_summable : Summable (fun k : ℕ => ((OMA.S_oeis_a134972.a k : ℚ) : ℝ) * q₀ ^ k) := by
    refine ha_sum_norm.of_norm_bounded (g := fun k => (prodPS 1 (k + 1)).coeff k * q₀ ^ k) fun k => ?_
    have h := hF_dom (k + 1) k
    rwa [coeff_prodPS_neg_eq_a (by omega)] at h
  simpa only [← htsum_eq] using ha_summable.hasSum

/-! ### Part 3: Jacobi Triple Product and Product-Series Identities -/

private lemma theta_term_summable {q z : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hz : z ≠ 0) :
    Summable (fun k : ℤ => q ^ (k.natAbs ^ 2) * |z| ^ k) := by
  let r : ℝ := max |z| |z|⁻¹
  have hr_pos : 0 < r := lt_max_of_lt_left (abs_pos.mpr hz)
  have hle_r : ∀ k : ℤ, |z| ^ k ≤ r ^ k.natAbs := by
    intro k
    rcases Int.natAbs_eq k with hk | hk
    · rw [hk, zpow_natCast]
      exact pow_le_pow_left₀ (abs_nonneg z) (le_max_left _ _) _
    · conv_lhs => rw [hk]
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg z)) (le_max_right |z| |z|⁻¹) _
  obtain ⟨K, hK⟩ : ∃ K : ℕ, r * q ^ K ≤ 1 / 2 := by
    have hlim : Filter.Tendsto (fun n : ℕ => r * q ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hq0) hq1).const_mul r
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      (Metric.tendsto_nhds.mp hlim (1 / 2) (by norm_num))
    refine ⟨K, ?_⟩
    have h := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    linarith
  have hgeom : Summable (fun k : ℤ => (1 / 2 : ℝ) ^ k.natAbs) :=
    Summable.of_nat_of_neg (by simpa using summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
      (by simpa using summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
  have hdom : ∀ᶠ k : ℤ in Filter.cofinite,
      ‖q ^ (k.natAbs ^ 2) * |z| ^ k‖ ≤ (1 / 2 : ℝ) ^ k.natAbs := by
    refine Filter.eventually_cofinite.mpr ?_
    have hfin : Set.Finite {k : ℤ | k.natAbs < K} := by
      have : {k : ℤ | k.natAbs < K} ⊆ (Finset.Icc (-(K : ℤ)) (K : ℤ) : Set ℤ) := by
        intro k hk
        simp only [Finset.mem_coe, Finset.mem_Icc]
        change k.natAbs < K at hk
        omega
      exact (Finset.finite_toSet _).subset this
    refine hfin.subset fun k hk => ?_
    change ¬‖q ^ (k.natAbs ^ 2) * |z| ^ k‖ ≤ (1 / 2 : ℝ) ^ k.natAbs at hk
    rw [not_le] at hk
    change k.natAbs < K
    by_contra hge
    rw [not_lt] at hge
    have hk_sq : K * k.natAbs ≤ k.natAbs ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_right k.natAbs hge
    have hpow_le : q ^ (k.natAbs ^ 2) ≤ q ^ (K * k.natAbs) :=
      pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) hk_sq
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hk
    have htot : q ^ (k.natAbs ^ 2) * |z| ^ k ≤ (1 / 2 : ℝ) ^ k.natAbs := by
      calc q ^ (k.natAbs ^ 2) * |z| ^ k
          ≤ q ^ (K * k.natAbs) * r ^ k.natAbs := mul_le_mul hpow_le (hle_r k) (by positivity) (by positivity)
        _ = (r * q ^ K) ^ k.natAbs := by rw [pow_mul, mul_pow, mul_comm]
        _ ≤ (1 / 2 : ℝ) ^ k.natAbs := pow_le_pow_left₀ (by positivity) hK _
    linarith
  exact hgeom.of_norm_bounded_eventually hdom

private lemma jacobi_poly_func_eq' {q : ℝ} (hq0 : q ≠ 0) (N : ℕ) (hN : 1 ≤ N) :
    let P : Polynomial ℝ := ∏ n ∈ Finset.range N,
      (1 + Polynomial.C (q ^ (2 * n + 1)) * Polynomial.X) *
      (Polynomial.X + Polynomial.C (q ^ (2 * n + 1)))
    Polynomial.C q * (Polynomial.X + Polynomial.C (q ^ (2 * N - 1))) *
        (P.comp (Polynomial.C (q ^ 2) * Polynomial.X)) =
      Polynomial.C (q ^ (2 * N)) * (1 + Polynomial.C (q ^ (2 * N + 1)) * Polynomial.X) * P := by
  intro P
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hcomp : P.comp (Polynomial.C (q ^ 2) * Polynomial.X) =
      (∏ n ∈ Finset.range (N + 1), (1 + Polynomial.C (q ^ (2 * n + 3)) * Polynomial.X)) *
      (∏ n ∈ Finset.range (N + 1), (Polynomial.C (q ^ 2) * Polynomial.X + Polynomial.C (q ^ (2 * n + 1)))) := by
    dsimp only [P]
    rw [Polynomial.prod_comp]
    simp_rw [Polynomial.mul_comp]
    rw [Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun n _ => ?_
      rw [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul, ← pow_add,
        show 2 * n + 1 + 2 = 2 * n + 3 by omega]
    · refine Finset.prod_congr rfl fun n _ => ?_
      rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
  have hA : (1 + Polynomial.C q * Polynomial.X) *
      ∏ n ∈ Finset.range (N + 1), (1 + Polynomial.C (q ^ (2 * n + 3)) * Polynomial.X) =
      (1 + Polynomial.C (q ^ (2 * (N + 1) + 1)) * Polynomial.X) *
      ∏ n ∈ Finset.range (N + 1), (1 + Polynomial.C (q ^ (2 * n + 1)) * Polynomial.X) := by
    have h1 := Finset.prod_range_succ'
      (fun n => 1 + Polynomial.C (q ^ (2 * n + 1)) * Polynomial.X) (N + 1)
    have h2 := Finset.prod_range_succ
      (fun n => 1 + Polynomial.C (q ^ (2 * n + 1)) * Polynomial.X) (N + 1)
    simp only [mul_zero, zero_add, pow_one, show ∀ n, 2 * (n + 1) + 1 = 2 * n + 3 by omega] at h1
    rw [h1] at h2
    rw [mul_comm, h2, mul_comm]
  have hB : Polynomial.C q * (Polynomial.X + Polynomial.C (q ^ (2 * (N + 1) - 1))) *
      ∏ n ∈ Finset.range (N + 1), (Polynomial.C (q ^ 2) * Polynomial.X + Polynomial.C (q ^ (2 * n + 1))) =
      Polynomial.C (q ^ (2 * (N + 1))) * (1 + Polynomial.C q * Polynomial.X) *
      ∏ n ∈ Finset.range (N + 1), (Polynomial.X + Polynomial.C (q ^ (2 * n + 1))) := by
    have hfac : ∀ n ∈ Finset.range (N + 1),
        Polynomial.C (q ^ 2) * Polynomial.X + Polynomial.C (q ^ (2 * n + 1)) =
        Polynomial.C (q ^ 2) * (Polynomial.X + Polynomial.C (q ^ (2 * n) / q)) := by
      intro n _
      rw [mul_add, ← Polynomial.C_mul]
      congr 2
      field_simp [hq0]; ring
    have hfac' : ∏ n ∈ Finset.range (N + 1),
        (Polynomial.C (q ^ 2) * Polynomial.X + Polynomial.C (q ^ (2 * n + 1))) =
        Polynomial.C (q ^ (2 * (N + 1))) *
        ∏ n ∈ Finset.range (N + 1), (Polynomial.X + Polynomial.C (q ^ (2 * n) / q)) := by
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, ← Polynomial.C_pow, ← pow_mul, mul_comm 2 (N + 1)]
    rw [hfac']
    have hsplit1 : ∏ n ∈ Finset.range (N + 1), (Polynomial.X + Polynomial.C (q ^ (2 * n) / q)) =
        (Polynomial.X + Polynomial.C (q⁻¹)) *
        ∏ n ∈ Finset.range N, (Polynomial.X + Polynomial.C (q ^ (2 * n + 1))) := by
      rw [Finset.prod_range_succ', mul_comm _ (Polynomial.X + _)]
      congr 1
      · simp [one_div]
      · refine Finset.prod_congr rfl fun n _ => ?_
        congr 2
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ]
        field_simp [hq0]
    have hsplit2 : ∏ n ∈ Finset.range (N + 1), (Polynomial.X + Polynomial.C (q ^ (2 * n + 1))) =
        (Polynomial.X + Polynomial.C (q ^ (2 * (N + 1) - 1))) *
        ∏ n ∈ Finset.range N, (Polynomial.X + Polynomial.C (q ^ (2 * n + 1))) := by
      rw [Finset.prod_range_succ, mul_comm, show 2 * (N + 1) - 1 = 2 * N + 1 by omega]
    rw [hsplit1, hsplit2]
    have hqinv : Polynomial.C q * (Polynomial.X + Polynomial.C (q⁻¹)) = 1 + Polynomial.C q * Polynomial.X := by
      rw [mul_add, ← Polynomial.C_mul, mul_inv_cancel₀ hq0, map_one, add_comm]
    calc Polynomial.C q * (Polynomial.X + Polynomial.C (q ^ (2 * (N + 1) - 1))) *
          (Polynomial.C (q ^ (2 * (N + 1))) *
            ((Polynomial.X + Polynomial.C (q⁻¹)) *
              ∏ n ∈ Finset.range N, (Polynomial.X + Polynomial.C (q ^ (2 * n + 1)))))
        = Polynomial.C (q ^ (2 * (N + 1))) *
            (Polynomial.C q * (Polynomial.X + Polynomial.C (q⁻¹))) *
            ((Polynomial.X + Polynomial.C (q ^ (2 * (N + 1) - 1))) *
              ∏ n ∈ Finset.range N, (Polynomial.X + Polynomial.C (q ^ (2 * n + 1)))) := by ring
      _ = Polynomial.C (q ^ (2 * (N + 1))) * (1 + Polynomial.C q * Polynomial.X) *
            ((Polynomial.X + Polynomial.C (q ^ (2 * (N + 1) - 1))) *
              ∏ n ∈ Finset.range N, (Polynomial.X + Polynomial.C (q ^ (2 * n + 1)))) := by rw [hqinv]
  have hmul_1q : (1 + Polynomial.C q * Polynomial.X) ≠ 0 := by
    intro h
    have h0 := congrArg (fun p : Polynomial ℝ => p.coeff 0) h
    simp at h0
  apply mul_left_cancel₀ hmul_1q
  have hP_split : P = (∏ n ∈ Finset.range (N + 1), (1 + Polynomial.C (q ^ (2 * n + 1)) * Polynomial.X)) *
      ∏ n ∈ Finset.range (N + 1), (Polynomial.X + Polynomial.C (q ^ (2 * n + 1))) := by
    dsimp only [P]; rw [Finset.prod_mul_distrib]
  calc (1 + Polynomial.C q * Polynomial.X) *
        (Polynomial.C q * (Polynomial.X + Polynomial.C (q ^ (2 * (N + 1) - 1))) *
          P.comp (Polynomial.C (q ^ 2) * Polynomial.X))
      = ((1 + Polynomial.C q * Polynomial.X) *
          ∏ n ∈ Finset.range (N + 1), (1 + Polynomial.C (q ^ (2 * n + 3)) * Polynomial.X)) *
        (Polynomial.C q * (Polynomial.X + Polynomial.C (q ^ (2 * (N + 1) - 1))) *
          ∏ n ∈ Finset.range (N + 1), (Polynomial.C (q ^ 2) * Polynomial.X + Polynomial.C (q ^ (2 * n + 1)))) := by
        rw [hcomp]; ring
    _ = ((1 + Polynomial.C (q ^ (2 * (N + 1) + 1)) * Polynomial.X) *
          ∏ n ∈ Finset.range (N + 1), (1 + Polynomial.C (q ^ (2 * n + 1)) * Polynomial.X)) *
        (Polynomial.C (q ^ (2 * (N + 1))) * (1 + Polynomial.C q * Polynomial.X) *
          ∏ n ∈ Finset.range (N + 1), (Polynomial.X + Polynomial.C (q ^ (2 * n + 1)))) := by
        rw [hA, hB]
    _ = (1 + Polynomial.C q * Polynomial.X) *
        (Polynomial.C (q ^ (2 * (N + 1))) * (1 + Polynomial.C (q ^ (2 * (N + 1) + 1)) * Polynomial.X) * P) := by
        rw [hP_split]; ring

private noncomputable def E_fin (q : ℝ) (M : ℕ) : ℝ :=
  ∏ m ∈ Finset.range M, (1 - q ^ (2 * (m + 1)))

private lemma E_fin_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (M : ℕ) : 0 < E_fin q M := by
  refine Finset.prod_pos fun m _ => ?_
  have : q ^ (2 * (m + 1)) < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega)
  linarith

private lemma E_fin_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) : E_fin q M ≤ 1 := by
  refine Finset.prod_le_one (fun m _ => ?_) (fun m _ => ?_)
  · have : q ^ (2 * (m + 1)) ≤ 1 := pow_le_one₀ hq0 (le_of_lt hq1)
    linarith
  · have : 0 ≤ q ^ (2 * (m + 1)) := by positivity
    linarith

private lemma E_sq_le_E_fin {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) : E (q ^ 2) ≤ E_fin q M := by
  have hq2 : |q ^ 2| < 1 := by rw [abs_pow, abs_of_nonneg hq0]; nlinarith
  have hm := (multipliable_one_sub_all hq2).hasProd.tendsto_prod_nat
  have hEq : E_fin q M = ∏ m ∈ Finset.range M, (1 - (q ^ 2) ^ (m + 1)) := by
    dsimp only [E_fin]; refine Finset.prod_congr rfl fun m _ => ?_
    rw [← pow_mul]
  rw [hEq]
  refine le_of_tendsto_of_tendsto hm tendsto_const_nhds ?_
  refine Filter.eventually_atTop.mpr ⟨M, fun N hMN => ?_⟩
  dsimp only
  rw [show N = M + (N - M) by omega, Finset.prod_range_add]
  refine mul_le_of_le_one_right (Finset.prod_nonneg fun m _ => ?_) (Finset.prod_le_one (fun m _ => ?_) (fun m _ => ?_))
  · have : (q ^ 2) ^ (m + 1) ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith); linarith
  · have : (q ^ 2) ^ (M + m + 1) ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith); linarith
  · have : 0 ≤ (q ^ 2) ^ (M + m + 1) := by positivity
    linarith

private lemma E_fin_tendsto {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Filter.Tendsto (E_fin q) Filter.atTop (nhds (E (q ^ 2))) := by
  have hq2 : |q ^ 2| < 1 := by rw [abs_pow, abs_of_nonneg hq0]; nlinarith
  have hm := (multipliable_one_sub_all hq2).hasProd.tendsto_prod_nat
  refine hm.congr fun M => ?_
  dsimp only [E_fin]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [← pow_mul]

private lemma coeff_comp_C_mul_X (p : Polynomial ℝ) (c : ℝ) (j : ℕ) :
    (p.comp (Polynomial.C c * Polynomial.X)).coeff j = p.coeff j * c ^ j := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp [Polynomial.add_comp, ihp, ihq, add_mul]
  | monomial n a =>
    conv_lhs => rw [← Polynomial.C_mul_X_pow_eq_monomial]
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases h : j = n
    · subst h; simp
    · simp [h, Ne.symm h]

private lemma jacobi_triple_product {q z : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hz : z ≠ 0) :
    ∑' k : ℤ, q ^ (k.natAbs ^ 2) * z ^ k =
      E (q ^ 2) * ∏' n : ℕ, (1 + z * q ^ (2 * n + 1)) * (1 + z⁻¹ * q ^ (2 * n + 1)) := by
  let P : ℕ → Polynomial ℝ := fun N => ∏ n ∈ Finset.range N,
    (1 + Polynomial.C (q ^ (2 * n + 1)) * Polynomial.X) *
    (Polynomial.X + Polynomial.C (q ^ (2 * n + 1)))
  have hP_deg : ∀ N : ℕ, (P N).natDegree ≤ 2 * N := by
    intro N
    induction N with
    | zero => simp [P]
    | succ N ih =>
      dsimp only [P]
      rw [Finset.prod_range_succ]
      have h1 : ((1 + Polynomial.C (q ^ (2 * N + 1)) * Polynomial.X) *
          (Polynomial.X + Polynomial.C (q ^ (2 * N + 1)))).natDegree ≤ 2 := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        have ha : (1 + Polynomial.C (q ^ (2 * N + 1)) * Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans (by
            simpa only [Polynomial.natDegree_one, Nat.zero_max, pow_one] using
              Polynomial.natDegree_C_mul_X_pow_le (q ^ (2 * N + 1)) 1)
        have hb : (Polynomial.X + Polynomial.C (q ^ (2 * N + 1))).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans (by simp)
        omega
      exact (Polynomial.natDegree_mul_le).trans (by
        change (P N).natDegree + _ ≤ _
        omega)
  have hP_coeff0 : ∀ N : ℕ, (P N).coeff 0 = q ^ (N ^ 2) := by
    intro N
    induction N with
    | zero => simp [P]
    | succ N ih =>
      dsimp only [P]
      rw [Finset.prod_range_succ, Polynomial.mul_coeff_zero]
      have h0 : ((1 + Polynomial.C (q ^ (2 * N + 1)) * Polynomial.X) *
          (Polynomial.X + Polynomial.C (q ^ (2 * N + 1)))).coeff 0 = q ^ (2 * N + 1) := by
        rw [Polynomial.mul_coeff_zero, Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_one_zero, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
          Polynomial.coeff_C_zero]
        ring
      rw [ih, h0, ← pow_add, show N ^ 2 + (2 * N + 1) = (N + 1) ^ 2 by ring]
  have hP_coeff : ∀ (N j : ℕ), j ≤ 2 * N →
      (P N).coeff j = q ^ (((j : ℤ) - (N : ℤ)).natAbs ^ 2) *
        E_fin q (2 * N) / (E_fin q j * E_fin q (2 * N - j)) := by
    intro N j hj
    induction j with
    | zero =>
      rw [hP_coeff0 N]
      have hE0 : E_fin q 0 = 1 := by simp [E_fin]
      simp only [CharP.cast_eq_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast, Nat.sub_zero,
        hE0, one_mul]
      field_simp [ne_of_gt (E_fin_pos hq0 hq1 (2 * N))]
    | succ j ih =>
      have ih' := ih (by omega)
      have hfe := congrArg (fun r : Polynomial ℝ => r.coeff (j + 1))
        (jacobi_poly_func_eq' (ne_of_gt hq0) N (by omega))
      have hLHS : (Polynomial.C q * (Polynomial.X + Polynomial.C (q ^ (2 * N - 1))) *
          ((P N).comp (Polynomial.C (q ^ 2) * Polynomial.X))).coeff (j + 1) =
          q * ((P N).coeff j * q ^ (2 * j) +
            q ^ (2 * N - 1) * ((P N).coeff (j + 1) * q ^ (2 * (j + 1)))) := by
        rw [mul_assoc, Polynomial.coeff_C_mul, add_mul, Polynomial.coeff_add,
          Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
          coeff_comp_C_mul_X, coeff_comp_C_mul_X]
        simp only [← pow_mul]
      have hRHS : (Polynomial.C (q ^ (2 * N)) * (1 + Polynomial.C (q ^ (2 * N + 1)) * Polynomial.X) *
          P N).coeff (j + 1) =
          q ^ (2 * N) * ((P N).coeff (j + 1) + q ^ (2 * N + 1) * (P N).coeff j) := by
        rw [mul_assoc, Polynomial.coeff_C_mul, add_mul, one_mul, mul_assoc,
          Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      rw [hLHS, hRHS] at hfe
      have hN1 : 1 ≤ N := by omega
      have hrec : (P N).coeff (j + 1) * (q ^ (2 * N) * (1 - q ^ (2 * (j + 1)))) =
          (P N).coeff j * (q ^ (2 * j + 1) * (1 - q ^ (4 * N - 2 * j))) := by
        have h1 : q * q ^ (2 * N - 1) = q ^ (2 * N) := by
          rw [← pow_succ', show 2 * N - 1 + 1 = 2 * N by omega]
        have h2 : q * q ^ (2 * j) = q ^ (2 * j + 1) := by ring
        have h3 : q ^ (2 * N) * q ^ (2 * N + 1) = q ^ (2 * j + 1) * q ^ (4 * N - 2 * j) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        linear_combination -hfe + (P N).coeff (j + 1) * q ^ (2 * (j + 1)) * h1 +
          (P N).coeff j * h2 - (P N).coeff j * h3
      have hden1 : q ^ (2 * N) * (1 - q ^ (2 * (j + 1))) ≠ 0 := by
        have : q ^ (2 * (j + 1)) < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega)
        positivity
      have hE_j : E_fin q (j + 1) = E_fin q j * (1 - q ^ (2 * (j + 1))) := by
        dsimp only [E_fin]; rw [Finset.prod_range_succ]
      have hE_N : E_fin q (2 * N - j) = E_fin q (2 * N - (j + 1)) * (1 - q ^ (2 * (2 * N - j))) := by
        have heq : 2 * N - j = (2 * N - (j + 1)) + 1 := by omega
        conv_lhs => rw [heq, E_fin, Finset.prod_range_succ, ← heq]
        rfl
      have hpow_diff : q ^ ((((j + 1 : ℕ) : ℤ) - (N : ℤ)).natAbs ^ 2) * q ^ (2 * N) =
          q ^ (((j : ℤ) - (N : ℤ)).natAbs ^ 2) * q ^ (2 * j + 1) := by
        have hN_pow : (((j + 1 : ℕ) : ℤ) - (N : ℤ)).natAbs ^ 2 + 2 * N =
            ((j : ℤ) - (N : ℤ)).natAbs ^ 2 + (2 * j + 1) := by
          zify; simp only [sq_abs]; ring
        rw [← pow_add, ← pow_add, hN_pow]
      have h4N : 4 * N - 2 * j = 2 * (2 * N - j) := by omega
      apply mul_right_cancel₀ hden1
      rw [hrec, ih', hE_j, hE_N, h4N]
      have hE1 : E_fin q j ≠ 0 := ne_of_gt (E_fin_pos hq0 hq1 j)
      have hE2 : E_fin q (2 * N - (j + 1)) ≠ 0 := ne_of_gt (E_fin_pos hq0 hq1 _)
      have h1j : 1 - q ^ (2 * (j + 1)) ≠ 0 := by
        have : q ^ (2 * (j + 1)) < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega); linarith
      have h1N : 1 - q ^ (2 * (2 * N - j)) ≠ 0 := by
        have : q ^ (2 * (2 * N - j)) < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega); linarith
      field_simp [hE1, hE2, h1j, h1N]
      linear_combination -E_fin q (2 * N) * hpow_diff
  let c : ℕ → ℤ → ℝ := fun N k =>
    if hk : k.natAbs ≤ N then
      q ^ (k.natAbs ^ 2) * E_fin q (2 * N) / (E_fin q (N + k).toNat * E_fin q (N - k).toNat)
    else 0
  have hF_eq : ∀ N : ℕ,
      (∏ n ∈ Finset.range N, (1 + z * q ^ (2 * n + 1)) * (1 + z⁻¹ * q ^ (2 * n + 1))) =
        ∑' k : ℤ, c N k * z ^ k := by
    intro N
    have hP_eval : (P N).eval z = z ^ N *
        ∏ n ∈ Finset.range N, (1 + z * q ^ (2 * n + 1)) * (1 + z⁻¹ * q ^ (2 * n + 1)) := by
      dsimp only [P]
      rw [Polynomial.eval_prod]
      have hprod_z : ∏ n ∈ Finset.range N,
          ((1 + q ^ (2 * n + 1) * z) * (z + q ^ (2 * n + 1))) =
          z ^ N * ∏ n ∈ Finset.range N,
            (1 + z * q ^ (2 * n + 1)) * (1 + z⁻¹ * q ^ (2 * n + 1)) := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ, ih, pow_succ z N]
          have hstep : (1 + q ^ (2 * N + 1) * z) * (z + q ^ (2 * N + 1)) =
              z * ((1 + z * q ^ (2 * N + 1)) * (1 + z⁻¹ * q ^ (2 * N + 1))) := by
            field_simp [hz]
          rw [hstep]; ring
      rw [← hprod_z]
      refine Finset.prod_congr rfl fun n _ => by simp
    have hP_sum : (P N).eval z = ∑ j ∈ Finset.range (2 * N + 1), (P N).coeff j * z ^ j :=
      Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (hP_deg N) (Nat.lt_succ_self _)) z
    have htsum_fin : ∑' k : ℤ, c N k * z ^ k =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c N k * z ^ k := by
      refine tsum_eq_sum fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      dsimp only [c]
      rw [dif_neg (by omega), zero_mul]
    rw [htsum_fin]
    have hbij : ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c N k * z ^ k =
        z⁻¹ ^ N * ∑ j ∈ Finset.range (2 * N + 1), (P N).coeff j * z ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => ((N : ℤ) + k).toNat) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨(j : ℤ) - (N : ℤ), Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        dsimp only [c]
        rw [dif_pos (by omega), hP_coeff N ((N : ℤ) + k).toNat (by omega)]
        have h1 : (((N : ℤ) + k).toNat : ℤ) - (N : ℤ) = k := by omega
        have h2 : 2 * N - ((N : ℤ) + k).toNat = ((N : ℤ) - k).toNat := by omega
        rw [h1, h2]
        have hz_pow : z ^ k = z⁻¹ ^ N * z ^ ((N : ℤ) + k).toNat := by
          rw [← zpow_natCast, ← zpow_natCast, inv_zpow',
            show (((N : ℤ) + k).toNat : ℤ) = (N : ℤ) + k by omega,
            ← zpow_add₀ hz]
          congr 1; omega
        rw [hz_pow]; ring
    rw [hbij, ← hP_sum, hP_eval, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hz, one_pow, one_mul]
  let M : ℝ := 1 / E (q ^ 2) ^ 2
  have hE_pos : 0 < E (q ^ 2) :=
    tprod_one_sub_pos (by positivity) (by nlinarith)
  have hM_bound : Summable (fun k : ℤ => M * (q ^ (k.natAbs ^ 2) * |z| ^ k)) :=
    (theta_term_summable hq0 hq1 hz).mul_left M
  have hc_dom : ∀ N : ℕ, ∀ k : ℤ, ‖c N k * z ^ k‖ ≤ M * (q ^ (k.natAbs ^ 2) * |z| ^ k) := by
    intro N k
    dsimp only [c]
    split_ifs with hk
    · rw [Real.norm_eq_abs, abs_mul, abs_zpow, abs_div,
        abs_of_nonneg (mul_nonneg (by positivity) (le_trans (by positivity) (E_sq_le_E_fin (le_of_lt hq0) hq1 (2 * N)))),
        abs_of_pos (mul_pos (E_fin_pos hq0 hq1 _) (E_fin_pos hq0 hq1 _))]
      have hnum : E_fin q (2 * N) ≤ 1 := E_fin_le_one (le_of_lt hq0) hq1 (2 * N)
      have hden : E (q ^ 2) ^ 2 ≤ E_fin q ((N : ℤ) + k).toNat * E_fin q ((N : ℤ) - k).toNat := by
        rw [sq]
        exact mul_le_mul (E_sq_le_E_fin (le_of_lt hq0) hq1 _)
          (E_sq_le_E_fin (le_of_lt hq0) hq1 _) (le_of_lt hE_pos) (le_of_lt (E_fin_pos hq0 hq1 _))
      have hfrac : E_fin q (2 * N) / (E_fin q ((N : ℤ) + k).toNat * E_fin q ((N : ℤ) - k).toNat) ≤ M :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      have htot : q ^ (k.natAbs ^ 2) * E_fin q (2 * N) /
          (E_fin q ((N : ℤ) + k).toNat * E_fin q ((N : ℤ) - k).toNat) * |z| ^ k ≤
          M * (q ^ (k.natAbs ^ 2) * |z| ^ k) := by
        rw [mul_div_assoc]
        calc q ^ (k.natAbs ^ 2) * (E_fin q (2 * N) / (E_fin q ((N : ℤ) + k).toNat * E_fin q ((N : ℤ) - k).toNat)) * |z| ^ k
            ≤ q ^ (k.natAbs ^ 2) * M * |z| ^ k := by gcongr
          _ = M * (q ^ (k.natAbs ^ 2) * |z| ^ k) := by ring
      exact htot
    · rw [zero_mul, norm_zero]
      have : 0 ≤ M := by dsimp only [M]; positivity
      positivity
  have hc_lim : ∀ k : ℤ,
      Filter.Tendsto (fun N : ℕ => c N k * z ^ k) Filter.atTop
        (nhds ((q ^ (k.natAbs ^ 2) * z ^ k) / E (q ^ 2))) := by
    intro k
    have hE_lim := E_fin_tendsto (le_of_lt hq0) hq1
    have h1 : Filter.Tendsto (fun N : ℕ => E_fin q (2 * N)) Filter.atTop (nhds (E (q ^ 2))) :=
      hE_lim.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun _ hn => by omega⟩)
    have h2 : Filter.Tendsto (fun N : ℕ => E_fin q ((N : ℤ) + k).toNat) Filter.atTop (nhds (E (q ^ 2))) := by
      have hN : Filter.Tendsto (fun N : ℕ => ((N : ℤ) + k).toNat) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        refine ⟨b + k.natAbs, fun n hn => by omega⟩
      exact hE_lim.comp hN
    have h3 : Filter.Tendsto (fun N : ℕ => E_fin q ((N : ℤ) - k).toNat) Filter.atTop (nhds (E (q ^ 2))) := by
      have hN : Filter.Tendsto (fun N : ℕ => ((N : ℤ) - k).toNat) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        refine ⟨b + k.natAbs, fun n hn => by omega⟩
      exact hE_lim.comp hN
    have hrat : Filter.Tendsto (fun N : ℕ =>
        q ^ (k.natAbs ^ 2) * E_fin q (2 * N) /
          (E_fin q ((N : ℤ) + k).toNat * E_fin q ((N : ℤ) - k).toNat) * z ^ k)
        Filter.atTop (nhds (q ^ (k.natAbs ^ 2) * E (q ^ 2) / (E (q ^ 2) * E (q ^ 2)) * z ^ k)) :=
      (((tendsto_const_nhds.mul h1).div (h2.mul h3) (by positivity)).mul_const _)
    have heq_lim : q ^ (k.natAbs ^ 2) * E (q ^ 2) / (E (q ^ 2) * E (q ^ 2)) * z ^ k =
        (q ^ (k.natAbs ^ 2) * z ^ k) / E (q ^ 2) := by
      field_simp [ne_of_gt hE_pos]
    rw [heq_lim] at hrat
    refine hrat.congr' (Filter.eventually_atTop.mpr ⟨k.natAbs, fun N hN => ?_⟩)
    dsimp only [c]
    rw [dif_pos hN]
  have ht_dom := tendsto_tsum_of_dominated_convergence (𝓕 := Filter.atTop)
    hM_bound hc_lim (Filter.Eventually.of_forall hc_dom)
  simp_rw [← hF_eq] at ht_dom
  have hprod_mult : Multipliable (fun n : ℕ => (1 + z * q ^ (2 * n + 1)) * (1 + z⁻¹ * q ^ (2 * n + 1))) := by
    have hq_abs : |q| < 1 := by rw [abs_of_pos hq0]; exact hq1
    have h1 : Multipliable (fun n : ℕ => 1 + z * q ^ (2 * n + 1)) := by
      refine multipliable_one_add_of_summable_norm ?_
      have hs : Summable (fun n : ℕ => |z| * q ^ (2 * n + 1)) :=
        ((summable_geometric_of_lt_one (le_of_lt hq0) hq1).comp_injective
          (fun a b h => by omega)).mul_left |z|
      refine hs.congr fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hq0]
    have h2 : Multipliable (fun n : ℕ => 1 + z⁻¹ * q ^ (2 * n + 1)) := by
      refine multipliable_one_add_of_summable_norm ?_
      have hs : Summable (fun n : ℕ => |z⁻¹| * q ^ (2 * n + 1)) :=
        ((summable_geometric_of_lt_one (le_of_lt hq0) hq1).comp_injective
          (fun a b h => by omega)).mul_left |z⁻¹|
      refine hs.congr fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hq0]
    exact h1.mul h2
  have hlim_prod := tendsto_nhds_unique ht_dom hprod_mult.hasProd.tendsto_prod_nat
  rw [tsum_div_const] at hlim_prod
  exact (div_eq_iff (ne_of_gt hE_pos)).mp hlim_prod |>.trans (mul_comm _ _)

private lemma int_mul_succ_nonneg (k : ℤ) : 0 ≤ k * (k + 1) := by
  by_cases hk : 0 ≤ k
  · exact mul_nonneg hk (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private lemma int_toNat_mul_succ_eq (k : ℤ) :
    ((k * (k + 1)).toNat : ℤ) = ((k.natAbs ^ 2 : ℕ) : ℤ) + k := by
  have hk0 := int_mul_succ_nonneg k
  have hsq : ((k.natAbs ^ 2 : ℕ) : ℤ) = k ^ 2 := by exact_mod_cast Int.natAbs_sq k
  rw [Int.toNat_of_nonneg hk0, hsq]
  ring

private lemma int_two_mul_toNat_tri_add (k : ℤ) :
    ((2 * (k * (k + 1) / 2).toNat : ℕ) : ℤ) = ((k.natAbs ^ 2 : ℕ) : ℤ) + k := by
  have hk0 := int_mul_succ_nonneg k
  have hd : 2 ∣ k * (k + 1) := (Int.even_mul_succ_self k).two_dvd
  have hdiv0 : 0 ≤ k * (k + 1) / 2 := Int.ediv_nonneg hk0 (by norm_num)
  push_cast
  rw [Int.toNat_of_nonneg hdiv0, Int.mul_ediv_cancel' hd, sq_abs]
  ring

private lemma int_two_mul_toNat_tri_sub (k : ℤ) :
    ((2 * (k * (k - 1) / 2).toNat : ℕ) : ℤ) = ((k.natAbs ^ 2 : ℕ) : ℤ) - k := by
  have h := int_two_mul_toNat_tri_add (-k)
  have h1 : (-k) * (-k + 1) = k * (k - 1) := by ring
  have h2 : (-k).natAbs = k.natAbs := Int.natAbs_neg k
  rw [h1, h2] at h
  linarith

private lemma fAB_term_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℤ) :
    a ^ (k * (k + 1) / 2).toNat * b ^ (k * (k - 1) / 2).toNat =
      Real.sqrt (a * b) ^ (k.natAbs ^ 2) * Real.sqrt (a / b) ^ k := by
  have hpos_l : 0 < a ^ (k * (k + 1) / 2).toNat * b ^ (k * (k - 1) / 2).toNat := by positivity
  have hpos_r : 0 < Real.sqrt (a * b) ^ (k.natAbs ^ 2) * Real.sqrt (a / b) ^ k := by positivity
  rw [← sq_eq_sq₀ (le_of_lt hpos_l) (le_of_lt hpos_r)]
  have ha2 : (a ^ (k * (k + 1) / 2).toNat) ^ 2 = a ^ (k.natAbs ^ 2) * a ^ k := by
    rw [← pow_mul, mul_comm _ 2, ← zpow_natCast a, int_two_mul_toNat_tri_add k,
      zpow_add₀ (ne_of_gt ha), zpow_natCast]
  have hb2 : (b ^ (k * (k - 1) / 2).toNat) ^ 2 = b ^ (k.natAbs ^ 2) / b ^ k := by
    rw [← pow_mul, mul_comm _ 2, ← zpow_natCast b, int_two_mul_toNat_tri_sub k,
      zpow_sub₀ (ne_of_gt hb), zpow_natCast]
  have hq2 : (Real.sqrt (a * b) ^ (k.natAbs ^ 2)) ^ 2 = (a * b) ^ (k.natAbs ^ 2) := by
    rw [← pow_mul, mul_comm _ 2, pow_mul, Real.sq_sqrt (by positivity)]
  have hz2 : (Real.sqrt (a / b) ^ k) ^ 2 = (a / b) ^ k := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm k _, zpow_mul, zpow_natCast,
      Real.sq_sqrt (by positivity)]
  rw [mul_pow, mul_pow, ha2, hb2, hq2, hz2, div_zpow, mul_pow]
  field_simp [ne_of_gt (zpow_pos hb k)]

private lemma multipliable_one_add_pow_comp {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {g : ℕ → ℕ} (hg : Function.Injective g) :
    Multipliable (fun n : ℕ => 1 + q ^ g n) := by
  refine multipliable_one_add_of_summable_norm ?_
  have hs : Summable (fun n : ℕ => q ^ g n) :=
    (summable_geometric_of_lt_one (le_of_lt hq0) hq1).comp_injective hg
  exact hs.congr fun n => (Real.norm_of_nonneg (pow_nonneg (le_of_lt hq0) _)).symm

private lemma multipliable_one_add_mul_pow {c r : ℝ} (hc : 0 ≤ c) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Multipliable (fun n : ℕ => 1 + c * r ^ n) := by
  refine multipliable_one_add_of_summable_norm ?_
  have hs : Summable (fun n : ℕ => c * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left c
  exact hs.congr fun n => (Real.norm_of_nonneg (mul_nonneg hc (pow_nonneg hr0 n))).symm

private lemma theta3_prod {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    theta3 q = E (q ^ 2) * chi q ^ 2 := by
  have h := jacobi_triple_product hq0 hq1 one_ne_zero
  dsimp only [theta3]
  simp only [one_zpow, mul_one, inv_one, one_mul] at h
  rw [h]
  congr 1
  have hm := multipliable_one_add_odd (by rwa [abs_of_pos hq0] : |q| < 1)
  dsimp only [chi]
  rw [sq]
  exact (hm.hasProd.mul hm.hasProd).tprod_eq

private lemma theta4_prod {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    theta4 q = E (q ^ 2) * chi (-q) ^ 2 := by
  have h := jacobi_triple_product hq0 hq1 (by norm_num : (-1 : ℝ) ≠ 0)
  dsimp only [theta4]
  have heq : (fun k : ℤ => (-1 : ℝ) ^ k * q ^ (k.natAbs ^ 2)) =
      fun k : ℤ => q ^ (k.natAbs ^ 2) * (-1 : ℝ) ^ k := funext fun k => mul_comm _ _
  rw [heq, h]
  congr 1
  have hm := multipliable_one_add_odd (by simp [abs_of_pos hq0, hq1] : |-q| < 1)
  dsimp only [chi]
  rw [sq, ← (hm.hasProd.mul hm.hasProd).tprod_eq]
  refine tprod_congr fun n => ?_
  have hneg : (-q) ^ (2 * n + 1) = -(q ^ (2 * n + 1)) := by
    rw [pow_add, pow_one, pow_mul, neg_sq]; ring
  rw [inv_neg, inv_one, hneg]
  ring

private lemma theta2_prod {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    theta2 q = 2 * q ^ (1 / 4 : ℝ) * E (q ^ 2) * chiEven q ^ 2 := by
  have h := jacobi_triple_product hq0 hq1 (ne_of_gt hq0)
  have hsum_eq : (∑' k : ℤ, q ^ (k * (k + 1)).toNat) =
      ∑' k : ℤ, q ^ (k.natAbs ^ 2) * q ^ k := by
    refine tsum_congr fun k => ?_
    rw [← zpow_natCast, int_toNat_mul_succ_eq k, zpow_add₀ (ne_of_gt hq0), zpow_natCast]
  dsimp only [theta2]
  rw [hsum_eq, h]
  have hsplit : (∏' n : ℕ, (1 + q * q ^ (2 * n + 1)) * (1 + q⁻¹ * q ^ (2 * n + 1))) =
      2 * chiEven q ^ 2 := by
    have hq_abs : |q| < 1 := by rwa [abs_of_pos hq0]
    have h1 : Multipliable (fun n : ℕ => 1 + q * q ^ (2 * n + 1)) := by
      refine multipliable_one_add_of_summable_norm ?_
      have hs : Summable (fun n : ℕ => q * q ^ (2 * n + 1)) :=
        ((summable_geometric_of_lt_one (le_of_lt hq0) hq1).comp_injective
          (fun a b h => by omega)).mul_left q
      exact hs.congr fun n => (Real.norm_of_nonneg (by positivity)).symm
    have h2 : Multipliable (fun n : ℕ => 1 + q⁻¹ * q ^ (2 * n + 1)) := by
      refine multipliable_one_add_of_summable_norm ?_
      have hs : Summable (fun n : ℕ => q⁻¹ * q ^ (2 * n + 1)) :=
        ((summable_geometric_of_lt_one (le_of_lt hq0) hq1).comp_injective
          (fun a b h => by omega)).mul_left q⁻¹
      exact hs.congr fun n => (Real.norm_of_nonneg (by positivity)).symm
    rw [(h1.hasProd.mul h2.hasProd).tprod_eq]
    have h2_shift : (∏' n : ℕ, (1 + q⁻¹ * q ^ (2 * n + 1))) = 2 * chiEven q := by
      have hm_shift : Multipliable (fun n : ℕ => 1 + q⁻¹ * q ^ (2 * (n + 1) + 1)) := by
        refine (multipliable_one_add_even hq_abs).congr fun n => ?_
        congr 1
        rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hq0), one_mul]
      rw [tprod_eq_zero_mul' (f := fun n : ℕ => 1 + q⁻¹ * q ^ (2 * n + 1)) hm_shift]
      have h0 : (1 + q⁻¹ * q ^ (2 * 0 + 1)) = 2 := by
        simp [inv_mul_cancel₀ (ne_of_gt hq0)]; ring
      rw [h0]
      congr 1
      dsimp only [chiEven]
      refine tprod_congr fun n => ?_
      congr 1
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hq0), one_mul]
    have h1_eq : (∏' n : ℕ, (1 + q * q ^ (2 * n + 1))) = chiEven q := by
      dsimp only [chiEven]
      refine tprod_congr fun n => ?_
      congr 1
      rw [← pow_succ', show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
    rw [h1_eq, h2_shift]
    ring
  rw [hsplit]
  ring

private lemma chi_pow_six_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    chi q ^ 6 = 2 * q ^ (1 / 4 : ℝ) * theta3 q ^ 2 / (theta4 q * theta2 q) := by
  have hE2 := tprod_one_sub_pos (by positivity : 0 ≤ q ^ 2) (by nlinarith)
  have hchi := chi_pos (le_of_lt hq0) hq1
  have hchin := chi_neg_pos (le_of_lt hq0) hq1
  have hchie := chiEven_pos (le_of_lt hq0) hq1
  have hprod1 := chi_mul_chi_neg_mul_chiEven (by rwa [abs_of_pos hq0] : |q| < 1)
  rw [theta3_prod hq0 hq1, theta4_prod hq0 hq1, theta2_prod hq0 hq1]
  have hq4 : q ^ (1 / 4 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hq0 _)
  field_simp [ne_of_gt hE2, ne_of_gt hchin, ne_of_gt hchie, ne_of_gt hchi, hq4]
  have h1 : (chi q * chi (-q) * chiEven q) ^ 2 = 1 := by rw [hprod1, one_pow]
  calc chi q ^ 2 * chi (-q) ^ 2 * chiEven q ^ 2
      = (chi q * chi (-q) * chiEven q) ^ 2 := by ring
    _ = 1 := h1

private lemma fAB_eq_prod {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b < 1) :
    fAB a b = E (a * b) * ∏' n : ℕ, (1 + a * (a * b) ^ n) * (1 + b * (a * b) ^ n) := by
  let q := Real.sqrt (a * b)
  let z := Real.sqrt (a / b)
  have hq0 : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hq1 : q < 1 := Real.sqrt_lt' (by norm_num) |>.mpr (by simpa using hab)
  have hq2 : q ^ 2 = a * b := Real.sq_sqrt (by positivity)
  have hz_pos : 0 < z := Real.sqrt_pos.mpr (by positivity)
  have hqz : q * z = a := by
    dsimp only [q, z]
    rw [← Real.sqrt_mul (by positivity), show a * b * (a / b) = a ^ 2 by field_simp [ne_of_gt hb]]
    exact Real.sqrt_sq (le_of_lt ha)
  have hq_div_z : q * z⁻¹ = b := by
    dsimp only [q, z]
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
      show a * b * (a / b)⁻¹ = b ^ 2 by field_simp [ne_of_gt ha, ne_of_gt hb]]
    exact Real.sqrt_sq (le_of_lt hb)
  have h := jacobi_triple_product hq0 hq1 (ne_of_gt hz_pos)
  rw [hq2] at h
  have hsum_eq : fAB a b = ∑' k : ℤ, q ^ (k.natAbs ^ 2) * z ^ k := by
    dsimp only [fAB]
    exact tsum_congr fun k => fAB_term_eq ha hb k
  rw [hsum_eq, h]
  congr 1
  refine tprod_congr fun n => ?_
  rw [show z * q ^ (2 * n + 1) = (q * z) * (q ^ 2) ^ n by
    rw [pow_add, pow_one, pow_mul]; ring,
    show z⁻¹ * q ^ (2 * n + 1) = (q * z⁻¹) * (q ^ 2) ^ n by
    rw [pow_add, pow_one, pow_mul]; ring, hqz, hq_div_z, hq2]

private lemma fAB_odd_quintic_prod {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    fAB q (q ^ 9) * fAB (q ^ 3) (q ^ 7) = E (q ^ 10) ^ 2 * (chi q / chi (q ^ 5)) := by
  have h1 := fAB_eq_prod hq0 (pow_pos hq0 9) (by
    rw [← pow_succ', pow_lt_one_iff_of_nonneg (le_of_lt hq0) (by omega)]; exact hq1)
  have h2 := fAB_eq_prod (pow_pos hq0 3) (pow_pos hq0 7) (by
    rw [← pow_add]; exact pow_lt_one₀ (le_of_lt hq0) hq1 (by omega))
  rw [show q * q ^ 9 = q ^ 10 by ring] at h1
  rw [show q ^ 3 * q ^ 7 = q ^ 10 by ring] at h2
  rw [h1, h2]
  have hq10 : q ^ 10 < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega)
  have hprod_eq : (∏' n : ℕ, (1 + q * (q ^ 10) ^ n) * (1 + q ^ 9 * (q ^ 10) ^ n)) *
      (∏' n : ℕ, (1 + q ^ 3 * (q ^ 10) ^ n) * (1 + q ^ 7 * (q ^ 10) ^ n)) =
      chi q / chi (q ^ 5) := by
    have hq_abs : |q| < 1 := by rwa [abs_of_pos hq0]
    have hm_odd := multipliable_one_add_odd hq_abs
    have hsplit5 := prod_split_mod_five hm_odd
      (multipliable_one_add_pow_comp hq0 hq1 (fun a b h => by omega))
      (multipliable_one_add_pow_comp hq0 hq1 (fun a b h => by omega))
      (multipliable_one_add_pow_comp hq0 hq1 (fun a b h => by omega))
      (multipliable_one_add_pow_comp hq0 hq1 (fun a b h => by omega))
      (multipliable_one_add_pow_comp hq0 hq1 (fun a b h => by omega))
    have hchi5_pos := chi_pos (by positivity : 0 ≤ q ^ 5) (pow_lt_one₀ (le_of_lt hq0) hq1 (by omega))
    have hchi_eq : chi q =
        (∏' n : ℕ, (1 + q * (q ^ 10) ^ n)) *
        (∏' n : ℕ, (1 + q ^ 3 * (q ^ 10) ^ n)) *
        chi (q ^ 5) *
        (∏' n : ℕ, (1 + q ^ 7 * (q ^ 10) ^ n)) *
        (∏' n : ℕ, (1 + q ^ 9 * (q ^ 10) ^ n)) := by
      dsimp only [chi] at hsplit5 ⊢
      rw [hsplit5]
      congr 1; congr 1; congr 1; congr 1
      · refine tprod_congr fun n => ?_; congr 1; rw [← pow_mul, ← pow_succ']; ring_nf
      · refine tprod_congr fun n => ?_; congr 1; rw [← pow_mul, ← pow_add]; ring_nf
      · refine tprod_congr fun n => ?_; congr 1; rw [← pow_mul]; ring_nf
      · refine tprod_congr fun n => ?_; congr 1; rw [← pow_mul, ← pow_add]; ring_nf
      · refine tprod_congr fun n => ?_; congr 1; rw [← pow_mul, ← pow_add]; ring_nf
    have ha1 := multipliable_one_add_mul_pow (le_of_lt hq0) (by positivity) hq10
    have hb1 := multipliable_one_add_mul_pow (by positivity : 0 ≤ q ^ 9) (by positivity) hq10
    have ha2 := multipliable_one_add_mul_pow (by positivity : 0 ≤ q ^ 3) (by positivity) hq10
    have hb2 := multipliable_one_add_mul_pow (by positivity : 0 ≤ q ^ 7) (by positivity) hq10
    rw [(ha1.hasProd.mul hb1.hasProd).tprod_eq, (ha2.hasProd.mul hb2.hasProd).tprod_eq]
    rw [eq_div_iff (ne_of_gt hchi5_pos), hchi_eq]; ring
  calc (E (q ^ 10) * ∏' n : ℕ, (1 + q * (q ^ 10) ^ n) * (1 + q ^ 9 * (q ^ 10) ^ n)) *
        (E (q ^ 10) * ∏' n : ℕ, (1 + q ^ 3 * (q ^ 10) ^ n) * (1 + q ^ 7 * (q ^ 10) ^ n))
      = E (q ^ 10) ^ 2 * ((∏' n : ℕ, (1 + q * (q ^ 10) ^ n) * (1 + q ^ 9 * (q ^ 10) ^ n)) *
          (∏' n : ℕ, (1 + q ^ 3 * (q ^ 10) ^ n) * (1 + q ^ 7 * (q ^ 10) ^ n))) := by ring
    _ = E (q ^ 10) ^ 2 * (chi q / chi (q ^ 5)) := by rw [hprod_eq]

private lemma fAB_all_quintic_prod {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    fAB x (x ^ 4) * fAB (x ^ 2) (x ^ 3) = E (x ^ 5) ^ 2 * (chi (- (x ^ 5)) / chi (-x)) := by
  have h1 := fAB_eq_prod hx0 (pow_pos hx0 4) (by
    rw [← pow_succ', pow_lt_one_iff_of_nonneg (le_of_lt hx0) (by omega)]; exact hx1)
  have h2 := fAB_eq_prod (pow_pos hx0 2) (pow_pos hx0 3) (by
    rw [← pow_add]; exact pow_lt_one₀ (le_of_lt hx0) hx1 (by omega))
  rw [show x * x ^ 4 = x ^ 5 by ring] at h1
  rw [show x ^ 2 * x ^ 3 = x ^ 5 by ring] at h2
  rw [h1, h2]
  have hx5 : x ^ 5 < 1 := pow_lt_one₀ (le_of_lt hx0) hx1 (by omega)
  have hprod_eq : (∏' n : ℕ, (1 + x * (x ^ 5) ^ n) * (1 + x ^ 4 * (x ^ 5) ^ n)) *
      (∏' n : ℕ, (1 + x ^ 2 * (x ^ 5) ^ n) * (1 + x ^ 3 * (x ^ 5) ^ n)) =
      chi (- (x ^ 5)) / chi (-x) := by
    have hall := multipliable_one_add_all (by rwa [abs_of_pos hx0] : |x| < 1)
    have hsplit5 := prod_split_mod_five hall
      (multipliable_one_add_pow_comp hx0 hx1 (fun a b h => by omega))
      (multipliable_one_add_pow_comp hx0 hx1 (fun a b h => by omega))
      (multipliable_one_add_pow_comp hx0 hx1 (fun a b h => by omega))
      (multipliable_one_add_pow_comp hx0 hx1 (fun a b h => by omega))
      (multipliable_one_add_pow_comp hx0 hx1 (fun a b h => by omega))
    have ha1 := multipliable_one_add_mul_pow (le_of_lt hx0) (by positivity) hx5
    have hb1 := multipliable_one_add_mul_pow (by positivity : 0 ≤ x ^ 4) (by positivity) hx5
    have ha2 := multipliable_one_add_mul_pow (by positivity : 0 ≤ x ^ 2) (by positivity) hx5
    have hb2 := multipliable_one_add_mul_pow (by positivity : 0 ≤ x ^ 3) (by positivity) hx5
    rw [(ha1.hasProd.mul hb1.hasProd).tprod_eq, (ha2.hasProd.mul hb2.hasProd).tprod_eq]
    have he1 := euler_one_add_all_eq_chi_neg_inv (by rwa [abs_of_pos hx0] : |x| < 1)
    have he5 := euler_one_add_all_eq_chi_neg_inv (by rw [abs_of_pos (by positivity)]; exact hx5 : |x ^ 5| < 1)
    have hall_eq : ∏' n : ℕ, (1 + x ^ (n + 1)) =
        (∏' n : ℕ, (1 + x * (x ^ 5) ^ n)) *
        (∏' n : ℕ, (1 + x ^ 2 * (x ^ 5) ^ n)) *
        (∏' n : ℕ, (1 + x ^ 3 * (x ^ 5) ^ n)) *
        (∏' n : ℕ, (1 + x ^ 4 * (x ^ 5) ^ n)) *
        ∏' n : ℕ, (1 + (x ^ 5) ^ (n + 1)) := by
      rw [hsplit5]
      have h0 : (∏' n : ℕ, (1 + x ^ (5 * n + 1))) = ∏' n : ℕ, (1 + x * (x ^ 5) ^ n) :=
        tprod_congr fun n => by congr 1; rw [pow_add, pow_one, mul_comm, ← pow_mul, mul_comm 5 n]
      have h1' : (∏' n : ℕ, (1 + x ^ (5 * n + 1 + 1))) = ∏' n : ℕ, (1 + x ^ 2 * (x ^ 5) ^ n) :=
        tprod_congr fun n => by congr 1; rw [show 5 * n + 1 + 1 = 5 * n + 2 by omega, pow_add, mul_comm, ← pow_mul, mul_comm 5 n]
      have h2' : (∏' n : ℕ, (1 + x ^ (5 * n + 2 + 1))) = ∏' n : ℕ, (1 + x ^ 3 * (x ^ 5) ^ n) :=
        tprod_congr fun n => by congr 1; rw [show 5 * n + 2 + 1 = 5 * n + 3 by omega, pow_add, mul_comm, ← pow_mul, mul_comm 5 n]
      have h3' : (∏' n : ℕ, (1 + x ^ (5 * n + 3 + 1))) = ∏' n : ℕ, (1 + x ^ 4 * (x ^ 5) ^ n) :=
        tprod_congr fun n => by congr 1; rw [show 5 * n + 3 + 1 = 5 * n + 4 by omega, pow_add, mul_comm, ← pow_mul, mul_comm 5 n]
      have h4' : (∏' n : ℕ, (1 + x ^ (5 * n + 4 + 1))) = ∏' n : ℕ, (1 + (x ^ 5) ^ (n + 1)) :=
        tprod_congr fun n => by congr 1; rw [show 5 * n + 4 + 1 = 5 * (n + 1) by omega, pow_mul]
      rw [h0, h1', h2', h3', h4']
    have hchin1 : chi (-x) ≠ 0 := ne_of_gt (chi_neg_pos (le_of_lt hx0) hx1)
    have hP5_ne : (∏' n : ℕ, (1 + (x ^ 5) ^ (n + 1))) ≠ 0 :=
      left_ne_zero_of_mul_eq_one he5
    apply mul_right_cancel₀ hchin1
    rw [div_mul_cancel₀ _ hchin1]
    apply mul_right_cancel₀ hP5_ne
    calc ((∏' n : ℕ, (1 + x * (x ^ 5) ^ n)) * (∏' n : ℕ, (1 + x ^ 4 * (x ^ 5) ^ n)) *
            ((∏' n : ℕ, (1 + x ^ 2 * (x ^ 5) ^ n)) * (∏' n : ℕ, (1 + x ^ 3 * (x ^ 5) ^ n)))) *
          chi (-x) * (∏' n : ℕ, (1 + (x ^ 5) ^ (n + 1)))
        = (∏' n : ℕ, (1 + x ^ (n + 1))) * chi (-x) := by
          rw [hall_eq]; ring
      _ = 1 := he1
      _ = chi (-(x ^ 5)) * (∏' n : ℕ, (1 + (x ^ 5) ^ (n + 1))) := by
          rw [mul_comm (chi _), he5]
  calc (E (x ^ 5) * ∏' n : ℕ, (1 + x * (x ^ 5) ^ n) * (1 + x ^ 4 * (x ^ 5) ^ n)) *
        (E (x ^ 5) * ∏' n : ℕ, (1 + x ^ 2 * (x ^ 5) ^ n) * (1 + x ^ 3 * (x ^ 5) ^ n))
      = E (x ^ 5) ^ 2 * ((∏' n : ℕ, (1 + x * (x ^ 5) ^ n) * (1 + x ^ 4 * (x ^ 5) ^ n)) *
          (∏' n : ℕ, (1 + x ^ 2 * (x ^ 5) ^ n) * (1 + x ^ 3 * (x ^ 5) ^ n))) := by ring
    _ = E (x ^ 5) ^ 2 * (chi (-(x ^ 5)) / chi (-x)) := by rw [hprod_eq]

/-! ### Part 4: Lattice-Sum Identities and the `16`-Product Relation -/

private lemma theta3_summable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun n : ℤ => q ^ (n.natAbs ^ 2)) := by
  simpa using theta_term_summable hq0 hq1 one_ne_zero

private lemma theta4_summable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun n : ℤ => (-1 : ℝ) ^ n * q ^ (n.natAbs ^ 2)) := by
  simpa [Real.norm_eq_abs] using (theta3_summable hq0 hq1).of_norm_bounded
    (g := fun n : ℤ => q ^ (n.natAbs ^ 2)) fun n => by
    rw [Real.norm_eq_abs, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      abs_of_nonneg (by positivity)]

private lemma theta2_summable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun n : ℤ => q ^ (n * (n + 1)).toNat) := by
  refine (theta_term_summable hq0 hq1 (ne_of_gt hq0)).congr fun k => ?_
  rw [abs_of_pos hq0]
  symm
  rw [← zpow_natCast, int_toNat_mul_succ_eq k, zpow_add₀ (ne_of_gt hq0), zpow_natCast]

private lemma psi_summable {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Summable (fun n : ℤ => x ^ (n * (n + 1) / 2).toNat) := by
  have hx2 : 0 < Real.sqrt x ∧ Real.sqrt x < 1 :=
    ⟨Real.sqrt_pos.mpr hx0, Real.sqrt_lt' (by norm_num) |>.mpr (by simpa using hx1)⟩
  refine (theta2_summable hx2.1 hx2.2).congr fun n => ?_
  have hd : 2 ∣ n * (n + 1) := Int.even_mul_succ_self n |>.two_dvd
  have hn0 : 0 ≤ n * (n + 1) := int_mul_succ_nonneg n
  have heq : (n * (n + 1)).toNat = 2 * (n * (n + 1) / 2).toNat := by omega
  rw [heq, pow_mul, Real.sq_sqrt (le_of_lt hx0)]

private lemma fAB_summable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b < 1) :
    Summable (fun n : ℤ => a ^ (n * (n + 1) / 2).toNat * b ^ (n * (n - 1) / 2).toNat) := by
  let q := Real.sqrt (a * b)
  let z := Real.sqrt (a / b)
  have hq0 : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hq1 : q < 1 := Real.sqrt_lt' (by norm_num) |>.mpr (by simpa using hab)
  have hz_pos : 0 < z := Real.sqrt_pos.mpr (by positivity)
  refine (theta_term_summable hq0 hq1 (ne_of_gt hz_pos)).congr fun k => ?_
  rw [abs_of_pos hz_pos]
  exact (fAB_term_eq ha hb k).symm

private lemma natAbs_sq_add_natAbs_sq_mul_two (a b : ℤ) :
    (a + b).natAbs ^ 2 + (a - b).natAbs ^ 2 = 2 * (a.natAbs ^ 2 + b.natAbs ^ 2) := by
  zify
  simp only [sq_abs]
  ring

private lemma theta3_norm_summable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun n : ℤ => ‖q ^ (n.natAbs ^ 2)‖) :=
  (theta3_summable hq0 hq1).congr fun _ => (Real.norm_of_nonneg (by positivity)).symm

private lemma theta4_norm_summable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun n : ℤ => ‖(-1 : ℝ) ^ n * q ^ (n.natAbs ^ 2)‖) :=
  (theta3_summable hq0 hq1).congr fun n => by
    symm
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      Real.norm_of_nonneg (by positivity)]

private lemma theta3_sq_eq_tsum_prod {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    theta3 q ^ 2 = ∑' z : ℤ × ℤ, q ^ (z.1.natAbs ^ 2 + z.2.natAbs ^ 2) := by
  have hsn := theta3_norm_summable hq0 hq1
  dsimp only [theta3]
  rw [sq, tsum_mul_tsum_of_summable_norm hsn hsn]
  exact tsum_congr fun z => (pow_add q _ _).symm

private lemma theta4_sq_eq_tsum_prod {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    theta4 q ^ 2 =
      ∑' z : ℤ × ℤ, (-1 : ℝ) ^ (z.1 + z.2) * q ^ (z.1.natAbs ^ 2 + z.2.natAbs ^ 2) := by
  have hsn := theta4_norm_summable hq0 hq1
  dsimp only [theta4]
  rw [sq, tsum_mul_tsum_of_summable_norm hsn hsn]
  refine tsum_congr fun z => ?_
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), pow_add]; ring

private lemma two_mul_tri_toNat (k : ℤ) :
    2 * ((k * (k + 1) / 2).toNat : ℤ) = k * (k + 1) := by
  have hn := int_mul_succ_nonneg k
  have hd : 2 ∣ k * (k + 1) := (Int.even_mul_succ_self k).two_dvd
  have hdiv : 0 ≤ k * (k + 1) / 2 := Int.ediv_nonneg hn (by omega)
  rw [Int.toNat_of_nonneg hdiv, Int.mul_ediv_cancel' hd]

private lemma neg_one_zpow_two_mul (k : ℤ) : (-1 : ℝ) ^ (2 * k) = 1 := by
  rw [zpow_mul]; norm_num

private lemma neg_one_zpow_two_mul_add_one (k : ℤ) : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]; norm_num

private lemma neg_one_zpow_sq (n : ℤ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]
  norm_num

private lemma neg_one_zpow_sub (a b : ℤ) :
    (-1 : ℝ) ^ (a - b) = (-1 : ℝ) ^ a * (-1 : ℝ) ^ b := by
  calc
    (-1 : ℝ) ^ (a - b)
        = (-1 : ℝ) ^ (a - b) * ((-1 : ℝ) ^ b * (-1 : ℝ) ^ b) := by
          rw [neg_one_zpow_sq, mul_one]
    _ = ((-1 : ℝ) ^ (a - b) * (-1 : ℝ) ^ b) * (-1 : ℝ) ^ b := by ring
    _ = (-1 : ℝ) ^ a * (-1 : ℝ) ^ b := by
          rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), sub_add_cancel]

private lemma neg_one_zpow_add_odd {a b k : ℤ} (h : a + b = 2 * k + 1) :
    (-1 : ℝ) ^ a = - (-1 : ℝ) ^ b := by
  have h1 : (-1 : ℝ) ^ a * (-1 : ℝ) ^ b = -1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), h, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
      zpow_mul]
    norm_num
  calc
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ a * ((-1 : ℝ) ^ b * (-1 : ℝ) ^ b) := by
      rw [neg_one_zpow_sq, mul_one]
    _ = ((-1 : ℝ) ^ a * (-1 : ℝ) ^ b) * (-1 : ℝ) ^ b := by ring
    _ = - (-1 : ℝ) ^ b := by rw [h1]; ring

private lemma theta3_sq_add_theta4_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    theta3 q ^ 2 + theta4 q ^ 2 = 2 * theta3 (q ^ 2) ^ 2 := by
  have hsn3 := theta3_norm_summable hq0 hq1
  have hsn4 := theta4_norm_summable hq0 hq1
  have hprod3 : Summable (fun z : ℤ × ℤ => q ^ (z.1.natAbs ^ 2 + z.2.natAbs ^ 2)) := by
    refine (summable_mul_of_summable_norm hsn3 hsn3).congr fun z => ?_
    rw [pow_add]
  have hprod4 : Summable (fun z : ℤ × ℤ => (-1 : ℝ) ^ (z.1 + z.2) * q ^ (z.1.natAbs ^ 2 + z.2.natAbs ^ 2)) := by
    refine (summable_mul_of_summable_norm hsn4 hsn4).congr fun z => ?_
    rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), pow_add]; ring
  have h3_sq := theta3_sq_eq_tsum_prod hq0 hq1
  have h4_sq := theta4_sq_eq_tsum_prod hq0 hq1
  have hadd : theta3 q ^ 2 + theta4 q ^ 2 =
      ∑' z : ℤ × ℤ, (1 + (-1 : ℝ) ^ (z.1 + z.2)) * q ^ (z.1.natAbs ^ 2 + z.2.natAbs ^ 2) := by
    rw [h3_sq, h4_sq, ← hprod3.tsum_add hprod4]
    refine tsum_congr fun z => by ring
  let Se : Set (ℤ × ℤ) := {z | Even (z.1 + z.2)}
  have hsum_add : Summable (fun z : ℤ × ℤ =>
      (1 + (-1 : ℝ) ^ (z.1 + z.2)) * q ^ (z.1.natAbs ^ 2 + z.2.natAbs ^ 2)) :=
    (hprod3.add hprod4).congr fun z => by ring
  rw [hadd, ← hsum_add.tsum_subtype_add_tsum_subtype_compl Se]
  have hcompl : (∑' z : ↑Seᶜ, (1 + (-1 : ℝ) ^ (z.1.1 + z.1.2)) * q ^ (z.1.1.natAbs ^ 2 + z.1.2.natAbs ^ 2)) = 0 := by
    have hz : ∀ z : ↑Seᶜ,
        (1 + (-1 : ℝ) ^ (z.1.1 + z.1.2)) * q ^ (z.1.1.natAbs ^ 2 + z.1.2.natAbs ^ 2) = 0 := by
      intro z
      have hod : ¬ Even (z.1.1 + z.1.2) := z.2
      obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hod
      rw [hk, neg_one_zpow_two_mul_add_one]; ring
    simp_rw [hz]; exact tsum_zero
  rw [hcompl, add_zero]
  let e : ℤ × ℤ ≃ Se :=
    { toFun := fun p => ⟨(p.1 + p.2, p.1 - p.2), ⟨p.1, by ring⟩⟩
      invFun := fun z => ((z.1.1 + z.1.2) / 2, (z.1.1 - z.1.2) / 2)
      left_inv := fun ⟨a, b⟩ => by ext <;> dsimp <;> omega
      right_inv := fun ⟨⟨x, y⟩, ⟨k, hk⟩⟩ => by ext <;> dsimp <;> omega }
  rw [← e.tsum_eq]
  have hterm : ∀ p : ℤ × ℤ,
      (1 + (-1 : ℝ) ^ ((e p).1.1 + (e p).1.2)) * q ^ ((e p).1.1.natAbs ^ 2 + (e p).1.2.natAbs ^ 2) =
      2 * (q ^ 2) ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
    intro p
    have hev : (e p).1.1 + (e p).1.2 = 2 * p.1 := by dsimp [e]; ring
    rw [hev, neg_one_zpow_two_mul]
    dsimp [e]
    rw [natAbs_sq_add_natAbs_sq_mul_two, pow_mul]; ring
  simp_rw [hterm, tsum_mul_left]
  rw [theta3_sq_eq_tsum_prod (by positivity : 0 < q ^ 2) (by nlinarith)]

private lemma theta3_sq_sub_theta4_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    theta3 q ^ 2 - theta4 q ^ 2 = 2 * theta2 (q ^ 2) ^ 2 := by
  have hsn3 := theta3_norm_summable hq0 hq1
  have hsn4 := theta4_norm_summable hq0 hq1
  have hprod3 : Summable (fun z : ℤ × ℤ => q ^ (z.1.natAbs ^ 2 + z.2.natAbs ^ 2)) :=
    (summable_mul_of_summable_norm hsn3 hsn3).congr fun z => by rw [pow_add]
  have hprod4 : Summable (fun z : ℤ × ℤ => (-1 : ℝ) ^ (z.1 + z.2) * q ^ (z.1.natAbs ^ 2 + z.2.natAbs ^ 2)) :=
    (summable_mul_of_summable_norm hsn4 hsn4).congr fun z => by
      rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), pow_add]; ring
  have h3_sq := theta3_sq_eq_tsum_prod hq0 hq1
  have h4_sq := theta4_sq_eq_tsum_prod hq0 hq1
  have hsub : theta3 q ^ 2 - theta4 q ^ 2 =
      ∑' z : ℤ × ℤ, (1 - (-1 : ℝ) ^ (z.1 + z.2)) * q ^ (z.1.natAbs ^ 2 + z.2.natAbs ^ 2) := by
    rw [h3_sq, h4_sq, ← hprod3.tsum_sub hprod4]
    refine tsum_congr fun z => by ring
  let Se : Set (ℤ × ℤ) := {z | Even (z.1 + z.2)}
  have hsum_sub : Summable (fun z : ℤ × ℤ =>
      (1 - (-1 : ℝ) ^ (z.1 + z.2)) * q ^ (z.1.natAbs ^ 2 + z.2.natAbs ^ 2)) :=
    (hprod3.sub hprod4).congr fun z => by ring
  rw [hsub, ← hsum_sub.tsum_subtype_add_tsum_subtype_compl Se]
  have hev_z : (∑' z : ↑Se, (1 - (-1 : ℝ) ^ (z.1.1 + z.1.2)) * q ^ (z.1.1.natAbs ^ 2 + z.1.2.natAbs ^ 2)) = 0 := by
    have hz : ∀ z : ↑Se,
        (1 - (-1 : ℝ) ^ (z.1.1 + z.1.2)) * q ^ (z.1.1.natAbs ^ 2 + z.1.2.natAbs ^ 2) = 0 := by
      intro z
      obtain ⟨k, hk⟩ := z.2
      rw [show z.1.1 + z.1.2 = 2 * k by omega, neg_one_zpow_two_mul]; ring
    simp_rw [hz]; exact tsum_zero
  rw [hev_z, zero_add]
  let e : ℤ × ℤ ≃ (Seᶜ : Set (ℤ × ℤ)) :=
    { toFun := fun p => ⟨(p.1 + p.2 + 1, p.1 - p.2), by
        intro ⟨k, hk⟩; dsimp at hk; omega⟩
      invFun := fun z => ((z.1.1 + z.1.2 - 1) / 2, (z.1.1 - z.1.2 - 1) / 2)
      left_inv := fun ⟨a, b⟩ => by ext <;> dsimp <;> omega
      right_inv := fun ⟨⟨x, y⟩, hne⟩ => by
        obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hne
        ext <;> dsimp <;> omega }
  rw [← e.tsum_eq]
  have hterm : ∀ p : ℤ × ℤ,
      (1 - (-1 : ℝ) ^ ((e p).1.1 + (e p).1.2)) * q ^ ((e p).1.1.natAbs ^ 2 + (e p).1.2.natAbs ^ 2) =
      2 * q * ((q ^ 2) ^ (p.1 * (p.1 + 1)).toNat * (q ^ 2) ^ (p.2 * (p.2 + 1)).toNat) := by
    intro p
    have hod : (e p).1.1 + (e p).1.2 = 2 * p.1 + 1 := by dsimp [e]; ring
    rw [hod, neg_one_zpow_two_mul_add_one]
    have hsq : (e p).1.1.natAbs ^ 2 + (e p).1.2.natAbs ^ 2 =
        1 + 2 * ((p.1 * (p.1 + 1)).toNat + (p.2 * (p.2 + 1)).toNat) := by
      dsimp [e]
      have ha := int_mul_succ_nonneg p.1
      have hb := int_mul_succ_nonneg p.2
      zify
      simp only [sq_abs, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]
      ring
    rw [hsq]
    simp only [pow_add, pow_one, pow_mul]
    ring
  simp_rw [hterm, tsum_mul_left]
  have hs2 := theta2_summable (by positivity : 0 < q ^ 2) (by nlinarith)
  have hsn2 : Summable (fun n : ℤ => ‖(q ^ 2) ^ (n * (n + 1)).toNat‖) :=
    hs2.congr fun n => (Real.norm_of_nonneg (by positivity)).symm
  have h2_sq : theta2 (q ^ 2) ^ 2 =
      q * ∑' p : ℤ × ℤ, (q ^ 2) ^ (p.1 * (p.1 + 1)).toNat * (q ^ 2) ^ (p.2 * (p.2 + 1)).toNat := by
    dsimp only [theta2]
    have hq2r : ((q ^ 2) ^ (1 / 4 : ℝ)) ^ 2 = q := by
      have hq2 : q ^ (2 : ℕ) = q ^ (2 : ℝ) := (Real.rpow_natCast q 2).symm
      rw [hq2, ← Real.rpow_natCast ((q ^ (2 : ℝ)) ^ (1 / 4 : ℝ)) 2,
        ← Real.rpow_mul hq0.le, ← Real.rpow_mul hq0.le]
      norm_num
    rw [mul_pow, hq2r, sq, tsum_mul_tsum_of_summable_norm hsn2 hsn2]
  rw [h2_sq]; ring

private lemma theta3_mul_theta4 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    theta3 q * theta4 q = theta4 (q ^ 2) ^ 2 := by
  have hsn3 := theta3_norm_summable hq0 hq1
  have hsn4 := theta4_norm_summable hq0 hq1
  have hprod : Summable (fun z : ℤ × ℤ => (-1 : ℝ) ^ z.2 * q ^ (z.1.natAbs ^ 2 + z.2.natAbs ^ 2)) :=
    (summable_mul_of_summable_norm hsn3 hsn4).congr fun z => by rw [pow_add]; ring
  have hmul : theta3 q * theta4 q =
      ∑' z : ℤ × ℤ, (-1 : ℝ) ^ z.2 * q ^ (z.1.natAbs ^ 2 + z.2.natAbs ^ 2) := by
    dsimp only [theta3, theta4]
    rw [tsum_mul_tsum_of_summable_norm hsn3 hsn4]
    exact tsum_congr fun z => by rw [pow_add]; ring
  let Se : Set (ℤ × ℤ) := {z | Even (z.1 + z.2)}
  rw [hmul, ← hprod.tsum_subtype_add_tsum_subtype_compl Se]
  have hcompl : (∑' z : ↑Seᶜ, (-1 : ℝ) ^ z.1.2 * q ^ (z.1.1.natAbs ^ 2 + z.1.2.natAbs ^ 2)) = 0 := by
    let sw : (Seᶜ : Set (ℤ × ℤ)) ≃ (Seᶜ : Set (ℤ × ℤ)) :=
      { toFun := fun z => ⟨(z.1.2, z.1.1), fun h => z.2 (by simpa [Se, add_comm] using h)⟩
        invFun := fun z => ⟨(z.1.2, z.1.1), fun h => z.2 (by simpa [Se, add_comm] using h)⟩
        left_inv := fun ⟨⟨x, y⟩, _⟩ => rfl
        right_inv := fun ⟨⟨x, y⟩, _⟩ => rfl }
    have heq := sw.tsum_eq (fun z : ↑Seᶜ => (-1 : ℝ) ^ z.1.2 * q ^ (z.1.1.natAbs ^ 2 + z.1.2.natAbs ^ 2))
    have hneg : (∑' z : ↑Seᶜ, (-1 : ℝ) ^ (sw z).1.2 * q ^ ((sw z).1.1.natAbs ^ 2 + (sw z).1.2.natAbs ^ 2)) =
        - ∑' z : ↑Seᶜ, (-1 : ℝ) ^ z.1.2 * q ^ (z.1.1.natAbs ^ 2 + z.1.2.natAbs ^ 2) := by
      rw [← tsum_neg]
      refine tsum_congr fun z => ?_
      have hod : ¬ Even (z.1.1 + z.1.2) := z.2
      obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hod
      have hm1 : (-1 : ℝ) ^ z.1.1 = - (-1 : ℝ) ^ z.1.2 :=
        neg_one_zpow_add_odd hk
      dsimp [sw]
      rw [hm1, add_comm (z.1.2.natAbs ^ 2)]; ring
    linarith
  rw [hcompl, add_zero]
  let e : ℤ × ℤ ≃ Se :=
    { toFun := fun p => ⟨(p.1 + p.2, p.1 - p.2), ⟨p.1, by ring⟩⟩
      invFun := fun z => ((z.1.1 + z.1.2) / 2, (z.1.1 - z.1.2) / 2)
      left_inv := fun ⟨a, b⟩ => by ext <;> dsimp <;> omega
      right_inv := fun ⟨⟨x, y⟩, ⟨k, hk⟩⟩ => by ext <;> dsimp <;> omega }
  rw [← e.tsum_eq]
  have hterm : ∀ p : ℤ × ℤ,
      (-1 : ℝ) ^ (e p).1.2 * q ^ ((e p).1.1.natAbs ^ 2 + (e p).1.2.natAbs ^ 2) =
      (-1 : ℝ) ^ (p.1 + p.2) * (q ^ 2) ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
    intro p
    dsimp [e]
    rw [neg_one_zpow_sub, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
      natAbs_sq_add_natAbs_sq_mul_two, pow_mul]
  simp_rw [hterm]
  rw [theta4_sq_eq_tsum_prod (by positivity : 0 < q ^ 2) (by nlinarith)]

private lemma theta3_pow_four {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    theta3 q ^ 4 = theta2 q ^ 4 + theta4 q ^ 4 := by
  let r := Real.sqrt q
  have hr0 : 0 < r := Real.sqrt_pos.mpr hq0
  have hr1 : r < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hq1)
  have hr2 : r ^ 2 = q := Real.sq_sqrt (le_of_lt hq0)
  have h1 := theta3_sq_add_theta4_sq hr0 hr1
  have h2 := theta3_sq_sub_theta4_sq hr0 hr1
  have h3 := theta3_mul_theta4 hr0 hr1
  rw [hr2] at h1 h2 h3
  nlinarith [sq_nonneg (theta3 r ^ 2 - theta4 r ^ 2),
    show (theta3 r ^ 2 + theta4 r ^ 2) ^ 2 - (theta3 r ^ 2 - theta4 r ^ 2) ^ 2 =
      4 * (theta3 r * theta4 r) ^ 2 by ring]

private lemma theta3_sq_sub_theta5_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    theta3 q ^ 2 - theta3 (q ^ 5) ^ 2 = 4 * q * fAB q (q ^ 9) * fAB (q ^ 3) (q ^ 7) := by
  have hsn3 := theta3_norm_summable hq0 hq1
  have hprod : Summable (fun z : ℤ × ℤ => q ^ (z.1.natAbs ^ 2 + z.2.natAbs ^ 2)) :=
    (summable_mul_of_summable_norm hsn3 hsn3).congr fun z => by rw [pow_add]
  have h3_sq := theta3_sq_eq_tsum_prod hq0 hq1
  let S0 : Set (ℤ × ℤ) := {z | (2 * z.1 + z.2) % 5 = 0}
  rw [h3_sq, ← hprod.tsum_subtype_add_tsum_subtype_compl S0]
  have hS0 : (∑' z : ↑S0, q ^ (z.1.1.natAbs ^ 2 + z.1.2.natAbs ^ 2)) = theta3 (q ^ 5) ^ 2 := by
    let e0 : ℤ × ℤ ≃ S0 :=
      { toFun := fun p => ⟨(2 * p.1 + p.2, p.1 - 2 * p.2), by
          dsimp [S0]; rw [show 2 * (2 * p.1 + p.2) + (p.1 - 2 * p.2) = 5 * p.1 by ring]
          omega⟩
        invFun := fun z => ((2 * z.1.1 + z.1.2) / 5, z.1.1 - 2 * ((2 * z.1.1 + z.1.2) / 5))
        left_inv := fun ⟨a, b⟩ => by
          ext <;> dsimp <;> rw [show 2 * (2 * a + b) + (a - 2 * b) = 5 * a by ring] <;> omega
        right_inv := fun ⟨⟨x, y⟩, hx⟩ => by
          dsimp [S0] at hx
          ext <;> dsimp <;> omega }
    rw [← e0.tsum_eq]
    have hterm : ∀ p : ℤ × ℤ,
        q ^ ((e0 p).1.1.natAbs ^ 2 + (e0 p).1.2.natAbs ^ 2) =
        (q ^ 5) ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
      intro p
      dsimp [e0]
      have hsq : (2 * p.1 + p.2).natAbs ^ 2 + (p.1 - 2 * p.2).natAbs ^ 2 =
          5 * (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
        zify
        simp only [sq_abs]
        ring
      rw [hsq, pow_mul]
    simp_rw [hterm]
    rw [theta3_sq_eq_tsum_prod (pow_pos hq0 5) (pow_lt_one₀ (le_of_lt hq0) hq1 (by omega))]
  rw [hS0, add_sub_cancel_left]
  let rotPow (k : ℕ) (z : ℤ × ℤ) : ℤ × ℤ :=
    if k = 0 then z
    else if k = 1 then (z.2, -z.1)
    else if k = 2 then (-z.1, -z.2)
    else (-z.2, z.1)
  let invIdx (r : ℤ) : Fin 4 :=
    if r = 3 then 0 else if r = 1 then 1 else if r = 2 then 2 else 3
  let rotInv (k : ℕ) (z : ℤ × ℤ) : ℤ × ℤ :=
    if k = 0 then z
    else if k = 1 then (-z.2, z.1)
    else if k = 2 then (-z.1, -z.2)
    else (z.2, -z.1)
  have hrotPow : ∀ z : ℤ × ℤ,
      rotPow 0 z = z ∧ rotPow 1 z = (z.2, -z.1) ∧
      rotPow 2 z = (-z.1, -z.2) ∧ rotPow 3 z = (-z.2, z.1) :=
    fun _ => ⟨rfl, rfl, rfl, rfl⟩
  have hinvIdx : invIdx 3 = 0 ∧ invIdx 1 = 1 ∧ invIdx 2 = 2 ∧ invIdx 4 = 3 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hfinVal : (0 : Fin 4).val = 0 ∧ (1 : Fin 4).val = 1 ∧
      (2 : Fin 4).val = 2 ∧ (3 : Fin 4).val = 3 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hrotInv : ∀ z : ℤ × ℤ,
      rotInv 0 z = z ∧ rotInv 1 z = (-z.2, z.1) ∧
      rotInv 2 z = (-z.1, -z.2) ∧ rotInv 3 z = (z.2, -z.1) :=
    fun _ => ⟨rfl, rfl, rfl, rfl⟩
  let S3 : Set (ℤ × ℤ) := {z | (2 * z.1 + z.2) % 5 = 3}
  let eRot : Fin 4 × S3 ≃ (S0ᶜ : Set (ℤ × ℤ)) :=
    { toFun := fun ⟨k, z⟩ => ⟨rotPow k.val z.1, by
        intro h0
        change (2 * (rotPow k.val z.1).1 + (rotPow k.val z.1).2) % 5 = 0 at h0
        have hz : (2 * z.1.1 + z.1.2) % 5 = 3 := z.2
        rcases k with ⟨k, hk⟩
        interval_cases k <;> simp only [hrotPow] at h0 <;> omega⟩
      invFun := fun z =>
        let r := (2 * z.1.1 + z.1.2) % 5
        ⟨invIdx r, ⟨rotInv (invIdx r).val z.1, by
          dsimp [S3]
          have hne : r ≠ 0 := z.2
          have hrg : 0 ≤ r ∧ r < 5 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
          have hr14 : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
          rcases hr14 with h | h | h | h <;>
            (rw [h]; simp only [hinvIdx, hfinVal, hrotInv]; omega)⟩⟩
      left_inv := fun ⟨⟨k, hk⟩, ⟨⟨x, y⟩, hz⟩⟩ => by
        dsimp [S3] at hz
        interval_cases k
        · have hr : (2 * x + y) % 5 = 3 := hz
          refine Prod.ext ?_ (Subtype.ext (Prod.ext ?_ ?_)) <;>
            (dsimp only; simp only [hrotPow]; rw [hr]; simp only [hinvIdx, hfinVal, hrotInv])
          rfl
        · have hr : (2 * y + -x) % 5 = 1 := by omega
          refine Prod.ext ?_ (Subtype.ext (Prod.ext ?_ ?_)) <;>
            (dsimp only; simp only [hrotPow]; rw [hr]; simp only [hinvIdx, hfinVal, hrotInv])
          all_goals first | rfl | ring
        · have hr : (2 * -x + -y) % 5 = 2 := by omega
          refine Prod.ext ?_ (Subtype.ext (Prod.ext ?_ ?_)) <;>
            (dsimp only; simp only [hrotPow]; rw [hr]; simp only [hinvIdx, hfinVal, hrotInv])
          all_goals first | rfl | ring
        · have hr : (2 * -y + x) % 5 = 4 := by omega
          refine Prod.ext ?_ (Subtype.ext (Prod.ext ?_ ?_)) <;>
            (dsimp only; simp only [hrotPow]; rw [hr]; simp only [hinvIdx, hfinVal, hrotInv])
          all_goals first | rfl | ring
      right_inv := fun ⟨⟨x, y⟩, hne⟩ => by
        have hne' : (2 * x + y) % 5 ≠ 0 := hne
        have hrg : 0 ≤ (2 * x + y) % 5 ∧ (2 * x + y) % 5 < 5 :=
          ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
        have hr14 : (2 * x + y) % 5 = 1 ∨ (2 * x + y) % 5 = 2 ∨
            (2 * x + y) % 5 = 3 ∨ (2 * x + y) % 5 = 4 := by omega
        rcases hr14 with h | h | h | h <;>
          (refine Subtype.ext (Prod.ext ?_ ?_) <;>
            (dsimp only; rw [h]; simp only [hinvIdx, hfinVal, hrotInv, hrotPow]; try ring)) }
  rw [← eRot.tsum_eq]
  have hrot_norm : ∀ (k : Fin 4) (z : ℤ × ℤ),
      (rotPow k.val z).1.natAbs ^ 2 + (rotPow k.val z).2.natAbs ^ 2 = z.1.natAbs ^ 2 + z.2.natAbs ^ 2 := by
    intro ⟨k, hk⟩ z
    interval_cases k <;> simp only [hrotPow, Int.natAbs_neg] <;> ring
  have hsum_fin4 : (∑' p : Fin 4 × S3,
      q ^ ((eRot p).1.1.natAbs ^ 2 + (eRot p).1.2.natAbs ^ 2)) =
      4 * ∑' z : S3, q ^ (z.1.1.natAbs ^ 2 + z.1.2.natAbs ^ 2) := by
    have hs3_sub : Summable (fun z : S3 => q ^ (z.1.1.natAbs ^ 2 + z.1.2.natAbs ^ 2)) :=
      hprod.subtype S3
    have h1 : (fun p : Fin 4 × S3 => q ^ ((eRot p).1.1.natAbs ^ 2 + (eRot p).1.2.natAbs ^ 2)) =
        fun p => q ^ (p.2.1.1.natAbs ^ 2 + p.2.1.2.natAbs ^ 2) := by
      ext ⟨k, z⟩; dsimp [eRot]; rw [hrot_norm]
    rw [h1]
    have hs_prod : Summable (fun p : Fin 4 × S3 => q ^ (p.2.1.1.natAbs ^ 2 + p.2.1.2.natAbs ^ 2)) := by
      rw [← h1]
      exact (hprod.subtype (S0ᶜ : Set (ℤ × ℤ))).comp_injective eRot.injective
    rw [hs_prod.tsum_prod' (fun _ => hs3_sub), tsum_fintype]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [hsum_fin4]
  let e3 : ℤ × ℤ ≃ S3 :=
    { toFun := fun p => ⟨(2 * p.1 + p.2 - 1, p.1 - 2 * p.2), by
        dsimp [S3]; omega⟩
      invFun := fun z => ((2 * z.1.1 + z.1.2 + 2) / 5, (z.1.1 - 2 * z.1.2 + 1) / 5)
      left_inv := fun ⟨m, n⟩ => by ext <;> dsimp <;> omega
      right_inv := fun ⟨⟨x, y⟩, hx⟩ => by
        dsimp [S3] at hx
        have hy : (x - 2 * y) % 5 = 4 := by omega
        ext <;> dsimp <;> omega }
  rw [← e3.tsum_eq]
  have hterm3 : ∀ p : ℤ × ℤ,
      q ^ ((e3 p).1.1.natAbs ^ 2 + (e3 p).1.2.natAbs ^ 2) =
      q * ((q ^ (p.1 * (p.1 + 1) / 2).toNat * (q ^ 9) ^ (p.1 * (p.1 - 1) / 2).toNat) *
           ((q ^ 3) ^ (p.2 * (p.2 + 1) / 2).toNat * (q ^ 7) ^ (p.2 * (p.2 - 1) / 2).toNat)) := by
    intro p
    dsimp [e3]
    have hsq : (2 * p.1 + p.2 - 1).natAbs ^ 2 + (p.1 - 2 * p.2).natAbs ^ 2 =
        1 + ((p.1 * (p.1 + 1) / 2).toNat + 9 * (p.1 * (p.1 - 1) / 2).toNat +
          (3 * (p.2 * (p.2 + 1) / 2).toNat + 7 * (p.2 * (p.2 - 1) / 2).toNat)) := by
      zify
      simp only [sq_abs]
      apply Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0)
      have ha1 := two_mul_tri_toNat p.1
      have ha2 : 2 * ((p.1 * (p.1 - 1) / 2).toNat : ℤ) = p.1 * (p.1 - 1) := by
        rw [show p.1 * (p.1 - 1) = (p.1 - 1) * ((p.1 - 1) + 1) by ring]
        exact two_mul_tri_toNat (p.1 - 1)
      have hb1 := two_mul_tri_toNat p.2
      have hb2 : 2 * ((p.2 * (p.2 - 1) / 2).toNat : ℤ) = p.2 * (p.2 - 1) := by
        rw [show p.2 * (p.2 - 1) = (p.2 - 1) * ((p.2 - 1) + 1) by ring]
        exact two_mul_tri_toNat (p.2 - 1)
      calc
        2 * ((2 * p.1 + p.2 - 1) ^ 2 + (p.1 - 2 * p.2) ^ 2)
            = 2 + p.1 * (p.1 + 1) + 9 * (p.1 * (p.1 - 1)) +
                (3 * (p.2 * (p.2 + 1)) + 7 * (p.2 * (p.2 - 1))) := by ring
        _ = 2 * (1 + (((p.1 * (p.1 + 1) / 2).toNat : ℤ) +
              9 * ((p.1 * (p.1 - 1) / 2).toNat : ℤ) +
              (3 * ((p.2 * (p.2 + 1) / 2).toNat : ℤ) +
               7 * ((p.2 * (p.2 - 1) / 2).toNat : ℤ)))) := by
            linarith [ha1, ha2, hb1, hb2]
    rw [hsq]
    simp only [pow_add, pow_one, pow_mul]
  simp_rw [hterm3, tsum_mul_left]
  have hs_a := fAB_summable hq0 (pow_pos hq0 9)
    (by rw [← pow_succ']; exact pow_lt_one₀ (le_of_lt hq0) hq1 (by omega))
  have hs_b := fAB_summable (pow_pos hq0 3) (pow_pos hq0 7)
    (by rw [← pow_add]; exact pow_lt_one₀ (le_of_lt hq0) hq1 (by omega))
  have hsn_a : Summable (fun m : ℤ => ‖q ^ (m * (m + 1) / 2).toNat * (q ^ 9) ^ (m * (m - 1) / 2).toNat‖) :=
    hs_a.congr fun _ => (Real.norm_of_nonneg (by positivity)).symm
  have hsn_b : Summable (fun n : ℤ => ‖(q ^ 3) ^ (n * (n + 1) / 2).toNat * (q ^ 7) ^ (n * (n - 1) / 2).toNat‖) :=
    hs_b.congr fun _ => (Real.norm_of_nonneg (by positivity)).symm
  dsimp only [fAB]
  rw [← tsum_mul_tsum_of_summable_norm hsn_a hsn_b]
  ring

private lemma two_mul_tri_pred_toNat (n : ℤ) :
    2 * ((n * (n - 1) / 2).toNat : ℤ) = n * (n - 1) := by
  have h : n * (n - 1) = (n - 1) * ((n - 1) + 1) := by ring
  rw [h]
  exact two_mul_tri_toNat (n - 1)

private def psiO0 : Set (ℤ × ℤ) :=
  {z | (2 * (2 * z.1 + 1) + (2 * z.2 + 1)) % 5 = 0}

private def psiO2 : Set (ℤ × ℤ) :=
  {z | (2 * (2 * z.1 + 1) + (2 * z.2 + 1)) % 5 = 2}

private def psiE0 : ℤ × ℤ ≃ psiO0 where
  toFun p := ⟨(2 * p.1 + p.2 + 1, p.1 - 2 * p.2 - 1), by dsimp [psiO0]; omega⟩
  invFun z :=
    let u := (2 * (2 * z.1.1 + 1) + (2 * z.1.2 + 1)) / 5
    ((u - 1) / 2, ((2 * z.1.1 + 1 - 2 * u) - 1) / 2)
  left_inv := fun ⟨a, b⟩ => by
    ext <;> dsimp <;> rw [show 2 * (2 * (2 * a + b + 1) + 1) + (2 * (a - 2 * b - 1) + 1) =
      5 * (2 * a + 1) by ring] <;> omega
  right_inv := fun ⟨⟨x', y'⟩, hx⟩ => by
    dsimp [psiO0] at hx
    have hdiv : 2 * (2 * x' + 1) + (2 * y' + 1) = 5 * ((2 * (2 * x' + 1) + (2 * y' + 1)) / 5) := by omega
    have hodd : ((2 * (2 * x' + 1) + (2 * y' + 1)) / 5) % 2 = 1 := by omega
    ext <;> dsimp <;> omega

private def psiRotPow (k : Fin 4) (z : ℤ × ℤ) : ℤ × ℤ :=
  if k.val = 0 then z
  else if k.val = 1 then (z.2, -z.1 - 1)
  else if k.val = 2 then (-z.1 - 1, -z.2 - 1)
  else (-z.2 - 1, z.1)

private def psiInvIdx (r : ℤ) : Fin 4 :=
  if r = 2 then 0
  else if r = 4 then 1
  else if r = 3 then 2
  else 3

private def psiRotInv (k : Fin 4) (z : ℤ × ℤ) : ℤ × ℤ :=
  if k.val = 0 then z
  else if k.val = 1 then (-z.2 - 1, z.1)
  else if k.val = 2 then (-z.1 - 1, -z.2 - 1)
  else (z.2, -z.1 - 1)

private lemma psiInvIdx_two : psiInvIdx 2 = 0 := rfl
private lemma psiInvIdx_four : psiInvIdx 4 = 1 := rfl
private lemma psiInvIdx_three : psiInvIdx 3 = 2 := rfl
private lemma psiInvIdx_one : psiInvIdx 1 = 3 := rfl

private lemma psiRotPow_zero (z : ℤ × ℤ) : psiRotPow 0 z = z := rfl
private lemma psiRotPow_one (z : ℤ × ℤ) : psiRotPow 1 z = (z.2, -z.1 - 1) := rfl
private lemma psiRotPow_two (z : ℤ × ℤ) : psiRotPow 2 z = (-z.1 - 1, -z.2 - 1) := rfl
private lemma psiRotPow_three (z : ℤ × ℤ) : psiRotPow 3 z = (-z.2 - 1, z.1) := rfl

private lemma psiRotInv_zero (z : ℤ × ℤ) : psiRotInv 0 z = z := rfl
private lemma psiRotInv_one (z : ℤ × ℤ) : psiRotInv 1 z = (-z.2 - 1, z.1) := rfl
private lemma psiRotInv_two (z : ℤ × ℤ) : psiRotInv 2 z = (-z.1 - 1, -z.2 - 1) := rfl
private lemma psiRotInv_three (z : ℤ × ℤ) : psiRotInv 3 z = (z.2, -z.1 - 1) := rfl

private lemma psiRotPow_psiRotInv (k : Fin 4) (z : ℤ × ℤ) :
    psiRotPow k (psiRotInv k z) = z := by
  have hk : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
  rcases hk with hk | hk | hk | hk <;>
    ext <;> simp [psiRotPow, psiRotInv, hk]

private lemma psiERot_left (k : Fin 4) (x' y' : ℤ)
    (hz : (2 * (2 * x' + 1) + (2 * y' + 1)) % 5 = 2) :
    let p := psiRotPow k (x', y')
    psiInvIdx ((2 * (2 * p.1 + 1) + (2 * p.2 + 1)) % 5) = k ∧
    psiRotInv k p = (x', y') := by
  have hk : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
  rcases hk with hk | hk | hk | hk
  · have hmod : (2 * (2 * x' + 1) + (2 * y' + 1)) % 5 = 2 := hz
    refine ⟨Fin.ext ?_, ?_⟩
    · simp [psiRotPow, hk, hmod, psiInvIdx_two]
    · simp [psiRotPow, psiRotInv, hk]
  · have hmod : (2 * (2 * y' + 1) + (2 * (-x' - 1) + 1)) % 5 = 4 := by omega
    refine ⟨Fin.ext ?_, ?_⟩
    · simp [psiRotPow, hk, hmod, psiInvIdx_four]
    · ext <;> simp [psiRotPow, psiRotInv, hk]
  · have hmod : (2 * (2 * (-x' - 1) + 1) + (2 * (-y' - 1) + 1)) % 5 = 3 := by omega
    refine ⟨Fin.ext ?_, ?_⟩
    · simp [psiRotPow, hk, hmod, psiInvIdx_three]
    · ext <;> simp [psiRotPow, psiRotInv, hk]
  · have hmod : (2 * (2 * (-y' - 1) + 1) + (2 * x' + 1)) % 5 = 1 := by omega
    refine ⟨Fin.ext ?_, ?_⟩
    · simp [psiRotPow, hk, hmod, psiInvIdx_one]
    · ext <;> simp [psiRotPow, psiRotInv, hk]

private def psiERot : Fin 4 × psiO2 ≃ (psiO0ᶜ : Set (ℤ × ℤ)) where
  toFun := fun ⟨k, z⟩ => ⟨psiRotPow k z.1, by
    intro h0
    dsimp [psiO0] at h0
    have hz : (2 * (2 * z.1.1 + 1) + (2 * z.1.2 + 1)) % 5 = 2 := z.2
    have hk : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
    rcases hk with hk | hk | hk | hk <;> simp [psiRotPow, hk] at h0 <;> omega⟩
  invFun := fun z =>
    let r := (2 * (2 * z.1.1 + 1) + (2 * z.1.2 + 1)) % 5
    ⟨psiInvIdx r, ⟨psiRotInv (psiInvIdx r) z.1, by
      dsimp [psiO2]
      have hne : r ≠ 0 := z.2
      have hrg : 0 ≤ r ∧ r < 5 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
      have hr14 : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases hr14 with h | h | h | h <;>
        simp [h, psiInvIdx_one, psiInvIdx_two, psiInvIdx_three, psiInvIdx_four,
          psiRotInv_zero, psiRotInv_one, psiRotInv_two, psiRotInv_three] <;>
        omega⟩⟩
  left_inv := fun ⟨k, ⟨⟨x', y'⟩, hz⟩⟩ => by
    have h := psiERot_left k x' y' hz
    rcases h with ⟨h1, h2⟩
    exact Prod.ext h1 (Subtype.ext (by dsimp; rw [h1]; exact h2))
  right_inv := fun z => Subtype.ext (psiRotPow_psiRotInv _ z.1)

private lemma psiRotPow_exp (k : Fin 4) (z : ℤ × ℤ) :
    ((psiRotPow k z).1 * ((psiRotPow k z).1 + 1) / 2).toNat +
    ((psiRotPow k z).2 * ((psiRotPow k z).2 + 1) / 2).toNat =
    (z.1 * (z.1 + 1) / 2).toNat + (z.2 * (z.2 + 1) / 2).toNat := by
  have heq_neg : ∀ t : ℤ, (-t - 1) * (-t - 1 + 1) = t * (t + 1) := fun t => by ring
  have hk : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
  rcases hk with hk | hk | hk | hk
  · rw [show k = 0 from Fin.ext hk, psiRotPow_zero]
  · rw [show k = 1 from Fin.ext hk, psiRotPow_one]; dsimp; rw [heq_neg, add_comm]
  · rw [show k = 2 from Fin.ext hk, psiRotPow_two]; dsimp; rw [heq_neg, heq_neg]
  · rw [show k = 3 from Fin.ext hk, psiRotPow_three]; dsimp; rw [heq_neg, add_comm]

private def psiE2 : ℤ × ℤ ≃ psiO2 where
  toFun p := ⟨(2 * p.1 - p.2 - 1, p.1 + 2 * p.2 - 1), by dsimp [psiO2]; omega⟩
  invFun z :=
    let A := 2 * z.1.1 + 1
    let B := 2 * z.1.2 + 1
    ((2 * A + B + 3) / 10, (1 - (A - 2 * B)) / 10)
  left_inv := fun ⟨m, n⟩ => by ext <;> dsimp <;> omega
  right_inv := fun ⟨⟨x', y'⟩, hx⟩ => by
    dsimp [psiO2] at hx
    have h1 : (2 * (2 * x' + 1) + (2 * y' + 1)) % 10 = 7 := by omega
    have h2 : ((2 * x' + 1) - 2 * (2 * y' + 1)) % 10 = 1 := by omega
    ext <;> dsimp <;> omega

private lemma psi_sq_sub_x_psi5_sq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    psi x ^ 2 - x * psi (x ^ 5) ^ 2 = fAB x (x ^ 4) * fAB (x ^ 2) (x ^ 3) := by
  have hs := psi_summable hx0 hx1
  have hsn : Summable (fun n : ℤ => ‖x ^ (n * (n + 1) / 2).toNat‖) :=
    hs.congr fun n => (Real.norm_of_nonneg (by positivity)).symm
  have hprod : Summable (fun z : ℤ × ℤ => x ^ ((z.1 * (z.1 + 1) / 2).toNat + (z.2 * (z.2 + 1) / 2).toNat)) :=
    (summable_mul_of_summable_norm hsn hsn).congr fun z => by rw [pow_add]
  have h4psi : 4 * psi x ^ 2 =
      ∑' z : ℤ × ℤ, x ^ ((z.1 * (z.1 + 1) / 2).toNat + (z.2 * (z.2 + 1) / 2).toNat) := by
    dsimp only [psi]
    rw [show 4 * ((1 / 2 : ℝ) * ∑' n : ℤ, x ^ (n * (n + 1) / 2).toNat) ^ 2 =
        (∑' n : ℤ, x ^ (n * (n + 1) / 2).toNat) ^ 2 by ring,
      sq, tsum_mul_tsum_of_summable_norm hsn hsn]
    exact tsum_congr fun z => by rw [← pow_add]
  rw [show psi x ^ 2 - x * psi (x ^ 5) ^ 2 = (1 / 4 : ℝ) * (4 * psi x ^ 2 - 4 * x * psi (x ^ 5) ^ 2) by ring,
    h4psi, ← hprod.tsum_subtype_add_tsum_subtype_compl psiO0]
  have hO0 : (∑' z : ↑psiO0, x ^ ((z.1.1 * (z.1.1 + 1) / 2).toNat + (z.1.2 * (z.1.2 + 1) / 2).toNat)) =
      4 * x * psi (x ^ 5) ^ 2 := by
    rw [← psiE0.tsum_eq]
    have hterm : ∀ p : ℤ × ℤ,
        x ^ (((psiE0 p).1.1 * ((psiE0 p).1.1 + 1) / 2).toNat +
             ((psiE0 p).1.2 * ((psiE0 p).1.2 + 1) / 2).toNat) =
        x * (x ^ 5) ^ ((p.1 * (p.1 + 1) / 2).toNat + (p.2 * (p.2 + 1) / 2).toNat) := by
      intro p
      dsimp [psiE0]
      have heq : ((2 * p.1 + p.2 + 1) * (2 * p.1 + p.2 + 1 + 1) / 2).toNat +
          ((p.1 - 2 * p.2 - 1) * (p.1 - 2 * p.2 - 1 + 1) / 2).toNat =
          1 + 5 * ((p.1 * (p.1 + 1) / 2).toNat + (p.2 * (p.2 + 1) / 2).toNat) := by
        zify
        have h1 := two_mul_tri_toNat (2 * p.1 + p.2 + 1)
        have h2 := two_mul_tri_toNat (p.1 - 2 * p.2 - 1)
        have h3 := two_mul_tri_toNat p.1
        have h4 := two_mul_tri_toNat p.2
        linarith [show (2 * p.1 + p.2 + 1) * (2 * p.1 + p.2 + 1 + 1) +
            (p.1 - 2 * p.2 - 1) * (p.1 - 2 * p.2 - 1 + 1) =
            2 + 5 * (p.1 * (p.1 + 1) + p.2 * (p.2 + 1)) by ring]
      rw [heq, pow_add, pow_one, pow_mul]
    simp_rw [hterm, tsum_mul_left]
    have hs5 := psi_summable (pow_pos hx0 5) (pow_lt_one₀ (le_of_lt hx0) hx1 (by omega))
    have hsn5 : Summable (fun n : ℤ => ‖(x ^ 5) ^ (n * (n + 1) / 2).toNat‖) :=
      hs5.congr fun _ => (Real.norm_of_nonneg (by positivity)).symm
    have h4psi5 : 4 * psi (x ^ 5) ^ 2 =
        ∑' p : ℤ × ℤ, (x ^ 5) ^ ((p.1 * (p.1 + 1) / 2).toNat + (p.2 * (p.2 + 1) / 2).toNat) := by
      dsimp only [psi]
      rw [show 4 * ((1 / 2 : ℝ) * ∑' n : ℤ, (x ^ 5) ^ (n * (n + 1) / 2).toNat) ^ 2 =
          (∑' n : ℤ, (x ^ 5) ^ (n * (n + 1) / 2).toNat) ^ 2 by ring,
        sq, tsum_mul_tsum_of_summable_norm hsn5 hsn5]
      exact tsum_congr fun p => by rw [← pow_add]
    rw [← h4psi5]; ring
  rw [hO0, add_sub_cancel_left, ← psiERot.tsum_eq]
  have hsum_fin4 : (∑' p : Fin 4 × psiO2,
      x ^ (((psiERot p).1.1 * ((psiERot p).1.1 + 1) / 2).toNat +
           ((psiERot p).1.2 * ((psiERot p).1.2 + 1) / 2).toNat)) =
      4 * ∑' z : psiO2, x ^ ((z.1.1 * (z.1.1 + 1) / 2).toNat + (z.1.2 * (z.1.2 + 1) / 2).toNat) := by
    have h1 : (fun p : Fin 4 × psiO2 =>
        x ^ (((psiERot p).1.1 * ((psiERot p).1.1 + 1) / 2).toNat +
             ((psiERot p).1.2 * ((psiERot p).1.2 + 1) / 2).toNat)) =
        fun p => (1 : ℝ) * x ^ ((p.2.1.1 * (p.2.1.1 + 1) / 2).toNat +
          (p.2.1.2 * (p.2.1.2 + 1) / 2).toNat) := by
      ext ⟨k, z⟩; dsimp [psiERot]; rw [psiRotPow_exp, one_mul]
    rw [h1]
    have hs_sub : Summable (fun z : psiO2 =>
        x ^ ((z.1.1 * (z.1.1 + 1) / 2).toNat + (z.1.2 * (z.1.2 + 1) / 2).toNat)) := hprod.subtype psiO2
    have hsn_f : Summable (fun _ : Fin 4 => ‖(1 : ℝ)‖) := Summable.of_finite
    have hsn_z : Summable (fun z : psiO2 =>
        ‖x ^ ((z.1.1 * (z.1.1 + 1) / 2).toNat + (z.1.2 * (z.1.2 + 1) / 2).toNat)‖) :=
      hs_sub.congr fun z => (Real.norm_of_nonneg (by positivity)).symm
    rw [← tsum_mul_tsum_of_summable_norm hsn_f hsn_z, tsum_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  rw [hsum_fin4, ← psiE2.tsum_eq]
  have hterm2 : ∀ p : ℤ × ℤ,
      x ^ (((psiE2 p).1.1 * ((psiE2 p).1.1 + 1) / 2).toNat +
           ((psiE2 p).1.2 * ((psiE2 p).1.2 + 1) / 2).toNat) =
      (x ^ (p.1 * (p.1 + 1) / 2).toNat * (x ^ 4) ^ (p.1 * (p.1 - 1) / 2).toNat) *
      ((x ^ 2) ^ (p.2 * (p.2 + 1) / 2).toNat * (x ^ 3) ^ (p.2 * (p.2 - 1) / 2).toNat) := by
    intro p
    dsimp [psiE2]
    have hexp : ((2 * p.1 - p.2 - 1) * (2 * p.1 - p.2 - 1 + 1) / 2).toNat +
        ((p.1 + 2 * p.2 - 1) * (p.1 + 2 * p.2 - 1 + 1) / 2).toNat =
        ((p.1 * (p.1 + 1) / 2).toNat + 4 * (p.1 * (p.1 - 1) / 2).toNat) +
        (2 * (p.2 * (p.2 + 1) / 2).toNat + 3 * (p.2 * (p.2 - 1) / 2).toNat) := by
      zify
      have h1 := two_mul_tri_toNat (2 * p.1 - p.2 - 1)
      have h2 := two_mul_tri_toNat (p.1 + 2 * p.2 - 1)
      have h3 := two_mul_tri_toNat p.1
      have h4 := two_mul_tri_pred_toNat p.1
      have h5 := two_mul_tri_toNat p.2
      have h6 := two_mul_tri_pred_toNat p.2
      linarith [show (2 * p.1 - p.2 - 1) * (2 * p.1 - p.2 - 1 + 1) +
          (p.1 + 2 * p.2 - 1) * (p.1 + 2 * p.2 - 1 + 1) =
          (p.1 * (p.1 + 1) + 4 * (p.1 * (p.1 - 1))) +
          (2 * (p.2 * (p.2 + 1)) + 3 * (p.2 * (p.2 - 1))) by ring]
    rw [hexp, pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
  simp_rw [hterm2]
  have hs_a := fAB_summable hx0 (pow_pos hx0 4) (by rw [← pow_succ']; exact pow_lt_one₀ (le_of_lt hx0) hx1 (by omega))
  have hs_b := fAB_summable (pow_pos hx0 2) (pow_pos hx0 3) (by rw [← pow_add]; exact pow_lt_one₀ (le_of_lt hx0) hx1 (by omega))
  have hsn_a : Summable (fun m : ℤ => ‖x ^ (m * (m + 1) / 2).toNat * (x ^ 4) ^ (m * (m - 1) / 2).toNat‖) :=
    hs_a.congr fun _ => (Real.norm_of_nonneg (by positivity)).symm
  have hsn_b : Summable (fun n : ℤ => ‖(x ^ 2) ^ (n * (n + 1) / 2).toNat * (x ^ 3) ^ (n * (n - 1) / 2).toNat‖) :=
    hs_b.congr fun _ => (Real.norm_of_nonneg (by positivity)).symm
  dsimp only [fAB]
  rw [← tsum_mul_tsum_of_summable_norm hsn_a hsn_b]
  ring

private lemma theta2_eq_two_rpow_mul_psi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    theta2 q = 2 * q ^ (1 / 4 : ℝ) * psi (q ^ 2) := by
  rcases And.intro hq0 hq1 with ⟨_, _⟩
  dsimp only [theta2, psi]
  have hsum : ∑' n : ℤ, q ^ (n * (n + 1)).toNat = ∑' n : ℤ, (q ^ 2) ^ (n * (n + 1) / 2).toNat := by
    refine tsum_congr fun n => ?_
    have heq : (n * (n + 1)).toNat = 2 * (n * (n + 1) / 2).toNat := by
      zify
      have hn : 0 ≤ n * (n + 1) := by rcases le_or_gt 0 n with h | h <;> nlinarith
      rw [Int.toNat_of_nonneg hn, two_mul_tri_toNat]
    rw [heq, pow_mul]
  rw [hsum]; ring

private lemma int_mul_pred_nonneg (k : ℤ) : 0 ≤ k * (k - 1) := by
  rw [show k * (k - 1) = (k - 1) * ((k - 1) + 1) by ring]
  exact int_mul_succ_nonneg (k - 1)

private lemma two_mul_toNat_mul_succ_div_two (k : ℤ) :
    (2 : ℤ) * (k * (k + 1) / 2).toNat = k * (k + 1) := by
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg (int_mul_succ_nonneg k) (by omega)),
    Int.mul_ediv_cancel' (Int.even_mul_succ_self k).two_dvd]

private lemma two_mul_toNat_mul_pred_div_two (k : ℤ) :
    (2 : ℤ) * (k * (k - 1) / 2).toNat = k * (k - 1) := by
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg (int_mul_pred_nonneg k) (by omega)),
    Int.mul_ediv_cancel' (Int.even_mul_pred_self k).two_dvd]

private lemma theta4_eq_theta3_neg (x : ℝ) : theta4 x = theta3 (-x) := by
  dsimp only [theta4, theta3]
  refine tsum_congr fun n => ?_
  have hsign : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n.natAbs ^ 2) := by
    rw [neg_one_zpow_eq_ite, neg_one_pow_eq_ite]
    simp only [sq, Nat.even_mul, or_self, Int.natAbs_even]
  rw [hsign, neg_eq_neg_one_mul x, mul_pow]

private lemma multipliable_one_sub_pow_linear {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (a b : ℕ) (ha : 0 < a) :
    Multipliable (fun n : ℕ => 1 - q ^ (a * n + b)) := by
  have hs : Summable (fun n : ℕ => ‖-(q ^ (a * n + b))‖) := by
    have hg : Summable (fun n : ℕ => q ^ (a * n + b)) :=
      (summable_geometric_of_lt_one hq0.le hq1).comp_injective
        fun m n (h : a * m + b = a * n + b) =>
          Nat.mul_left_cancel ha (Nat.add_right_cancel h)
    refine hg.congr fun n => ?_
    rw [Real.norm_eq_abs, abs_neg, abs_pow, abs_of_pos hq0]
  simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable_norm hs

private lemma fAB_neg_pow_prod {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b c : ℕ)
    (hab : a + b = 10) (hbc : b = a + 2 * c) (hc : Even c) :
    fAB ((-q) ^ a) ((-q) ^ b) =
      E (q ^ 10) * ∏' n : ℕ, (1 - q ^ (10 * n + a)) * (1 - q ^ (10 * n + b)) := by
  have hq5_pos : 0 < q ^ 5 := pow_pos hq0 5
  have hq5_lt : q ^ 5 < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have hz : -(q ^ c)⁻¹ ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hj := jacobi_triple_product hq5_pos hq5_lt hz
  have hsum : fAB ((-q) ^ a) ((-q) ^ b) =
      ∑' k : ℤ, (q ^ 5) ^ (k.natAbs ^ 2) * (-(q ^ c)⁻¹) ^ k := by
    dsimp only [fAB]
    refine tsum_congr fun k => ?_
    set a1 : ℕ := (k * (k + 1) / 2).toNat
    set a2 : ℕ := (k * (k - 1) / 2).toNat
    have ha1 : (2 : ℤ) * a1 = k * (k + 1) := two_mul_toNat_mul_succ_div_two k
    have ha2 : (2 : ℤ) * a2 = k * (k - 1) := two_mul_toNat_mul_pred_div_two k
    have hexpZ : (a * a1 + b * a2 : ℤ) = 5 * k ^ 2 - (c : ℤ) * k := by
      have habZ : (a : ℤ) + b = 10 := by exact_mod_cast hab
      have hbcZ : (b : ℤ) = a + 2 * c := by exact_mod_cast hbc
      have h2 : (2 : ℤ) * (a * a1 + b * a2) = 2 * (5 * k ^ 2 - (c : ℤ) * k) := by
        linear_combination (a : ℤ) * ha1 + (b : ℤ) * ha2 + k ^ 2 * habZ - k * hbcZ
      omega
    have hdiff_even : Even ((a * a1 + b * a2 : ℤ) - k) := by
      have hsub : (a * a1 + b * a2 : ℤ) - k = 5 * (k * (k - 1)) + (4 - (c : ℤ)) * k := by
        rw [hexpZ]; ring
      rw [hsub]
      have hcZ : Even (c : ℤ) := (Int.even_coe_nat c).mpr hc
      have h4c : Even (4 - (c : ℤ)) := (show Even (4 : ℤ) by decide).sub hcZ
      exact ((Int.even_mul_pred_self k).mul_left 5).add (h4c.mul_right k)
    have hev : Even (a * a1 + b * a2) ↔ Even k := by
      rw [← Int.even_coe_nat (a * a1 + b * a2)]
      exact Int.even_sub.mp hdiff_even
    have hsign : (-1 : ℝ) ^ (a * a1 + b * a2) = (-1 : ℝ) ^ k := by
      simp only [neg_one_pow_eq_ite, neg_one_zpow_eq_ite, hev]
    have hq_exp : q ^ (a * a1 + b * a2) =
        (q ^ 5) ^ (k.natAbs ^ 2) * (q ^ c)⁻¹ ^ k := by
      have hexp' : ((a * a1 + b * a2 : ℕ) : ℤ) = 5 * ((k.natAbs ^ 2 : ℕ) : ℤ) - (c : ℤ) * k := by
        push_cast
        rw [sq_abs]
        exact hexpZ
      rw [← zpow_natCast q, hexp', zpow_sub₀ hq0.ne', div_eq_mul_inv, zpow_mul, zpow_mul,
        zpow_ofNat, zpow_natCast, zpow_natCast, inv_zpow (q ^ c) k]
    calc ((-q) ^ a) ^ a1 * ((-q) ^ b) ^ a2
        = ((-1 : ℝ) * q) ^ (a * a1) * ((-1 : ℝ) * q) ^ (b * a2) := by
            rw [← neg_eq_neg_one_mul, ← pow_mul, ← pow_mul]
      _ = (-1 : ℝ) ^ (a * a1 + b * a2) * q ^ (a * a1 + b * a2) := by
            rw [mul_pow, mul_pow, pow_add, pow_add]; ring
      _ = (-1 : ℝ) ^ k * ((q ^ 5) ^ (k.natAbs ^ 2) * (q ^ c)⁻¹ ^ k) := by
            rw [hsign, hq_exp]
      _ = (q ^ 5) ^ (k.natAbs ^ 2) * (-(q ^ c)⁻¹) ^ k := by
            rw [neg_eq_neg_one_mul (q ^ c)⁻¹, mul_zpow]; ring
  rw [hsum, hj, show (q ^ 5) ^ 2 = q ^ 10 by ring]
  congr 1
  refine tprod_congr fun n => ?_
  have h1' : -(q ^ c)⁻¹ * (q ^ 5) ^ (2 * n + 1) = -(q ^ (10 * n + a)) := by
    rw [← pow_mul, show 5 * (2 * n + 1) = c + (10 * n + a) by omega, pow_add, neg_mul,
      inv_mul_cancel_left₀ (pow_ne_zero c hq0.ne')]
  have h2' : (-(q ^ c)⁻¹)⁻¹ * (q ^ 5) ^ (2 * n + 1) = -(q ^ (10 * n + b)) := by
    rw [inv_neg, inv_inv, ← pow_mul, neg_mul, ← pow_add,
      show c + 5 * (2 * n + 1) = 10 * n + b by omega]
  rw [h1', h2', ← sub_eq_add_neg, ← sub_eq_add_neg]

private def rotPow5 (k : Fin 4) (z : ℤ × ℤ) : ℤ × ℤ :=
  if k = 0 then z
  else if k = 1 then (z.2, -z.1)
  else if k = 2 then (-z.1, -z.2)
  else (-z.2, z.1)

private def rotInv5 (k : Fin 4) (z : ℤ × ℤ) : ℤ × ℤ :=
  if k = 0 then z
  else if k = 1 then (-z.2, z.1)
  else if k = 2 then (-z.1, -z.2)
  else (z.2, -z.1)

private def invIdx5 (r : ℤ) : Fin 4 :=
  if r = 3 then 0 else if r = 1 then 1 else if r = 2 then 2 else 3

private lemma eRot_left_inv_aux (k : Fin 4) (x y : ℤ) (hz : (2 * x + y) % 5 = 3) :
    invIdx5 ((2 * (rotPow5 k (x, y)).1 + (rotPow5 k (x, y)).2) % 5) = k ∧
    rotInv5 (invIdx5 ((2 * (rotPow5 k (x, y)).1 + (rotPow5 k (x, y)).2) % 5))
      (rotPow5 k (x, y)) = (x, y) := by
  fin_cases k
  · change invIdx5 ((2 * x + y) % 5) = 0 ∧ rotInv5 (invIdx5 ((2 * x + y) % 5)) (x, y) = (x, y)
    rw [hz]
    simp [invIdx5, rotInv5]
  · change invIdx5 ((2 * y + -x) % 5) = 1 ∧ rotInv5 (invIdx5 ((2 * y + -x) % 5)) (y, -x) = (x, y)
    rw [show (2 * y + -x) % 5 = 1 by omega]
    simp [invIdx5, rotInv5]
  · change invIdx5 ((2 * -x + -y) % 5) = 2 ∧
      rotInv5 (invIdx5 ((2 * -x + -y) % 5)) (-x, -y) = (x, y)
    rw [show (2 * -x + -y) % 5 = 2 by omega]
    simp [invIdx5, rotInv5]
  · change invIdx5 ((2 * -y + x) % 5) = 3 ∧
      rotInv5 (invIdx5 ((2 * -y + x) % 5)) (-y, x) = (x, y)
    rw [show (2 * -y + x) % 5 = 4 by omega]
    simp [invIdx5, rotInv5]

private lemma theta4_sq_sub_theta4_pow_five_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    theta4 q ^ 2 - theta4 (q ^ 5) ^ 2 =
      -4 * q * fAB (-q) ((-q) ^ 9) * fAB ((-q) ^ 3) ((-q) ^ 7) := by
  have hq5_pos : 0 < q ^ 5 := pow_pos hq0 5
  have hq5_lt : q ^ 5 < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  rw [theta4_eq_theta3_neg q, theta4_eq_theta3_neg (q ^ 5), show -(q ^ 5) = (-q) ^ 5 by ring]
  let s := -q
  have hsn : Summable (fun n : ℤ => ‖s ^ (n.natAbs ^ 2)‖) := by
    refine (theta3_summable hq0 hq1).congr fun n => ?_
    rw [Real.norm_eq_abs, abs_pow, show |s| = q by simp [s, abs_of_pos hq0]]
  have hprod_norm : Summable (fun z : ℤ × ℤ => ‖s ^ (z.1.natAbs ^ 2 + z.2.natAbs ^ 2)‖) := by
    refine (summable_mul_of_summable_norm (f := fun n : ℤ => ‖s ^ (n.natAbs ^ 2)‖)
      (g := fun n : ℤ => ‖s ^ (n.natAbs ^ 2)‖) (by simpa using hsn) (by simpa using hsn)).congr fun z => ?_
    rw [pow_add, norm_mul]
  have hprod : Summable (fun z : ℤ × ℤ => s ^ (z.1.natAbs ^ 2 + z.2.natAbs ^ 2)) :=
    hprod_norm.of_norm
  have h3_sq : theta3 s ^ 2 = ∑' z : ℤ × ℤ, s ^ (z.1.natAbs ^ 2 + z.2.natAbs ^ 2) := by
    dsimp only [theta3]; rw [sq, tsum_mul_tsum_of_summable_norm hsn hsn]
    exact tsum_congr fun z => (pow_add _ _ _).symm
  let S0 : Set (ℤ × ℤ) := {z | (2 * z.1 + z.2) % 5 = 0}
  rw [h3_sq, ← hprod.tsum_subtype_add_tsum_subtype_compl S0]
  have hS0 : (∑' z : ↑S0, s ^ (z.1.1.natAbs ^ 2 + z.1.2.natAbs ^ 2)) = theta3 (s ^ 5) ^ 2 := by
    let e0 : ℤ × ℤ ≃ S0 :=
      { toFun := fun p => ⟨(2 * p.1 + p.2, p.1 - 2 * p.2), by dsimp [S0]; omega⟩
        invFun := fun z => ((2 * z.1.1 + z.1.2) / 5, z.1.1 - 2 * ((2 * z.1.1 + z.1.2) / 5))
        left_inv := fun ⟨a, b⟩ => by
          ext <;> dsimp
          · have h : 2 * (2 * a + b) + (a - 2 * b) = 5 * a := by ring
            omega
          · have h : 2 * (2 * a + b) + (a - 2 * b) = 5 * a := by ring
            omega
        right_inv := fun ⟨⟨x, y⟩, hx⟩ => by dsimp [S0] at hx; ext <;> dsimp <;> omega }
    rw [← e0.tsum_eq]
    have hterm : ∀ p : ℤ × ℤ,
        s ^ ((e0 p).1.1.natAbs ^ 2 + (e0 p).1.2.natAbs ^ 2) =
        (s ^ 5) ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
      intro p; dsimp [e0]
      have hsq : (2 * p.1 + p.2).natAbs ^ 2 + (p.1 - 2 * p.2).natAbs ^ 2 =
          5 * (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
        zify
        simp only [sq_abs]
        ring
      rw [hsq, pow_mul]
    simp_rw [hterm]
    have hsn5 : Summable (fun n : ℤ => ‖(s ^ 5) ^ (n.natAbs ^ 2)‖) := by
      refine (theta3_summable hq5_pos hq5_lt).congr fun n => ?_
      rw [Real.norm_eq_abs, abs_pow, show |s ^ 5| = q ^ 5 by simp [s, abs_of_pos hq0]]
    dsimp only [theta3]; rw [sq, tsum_mul_tsum_of_summable_norm hsn5 hsn5]
    exact tsum_congr fun p => pow_add _ _ _
  rw [hS0, add_sub_cancel_left]
  let S3 : Set (ℤ × ℤ) := {z | (2 * z.1 + z.2) % 5 = 3}
  let eRot : Fin 4 × S3 ≃ (S0ᶜ : Set (ℤ × ℤ)) :=
    { toFun := fun ⟨k, z⟩ => ⟨rotPow5 k z.1, by
        intro h0; dsimp [S0] at h0
        have hz : (2 * z.1.1 + z.1.2) % 5 = 3 := z.2
        fin_cases k <;> simp [rotPow5] at h0 <;> omega⟩
      invFun := fun z =>
        let r := (2 * z.1.1 + z.1.2) % 5
        ⟨invIdx5 r, ⟨rotInv5 (invIdx5 r) z.1, by
          dsimp [S3]; have hne : r ≠ 0 := z.2
          have hrg : 0 ≤ r ∧ r < 5 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
          have hr14 : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
          rcases hr14 with h | h | h | h <;> (rw [h]; simp [invIdx5, rotInv5]; omega)⟩⟩
      left_inv := fun ⟨k, ⟨⟨x, y⟩, hz⟩⟩ =>
        let ⟨h1, h2⟩ := eRot_left_inv_aux k x y hz
        Prod.ext h1 (Subtype.ext h2)
      right_inv := fun ⟨⟨x, y⟩, hne⟩ => by
        change (2 * x + y) % 5 ≠ 0 at hne
        have hrg : 0 ≤ (2 * x + y) % 5 ∧ (2 * x + y) % 5 < 5 :=
          ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
        have hr14 : (2 * x + y) % 5 = 1 ∨ (2 * x + y) % 5 = 2 ∨
            (2 * x + y) % 5 = 3 ∨ (2 * x + y) % 5 = 4 := by omega
        rcases hr14 with h | h | h | h <;>
          simp [invIdx5, rotInv5, rotPow5, h] }
  rw [← eRot.tsum_eq]
  have hrot_norm : ∀ (k : Fin 4) (z : ℤ × ℤ),
      (rotPow5 k z).1.natAbs ^ 2 + (rotPow5 k z).2.natAbs ^ 2 = z.1.natAbs ^ 2 + z.2.natAbs ^ 2 := by
    intro k z; fin_cases k <;> simp [rotPow5, Int.natAbs_neg] <;> ring
  have hsum_fin4 : (∑' p : Fin 4 × S3,
      s ^ ((eRot p).1.1.natAbs ^ 2 + (eRot p).1.2.natAbs ^ 2)) =
      4 * ∑' z : S3, s ^ (z.1.1.natAbs ^ 2 + z.1.2.natAbs ^ 2) := by
    have h1' : (fun p : Fin 4 × S3 => s ^ ((eRot p).1.1.natAbs ^ 2 + (eRot p).1.2.natAbs ^ 2)) =
        fun p => (1 : ℝ) * s ^ (p.2.1.1.natAbs ^ 2 + p.2.1.2.natAbs ^ 2) := by
      ext ⟨k, z⟩; dsimp [eRot]; rw [hrot_norm, one_mul]
    rw [h1']
    have hsn_f : Summable (fun _ : Fin 4 => ‖(1 : ℝ)‖) := Summable.of_finite
    have hsn_z : Summable (fun z : S3 => ‖s ^ (z.1.1.natAbs ^ 2 + z.1.2.natAbs ^ 2)‖) :=
      hprod_norm.subtype S3
    rw [← tsum_mul_tsum_of_summable_norm hsn_f hsn_z, tsum_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  rw [hsum_fin4]
  let e3 : ℤ × ℤ ≃ S3 :=
    { toFun := fun p => ⟨(2 * p.1 + p.2 - 1, p.1 - 2 * p.2), by dsimp [S3]; omega⟩
      invFun := fun z => ((2 * z.1.1 + z.1.2 + 2) / 5, (z.1.1 - 2 * z.1.2 + 1) / 5)
      left_inv := fun ⟨m, n⟩ => by ext <;> dsimp <;> omega
      right_inv := fun ⟨⟨x, y⟩, hx⟩ => by
        dsimp [S3] at hx; have hy : (x - 2 * y) % 5 = 4 := by omega
        ext <;> dsimp <;> omega }
  rw [← e3.tsum_eq]
  have hterm3 : ∀ p : ℤ × ℤ,
      s ^ ((e3 p).1.1.natAbs ^ 2 + (e3 p).1.2.natAbs ^ 2) =
      s * ((s ^ (p.1 * (p.1 + 1) / 2).toNat * (s ^ 9) ^ (p.1 * (p.1 - 1) / 2).toNat) *
           ((s ^ 3) ^ (p.2 * (p.2 + 1) / 2).toNat * (s ^ 7) ^ (p.2 * (p.2 - 1) / 2).toNat)) := by
    intro p; dsimp [e3]
    have ha1 := two_mul_toNat_mul_succ_div_two p.1
    have ha2 := two_mul_toNat_mul_pred_div_two p.1
    have hb1 := two_mul_toNat_mul_succ_div_two p.2
    have hb2 := two_mul_toNat_mul_pred_div_two p.2
    have hsq : (2 * p.1 + p.2 - 1).natAbs ^ 2 + (p.1 - 2 * p.2).natAbs ^ 2 =
        1 + ((p.1 * (p.1 + 1) / 2).toNat + 9 * (p.1 * (p.1 - 1) / 2).toNat +
          (3 * (p.2 * (p.2 + 1) / 2).toNat + 7 * (p.2 * (p.2 - 1) / 2).toNat)) := by
      have hmulZ : (2 : ℤ) * ((2 * p.1 + p.2 - 1) ^ 2 + (p.1 - 2 * p.2) ^ 2) =
          2 * (1 + ((p.1 * (p.1 + 1) / 2).toNat : ℤ) + 9 * (p.1 * (p.1 - 1) / 2).toNat +
            3 * (p.2 * (p.2 + 1) / 2).toNat + 7 * (p.2 * (p.2 - 1) / 2).toNat) := by
        linear_combination -ha1 - 9 * ha2 - 3 * hb1 - 7 * hb2
      zify
      simp only [sq_abs]
      omega
    rw [hsq, pow_add, pow_one, pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
  simp_rw [hterm3, tsum_mul_left]
  have hsn_a : Summable (fun m : ℤ => ‖s ^ (m * (m + 1) / 2).toNat * (s ^ 9) ^ (m * (m - 1) / 2).toNat‖) := by
    refine (fAB_summable hq0 (pow_pos hq0 9)
      (by rw [← pow_succ']; exact pow_lt_one₀ hq0.le hq1 (by omega))).congr fun m => ?_
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, s, abs_neg, abs_of_pos hq0]
  have hsn_b : Summable (fun n : ℤ => ‖(s ^ 3) ^ (n * (n + 1) / 2).toNat * (s ^ 7) ^ (n * (n - 1) / 2).toNat‖) := by
    refine (fAB_summable (pow_pos hq0 3) (pow_pos hq0 7)
      (by rw [← pow_add]; exact pow_lt_one₀ hq0.le hq1 (by omega))).congr fun n => ?_
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, s, abs_neg, abs_of_pos hq0]
  dsimp only [fAB]
  rw [← tsum_mul_tsum_of_summable_norm hsn_a hsn_b]
  dsimp only [s]; ring

private lemma quintic_theta_product_16 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ((theta3 q / theta3 (q ^ 5)) ^ 2 - 1) *
    (1 - (theta4 q / theta4 (q ^ 5)) ^ 2) *
    ((theta2 q / theta2 (q ^ 5)) ^ 2 - 1) = 16 := by
  have hq5_pos : 0 < q ^ 5 := pow_pos hq0 5
  have hq5_lt : q ^ 5 < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega)
  have hq2_pos : 0 < q ^ 2 := pow_pos hq0 2
  have hq2_lt : q ^ 2 < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega)
  have hq10_pos : 0 < q ^ 10 := pow_pos hq0 10
  have hq10_lt : q ^ 10 < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega)
  have hE10 := tprod_one_sub_pos (le_of_lt hq10_pos) hq10_lt
  have hA_eq : theta3 (q ^ 5) = E (q ^ 10) * chi (q ^ 5) ^ 2 := by
    rw [theta3_prod hq5_pos hq5_lt, show (q ^ 5) ^ 2 = q ^ 10 by ring]
  have hB_eq : theta4 (q ^ 5) = E (q ^ 10) * chi (- (q ^ 5)) ^ 2 := by
    rw [theta4_prod hq5_pos hq5_lt, show (q ^ 5) ^ 2 = q ^ 10 by ring]
  have hC_eq : theta2 (q ^ 5) = 2 * (q ^ 5) ^ (1 / 4 : ℝ) * E (q ^ 10) * chiEven (q ^ 5) ^ 2 := by
    rw [theta2_prod hq5_pos hq5_lt, show (q ^ 5) ^ 2 = q ^ 10 by ring]
  have h1 : theta3 q ^ 2 - theta3 (q ^ 5) ^ 2 = 4 * q * E (q ^ 10) ^ 2 * (chi q / chi (q ^ 5)) := by
    rw [theta3_sq_sub_theta5_sq hq0 hq1, mul_assoc (4 * q), fAB_odd_quintic_prod hq0 hq1]; ring
  have h2_neg : theta4 q ^ 2 - theta4 (q ^ 5) ^ 2 =
      - (4 * q * E (q ^ 10) ^ 2 * (chi (-q) / chi (-(q ^ 5)))) := by
    have h4_diff := theta4_sq_sub_theta4_pow_five_sq hq0 hq1
    have hfab1 : fAB (-q) ((-q) ^ 9) =
        E (q ^ 10) * ∏' n : ℕ, (1 - q ^ (10 * n + 1)) * (1 - q ^ (10 * n + 9)) := by
      simpa using fAB_neg_pow_prod hq0 hq1 1 9 4 (by omega) (by omega) (by decide)
    have hfab2 : fAB ((-q) ^ 3) ((-q) ^ 7) =
        E (q ^ 10) * ∏' n : ℕ, (1 - q ^ (10 * n + 3)) * (1 - q ^ (10 * n + 7)) :=
      fAB_neg_pow_prod hq0 hq1 3 7 2 (by omega) (by omega) (by decide)
    have hneg_prod : fAB (-q) ((-q) ^ 9) * fAB ((-q) ^ 3) ((-q) ^ 7) =
        E (q ^ 10) ^ 2 * (chi (-q) / chi (-(q ^ 5))) := by
      rw [hfab1, hfab2]
      have hm_n := multipliable_one_add_odd (by simp [abs_of_pos hq0, hq1] : |-q| < 1)
      have hodd : ∀ m : ℕ, 1 + (-q) ^ (2 * m + 1) = 1 - q ^ (2 * m + 1) := by
        intro m; rw [pow_add, pow_one, pow_mul, neg_sq]; ring
      have hm_lin : ∀ r : ℕ, Multipliable (fun n : ℕ => 1 + (-q) ^ (2 * (5 * n + r) + 1)) := by
        intro r
        have hm' := multipliable_one_sub_pow_linear hq0 hq1 10 (2 * r + 1) (by omega)
        refine hm'.congr fun n => ?_
        rw [hodd, show 2 * (5 * n + r) + 1 = 10 * n + (2 * r + 1) by ring]
      have hsplit5 := prod_split_mod_five hm_n (hm_lin 0) (hm_lin 1) (hm_lin 2) (hm_lin 3) (hm_lin 4)
      have hchin5 := chi_neg_pos (le_of_lt hq5_pos) hq5_lt
      have hchi_eq : chi (-q) =
          (∏' n : ℕ, (1 - q ^ (10 * n + 1))) *
          (∏' n : ℕ, (1 - q ^ (10 * n + 3))) *
          chi (-(q ^ 5)) *
          (∏' n : ℕ, (1 - q ^ (10 * n + 7))) *
          (∏' n : ℕ, (1 - q ^ (10 * n + 9))) := by
        dsimp only [chi] at hsplit5 ⊢
        rw [hsplit5]
        have hodd5 : ∀ m : ℕ, 1 + (-(q ^ 5)) ^ (2 * m + 1) = 1 - q ^ (10 * m + 5) := by
          intro m; rw [pow_add, pow_one, pow_mul, neg_sq, ← pow_mul]; congr 1; ring
        simp_rw [hodd5]
        congr 1; congr 1; congr 1; congr 1
        · refine tprod_congr fun n => by rw [hodd]; congr 2; ring
        · refine tprod_congr fun n => by rw [hodd]; congr 2; ring
        · refine tprod_congr fun n => by rw [hodd]; congr 2; ring
        · refine tprod_congr fun n => by rw [hodd]; congr 2; ring
        · refine tprod_congr fun n => by rw [hodd]; congr 2; ring
      have ha1 := multipliable_one_sub_pow_linear hq0 hq1 10 1 (by omega)
      have hb1 := multipliable_one_sub_pow_linear hq0 hq1 10 9 (by omega)
      have ha2 := multipliable_one_sub_pow_linear hq0 hq1 10 3 (by omega)
      have hb2 := multipliable_one_sub_pow_linear hq0 hq1 10 7 (by omega)
      have hdiv : (∏' n : ℕ, (1 - q ^ (10 * n + 1))) * (∏' n : ℕ, (1 - q ^ (10 * n + 9))) *
          ((∏' n : ℕ, (1 - q ^ (10 * n + 3))) * (∏' n : ℕ, (1 - q ^ (10 * n + 7)))) =
          chi (-q) / chi (-(q ^ 5)) := by
        rw [eq_div_iff (ne_of_gt hchin5), hchi_eq]; ring
      calc (E (q ^ 10) * ∏' n : ℕ, (1 - q ^ (10 * n + 1)) * (1 - q ^ (10 * n + 9))) *
            (E (q ^ 10) * ∏' n : ℕ, (1 - q ^ (10 * n + 3)) * (1 - q ^ (10 * n + 7)))
          = E (q ^ 10) ^ 2 *
              (((∏' n : ℕ, (1 - q ^ (10 * n + 1))) * (∏' n : ℕ, (1 - q ^ (10 * n + 9)))) *
               ((∏' n : ℕ, (1 - q ^ (10 * n + 3))) * (∏' n : ℕ, (1 - q ^ (10 * n + 7))))) := by
              rw [(ha1.hasProd.mul hb1.hasProd).tprod_eq, (ha2.hasProd.mul hb2.hasProd).tprod_eq]; ring
        _ = E (q ^ 10) ^ 2 * (chi (-q) / chi (-(q ^ 5))) := by rw [hdiv]
    rw [h4_diff, mul_assoc (-4 * q), hneg_prod]; ring
  have h3 : theta2 q ^ 2 - theta2 (q ^ 5) ^ 2 =
      4 * q ^ (1 / 2 : ℝ) * E (q ^ 10) ^ 2 * (chi (- (q ^ 10)) / chi (- (q ^ 2))) := by
    have hpsi := psi_sq_sub_x_psi5_sq hq2_pos hq2_lt
    rw [show (q ^ 2) ^ 5 = q ^ 10 by ring] at hpsi
    rw [fAB_all_quintic_prod hq2_pos hq2_lt, show (q ^ 2) ^ 5 = q ^ 10 by ring] at hpsi
    rw [theta2_eq_two_rpow_mul_psi hq0 hq1, theta2_eq_two_rpow_mul_psi hq5_pos hq5_lt]
    have hq_sq : (q ^ (1 / 4 : ℝ)) ^ 2 = q ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hq0)]; norm_num
    have hq5_sq : ((q ^ 5) ^ (1 / 4 : ℝ)) ^ 2 = q ^ (1 / 2 : ℝ) * q ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast q 5,
        ← Real.rpow_mul (le_of_lt hq0), ← Real.rpow_natCast q 2, ← Real.rpow_add hq0]
      congr 1; norm_num
    calc (2 * q ^ (1 / 4 : ℝ) * psi (q ^ 2)) ^ 2 -
          (2 * (q ^ 5) ^ (1 / 4 : ℝ) * psi ((q ^ 5) ^ 2)) ^ 2
        = 4 * (q ^ (1 / 4 : ℝ)) ^ 2 * psi (q ^ 2) ^ 2 -
            4 * ((q ^ 5) ^ (1 / 4 : ℝ)) ^ 2 * psi (q ^ 10) ^ 2 := by
          rw [show (q ^ 5) ^ 2 = q ^ 10 by ring]; ring
      _ = 4 * q ^ (1 / 2 : ℝ) * (psi (q ^ 2) ^ 2 - q ^ 2 * psi (q ^ 10) ^ 2) := by
          rw [hq_sq, hq5_sq]; ring
      _ = 4 * q ^ (1 / 2 : ℝ) * (E (q ^ 10) ^ 2 * (chi (-(q ^ 10)) / chi (-(q ^ 2)))) := by rw [hpsi]
      _ = 4 * q ^ (1 / 2 : ℝ) * E (q ^ 10) ^ 2 * (chi (-(q ^ 10)) / chi (-(q ^ 2))) := by ring
  have hchi5_pos := chi_pos (le_of_lt hq5_pos) hq5_lt
  have hchin5_pos := chi_neg_pos (le_of_lt hq5_pos) hq5_lt
  have hchie5_pos := chiEven_pos (le_of_lt hq5_pos) hq5_lt
  have hchi1_pos := chi_pos (le_of_lt hq0) hq1
  have hchin1_pos := chi_neg_pos (le_of_lt hq0) hq1
  have hchin2_pos := chi_neg_pos (le_of_lt hq2_pos) hq2_lt
  have hchin10_pos := chi_neg_pos (le_of_lt hq10_pos) hq10_lt
  have hA_pos : 0 < theta3 (q ^ 5) := by rw [hA_eq]; positivity
  have hB_pos : 0 < theta4 (q ^ 5) := by rw [hB_eq]; positivity
  have hC_pos : 0 < theta2 (q ^ 5) := by
    rw [hC_eq]; exact mul_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hq5_pos _)) hE10)
      (pow_pos hchie5_pos 2)
  have hf1 : (theta3 q / theta3 (q ^ 5)) ^ 2 - 1 = 4 * q * (chi q / chi (q ^ 5) ^ 5) := by
    rw [div_pow, div_sub_one (ne_of_gt (pow_pos hA_pos 2)), h1, hA_eq]
    field_simp [ne_of_gt hE10, ne_of_gt hchi5_pos]
  have hf2 : 1 - (theta4 q / theta4 (q ^ 5)) ^ 2 = 4 * q * (chi (-q) / chi (-(q ^ 5)) ^ 5) := by
    rw [div_pow, one_sub_div (ne_of_gt (pow_pos hB_pos 2)),
      show theta4 (q ^ 5) ^ 2 - theta4 q ^ 2 = -(theta4 q ^ 2 - theta4 (q ^ 5) ^ 2) by ring,
      h2_neg, hB_eq]
    field_simp [ne_of_gt hE10, ne_of_gt hchin5_pos]
  have hf3 : (theta2 q / theta2 (q ^ 5)) ^ 2 - 1 =
      q ^ (-2 : ℝ) * (chi (-(q ^ 10)) / (chi (- (q ^ 2)) * chiEven (q ^ 5) ^ 4)) := by
    rw [div_pow, div_sub_one (ne_of_gt (pow_pos hC_pos 2)), h3, hC_eq]
    have hq5_2 : ((q ^ 5) ^ (1 / 4 : ℝ)) ^ 2 = q ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast q 5,
        ← Real.rpow_mul (le_of_lt hq0)]
      congr 1; norm_num
    have hq_exp : q ^ (1 / 2 : ℝ) = q ^ (-2 : ℝ) * q ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_add hq0]; congr 1; norm_num
    rw [mul_pow, mul_pow, mul_pow, hq5_2, hq_exp]
    field_simp [ne_of_gt hE10, ne_of_gt hchie5_pos, ne_of_gt (Real.rpow_pos_of_pos hq0 (5 / 2)),
      ne_of_gt hchin2_pos]
    ring
  have hchi_sq_rel : ∀ (x : ℝ), |x| < 1 → chi x * chi (-x) = chi (-(x ^ 2)) := by
    intro x hx
    have h1x := (multipliable_one_add_odd hx).hasProd
    have h2x := (multipliable_one_add_odd (by simpa using hx : |-x| < 1)).hasProd
    have hm := h1x.mul h2x
    have heq : (fun n : ℕ => (1 + x ^ (2 * n + 1)) * (1 + (-x) ^ (2 * n + 1))) =
        fun n => 1 + (-(x ^ 2)) ^ (2 * n + 1) := by
      ext n
      have hsq : (x ^ 2) ^ (2 * n + 1) = (x ^ (2 * n + 1)) ^ 2 := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      rw [Odd.neg_pow ⟨n, rfl⟩ x, Odd.neg_pow ⟨n, rfl⟩ (x ^ 2), hsq]
      ring
    rw [heq] at hm
    exact hm.tprod_eq.symm
  have hrel1 := hchi_sq_rel q (by rwa [abs_of_pos hq0])
  have hrel5 := hchi_sq_rel (q ^ 5) (by rwa [abs_of_pos hq5_pos])
  rw [show (q ^ 5) ^ 2 = q ^ 10 by ring] at hrel5
  have heuler5 := chi_mul_chi_neg_mul_chiEven (by rwa [abs_of_pos hq5_pos] : |q ^ 5| < 1)
  have hq_2 : q * q * q ^ (-2 : ℝ) = 1 := by
    rw [show q * q = q ^ (2 : ℝ) by rw [Real.rpow_two]; ring, ← Real.rpow_add hq0]; norm_num
  rw [hf1, hf2, hf3]
  calc (4 * q * (chi q / chi (q ^ 5) ^ 5)) *
        (4 * q * (chi (-q) / chi (-(q ^ 5)) ^ 5)) *
        (q ^ (-2 : ℝ) * (chi (-(q ^ 10)) / (chi (-(q ^ 2)) * chiEven (q ^ 5) ^ 4)))
      = 16 * (q * q * q ^ (-2 : ℝ)) *
          ((chi q * chi (-q)) / chi (-(q ^ 2))) *
          (chi (-(q ^ 10)) / (chi (q ^ 5) ^ 5 * chi (-(q ^ 5)) ^ 5 * chiEven (q ^ 5) ^ 4)) := by ring
    _ = 16 * 1 * 1 * (chi (-(q ^ 10)) /
          ((chi (q ^ 5) * chi (-(q ^ 5))) * (chi (q ^ 5) * chi (-(q ^ 5)) * chiEven (q ^ 5)) ^ 4)) := by
          rw [hq_2, hrel1, div_self (ne_of_gt hchin2_pos)]; ring
    _ = 16 := by rw [heuler5, hrel5]; field_simp [ne_of_gt hchin10_pos]

/-! ### Part 5: Poisson Summation and Final Algebraic Elimination -/

private lemma theta3_poisson {a : ℝ} (ha : 0 < a) :
    theta3 (Real.exp (-Real.pi * a)) = a ^ (-(1 / 2 : ℝ)) * theta3 (Real.exp (-Real.pi / a)) := by
  have h := Real.tsum_exp_neg_mul_int_sq ha
  have hexp : ∀ c : ℝ, theta3 (Real.exp c) = ∑' n : ℤ, Real.exp (c * (n : ℝ) ^ 2) := by
    intro c
    dsimp only [theta3]
    refine tsum_congr fun n => ?_
    rw [← Real.exp_nat_mul]
    congr 1
    have hsq : (n.natAbs : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
    push_cast
    rw [hsq, mul_comm]
  rw [hexp (-Real.pi * a), hexp (-Real.pi / a), h, one_div, Real.rpow_neg (le_of_lt ha)]

private lemma theta4_add_theta3 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    theta4 q + theta3 q = 2 * theta3 (q ^ 4) := by
  have hs3 := theta3_summable hq0 hq1
  have hs4 := theta4_summable hq0 hq1
  dsimp only [theta4, theta3]
  rw [← hs4.tsum_add hs3]
  let Se : Set ℤ := {n | Even n}
  have hsum := hs4.add hs3
  rw [← hsum.tsum_subtype_add_tsum_subtype_compl Se]
  have hcompl : (∑' n : ↑Seᶜ, ((-1 : ℝ) ^ n.1 * q ^ (n.1.natAbs ^ 2) + q ^ (n.1.natAbs ^ 2))) = 0 := by
    have hzero : ∀ n : ↑Seᶜ, (-1 : ℝ) ^ n.1 * q ^ (n.1.natAbs ^ 2) + q ^ (n.1.natAbs ^ 2) = 0 := by
      intro n
      obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp n.2
      have hm1 : (-1 : ℝ) ^ n.1 = -1 := by
        rw [hk, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]
        norm_num
      rw [hm1]; ring
    simp [hzero]
  rw [hcompl, add_zero]
  let e : ℤ ≃ Se :=
    { toFun := fun k => ⟨2 * k, ⟨k, by ring⟩⟩
      invFun := fun n => n.1 / 2
      left_inv := fun k => by dsimp; omega
      right_inv := fun ⟨n, ⟨k, hk⟩⟩ => by ext; dsimp; omega }
  rw [← e.tsum_eq]
  have hterm : ∀ k : ℤ,
      ((-1 : ℝ) ^ (e k).1 * q ^ ((e k).1.natAbs ^ 2) + q ^ ((e k).1.natAbs ^ 2)) =
      2 * (q ^ 4) ^ (k.natAbs ^ 2) := by
    intro k; dsimp [e]
    have hm1 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [zpow_mul]; norm_num
    rw [hm1, Int.natAbs_mul, mul_pow, show (2 : ℤ).natAbs ^ 2 = 4 by decide, mul_comm 4 _, pow_mul]
    ring
  simp_rw [hterm, tsum_mul_left]

private lemma theta3_quarter_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    theta3 (q ^ (1 / 4 : ℝ)) = theta3 q + theta2 q := by
  have hq4_pos : 0 < q ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hq4_lt : q ^ (1 / 4 : ℝ) < 1 := Real.rpow_lt_one (le_of_lt hq0) hq1 (by norm_num)
  have hs := theta3_summable hq4_pos hq4_lt
  let Se : Set ℤ := {n | Even n}
  dsimp only [theta3]
  rw [← hs.tsum_subtype_add_tsum_subtype_compl Se]
  let e1 : ℤ ≃ Se :=
    { toFun := fun k => ⟨2 * k, ⟨k, by ring⟩⟩
      invFun := fun n => n.1 / 2
      left_inv := fun k => by dsimp; omega
      right_inv := fun ⟨n, ⟨k, hk⟩⟩ => by ext; dsimp; omega }
  let e2 : ℤ ≃ (Seᶜ : Set ℤ) :=
    { toFun := fun k => ⟨2 * k + 1, fun ⟨m, hm⟩ => by omega⟩
      invFun := fun n => (n.1 - 1) / 2
      left_inv := fun k => by dsimp; omega
      right_inv := fun ⟨n, hne⟩ => by
        obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hne
        ext; dsimp; omega }
  rw [← e1.tsum_eq, ← e2.tsum_eq]
  have ht1 : ∀ k : ℤ, (q ^ (1 / 4 : ℝ)) ^ ((e1 k).1.natAbs ^ 2) = q ^ (k.natAbs ^ 2) := by
    intro k; dsimp [e1]
    rw [Int.natAbs_mul, mul_pow, show (2 : ℤ).natAbs ^ 2 = 4 by decide,
      ← Real.rpow_natCast (q ^ (1 / 4 : ℝ)), ← Real.rpow_mul (le_of_lt hq0),
      show (1 / 4 : ℝ) * ((4 * k.natAbs ^ 2 : ℕ) : ℝ) = ((k.natAbs ^ 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have ht2 : ∀ k : ℤ, (q ^ (1 / 4 : ℝ)) ^ ((e2 k).1.natAbs ^ 2) =
      q ^ (1 / 4 : ℝ) * q ^ (k * (k + 1)).toNat := by
    intro k; dsimp [e2]
    have hsq : ((2 * k + 1).natAbs ^ 2 : ℤ) = (2 * k + 1) ^ 2 := by exact_mod_cast Int.natAbs_sq _
    have hk0 : 0 ≤ k * (k + 1) := by
      rcases le_or_gt 0 k with hk | hk
      · positivity
      · exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt hk) (by omega)
    have htoNat : ((k * (k + 1)).toNat : ℤ) = k * (k + 1) := Int.toNat_of_nonneg hk0
    have heq : (((2 * k + 1).natAbs ^ 2 : ℕ) : ℝ) = 1 + 4 * ((k * (k + 1)).toNat : ℝ) := by
      have hi : ((2 * k + 1).natAbs ^ 2 : ℤ) = 1 + 4 * ((k * (k + 1)).toNat : ℤ) := by
        rw [hsq, htoNat]; ring
      exact_mod_cast hi
    rw [← Real.rpow_natCast (q ^ (1 / 4 : ℝ)), ← Real.rpow_mul (le_of_lt hq0), heq,
      show (1 / 4 : ℝ) * (1 + 4 * ((k * (k + 1)).toNat : ℝ)) =
        (1 / 4 : ℝ) + ((k * (k + 1)).toNat : ℝ) by ring,
      Real.rpow_add hq0, Real.rpow_natCast]
  simp_rw [ht1, ht2, tsum_mul_left]
  rfl

private lemma theta4_poisson {a : ℝ} (ha : 0 < a) :
    theta4 (Real.exp (-Real.pi * a)) = a ^ (-(1 / 2 : ℝ)) * theta2 (Real.exp (-Real.pi / a)) := by
  let q := Real.exp (-Real.pi * a)
  let q' := Real.exp (-Real.pi / a)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hq'0 : 0 < q' := Real.exp_pos _
  have hq'1 : q' < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) ha)
  have hadd := theta4_add_theta3 hq0 hq1
  have h4a : q ^ 4 = Real.exp (-Real.pi * (4 * a)) := by
    dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h4q' : Real.exp (-Real.pi / (4 * a)) = q' ^ (1 / 4 : ℝ) := by
    dsimp only [q']; rw [← Real.exp_mul]; congr 1; ring
  have hp1 := theta3_poisson ha
  have hp4 := theta3_poisson (by positivity : 0 < 4 * a)
  rw [← h4a, h4q', theta3_quarter_eq hq'0 hq'1] at hp4
  have h4_rpow : (4 * a) ^ (-(1 / 2 : ℝ)) = (1 / 2 : ℝ) * a ^ (-(1 / 2 : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) (le_of_lt ha),
      show (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num]
  rw [h4_rpow] at hp4
  change theta4 q + theta3 q = 2 * theta3 (q ^ 4) at hadd
  change theta3 q = a ^ (-(1 / 2 : ℝ)) * theta3 q' at hp1
  linarith

private lemma theta2_poisson {a : ℝ} (ha : 0 < a) :
    theta2 (Real.exp (-Real.pi * a)) = a ^ (-(1 / 2 : ℝ)) * theta4 (Real.exp (-Real.pi / a)) := by
  have h := theta4_poisson (inv_pos.mpr ha)
  rw [div_inv_eq_mul, show -Real.pi * a⁻¹ = -Real.pi / a by ring] at h
  have hrpow : (a⁻¹) ^ (-(1 / 2 : ℝ)) = a ^ (1 / 2 : ℝ) := by
    rw [Real.inv_rpow (le_of_lt ha), ← Real.rpow_neg (le_of_lt ha)]
    congr 1; ring
  rw [hrpow] at h
  calc theta2 (Real.exp (-Real.pi * a))
      = a ^ (-(1 / 2 : ℝ)) * (a ^ (1 / 2 : ℝ) * theta2 (Real.exp (-Real.pi * a))) := by
        rw [← mul_assoc, ← Real.rpow_add ha]; norm_num
    _ = a ^ (-(1 / 2 : ℝ)) * theta4 (Real.exp (-Real.pi / a)) := by rw [← h]

private lemma quintic_alg_elim {u v w s p r2 : ℝ} (hr2 : r2 ^ 2 = 2)
    (hu_pos : 0 < u) (hv_pos : 0 < v) (hw_pos : 0 < w)
    (hs : s = r2 * (v + w)) (hp : p = 2 * v * w)
    (hquart : u ^ 2 = v ^ 2 + w ^ 2)
    (heq1 : (1 / u - 1) * (1 - 1 / (r2 * v)) * (1 / (r2 * w) - 1) = 16)
    (heq2 : (5 * u - 1) * (1 - 5 * r2 * w) * (5 * r2 * v - 1) = 16) :
    25 * u ^ 2 - 20 * u - 1 = 0 ∧ p / u ^ 2 = (1 - u) ^ 2 / ((5 * u - 1) ^ 2 * u ^ 2) := by
  have hr2_ne : r2 ≠ 0 := by
    intro h
    rw [h] at hr2
    norm_num at hr2
  have hs_sq : s ^ 2 - 2 * p - 2 * u ^ 2 = 0 := by
    linear_combination (s + r2 * (v + w)) * hs + (v + w) ^ 2 * hr2 - 2 * hp - 2 * hquart
  have hmul : u * (r2 * v) * (r2 * w) * 16 =
      u * (r2 * v) * (r2 * w) * ((1 / u - 1) * (1 - 1 / (r2 * v)) * (1 / (r2 * w) - 1)) := by
    rw [heq1]
  field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos, ne_of_gt hw_pos, hr2_ne] at hmul
  have h1_lin : (1 - u) * (s - 1) - (1 + 15 * u) * p = 0 := by
    linear_combination (1 - u) * hs - (1 + 15 * u) * hp + (1 + 15 * u) * v * w * hr2 - hmul
  have h2_lin : (5 * u - 1) * (5 * s - 1) - 16 - 25 * (5 * u - 1) * p = 0 := by
    linear_combination 5 * (5 * u - 1) * hs - 25 * (5 * u - 1) * hp +
      25 * (5 * u - 1) * v * w * hr2 + heq2
  have h5u_ne : 5 * u - 1 ≠ 0 := by
    intro h
    have h0 : (5 * u - 1) * (5 * s - 1) - 16 - 25 * (5 * u - 1) * p = -16 := by rw [h]; ring
    linarith [h2_lin]
  have h15u_ne : 1 + 15 * u ≠ 0 := by positivity
  have hs_val : s = 2 * (5 * u ^ 2 + 2 * u + 1) / (5 * u - 1) ^ 2 := by
    have hlin : (5 * u - 1) * (25 * (1 - u) * (s - 1) - (1 + 15 * u) * (5 * s - 1)) +
        16 * (1 + 15 * u) = 0 := by
      linear_combination 25 * (5 * u - 1) * h1_lin - (1 + 15 * u) * h2_lin
    have hsimp : 20 * (5 * u - 1) ^ 2 * s = 40 * (5 * u ^ 2 + 2 * u + 1) := by
      linear_combination -hlin
    field_simp [h5u_ne]
    linarith
  have hp_val : p = (1 - u) ^ 2 / (5 * u - 1) ^ 2 := by
    have h1 : (1 + 15 * u) * p = (1 - u) * (s - 1) := by linarith [h1_lin]
    rw [hs_val] at h1
    have hs1 : 2 * (5 * u ^ 2 + 2 * u + 1) / (5 * u - 1) ^ 2 - 1 =
        (1 - u) * (1 + 15 * u) / (5 * u - 1) ^ 2 := by
      field_simp [h5u_ne]; ring
    rw [hs1] at h1
    have h2 : (1 + 15 * u) * ((5 * u - 1) ^ 2 * p) = (1 + 15 * u) * (1 - u) ^ 2 := by
      have h3 : (5 * u - 1) ^ 2 * ((1 + 15 * u) * p) = (1 + 15 * u) * (1 - u) ^ 2 := by
        rw [h1]; field_simp [h5u_ne]
      linarith
    have h4 : (5 * u - 1) ^ 2 * p = (1 - u) ^ 2 := mul_left_cancel₀ h15u_ne h2
    rw [eq_div_iff (pow_ne_zero 2 h5u_ne), mul_comm]
    exact h4
  have hpoly_u : (25 * u ^ 2 - 20 * u - 1) * (25 * u ^ 4 + 6 * u ^ 2 + 1) = 0 := by
    have hnum : (5 * u - 1) ^ 4 * (s ^ 2 - 2 * p - 2 * u ^ 2) = 0 := by rw [hs_sq, mul_zero]
    rw [hs_val, hp_val] at hnum
    have h1 : (5 * u - 1) ^ 4 *
        ((2 * (5 * u ^ 2 + 2 * u + 1) / (5 * u - 1) ^ 2) ^ 2 -
         2 * ((1 - u) ^ 2 / (5 * u - 1) ^ 2) - 2 * u ^ 2) =
        -2 * ((25 * u ^ 2 - 20 * u - 1) * (25 * u ^ 4 + 6 * u ^ 2 + 1)) := by
      field_simp [h5u_ne]; ring
    linarith
  have hpos_fac : 0 < 25 * u ^ 4 + 6 * u ^ 2 + 1 := by positivity
  have hquad_u : 25 * u ^ 2 - 20 * u - 1 = 0 := by
    rcases mul_eq_zero.mp hpoly_u with h | h
    · exact h
    · linarith
  refine ⟨hquad_u, ?_⟩
  rw [hp_val, div_div]

private lemma quintic_u_to_phi {u p φ : ℝ} (hφ_ne : φ ≠ 0) (hφ_sq : φ ^ 2 = φ + 1)
    (h5u : 5 * u = φ ^ 3)
    (hp : p / u ^ 2 = (1 - u) ^ 2 / ((5 * u - 1) ^ 2 * u ^ 2)) :
    u ^ 4 / p ^ 2 = φ ^ 24 := by
  have hu_ne : u ≠ 0 := by
    intro h
    rw [h, mul_zero] at h5u
    exact pow_ne_zero 3 hφ_ne h5u.symm
  have h5u_sub : 5 * u - 1 = 2 * φ := by
    linear_combination h5u + (φ + 1) * hφ_sq
  have h1_u_div : (1 - u) / u = 2 / φ ^ 5 := by
    have hmul : (5 - φ ^ 3) * φ ^ 5 = 2 * φ ^ 3 := by
      linear_combination -(φ ^ 6 + φ ^ 5 + 2 * φ ^ 4 - 2 * φ ^ 3) * hφ_sq
    have h1u : 1 - u = (5 - φ ^ 3) / 5 := by linarith [h5u]
    have hu_eq : u = φ ^ 3 / 5 := by linarith [h5u]
    rw [h1u, hu_eq, div_div_div_cancel_right₀ (by norm_num : (5 : ℝ) ≠ 0),
      div_eq_div_iff (pow_ne_zero 3 hφ_ne) (pow_ne_zero 5 hφ_ne)]
    exact hmul
  have hp_div_u2 : p / u ^ 2 = 1 / φ ^ 12 := by
    rw [hp, show (1 - u) ^ 2 / ((5 * u - 1) ^ 2 * u ^ 2) =
        ((1 - u) / u) ^ 2 / (5 * u - 1) ^ 2 by field_simp [hu_ne]]
    rw [h1_u_div, h5u_sub]
    field_simp [hφ_ne]
  have hp_ne : p ≠ 0 := by
    intro h
    rw [h, zero_div] at hp_div_u2
    exact one_div_ne_zero (pow_ne_zero 12 hφ_ne) hp_div_u2.symm
  have hinv : u ^ 2 / p = φ ^ 12 := by
    have h1 : (p / u ^ 2)⁻¹ = (1 / φ ^ 12)⁻¹ := congrArg (· ⁻¹) hp_div_u2
    simpa [inv_div] using h1
  calc u ^ 4 / p ^ 2 = (u ^ 2 / p) ^ 2 := by ring
    _ = (φ ^ 12) ^ 2 := by rw [hinv]
    _ = φ ^ 24 := by ring

private lemma chi_ratio_at_exp_neg_pi :
    let q₀ := Real.exp (-Real.pi)
    chi q₀ ^ 5 / chi (q₀ ^ 5) = 2 / Real.goldenRatio := by
  intro q₀
  let q₁ := Real.exp (-Real.pi / 5)
  have hq0_pos : 0 < q₀ := q_exp_neg_pi_bounds.1
  have hq0_lt : q₀ < 1 := by linarith [q_exp_neg_pi_bounds.2]
  have hq1_pos : 0 < q₁ := Real.exp_pos _
  have hq1_lt : q₁ < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hq5_pos : 0 < q₀ ^ 5 := pow_pos hq0_pos 5
  have hq5_lt : q₀ ^ 5 < 1 := pow_lt_one₀ (le_of_lt hq0_pos) hq0_lt (by omega)
  have hq1_5 : q₁ ^ 5 = q₀ := by
    dsimp only [q₁, q₀]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hq0_5 : Real.exp (-Real.pi * 5) = q₀ ^ 5 := by
    dsimp only [q₀]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hq0_1 : Real.exp (-Real.pi * 1) = q₀ := by dsimp only [q₀]; rw [mul_one]
  have h24_q0 : theta4 q₀ = theta2 q₀ := by
    have h := theta4_poisson one_pos
    simpa [hq0_1] using h
  have ha_pos : 0 < theta3 q₀ := by
    rw [theta3_prod hq0_pos hq0_lt]
    exact mul_pos (tprod_one_sub_pos (by positivity) (by nlinarith))
      (pow_pos (chi_pos (le_of_lt hq0_pos) hq0_lt) 2)
  have hb_pos : 0 < theta4 q₀ := by
    rw [theta4_prod hq0_pos hq0_lt]
    exact mul_pos (tprod_one_sub_pos (by positivity) (by nlinarith))
      (pow_pos (chi_neg_pos (le_of_lt hq0_pos) hq0_lt) 2)
  have hquart_q0 : theta3 q₀ ^ 4 = 2 * theta4 q₀ ^ 4 := by
    have h := theta3_pow_four hq0_pos hq0_lt
    rw [← h24_q0] at h
    linarith
  have ha2_eq : theta3 q₀ ^ 2 = Real.sqrt 2 * theta4 q₀ ^ 2 := by
    have hs1 : (theta3 q₀ ^ 2) ^ 2 = (Real.sqrt 2 * theta4 q₀ ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; linear_combination hquart_q0
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hs1
  have hchi0_24 : chi q₀ ^ 24 = 64 * q₀ := by
    have h6 := chi_pow_six_eq hq0_pos hq0_lt
    rw [← h24_q0] at h6
    have hq4 : (q₀ ^ (1 / 4 : ℝ)) ^ 4 = q₀ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hq0_pos)]; norm_num
    have h24 : (chi q₀ ^ 6) ^ 4 = (2 * q₀ ^ (1 / 4 : ℝ) * theta3 q₀ ^ 2 / (theta4 q₀ * theta4 q₀)) ^ 4 :=
      congrArg (· ^ 4) h6
    rw [← pow_mul] at h24
    have hb4 : theta4 q₀ ^ 4 ≠ 0 := ne_of_gt (pow_pos hb_pos 4)
    calc chi q₀ ^ 24 = (2 * q₀ ^ (1 / 4 : ℝ) * theta3 q₀ ^ 2 / (theta4 q₀ * theta4 q₀)) ^ 4 := h24
      _ = 16 * (q₀ ^ (1 / 4 : ℝ)) ^ 4 * (theta3 q₀ ^ 4) ^ 2 / (theta4 q₀ ^ 4) ^ 2 := by ring
      _ = 16 * q₀ * (2 * theta4 q₀ ^ 4) ^ 2 / (theta4 q₀ ^ 4) ^ 2 := by rw [hq4, hquart_q0]
      _ = 64 * q₀ := by field_simp [hb4]; ring
  have hp3 : theta3 q₁ = Real.sqrt 5 * theta3 (q₀ ^ 5) := by
    have h := theta3_poisson (by norm_num : (0 : ℝ) < 5)
    rw [hq0_5, show Real.exp (-Real.pi / 5) = q₁ from rfl] at h
    have hs5 : (5 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 5)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num)]
    rw [hs5] at h
    calc theta3 q₁ = Real.sqrt 5 * ((Real.sqrt 5)⁻¹ * theta3 q₁) := by
          field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5))]
      _ = Real.sqrt 5 * theta3 (q₀ ^ 5) := by rw [← h]
  have hp4 : theta4 q₁ = Real.sqrt 5 * theta2 (q₀ ^ 5) := by
    have h := theta2_poisson (by norm_num : (0 : ℝ) < 5)
    rw [hq0_5, show Real.exp (-Real.pi / 5) = q₁ from rfl] at h
    have hs5 : (5 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 5)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num)]
    rw [hs5] at h
    calc theta4 q₁ = Real.sqrt 5 * ((Real.sqrt 5)⁻¹ * theta4 q₁) := by
          field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5))]
      _ = Real.sqrt 5 * theta2 (q₀ ^ 5) := by rw [← h]
  have hp2 : theta2 q₁ = Real.sqrt 5 * theta4 (q₀ ^ 5) := by
    have h := theta4_poisson (by norm_num : (0 : ℝ) < 5)
    rw [hq0_5, show Real.exp (-Real.pi / 5) = q₁ from rfl] at h
    have hs5 : (5 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 5)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num)]
    rw [hs5] at h
    calc theta2 q₁ = Real.sqrt 5 * ((Real.sqrt 5)⁻¹ * theta2 q₁) := by
          field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5))]
      _ = Real.sqrt 5 * theta4 (q₀ ^ 5) := by rw [← h]
  let a := theta3 q₀
  let b := theta4 q₀
  let A := theta3 (q₀ ^ 5)
  let B := theta4 (q₀ ^ 5)
  let C := theta2 (q₀ ^ 5)
  have hA_pos : 0 < A := by
    dsimp only [A]
    rw [theta3_prod hq5_pos hq5_lt]
    exact mul_pos (tprod_one_sub_pos (by positivity) (by nlinarith))
      (pow_pos (chi_pos (le_of_lt hq5_pos) hq5_lt) 2)
  have hB_pos : 0 < B := by
    dsimp only [B]
    rw [theta4_prod hq5_pos hq5_lt]
    exact mul_pos (tprod_one_sub_pos (by positivity) (by nlinarith))
      (pow_pos (chi_neg_pos (le_of_lt hq5_pos) hq5_lt) 2)
  have hC_pos : 0 < C := by
    dsimp only [C]
    rw [theta2_prod hq5_pos hq5_lt]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hq5_pos _))
      (tprod_one_sub_pos (by positivity) (by nlinarith)))
      (pow_pos (chiEven_pos (le_of_lt hq5_pos) hq5_lt) 2)
  let u := (A / a) ^ 2
  let v := (B / a) ^ 2
  let w := (C / a) ^ 2
  let s := Real.sqrt 2 * (v + w)
  let p := 2 * v * w
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hv_pos : 0 < v := by dsimp only [v]; positivity
  have hw_pos : 0 < w := by dsimp only [w]; positivity
  have hquart5 : u ^ 2 = v ^ 2 + w ^ 2 := by
    have hq5 := theta3_pow_four hq5_pos hq5_lt
    have hA4 : A ^ 4 = B ^ 4 + C ^ 4 := by
      change theta3 (q₀ ^ 5) ^ 4 = theta4 (q₀ ^ 5) ^ 4 + theta2 (q₀ ^ 5) ^ 4
      linarith [hq5]
    dsimp only [u, v, w]
    calc ((A / a) ^ 2) ^ 2 = A ^ 4 / a ^ 4 := by ring
      _ = (B ^ 4 + C ^ 4) / a ^ 4 := by rw [hA4]
      _ = ((B / a) ^ 2) ^ 2 + ((C / a) ^ 2) ^ 2 := by ring
  have hs2 : b ^ 2 = a ^ 2 / Real.sqrt 2 := by
    change a ^ 2 = Real.sqrt 2 * b ^ 2 at ha2_eq
    have hsr2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
    rw [eq_div_iff hsr2, mul_comm]
    exact ha2_eq.symm
  have heq1 : (1 / u - 1) * (1 - 1 / (Real.sqrt 2 * v)) * (1 / (Real.sqrt 2 * w) - 1) = 16 := by
    have h := quintic_theta_product_16 hq0_pos hq0_lt
    rw [← h24_q0] at h
    change ((a / A) ^ 2 - 1) * (1 - (b / B) ^ 2) * ((b / C) ^ 2 - 1) = 16 at h
    have hu1 : (a / A) ^ 2 = 1 / u := by dsimp only [u]; rw [div_pow, div_pow, one_div_div]
    have hv1 : (b / B) ^ 2 = 1 / (Real.sqrt 2 * v) := by
      dsimp only [v]; rw [div_pow, hs2, div_pow]
      field_simp [ne_of_gt ha_pos, ne_of_gt hB_pos,
        ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    have hw1 : (b / C) ^ 2 = 1 / (Real.sqrt 2 * w) := by
      dsimp only [w]; rw [div_pow, hs2, div_pow]
      field_simp [ne_of_gt ha_pos, ne_of_gt hC_pos,
        ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    rwa [hu1, hv1, hw1] at h
  have heq2 : (5 * u - 1) * (1 - 5 * Real.sqrt 2 * w) * (5 * Real.sqrt 2 * v - 1) = 16 := by
    have h := quintic_theta_product_16 hq1_pos hq1_lt
    rw [hq1_5, hp3, hp4, hp2, ← h24_q0] at h
    change ((Real.sqrt 5 * A / a) ^ 2 - 1) * (1 - (Real.sqrt 5 * C / b) ^ 2) *
      ((Real.sqrt 5 * B / b) ^ 2 - 1) = 16 at h
    have h5u : (Real.sqrt 5 * A / a) ^ 2 = 5 * u := by
      dsimp only [u]; rw [mul_div_assoc, mul_pow, Real.sq_sqrt (by norm_num)]
    have h5w : (Real.sqrt 5 * C / b) ^ 2 = 5 * Real.sqrt 2 * w := by
      dsimp only [w]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), div_pow, hs2]
      field_simp [ne_of_gt ha_pos, ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    have h5v : (Real.sqrt 5 * B / b) ^ 2 = 5 * Real.sqrt 2 * v := by
      dsimp only [v]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), div_pow, hs2]
      field_simp [ne_of_gt ha_pos, ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    rwa [h5u, h5w, h5v] at h
  obtain ⟨hquad_u, hp_rat⟩ := quintic_alg_elim (Real.sq_sqrt (by norm_num))
    hu_pos hv_pos hw_pos rfl rfl hquart5 heq1 heq2
  have hu_phi : 5 * u = Real.goldenRatio ^ 3 := by
    have hsq : (5 * u - 2) ^ 2 = 5 := by linarith [hquad_u]
    have hphi3_eq : Real.goldenRatio ^ 3 = 2 + Real.sqrt 5 := by
      change ((1 + Real.sqrt 5) / 2) ^ 3 = 2 + Real.sqrt 5
      have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      ring_nf; rw [show Real.sqrt 5 ^ 3 = Real.sqrt 5 * Real.sqrt 5 ^ 2 by ring, hs5]; ring
    have h5u_ge : 2 < 5 * u := by
      by_contra hle
      have h1 : (5 * u - 2) ^ 2 = (Real.sqrt 5) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; exact hsq
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ h1 with h | h
      · have : 2 < Real.sqrt 5 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        linarith
      · have : 2 < Real.sqrt 5 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        linarith
    have h1 : (5 * u - 2) ^ 2 = (Real.sqrt 5) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; exact hsq
    have h2 : 5 * u - 2 = Real.sqrt 5 := (sq_eq_sq₀ (by linarith) (by positivity)).mp h1
    linarith [hphi3_eq]
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hu_eq_p : u ^ 4 / p ^ 2 = Real.goldenRatio ^ 24 :=
    quintic_u_to_phi Real.goldenRatio_ne_zero Real.goldenRatio_sq hu_phi hp_rat
  have hchi5_24 : chi (q₀ ^ 5) ^ 24 = 64 * q₀ ^ 5 * u ^ 4 / p ^ 2 := by
    have h6 := chi_pow_six_eq hq5_pos hq5_lt
    have hq4 : ((q₀ ^ 5) ^ (1 / 4 : ℝ)) ^ 4 = q₀ ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h24 : chi (q₀ ^ 5) ^ 24 = 16 * q₀ ^ 5 * A ^ 8 / (B ^ 4 * C ^ 4) := by
      calc chi (q₀ ^ 5) ^ 24 = (chi (q₀ ^ 5) ^ 6) ^ 4 := by ring
        _ = (2 * (q₀ ^ 5) ^ (1 / 4 : ℝ) * A ^ 2 / (B * C)) ^ 4 := congrArg (· ^ 4) h6
        _ = 16 * ((q₀ ^ 5) ^ (1 / 4 : ℝ)) ^ 4 * A ^ 8 / (B ^ 4 * C ^ 4) := by ring
        _ = 16 * q₀ ^ 5 * A ^ 8 / (B ^ 4 * C ^ 4) := by rw [hq4]
    rw [h24]
    have ha8_ne : a ^ 8 ≠ 0 := pow_ne_zero 8 (ne_of_gt ha_pos)
    dsimp only [u, p, v, w]
    have h1 : ((A / a) ^ 2) ^ 4 = A ^ 8 / a ^ 8 := by ring
    have h2 : (2 * (B / a) ^ 2 * (C / a) ^ 2) ^ 2 = 4 * B ^ 4 * C ^ 4 / a ^ 8 := by ring
    rw [h1, h2]
    calc 16 * q₀ ^ 5 * A ^ 8 / (B ^ 4 * C ^ 4)
        = (64 * q₀ ^ 5 * A ^ 8) / (4 * B ^ 4 * C ^ 4) := by ring
      _ = (64 * q₀ ^ 5 * A ^ 8 / a ^ 8) / (4 * B ^ 4 * C ^ 4 / a ^ 8) := by
          rw [← div_div, div_div_div_cancel_right₀ ha8_ne, div_div]
      _ = 64 * q₀ ^ 5 * (A ^ 8 / a ^ 8) / (4 * B ^ 4 * C ^ 4 / a ^ 8) := by ring
  have hpow24 : (chi q₀ ^ 5 / chi (q₀ ^ 5)) ^ 24 = (2 / Real.goldenRatio) ^ 24 := by
    rw [div_pow, ← pow_mul, mul_comm 5 24, pow_mul, hchi0_24, hchi5_24,
      mul_div_assoc (64 * q₀ ^ 5) (u ^ 4) (p ^ 2), hu_eq_p]
    have h64 : (64 : ℝ) ^ 4 = 2 ^ 24 := by norm_num
    have hdiv : (64 * q₀) ^ 5 / (64 * q₀ ^ 5 * Real.goldenRatio ^ 24) =
        (64 : ℝ) ^ 4 * (1 / Real.goldenRatio ^ 24) := by
      have hq5_ne : q₀ ^ 5 ≠ 0 := pow_ne_zero 5 (ne_of_gt hq0_pos)
      calc (64 * q₀) ^ 5 / (64 * q₀ ^ 5 * Real.goldenRatio ^ 24)
          = (64 ^ 4 * (64 * q₀ ^ 5)) / ((64 * q₀ ^ 5) * Real.goldenRatio ^ 24) := by ring
        _ = (64 : ℝ) ^ 4 / Real.goldenRatio ^ 24 := by
            rw [← div_div, mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) hq5_ne)]
        _ = (64 : ℝ) ^ 4 * (1 / Real.goldenRatio ^ 24) := by rw [mul_one_div]
    rw [hdiv, h64, mul_one_div, ← div_pow]
  have hL_pos : 0 < chi q₀ ^ 5 / chi (q₀ ^ 5) :=
    div_pos (pow_pos (chi_pos (le_of_lt hq0_pos) hq0_lt) 5) (chi_pos (le_of_lt hq5_pos) hq5_lt)
  have hR_pos : 0 < 2 / Real.goldenRatio := div_pos (by norm_num) hphi_pos
  exact (pow_left_inj₀ (le_of_lt hL_pos) (le_of_lt hR_pos) (by decide : 24 ≠ 0)).mp hpow24

end OMA.A134972

theorem OMA.solution : type_of% @OMA.S_oeis_a134972.main := by
  have h1 := OMA.A134972.a_hasSum_chi_ratio
  have h2 := OMA.A134972.chi_ratio_at_exp_neg_pi
  dsimp only at h1 h2
  rw [h2] at h1
  refine h1.congr_fun fun k => ?_
  rw [show -((k : ℝ) * Real.pi) = (k : ℝ) * (-Real.pi) by ring, Real.exp_nat_mul]
