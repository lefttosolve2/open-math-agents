import OMAStatements.S_mo_112419
import Mathlib.Tactic

/-!
# Proof of mo-112419

Proves the Lambert series identity `∑' n : ℕ+, φ(n) * x^n / (1 - x^n) = x / (1 - x)^2`
for `|x| < 1` and its specialization `x = 1 / 2`.
Using `(n - 1) * (k - 1) ≥ 0` (`n + k - 1 ≤ n * k`) and Bernoulli's inequality,
`(n, k) ↦ φ(n) * x^(n*k)` is dominated by a separable product and hence summable on `ℕ+ × ℕ+`.
Grouping fibers by `m = n * k` via `Nat.sum_totient` yields `∑' m : ℕ+, m * x^m = x / (1 - x)^2`.
-/

namespace OMA.Proof.mo_112419

open OMA.S_mo_112419

private def pnatEquivNat : ℕ+ ≃ ℕ where
  toFun n := (n : ℕ) - 1
  invFun m := ⟨m + 1, Nat.succ_pos m⟩
  left_inv n := PNat.eq (Nat.sub_add_cancel n.pos)
  right_inv m := by simp

private lemma pnatEquivNat_apply (n : ℕ+) : pnatEquivNat n = (n : ℕ) - 1 := rfl

private lemma pnatEquivNat_add_one (n : ℕ+) : pnatEquivNat n + 1 = (n : ℕ) :=
  Nat.sub_add_cancel n.pos

private lemma summable_nat_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
  by_cases hrz : r = 0
  · subst hrz
    refine summable_of_ne_finset_zero (s := {0}) fun b hb => ?_
    cases b with
    | zero => simp at hb
    | succ k => simp [pow_succ]
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
    let s : ℝ := (r + 1) / 2
    have hrs : r < s := by dsimp [s]; linarith
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hs1 : s < 1 := by dsimp [s]; linarith
    let c : ℝ := s / r - 1
    have hcpos : 0 < c := by
      have : 1 < s / r := (one_lt_div hrpos).mpr hrs
      linarith
    have hgeom : Summable (fun n : ℕ => c⁻¹ * s ^ n) :=
      (summable_geometric_of_lt_one hs0 hs1).mul_left c⁻¹
    refine hgeom.of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr0 n)) ?_
    intro n
    have hbern : 1 + (n : ℝ) * c ≤ (1 + c) ^ n := one_add_mul_le_pow (by linarith) n
    have h1c : 1 + c = s / r := by dsimp [c]; ring
    rw [h1c] at hbern
    have hnc : (n : ℝ) * c ≤ (s / r) ^ n := by linarith
    have hn_le : (n : ℝ) ≤ c⁻¹ * (s / r) ^ n := by
      have hmul : c * (n : ℝ) ≤ c * (c⁻¹ * (s / r) ^ n) := by
        calc
          c * (n : ℝ) = (n : ℝ) * c := mul_comm _ _
          _ ≤ (s / r) ^ n := hnc
          _ = c * (c⁻¹ * (s / r) ^ n) := by rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]
      exact le_of_mul_le_mul_left hmul hcpos
    calc
      (n : ℝ) * r ^ n ≤ (c⁻¹ * (s / r) ^ n) * r ^ n :=
        mul_le_mul_of_nonneg_right hn_le (pow_nonneg hr0 n)
      _ = c⁻¹ * s ^ n := by
        rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero n hrpos.ne')]

private lemma summable_pnat_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ+ => ((n : ℕ) : ℝ) * r ^ ((n : ℕ) - 1)) := by
  have h1 : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * r ^ m) := by
    have ha := summable_nat_mul_pow hr0 hr1
    have hb := summable_geometric_of_lt_one hr0 hr1
    simpa [add_mul] using ha.add hb
  exact (pnatEquivNat.summable_iff.mpr h1).congr fun n => by
    change ((pnatEquivNat n + 1 : ℕ) : ℝ) * r ^ (pnatEquivNat n) = ((n : ℕ) : ℝ) * r ^ ((n : ℕ) - 1)
    rw [pnatEquivNat_add_one, pnatEquivNat_apply]

private lemma summable_double {x : ℝ} (hx : |x| < 1) :
    Summable (fun p : ℕ+ × ℕ+ => (Nat.totient p.1 : ℝ) * x ^ ((p.1 : ℕ) * (p.2 : ℕ))) := by
  rw [← summable_norm_iff]
  let r := |x|
  have hr0 : 0 ≤ r := abs_nonneg x
  have hn_sum := summable_pnat_mul_pow hr0 hx
  have hk_sum : Summable (fun k : ℕ+ => r ^ (k : ℕ)) := by
    have h0 : Summable (fun m : ℕ => r ^ (m + 1)) := by
      have hg := (summable_geometric_of_lt_one hr0 hx).mul_left r
      exact hg.congr fun m => by rw [pow_succ']
    exact (pnatEquivNat.summable_iff.mpr h0).congr fun k => by
      change r ^ (pnatEquivNat k + 1) = r ^ (k : ℕ)
      rw [pnatEquivNat_add_one]
  refine summable_of_sum_le (fun p => norm_nonneg _)
      (c := (∑' n : ℕ+, ((n : ℕ) : ℝ) * r ^ ((n : ℕ) - 1)) * (∑' k : ℕ+, r ^ (k : ℕ))) ?_
  intro s
  let N : ℕ+ := ⟨(s.sup (fun p => max (p.1 : ℕ) (p.2 : ℕ))) + 1, Nat.succ_pos _⟩
  let B : Finset ℕ+ := Finset.Icc 1 N
  have hsub : s ⊆ B ×ˢ B := by
    intro ⟨a, b⟩ hab
    have hmax := Finset.le_sup (f := fun p : ℕ+ × ℕ+ => max (p.1 : ℕ) (p.2 : ℕ)) hab
    simp only [Finset.mem_product, B, Finset.mem_Icc, one_le, true_and, ← PNat.coe_le_coe]
    exact ⟨le_trans (le_max_left _ _) (le_trans hmax (Nat.le_succ _)),
      le_trans (le_max_right _ _) (le_trans hmax (Nat.le_succ _))⟩
  have hle1 : ∑ p ∈ s, ‖(Nat.totient p.1 : ℝ) * x ^ ((p.1 : ℕ) * (p.2 : ℕ))‖ ≤
      ∑ p ∈ B ×ˢ B, ((p.1 : ℝ) * r ^ ((p.1 : ℕ) - 1)) * r ^ (p.2 : ℕ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _).trans ?_
    refine Finset.sum_le_sum fun p _ => ?_
    rw [norm_mul, Real.norm_natCast, norm_pow]
    have hphi : (Nat.totient p.1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast Nat.totient_le p.1
    have hexp : (p.1 : ℕ) - 1 + (p.2 : ℕ) ≤ (p.1 : ℕ) * (p.2 : ℕ) := by
      have ha : 1 ≤ (p.1 : ℕ) := p.1.pos
      have hb : 1 ≤ (p.2 : ℕ) := p.2.pos
      zify [ha, hb]
      nlinarith
    have hpow : r ^ ((p.1 : ℕ) * (p.2 : ℕ)) ≤ r ^ ((p.1 : ℕ) - 1 + (p.2 : ℕ)) :=
      pow_le_pow_of_le_one hr0 hx.le hexp
    rw [pow_add] at hpow
    calc
      (Nat.totient p.1 : ℝ) * r ^ ((p.1 : ℕ) * (p.2 : ℕ))
          ≤ (p.1 : ℝ) * (r ^ ((p.1 : ℕ) - 1) * r ^ (p.2 : ℕ)) :=
            mul_le_mul hphi hpow (pow_nonneg hr0 _) (Nat.cast_nonneg _)
      _ = ((p.1 : ℝ) * r ^ ((p.1 : ℕ) - 1)) * r ^ (p.2 : ℕ) := by ring
  refine hle1.trans ?_
  simp only [Finset.sum_product]
  rw [← Finset.sum_mul_sum]
  exact mul_le_mul
    (hn_sum.sum_le_tsum B (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _)))
    (hk_sum.sum_le_tsum B (fun _ _ => pow_nonneg hr0 _))
    (Finset.sum_nonneg fun _ _ => pow_nonneg hr0 _)
    (tsum_nonneg fun _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _))

private lemma tsum_pnat_mul_pow_eq {x : ℝ} (hx : |x| < 1) :
    ∑' m : ℕ+, ((m : ℕ) : ℝ) * x ^ (m : ℕ) = x / (1 - x) ^ 2 := by
  have hx1 : 1 - x ≠ 0 := by
    intro h
    have : x = 1 := by linarith
    rw [this] at hx
    norm_num at hx
  have hsum_nat : Summable (fun m : ℕ => (m : ℝ) * x ^ m) := by
    rw [← summable_norm_iff]
    simpa [norm_mul, Real.norm_natCast, norm_pow] using summable_nat_mul_pow (abs_nonneg x) hx
  have hsum_succ : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * x ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr hsum_nat
  have hsum_mul_x : Summable (fun m : ℕ => (m : ℝ) * x ^ (m + 1)) :=
    (hsum_nat.mul_left x).congr fun m => by ring
  have hS_shift : ∑' m : ℕ, (m : ℝ) * x ^ m =
      ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * x ^ (m + 1) := by
    rw [hsum_nat.tsum_eq_zero_add]
    simp
  have hS_diff : (1 - x) * ∑' m : ℕ, (m : ℝ) * x ^ m = ∑' m : ℕ, x ^ (m + 1) := by
    have hx_mul : x * ∑' m : ℕ, (m : ℝ) * x ^ m = ∑' m : ℕ, (m : ℝ) * x ^ (m + 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m => ?_
      ring
    calc
      (1 - x) * ∑' m : ℕ, (m : ℝ) * x ^ m
          = (∑' m : ℕ, (m : ℝ) * x ^ m) - x * ∑' m : ℕ, (m : ℝ) * x ^ m := by ring
      _ = (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * x ^ (m + 1)) -
            ∑' m : ℕ, (m : ℝ) * x ^ (m + 1) := by rw [hx_mul, hS_shift]
      _ = ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) * x ^ (m + 1) - (m : ℝ) * x ^ (m + 1)) := by
            rw [← hsum_succ.tsum_sub hsum_mul_x]
      _ = ∑' m : ℕ, x ^ (m + 1) := by
            refine tsum_congr fun m => ?_
            push_cast
            ring
  have hgeom_val : ∑' m : ℕ, x ^ (m + 1) = x / (1 - x) := by
    have hpow : (fun m : ℕ => x ^ (m + 1)) = fun m => x * x ^ m := funext fun m => by ring
    rw [hpow, tsum_mul_left, tsum_geometric_of_abs_lt_one hx, ← div_eq_mul_inv]
  have hnat_val : ∑' m : ℕ, (m : ℝ) * x ^ m = x / (1 - x) ^ 2 := by
    rw [hgeom_val] at hS_diff
    have : (1 - x) * ∑' m : ℕ, (m : ℝ) * x ^ m = x / (1 - x) := hS_diff
    field_simp [hx1] at this ⊢
    linarith
  have hpnat_eq : ∑' m : ℕ+, ((m : ℕ) : ℝ) * x ^ (m : ℕ) = ∑' m : ℕ, (m : ℝ) * x ^ m := by
    rw [hS_shift, ← pnatEquivNat.tsum_eq (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * x ^ (m + 1))]
    refine tsum_congr fun k => ?_
    rw [pnatEquivNat_add_one]
  rw [hpnat_eq, hnat_val]

private def fiberDivisorsEquiv (m : ℕ+) :
    {p : ℕ+ × ℕ+ // p.1 * p.2 = m} ≃ {d : ℕ // d ∈ (m : ℕ).divisors} where
  toFun p := ⟨(p.1.1 : ℕ), Nat.mem_divisors.mpr
    ⟨⟨(p.1.2 : ℕ), (congrArg PNat.val p.2).symm⟩, m.ne_zero⟩⟩
  invFun d :=
    ⟨(⟨d.1, Nat.pos_of_mem_divisors d.2⟩,
      ⟨(m : ℕ) / d.1, Nat.div_pos (Nat.le_of_dvd m.pos (Nat.dvd_of_mem_divisors d.2))
        (Nat.pos_of_mem_divisors d.2)⟩),
      PNat.eq (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors d.2))⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply PNat.eq <;> dsimp
    rw [← congrArg PNat.val p.2, PNat.mul_coe, Nat.mul_div_cancel_left _ p.1.1.pos]
  right_inv d := by ext; rfl

private lemma tsum_pnat_pow {y : ℝ} (hy : |y| < 1) :
    ∑' k : ℕ+, y ^ (k : ℕ) = y / (1 - y) := by
  have h1 : ∑' k : ℕ+, y ^ (k : ℕ) = ∑' m : ℕ, y ^ (m + 1) := by
    rw [← pnatEquivNat.tsum_eq (fun m : ℕ => y ^ (m + 1))]
    refine tsum_congr fun k => ?_
    rw [pnatEquivNat_add_one]
  rw [h1]
  have hpow : (fun m : ℕ => y ^ (m + 1)) = fun m => y * y ^ m := funext fun m => by ring
  rw [hpow, tsum_mul_left, tsum_geometric_of_abs_lt_one hy, ← div_eq_mul_inv]

end OMA.Proof.mo_112419

open OMA.Proof.mo_112419 in
theorem OMA.solution : type_of% @OMA.S_mo_112419.main := by
  have hmain : ∀ x : ℝ, |x| < 1 →
      ∑' n : ℕ+, (Nat.totient n : ℝ) * x ^ (n : ℕ) / (1 - x ^ (n : ℕ)) = x / (1 - x) ^ 2 := by
    intro x hx
    let f : ℕ+ × ℕ+ → ℝ := fun p => (Nat.totient p.1 : ℝ) * x ^ ((p.1 : ℕ) * (p.2 : ℕ))
    have hf : Summable f := summable_double hx
    let π : ℕ+ × ℕ+ → ℕ+ := fun p => p.1 * p.2
    have hrow : ∑' p : ℕ+ × ℕ+, f p =
        ∑' n : ℕ+, (Nat.totient n : ℝ) * x ^ (n : ℕ) / (1 - x ^ (n : ℕ)) := by
      have hcol : ∀ n : ℕ+, Summable (fun k : ℕ+ => f (n, k)) := fun n => by
        have hyn : |x ^ (n : ℕ)| < 1 := by
          rw [abs_pow]
          exact pow_lt_one₀ (abs_nonneg x) hx n.ne_zero
        have hg0 : Summable (fun m : ℕ => (x ^ (n : ℕ)) ^ (m + 1)) :=
          ((summable_geometric_of_abs_lt_one hyn).mul_left (x ^ (n : ℕ))).congr
            fun m => (pow_succ' (x ^ (n : ℕ)) m).symm
        have hgeom : Summable (fun k : ℕ+ => (x ^ (n : ℕ)) ^ (k : ℕ)) :=
          (pnatEquivNat.summable_iff.mpr hg0).congr fun k => by
            change (x ^ (n : ℕ)) ^ (pnatEquivNat k + 1) = (x ^ (n : ℕ)) ^ (k : ℕ)
            rw [pnatEquivNat_add_one]
        exact (hgeom.mul_left (Nat.totient n : ℝ)).congr fun k => by
          dsimp [f]; rw [pow_mul]
      rw [hf.tsum_prod' hcol]
      refine tsum_congr fun n => ?_
      have hyn : |x ^ (n : ℕ)| < 1 := by
        rw [abs_pow]
        exact pow_lt_one₀ (abs_nonneg x) hx n.ne_zero
      have heq : ∑' k : ℕ+, f (n, k) =
          (Nat.totient n : ℝ) * ∑' k : ℕ+, (x ^ (n : ℕ)) ^ (k : ℕ) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun k => ?_
        dsimp [f]
        rw [pow_mul]
      rw [heq, tsum_pnat_pow hyn, mul_div_assoc]
    have hsig : ∑' p : ℕ+ × ℕ+, f p = ∑' m : ℕ+, ((m : ℕ) : ℝ) * x ^ (m : ℕ) := by
      have hsf : Summable (fun q : Σ m : ℕ+, {p : ℕ+ × ℕ+ // π p = m} => f q.2.1) :=
        (Equiv.sigmaFiberEquiv π).summable_iff.mpr hf
      have hfin : ∀ m : ℕ+, Fintype {p : ℕ+ × ℕ+ // π p = m} := fun m =>
        Fintype.ofEquiv {d : ℕ // d ∈ (m : ℕ).divisors} (fiberDivisorsEquiv m).symm
      rw [← (Equiv.sigmaFiberEquiv π).tsum_eq f]
      change ∑' q : Σ m : ℕ+, {p : ℕ+ × ℕ+ // π p = m}, f q.2.1 = _
      rw [hsf.tsum_sigma' (fun m => letI := hfin m; .of_finite)]
      refine tsum_congr fun m => ?_
      letI : Fintype {p : ℕ+ × ℕ+ // π p = m} := hfin m
      rw [tsum_fintype, ← (fiberDivisorsEquiv m).symm.sum_comp]
      have hsum_div : ∑ d : {d : ℕ // d ∈ (m : ℕ).divisors},
          f ((fiberDivisorsEquiv m).symm d).1 =
          ∑ d ∈ (m : ℕ).divisors, (Nat.totient d : ℝ) * x ^ (m : ℕ) := by
        have h1 : ∑ d : {d : ℕ // d ∈ (m : ℕ).divisors},
            f ((fiberDivisorsEquiv m).symm d).1 =
            ∑ d : {d : ℕ // d ∈ (m : ℕ).divisors}, (Nat.totient d.1 : ℝ) * x ^ (m : ℕ) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          have hmul : d.1 * ((m : ℕ) / d.1) = (m : ℕ) :=
            Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors d.2)
          simp [f, fiberDivisorsEquiv, hmul]
        rw [h1]
        exact Finset.sum_coe_sort (m : ℕ).divisors (fun d => (Nat.totient d : ℝ) * x ^ (m : ℕ))
      rw [hsum_div, ← Finset.sum_mul]
      have htot : (∑ d ∈ (m : ℕ).divisors, (Nat.totient d : ℝ)) = ((m : ℕ) : ℝ) := by
        exact_mod_cast Nat.sum_totient m
      rw [htot]
    rw [← hrow, hsig, tsum_pnat_mul_pow_eq hx]
  refine ⟨hmain, ?_⟩
  have hhalf := hmain (1 / 2) (by norm_num)
  have hval : (1 / 2 : ℝ) / (1 - 1 / 2) ^ 2 = 2 := by norm_num
  rw [hval] at hhalf
  have hcongr : ∑' n : ℕ+, (Nat.totient n : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1) =
      ∑' n : ℕ+, (Nat.totient n : ℝ) * (1 / 2 : ℝ) ^ (n : ℕ) / (1 - (1 / 2 : ℝ) ^ (n : ℕ)) := by
    refine tsum_congr fun n => ?_
    have h2ne : (2 : ℝ) ^ (n : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2m1 : (2 : ℝ) ^ (n : ℕ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (2 : ℝ) ^ (n : ℕ) := one_lt_pow₀ (by norm_num) n.ne_zero
      linarith
    have hinv : ((1 / 2 : ℝ) ^ (n : ℕ)) = ((2 : ℝ) ^ (n : ℕ))⁻¹ := by
      rw [one_div, inv_pow]
    rw [hinv]
    field_simp [h2ne, h2m1]
  rw [hcongr, hhalf]
