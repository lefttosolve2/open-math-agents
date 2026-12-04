import OMAStatements.S_mo_155778
import Mathlib

open scoped BigOperators
open Filter Topology Finset

namespace Mo155778Proof

open OMA.S_mo_155778

/-! ## Section 0: Elementary MVT, Telescoping, and Infinite-Sum Helpers -/

/-- Uniform MVT bound for `u^(-s) - v^(-s)` when `1 ≤ u ≤ v` and `0 < σ₀ ≤ s.re`. -/
private lemma norm_cpow_neg_sub_le {u v σ₀ : ℝ} (hu : 1 ≤ u) (huv : u ≤ v)
    (hσ₀ : 0 < σ₀) {s : ℂ} (hs : σ₀ ≤ s.re) :
    ‖(u : ℂ) ^ (-s) - (v : ℂ) ^ (-s)‖ ≤ (‖s‖ / σ₀) * (u ^ (-σ₀) - v ^ (-σ₀)) := by
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  let a : ℝ := v ^ (-σ₀)
  let b : ℝ := u ^ (-σ₀)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hv_pos _
  have hab : a ≤ b := Real.rpow_le_rpow_of_nonpos hu_pos huv (by linarith)
  have hb_le_one : b ≤ 1 := by
    dsimp [b]
    calc u ^ (-σ₀) ≤ (1 : ℝ) ^ (-σ₀) := Real.rpow_le_rpow_of_nonpos (by norm_num) hu (by linarith)
      _ = 1 := Real.one_rpow _
  let f : ℝ → ℂ := fun x => Complex.exp ((s / (σ₀ : ℂ)) * Complex.ofReal (Real.log x))
  have hfa : f a = (v : ℂ) ^ (-s) := by
    dsimp [f, a]
    rw [Real.log_rpow hv_pos, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hv_pos.ne'),
      ← Complex.ofReal_log hv_pos.le]
    congr 1
    have hσC : (σ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ₀.ne'
    field_simp [hσC]
  have hfb : f b = (u : ℂ) ^ (-s) := by
    dsimp [f, b]
    rw [Real.log_rpow hu_pos, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu_pos.ne'),
      ← Complex.ofReal_log hu_pos.le]
    congr 1
    have hσC : (σ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ₀.ne'
    field_simp [hσC]
  let f' : ℝ → ℂ := fun x => f x * ((s / (σ₀ : ℂ)) * Complex.ofReal x⁻¹)
  have hderiv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have h1 : HasDerivAt (fun t : ℝ => Real.log t) x⁻¹ x := Real.hasDerivAt_log hx_pos.ne'
    have h2 : HasDerivAt (fun t : ℝ => Complex.ofReal (Real.log t)) (Complex.ofReal x⁻¹) x :=
      h1.ofReal_comp
    have h3 : HasDerivAt (fun t : ℝ => (s / (σ₀ : ℂ)) * Complex.ofReal (Real.log t))
        ((s / (σ₀ : ℂ)) * Complex.ofReal x⁻¹) x :=
      h2.const_mul (s / (σ₀ : ℂ))
    have h4 : HasDerivAt f (f x * ((s / (σ₀ : ℂ)) * Complex.ofReal x⁻¹)) x := h3.cexp
    exact h4.hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ico a b, ‖f' x‖ ≤ ‖s‖ / σ₀ := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hx_le : x ≤ 1 := hx.2.le.trans hb_le_one
    have hfx : ‖f x‖ = x ^ (s.re / σ₀) := by
      dsimp [f]
      rw [Complex.norm_exp]
      have hre : ((s / (σ₀ : ℂ)) * Complex.ofReal (Real.log x)).re = (s.re / σ₀) * Real.log x := by
        simp [Complex.mul_re, Complex.div_ofReal_re]
      rw [hre, Real.rpow_def_of_pos hx_pos, mul_comm]
    dsimp [f']
    rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hσ₀.le, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), hfx]
    have hpow : x ^ (s.re / σ₀) * x⁻¹ = x ^ (s.re / σ₀ - 1) := by
      rw [Real.rpow_sub hx_pos, Real.rpow_one, div_eq_mul_inv]
      ring
    have hpow_le : x ^ (s.re / σ₀ - 1) ≤ 1 := by
      have hexp : 0 ≤ s.re / σ₀ - 1 := by
        have : 1 ≤ s.re / σ₀ := (one_le_div hσ₀).mpr hs
        linarith
      exact Real.rpow_le_one hx_pos.le hx_le hexp
    calc x ^ (s.re / σ₀) * (‖s‖ / σ₀ * x⁻¹)
        = (‖s‖ / σ₀) * (x ^ (s.re / σ₀) * x⁻¹) := by ring
      _ = (‖s‖ / σ₀) * x ^ (s.re / σ₀ - 1) := by rw [hpow]
      _ ≤ (‖s‖ / σ₀) * 1 := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = ‖s‖ / σ₀ := mul_one _
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound b (Set.right_mem_Icc.mpr hab)
  rw [hfb, hfa] at hmvt
  exact hmvt

/-- Elementary MVT bound `‖-log(1 - z) - z‖ ≤ 4 * ‖z‖^2` for `‖z‖ ≤ 3/4`. -/
private lemma norm_neg_log_one_sub_sub_le {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) :
    ‖-Complex.log (1 - z) - z‖ ≤ 4 * ‖z‖ ^ 2 := by
  let g : ℝ → ℂ := fun t => -Complex.log (1 - (t : ℂ) * z) - (t : ℂ) * z
  let g' : ℝ → ℂ := fun t => ((t : ℂ) * z ^ 2) / (1 - (t : ℂ) * z)
  have h1sub : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 / 4 : ℝ) ≤ (1 - (t : ℂ) * z).re ∧ (1 / 4 : ℝ) ≤ ‖1 - (t : ℂ) * z‖ := by
    intro t ht
    have htz : ‖(t : ℂ) * z‖ ≤ 3 / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg z]
    have hre_le : ((t : ℂ) * z).re ≤ 3 / 4 := (Complex.re_le_norm _).trans htz
    have hre : (1 / 4 : ℝ) ≤ (1 - (t : ℂ) * z).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    exact ⟨hre, hre.trans (Complex.re_le_norm _)⟩
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Set.Icc 0 1) t := by
    intro t ht
    obtain ⟨hre, hnorm⟩ := h1sub t ht
    have hslit : 1 - (t : ℂ) * z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
    have hne : 1 - (t : ℂ) * z ≠ 0 := norm_pos_iff.mp (by linarith)
    have htC : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have hlin : HasDerivAt (fun x : ℝ => 1 - (x : ℂ) * z) (-z) t := by
      have hsub := (hasDerivAt_const t (1 : ℂ)).fun_sub (htC.mul_const z)
      simpa using hsub
    have hlog : HasDerivAt (fun x : ℝ => Complex.log (1 - (x : ℂ) * z))
        ((-z) / (1 - (t : ℂ) * z)) t := by
      have hcomp := (Complex.hasDerivAt_log hslit).scomp t hlin
      simpa [Function.comp_def, smul_eq_mul, div_eq_mul_inv] using hcomp
    have hg : HasDerivAt g (-((-z) / (1 - (t : ℂ) * z)) - z) t := by
      have hsub := hlog.neg.fun_sub (htC.mul_const z)
      simpa [g] using hsub
    have hder_eq : -((-z) / (1 - (t : ℂ) * z)) - z = g' t := by
      dsimp [g']
      rw [eq_div_iff hne, sub_mul, neg_div, neg_neg, div_mul_cancel₀ _ hne]
      ring
    rw [hder_eq] at hg
    exact hg.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖g' t‖ ≤ 4 * ‖z‖ ^ 2 := by
    intro t ht
    obtain ⟨_, hnorm⟩ := h1sub t (Set.Ico_subset_Icc_self ht)
    dsimp [g']
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, norm_pow]
    calc t * ‖z‖ ^ 2 / ‖1 - (t : ℂ) * z‖
        ≤ 1 * ‖z‖ ^ 2 / (1 / 4 : ℝ) := by
          gcongr
          exact ht.2.le
      _ = 4 * ‖z‖ ^ 2 := by ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = -Complex.log (1 - z) - z := by simp [g]
  rw [hg1, hg0, sub_zero] at hmvt
  exact hmvt

/-- Summability and tail bound for nonnegative sequences dominated by a telescoping difference. -/
private lemma summable_of_le_telescope {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hstep : ∀ n, a n ≤ b n - b (n + 1)) :
    Summable a ∧ ∀ r₀ : ℕ, ∑' n : ℕ, a (n + r₀) ≤ b r₀ := by
  have hsum_le : ∀ (r₀ N : ℕ), ∑ n ∈ Finset.range N, a (n + r₀) ≤ b r₀ := by
    intro r₀ N
    have htele : ∑ n ∈ Finset.range N, (b (n + r₀) - b (n + 1 + r₀)) = b r₀ - b (N + r₀) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have : N + 1 + r₀ = (N + r₀) + 1 := by omega
        ring
    calc ∑ n ∈ Finset.range N, a (n + r₀)
        ≤ ∑ n ∈ Finset.range N, (b (n + r₀) - b (n + 1 + r₀)) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have h1 : n + r₀ + 1 = n + 1 + r₀ := by omega
          rw [← h1]
          exact hstep (n + r₀)
      _ = b r₀ - b (N + r₀) := htele
      _ ≤ b r₀ := by linarith [hb (N + r₀)]
  have hsumm : Summable a :=
    summable_of_sum_range_le ha (fun N => by simpa using hsum_le 0 N)
  refine ⟨hsumm, fun r₀ => ?_⟩
  have hshift : Summable (fun n => a (n + r₀)) :=
    hsumm.comp_injective (add_left_injective r₀)
  exact Real.tsum_le_of_sum_range_le (fun n => ha (n + r₀)) (fun N => hsum_le r₀ N)

/-- Exponential turns `HasSum` in `ℂ` into `HasProd` in `ℂ`. -/
private lemma hasProd_cexp_of_hasSum {ι : Type*} {f : ι → ℂ} {S : ℂ} (h : HasSum f S) :
    HasProd (fun i => Complex.exp (f i)) (Complex.exp S) := by
  rw [HasProd]
  have hcomp := Complex.continuous_exp.continuousAt.tendsto.comp h
  refine hcomp.congr fun s => ?_
  exact Complex.exp_sum s f

/-- Grouping consecutive pairs `(2*r, 2*r+1)` in a summable series preserves its sum. -/
private lemma tsum_pair_eq {f : ℕ → ℂ} (hf : Summable f) :
    ∑' r : ℕ, (f (2 * r) + f (2 * r + 1)) = ∑' k : ℕ, f k := by
  have heven : Summable (fun r : ℕ => f (2 * r)) :=
    hf.comp_injective (fun a b h => by omega)
  have hodd : Summable (fun r : ℕ => f (2 * r + 1)) :=
    hf.comp_injective (fun a b h => by omega)
  have hpair : Summable (fun r : ℕ => f (2 * r) + f (2 * r + 1)) := heven.add hodd
  have h1 : Tendsto (fun M : ℕ => ∑ r ∈ Finset.range M, (f (2 * r) + f (2 * r + 1)))
      atTop (𝓝 (∑' r : ℕ, (f (2 * r) + f (2 * r + 1)))) :=
    hpair.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range (2 * M), f k)
      atTop (𝓝 (∑' k : ℕ, f k)) :=
    hf.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  have hsum_eq : ∀ M : ℕ,
      ∑ r ∈ Finset.range M, (f (2 * r) + f (2 * r + 1)) = ∑ k ∈ Finset.range (2 * M), f k := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (M + 1) = 2 * M + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  simp_rw [hsum_eq] at h1
  exact tendsto_nhds_unique h1 h2

/-! ## Section 1: Consecutive Prime Pairing and Completely Multiplicative `aSeq` -/

/-- The 0-indexed sequence of prime numbers: `pSeq 0 = 2`, `pSeq 1 = 3`, ... -/
noncomputable def pSeq (k : ℕ) : ℕ := Nat.nth Nat.Prime k

private lemma pSeq_prime (k : ℕ) : (pSeq k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

private lemma pSeq_strictMono : StrictMono pSeq :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma pSeq_ge_two (k : ℕ) : 2 ≤ pSeq k := (pSeq_prime k).two_le

private lemma pSeq_pos (k : ℕ) : 0 < pSeq k := (pSeq_prime k).pos

private lemma pSeq_ge_add_two (k : ℕ) : k + 2 ≤ pSeq k := by
  induction k with
  | zero => simpa using pSeq_ge_two 0
  | succ k ih =>
    have hlt : pSeq k < pSeq (k + 1) := pSeq_strictMono (Nat.lt_succ_self k)
    omega

private lemma count_pSeq (k : ℕ) : Nat.count Nat.Prime (pSeq k) = k :=
  Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k

private lemma pSeq_le_iff (k n : ℕ) : pSeq k ≤ n ↔ k < Nat.primeCounting n := by
  rw [Nat.primeCounting, Nat.primeCounting']
  constructor
  · intro h
    have hlt : pSeq k < n + 1 := Nat.lt_succ_of_le h
    rw [← count_pSeq k]
    exact Nat.count_strict_mono (pSeq_prime k) hlt
  · intro h
    have hlt : pSeq k < n + 1 := Nat.nth_lt_of_lt_count h
    omega

private noncomputable def primeEquiv : ℕ ≃ Nat.Primes where
  toFun k := ⟨pSeq k, pSeq_prime k⟩
  invFun p := Nat.count Nat.Prime p.1
  left_inv k := count_pSeq k
  right_inv p := Subtype.ext (Nat.nth_count p.2)

/-- Sign assigned to a prime `p` from pair signs `η : ℕ → ℝ`. -/
noncomputable def aPrime (η : ℕ → ℝ) (p : ℕ) : ℝ :=
  let k := Nat.count Nat.Prime p
  if k % 2 = 0 then η (k / 2) else -η (k / 2)

/-- Completely multiplicative extension of `aPrime η` to all `ℕ` (with `aSeq η 0 = 0`). -/
noncomputable def aSeq (η : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, (aPrime η p) ^ (n.factorization p)

private lemma aPrime_even (η : ℕ → ℝ) (r : ℕ) : aPrime η (pSeq (2 * r)) = η r := by
  unfold aPrime
  rw [count_pSeq (2 * r)]
  simp

private lemma aPrime_odd (η : ℕ → ℝ) (r : ℕ) : aPrime η (pSeq (2 * r + 1)) = -η r := by
  unfold aPrime
  rw [count_pSeq (2 * r + 1)]
  have hdiv : (2 * r + 1) / 2 = r := by omega
  simp [hdiv]

private lemma abs_aPrime {η : ℕ → ℝ} (hη : ∀ r, |η r| = 1) (p : ℕ) : |aPrime η p| = 1 := by
  unfold aPrime
  dsimp only
  split_ifs
  · exact hη _
  · rw [abs_neg]; exact hη _

private lemma aSeq_zero (η : ℕ → ℝ) : aSeq η 0 = 0 := by simp [aSeq]

private lemma aSeq_one (η : ℕ → ℝ) : aSeq η 1 = 1 := by simp [aSeq]

private lemma aSeq_prime (η : ℕ → ℝ) {p : ℕ} (hp : p.Prime) : aSeq η p = aPrime η p := by
  unfold aSeq
  simp [hp.ne_zero, hp.primeFactors, Nat.Prime.factorization_self hp]

private lemma aSeq_even (η : ℕ → ℝ) (r : ℕ) : aSeq η (pSeq (2 * r)) = η r := by
  rw [aSeq_prime η (pSeq_prime _), aPrime_even]

private lemma aSeq_odd (η : ℕ → ℝ) (r : ℕ) : aSeq η (pSeq (2 * r + 1)) = -η r := by
  rw [aSeq_prime η (pSeq_prime _), aPrime_odd]

private lemma aSeq_mul (η : ℕ → ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    aSeq η (m * n) = aSeq η m * aSeq η n := by
  have hmn : m * n ≠ 0 := Nat.mul_ne_zero hm.ne' hn.ne'
  unfold aSeq
  simp only [hmn, hm.ne', hn.ne', ↓reduceIte]
  rw [Nat.factorization_mul hm.ne' hn.ne']
  have hsub_m : m.primeFactors ⊆ (m * n).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_right m n) hmn
  have hsub_n : n.primeFactors ⊆ (m * n).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_left n m) hmn
  have hm_eq :
      ∏ p ∈ m.primeFactors, aPrime η p ^ m.factorization p =
        ∏ p ∈ (m * n).primeFactors, aPrime η p ^ m.factorization p := by
    refine Finset.prod_subset hsub_m fun p _ hnot => ?_
    have h0 : m.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
    simp [h0]
  have hn_eq :
      ∏ p ∈ n.primeFactors, aPrime η p ^ n.factorization p =
        ∏ p ∈ (m * n).primeFactors, aPrime η p ^ n.factorization p := by
    refine Finset.prod_subset hsub_n fun p _ hnot => ?_
    have h0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
    simp [h0]
  rw [hm_eq, hn_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp only [Finsupp.add_apply, pow_add]

private lemma abs_aSeq {η : ℕ → ℝ} (hη : ∀ r, |η r| = 1) {n : ℕ} (hn : 0 < n) :
    |aSeq η n| = 1 := by
  unfold aSeq
  simp only [hn.ne', ↓reduceIte]
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro p _
  rw [abs_pow, abs_aPrime hη p, one_pow]

private lemma abs_aSeq_le_one {η : ℕ → ℝ} (hη : ∀ r, |η r| = 1) (n : ℕ) :
    |aSeq η n| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [aSeq]
  · rw [abs_aSeq hη hn]

private lemma primesLE_eq_image_pSeq (N : ℕ) :
    Nat.primesLE N = (Finset.range (Nat.primeCounting N)).image pSeq := by
  ext p
  simp only [Nat.mem_primesLE, Finset.mem_image, Finset.mem_range]
  constructor
  · intro ⟨hpn, hp⟩
    refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hp⟩
    rw [← pSeq_le_iff, pSeq, Nat.nth_count hp]
    exact hpn
  · rintro ⟨k, hk, rfl⟩
    exact ⟨(pSeq_le_iff k N).mpr hk, pSeq_prime k⟩

private lemma sum_aSeq_primesLE_abs_le_one {η : ℕ → ℝ} (hη : ∀ r, |η r| = 1) (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, aSeq η p| ≤ 1 := by
  rw [primesLE_eq_image_pSeq N,
    Finset.sum_image (fun a _ b _ h => pSeq_strictMono.injective h)]
  have heven : ∀ q : ℕ, ∑ k ∈ Finset.range (2 * q), aSeq η (pSeq k) = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 2 * (q + 1) = 2 * q + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, aSeq_even, aSeq_odd]
      ring
  let m := Nat.primeCounting N
  have hdecomp : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
  change |∑ k ∈ Finset.range m, aSeq η (pSeq k)| ≤ 1
  rw [hdecomp]
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · rw [h0, add_zero, heven]
    simp
  · rw [h1, Finset.sum_range_succ, heven, zero_add, aSeq_even, hη]

private lemma prime_partial_sum_bound {η : ℕ → ℝ} (hη : ∀ r, |η r| = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ p ∈ Nat.primesLE N, aSeq η p| ≤ C * (N : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
  refine ⟨1, one_pos, fun N hN => ?_⟩
  rw [one_mul]
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hpow : (1 : ℝ) ≤ (N : ℝ) ^ (1 - (1 / 2 : ℝ)) :=
    Real.one_le_rpow h1 (by norm_num)
  exact (sum_aSeq_primesLE_abs_le_one hη N).trans hpow

/-! ## Section 2: Holomorphic Continuation `F η s = exp (P η s + E η s)` -/

noncomputable def pTerm (η : ℕ → ℝ) (r : ℕ) (s : ℂ) : ℂ :=
  (η r : ℂ) * ((pSeq (2 * r) : ℂ) ^ (-s) - (pSeq (2 * r + 1) : ℂ) ^ (-s))

noncomputable def P (η : ℕ → ℝ) (s : ℂ) : ℂ :=
  ∑' r : ℕ, pTerm η r s

noncomputable def eTerm (η : ℕ → ℝ) (k : ℕ) (s : ℂ) : ℂ :=
  -Complex.log (1 - (aSeq η (pSeq k) : ℂ) * (pSeq k : ℂ) ^ (-s)) -
    (aSeq η (pSeq k) : ℂ) * (pSeq k : ℂ) ^ (-s)

noncomputable def E (η : ℕ → ℝ) (s : ℂ) : ℂ :=
  ∑' k : ℕ, eTerm η k s

noncomputable def F (η : ℕ → ℝ) (s : ℂ) : ℂ :=
  Complex.exp (P η s + E η s)

private lemma norm_pTerm_le {η : ℕ → ℝ} (hη : ∀ r, |η r| = 1) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {s : ℂ} (hs : σ₀ ≤ s.re) (r : ℕ) :
    ‖pTerm η r s‖ ≤
      (‖s‖ / σ₀) * ((pSeq (2 * r) : ℝ) ^ (-σ₀) - (pSeq (2 * r + 1) : ℝ) ^ (-σ₀)) := by
  unfold pTerm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hη r, one_mul]
  have hu : (1 : ℝ) ≤ (pSeq (2 * r) : ℝ) := by exact_mod_cast (by have := pSeq_ge_two (2 * r); omega : 1 ≤ pSeq (2 * r))
  have huv : (pSeq (2 * r) : ℝ) ≤ (pSeq (2 * r + 1) : ℝ) := by
    exact_mod_cast (pSeq_strictMono (Nat.lt_succ_self (2 * r))).le
  simpa using norm_cpow_neg_sub_le hu huv hσ₀ hs

private lemma pTerm_summable_and_tail {η : ℕ → ℝ} (hη : ∀ r, |η r| = 1)
    {s : ℂ} (hs : 0 < s.re) :
    Summable (fun r => ‖pTerm η r s‖) ∧
      ∀ r₀ : ℕ, ‖∑' r : ℕ, pTerm η (r + r₀) s‖ ≤ (‖s‖ / s.re) * (pSeq (2 * r₀) : ℝ) ^ (-s.re) := by
  let a : ℕ → ℝ := fun r => ‖pTerm η r s‖
  let b : ℕ → ℝ := fun r => (‖s‖ / s.re) * (pSeq (2 * r) : ℝ) ^ (-s.re)
  have ha : ∀ r, 0 ≤ a r := fun _ => norm_nonneg _
  have hb : ∀ r, 0 ≤ b r := fun r => by
    dsimp [b]
    have hpos : (0 : ℝ) < (pSeq (2 * r) : ℝ) := by exact_mod_cast pSeq_pos (2 * r)
    exact mul_nonneg (div_nonneg (norm_nonneg _) hs.le) (Real.rpow_pos_of_pos hpos _).le
  have hstep : ∀ r, a r ≤ b r - b (r + 1) := by
    intro r
    have h1 := norm_pTerm_le hη hs le_rfl r
    have h2 : (pSeq (2 * (r + 1)) : ℝ) ^ (-s.re) ≤ (pSeq (2 * r + 1) : ℝ) ^ (-s.re) := by
      have hpos : (0 : ℝ) < (pSeq (2 * r + 1) : ℝ) := by exact_mod_cast pSeq_pos (2 * r + 1)
      have hle : (pSeq (2 * r + 1) : ℝ) ≤ (pSeq (2 * (r + 1)) : ℝ) := by
        exact_mod_cast (pSeq_strictMono (by omega : 2 * r + 1 < 2 * (r + 1))).le
      exact Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)
    dsimp [a, b]
    have hcoef : 0 ≤ ‖s‖ / s.re := div_nonneg (norm_nonneg _) hs.le
    calc ‖pTerm η r s‖
        ≤ (‖s‖ / s.re) * ((pSeq (2 * r) : ℝ) ^ (-s.re) - (pSeq (2 * r + 1) : ℝ) ^ (-s.re)) := h1
      _ ≤ (‖s‖ / s.re) * ((pSeq (2 * r) : ℝ) ^ (-s.re) - (pSeq (2 * (r + 1)) : ℝ) ^ (-s.re)) := by
          exact mul_le_mul_of_nonneg_left (by linarith) hcoef
      _ = (‖s‖ / s.re) * (pSeq (2 * r) : ℝ) ^ (-s.re) -
            (‖s‖ / s.re) * (pSeq (2 * (r + 1)) : ℝ) ^ (-s.re) := by ring
  obtain ⟨hsumm, htail⟩ := summable_of_le_telescope ha hb hstep
  refine ⟨hsumm, fun r₀ => ?_⟩
  have hshift : Summable (fun r => ‖pTerm η (r + r₀) s‖) :=
    hsumm.comp_injective (add_left_injective r₀)
  exact (norm_tsum_le_tsum_norm hshift).trans (htail r₀)

private lemma differentiable_nat_cpow_neg (n : ℕ) (hn : 0 < n) :
    Differentiable ℂ (fun s : ℂ => (n : ℂ) ^ (-s)) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have heq : (fun s : ℂ => (n : ℂ) ^ (-s)) = fun s => Complex.exp (Complex.log (n : ℂ) * (-s)) := by
    ext s; exact Complex.cpow_def_of_ne_zero hn0 (-s)
  rw [heq]
  exact ((differentiable_const _).mul differentiable_id.neg).cexp

private lemma differentiableOn_P {η : ℕ → ℝ} (hη : ∀ r, |η r| = 1) :
    DifferentiableOn ℂ (P η) {s : ℂ | (1 / 2 : ℝ) < s.re} := by
  intro s₀ hs₀
  have hs₀' : (1 / 2 : ℝ) < s₀.re := hs₀
  let σ₀ : ℝ := (1 / 2 + s₀.re) / 2
  have hσ₀_pos : 0 < σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_lt : σ₀ < s₀.re := by dsimp [σ₀]; linarith
  let R : ℝ := ‖s₀‖ + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith [norm_nonneg s₀]
  let V : Set ℂ := {s : ℂ | σ₀ < s.re ∧ ‖s‖ < R}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hs₀V : s₀ ∈ V := ⟨hσ₀_lt, by dsimp [R]; linarith⟩
  let u : ℕ → ℝ := fun r => (R / σ₀) * ((pSeq (2 * r) : ℝ) ^ (-σ₀) - (pSeq (2 * r + 1) : ℝ) ^ (-σ₀))
  let b : ℕ → ℝ := fun r => (R / σ₀) * (pSeq (2 * r) : ℝ) ^ (-σ₀)
  have hu_summ : Summable u := by
    refine (summable_of_le_telescope (a := u) (b := b) ?_ ?_ ?_).1
    · intro r
      dsimp [u]
      have hpos : (0 : ℝ) < (pSeq (2 * r) : ℝ) := by exact_mod_cast pSeq_pos (2 * r)
      have hle : (pSeq (2 * r) : ℝ) ≤ (pSeq (2 * r + 1) : ℝ) := by
        exact_mod_cast (pSeq_strictMono (Nat.lt_succ_self _)).le
      have hdiff : 0 ≤ (pSeq (2 * r) : ℝ) ^ (-σ₀) - (pSeq (2 * r + 1) : ℝ) ^ (-σ₀) :=
        sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hpos hle (by linarith))
      exact mul_nonneg (by positivity) hdiff
    · intro r
      dsimp [b]
      have hpos : (0 : ℝ) < (pSeq (2 * r) : ℝ) := by exact_mod_cast pSeq_pos (2 * r)
      exact mul_nonneg (by positivity) (Real.rpow_pos_of_pos hpos _).le
    · intro r
      dsimp [u, b]
      have hpos : (0 : ℝ) < (pSeq (2 * r + 1) : ℝ) := by exact_mod_cast pSeq_pos (2 * r + 1)
      have hle : (pSeq (2 * r + 1) : ℝ) ≤ (pSeq (2 * (r + 1)) : ℝ) := by
        exact_mod_cast (pSeq_strictMono (by omega : 2 * r + 1 < 2 * (r + 1))).le
      have h2 : (pSeq (2 * (r + 1)) : ℝ) ^ (-σ₀) ≤ (pSeq (2 * r + 1) : ℝ) ^ (-σ₀) :=
        Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)
      have hcoef : 0 ≤ R / σ₀ := by positivity
      calc (R / σ₀) * ((pSeq (2 * r) : ℝ) ^ (-σ₀) - (pSeq (2 * r + 1) : ℝ) ^ (-σ₀))
          ≤ (R / σ₀) * ((pSeq (2 * r) : ℝ) ^ (-σ₀) - (pSeq (2 * (r + 1)) : ℝ) ^ (-σ₀)) :=
            mul_le_mul_of_nonneg_left (by linarith) hcoef
        _ = (R / σ₀) * (pSeq (2 * r) : ℝ) ^ (-σ₀) - (R / σ₀) * (pSeq (2 * (r + 1)) : ℝ) ^ (-σ₀) := by ring
  have hV_diff : DifferentiableOn ℂ (P η) V := by
    unfold P
    refine Complex.differentiableOn_tsum_of_summable_norm hu_summ (fun r => ?_) hV_open (fun r s hs => ?_)
    · exact ((differentiable_const _).mul
        ((differentiable_nat_cpow_neg _ (pSeq_pos _)).sub
          (differentiable_nat_cpow_neg _ (pSeq_pos _)))).differentiableOn
    · have h1 := norm_pTerm_le hη hσ₀_pos hs.1.le r
      have hpos : (0 : ℝ) < (pSeq (2 * r) : ℝ) := by exact_mod_cast pSeq_pos (2 * r)
      have hle : (pSeq (2 * r) : ℝ) ≤ (pSeq (2 * r + 1) : ℝ) := by
        exact_mod_cast (pSeq_strictMono (Nat.lt_succ_self _)).le
      have hdiff : 0 ≤ (pSeq (2 * r) : ℝ) ^ (-σ₀) - (pSeq (2 * r + 1) : ℝ) ^ (-σ₀) :=
        sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hpos hle (by linarith))
      have hdiv : ‖s‖ / σ₀ ≤ R / σ₀ := div_le_div_of_nonneg_right hs.2.le hσ₀_pos.le
      exact h1.trans (mul_le_mul_of_nonneg_right hdiv hdiff)
  exact (hV_diff.differentiableAt (hV_open.mem_nhds hs₀V)).differentiableWithinAt

private lemma norm_zPrime_le {η : ℕ → ℝ} (hη : ∀ r, |η r| = 1) (k : ℕ)
    {σ₀ : ℝ} (hσ₀ : (1 / 2 : ℝ) ≤ σ₀) {s : ℂ} (hs : σ₀ ≤ s.re) :
    ‖(aSeq η (pSeq k) : ℂ) * (pSeq k : ℂ) ^ (-s)‖ ≤ (pSeq k : ℝ) ^ (-σ₀) ∧
      ‖(aSeq η (pSeq k) : ℂ) * (pSeq k : ℂ) ^ (-s)‖ ≤ 3 / 4 := by
  have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := by exact_mod_cast pSeq_pos k
  have hp2 : (2 : ℝ) ≤ (pSeq k : ℝ) := by exact_mod_cast pSeq_ge_two k
  have hnorm : ‖(aSeq η (pSeq k) : ℂ) * (pSeq k : ℂ) ^ (-s)‖ = (pSeq k : ℝ) ^ (-s.re) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_aSeq hη (pSeq_pos k), one_mul,
      Complex.norm_natCast_cpow_of_pos (pSeq_pos k), Complex.neg_re]
  rw [hnorm]
  have h1 : (pSeq k : ℝ) ^ (-s.re) ≤ (pSeq k : ℝ) ^ (-σ₀) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h2 : (pSeq k : ℝ) ^ (-σ₀) ≤ (3 / 4 : ℝ) := by
    have h2a : (pSeq k : ℝ) ^ (-σ₀) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc (pSeq k : ℝ) ^ (-σ₀)
          ≤ (2 : ℝ) ^ (-σ₀) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
        _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2b : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (3 / 4 : ℝ) := by
      have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(1 / 2 : ℝ))]
    exact h2a.trans h2b
  exact ⟨h1, h1.trans h2⟩

private lemma norm_eTerm_le {η : ℕ → ℝ} (hη : ∀ r, |η r| = 1) (k : ℕ)
    {σ₀ : ℝ} (hσ₀ : (1 / 2 : ℝ) ≤ σ₀) {s : ℂ} (hs : σ₀ ≤ s.re) :
    ‖eTerm η k s‖ ≤ 4 / ((k + 1 : ℕ) : ℝ) ^ (2 * σ₀) := by
  obtain ⟨h1, h2⟩ := norm_zPrime_le hη k hσ₀ hs
  have hmvt := norm_neg_log_one_sub_sub_le h2
  have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := by exact_mod_cast pSeq_pos k
  have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (pSeq k : ℝ) := by
    exact_mod_cast (by have := pSeq_ge_add_two k; omega : k + 1 ≤ pSeq k)
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  calc ‖eTerm η k s‖
      ≤ 4 * ‖(aSeq η (pSeq k) : ℂ) * (pSeq k : ℂ) ^ (-s)‖ ^ 2 := hmvt
    _ ≤ 4 * ((pSeq k : ℝ) ^ (-σ₀)) ^ 2 := by
        gcongr
    _ = 4 * (pSeq k : ℝ) ^ (-2 * σ₀) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
        congr 2; ring
    _ ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ (-2 * σ₀) := by
        have : (pSeq k : ℝ) ^ (-2 * σ₀) ≤ ((k + 1 : ℕ) : ℝ) ^ (-2 * σ₀) :=
          Real.rpow_le_rpow_of_nonpos hk_pos hk_le (by linarith)
        nlinarith
    _ = 4 / ((k + 1 : ℕ) : ℝ) ^ (2 * σ₀) := by
        rw [show -2 * σ₀ = -(2 * σ₀) by ring, Real.rpow_neg hk_pos.le, div_eq_mul_inv]

private lemma summable_four_div_rpow {α : ℝ} (hα : 1 < α) :
    Summable (fun k : ℕ => (4 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ α) := by
  have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ α) :=
    Real.summable_one_div_nat_rpow.mpr hα
  have h2 : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ α) :=
    h1.comp_injective Nat.succ_injective
  refine (h2.mul_left 4).congr fun k => ?_
  ring

private lemma differentiableOn_E {η : ℕ → ℝ} (hη : ∀ r, |η r| = 1) :
    DifferentiableOn ℂ (E η) {s : ℂ | (1 / 2 : ℝ) < s.re} := by
  intro s₀ hs₀
  have hs₀' : (1 / 2 : ℝ) < s₀.re := hs₀
  let σ₀ : ℝ := (1 / 2 + s₀.re) / 2
  have hσ₀_half : (1 / 2 : ℝ) < σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_lt : σ₀ < s₀.re := by dsimp [σ₀]; linarith
  let V : Set ℂ := {s : ℂ | σ₀ < s.re}
  have hV_open : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have hs₀V : s₀ ∈ V := hσ₀_lt
  have hV_diff : DifferentiableOn ℂ (E η) V := by
    unfold E
    refine Complex.differentiableOn_tsum_of_summable_norm (summable_four_div_rpow (by linarith : 1 < 2 * σ₀))
      (fun k => ?_) hV_open (fun k s hs => norm_eTerm_le hη k hσ₀_half.le hs.le)
    · intro s hs
      have hhz := (norm_zPrime_le hη k hσ₀_half.le hs.le).2
      have hslit : 1 - (aSeq η (pSeq k) : ℂ) * (pSeq k : ℂ) ^ (-s) ∈ Complex.slitPlane := by
        refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
        have hre : ((aSeq η (pSeq k) : ℂ) * (pSeq k : ℂ) ^ (-s)).re ≤ 3 / 4 :=
          (Complex.re_le_norm _).trans hhz
        simp only [Complex.sub_re, Complex.one_re]
        linarith
      have hterm : DifferentiableAt ℂ
          (fun w : ℂ => (aSeq η (pSeq k) : ℂ) * (pSeq k : ℂ) ^ (-w)) s :=
        ((differentiable_const _).mul (differentiable_nat_cpow_neg _ (pSeq_pos k))).differentiableAt
      have hlog : DifferentiableAt ℂ
          (fun w : ℂ => Complex.log (1 - (aSeq η (pSeq k) : ℂ) * (pSeq k : ℂ) ^ (-w))) s :=
        ((differentiableAt_const (1 : ℂ)).sub hterm).clog hslit
      exact (hlog.neg.sub hterm).differentiableWithinAt
  exact (hV_diff.differentiableAt (hV_open.mem_nhds hs₀V)).differentiableWithinAt

/-- Fixed universal bound on `‖E η s‖` for all `η` and all `s` with `s.re ≥ 3/4`. -/
noncomputable def constK : ℝ :=
  ∑' k : ℕ, (4 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)

private lemma constK_nonneg : 0 ≤ constK := by
  unfold constK
  exact tsum_nonneg fun k => by positivity

private lemma norm_E_le_constK {η : ℕ → ℝ} (hη : ∀ r, |η r| = 1)
    {s : ℂ} (hs : (3 / 4 : ℝ) ≤ s.re) : ‖E η s‖ ≤ constK := by
  have hmaj : Summable (fun k : ℕ => (4 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :=
    summable_four_div_rpow (by norm_num)
  have hbound : ∀ k : ℕ, ‖eTerm η k s‖ ≤ (4 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
    intro k
    have := norm_eTerm_le hη k (σ₀ := 3 / 4) (by norm_num) hs
    simpa [show (2 : ℝ) * (3 / 4 : ℝ) = 3 / 2 by norm_num] using this
  have hsumm : Summable (fun k : ℕ => ‖eTerm η k s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hmaj
  exact (norm_tsum_le_tsum_norm hsumm).trans (hsumm.tsum_le_tsum hbound hmaj)

/-- On `1 < s.re`, `F η s = exp(P η s + E η s)` agrees with `LSeries (aSeq η) s`. -/
private lemma F_eq_LSeries {η : ℕ → ℝ} (hη : ∀ r, |η r| = 1)
    {s : ℂ} (hs : 1 < s.re) :
    F η s = LSeries (fun n => (aSeq η n : ℂ)) s := by
  -- Construct the `MonoidWithZeroHom` `n ↦ aSeq η n / n^s`
  let f : ℕ →*₀ ℂ :=
    { toFun := fun n => if n = 0 then 0 else (aSeq η n : ℂ) / (n : ℂ) ^ s
      map_zero' := by simp
      map_one' := by simp [aSeq_one]
      map_mul' := fun m n => by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        have hmn : m * n ≠ 0 := Nat.mul_ne_zero hm.ne' hn.ne'
        simp only [hmn, hm.ne', hn.ne', ↓reduceIte, aSeq_mul η hm hn, Complex.ofReal_mul,
          Nat.cast_mul]
        have hcpow : ((m : ℂ) * (n : ℂ)) ^ s = (m : ℂ) ^ s * (n : ℂ) ^ s := by
          rw [← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n]
          exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) s
        rw [hcpow]
        ring }
  have hf_term : ∀ n : ℕ, f n = LSeries.term (fun k => (aSeq η k : ℂ)) s n := by
    intro n
    simp [f, LSeries.term]
  have hf_norm_summ : Summable (fun n : ℕ => ‖f n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (Real.summable_one_div_nat_rpow.mpr hs)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [f]; positivity
    · simp only [f, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hn.ne', ↓reduceIte, norm_div,
        Complex.norm_real, Real.norm_eq_abs, abs_aSeq hη hn,
        Complex.norm_natCast_cpow_of_pos hn]
      exact le_rfl
  have heuler : HasProd (fun p : Nat.Primes => (1 - f p)⁻¹)
      (LSeries (fun n => (aSeq η n : ℂ)) s) := by
    have h := EulerProduct.eulerProduct_completely_multiplicative_hasProd hf_norm_summ
    have hL : (∑' n : ℕ, f n) = LSeries (fun n => (aSeq η n : ℂ)) s := by
      unfold LSeries
      exact tsum_congr hf_term
    rwa [hL] at h
  -- Express `P η s` as `∑' k, z k` and `E η s` as `∑' k, (-log(1 - z k) - z k)`
  let z : ℕ → ℂ := fun k => (aSeq η (pSeq k) : ℂ) * (pSeq k : ℂ) ^ (-s)
  have hz_summ : Summable z := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((Real.summable_one_div_nat_rpow.mpr hs).comp_injective Nat.succ_injective)
    have h1 := (norm_zPrime_le hη k (σ₀ := s.re) (by linarith) le_rfl).1
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (pSeq k : ℝ) := by
      exact_mod_cast (by have := pSeq_ge_add_two k; omega : k + 1 ≤ pSeq k)
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    calc ‖z k‖ ≤ (pSeq k : ℝ) ^ (-s.re) := h1
      _ ≤ ((k + 1 : ℕ) : ℝ) ^ (-s.re) := Real.rpow_le_rpow_of_nonpos hk_pos hk_le (by linarith)
      _ = 1 / ((k + 1 : ℕ) : ℝ) ^ s.re := by rw [Real.rpow_neg hk_pos.le, one_div]
  have hP_eq : P η s = ∑' k : ℕ, z k := by
    unfold P
    have hpair : ∀ r : ℕ, pTerm η r s = z (2 * r) + z (2 * r + 1) := by
      intro r
      dsimp [pTerm, z]
      rw [aSeq_even, aSeq_odd, Complex.ofReal_neg]
      ring
    simp_rw [hpair]
    exact tsum_pair_eq hz_summ
  have hE_summ : Summable (fun k : ℕ => eTerm η k s) := by
    refine Summable.of_norm ?_
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => norm_eTerm_le hη k (σ₀ := s.re) (by linarith) le_rfl)
      (summable_four_div_rpow (by linarith))
  have hsum_log : HasSum (fun k : ℕ => -Complex.log (1 - z k)) (P η s + E η s) := by
    rw [hP_eq]
    have hadd := hz_summ.hasSum.add hE_summ.hasSum
    refine hadd.congr_fun fun k => ?_
    dsimp [eTerm, z]
    ring
  have hprod_k : HasProd (fun k : ℕ => Complex.exp (-Complex.log (1 - z k))) (F η s) := by
    unfold F
    exact hasProd_cexp_of_hasSum hsum_log
  have hprod_p : HasProd (fun p : Nat.Primes => (1 - f p)⁻¹) (F η s) := by
    have h1 := primeEquiv.symm.hasProd_iff.mpr hprod_k
    refine h1.congr_fun fun p => ?_
    have hpk : pSeq (primeEquiv.symm p) = p.1 := Nat.nth_count p.2
    have hz_eq : z (primeEquiv.symm p) = f p := by
      dsimp [z, f]
      rw [hpk, if_neg p.2.ne_zero, Complex.cpow_neg, div_eq_mul_inv]
    have hnorm : ‖z (primeEquiv.symm p)‖ ≤ 3 / 4 :=
      (norm_zPrime_le hη (primeEquiv.symm p) (σ₀ := s.re) (by linarith) le_rfl).2
    have hne : 1 - z (primeEquiv.symm p) ≠ 0 := by
      intro h0
      have : z (primeEquiv.symm p) = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one] at hnorm
      norm_num at hnorm
    change (1 - f p)⁻¹ = Complex.exp (-Complex.log (1 - z (primeEquiv.symm p)))
    rw [Complex.exp_neg, Complex.exp_log hne, hz_eq]
  exact tendsto_nhds_unique hprod_p heuler

private lemma continues_aSeq {η : ℕ → ℝ} (hη : ∀ r, |η r| = 1) :
    Continues (aSeq η) (1 / 2) := by
  refine ⟨F η, ?_, fun s hs => F_eq_LSeries hη hs⟩
  have hset : {s : ℂ | 1 - (1 / 2 : ℝ) < s.re} = {s : ℂ | (1 / 2 : ℝ) < s.re} := by
    ext s; norm_num
  rw [hset]
  exact ((differentiableOn_P hη).add (differentiableOn_E hη)).cexp

/-! ## Section 3: Chebyshev Pair Count and Discrete Cosine Average -/

/-- Indices `r` of complete prime pairs `(p_{2r}, p_{2r+1})` contained in `(X, 16 * X]`. -/
noncomputable def pairBlock (X : ℕ) : Finset ℕ :=
  Finset.Ico ((Nat.primeCounting X + 1) / 2) (Nat.primeCounting (16 * X) / 2)

private lemma mem_pairBlock_bounds {X r : ℕ} (hr : r ∈ pairBlock X) :
    X < pSeq (2 * r) ∧ pSeq (2 * r + 1) ≤ 16 * X := by
  simp only [pairBlock, Finset.mem_Ico] at hr
  constructor
  · by_contra hle
    push Not at hle
    have hlt : 2 * r < Nat.primeCounting X := (pSeq_le_iff (2 * r) X).mp hle
    omega
  · rw [pSeq_le_iff]
    omega

/-- Elementary logarithm bound `Real.log x ≤ x ^ α / α` for `x > 0`, `α > 0`. -/
private lemma log_le_rpow_div_elem {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith

/-- Chebyshev lower bound on the number of complete prime pairs in `(X, 16 * X]`. -/
private lemma exists_chebyshev_pairs :
    ∃ X₀ : ℕ, 3000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      (X : ℝ) / Real.log (X : ℝ) ≤ ((pairBlock X).card : ℝ) := by
  have hup := Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num)
  rw [Filter.eventually_atTop] at hup
  obtain ⟨B, hB⟩ := hup
  let X₀ : ℕ := max 65536 (Nat.ceil B + 1)
  refine ⟨X₀, le_trans (by norm_num : 3000 ≤ 65536) (le_max_left _ _), ?_⟩
  intro X hX
  have hX6 : 65536 ≤ X := le_trans (le_max_left _ _) hX
  have hXB : B ≤ (X : ℝ) := by
    have h1 : Nat.ceil B ≤ X := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hX)
    exact (Nat.le_ceil B).trans (by exact_mod_cast h1)
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hXgt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos hXgt1
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        have h1 : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
        rw [h1]
        have he3 : Real.exp 1 ≤ 3 := by
          have := Real.exp_one_lt_d9
          linarith
        nlinarith [Real.exp_pos 1]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h2
  have hlog2_le : Real.log 2 ≤ 1 := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) this
      _ = 1 := Real.log_exp 1
  have hlog4_le : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    linarith
  -- Upper bound on `π X` from Mathlib's Chebyshev theorem
  have hpiX : (Nat.primeCounting X : ℝ) ≤ 3 * ((X : ℝ) / Real.log (X : ℝ)) := by
    have h := hB (X : ℝ) hXB
    rw [Nat.floor_natCast] at h
    have hcoef : Real.log 4 + 1 ≤ 3 := by linarith
    have hmul : (Real.log 4 + 1) * (X : ℝ) / Real.log (X : ℝ) ≤
        3 * ((X : ℝ) / Real.log (X : ℝ)) := by
      rw [← mul_div_assoc]
      gcongr
    exact h.trans hmul
  -- Lower bound on `π (16 * X)` from `Chebyshev.pi_ge`
  have hpi16X : 6 * ((X : ℝ) / Real.log (X : ℝ)) ≤ (Nat.primeCounting (16 * X) : ℝ) := by
    have hge := Chebyshev.pi_ge (16 * X)
    have hlog16_le : Real.log (16 : ℝ) ≤ (1 / 4 : ℝ) * Real.log (X : ℝ) := by
      have h16 : (16 : ℝ) ^ 4 ≤ (X : ℝ) := by exact_mod_cast (by omega : 16 ^ 4 ≤ X)
      have h1 := Real.log_le_log (by positivity) h16
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith
    have hlog16X : Real.log ((16 * X : ℕ) : ℝ) ≤ (5 / 4 : ℝ) * Real.log (X : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul (by norm_num) hXpos.ne']
      norm_num
      linarith
    have hlog16X_pos : 0 < Real.log ((16 * X : ℕ) : ℝ) := by
      apply Real.log_pos
      exact_mod_cast (by omega : 1 < 16 * X)
    have hlog_add : Real.log ((16 * X : ℕ) + 1 : ℝ) ≤ (X : ℝ) * Real.log 2 := by
      have hsub : Real.log ((16 * X : ℕ) + 1 : ℝ) ≤ ((16 * X : ℕ) + 1 : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) :=
        log_le_rpow_div_elem (by positivity) (by norm_num)
      have hsq : (((16 * X : ℕ) + 1 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ ((X : ℝ) / 4) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
        have hXR : (65536 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX6
        nlinarith
      have hroot : ((16 * X : ℕ) + 1 : ℝ) ^ (1 / 2 : ℝ) ≤ (X : ℝ) / 4 := by
        nlinarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (16 * X : ℕ) + 1) (1 / 2 : ℝ)]
      have hlog_le : Real.log ((16 * X : ℕ) + 1 : ℝ) ≤ (X : ℝ) / 2 := by linarith
      nlinarith
    have hnum : (15 / 2 : ℝ) * (X : ℝ) ≤
        ((16 * X : ℕ) : ℝ) * Real.log 2 - Real.log (((16 * X : ℕ) : ℝ) + 1) := by
      have hcast : ((16 * X : ℕ) : ℝ) = 16 * (X : ℝ) := by push_cast; ring
      rw [hcast]
      have : 15 * (X : ℝ) * Real.log 2 ≥ (15 / 2 : ℝ) * (X : ℝ) := by nlinarith
      have hlog_add' : Real.log (16 * (X : ℝ) + 1) ≤ (X : ℝ) * Real.log 2 := by
        simpa [hcast] using hlog_add
      linarith
    have hfrac : 6 * ((X : ℝ) / Real.log (X : ℝ)) ≤
        (((16 * X : ℕ) : ℝ) * Real.log 2 - Real.log (((16 * X : ℕ) : ℝ) + 1)) /
          Real.log ((16 * X : ℕ) : ℝ) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hlogX_pos hlog16X_pos]
      have h1 : 6 * (X : ℝ) * Real.log ((16 * X : ℕ) : ℝ) ≤
          6 * (X : ℝ) * ((5 / 4 : ℝ) * Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog16X (by positivity)
      have h2 : 6 * (X : ℝ) * ((5 / 4 : ℝ) * Real.log (X : ℝ)) =
          (15 / 2 : ℝ) * (X : ℝ) * Real.log (X : ℝ) := by ring
      have h3 : (15 / 2 : ℝ) * (X : ℝ) * Real.log (X : ℝ) ≤
          (((16 * X : ℕ) : ℝ) * Real.log 2 - Real.log (((16 * X : ℕ) : ℝ) + 1)) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right hnum hlogX_pos.le
      linarith
    exact hfrac.trans hge
  -- Deduce `card (pairBlock X) ≥ X / log X`
  have hX_div_log_ge : (10 : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) := by
    rw [le_div_iff₀ hlogX_pos]
    have hlog_sq : Real.log (X : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) :=
      log_le_rpow_div_elem hXpos (by norm_num)
    have hsq : ((X : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ ((X : ℝ) / 20) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
      norm_num
      have hXR : (65536 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX6
      nlinarith
    have hroot : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (X : ℝ) / 20 := by
      nlinarith [Real.rpow_pos_of_pos hXpos (1 / 2 : ℝ)]
    linarith
  have hdiff : 3 * ((X : ℝ) / Real.log (X : ℝ)) ≤
      (Nat.primeCounting (16 * X) : ℝ) - (Nat.primeCounting X : ℝ) := by linarith
  have hnat_ge : Nat.primeCounting X + 2 ≤ Nat.primeCounting (16 * X) := by
    have : (Nat.primeCounting X : ℝ) + 2 ≤ (Nat.primeCounting (16 * X) : ℝ) := by linarith
    exact_mod_cast this
  have hcard_eq : (pairBlock X).card = Nat.primeCounting (16 * X) / 2 - (Nat.primeCounting X + 1) / 2 := by
    simp [pairBlock]
  have hcard_nat : Nat.primeCounting (16 * X) - Nat.primeCounting X - 2 ≤
      2 * (pairBlock X).card := by
    rw [hcard_eq]
    omega
  have hcard_real : (Nat.primeCounting (16 * X) : ℝ) - (Nat.primeCounting X : ℝ) - 2 ≤
      2 * ((pairBlock X).card : ℝ) := by
    have hcast : ((Nat.primeCounting (16 * X) - Nat.primeCounting X - 2 : ℕ) : ℝ) ≤
        (2 * (pairBlock X).card : ℝ) := by exact_mod_cast hcard_nat
    have hsub1 : ((Nat.primeCounting (16 * X) - Nat.primeCounting X - 2 : ℕ) : ℝ) =
        (Nat.primeCounting (16 * X) : ℝ) - (Nat.primeCounting X : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      norm_num
    linarith
  linarith

/-- Telescoping bound on a discrete arithmetic-progression cosine sum. -/
private lemma abs_sum_cos_le (a : ℝ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2) (M : ℕ) :
    |∑ k ∈ Finset.range M, Real.cos (a + (k : ℝ) * θ)| ≤ 4 / θ := by
  have htele :
      2 * Real.sin (θ / 2) * ∑ k ∈ Finset.range M, Real.cos (a + (k : ℝ) * θ) =
        Real.sin (a + (M : ℝ) * θ - θ / 2) - Real.sin (a - θ / 2) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have htrig :
          2 * Real.sin (θ / 2) * Real.cos (a + (M : ℝ) * θ) =
            Real.sin (a + ((M + 1 : ℕ) : ℝ) * θ - θ / 2) -
              Real.sin (a + (M : ℝ) * θ - θ / 2) := by
        have h1 : a + ((M + 1 : ℕ) : ℝ) * θ - θ / 2 = (a + (M : ℝ) * θ) + θ / 2 := by
          push_cast; ring
        have h2 : a + (M : ℝ) * θ - θ / 2 = (a + (M : ℝ) * θ) - θ / 2 := by ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]
        ring
      rw [htrig]
      ring
  have hsin_ge : θ / 4 ≤ Real.sin (θ / 2) := by
    have hgt := Real.sin_gt_sub_cube (by linarith : (0 : ℝ) < θ / 2)
    have hcube : (θ / 2) ^ 3 / 6 ≤ θ / 4 := by
      have : (θ / 2) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
      nlinarith
    linarith
  have hsin_pos : 0 < Real.sin (θ / 2) := by linarith
  have habs_rhs : |Real.sin (a + (M : ℝ) * θ - θ / 2) - Real.sin (a - θ / 2)| ≤ 2 := by
    calc |Real.sin (a + (M : ℝ) * θ - θ / 2) - Real.sin (a - θ / 2)|
        ≤ |Real.sin (a + (M : ℝ) * θ - θ / 2)| + |Real.sin (a - θ / 2)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  have hmul : 2 * Real.sin (θ / 2) * |∑ k ∈ Finset.range M, Real.cos (a + (k : ℝ) * θ)| ≤ 2 := by
    rw [← abs_of_pos (by linarith : 0 < 2 * Real.sin (θ / 2)), ← abs_mul, htele]
    exact habs_rhs
  have hmul2 : (θ / 2) * |∑ k ∈ Finset.range M, Real.cos (a + (k : ℝ) * θ)| ≤ 2 := by
    nlinarith [abs_nonneg (∑ k ∈ Finset.range M, Real.cos (a + (k : ℝ) * θ))]
  rw [le_div_iff₀ hθ0]
  linarith

/-- Real part of `p_{2r}^{-s} - p_{2r+1}^{-s}` on the fixed vertical line `s = 15/16 + i t`. -/
noncomputable def pairCos (r : ℕ) (t : ℝ) : ℝ :=
  (pSeq (2 * r) : ℝ) ^ (-(15 / 16 : ℝ)) * Real.cos (t * Real.log (pSeq (2 * r) : ℝ)) -
    (pSeq (2 * r + 1) : ℝ) ^ (-(15 / 16 : ℝ)) * Real.cos (t * Real.log (pSeq (2 * r + 1) : ℝ))

private lemma re_nat_cpow_neg_line (n : ℕ) (hn : 0 < n) (σ t : ℝ) :
    ((n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))).re =
      (n : ℝ) ^ (-σ) * Real.cos (t * Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hlog : Complex.log (n : ℂ) = Complex.ofReal (Real.log (n : ℝ)) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  rw [Complex.cpow_def_of_ne_zero hnC, hlog, Complex.exp_re]
  have hre : (Complex.ofReal (Real.log (n : ℝ)) * -((σ : ℂ) + (t : ℂ) * Complex.I)).re =
      Real.log (n : ℝ) * (-σ) := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.neg_im, Complex.add_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
  have him : (Complex.ofReal (Real.log (n : ℝ)) * -((σ : ℂ) + (t : ℂ) * Complex.I)).im =
      -(t * Real.log (n : ℝ)) := by
    simp only [Complex.mul_im, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.neg_im, Complex.add_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
    ring
  rw [hre, him, Real.cos_neg, Real.rpow_def_of_pos hn_pos]

private lemma re_pTerm_line (η : ℕ → ℝ) (r : ℕ) (t : ℝ) :
    (pTerm η r ((15 / 16 : ℂ) + (t : ℂ) * Complex.I)).re = η r * pairCos r t := by
  unfold pTerm pairCos
  rw [show (15 / 16 : ℂ) = ((15 / 16 : ℝ) : ℂ) by push_cast; rfl]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.sub_re]
  rw [re_nat_cpow_neg_line _ (pSeq_pos (2 * r)), re_nat_cpow_neg_line _ (pSeq_pos (2 * r + 1))]

/-- Discrete grid parameters on `[X^2, 102 * X^2]` for averaging `|pairCos r t|`. -/
noncomputable def gridStep (X : ℕ) : ℝ :=
  1 / (10 * Real.log (16 * (X : ℝ)))

noncomputable def gridCount (X : ℕ) : ℕ :=
  Nat.ceil (1000 * (X : ℝ) ^ 2 * Real.log (16 * (X : ℝ))) + 1

noncomputable def gridPoint (X k : ℕ) : ℝ :=
  (X : ℝ) ^ 2 + (k : ℝ) * gridStep X

private lemma gridPoint_bounds {X k : ℕ} (hX : 3000 ≤ X) (hk : k < gridCount X) :
    (X : ℝ) ^ 2 ≤ gridPoint X k ∧ gridPoint X k ≤ 102 * (X : ℝ) ^ 2 := by
  have hXR : (3000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlog16X : 1 ≤ Real.log (16 * (X : ℝ)) := by
    have : Real.exp 1 ≤ 16 * (X : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (16 * (X : ℝ)) := Real.log_le_log (Real.exp_pos 1) this
  have hδ_pos : 0 < gridStep X := by
    unfold gridStep; positivity
  constructor
  · unfold gridPoint
    have : 0 ≤ (k : ℝ) * gridStep X := mul_nonneg (Nat.cast_nonneg k) hδ_pos.le
    linarith
  · unfold gridPoint gridStep
    have hk_le : (k : ℝ) ≤ 1000 * (X : ℝ) ^ 2 * Real.log (16 * (X : ℝ)) + 1 := by
      have h1 : k ≤ Nat.ceil (1000 * (X : ℝ) ^ 2 * Real.log (16 * (X : ℝ))) := by
        unfold gridCount at hk; omega
      have h2 : (k : ℝ) ≤ (Nat.ceil (1000 * (X : ℝ) ^ 2 * Real.log (16 * (X : ℝ))) : ℝ) := by
        exact_mod_cast h1
      have h3 : (Nat.ceil (1000 * (X : ℝ) ^ 2 * Real.log (16 * (X : ℝ))) : ℝ) ≤
          1000 * (X : ℝ) ^ 2 * Real.log (16 * (X : ℝ)) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      linarith
    have hmul : (k : ℝ) * (1 / (10 * Real.log (16 * (X : ℝ)))) ≤
        (1000 * (X : ℝ) ^ 2 * Real.log (16 * (X : ℝ)) + 1) / (10 * Real.log (16 * (X : ℝ))) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hk_le (by positivity)
    have hdiv : (1000 * (X : ℝ) ^ 2 * Real.log (16 * (X : ℝ)) + 1) / (10 * Real.log (16 * (X : ℝ))) ≤
        101 * (X : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith

/-- Discrete grid cosine average bound for frequencies in `[1/(16X), 2 log(16X)]`. -/
private lemma grid_cos_avg_le {X : ℕ} (hX : 3000 ≤ X) {ω : ℝ}
    (hω_lo : 1 / (16 * (X : ℝ)) ≤ ω) (hω_hi : ω ≤ 2 * Real.log (16 * (X : ℝ))) :
    |(1 / (gridCount X : ℝ)) * ∑ k ∈ Finset.range (gridCount X), Real.cos (ω * gridPoint X k)| ≤
      2 / (3 * (X : ℝ)) := by
  let M : ℕ := gridCount X
  let δ : ℝ := gridStep X
  have hXR : (3000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have : Real.exp 1 ≤ (X : ℝ) := by have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 1) this
  have hlog16X_pos : 0 < Real.log (16 * (X : ℝ)) := by
    have : Real.log (X : ℝ) ≤ Real.log (16 * (X : ℝ)) := Real.log_le_log hXpos (by linarith)
    linarith
  have hM_ge : 1000 * (X : ℝ) ^ 2 * Real.log (16 * (X : ℝ)) ≤ (M : ℝ) := by
    dsimp [M, gridCount]
    have h1 := Nat.le_ceil (1000 * (X : ℝ) ^ 2 * Real.log (16 * (X : ℝ)))
    push_cast; linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast (by dsimp [M, gridCount]; omega : 0 < M)
  have hδ_pos : 0 < δ := by dsimp [δ, gridStep]; positivity
  have hθ_pos : 0 < ω * δ :=
    mul_pos (lt_of_lt_of_le (by positivity) hω_lo) hδ_pos
  have hθ_le : ω * δ ≤ 1 / 2 := by
    dsimp [δ, gridStep]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hsum_eq :
      ∑ k ∈ Finset.range M, Real.cos (ω * gridPoint X k) =
        ∑ k ∈ Finset.range M, Real.cos (ω * (X : ℝ) ^ 2 + (k : ℝ) * (ω * δ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [gridPoint, δ]
    ring_nf
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (M : ℝ)), hsum_eq]
  have hcos := abs_sum_cos_le (ω * (X : ℝ) ^ 2) hθ_pos hθ_le M
  have hMθ : (25 / 4 : ℝ) * (X : ℝ) ≤ (M : ℝ) * (ω * δ) := by
    have h1 : 100 * (X : ℝ) ^ 2 ≤ (M : ℝ) * δ := by
      dsimp [δ, gridStep]
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      linarith
    calc (25 / 4 : ℝ) * (X : ℝ)
        = 100 * (X : ℝ) ^ 2 * (1 / (16 * (X : ℝ))) := by field_simp [hXpos.ne']; ring
      _ ≤ (M : ℝ) * δ * ω := mul_le_mul h1 hω_lo (by positivity) (by positivity)
      _ = (M : ℝ) * (ω * δ) := by ring
  calc (1 / (M : ℝ)) * |∑ k ∈ Finset.range M, Real.cos (ω * (X : ℝ) ^ 2 + (k : ℝ) * (ω * δ))|
      ≤ (1 / (M : ℝ)) * (4 / (ω * δ)) := mul_le_mul_of_nonneg_left hcos (by positivity)
    _ = 4 / ((M : ℝ) * (ω * δ)) := by field_simp [hM_pos.ne', hθ_pos.ne']
    _ ≤ 4 / ((25 / 4 : ℝ) * (X : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hMθ
    _ ≤ 2 / (3 * (X : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith

/-- Pure real-algebra combination for the averaged square of `pairCos`. -/
private lemma avg_sq_algebra {A P Q PQ c1 c2 c3 c4 δ : ℝ}
    (hA : 0 ≤ A) (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q) (hPQ0 : 0 ≤ PQ)
    (hP_ge : (1 / 256 : ℝ) * A ≤ P) (hP_le : P ≤ A) (hQ_le : Q ≤ A) (hPQ_le : PQ ≤ A)
    (h1 : |c1| ≤ δ) (h2 : |c2| ≤ δ) (h3 : |c3| ≤ δ) (h4 : |c4| ≤ δ)
    (hδ : 3 * δ ≤ 1 / 1500) :
    (1 / 1024 : ℝ) * A ≤
      (1 / 2 : ℝ) * P + (1 / 2 : ℝ) * Q + (1 / 2 : ℝ) * P * c1 + (1 / 2 : ℝ) * Q * c2 -
        PQ * c3 - PQ * c4 := by
  have hmul : ∀ {a b c : ℝ}, 0 ≤ a → a ≤ b → |c| ≤ δ → -(b * δ) ≤ a * c := by
    intro a b c ha hab hc
    have hδ0 : 0 ≤ δ := (abs_nonneg c).trans hc
    have hc1 : -δ ≤ c := (abs_le.mp hc).1
    have h_1 : a * (-δ) ≤ a * c := mul_le_mul_of_nonneg_left hc1 ha
    have h_2 : a * δ ≤ b * δ := mul_le_mul_of_nonneg_right hab hδ0
    linarith
  have e1 : -(A * δ) / 2 ≤ (1 / 2 : ℝ) * P * c1 := by
    have := hmul hP0 hP_le h1; linarith
  have e2 : -(A * δ) / 2 ≤ (1 / 2 : ℝ) * Q * c2 := by
    have := hmul hQ0 hQ_le h2; linarith
  have e3 : -(A * δ) ≤ -(PQ * c3) := by
    have := hmul hPQ0 hPQ_le (by rw [abs_neg]; exact h3); linarith
  have e4 : -(A * δ) ≤ -(PQ * c4) := by
    have := hmul hPQ0 hPQ_le (by rw [abs_neg]; exact h4); linarith
  have h3δA : 3 * δ * A ≤ (1 / 1500 : ℝ) * A := mul_le_mul_of_nonneg_right hδ hA
  linarith

/-- Pointwise trigonometric expansion of `(pairCos r t)^2`. -/
private lemma pairCos_sq_expand (r : ℕ) (t : ℝ) :
    pairCos r t ^ 2 =
      (1 / 2 : ℝ) * (pSeq (2 * r) : ℝ) ^ (-(15 / 8 : ℝ)) +
      (1 / 2 : ℝ) * (pSeq (2 * r + 1) : ℝ) ^ (-(15 / 8 : ℝ)) +
      (1 / 2 : ℝ) * (pSeq (2 * r) : ℝ) ^ (-(15 / 8 : ℝ)) * Real.cos (2 * Real.log (pSeq (2 * r) : ℝ) * t) +
      (1 / 2 : ℝ) * (pSeq (2 * r + 1) : ℝ) ^ (-(15 / 8 : ℝ)) * Real.cos (2 * Real.log (pSeq (2 * r + 1) : ℝ) * t) -
      (pSeq (2 * r) : ℝ) ^ (-(15 / 16 : ℝ)) * (pSeq (2 * r + 1) : ℝ) ^ (-(15 / 16 : ℝ)) *
        Real.cos ((Real.log (pSeq (2 * r) : ℝ) + Real.log (pSeq (2 * r + 1) : ℝ)) * t) -
      (pSeq (2 * r) : ℝ) ^ (-(15 / 16 : ℝ)) * (pSeq (2 * r + 1) : ℝ) ^ (-(15 / 16 : ℝ)) *
        Real.cos ((Real.log (pSeq (2 * r + 1) : ℝ) - Real.log (pSeq (2 * r) : ℝ)) * t) := by
  set p : ℝ := (pSeq (2 * r) : ℝ)
  set q : ℝ := (pSeq (2 * r + 1) : ℝ)
  have hp_pos : 0 < p := by dsimp [p]; exact_mod_cast pSeq_pos (2 * r)
  have hq_pos : 0 < q := by dsimp [q]; exact_mod_cast pSeq_pos (2 * r + 1)
  have hp2 : (p ^ (-(15 / 16 : ℝ))) ^ 2 = p ^ (-(15 / 8 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; congr 1; norm_num
  have hq2 : (q ^ (-(15 / 16 : ℝ))) ^ 2 = q ^ (-(15 / 8 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; congr 1; norm_num
  have hc1 : Real.cos (t * Real.log p) ^ 2 = (1 + Real.cos (2 * Real.log p * t)) / 2 := by
    have h := Real.cos_two_mul (t * Real.log p)
    rw [show 2 * (t * Real.log p) = 2 * Real.log p * t by ring] at h
    linarith
  have hc2 : Real.cos (t * Real.log q) ^ 2 = (1 + Real.cos (2 * Real.log q * t)) / 2 := by
    have h := Real.cos_two_mul (t * Real.log q)
    rw [show 2 * (t * Real.log q) = 2 * Real.log q * t by ring] at h
    linarith
  have hcc : 2 * Real.cos (t * Real.log p) * Real.cos (t * Real.log q) =
      Real.cos ((Real.log p + Real.log q) * t) + Real.cos ((Real.log q - Real.log p) * t) := by
    have ha : (Real.log p + Real.log q) * t = t * Real.log q + t * Real.log p := by ring
    have hb : (Real.log q - Real.log p) * t = t * Real.log q - t * Real.log p := by ring
    rw [ha, hb, Real.cos_add, Real.cos_sub]
    ring
  have hpc : pairCos r t =
      p ^ (-(15 / 16 : ℝ)) * Real.cos (t * Real.log p) -
      q ^ (-(15 / 16 : ℝ)) * Real.cos (t * Real.log q) := rfl
  rw [hpc]
  calc (p ^ (-(15 / 16 : ℝ)) * Real.cos (t * Real.log p) -
        q ^ (-(15 / 16 : ℝ)) * Real.cos (t * Real.log q)) ^ 2
      = (p ^ (-(15 / 16 : ℝ))) ^ 2 * Real.cos (t * Real.log p) ^ 2 +
        (q ^ (-(15 / 16 : ℝ))) ^ 2 * Real.cos (t * Real.log q) ^ 2 -
        p ^ (-(15 / 16 : ℝ)) * q ^ (-(15 / 16 : ℝ)) *
          (2 * Real.cos (t * Real.log p) * Real.cos (t * Real.log q)) := by ring
    _ = _ := by rw [hp2, hq2, hc1, hc2, hcc]; ring

/-- Single-pair lower bound on the discrete grid average of `|pairCos r t|`. -/
private lemma pairCos_abs_avg_ge {X r : ℕ} (hX : 3000 ≤ X)
    (hlo : X < pSeq (2 * r)) (hhi : pSeq (2 * r + 1) ≤ 16 * X) :
    (1 / 2048 : ℝ) * (X : ℝ) ^ (-(15 / 16 : ℝ)) ≤
      (1 / (gridCount X : ℝ)) * ∑ k ∈ Finset.range (gridCount X), |pairCos r (gridPoint X k)| := by
  set p : ℝ := (pSeq (2 * r) : ℝ)
  set q : ℝ := (pSeq (2 * r + 1) : ℝ)
  set M : ℕ := gridCount X
  have hXR : (3000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hp_gt_X : (X : ℝ) < p := by dsimp [p]; exact_mod_cast hlo
  have hp_lt_q : p < q := by dsimp [p, q]; exact_mod_cast pSeq_strictMono (Nat.lt_succ_self (2 * r))
  have hqp_ge1 : 1 ≤ q - p := by
    have hnat : pSeq (2 * r) + 1 ≤ pSeq (2 * r + 1) := pSeq_strictMono (Nat.lt_succ_self (2 * r))
    have hreal : p + 1 ≤ q := by dsimp [p, q]; exact_mod_cast hnat
    linarith
  have hq_le : q ≤ 16 * (X : ℝ) := by
    have h1 : q ≤ ((16 * X : ℕ) : ℝ) := by dsimp [q]; exact_mod_cast hhi
    push_cast at h1; linarith
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have : Real.exp 1 ≤ (X : ℝ) := by have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 1) this
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast (by dsimp [M, gridCount]; omega : 0 < M)
  have hlogp_lo : 1 ≤ Real.log p := hlogX_ge1.trans (Real.log_le_log hXpos hp_gt_X.le)
  have hlogq_lo : 1 ≤ Real.log q := hlogp_lo.trans (Real.log_le_log hp_pos hp_lt_q.le)
  have hlogp_hi : Real.log p ≤ Real.log (16 * (X : ℝ)) :=
    Real.log_le_log hp_pos (hp_lt_q.le.trans hq_le)
  have hlogq_hi : Real.log q ≤ Real.log (16 * (X : ℝ)) :=
    Real.log_le_log hq_pos hq_le
  have hlog_diff_lo : 1 / (16 * (X : ℝ)) ≤ Real.log q - Real.log p := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hp_pos hq_pos)
    rw [Real.log_div hp_pos.ne' hq_pos.ne'] at h1
    have h2 : 1 - p / q ≤ Real.log q - Real.log p := by linarith
    have h3 : 1 / (16 * (X : ℝ)) ≤ 1 - p / q := by
      have hsub : 1 - p / q = (q - p) / q := by field_simp [hq_pos.ne']
      rw [hsub, div_le_div_iff₀ (by positivity) hq_pos]
      nlinarith
    exact h3.trans h2
  have h16X_le1 : (1 : ℝ) / (16 * (X : ℝ)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have havg1 := grid_cos_avg_le hX (ω := 2 * Real.log p) (by linarith) (by linarith)
  have havg2 := grid_cos_avg_le hX (ω := 2 * Real.log q) (by linarith) (by linarith)
  have havg3 := grid_cos_avg_le hX (ω := Real.log p + Real.log q) (by linarith) (by linarith)
  have havg4 := grid_cos_avg_le hX (ω := Real.log q - Real.log p) hlog_diff_lo (by linarith)
  have havg_sq_eq :
      (1 / (M : ℝ)) * ∑ k ∈ Finset.range M, pairCos r (gridPoint X k) ^ 2 =
        (1 / 2 : ℝ) * p ^ (-(15 / 8 : ℝ)) + (1 / 2 : ℝ) * q ^ (-(15 / 8 : ℝ)) +
        (1 / 2 : ℝ) * p ^ (-(15 / 8 : ℝ)) *
          ((1 / (M : ℝ)) * ∑ k ∈ Finset.range M, Real.cos (2 * Real.log p * gridPoint X k)) +
        (1 / 2 : ℝ) * q ^ (-(15 / 8 : ℝ)) *
          ((1 / (M : ℝ)) * ∑ k ∈ Finset.range M, Real.cos (2 * Real.log q * gridPoint X k)) -
        p ^ (-(15 / 16 : ℝ)) * q ^ (-(15 / 16 : ℝ)) *
          ((1 / (M : ℝ)) * ∑ k ∈ Finset.range M, Real.cos ((Real.log p + Real.log q) * gridPoint X k)) -
        p ^ (-(15 / 16 : ℝ)) * q ^ (-(15 / 16 : ℝ)) *
          ((1 / (M : ℝ)) * ∑ k ∈ Finset.range M, Real.cos ((Real.log q - Real.log p) * gridPoint X k)) := by
    simp_rw [pairCos_sq_expand r]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum]
    field_simp [hM_pos.ne']
    ring
  have hp_pow_le : p ^ (-(15 / 16 : ℝ)) ≤ (X : ℝ) ^ (-(15 / 16 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hXpos hp_gt_X.le (by norm_num)
  have hq_pow_le : q ^ (-(15 / 16 : ℝ)) ≤ (X : ℝ) ^ (-(15 / 16 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hXpos (hp_gt_X.trans hp_lt_q).le (by norm_num)
  have hp2_le : p ^ (-(15 / 8 : ℝ)) ≤ (X : ℝ) ^ (-(15 / 8 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hXpos hp_gt_X.le (by norm_num)
  have hq2_le : q ^ (-(15 / 8 : ℝ)) ≤ (X : ℝ) ^ (-(15 / 8 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hXpos (hp_gt_X.trans hp_lt_q).le (by norm_num)
  have hpq_le : p ^ (-(15 / 16 : ℝ)) * q ^ (-(15 / 16 : ℝ)) ≤ (X : ℝ) ^ (-(15 / 8 : ℝ)) := by
    have h1 : p ^ (-(15 / 16 : ℝ)) * q ^ (-(15 / 16 : ℝ)) ≤
        (X : ℝ) ^ (-(15 / 16 : ℝ)) * (X : ℝ) ^ (-(15 / 16 : ℝ)) :=
      mul_le_mul hp_pow_le hq_pow_le (Real.rpow_pos_of_pos hq_pos _).le (Real.rpow_pos_of_pos hXpos _).le
    rw [← Real.rpow_add hXpos, show -(15 / 16 : ℝ) + -(15 / 16 : ℝ) = -(15 / 8 : ℝ) by norm_num] at h1
    exact h1
  have hp2_ge : (1 / 256 : ℝ) * (X : ℝ) ^ (-(15 / 8 : ℝ)) ≤ p ^ (-(15 / 8 : ℝ)) := by
    have h16 : (16 * (X : ℝ)) ^ (-(15 / 8 : ℝ)) ≤ p ^ (-(15 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hp_pos (hp_lt_q.le.trans hq_le) (by norm_num)
    rw [Real.mul_rpow (by norm_num) hXpos.le] at h16
    have h16_ge : (1 / 256 : ℝ) ≤ (16 : ℝ) ^ (-(15 / 8 : ℝ)) := by
      have hle : (16 : ℝ) ^ (-2 : ℝ) ≤ (16 : ℝ) ^ (-(15 / 8 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hval : (16 : ℝ) ^ (-2 : ℝ) = 1 / 256 := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]
        norm_num
      rw [hval] at hle
      exact hle
    exact (mul_le_mul_of_nonneg_right h16_ge (Real.rpow_pos_of_pos hXpos _).le).trans h16
  have h2X : 3 * (2 / (3 * (X : ℝ))) ≤ 1 / 1500 := by
    have hsimp : 3 * (2 / (3 * (X : ℝ))) = 2 / (X : ℝ) := by field_simp [hXpos.ne']
    rw [hsimp, div_le_div_iff₀ hXpos (by norm_num)]
    linarith
  have havg_sq_ge : (1 / 1024 : ℝ) * (X : ℝ) ^ (-(15 / 8 : ℝ)) ≤
      (1 / (M : ℝ)) * ∑ k ∈ Finset.range M, pairCos r (gridPoint X k) ^ 2 := by
    rw [havg_sq_eq]
    exact avg_sq_algebra
      (Real.rpow_pos_of_pos hXpos _).le
      (Real.rpow_pos_of_pos hp_pos _).le
      (Real.rpow_pos_of_pos hq_pos _).le
      (mul_nonneg (Real.rpow_pos_of_pos hp_pos _).le (Real.rpow_pos_of_pos hq_pos _).le)
      hp2_ge hp2_le hq2_le hpq_le havg1 havg2 havg3 havg4 h2X
  have hpt : ∀ k ∈ Finset.range M,
      pairCos r (gridPoint X k) ^ 2 ≤ 2 * (X : ℝ) ^ (-(15 / 16 : ℝ)) * |pairCos r (gridPoint X k)| := by
    intro k _
    have habs : |pairCos r (gridPoint X k)| ≤ 2 * (X : ℝ) ^ (-(15 / 16 : ℝ)) := by
      have hpc : pairCos r (gridPoint X k) =
          p ^ (-(15 / 16 : ℝ)) * Real.cos (gridPoint X k * Real.log p) -
          q ^ (-(15 / 16 : ℝ)) * Real.cos (gridPoint X k * Real.log q) := rfl
      rw [hpc]
      calc |p ^ (-(15 / 16 : ℝ)) * Real.cos (gridPoint X k * Real.log p) -
            q ^ (-(15 / 16 : ℝ)) * Real.cos (gridPoint X k * Real.log q)|
          ≤ |p ^ (-(15 / 16 : ℝ)) * Real.cos (gridPoint X k * Real.log p)| +
            |q ^ (-(15 / 16 : ℝ)) * Real.cos (gridPoint X k * Real.log q)| := abs_sub _ _
        _ ≤ p ^ (-(15 / 16 : ℝ)) * 1 + q ^ (-(15 / 16 : ℝ)) * 1 := by
              rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _),
                abs_of_pos (Real.rpow_pos_of_pos hq_pos _)]
              exact add_le_add
                (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.rpow_pos_of_pos hp_pos _).le)
                (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.rpow_pos_of_pos hq_pos _).le)
        _ ≤ 2 * (X : ℝ) ^ (-(15 / 16 : ℝ)) := by linarith [hp_pow_le, hq_pow_le]
    calc pairCos r (gridPoint X k) ^ 2
        = |pairCos r (gridPoint X k)| * |pairCos r (gridPoint X k)| := by rw [← sq, sq_abs]
      _ ≤ 2 * (X : ℝ) ^ (-(15 / 16 : ℝ)) * |pairCos r (gridPoint X k)| :=
          mul_le_mul_of_nonneg_right habs (abs_nonneg _)
  have hsum_le :
      (1 / (M : ℝ)) * ∑ k ∈ Finset.range M, pairCos r (gridPoint X k) ^ 2 ≤
        2 * (X : ℝ) ^ (-(15 / 16 : ℝ)) *
          ((1 / (M : ℝ)) * ∑ k ∈ Finset.range M, |pairCos r (gridPoint X k)|) := by
    have h1 := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (M : ℝ))
    linarith
  have hX2_eq : (X : ℝ) ^ (-(15 / 8 : ℝ)) = (X : ℝ) ^ (-(15 / 16 : ℝ)) * (X : ℝ) ^ (-(15 / 16 : ℝ)) := by
    rw [← Real.rpow_add hXpos]; congr 1; norm_num
  have hcomb : (1 / 1024 : ℝ) * ((X : ℝ) ^ (-(15 / 16 : ℝ)) * (X : ℝ) ^ (-(15 / 16 : ℝ))) ≤
      2 * (X : ℝ) ^ (-(15 / 16 : ℝ)) * ((1 / (M : ℝ)) * ∑ k ∈ Finset.range M, |pairCos r (gridPoint X k)|) := by
    rw [← hX2_eq]; exact havg_sq_ge.trans hsum_le
  have hXσ_pos : 0 < (X : ℝ) ^ (-(15 / 16 : ℝ)) := Real.rpow_pos_of_pos hXpos _
  nlinarith

/-- Existence of a single vertical height `t ∈ [X^2, 102 * X^2]` with large `∑_{r ∈ pairBlock X} |pairCos r t|`. -/
private lemma exists_good_t {X : ℕ} (hX : 3000 ≤ X)
    (hcard : (X : ℝ) / Real.log (X : ℝ) ≤ ((pairBlock X).card : ℝ)) :
    ∃ t : ℝ, (X : ℝ) ^ 2 ≤ t ∧ t ≤ 102 * (X : ℝ) ^ 2 ∧
      (1 / 2048 : ℝ) * (X : ℝ) ^ (1 / 16 : ℝ) / Real.log (X : ℝ) ≤
        ∑ r ∈ pairBlock X, |pairCos r t| := by
  let M : ℕ := gridCount X
  have hMpos : 0 < M := by dsimp [M, gridCount]; omega
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have havg_sum :
      (1 / 2048 : ℝ) * (X : ℝ) ^ (1 / 16 : ℝ) / Real.log (X : ℝ) ≤
        (1 / (M : ℝ)) * ∑ k ∈ Finset.range M, ∑ r ∈ pairBlock X, |pairCos r (gridPoint X k)| := by
    have hswap :
        (1 / (M : ℝ)) * ∑ k ∈ Finset.range M, ∑ r ∈ pairBlock X, |pairCos r (gridPoint X k)| =
          ∑ r ∈ pairBlock X, ((1 / (M : ℝ)) * ∑ k ∈ Finset.range M, |pairCos r (gridPoint X k)|) := by
      rw [Finset.sum_comm, Finset.mul_sum]
    rw [hswap]
    have hlow :
        ((pairBlock X).card : ℝ) * ((1 / 2048 : ℝ) * (X : ℝ) ^ (-(15 / 16 : ℝ))) ≤
          ∑ r ∈ pairBlock X, ((1 / (M : ℝ)) * ∑ k ∈ Finset.range M, |pairCos r (gridPoint X k)|) := by
      calc ((pairBlock X).card : ℝ) * ((1 / 2048 : ℝ) * (X : ℝ) ^ (-(15 / 16 : ℝ)))
          = ∑ _r ∈ pairBlock X, ((1 / 2048 : ℝ) * (X : ℝ) ^ (-(15 / 16 : ℝ))) := by simp
        _ ≤ ∑ r ∈ pairBlock X, ((1 / (M : ℝ)) * ∑ k ∈ Finset.range M, |pairCos r (gridPoint X k)|) := by
            refine Finset.sum_le_sum fun r hr => ?_
            obtain ⟨hlo, hhi⟩ := mem_pairBlock_bounds hr
            exact pairCos_abs_avg_ge hX hlo hhi
    have hpow_mul : ((X : ℝ) / Real.log (X : ℝ)) * ((1 / 2048 : ℝ) * (X : ℝ) ^ (-(15 / 16 : ℝ))) =
        (1 / 2048 : ℝ) * (X : ℝ) ^ (1 / 16 : ℝ) / Real.log (X : ℝ) := by
      have h1 : (X : ℝ) * (X : ℝ) ^ (-(15 / 16 : ℝ)) = (X : ℝ) ^ (1 / 16 : ℝ) := by
        nth_rw 1 [← Real.rpow_one (X : ℝ)]
        rw [← Real.rpow_add hXpos]
        congr 1; norm_num
      calc ((X : ℝ) / Real.log (X : ℝ)) * ((1 / 2048 : ℝ) * (X : ℝ) ^ (-(15 / 16 : ℝ)))
          = (1 / 2048 : ℝ) * ((X : ℝ) * (X : ℝ) ^ (-(15 / 16 : ℝ))) / Real.log (X : ℝ) := by ring
        _ = (1 / 2048 : ℝ) * (X : ℝ) ^ (1 / 16 : ℝ) / Real.log (X : ℝ) := by rw [h1]
    calc (1 / 2048 : ℝ) * (X : ℝ) ^ (1 / 16 : ℝ) / Real.log (X : ℝ)
        = ((X : ℝ) / Real.log (X : ℝ)) * ((1 / 2048 : ℝ) * (X : ℝ) ^ (-(15 / 16 : ℝ))) := hpow_mul.symm
      _ ≤ ((pairBlock X).card : ℝ) * ((1 / 2048 : ℝ) * (X : ℝ) ^ (-(15 / 16 : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ _ := hlow
  -- Find `k ∈ range M` whose value is at least the average
  have hex : ∃ k ∈ Finset.range M,
      (1 / 2048 : ℝ) * (X : ℝ) ^ (1 / 16 : ℝ) / Real.log (X : ℝ) ≤
        ∑ r ∈ pairBlock X, |pairCos r (gridPoint X k)| := by
    by_contra hall
    push Not at hall
    have hlt : ∑ k ∈ Finset.range M, ∑ r ∈ pairBlock X, |pairCos r (gridPoint X k)| <
        ∑ _k ∈ Finset.range M, ((1 / 2048 : ℝ) * (X : ℝ) ^ (1 / 16 : ℝ) / Real.log (X : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hMpos.ne') hall
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
    have hlt' : (1 / (M : ℝ)) * ∑ k ∈ Finset.range M, ∑ r ∈ pairBlock X, |pairCos r (gridPoint X k)| <
        (1 / 2048 : ℝ) * (X : ℝ) ^ (1 / 16 : ℝ) / Real.log (X : ℝ) := by
      have := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < 1 / (M : ℝ))
      field_simp [hMR.ne'] at this ⊢
      linarith
    linarith
  obtain ⟨k, hk, hk_ge⟩ := hex
  have hk_lt : k < gridCount X := Finset.mem_range.mp hk
  obtain ⟨ht1, ht2⟩ := gridPoint_bounds hX hk_lt
  exact ⟨gridPoint X k, ht1, ht2, hk_ge⟩

/-! ## Section 4: Greedy Stage Construction and Super-Quadratic Growth of `F` -/

private lemma exists_large_X (D : ℝ) (Xmin : ℕ) :
    ∃ X : ℕ, Xmin ≤ X ∧ 3000 ≤ X ∧
      D + 2 * Real.log (102 * (X : ℝ) ^ 2) ≤
        (1 / 2048 : ℝ) * (X : ℝ) ^ (1 / 16 : ℝ) / Real.log (X : ℝ) := by
  let L : ℝ := max 1 (max D (Real.log 102))
  let Y : ℝ := 100000000 * L
  let X : ℕ := max (max Xmin 3000) (Nat.ceil (Y ^ (64 : ℕ)) + 1)
  refine ⟨X, le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  have hX3 : 3000 ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hL1 : 1 ≤ L := le_max_left _ _
  have hLD : D ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL102 : Real.log 102 ≤ L := le_trans (le_max_right _ _) (le_max_right _ _)
  have hYpos : 0 < Y := by dsimp [Y]; linarith
  have hY64_le : Y ^ (64 : ℕ) ≤ (X : ℝ) := by
    have h1 : Nat.ceil (Y ^ (64 : ℕ)) ≤ X :=
      le_trans (Nat.le_succ _) (le_max_right _ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  let y : ℝ := (X : ℝ) ^ (1 / 64 : ℝ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hXpos _
  have hy_ge : Y ≤ y := by
    have h1 := Real.rpow_le_rpow (by positivity) hY64_le (by norm_num : (0 : ℝ) ≤ 1 / 64)
    have h2 : (Y ^ (64 : ℕ)) ^ (1 / 64 : ℝ) = Y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
      norm_num
    linarith
  have hy2 : (X : ℝ) ^ (1 / 32 : ℝ) = y ^ 2 := by
    dsimp [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    congr 1; norm_num
  have hy4 : (X : ℝ) ^ (1 / 16 : ℝ) = y ^ 4 := by
    dsimp [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    congr 1; norm_num
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlogX_le1 : Real.log (X : ℝ) ≤ 64 * y := by
    have := log_le_rpow_div_elem hXpos (by norm_num : (0 : ℝ) < 1 / 64)
    dsimp [y]; linarith
  have hlogX_le2 : Real.log (X : ℝ) ≤ 32 * y ^ 2 := by
    have := log_le_rpow_div_elem hXpos (by norm_num : (0 : ℝ) < 1 / 32)
    rw [hy2] at this; linarith
  have hmain_ge : (1 / 65536 : ℝ) * y ^ 2 ≤
      (1 / 2048 : ℝ) * (X : ℝ) ^ (1 / 16 : ℝ) / Real.log (X : ℝ) := by
    rw [hy4, le_div_iff₀ hlogX_pos]
    have : (1 / 65536 : ℝ) * y ^ 2 * Real.log (X : ℝ) ≤ (1 / 65536 : ℝ) * y ^ 2 * (32 * y ^ 2) :=
      mul_le_mul_of_nonneg_left hlogX_le2 (by positivity)
    linarith
  have hlog_rhs : 2 * Real.log (102 * (X : ℝ) ^ 2) = 2 * Real.log 102 + 4 * Real.log (X : ℝ) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    ring
  rw [hlog_rhs]
  have hrhs_le : D + (2 * Real.log 102 + 4 * Real.log (X : ℝ)) ≤ 3 * L + 256 * y := by
    linarith [hLD, hL102, hlogX_le1]
  have hgap : 3 * L + 256 * y ≤ (1 / 65536 : ℝ) * y ^ 2 := by
    have hy_ge2 : 100000000 ≤ y := by dsimp [Y] at hy_ge; nlinarith
    have hy_geL : 100000000 * L ≤ y := hy_ge
    nlinarith
  linarith

private lemma exists_tail_cutoff (Rmin X : ℕ) :
    ∃ R : ℕ, Rmin < R ∧ Nat.primeCounting (16 * X) / 2 ≤ R ∧
      ((1 + 102 * (X : ℝ) ^ 2) / (15 / 16 : ℝ)) * (pSeq (2 * R) : ℝ) ^ (-(15 / 16 : ℝ)) ≤ 1 := by
  let A : ℝ := (1 + 102 * (X : ℝ) ^ 2) / (15 / 16 : ℝ)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let R : ℕ := max (max (Rmin + 1) (Nat.primeCounting (16 * X) / 2)) (Nat.ceil (A ^ (2 : ℕ)) + 1)
  refine ⟨R, by omega, le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  have hA2_le : A ^ (2 : ℕ) ≤ (R : ℝ) := by
    have h1 : Nat.ceil (A ^ (2 : ℕ)) ≤ R := le_trans (Nat.le_succ _) (le_max_right _ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hp_ge : A ^ (2 : ℕ) ≤ (pSeq (2 * R) : ℝ) := by
    have h1 : R ≤ pSeq (2 * R) := by have := pSeq_ge_add_two (2 * R); omega
    exact hA2_le.trans (by exact_mod_cast h1)
  have hp_pos : (0 : ℝ) < (pSeq (2 * R) : ℝ) := by exact_mod_cast pSeq_pos (2 * R)
  have h1 : (pSeq (2 * R) : ℝ) ^ (-(15 / 16 : ℝ)) ≤ (A ^ (2 : ℕ)) ^ (-(15 / 16 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hp_ge (by norm_num)
  have h2 : (A ^ (2 : ℕ)) ^ (-(15 / 16 : ℝ)) = A ^ (-(15 / 8 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le]; congr 1; norm_num
  have h3 : A * A ^ (-(15 / 8 : ℝ)) ≤ 1 := by
    have hA_ge1 : 1 ≤ A := by
      dsimp [A]
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    nth_rw 1 [← Real.rpow_one A]
    rw [← Real.rpow_add hA_pos]
    calc A ^ (1 + -(15 / 8 : ℝ))
        ≤ A ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA_ge1 (by norm_num)
      _ = 1 := Real.rpow_zero A
  calc A * (pSeq (2 * R) : ℝ) ^ (-(15 / 16 : ℝ))
      ≤ A * (A ^ (2 : ℕ)) ^ (-(15 / 16 : ℝ)) := mul_le_mul_of_nonneg_left h1 hA_pos.le
    _ = A * A ^ (-(15 / 8 : ℝ)) := by rw [h2]
    _ ≤ 1 := h3

/-- Clean stage data indexed by `j : ℕ`. -/
private structure StageAt (j : ℕ) where
  Rstart : ℕ
  X : ℕ
  t : ℝ
  Rend : ℕ
  hR_lt : Rstart < Rend
  hX_ge : 3000 ≤ X
  ht_lo : (X : ℝ) ^ 2 ≤ t
  ht_hi : t ≤ 102 * (X : ℝ) ^ 2
  hsub : pairBlock X ⊆ Finset.Ico Rstart Rend
  hactive : 2 * (Rstart : ℝ) + constK + 2 * Real.log (102 * (X : ℝ) ^ 2) + (j : ℝ) + 2 ≤
    ∑ r ∈ pairBlock X, |pairCos r t|
  htail : ((1 + 102 * (X : ℝ) ^ 2) / (15 / 16 : ℝ)) * (pSeq (2 * Rend) : ℝ) ^ (-(15 / 16 : ℝ)) ≤ 1

private noncomputable def nextStage (X₀ : ℕ) (_hX₀ : 3000 ≤ X₀)
    (hcheb : ∀ X : ℕ, X₀ ≤ X → (X : ℝ) / Real.log (X : ℝ) ≤ ((pairBlock X).card : ℝ))
    (j Rstart : ℕ) : StageAt j := by
  have hXex := exists_large_X (2 * (Rstart : ℝ) + constK + (j : ℝ) + 2) (max X₀ (pSeq (2 * Rstart)))
  let X : ℕ := Classical.choose hXex
  have hXspec := Classical.choose_spec hXex
  have hX_ge_X₀ : X₀ ≤ X := le_trans (le_max_left _ _) hXspec.1
  have hX_ge_p : pSeq (2 * Rstart) ≤ X := le_trans (le_max_right _ _) hXspec.1
  have hX_ge_3000 : 3000 ≤ X := hXspec.2.1
  have hX_ineq : 2 * (Rstart : ℝ) + constK + (j : ℝ) + 2 + 2 * Real.log (102 * (X : ℝ) ^ 2) ≤
      (1 / 2048 : ℝ) * (X : ℝ) ^ (1 / 16 : ℝ) / Real.log (X : ℝ) := hXspec.2.2
  have htex := exists_good_t hX_ge_3000 (hcheb X hX_ge_X₀)
  let t : ℝ := Classical.choose htex
  have htspec := Classical.choose_spec htex
  have hRex := exists_tail_cutoff Rstart X
  let Rend : ℕ := Classical.choose hRex
  have hRspec := Classical.choose_spec hRex
  refine
    { Rstart := Rstart
      X := X
      t := t
      Rend := Rend
      hR_lt := hRspec.1
      hX_ge := hX_ge_3000
      ht_lo := htspec.1
      ht_hi := htspec.2.1
      hsub := ?_
      hactive := ?_
      htail := hRspec.2.2 }
  · intro r hr
    refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
    · have hlo := (mem_pairBlock_bounds hr).1
      have hplt : pSeq (2 * Rstart) < pSeq (2 * r) := lt_of_le_of_lt hX_ge_p hlo
      have h2lt : 2 * Rstart < 2 * r := pSeq_strictMono.lt_iff_lt.mp hplt
      omega
    · have hrlt : r < Nat.primeCounting (16 * X) / 2 := (Finset.mem_Ico.mp hr).2
      exact lt_of_lt_of_le hrlt hRspec.2.1
  · linarith [hX_ineq, htspec.2.2]

private noncomputable def buildStages (X₀ : ℕ) (hX₀ : 3000 ≤ X₀)
    (hcheb : ∀ X : ℕ, X₀ ≤ X → (X : ℝ) / Real.log (X : ℝ) ≤ ((pairBlock X).card : ℝ)) :
    (j : ℕ) → StageAt j
  | 0 => nextStage X₀ hX₀ hcheb 0 0
  | j + 1 => nextStage X₀ hX₀ hcheb (j + 1) (buildStages X₀ hX₀ hcheb j).Rend

private lemma buildStages_Rstart_zero (X₀ : ℕ) (hX₀ : 3000 ≤ X₀)
    (hcheb : ∀ X : ℕ, X₀ ≤ X → (X : ℝ) / Real.log (X : ℝ) ≤ ((pairBlock X).card : ℝ)) :
    (buildStages X₀ hX₀ hcheb 0).Rstart = 0 := rfl

private lemma buildStages_Rstart_succ (X₀ : ℕ) (hX₀ : 3000 ≤ X₀)
    (hcheb : ∀ X : ℕ, X₀ ≤ X → (X : ℝ) / Real.log (X : ℝ) ≤ ((pairBlock X).card : ℝ)) (j : ℕ) :
    (buildStages X₀ hX₀ hcheb (j + 1)).Rstart = (buildStages X₀ hX₀ hcheb j).Rend := rfl

private lemma buildStages_strictMono_Rend (X₀ : ℕ) (hX₀ : 3000 ≤ X₀)
    (hcheb : ∀ X : ℕ, X₀ ≤ X → (X : ℝ) / Real.log (X : ℝ) ≤ ((pairBlock X).card : ℝ)) :
    StrictMono (fun j => (buildStages X₀ hX₀ hcheb j).Rend) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  rw [← buildStages_Rstart_succ X₀ hX₀ hcheb j]
  exact (buildStages X₀ hX₀ hcheb (j + 1)).hR_lt

private lemma buildStages_Rend_ge (X₀ : ℕ) (hX₀ : 3000 ≤ X₀)
    (hcheb : ∀ X : ℕ, X₀ ≤ X → (X : ℝ) / Real.log (X : ℝ) ≤ ((pairBlock X).card : ℝ)) (j : ℕ) :
    j + 1 ≤ (buildStages X₀ hX₀ hcheb j).Rend := by
  induction j with
  | zero =>
    have := (buildStages X₀ hX₀ hcheb 0).hR_lt
    rw [buildStages_Rstart_zero] at this
    omega
  | succ j ih =>
    have := (buildStages X₀ hX₀ hcheb (j + 1)).hR_lt
    rw [buildStages_Rstart_succ] at this
    omega

/-- Given the stage sequence, assign each index `r : ℕ` to its unique stage `j` with `Rstart_j ≤ r < Rend_j`. -/
private noncomputable def stageOf (X₀ : ℕ) (hX₀ : 3000 ≤ X₀)
    (hcheb : ∀ X : ℕ, X₀ ≤ X → (X : ℝ) / Real.log (X : ℝ) ≤ ((pairBlock X).card : ℝ)) (r : ℕ) : ℕ :=
  Nat.find (⟨r, by have := buildStages_Rend_ge X₀ hX₀ hcheb r; omega⟩ :
    ∃ j : ℕ, r < (buildStages X₀ hX₀ hcheb j).Rend)

private lemma stageOf_eq_of_mem {X₀ : ℕ} {hX₀ : 3000 ≤ X₀}
    {hcheb : ∀ X : ℕ, X₀ ≤ X → (X : ℝ) / Real.log (X : ℝ) ≤ ((pairBlock X).card : ℝ)}
    {j r : ℕ} (hlo : (buildStages X₀ hX₀ hcheb j).Rstart ≤ r)
    (hhi : r < (buildStages X₀ hX₀ hcheb j).Rend) :
    stageOf X₀ hX₀ hcheb r = j := by
  unfold stageOf
  refine le_antisymm (Nat.find_min' _ hhi) ?_
  by_contra hlt
  push Not at hlt
  have hspec := Nat.find_spec (⟨r, by have := buildStages_Rend_ge X₀ hX₀ hcheb r; omega⟩ :
    ∃ k : ℕ, r < (buildStages X₀ hX₀ hcheb k).Rend)
  set m := Nat.find (⟨r, by have := buildStages_Rend_ge X₀ hX₀ hcheb r; omega⟩ :
    ∃ k : ℕ, r < (buildStages X₀ hX₀ hcheb k).Rend)
  cases j with
  | zero => omega
  | succ j =>
    have hm_le : m ≤ j := by omega
    have hrend_le : (buildStages X₀ hX₀ hcheb m).Rend ≤ (buildStages X₀ hX₀ hcheb j).Rend :=
      (buildStages_strictMono_Rend X₀ hX₀ hcheb).monotone hm_le
    rw [buildStages_Rstart_succ] at hlo
    omega

/-- The constructed sign sequence `η : ℕ → {-1, 1}` aligned with each stage's `t_j`. -/
private noncomputable def etaConstruct (X₀ : ℕ) (hX₀ : 3000 ≤ X₀)
    (hcheb : ∀ X : ℕ, X₀ ≤ X → (X : ℝ) / Real.log (X : ℝ) ≤ ((pairBlock X).card : ℝ)) (r : ℕ) : ℝ :=
  if 0 ≤ pairCos r (buildStages X₀ hX₀ hcheb (stageOf X₀ hX₀ hcheb r)).t then 1 else -1

private lemma abs_etaConstruct (X₀ : ℕ) (hX₀ : 3000 ≤ X₀)
    (hcheb : ∀ X : ℕ, X₀ ≤ X → (X : ℝ) / Real.log (X : ℝ) ≤ ((pairBlock X).card : ℝ)) (r : ℕ) :
    |etaConstruct X₀ hX₀ hcheb r| = 1 := by
  unfold etaConstruct
  split_ifs <;> norm_num

/-- At stage `j`, `‖F η (15/16 + i t_j)‖ ≥ exp(j) * t_j^2`. -/
private lemma norm_F_stage_ge (X₀ : ℕ) (hX₀ : 3000 ≤ X₀)
    (hcheb : ∀ X : ℕ, X₀ ≤ X → (X : ℝ) / Real.log (X : ℝ) ≤ ((pairBlock X).card : ℝ)) (j : ℕ) :
    let st := buildStages X₀ hX₀ hcheb j
    let η := etaConstruct X₀ hX₀ hcheb
    1 ≤ st.t ∧ Real.exp (j : ℝ) * st.t ^ 2 ≤ ‖F η ((15 / 16 : ℂ) + (st.t : ℂ) * Complex.I)‖ := by
  intro st η
  have hη : ∀ r, |η r| = 1 := abs_etaConstruct X₀ hX₀ hcheb
  have hX3 : (3000 : ℝ) ≤ (st.X : ℝ) := by exact_mod_cast st.hX_ge
  have ht_ge1 : 1 ≤ st.t := by nlinarith [st.ht_lo]
  refine ⟨ht_ge1, ?_⟩
  let s : ℂ := (15 / 16 : ℂ) + (st.t : ℂ) * Complex.I
  have hs_re : s.re = 15 / 16 := by dsimp [s]; simp
  have hs_pos : 0 < s.re := by rw [hs_re]; norm_num
  have hnorm_F : ‖F η s‖ = Real.exp (P η s + E η s).re := Complex.norm_exp _
  rw [hnorm_F]
  have hrhs_exp : Real.exp (j : ℝ) * st.t ^ 2 = Real.exp ((j : ℝ) + 2 * Real.log st.t) := by
    rw [Real.exp_add, mul_comm (2 : ℝ), Real.exp_mul, Real.exp_log (by linarith)]
    norm_cast
  rw [hrhs_exp]
  apply Real.exp_le_exp.mpr
  -- Split `P η s` at `st.Rend` into prefix `r < st.Rstart`, block `[st.Rstart, st.Rend)`, and tail `r ≥ st.Rend`
  obtain ⟨hp_summ_norm, hp_tail⟩ := pTerm_summable_and_tail hη hs_pos
  have hp_summ : Summable (fun r => pTerm η r s) := hp_summ_norm.of_norm
  have hsplit := Summable.sum_add_tsum_nat_add st.Rend hp_summ
  have hP_eq : P η s = (∑ r ∈ Finset.range st.Rstart, pTerm η r s) +
      (∑ r ∈ Finset.Ico st.Rstart st.Rend, pTerm η r s) +
      ∑' r : ℕ, pTerm η (r + st.Rend) s := by
    unfold P
    rw [← hsplit, Finset.sum_range_add_sum_Ico _ st.hR_lt.le]
  rw [Complex.add_re, hP_eq, Complex.add_re, Complex.add_re]
  -- 1. Prefix bound: `Re(∑_{r < Rstart}) ≥ -2 * Rstart`
  have hpref : -(2 * (st.Rstart : ℝ)) ≤ (∑ r ∈ Finset.range st.Rstart, pTerm η r s).re := by
    have hnorm_pref : ‖∑ r ∈ Finset.range st.Rstart, pTerm η r s‖ ≤ 2 * (st.Rstart : ℝ) := by
      calc ‖∑ r ∈ Finset.range st.Rstart, pTerm η r s‖
          ≤ ∑ r ∈ Finset.range st.Rstart, ‖pTerm η r s‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ Finset.range st.Rstart, (2 : ℝ) := by
            refine Finset.sum_le_sum fun r _ => ?_
            unfold pTerm
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hη r, one_mul]
            have h1 : ‖(pSeq (2 * r) : ℂ) ^ (-s)‖ ≤ 1 := by
              rw [Complex.norm_natCast_cpow_of_pos (pSeq_pos _), Complex.neg_re, hs_re]
              have hp1 : (1 : ℝ) ≤ (pSeq (2 * r) : ℝ) := by
                exact_mod_cast (by have := pSeq_ge_two (2 * r); omega : 1 ≤ pSeq (2 * r))
              calc (pSeq (2 * r) : ℝ) ^ (-(15 / 16 : ℝ))
                  ≤ (1 : ℝ) ^ (-(15 / 16 : ℝ)) :=
                    Real.rpow_le_rpow_of_nonpos (by norm_num) hp1 (by norm_num)
                _ = 1 := Real.one_rpow _
            have h2 : ‖(pSeq (2 * r + 1) : ℂ) ^ (-s)‖ ≤ 1 := by
              rw [Complex.norm_natCast_cpow_of_pos (pSeq_pos _), Complex.neg_re, hs_re]
              have hp1 : (1 : ℝ) ≤ (pSeq (2 * r + 1) : ℝ) := by
                exact_mod_cast (by have := pSeq_ge_two (2 * r + 1); omega : 1 ≤ pSeq (2 * r + 1))
              calc (pSeq (2 * r + 1) : ℝ) ^ (-(15 / 16 : ℝ))
                  ≤ (1 : ℝ) ^ (-(15 / 16 : ℝ)) :=
                    Real.rpow_le_rpow_of_nonpos (by norm_num) hp1 (by norm_num)
                _ = 1 := Real.one_rpow _
            exact (norm_sub_le _ _).trans (by linarith)
        _ = 2 * (st.Rstart : ℝ) := by simp [mul_comm]
    have hre : -‖∑ r ∈ Finset.range st.Rstart, pTerm η r s‖ ≤
        (∑ r ∈ Finset.range st.Rstart, pTerm η r s).re :=
      (abs_le.mp (Complex.abs_re_le_norm _)).1
    linarith
  -- 2. Block contribution: `Re(∑_{Rstart ≤ r < Rend}) ≥ ∑_{r ∈ pairBlock X} |pairCos r t|`
  have hblock :
      2 * (st.Rstart : ℝ) + constK + 2 * Real.log (102 * (st.X : ℝ) ^ 2) + (j : ℝ) + 2 ≤
        (∑ r ∈ Finset.Ico st.Rstart st.Rend, pTerm η r s).re := by
    rw [Complex.re_sum]
    have hterm_eq : ∀ r ∈ Finset.Ico st.Rstart st.Rend,
        (pTerm η r s).re = |pairCos r st.t| := by
      intro r hr
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hr
      rw [re_pTerm_line]
      have hst : stageOf X₀ hX₀ hcheb r = j := stageOf_eq_of_mem hlo hhi
      dsimp only [η, etaConstruct]
      rw [hst]
      change (if 0 ≤ pairCos r st.t then (1 : ℝ) else -1) * pairCos r st.t = |pairCos r st.t|
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
    rw [Finset.sum_congr rfl hterm_eq]
    have hsub_le : ∑ r ∈ pairBlock st.X, |pairCos r st.t| ≤
        ∑ r ∈ Finset.Ico st.Rstart st.Rend, |pairCos r st.t| :=
      Finset.sum_le_sum_of_subset_of_nonneg st.hsub (fun _ _ _ => abs_nonneg _)
    exact st.hactive.trans hsub_le
  -- 3. Tail bound: `Re(∑'_{r ≥ Rend}) ≥ -1`
  have htail_re : (-1 : ℝ) ≤ (∑' r : ℕ, pTerm η (r + st.Rend) s).re := by
    have hs_norm : ‖s‖ ≤ 1 + 102 * (st.X : ℝ) ^ 2 := by
      dsimp [s]
      calc ‖(15 / 16 : ℂ) + (st.t : ℂ) * Complex.I‖
          ≤ ‖(15 / 16 : ℂ)‖ + ‖(st.t : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = 15 / 16 + st.t := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (by linarith)]
            norm_num
        _ ≤ 1 + 102 * (st.X : ℝ) ^ 2 := by linarith [st.ht_hi]
    have htail_n : ‖∑' r : ℕ, pTerm η (r + st.Rend) s‖ ≤ 1 := by
      have h1 := hp_tail st.Rend
      rw [hs_re] at h1
      have h2 : (‖s‖ / (15 / 16 : ℝ)) * (pSeq (2 * st.Rend) : ℝ) ^ (-(15 / 16 : ℝ)) ≤
          ((1 + 102 * (st.X : ℝ) ^ 2) / (15 / 16 : ℝ)) * (pSeq (2 * st.Rend) : ℝ) ^ (-(15 / 16 : ℝ)) := by
        have hp_pos : (0 : ℝ) < (pSeq (2 * st.Rend) : ℝ) := by exact_mod_cast pSeq_pos _
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hs_norm (by norm_num))
          (Real.rpow_pos_of_pos hp_pos _).le
      exact h1.trans (h2.trans st.htail)
    have hre : -‖∑' r : ℕ, pTerm η (r + st.Rend) s‖ ≤
        (∑' r : ℕ, pTerm η (r + st.Rend) s).re :=
      (abs_le.mp (Complex.abs_re_le_norm _)).1
    linarith
  -- 4. `E` bound: `Re(E η s) ≥ -constK`
  have hE_re : -constK ≤ (E η s).re := by
    have h1 := norm_E_le_constK hη (by rw [hs_re]; norm_num)
    have hre : -‖E η s‖ ≤ (E η s).re := (abs_le.mp (Complex.abs_re_le_norm _)).1
    linarith
  have hlog_t : Real.log st.t ≤ Real.log (102 * (st.X : ℝ) ^ 2) :=
    Real.log_le_log (by linarith) st.ht_hi
  linarith

/-! ## Section 5: Abel Summation Upper Bound and Final Contradiction -/

/-- A convergent sequence in `ℂ` is uniformly bounded. -/
private lemma exists_bound_of_tendsto {A : ℕ → ℂ} {z : ℂ} (hA : Tendsto A atTop (𝓝 z)) :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, ‖A N‖ ≤ M := by
  have hev := Metric.tendsto_atTop.mp hA 1 one_pos
  obtain ⟨N₀, hN₀⟩ := hev
  let M : ℝ := max (‖z‖ + 1) (1 + ∑ k ∈ Finset.range N₀, ‖A k‖)
  have hMpos : 0 < M := lt_of_lt_of_le (by linarith [norm_nonneg z]) (le_max_left _ _)
  refine ⟨M, hMpos, fun N => ?_⟩
  by_cases hN : N₀ ≤ N
  · have hd : ‖A N - z‖ < 1 := by simpa [dist_eq_norm] using hN₀ N hN
    have htri : ‖A N‖ ≤ ‖z‖ + 1 := by
      calc ‖A N‖ = ‖(A N - z) + z‖ := by ring_nf
        _ ≤ ‖A N - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ ‖z‖ + 1 := by linarith
    exact htri.trans (le_max_left _ _)
  · have hmem : N ∈ Finset.range N₀ := Finset.mem_range.mpr (not_le.mp hN)
    have hle : ‖A N‖ ≤ ∑ k ∈ Finset.range N₀, ‖A k‖ :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) hmem
    have hle2 : ‖A N‖ ≤ 1 + ∑ k ∈ Finset.range N₀, ‖A k‖ := by linarith
    exact hle2.trans (le_max_right _ _)

/-- Abel summation representation of `LSeries a s` on `{s | 7/8 < s.re}` from `partialSum a (7/8)`. -/
noncomputable def abelTerm (a : ℕ → ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  partialSum a (7 / 8 : ℂ) (n + 1) *
    (((n + 1 : ℕ) : ℂ) ^ (-(s - (7 / 8 : ℂ))) - ((n + 2 : ℕ) : ℂ) ^ (-(s - (7 / 8 : ℂ))))

noncomputable def abelG (a : ℕ → ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, abelTerm a n s

private lemma norm_abelTerm_le {a : ℕ → ℝ} {M : ℝ} (hM : 0 < M)
    (hbdd : ∀ N : ℕ, ‖partialSum a (7 / 8 : ℂ) N‖ ≤ M)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {s : ℂ} (hs : σ₀ ≤ (s - (7 / 8 : ℂ)).re) (n : ℕ) :
    ‖abelTerm a n s‖ ≤
      M * (‖s - (7 / 8 : ℂ)‖ / σ₀) *
        (((n + 1 : ℕ) : ℝ) ^ (-σ₀) - ((n + 2 : ℕ) : ℝ) ^ (-σ₀)) := by
  unfold abelTerm
  rw [norm_mul]
  have hu : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  have huv : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
  have hmvt := norm_cpow_neg_sub_le hu huv hσ₀ hs
  have hdiff_nn : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (-σ₀) - ((n + 2 : ℕ) : ℝ) ^ (-σ₀) :=
    sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by positivity) huv (by linarith))
  calc ‖partialSum a (7 / 8 : ℂ) (n + 1)‖ *
        ‖((n + 1 : ℕ) : ℂ) ^ (-(s - (7 / 8 : ℂ))) - ((n + 2 : ℕ) : ℂ) ^ (-(s - (7 / 8 : ℂ)))‖
      ≤ M * ((‖s - (7 / 8 : ℂ)‖ / σ₀) *
          (((n + 1 : ℕ) : ℝ) ^ (-σ₀) - ((n + 2 : ℕ) : ℝ) ^ (-σ₀))) :=
        mul_le_mul (hbdd (n + 1)) hmvt (norm_nonneg _) hM.le
    _ = M * (‖s - (7 / 8 : ℂ)‖ / σ₀) *
          (((n + 1 : ℕ) : ℝ) ^ (-σ₀) - ((n + 2 : ℕ) : ℝ) ^ (-σ₀)) := by ring

private lemma differentiableOn_abelG {a : ℕ → ℝ} {M : ℝ} (hM : 0 < M)
    (hbdd : ∀ N : ℕ, ‖partialSum a (7 / 8 : ℂ) N‖ ≤ M) :
    DifferentiableOn ℂ (abelG a) {s : ℂ | (7 / 8 : ℝ) < s.re} := by
  intro s₀ hs₀
  have hs₀' : (7 / 8 : ℝ) < s₀.re := hs₀
  let σ₀ : ℝ := (s₀.re - 7 / 8) / 2
  have hσ₀_pos : 0 < σ₀ := by dsimp [σ₀]; linarith
  let R : ℝ := ‖s₀ - (7 / 8 : ℂ)‖ + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith [norm_nonneg (s₀ - (7 / 8 : ℂ))]
  let V : Set ℂ := {s : ℂ | (7 / 8 : ℝ) + σ₀ < s.re ∧ ‖s - (7 / 8 : ℂ)‖ < R}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
  have hs₀V : s₀ ∈ V := ⟨by dsimp [σ₀]; linarith, by dsimp [R]; linarith⟩
  let u : ℕ → ℝ := fun n =>
    M * (R / σ₀) * (((n + 1 : ℕ) : ℝ) ^ (-σ₀) - ((n + 2 : ℕ) : ℝ) ^ (-σ₀))
  let b : ℕ → ℝ := fun n => M * (R / σ₀) * ((n + 1 : ℕ) : ℝ) ^ (-σ₀)
  have hu_summ : Summable u := by
    refine (summable_of_le_telescope (a := u) (b := b) ?_ ?_ ?_).1
    · intro n
      dsimp [u]
      have hdiff : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (-σ₀) - ((n + 2 : ℕ) : ℝ) ^ (-σ₀) :=
        sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by positivity)
          (by exact_mod_cast (by omega : n + 1 ≤ n + 2)) (by linarith))
      exact mul_nonneg (by positivity) hdiff
    · intro n; dsimp [b]; positivity
    · intro n; dsimp [u, b]; ring_nf; exact le_rfl
  have hV_diff : DifferentiableOn ℂ (abelG a) V := by
    unfold abelG
    refine Complex.differentiableOn_tsum_of_summable_norm hu_summ (fun n => ?_) hV_open (fun n s hs => ?_)
    · have hshift : Differentiable ℂ (fun s : ℂ => s - (7 / 8 : ℂ)) :=
        differentiable_id.sub (differentiable_const _)
      have h1 : Differentiable ℂ (fun s : ℂ => ((n + 1 : ℕ) : ℂ) ^ (-(s - (7 / 8 : ℂ)))) :=
        (differentiable_nat_cpow_neg (n + 1) (Nat.succ_pos n)).comp hshift
      have h2 : Differentiable ℂ (fun s : ℂ => ((n + 2 : ℕ) : ℂ) ^ (-(s - (7 / 8 : ℂ)))) :=
        (differentiable_nat_cpow_neg (n + 2) (Nat.succ_pos (n + 1))).comp hshift
      exact ((differentiable_const _).mul (h1.sub h2)).differentiableOn
    · have hw_re : σ₀ ≤ (s - (7 / 8 : ℂ)).re := by
        have h78 : ((7 / 8 : ℂ)).re = 7 / 8 := by norm_num
        simp only [Complex.sub_re, h78]
        linarith [hs.1]
      have h1 := norm_abelTerm_le hM hbdd hσ₀_pos hw_re n
      have hdiff : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (-σ₀) - ((n + 2 : ℕ) : ℝ) ^ (-σ₀) :=
        sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by positivity)
          (by exact_mod_cast (by omega : n + 1 ≤ n + 2)) (by linarith))
      have hdiv : M * (‖s - (7 / 8 : ℂ)‖ / σ₀) ≤ M * (R / σ₀) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs.2.le hσ₀_pos.le) hM.le
      exact h1.trans (mul_le_mul_of_nonneg_right hdiv hdiff)
  exact (hV_diff.differentiableAt (hV_open.mem_nhds hs₀V)).differentiableWithinAt

private lemma abel_summation_finite (a : ℕ → ℝ) (s : ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range N, abelTerm a n s) +
      partialSum a (7 / 8 : ℂ) N * ((N + 1 : ℕ) : ℂ) ^ (-(s - (7 / 8 : ℂ))) =
      partialSum a s N := by
  induction N with
  | zero =>
    simp [partialSum]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hps : partialSum a (7 / 8 : ℂ) (N + 1) =
        partialSum a (7 / 8 : ℂ) N + (a (N + 1) : ℂ) / ((N + 1 : ℕ) : ℂ) ^ (7 / 8 : ℂ) := by
      unfold partialSum
      rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      ring
    have hps_s : partialSum a s (N + 1) =
        partialSum a s N + (a (N + 1) : ℂ) / ((N + 1 : ℕ) : ℂ) ^ s := by
      unfold partialSum
      rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      ring
    have hpow :
        ((a (N + 1) : ℂ) / ((N + 1 : ℕ) : ℂ) ^ (7 / 8 : ℂ)) *
          ((N + 1 : ℕ) : ℂ) ^ (-(s - (7 / 8 : ℂ))) =
        (a (N + 1) : ℂ) / ((N + 1 : ℕ) : ℂ) ^ s := by
      have hne : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
      rw [div_eq_mul_inv, ← Complex.cpow_neg, mul_assoc, ← Complex.cpow_add _ _ hne,
        show -(7 / 8 : ℂ) + -(s - (7 / 8 : ℂ)) = -s by ring, Complex.cpow_neg, div_eq_mul_inv]
    have hstep :
        (∑ n ∈ Finset.range N, abelTerm a n s) + abelTerm a N s +
          partialSum a (7 / 8 : ℂ) (N + 1) * ((N + 1 + 1 : ℕ) : ℂ) ^ (-(s - (7 / 8 : ℂ))) =
        (∑ n ∈ Finset.range N, abelTerm a n s) +
          partialSum a (7 / 8 : ℂ) (N + 1) * ((N + 1 : ℕ) : ℂ) ^ (-(s - (7 / 8 : ℂ))) := by
      unfold abelTerm
      have : ((N + 1 + 1 : ℕ) : ℂ) = ((N + 2 : ℕ) : ℂ) := by norm_cast
      rw [this]
      ring
    rw [hstep, hps, add_mul, ← add_assoc, ih, hpow, hps_s]

private lemma abelG_eq_LSeries {a : ℕ → ℝ} (ha : ∀ n, |a n| ≤ 1)
    {M : ℝ} (hM : 0 < M) (hbdd : ∀ N : ℕ, ‖partialSum a (7 / 8 : ℂ) N‖ ≤ M)
    {s : ℂ} (hs : 1 < s.re) :
    abelG a s = LSeries (fun n => (a n : ℂ)) s := by
  have hw_re : (1 / 8 : ℝ) < (s - (7 / 8 : ℂ)).re := by
    have h78 : ((7 / 8 : ℂ)).re = 7 / 8 := by norm_num
    simp only [Complex.sub_re, h78]; linarith
  have hw_pos : 0 < (s - (7 / 8 : ℂ)).re := by linarith
  -- Summability of `abelTerm`
  have habel_summ : Summable (fun n => abelTerm a n s) := by
    refine Summable.of_norm ?_
    let b : ℕ → ℝ := fun n => M * (‖s - (7 / 8 : ℂ)‖ / (1 / 8 : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))
    exact (summable_of_le_telescope (a := fun n => ‖abelTerm a n s‖) (b := b)
      (fun _ => norm_nonneg _) (fun n => by dsimp [b]; positivity) (fun n => by
        dsimp [b]
        have h := norm_abelTerm_le hM hbdd (σ₀ := 1 / 8) (by norm_num) hw_re.le n
        linarith)).1
  have h1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, abelTerm a n s) atTop (𝓝 (abelG a s)) :=
    habel_summ.hasSum.tendsto_sum_nat
  -- Boundary term tends to `0`
  have h2 : Tendsto (fun N : ℕ => partialSum a (7 / 8 : ℂ) N * ((N + 1 : ℕ) : ℂ) ^ (-(s - (7 / 8 : ℂ))))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ N : ℕ,
        ‖partialSum a (7 / 8 : ℂ) N * ((N + 1 : ℕ) : ℂ) ^ (-(s - (7 / 8 : ℂ)))‖ ≤
          M * ((N + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) := by
      intro N
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos N), Complex.neg_re]
      have hpow : ((N + 1 : ℕ) : ℝ) ^ (-(s - (7 / 8 : ℂ)).re) ≤ ((N + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N + 1)) (by linarith)
      exact mul_le_mul (hbdd N) hpow (by positivity) hM.le
    have h0 : Tendsto (fun N : ℕ => M * ((N + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
      have ht : Tendsto (fun x : ℝ => x ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      have hn : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
      simpa using (ht.comp hn).const_mul M
    exact squeeze_zero (fun _ => norm_nonneg _) hbound h0
  -- RHS `partialSum a s N → LSeries a s`
  have hL_summ : Summable (fun n : ℕ => LSeries.term (fun k => (a k : ℂ)) s n) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (Real.summable_one_div_nat_rpow.mpr hs)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LSeries.term]; positivity
    · simp only [LSeries.term, hn.ne', ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast_cpow_of_pos hn]
      exact div_le_div_of_nonneg_right (ha n) (by positivity)
  have h3 : Tendsto (fun N : ℕ => partialSum a s N) atTop (𝓝 (LSeries (fun n => (a n : ℂ)) s)) := by
    have ht := hL_summ.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine ht.congr fun N => ?_
    unfold partialSum
    change ∑ i ∈ Finset.range (N + 1), LSeries.term (fun k => (a k : ℂ)) s i = _
    rw [Finset.sum_range_succ']
    simp only [LSeries.term, ↓reduceIte, add_zero]
    have hset : Finset.Icc 1 N = (Finset.range N).image (fun k => k + 1) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨m - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [hset, Finset.sum_image (fun x _ y _ h => by omega)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  have hsum_t : Tendsto (fun N : ℕ => partialSum a s N) atTop (𝓝 (abelG a s)) := by
    have := h1.add h2
    rw [add_zero] at this
    exact this.congr fun N => abel_summation_finite a s N
  exact tendsto_nhds_unique hsum_t h3

/-- Identity theorem: `F η = abelG (aSeq η)` on the entire half-plane `{s | 7/8 < s.re}`. -/
private lemma F_eq_abelG_on_halfplane {η : ℕ → ℝ} (hη : ∀ r, |η r| = 1)
    {M : ℝ} (hM : 0 < M) (hbdd : ∀ N : ℕ, ‖partialSum (aSeq η) (7 / 8 : ℂ) N‖ ≤ M) :
    ∀ s : ℂ, (7 / 8 : ℝ) < s.re → F η s = abelG (aSeq η) s := by
  let U : Set ℂ := {s : ℂ | (7 / 8 : ℝ) < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    show (7 / 8 : ℝ) < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hx' : (7 / 8 : ℝ) < x.re := hx
    have hy' : (7 / 8 : ℝ) < y.re := hy
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · have h1 : a * (7 / 8 : ℝ) < a * x.re := mul_lt_mul_of_pos_left hx' ha_pos
      have h2 : b * (7 / 8 : ℝ) ≤ b * y.re := mul_le_mul_of_nonneg_left hy'.le hb
      linarith
  have hU_conn : IsPreconnected U := hU_conv.isPreconnected
  have hF_diff : DifferentiableOn ℂ (F η) U := by
    have hsub : U ⊆ {s : ℂ | (1 / 2 : ℝ) < s.re} := fun s hs => by
      show (1 / 2 : ℝ) < s.re
      have : (7 / 8 : ℝ) < s.re := hs
      linarith
    exact (((differentiableOn_P hη).add (differentiableOn_E hη)).cexp).mono hsub
  have hG_diff : DifferentiableOn ℂ (abelG (aSeq η)) U := differentiableOn_abelG hM hbdd
  have hF_an : AnalyticOnNhd ℂ (F η) U := hF_diff.analyticOnNhd hU_open
  have hG_an : AnalyticOnNhd ℂ (abelG (aSeq η)) U := hG_diff.analyticOnNhd hU_open
  have h2U : (2 : ℂ) ∈ U := by show (7 / 8 : ℝ) < (2 : ℂ).re; norm_num
  have hev : F η =ᶠ[𝓝 (2 : ℂ)] abelG (aSeq η) := by
    have hV_open : IsOpen {s : ℂ | (1 : ℝ) < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2V : (2 : ℂ) ∈ {s : ℂ | (1 : ℝ) < s.re} := by show (1 : ℝ) < (2 : ℂ).re; norm_num
    refine Filter.mem_of_superset (hV_open.mem_nhds h2V) fun s hs => ?_
    show F η s = abelG (aSeq η) s
    rw [F_eq_LSeries hη hs, abelG_eq_LSeries (abs_aSeq_le_one hη) hM hbdd hs]
  exact fun s hs => hF_an.eqOn_of_preconnected_of_eventuallyEq hG_an hU_conn h2U hev hs

/-- Linear vertical growth bound for `abelG` on `s = 15/16 + i t` (`t ≥ 1`). -/
private lemma norm_abelG_line_le {a : ℕ → ℝ} {M : ℝ} (hM : 0 < M)
    (hbdd : ∀ N : ℕ, ‖partialSum a (7 / 8 : ℂ) N‖ ≤ M) {t : ℝ} (ht : 1 ≤ t) :
    ‖abelG a ((15 / 16 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 32 * M * t := by
  let s : ℂ := (15 / 16 : ℂ) + (t : ℂ) * Complex.I
  have hw_re : (s - (7 / 8 : ℂ)).re = 1 / 16 := by
    dsimp [s]; norm_num
  have hw_norm : ‖s - (7 / 8 : ℂ)‖ ≤ 2 * t := by
    have hsub : s - (7 / 8 : ℂ) = (1 / 16 : ℂ) + (t : ℂ) * Complex.I := by
      dsimp [s]; ring
    rw [hsub]
    calc ‖(1 / 16 : ℂ) + (t : ℂ) * Complex.I‖
        ≤ ‖(1 / 16 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = 1 / 16 + t := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]
          norm_num
      _ ≤ 2 * t := by linarith
  let b : ℕ → ℝ := fun n => M * (‖s - (7 / 8 : ℂ)‖ / (1 / 16 : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 16 : ℝ))
  obtain ⟨hsumm, htail⟩ := summable_of_le_telescope (a := fun n => ‖abelTerm a n s‖) (b := b)
    (fun _ => norm_nonneg _) (fun n => by dsimp [b]; positivity) (fun n => by
      dsimp [b]
      have h := norm_abelTerm_le hM hbdd (σ₀ := 1 / 16) (by norm_num) (by rw [hw_re]) n
      linarith)
  have h0 : ∑' n : ℕ, ‖abelTerm a n s‖ ≤ b 0 := by simpa using htail 0
  have hb0 : b 0 = M * (16 * ‖s - (7 / 8 : ℂ)‖) := by
    dsimp [b]
    rw [show ((0 + 1 : ℕ) : ℝ) = 1 by norm_num, Real.one_rpow, mul_one]
    ring
  calc ‖abelG a s‖
      ≤ ∑' n : ℕ, ‖abelTerm a n s‖ := norm_tsum_le_tsum_norm hsumm
    _ ≤ b 0 := h0
    _ = M * (16 * ‖s - (7 / 8 : ℂ)‖) := hb0
    _ ≤ M * (16 * (2 * t)) := by nlinarith [hw_norm]
    _ = 32 * M * t := by ring

private lemma main_disproof : ¬ (type_of% @OMA.S_mo_155778.main) := by
  intro hmain
  obtain ⟨X₀, hX₀, hcheb⟩ := exists_chebyshev_pairs
  let η := etaConstruct X₀ hX₀ hcheb
  have hη : ∀ r, |η r| = 1 := abs_etaConstruct X₀ hX₀ hcheb
  have hconv := hmain (1 / 2) (by norm_num) (aSeq η) (aSeq_one η)
    (fun m n hm hn => aSeq_mul η hm hn)
    (fun n _ => abs_aSeq_le_one hη n)
    (prime_partial_sum_bound hη)
    (continues_aSeq hη)
    (7 / 8 : ℂ) (by norm_num)
  obtain ⟨z, hz⟩ := hconv
  obtain ⟨M, hM, hbdd⟩ := exists_bound_of_tendsto hz
  let j : ℕ := Nat.ceil (32 * M) + 1
  obtain ⟨ht1, hF_ge⟩ := norm_F_stage_ge X₀ hX₀ hcheb j
  set st := buildStages X₀ hX₀ hcheb j
  have hFG : F η ((15 / 16 : ℂ) + (st.t : ℂ) * Complex.I) =
      abelG (aSeq η) ((15 / 16 : ℂ) + (st.t : ℂ) * Complex.I) :=
    F_eq_abelG_on_halfplane hη hM hbdd _ (by norm_num)
  have hG_le := norm_abelG_line_le hM hbdd ht1
  rw [← hFG] at hG_le
  have hcomb : Real.exp (j : ℝ) * st.t ^ 2 ≤ 32 * M * st.t := hF_ge.trans hG_le
  have hexp_le : Real.exp (j : ℝ) ≤ 32 * M := by
    have h1 : Real.exp (j : ℝ) * st.t ≤ 32 * M := by nlinarith [Real.exp_pos (j : ℝ)]
    nlinarith [Real.exp_pos (j : ℝ)]
  have hj_gt : 32 * M < (j : ℝ) := by
    dsimp [j]
    have := Nat.le_ceil (32 * M)
    push_cast
    linarith
  linarith [Real.add_one_le_exp (j : ℝ)]

end Mo155778Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155778.main) :=
  Mo155778Proof.main_disproof
