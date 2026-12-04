import OMAReductions.R_oeis_a005528_R2
import Mathlib

/-!
# The quadratic LCM upper bound

For the leading upper bound in Cilleruelo's quadratic LCM theorem (arXiv:1001.3438),
two roots modulo each prime congruent to 1 modulo 4 give repeated factors in the product.
A polynomial minorant extracts the needed logarithmic prime sum from the simple pole of
the residue-class Dirichlet series.
-/

open Filter Finset Real
open scoped BigOperators Topology

namespace OMA.QuadraticLcm

private def quadratic (k : ℕ) : ℕ := k ^ 2 + 1

private def splitPrimes (N : ℕ) : Finset ℕ :=
  (Nat.primesLE N).filter (fun p => p % 4 = 1)

private noncomputable def primeSum (N : ℕ) : ℝ :=
  ∑ p ∈ splitPrimes N, Real.log p / (p : ℝ)

/-- Each full block of length `p` contains both roots of the quadratic. -/
private lemma two_roots_per_block {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (N : ℕ) :
    2 * (N / p) ≤ ((Ioc 0 N).filter (fun k => p ∣ quadratic k)).card := by
  let : Fact p.Prime := ⟨hp⟩
  have hp0 : 0 < p := hp.pos
  obtain ⟨z, hz⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).2 (by omega)
  have hzsq : z ^ 2 = -1 := by rw [pow_two, ← hz]
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hzsq
  let r : Bool → ℕ := fun b => if b then p - z.val else z.val
  have hval0 : 0 < z.val := ZMod.val_pos.mpr hz0
  have hvalp : z.val < p := z.val_lt
  have hpos (b : Bool) : 0 < r b := by cases b <;> dsimp [r] <;> omega
  have hlt (b : Bool) : r b < p := by cases b <;> dsimp [r] <;> omega
  have hinj : Function.Injective r := by
    intro a b h
    cases a <;> cases b
    · rfl
    · change z.val = p - z.val at h
      omega
    · change p - z.val = z.val at h
      omega
    · rfl
  have hroot (b : Bool) : ((r b : ℕ) : ZMod p) ^ 2 = -1 := by
    cases b
    · simpa [r, ZMod.natCast_zmod_val] using hzsq
    · simp [r, Nat.cast_sub hvalp.le, hzsq]
  let S := (Ioc 0 N).filter (fun k => p ∣ quadratic k)
  let f : Fin (N / p) × Bool → S := fun (q, b) => ⟨r b + p * q.val, by
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨by have := hpos b; omega, ?_⟩, ?_⟩
    · calc
        r b + p * q.val ≤ p * (q.val + 1) := by
          rw [Nat.mul_add, Nat.mul_one, add_comm (p * q.val) p]
          exact Nat.add_le_add_right (hlt b).le _
        _ ≤ p * (N / p) := Nat.mul_le_mul_left _ q.isLt
        _ ≤ N := Nat.mul_div_le N p
    · rw [← ZMod.natCast_eq_zero_iff, quadratic, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
        Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, hroot, neg_add_cancel]⟩
  have hf : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have e : r b + p * a.val = r d + p * c.val := congrArg Subtype.val h
    have em := congrArg (· % p) e
    have ed := congrArg (· / p) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hlt _)] at em
    simp only [Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt (hlt _), zero_add] at ed
    exact Prod.ext (Fin.ext ed) (hinj em)
  simpa [S, Nat.mul_comm] using Fintype.card_le_of_injective f hf

private lemma sum_factorization_le_log (n : ℕ) (s : Finset ℕ) :
    ∑ p ∈ s, (n.factorization p : ℝ) * Real.log p ≤ Real.log n := by
  classical
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  calc
    _ = ∑ p ∈ s.filter (fun p => p ∈ n.factorization.support),
        (n.factorization p : ℝ) * Real.log p := by
      rw [sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases hp : p ∈ n.factorization.support
      · simp only [if_pos hp]
      · simp only [if_neg hp, Finsupp.notMem_support_iff.mp hp, Nat.cast_zero, zero_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun _ hp => (mem_filter.mp hp).2) (fun p _ _ => by
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))

private lemma lcm_bound :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      Real.log ((Ioc 0 N).lcm quadratic : ℕ) + 2 * (N : ℝ) * primeSum N ≤
        2 * ((N : ℝ) * Real.log N) + C * N := by
  refine ⟨Real.log 2 + 2 * Real.log 4 + 3 * (Real.log 4 + 1), ?_⟩
  have hcheb := tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  filter_upwards [hcheb, eventually_ge_atTop (2 : ℕ)] with N hcheb hN
  rw [Nat.floor_natCast] at hcheb
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let S := Ioc 0 N
  let Q := S.prod quadratic
  let L := S.lcm quadratic
  let M := Q / L
  let P := splitPrimes N
  have hq (k : ℕ) : quadratic k ≠ 0 := by simp [quadratic]
  have hQ : Q ≠ 0 := prod_ne_zero_iff.mpr (fun k _ => hq k)
  have hL : L ≠ 0 := lcm_ne_zero_iff.mpr (fun k _ => hq k)
  have hLM : L * M = Q := Nat.mul_div_cancel' (S.lcm_dvd_prod quadratic)
  have hM : M ≠ 0 := by
    intro hm
    exact hQ (by rw [← hLM, hm, mul_zero])
  have hlogQ : Real.log Q = Real.log L + Real.log M := by
    rw [← hLM, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hL) (Nat.cast_ne_zero.mpr hM)]
  have hquad_le {k : ℕ} (hk : k ∈ S) : quadratic k ≤ quadratic N := by
    have := (mem_Ioc.mp hk).2
    unfold quadratic
    gcongr
  have hquad_log : Real.log (quadratic N) ≤ 2 * Real.log N + Real.log 2 := by
    have h : (quadratic N : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by
      simp only [quadratic, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      nlinarith
    calc
      _ ≤ Real.log (2 * (N : ℝ) ^ 2) := Real.log_le_log (by positivity [hq N]) h
      _ = _ := by
        rw [Real.log_mul two_ne_zero (pow_ne_zero _ hNr.ne'), Real.log_pow]
        push_cast
        ring
  have hquad_log' : Real.log (quadratic N) ≤ 3 * Real.log N := by
    have hlog2 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    linarith
  have hprod_bound : Real.log Q ≤ (N : ℝ) * (2 * Real.log N + Real.log 2) := by
    dsimp only [Q]
    rw [Nat.cast_prod, Real.log_prod (fun k _ => Nat.cast_ne_zero.mpr (hq k))]
    calc
      _ ≤ ∑ _k ∈ S, (2 * Real.log N + Real.log 2) := sum_le_sum fun k hk =>
        (Real.log_le_log (by positivity [hq k]) (by exact_mod_cast hquad_le hk)).trans hquad_log
      _ = _ := by simp only [S, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  have hprime (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≤ N ∧ p % 4 = 1 := by
    simp only [P, splitPrimes, mem_filter, Nat.mem_primesLE] at hp
    tauto
  have hterm (p : ℕ) (hp : p ∈ P) :
      2 * (N : ℝ) * (Real.log p / (p : ℝ)) ≤
        (M.factorization p : ℝ) * Real.log p + (2 * Real.log p + Real.log (quadratic N)) := by
    obtain ⟨hpp, _, hp4⟩ := hprime p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlogp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have hfac : Q.factorization p = L.factorization p + M.factorization p := by
      rw [← hLM, Nat.factorization_mul hL hM, Finsupp.add_apply]
    have hprod : 2 * (N / p) ≤ Q.factorization p := by
      refine (two_roots_per_block hpp hp4 N).trans ?_
      rw [Nat.factorization_prod_apply (fun k _ => hq k)]
      calc
        _ = ∑ _k ∈ S.filter (fun k => p ∣ quadratic k), (1 : ℕ) := by simp [S]
        _ ≤ ∑ k ∈ S.filter (fun k => p ∣ quadratic k), (quadratic k).factorization p := by
          apply sum_le_sum
          intro k hk
          exact (hpp.pow_dvd_iff_le_factorization (hq k)).mp (by simpa using (mem_filter.mp hk).2)
        _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
    have hmax : (L.factorization p : ℝ) * Real.log p ≤ Real.log (quadratic N) := by
      rw [show L.factorization p = S.sup (fun k => (quadratic k).factorization p) from
        factorization_lcm (fun k _ => hq k) p]
      obtain ⟨k, hk, he⟩ := sup_mem_of_nonempty (f := fun k => (quadratic k).factorization p)
        (show S.Nonempty from ⟨1, mem_Ioc.mpr (by omega)⟩)
      rw [← he, ← Real.log_pow, ← Nat.cast_pow]
      have hd : p ^ (quadratic k).factorization p ∣ quadratic k :=
        (hpp.pow_dvd_iff_le_factorization (hq k)).mpr le_rfl
      exact Real.log_le_log (by exact_mod_cast pow_pos hpp.pos _) (by
        exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero (hq k)) hd).trans (hquad_le hk))
    have hdiv : (N : ℝ) / p ≤ ((N / p : ℕ) : ℝ) + 1 := by
      apply (div_le_iff₀ hp0).mpr
      rw [mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ N hpp.pos).le
    have hprod' : 2 * ((N / p : ℕ) : ℝ) ≤
        (L.factorization p : ℝ) + (M.factorization p : ℝ) := by
      rw [← Nat.cast_add, ← hfac]
      exact_mod_cast hprod
    calc
      _ = (2 * ((N : ℝ) / p)) * Real.log p := by ring
      _ ≤ (2 * (((N / p : ℕ) : ℝ) + 1)) * Real.log p := by gcongr
      _ ≤ ((L.factorization p : ℝ) + (M.factorization p : ℝ) + 2) * Real.log p :=
        mul_le_mul_of_nonneg_right (by linarith) hlogp
      _ ≤ _ := by nlinarith only [hmax]
  have hsum := sum_le_sum (s := P) (fun p hp => hterm p hp)
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hsum
  -- The theta estimate is used in this form in
  -- proofs/Erdos1141.erdos_1141.variants.mertens_third.lean.
  have hLogP : ∑ p ∈ P, Real.log p ≤ Real.log 4 * (N : ℝ) := by
    have h := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)
    rw [Chebyshev.theta_eq_sum_primesLE_log] at h
    have hsub : P ⊆ Nat.primesLE N := filter_subset _ _
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => Real.log_natCast_nonneg p)).trans h
  have hcard : (P.card : ℝ) * Real.log (quadratic N) ≤
      3 * ((Real.log 4 + 1) * (N : ℝ)) := by
    have hpc : P.card ≤ Nat.primeCounting N :=
      (card_le_card (filter_subset _ _)).trans (Nat.primesLE_card_eq_primeCounting N).le
    have hpcr : (P.card : ℝ) ≤ Nat.primeCounting N := by exact_mod_cast hpc
    calc
      _ ≤ (P.card : ℝ) * (3 * Real.log N) := mul_le_mul_of_nonneg_left hquad_log' (by positivity)
      _ = 3 * ((P.card : ℝ) * Real.log N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hpcr hlogN.le).trans ((le_div_iff₀ hlogN).mp hcheb))
        (by norm_num)
  change Real.log L + 2 * (N : ℝ) * (∑ p ∈ P, Real.log p / (p : ℝ)) ≤ _
  nlinarith only [hsum, sum_factorization_le_log M P, hlogQ, hprod_bound, hLogP, hcard]

open ArithmeticFunction.vonMangoldt

private noncomputable abbrev residue : ℕ → ℝ := residueClass (1 : ZMod 4)

private noncomputable abbrev seriesError (s : ℝ) : ℝ :=
  (LFunctionResidueClassAux (1 : ZMod 4) (s : ℂ)).re

private lemma residueSeries_eq {s : ℝ} (hs : 1 < s) :
    (∑' n : ℕ, residue n / (n : ℝ) ^ s) = seriesError s + (1 / 2) / (s - 1) := by
  have htot : Nat.totient 4 = 2 := by decide
  have hu : IsUnit (1 : ZMod 4) := isUnit_one
  calc
    _ = seriesError s + (Nat.totient 4 : ℝ)⁻¹ / (s - 1) := by
      apply Complex.ofReal_injective
      simp only [seriesError, Complex.ofReal_tsum, Complex.ofReal_div,
        Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, Complex.ofReal_add,
        Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one]
      rw [← LFunctionResidueClassAux_real hu hs, eqOn_LFunctionResidueClassAux hu
        (show (1 : ℝ) < (s : ℂ).re by simpa only [Complex.ofReal_re] using hs), sub_add_cancel]
      unfold LSeries
      apply tsum_congr
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [residue, LSeries.term_zero]
      · rw [LSeries.term_of_ne_zero hn]
    _ = _ := by norm_num [htot, one_div]

private lemma residueSeries_summable {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => residue n / (n : ℝ) ^ s) := by
  apply LSeries.summable_real_of_abscissaOfAbsConv_lt
  exact (abscissaOfAbsConv_residueClass_le_one (1 : ZMod 4)).trans_lt (by exact_mod_cast hs)

private lemma residueMoment (j : ℕ) :
    Tendsto (fun u : ℝ => (∑' n : ℕ, residue n / (n : ℝ) ^ (1 + ((j : ℝ) + 1) / u)) / u)
      atTop (𝓝 ((1 / 2) / ((j : ℝ) + 1))) := by
  let k := (j : ℝ) + 1
  have hk : 0 < k := by dsimp [k]; positivity
  have hx : Tendsto (fun u : ℝ => 1 + k / u) atTop (𝓝[Set.Ici (1 : ℝ)] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [add_zero, id_eq] using
        tendsto_const_nhds.add ((tendsto_id (x := atTop)).const_div_atTop k)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact le_add_of_nonneg_right (div_nonneg hk.le hu.le)
  have hcont : ContinuousOn seriesError (Set.Ici 1) := by
    apply Complex.continuous_re.comp_continuousOn
    apply (continuousOn_LFunctionResidueClassAux (1 : ZMod 4)).comp
        Complex.continuous_ofReal.continuousOn
    intro x hx
    simpa only [Set.mem_ofPred_eq, Complex.ofReal_re, Set.mem_Ici] using hx
  have hE := ((hcont 1 (Set.mem_Ici.mpr le_rfl)).tendsto.comp hx).div_atTop
    (tendsto_id (x := atTop))
  have ht := hE.add (tendsto_const_nhds (x := (1 / 2) / k))
  simp only [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  change seriesError (1 + k / u) / u + (1 / 2) / k = _
  rw [residueSeries_eq (lt_add_of_pos_right _ (div_pos hk hu))]
  change _ = (seriesError (1 + k / u) + (1 / 2) / ((1 + k / u) - 1)) / u
  rw [add_sub_cancel_left, add_div (seriesError (1 + k / u)) ((1 / 2) / (k / u)) u,
    div_div (1 / 2 : ℝ) (k / u) u, div_mul_cancel₀ _ hu.ne']

private noncomputable def polynomialWeight (P : Polynomial ℝ) (u : ℝ) (n : ℕ) : ℝ :=
  let x := (n : ℝ) ^ (-(1 : ℝ) / u)
  (residue n / (n : ℝ)) * (x * P.eval x)

private lemma polynomialWeight_eq (P : Polynomial ℝ) (u : ℝ) (n : ℕ) :
    polynomialWeight P u n =
      ∑ j ∈ P.support, P.coeff j * (residue n / (n : ℝ) ^ (1 + ((j : ℝ) + 1) / u)) := by
  by_cases hn : n = 0
  · subst n
    simp [polynomialWeight, residueClass_apply_zero]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  simp only [polynomialWeight, Polynomial.eval_eq_sum, Polynomial.sum_def, mul_sum]
  apply sum_congr rfl
  intro j _
  have he : 1 + ((j : ℝ) + 1) / u = (1 + 1 / u) + (1 / u) * (j : ℝ) := by ring
  rw [he, Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_one,
    Real.rpow_mul hn0.le, Real.rpow_natCast, neg_div, Real.rpow_neg hn0.le, inv_pow]
  field_simp

private lemma residueSeries_shift_summable {u : ℝ} (hu : 0 < u) (j : ℕ) :
    Summable (fun n : ℕ => residue n / (n : ℝ) ^ (1 + ((j : ℝ) + 1) / u)) :=
  residueSeries_summable (lt_add_of_pos_right _ (div_pos (by positivity) hu))

private lemma polynomialWeight_summable (P : Polynomial ℝ) {u : ℝ} (hu : 0 < u) :
    Summable (polynomialWeight P u) := by
  refine (summable_sum (s := P.support)
    (fun j _ => (residueSeries_shift_summable hu j).mul_left (P.coeff j))).congr ?_
  exact fun n => (polynomialWeight_eq P u n).symm

private lemma polynomialIntegral_eq (P : Polynomial ℝ) :
    (∫ x in (0 : ℝ)..1, P.eval x) = ∑ j ∈ P.support, P.coeff j / ((j : ℝ) + 1) := by
  simp_rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp [div_eq_mul_inv]
  · intro j _
    exact (continuous_const.mul (continuous_id.pow j)).intervalIntegrable _ _

private lemma polynomialMoment (P : Polynomial ℝ) :
    Tendsto (fun u : ℝ => (∑' n, polynomialWeight P u n) / u)
      atTop (𝓝 ((1 / 2) * (∫ x in (0 : ℝ)..1, P.eval x))) := by
  have he : (1 / 2) * (∫ x in (0 : ℝ)..1, P.eval x) =
      ∑ j ∈ P.support, P.coeff j * ((1 / 2) / ((j : ℝ) + 1)) := by
    rw [polynomialIntegral_eq, mul_sum]
    exact sum_congr rfl (fun j _ => by ring)
  rw [he]
  refine (tendsto_finsetSum P.support (fun j _ => (residueMoment j).const_mul (P.coeff j))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  symm
  simp_rw [polynomialWeight_eq]
  rw [Summable.tsum_finsetSum (fun j _ => (residueSeries_shift_summable hu j).mul_left (P.coeff j)),
    sum_div]
  apply sum_congr rfl
  intro j _
  rw [tsum_mul_left]
  ring

/-- A polynomial minorant of the cutoff after multiplication by the variable. -/
private lemma cutoff_minorant {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ P : Polynomial ℝ,
      (∀ x ∈ Set.Icc (0 : ℝ) 1, x * P.eval x ≤ 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, x ≤ Real.exp (-1) → P.eval x ≤ 0) ∧
      1 - 3 * ε ≤ ∫ x in (0 : ℝ)..1, P.eval x := by
  let a := Real.exp (-1)
  let b := Real.exp (-1 + ε)
  have ha0 : 0 < a := Real.exp_pos _
  have hab : a < b := Real.exp_lt_exp.mpr (by linarith)
  have hb1 : b ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let f (x : ℝ) := min 1 (max 0 ((x - a) / (b - a))) / max a x
  have hfc : Continuous f := by
    have hn (x : ℝ) : max a x ≠ 0 := (ha0.trans_le (le_max_left _ _)).ne'
    exact (continuous_const.min (continuous_const.max
      ((continuous_id.sub continuous_const).div_const _))).div
        (continuous_const.max continuous_id) hn
  have hf0 (x : ℝ) : 0 ≤ f x :=
    div_nonneg (le_min zero_le_one (le_max_left _ _)) (ha0.le.trans (le_max_left _ _))
  have hfa {x : ℝ} (hx : x ≤ a) : f x = 0 := by
    dsimp only [f]
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hab.le)),
      min_eq_right zero_le_one, zero_div]
  have hfb {x : ℝ} (hx : b ≤ x) : f x = x⁻¹ := by
    have h : 1 ≤ (x - a) / (b - a) := (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
    dsimp only [f]
    rw [min_eq_left (h.trans (le_max_right _ _)), max_eq_right (hab.le.trans hx), one_div]
  have hxf (x : ℝ) : x * f x ≤ 1 := by
    by_cases hxa : x ≤ a
    · rw [hfa hxa, mul_zero]
      exact zero_le_one
    · have hax := le_of_not_ge hxa
      dsimp only [f]
      rw [max_eq_right hax, ← mul_div_assoc, mul_div_cancel_left₀ _ (ha0.trans_le hax).ne']
      exact min_le_left _ _
  have hI : 1 - ε ≤ ∫ x in (0 : ℝ)..1, f x := by
    have hEq : Set.EqOn f (fun x => x⁻¹) (Set.uIcc b 1) := by
      rw [Set.uIcc_of_le hb1]
      exact fun _ hx => hfb hx.1
    have hInt : (∫ x in b..1, f x) = 1 - ε := by
      rw [intervalIntegral.integral_congr hEq, integral_inv, one_div, Real.log_inv, Real.log_exp]
      · ring
      · rw [Set.uIcc_of_le hb1]
        exact fun h => (ha0.trans_le hab.le).not_ge h.1
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hfc.intervalIntegrable 0 b) (hfc.intervalIntegrable b 1), hInt]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg (ha0.le.trans hab.le) (fun x _ => hf0 x))
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn 0 1 f hfc.continuousOn ε hε
  let P := Q - Polynomial.C ε
  have hP (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      f x - 2 * ε ≤ P.eval x ∧ P.eval x ≤ f x := by
    have hh := abs_lt.mp (hQ x hx)
    simp only [P, Polynomial.eval_sub, Polynomial.eval_C]
    constructor <;> linarith
  refine ⟨P, fun x hx => (mul_le_mul_of_nonneg_left (hP x hx).2 hx.1).trans (hxf x),
    fun x hx hxa => (hP x hx).2.trans_eq (hfa hxa), ?_⟩
  have hle : (∫ x in (0 : ℝ)..1, f x - 2 * ε) ≤ ∫ x in (0 : ℝ)..1, P.eval x :=
    intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    ((hfc.sub continuous_const).intervalIntegrable 0 1) (P.continuous.intervalIntegrable 0 1)
    (fun x hx => (hP x hx).1)
  rw [intervalIntegral.integral_sub (hfc.intervalIntegrable 0 1) intervalIntegrable_const,
    intervalIntegral.integral_const] at hle
  simp only [sub_zero, one_smul] at hle
  linarith

private lemma polynomialSeries_le_partial (P : Polynomial ℝ)
    (hP : ∀ x ∈ Set.Icc (0 : ℝ) 1, x * P.eval x ≤ 1)
    (hPneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ≤ Real.exp (-1) → P.eval x ≤ 0)
    {N : ℕ} (hN : 1 < N) :
    (∑' n, polynomialWeight P (Real.log N) n) ≤ ∑ n ∈ Ioc 0 N, residue n / (n : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast zero_lt_one.trans hN
  have hu : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  rw [sum_eq_tsum_indicator]
  refine (polynomialWeight_summable P hu).tsum_le_tsum (fun n => ?_)
    (summable_subtype_iff_indicator.mp Summable.of_finite)
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [polynomialWeight, Set.indicator_apply]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let x := (n : ℝ) ^ (-(1 : ℝ) / Real.log N)
  have hx0 : 0 ≤ x := Real.rpow_nonneg hn0.le _
  have hx1 : x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hu.le)
  have hw : 0 ≤ residue n / (n : ℝ) :=
    div_nonneg (residueClass_nonneg _ n) hn0.le
  by_cases h : n ∈ Ioc 0 N
  · rw [Set.indicator_of_mem (show n ∈ (↑(Ioc 0 N) : Set ℕ) from h), ← mul_one (residue n / (n : ℝ))]
    exact mul_le_mul_of_nonneg_left (hP x ⟨hx0, hx1⟩) hw
  · have hNn : N ≤ n := by
      simp only [mem_Ioc, hn, true_and, not_le] at h
      exact h.le
    have hxa : x ≤ Real.exp (-1) := by
      dsimp only [x]
      rw [Real.rpow_def_of_pos hn0]
      apply Real.exp_le_exp.mpr
      rw [show Real.log n * (-(1 : ℝ) / Real.log N) = -(Real.log n / Real.log N) by ring,
        neg_le_neg_iff, le_div_iff₀ hu, one_mul]
      exact Real.log_le_log hNr (by exact_mod_cast hNn)
    rw [Set.indicator_of_notMem (show n ∉ (↑(Ioc 0 N) : Set ℕ) from h)]
    exact mul_nonpos_of_nonneg_of_nonpos hw
      (mul_nonpos_of_nonneg_of_nonpos hx0 (hPneg x ⟨hx0, hx1⟩ hxa))

private lemma residue_sum_le_primeSum_add :
    ∃ C : ℝ, ∀ N : ℕ, (∑ n ∈ Ioc 0 N, residue n / (n : ℝ)) ≤ primeSum N + C := by
  classical
  let e (n : ℕ) := (if n.Prime then 0 else residue n) / (n : ℝ)
  have he : Summable e := summable_residueClass_non_primes_div (1 : ZMod 4)
  refine ⟨∑' n, e n, fun N => ?_⟩
  have hfilter :
      ((Ioc 0 N).filter (fun n : ℕ => n.Prime ∧ (n : ZMod 4) = 1)) = splitPrimes N := by
    ext p
    have hmod : (p : ZMod 4) = 1 ↔ p % 4 = 1 := by
      simpa only [Nat.cast_one, Nat.one_mod 2] using ZMod.natCast_eq_natCast_iff' p 1 4
    simp only [splitPrimes, mem_filter, Nat.mem_primesLE, mem_Ioc, hmod]
    have hpos : p.Prime → 0 < p := Nat.Prime.pos
    tauto
  have hsum : (∑ n ∈ Ioc 0 N, (if n.Prime then residue n else 0) / (n : ℝ)) = primeSum N := by
    unfold primeSum
    rw [← hfilter, sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases hp : p.Prime <;> by_cases hm : (p : ZMod 4) = 1 <;>
      simp [hp, hm, residue, residueClass, ArithmeticFunction.vonMangoldt_apply_prime]
  calc
    _ = (∑ n ∈ Ioc 0 N, (if n.Prime then residue n else 0) / (n : ℝ)) +
          ∑ n ∈ Ioc 0 N, e n := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro n _
      by_cases hn : n.Prime <;> simp [e, hn]
    _ ≤ _ := by
      rw [hsum]
      gcongr
      exact he.sum_le_tsum _ (fun n _ => by
        unfold e
        exact div_nonneg (by split_ifs; exacts [le_rfl, residueClass_nonneg _ _]) (Nat.cast_nonneg _))

private lemma primeSum_lower {c : ℝ} (hc : c < 1 / 2) :
    ∀ᶠ N : ℕ in atTop, c * Real.log N ≤ primeSum N := by
  let ε := min ((1 / 2 - c) / 4) (1 / 2)
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨P, hP, hPneg, hI⟩ := cutoff_minorant hε hε1
  have hPval : c + ε < (1 / 2) * (∫ x in (0 : ℝ)..1, P.eval x) := by
    have h : ε ≤ (1 / 2 - c) / 4 := min_le_left _ _
    linarith
  obtain ⟨C, hC⟩ := residue_sum_le_primeSum_add
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [((polynomialMoment P).comp hlog).eventually_const_lt hPval,
    hlog.eventually_ge_atTop (C / ε), eventually_ge_atTop (2 : ℕ)] with N hm hsmall hN
  have hN1 : 1 < N := by omega
  have hlogPos : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN1)
  have hU := (polynomialSeries_le_partial P hP hPneg hN1).trans (hC N)
  have hL := (lt_div_iff₀ hlogPos).mp (show c + ε < (∑' n, polynomialWeight P (Real.log N) n) /
    Real.log N from hm)
  have hsmall' := (div_le_iff₀ hε).mp hsmall
  linarith only [hU, hL, hsmall']

private theorem upper :
    ∀ b : ℝ, 1 < b → ∀ᶠ N : ℕ in atTop,
      Real.log ((Ioc 0 N).lcm (fun k => k ^ 2 + 1) : ℕ) ≤ b * ((N : ℝ) * Real.log N) := by
  intro b hb
  obtain ⟨C, hC⟩ := lcm_bound
  let c := 1 / 2 - (b - 1) / 4
  have hc : c < 1 / 2 := by dsimp [c]; linarith
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hC, primeSum_lower hc, hlog.eventually_ge_atTop (C / ((b - 1) / 2))]
    with N hbnd hsum hlarge
  have hlarge' := (div_le_iff₀ (show 0 < (b - 1) / 2 by linarith)).mp hlarge
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * (N : ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_right hlarge' hn
  dsimp [c] at h1
  change Real.log ((Ioc 0 N).lcm quadratic : ℕ) ≤ _
  nlinarith only [hbnd, h1, h2]

end OMA.QuadraticLcm

theorem OMA.solution : OMA.R_oeis_a005528_R2.H1 := by
  unfold OMA.R_oeis_a005528_R2.H1
  have h (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  simpa only [h] using OMA.QuadraticLcm.upper
