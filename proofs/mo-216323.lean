import OMAStatements.S_mo_216323
import Mathlib

namespace OMA.S_mo_216323.Proof

open Complex Filter Topology

private noncomputable def estFactor (N : ℕ) (z s : ℂ) (p : Nat.Primes) : ℂ :=
  (1 + z * (p : ℂ) ^ (-s)) *
    ∏ m ∈ Finset.Icc 1 N,
      Complex.exp (estCoeff z m * Complex.log (1 - (p : ℂ) ^ (-(m : ℂ) * s)))

private noncomputable def logEstFactor (N : ℕ) (z s : ℂ) (p : Nat.Primes) : ℂ :=
  Complex.log (1 + z * (p : ℂ) ^ (-s)) +
    ∑ m ∈ Finset.Icc 1 N, estCoeff z m * Complex.log (1 - (p : ℂ) ^ (-(m : ℂ) * s))

private lemma sum_mul_estCoeff (z : ℂ) {r : ℕ} (hr : 0 < r) :
    ∑ m ∈ r.divisors, (m : ℂ) * estCoeff z m = (-1 : ℂ) ^ (r + 1) * z ^ r := by
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun m => (m : ℂ) * estCoeff z m)
    (g := fun n => (-1 : ℂ) ^ (n + 1) * z ^ n)).mpr
  refine hinv (fun n hn => ?_) r hr
  rw [Nat.sum_divisorsAntidiagonal (f := fun d q =>
    (ArithmeticFunction.moebius d : ℂ) * ((-1 : ℂ) ^ (q + 1) * z ^ q))]
  simp only [estCoeff]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
  refine Finset.sum_congr rfl fun d _ => by ring

private lemma norm_prime_cpow_neg (p : Nat.Primes) (s : ℂ) :
    ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
  have hp : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.2.pos
  rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hp, neg_re]

private lemma norm_prime_cpow_neg_mul (p : Nat.Primes) (m : ℕ) (s : ℂ) :
    ‖(p : ℂ) ^ (-(m : ℂ) * s)‖ = (p : ℝ) ^ (-((m : ℝ) * s.re)) := by
  have hp : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.2.pos
  rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hp]
  congr 1
  simp [mul_re]

private lemma mem_slitPlane_one_add {w : ℂ} (hw : ‖w‖ < 1) : 1 + w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : -‖w‖ ≤ w.re := neg_le_of_abs_le (Complex.abs_re_le_norm w)
  simp only [add_re, one_re]
  linarith

private lemma mem_slitPlane_one_sub {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ∈ Complex.slitPlane := by
  rw [sub_eq_add_neg]
  exact mem_slitPlane_one_add (by simpa using hw)

private lemma log_estFactor_bound {N : ℕ} (hN : 1 ≤ N) (z w : ℂ)
    (hw : max 1 ‖z‖ * ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z * w) +
        ∑ m ∈ Finset.Icc 1 N, estCoeff z m * Complex.log (1 - w ^ m)‖ ≤
      2 * (1 + ∑ m ∈ Finset.Icc 1 N, (m : ℝ) * ‖estCoeff z m‖) * (max 1 ‖z‖ * ‖w‖) ^ (N + 1) := by
  set M : ℝ := max 1 ‖z‖
  set C : ℝ := 1 + ∑ m ∈ Finset.Icc 1 N, (m : ℝ) * ‖estCoeff z m‖
  have hM1 : 1 ≤ M := le_max_left 1 ‖z‖
  have hMz : ‖z‖ ≤ M := le_max_right 1 ‖z‖
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hw_le : ‖w‖ ≤ 1 / 2 := by
    have : 1 * ‖w‖ ≤ M * ‖w‖ := mul_le_mul_of_nonneg_right hM1 (norm_nonneg w)
    linarith
  have hw_lt : ‖w‖ < 1 := by linarith
  have hzw_lt : ‖-z * w‖ < 1 := by
    rw [norm_mul, norm_neg]
    have : ‖z‖ * ‖w‖ ≤ M * ‖w‖ := mul_le_mul_of_nonneg_right hMz (norm_nonneg w)
    linarith
  have hlog1 : HasSum (fun r : ℕ => (-1 : ℂ) ^ (r + 1) * z ^ r * w ^ r / (r : ℂ))
      (Complex.log (1 + z * w)) := by
    have h0 := (Complex.hasSum_taylorSeries_neg_log hzw_lt).neg
    have h1 : 1 - (-z * w) = 1 + z * w := by ring
    rw [h1, neg_neg] at h0
    refine h0.congr_fun fun r => ?_
    rw [show (-z * w) = (-1 : ℂ) * z * w by ring, mul_pow, mul_pow, pow_succ, mul_neg_one]
    ring
  have hlog_m : ∀ m ∈ Finset.Icc 1 N,
      HasSum (fun r : ℕ => if m ∣ r then -((m : ℂ) * estCoeff z m) * w ^ r / (r : ℂ) else 0)
        (estCoeff z m * Complex.log (1 - w ^ m)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hwm_lt : ‖w ^ m‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg w) hw_lt (by omega)
    have h0 := ((Complex.hasSum_taylorSeries_neg_log hwm_lt).neg).mul_left (estCoeff z m)
    rw [neg_neg] at h0
    have hinj : Function.Injective (fun k : ℕ => m * k) := mul_right_injective₀ (by omega)
    rw [← hinj.hasSum_iff (f := fun r : ℕ =>
      if m ∣ r then -((m : ℂ) * estCoeff z m) * w ^ r / (r : ℂ) else 0)]
    · refine h0.congr_fun fun k => ?_
      simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte]
      rcases k with _ | k
      · simp [mul_zero, div_zero]
      · have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.cast_mul, pow_mul]
        field_simp [hm0]
    · intro r hr
      have hndvd : ¬ m ∣ r := by
        intro ⟨k, hk⟩
        exact hr ⟨k, hk.symm⟩
      simp [hndvd]
  have hlog_sum := hasSum_sum hlog_m
  let a : ℕ → ℂ := fun r =>
    ((-1 : ℂ) ^ (r + 1) * z ^ r -
      ∑ m ∈ Finset.Icc 1 N, if m ∣ r then (m : ℂ) * estCoeff z m else 0) * w ^ r / (r : ℂ)
  have ha : HasSum a (Complex.log (1 + z * w) +
      ∑ m ∈ Finset.Icc 1 N, estCoeff z m * Complex.log (1 - w ^ m)) := by
    refine (hlog1.add hlog_sum).congr_fun fun r => ?_
    dsimp only [a]
    rw [sub_mul, sub_div, Finset.sum_mul, Finset.sum_div, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> ring
  have ha_zero : ∀ r < N + 1, a r = 0 := by
    intro r hr
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp [a]
    · have hfilt : ∑ m ∈ Finset.Icc 1 N, (if m ∣ r then (m : ℂ) * estCoeff z m else 0) =
          ∑ m ∈ r.divisors, (m : ℂ) * estCoeff z m := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨_, _⟩, hdvd⟩
          exact ⟨hdvd, hrpos.ne'⟩
        · rintro ⟨hdvd, _⟩
          have hm1 : 1 ≤ m := Nat.pos_of_dvd_of_pos hdvd hrpos
          have hmr : m ≤ r := Nat.le_of_dvd hrpos hdvd
          exact ⟨⟨hm1, by omega⟩, hdvd⟩
      simp only [a, hfilt, sum_mul_estCoeff z hrpos, sub_self, zero_mul, zero_div]
  have ha_shift : HasSum (fun k : ℕ => a (k + (N + 1)))
      (Complex.log (1 + z * w) +
        ∑ m ∈ Finset.Icc 1 N, estCoeff z m * Complex.log (1 - w ^ m)) := by
    rw [hasSum_nat_add_iff (N + 1)]
    have hfin : ∑ i ∈ Finset.range (N + 1), a i = 0 :=
      Finset.sum_eq_zero fun i hi => ha_zero i (Finset.mem_range.mp hi)
    simpa [hfin] using ha
  have ha_bound : ∀ k : ℕ, ‖a (k + (N + 1))‖ ≤ C * (M * ‖w‖) ^ (k + (N + 1)) := by
    intro k
    set r := k + (N + 1)
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    have hcoeff : ‖(-1 : ℂ) ^ (r + 1) * z ^ r -
        ∑ m ∈ Finset.Icc 1 N, if m ∣ r then (m : ℂ) * estCoeff z m else 0‖ ≤ C * M ^ r := by
      have h1 : ‖(-1 : ℂ) ^ (r + 1) * z ^ r‖ ≤ M ^ r := by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg z) hMz r
      have h2 : ‖∑ m ∈ Finset.Icc 1 N, if m ∣ r then (m : ℂ) * estCoeff z m else 0‖ ≤
          (∑ m ∈ Finset.Icc 1 N, (m : ℝ) * ‖estCoeff z m‖) * M ^ r := by
        calc
          ‖∑ m ∈ Finset.Icc 1 N, if m ∣ r then (m : ℂ) * estCoeff z m else 0‖
              ≤ ∑ m ∈ Finset.Icc 1 N, ‖if m ∣ r then (m : ℂ) * estCoeff z m else 0‖ :=
                norm_sum_le _ _
          _ ≤ ∑ m ∈ Finset.Icc 1 N, (m : ℝ) * ‖estCoeff z m‖ := by
                refine Finset.sum_le_sum fun m _ => ?_
                split_ifs
                · rw [norm_mul, Complex.norm_natCast]
                · rw [norm_zero]; positivity
          _ ≤ (∑ m ∈ Finset.Icc 1 N, (m : ℝ) * ‖estCoeff z m‖) * M ^ r := by
                refine le_mul_of_one_le_right (Finset.sum_nonneg fun m _ => by positivity) ?_
                exact one_le_pow₀ hM1
      calc
        ‖(-1 : ℂ) ^ (r + 1) * z ^ r -
            ∑ m ∈ Finset.Icc 1 N, if m ∣ r then (m : ℂ) * estCoeff z m else 0‖
            ≤ ‖(-1 : ℂ) ^ (r + 1) * z ^ r‖ +
              ‖∑ m ∈ Finset.Icc 1 N, if m ∣ r then (m : ℂ) * estCoeff z m else 0‖ :=
              norm_sub_le _ _
        _ ≤ M ^ r + (∑ m ∈ Finset.Icc 1 N, (m : ℝ) * ‖estCoeff z m‖) * M ^ r := add_le_add h1 h2
        _ = C * M ^ r := by ring
    calc
      ‖a r‖ = ‖(-1 : ℂ) ^ (r + 1) * z ^ r -
          ∑ m ∈ Finset.Icc 1 N, if m ∣ r then (m : ℂ) * estCoeff z m else 0‖ *
          ‖w‖ ^ r / (r : ℝ) := by
        simp only [a, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
      _ ≤ (C * M ^ r) * ‖w‖ ^ r / 1 := by
        refine div_le_div₀ (by positivity) ?_ zero_lt_one hr1
        exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = C * (M * ‖w‖) ^ r := by rw [div_one, mul_pow, mul_assoc]
  have hgeom : HasSum (fun k : ℕ => C * (M * ‖w‖) ^ (k + (N + 1)))
      (C * (M * ‖w‖) ^ (N + 1) * (1 - M * ‖w‖)⁻¹) := by
    have h0 := (hasSum_geometric_of_lt_one (by positivity) (by linarith : M * ‖w‖ < 1)).mul_left
      (C * (M * ‖w‖) ^ (N + 1))
    refine h0.congr_fun fun k => ?_
    rw [pow_add]
    ring
  have hnorm_le : ‖Complex.log (1 + z * w) +
      ∑ m ∈ Finset.Icc 1 N, estCoeff z m * Complex.log (1 - w ^ m)‖ ≤
      C * (M * ‖w‖) ^ (N + 1) * (1 - M * ‖w‖)⁻¹ := by
    calc
      ‖Complex.log (1 + z * w) +
          ∑ m ∈ Finset.Icc 1 N, estCoeff z m * Complex.log (1 - w ^ m)‖
          = ‖∑' k : ℕ, a (k + (N + 1))‖ := by rw [ha_shift.tsum_eq]
      _ ≤ ∑' k : ℕ, ‖a (k + (N + 1))‖ := norm_tsum_le_tsum_norm (hgeom.summable.of_nonneg_of_le
            (fun _ => norm_nonneg _) ha_bound)
      _ ≤ ∑' k : ℕ, C * (M * ‖w‖) ^ (k + (N + 1)) :=
            (hgeom.summable.of_nonneg_of_le (fun _ => norm_nonneg _) ha_bound).tsum_le_tsum
              ha_bound hgeom.summable
      _ = C * (M * ‖w‖) ^ (N + 1) * (1 - M * ‖w‖)⁻¹ := hgeom.tsum_eq
  have hinv_le : (1 - M * ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) zero_lt_two]
    linarith
  have hCnn : 0 ≤ C := by
    dsimp only [C]
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun m _ => by positivity)
  calc
    ‖Complex.log (1 + z * w) +
        ∑ m ∈ Finset.Icc 1 N, estCoeff z m * Complex.log (1 - w ^ m)‖
        ≤ C * (M * ‖w‖) ^ (N + 1) * (1 - M * ‖w‖)⁻¹ := hnorm_le
    _ ≤ C * (M * ‖w‖) ^ (N + 1) * 2 :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = 2 * C * (M * ‖w‖) ^ (N + 1) := by ring

private lemma estFactor_differentiableOn (N : ℕ) (z : ℂ) (p : Nat.Primes) :
    DifferentiableOn ℂ (fun s => estFactor N z s p) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hp_re : 0 < ((p : ℂ)).re := by exact_mod_cast p.2.pos
  have h1 : DifferentiableAt ℂ (fun s : ℂ => 1 + z * (p : ℂ) ^ (-s)) s := by
    refine (differentiableAt_const 1).add ((differentiableAt_const z).mul ?_)
    exact (differentiableAt_const (p : ℂ)).cpow differentiableAt_id.neg (Or.inl hp_re)
  have h2 : DifferentiableAt ℂ (fun s : ℂ =>
      ∏ m ∈ Finset.Icc 1 N,
        Complex.exp (estCoeff z m * Complex.log (1 - (p : ℂ) ^ (-(m : ℂ) * s)))) s := by
    refine DifferentiableAt.fun_finsetProd fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hpow_diff : DifferentiableAt ℂ (fun s : ℂ => 1 - (p : ℂ) ^ (-(m : ℂ) * s)) s := by
      refine (differentiableAt_const 1).sub ?_
      exact (differentiableAt_const (p : ℂ)).cpow
        ((differentiableAt_const _).mul differentiableAt_id) (Or.inl hp_re)
    have hlt1 : ‖(p : ℂ) ^ (-(m : ℂ) * s)‖ < 1 := by
      rw [norm_prime_cpow_neg_mul]
      have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
      have hneg : -((m : ℝ) * s.re) < 0 := by
        have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hs' : 0 < s.re := hs
        nlinarith
      exact Real.rpow_lt_one_of_one_lt_of_neg hp1 hneg
    have hlog_diff : DifferentiableAt ℂ
        (fun s : ℂ => Complex.log (1 - (p : ℂ) ^ (-(m : ℂ) * s))) s :=
      hpow_diff.clog (mem_slitPlane_one_sub hlt1)
    exact ((differentiableAt_const _).mul hlog_diff).cexp
  exact (h1.mul h2).differentiableWithinAt

private lemma estProd_halfPlane {N : ℕ} (hN : 1 ≤ N) (z : ℂ) {σ₀ : ℝ}
    (hσ : (1 : ℝ) / (N + 1 : ℝ) < σ₀) :
    DifferentiableOn ℂ (estProd N z) {s : ℂ | σ₀ < s.re} ∧
    ∀ s : ℂ, σ₀ < s.re → HasProd (estFactor N z s) (estProd N z s) := by
  set U : Set ℂ := {s : ℂ | σ₀ < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hσ_pos : 0 < σ₀ := lt_trans (by positivity) hσ
  set M : ℝ := max 1 ‖z‖
  set C : ℝ := 1 + ∑ m ∈ Finset.Icc 1 N, (m : ℝ) * ‖estCoeff z m‖
  have hM1 : 1 ≤ M := le_max_left 1 ‖z‖
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hlim : Tendsto (fun n : ℕ => M * (n : ℝ) ^ (-σ₀)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-σ₀)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hσ_pos).comp tendsto_natCast_atTop_atTop
    simpa using h0.const_mul M
  have hev : ∀ᶠ n : ℕ in atTop, M * (n : ℝ) ^ (-σ₀) ≤ 1 / 2 :=
    hlim.eventually (Iic_mem_nhds (by norm_num))
  rw [eventually_atTop] at hev
  rcases hev with ⟨P₀, hP₀⟩
  let T : Set Nat.Primes := {p : Nat.Primes | (p : ℕ) < P₀}
  have hT_fin : T.Finite := by
    refine Set.Finite.of_finite_image (f := fun p : Nat.Primes => (p : ℕ)) ?_
      (fun a _ b _ h => Subtype.ext h)
    exact (Set.finite_lt_nat P₀).subset fun n hn => by
      rcases hn with ⟨p, hp, rfl⟩
      exact hp
  have hbound_tail : ∀ (p : ↑Tᶜ) (s : ℂ), s ∈ U →
      M * ‖(p.1 : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
    intro p s hs
    have hpP : P₀ ≤ (p.1 : ℕ) := Nat.le_of_not_lt p.2
    rw [norm_prime_cpow_neg]
    have hp1 : (1 : ℝ) ≤ (p.1 : ℕ) := by exact_mod_cast p.1.2.one_lt.le
    have hle : (p.1 : ℝ) ^ (-s.re) ≤ (p.1 : ℝ) ^ (-σ₀) :=
      Real.rpow_le_rpow_of_exponent_le hp1 (by linarith [show σ₀ < s.re from hs])
    exact le_trans (mul_le_mul_of_nonneg_left hle hMpos.le) (hP₀ (p.1 : ℕ) hpP)
  have hnorm_tail : ∀ (p : ↑Tᶜ) (s : ℂ), s ∈ U →
      ‖logEstFactor N z s p.1‖ ≤
        (2 * C * M ^ (N + 1)) * (p.1 : ℝ) ^ (-((N + 1 : ℝ) * σ₀)) := by
    intro p s hs
    have h1 := log_estFactor_bound hN z ((p.1 : ℂ) ^ (-s)) (hbound_tail p s hs)
    have hpow_eq : ∀ m ∈ Finset.Icc 1 N, ((p.1 : ℂ) ^ (-s)) ^ m = (p.1 : ℂ) ^ (-(m : ℂ) * s) := by
      intro m _
      rw [← Complex.cpow_nat_mul]
      congr 1
      ring
    have hlog_eq : logEstFactor N z s p.1 =
        Complex.log (1 + z * (p.1 : ℂ) ^ (-s)) +
          ∑ m ∈ Finset.Icc 1 N, estCoeff z m * Complex.log (1 - ((p.1 : ℂ) ^ (-s)) ^ m) := by
      simp only [logEstFactor]
      congr 1
      refine Finset.sum_congr rfl fun m hm => by rw [hpow_eq m hm]
    rw [hlog_eq]
    refine le_trans h1 ?_
    have hrpow_eq : ‖(p.1 : ℂ) ^ (-s)‖ ^ (N + 1) = (p.1 : ℝ) ^ (-s.re * (N + 1 : ℕ)) := by
      rw [norm_prime_cpow_neg, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    rw [mul_pow, hrpow_eq]
    have hp1 : (1 : ℝ) ≤ (p.1 : ℕ) := by exact_mod_cast p.1.2.one_lt.le
    have hCnn : 0 ≤ C := add_nonneg zero_le_one (Finset.sum_nonneg fun m _ => by positivity)
    have hexp : -s.re * ((N + 1 : ℕ) : ℝ) ≤ -((N + 1 : ℝ) * σ₀) := by
      push_cast
      have : σ₀ < s.re := hs
      nlinarith
    have hrpow : (p.1 : ℝ) ^ (-s.re * ((N + 1 : ℕ) : ℝ)) ≤ (p.1 : ℝ) ^ (-((N + 1 : ℝ) * σ₀)) :=
      Real.rpow_le_rpow_of_exponent_le hp1 hexp
    calc
      2 * C * (M ^ (N + 1) * (p.1 : ℝ) ^ (-s.re * ((N + 1 : ℕ) : ℝ)))
          = (2 * C * M ^ (N + 1)) * (p.1 : ℝ) ^ (-s.re * ((N + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (2 * C * M ^ (N + 1)) * (p.1 : ℝ) ^ (-((N + 1 : ℝ) * σ₀)) :=
            mul_le_mul_of_nonneg_left hrpow (by positivity)
  have hsumm_u : Summable (fun p : ↑Tᶜ =>
      (2 * C * M ^ (N + 1)) * (p.1 : ℝ) ^ (-((N + 1 : ℝ) * σ₀))) := by
    have hlt : -((N + 1 : ℝ) * σ₀) < -1 := by
      have hpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
      have := (div_lt_iff₀ hpos).mp hσ
      linarith
    have hfull : Summable (fun p : Nat.Primes => (p : ℝ) ^ (-((N + 1 : ℝ) * σ₀))) :=
      Nat.Primes.summable_rpow.mpr hlt
    exact (hfull.subtype Tᶜ).mul_left _
  have hdiff_tail_term : ∀ p : ↑Tᶜ, DifferentiableOn ℂ (fun s => logEstFactor N z s p.1) U := by
    intro p s hs
    have hp_re : 0 < ((p.1 : ℂ)).re := by exact_mod_cast p.1.2.pos
    have hzw : ‖z * (p.1 : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul]
      have hle := hbound_tail p s hs
      have hMz : ‖z‖ ≤ M := le_max_right 1 ‖z‖
      have : ‖z‖ * ‖(p.1 : ℂ) ^ (-s)‖ ≤ M * ‖(p.1 : ℂ) ^ (-s)‖ :=
        mul_le_mul_of_nonneg_right hMz (norm_nonneg _)
      linarith
    have h1 : DifferentiableAt ℂ (fun s : ℂ => Complex.log (1 + z * (p.1 : ℂ) ^ (-s))) s := by
      refine DifferentiableAt.clog ?_ (mem_slitPlane_one_add hzw)
      exact (differentiableAt_const 1).add ((differentiableAt_const z).mul
        ((differentiableAt_const (p.1 : ℂ)).cpow differentiableAt_id.neg (Or.inl hp_re)))
    have h2 : DifferentiableAt ℂ (fun s : ℂ =>
        ∑ m ∈ Finset.Icc 1 N, estCoeff z m * Complex.log (1 - (p.1 : ℂ) ^ (-(m : ℂ) * s))) s := by
      refine DifferentiableAt.fun_sum fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hlt1 : ‖(p.1 : ℂ) ^ (-(m : ℂ) * s)‖ < 1 := by
        rw [norm_prime_cpow_neg_mul]
        have hp1 : (1 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.one_lt
        have hneg : -((m : ℝ) * s.re) < 0 := by
          have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
          have hs' : 0 < s.re := lt_trans hσ_pos hs
          nlinarith
        exact Real.rpow_lt_one_of_one_lt_of_neg hp1 hneg
      refine (differentiableAt_const _).mul (DifferentiableAt.clog ?_ (mem_slitPlane_one_sub hlt1))
      exact (differentiableAt_const 1).sub ((differentiableAt_const (p.1 : ℂ)).cpow
        ((differentiableAt_const _).mul differentiableAt_id) (Or.inl hp_re))
    exact (h1.add h2).differentiableWithinAt
  have hdiff_tsum : DifferentiableOn ℂ (fun s => ∑' p : ↑Tᶜ, logEstFactor N z s p.1) U :=
    Complex.differentiableOn_tsum_of_summable_norm hsumm_u hdiff_tail_term hU_open hnorm_tail
  have hexp_eq : ∀ (p : ↑Tᶜ) (s : ℂ), s ∈ U →
      Complex.exp (logEstFactor N z s p.1) = estFactor N z s p.1 := by
    intro p s hs
    have hzw : ‖z * (p.1 : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul]
      have hle := hbound_tail p s hs
      have hMz : ‖z‖ ≤ M := le_max_right 1 ‖z‖
      have : ‖z‖ * ‖(p.1 : ℂ) ^ (-s)‖ ≤ M * ‖(p.1 : ℂ) ^ (-s)‖ :=
        mul_le_mul_of_nonneg_right hMz (norm_nonneg _)
      linarith
    have hne : 1 + z * (p.1 : ℂ) ^ (-s) ≠ 0 := Complex.slitPlane_ne_zero (mem_slitPlane_one_add hzw)
    simp only [logEstFactor, estFactor, Complex.exp_add, Complex.exp_log hne, Complex.exp_sum]
  have hhasProd_all : ∀ s ∈ U,
      HasProd (estFactor N z s)
        ((∏ p ∈ hT_fin.toFinset, estFactor N z s p) *
          Complex.exp (∑' p : ↑Tᶜ, logEstFactor N z s p.1)) := by
    intro s hs
    have hsum_s : Summable (fun p : ↑Tᶜ => logEstFactor N z s p.1) :=
      (hsumm_u.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hnorm_tail p s hs)).of_norm
    have hprod_tail : HasProd (estFactor N z s ∘ (Subtype.val : ↑Tᶜ → Nat.Primes))
        (Complex.exp (∑' p : ↑Tᶜ, logEstFactor N z s p.1)) :=
      hsum_s.hasSum.cexp.congr_fun fun p => (hexp_eq p s hs).symm
    have hprod_head : HasProd (estFactor N z s ∘ (Subtype.val : ↑T → Nat.Primes))
        (∏ p ∈ hT_fin.toFinset, estFactor N z s p) := by
      let : Fintype ↑T := hT_fin.fintype
      have heq : ∏ p : ↑T, estFactor N z s p.1 = ∏ p ∈ hT_fin.toFinset, estFactor N z s p := by
        rw [← Finset.prod_coe_sort hT_fin.toFinset]
        exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun _ => by simp) _ _ fun _ => rfl
      rw [← heq]
      exact hasProd_fintype (estFactor N z s ∘ (Subtype.val : ↑T → Nat.Primes))
    exact HasProd.mul_compl hprod_head hprod_tail
  have heq_on : Set.EqOn (estProd N z)
      (fun s => (∏ p ∈ hT_fin.toFinset, estFactor N z s p) *
        Complex.exp (∑' p : ↑Tᶜ, logEstFactor N z s p.1)) U := by
    intro s hs
    exact (hhasProd_all s hs).tprod_eq
  constructor
  · refine DifferentiableOn.congr ?_ heq_on
    have hhead : DifferentiableOn ℂ (fun s => ∏ p ∈ hT_fin.toFinset, estFactor N z s p) U := by
      refine DifferentiableOn.fun_finsetProd fun p _ => ?_
      exact (estFactor_differentiableOn N z p).mono fun s hs => lt_trans hσ_pos hs
    exact hhead.mul hdiff_tsum.cexp
  · intro s hs
    rw [heq_on hs]
    exact hhasProd_all s hs

private lemma estProd_differentiableOn {N : ℕ} (hN : 1 ≤ N) (z : ℂ) :
    DifferentiableOn ℂ (estProd N z) {s : ℂ | (1 : ℝ) / (N + 1 : ℝ) < s.re} := by
  intro s hs
  set σ₀ : ℝ := ((1 : ℝ) / (N + 1 : ℝ) + s.re) / 2
  have hσ1 : (1 : ℝ) / (N + 1 : ℝ) < σ₀ := by
    have : (1 : ℝ) / (N + 1 : ℝ) < s.re := hs
    dsimp only [σ₀]
    linarith
  have hσ2 : σ₀ < s.re := by
    have : (1 : ℝ) / (N + 1 : ℝ) < s.re := hs
    dsimp only [σ₀]
    linarith
  have hdiff := (estProd_halfPlane hN z hσ1).1
  have hU : IsOpen {w : ℂ | σ₀ < w.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (hdiff.differentiableAt (hU.mem_nhds hσ2)).differentiableWithinAt

private lemma summable_F_terms (z : ℂ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ =>
      ‖((ArithmeticFunction.moebius n).natAbs : ℂ) * z ^ n.primeFactors.card / (n : ℂ) ^ s‖) := by
  set ε : ℝ := (s.re - 1) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  set K : ℝ := max 1 ‖z‖
  have hK1 : 1 ≤ K := le_max_left 1 ‖z‖
  have hKz : ‖z‖ ≤ K := le_max_right 1 ‖z‖
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  obtain ⟨P, hP⟩ := exists_nat_gt (K ^ ε⁻¹)
  have hP_le : ∀ p : ℕ, P ≤ p → K ≤ (p : ℝ) ^ ε := by
    intro p hp
    have h1 : K ^ ε⁻¹ ≤ (p : ℝ) := le_trans hP.le (by exact_mod_cast hp)
    have h2 := Real.rpow_le_rpow (by positivity) h1 hε.le
    rwa [← Real.rpow_mul hKpos.le, inv_mul_cancel₀ hε.ne', Real.rpow_one] at h2
  have hcard_bound : ∀ n : ℕ, 0 < n → ‖z‖ ^ n.primeFactors.card ≤ K ^ P * (n : ℝ) ^ ε := by
    intro n hn
    have hsplit : n.primeFactors =
        (n.primeFactors.filter (· < P)) ∪ (n.primeFactors.filter (fun p => ¬ p < P)) :=
      (Finset.filter_union_filter_not_eq _ _).symm
    have hdisj : Disjoint (n.primeFactors.filter (· < P))
        (n.primeFactors.filter (fun p => ¬ p < P)) :=
      Finset.disjoint_filter_filter_not _ _ _
    have hcard : n.primeFactors.card =
        (n.primeFactors.filter (· < P)).card + (n.primeFactors.filter (fun p => ¬ p < P)).card := by
      conv_lhs => rw [hsplit]
      exact Finset.card_union_of_disjoint hdisj
    have hsmall : (n.primeFactors.filter (· < P)).card ≤ P := by
      have hsub : n.primeFactors.filter (· < P) ⊆ Finset.range P := fun p hp =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      simpa using Finset.card_le_card hsub
    have hbig : K ^ (n.primeFactors.filter (fun p => ¬ p < P)).card ≤ (n : ℝ) ^ ε := by
      rw [← Finset.prod_const]
      have hprod_split :
          ∏ p ∈ n.primeFactors, (p : ℝ) ^ ε =
            (∏ p ∈ n.primeFactors.filter (fun p => ¬ p < P), (p : ℝ) ^ ε) *
              (∏ p ∈ n.primeFactors.filter (· < P), (p : ℝ) ^ ε) := by
        rw [mul_comm]
        exact (Finset.prod_filter_mul_prod_filter_not n.primeFactors (· < P) _).symm
      have hge1 : 1 ≤ ∏ p ∈ n.primeFactors.filter (· < P), (p : ℝ) ^ ε := by
        refine Finset.one_le_prod fun p hp => ?_
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le
        exact Real.one_le_rpow hp1 hε.le
      calc
        ∏ _p ∈ n.primeFactors.filter (fun p => ¬ p < P), K
            ≤ ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < P), (p : ℝ) ^ ε := by
              refine Finset.prod_le_prod (fun _ _ => hKpos.le) fun p hp => ?_
              exact hP_le p (Nat.le_of_not_lt (Finset.mem_filter.mp hp).2)
        _ ≤ (∏ p ∈ n.primeFactors.filter (fun p => ¬ p < P), (p : ℝ) ^ ε) *
              (∏ p ∈ n.primeFactors.filter (· < P), (p : ℝ) ^ ε) :=
              le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ => by positivity) hge1
        _ = ∏ p ∈ n.primeFactors, (p : ℝ) ^ ε := hprod_split.symm
        _ = ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) ^ ε := by
              rw [Nat.cast_prod, Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _)]
        _ ≤ (n : ℝ) ^ ε := by
              refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hε.le
              exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
    calc
      ‖z‖ ^ n.primeFactors.card ≤ K ^ n.primeFactors.card :=
        pow_le_pow_left₀ (norm_nonneg z) hKz _
      _ = K ^ (n.primeFactors.filter (· < P)).card *
            K ^ (n.primeFactors.filter (fun p => ¬ p < P)).card := by rw [hcard, pow_add]
      _ ≤ K ^ P * (n : ℝ) ^ ε :=
        mul_le_mul (pow_le_pow_right₀ hK1 hsmall) hbig (by positivity) (by positivity)
  have hbase : Summable (fun n : ℕ => K ^ P * ((n : ℝ) ^ (s.re - ε))⁻¹) := by
    have hgt : 1 < s.re - ε := by dsimp only [ε]; linarith
    exact (Real.summable_nat_rpow_inv.mpr hgt).mul_left _
  refine hbase.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; positivity
  · have hμ : ((ArithmeticFunction.moebius n).natAbs : ℝ) ≤ 1 := by
      by_cases hsq : Squarefree n
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
        simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        simp
    have hden : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
      rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn)]
    have hpos_n : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow, hden]
    calc
      ((ArithmeticFunction.moebius n).natAbs : ℝ) * ‖z‖ ^ n.primeFactors.card / (n : ℝ) ^ s.re
          ≤ 1 * (K ^ P * (n : ℝ) ^ ε) / (n : ℝ) ^ s.re := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul hμ (hcard_bound n hn) (by positivity) zero_le_one
      _ = K ^ P * ((n : ℝ) ^ (s.re - ε))⁻¹ := by
            rw [one_mul, mul_div_assoc, Real.rpow_sub hpos_n, inv_div]

private lemma F_eulerProduct_hasProd (z : ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => 1 + z * (p : ℂ) ^ (-s)) (F z s) := by
  let f : ℕ → ℂ := fun n =>
    ((ArithmeticFunction.moebius n).natAbs : ℂ) * z ^ n.primeFactors.card / (n : ℂ) ^ s
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 1 := by simp [f]
  have hfmul : ∀ {a b : ℕ}, Nat.Coprime a b → f (a * b) = f a * f b := by
    intro a b hab
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [f]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [f]
    have hμ : ((ArithmeticFunction.moebius (a * b)).natAbs : ℂ) =
        ((ArithmeticFunction.moebius a).natAbs : ℂ) *
          ((ArithmeticFunction.moebius b).natAbs : ℂ) := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab, Int.natAbs_mul,
        Nat.cast_mul]
    have hpf : (a * b).primeFactors.card = a.primeFactors.card + b.primeFactors.card := by
      rw [Nat.primeFactors_mul ha.ne' hb.ne', Finset.card_union_of_disjoint]
      exact hab.disjoint_primeFactors
    have hcpow : ((a * b : ℕ) : ℂ) ^ s = (a : ℂ) ^ s * (b : ℂ) ^ s := by
      rw [Nat.cast_mul, ← ofReal_natCast a, ← ofReal_natCast b,
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
    simp only [f, hμ, hpf, pow_add, hcpow]
    ring
  have hprod := EulerProduct.eulerProduct_hasProd hf1 hfmul (summable_F_terms z hs) hf0
  refine hprod.congr_fun fun p => ?_
  have htail : ∀ k : ℕ, 2 ≤ k → f ((p : ℕ) ^ k) = 0 := by
    intro k hk
    have hnsq : ¬ Squarefree ((p : ℕ) ^ k) := by
      intro hsq
      have hdvd : (p : ℕ) * (p : ℕ) ∣ (p : ℕ) ^ k := by
        rw [← sq]
        exact pow_dvd_pow (p : ℕ) hk
      exact p.2.not_isUnit (hsq (p : ℕ) hdvd)
    simp [f, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
  rw [tsum_eq_sum (s := Finset.range 2) (fun k hk => htail k (by
    simp only [Finset.mem_range, not_lt] at hk; exact hk))]
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, hf1]
  have hfp : f (p : ℕ) = z * (p : ℂ) ^ (-s) := by
    have hsq : Squarefree (p : ℕ) := p.2.squarefree
    have hpf : (p : ℕ).primeFactors = {(p : ℕ)} := p.2.primeFactors
    simp only [f, ArithmeticFunction.moebius_apply_of_squarefree hsq, hpf, Finset.card_singleton,
      pow_one, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, Nat.cast_one, one_mul,
      Complex.cpow_neg, div_eq_mul_inv]
  rw [hfp]

private lemma factorization_on_gt_one {N : ℕ} (hN : 1 ≤ N) (z : ℂ) {s : ℂ} (hs : 1 < s.re) :
    F z s = estProd N z s *
      ∏ m ∈ Finset.Icc 1 N, Complex.exp (estCoeff z m * logZeta ((m : ℂ) * s)) := by
  have hσ : (1 : ℝ) / (N + 1 : ℝ) < (1 : ℝ) := by
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hprod_est : HasProd (estFactor N z s) (estProd N z s) :=
    (estProd_halfPlane hN z hσ).2 s hs
  have hprod_m : ∀ m ∈ Finset.Icc 1 N,
      HasProd (fun p : Nat.Primes =>
        Complex.exp (-estCoeff z m * Complex.log (1 - (p : ℂ) ^ (-(m : ℂ) * s))))
        (Complex.exp (estCoeff z m * logZeta ((m : ℂ) * s))) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hms_re : 1 < ((m : ℂ) * s).re := by
      have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      simp only [mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
      nlinarith
    have hsumm : Summable (fun p : Nat.Primes => -Complex.log (1 - (p : ℂ) ^ (-((m : ℂ) * s)))) := by
      have hpow : Summable (fun p : Nat.Primes => (p : ℂ) ^ (-((m : ℂ) * s))) := by
        refine Summable.of_norm ?_
        have hlt : -((m : ℂ) * s).re < -1 := by linarith
        refine (Nat.Primes.summable_rpow.mpr hlt).congr fun p => ?_
        exact (norm_prime_cpow_neg p ((m : ℂ) * s)).symm
      exact hpow.clog_one_sub.neg
    have hsum_m : HasSum
        (fun p : Nat.Primes => -estCoeff z m * Complex.log (1 - (p : ℂ) ^ (-(m : ℂ) * s)))
        (estCoeff z m * logZeta ((m : ℂ) * s)) := by
      have h0 := hsumm.hasSum.mul_left (estCoeff z m)
      refine h0.congr_fun fun p => ?_
      simp [neg_mul]
    exact hsum_m.cexp
  have hprod_fin : HasProd
      (fun p : Nat.Primes =>
        ∏ m ∈ Finset.Icc 1 N,
          Complex.exp (-estCoeff z m * Complex.log (1 - (p : ℂ) ^ (-(m : ℂ) * s))))
      (∏ m ∈ Finset.Icc 1 N, Complex.exp (estCoeff z m * logZeta ((m : ℂ) * s))) := by
    have hfin : ∀ S : Finset ℕ, (∀ m ∈ S,
        HasProd (fun p : Nat.Primes =>
          Complex.exp (-estCoeff z m * Complex.log (1 - (p : ℂ) ^ (-(m : ℂ) * s))))
          (Complex.exp (estCoeff z m * logZeta ((m : ℂ) * s)))) →
        HasProd (fun p : Nat.Primes =>
          ∏ m ∈ S, Complex.exp (-estCoeff z m * Complex.log (1 - (p : ℂ) ^ (-(m : ℂ) * s))))
          (∏ m ∈ S, Complex.exp (estCoeff z m * logZeta ((m : ℂ) * s))) := by
      intro S
      induction S using Finset.cons_induction with
      | empty =>
          intro _
          simp [hasProd_one]
      | cons a S ha ih =>
          intro hS
          simp only [Finset.prod_cons]
          exact (hS a (Finset.mem_cons_self a S)).mul
            (ih fun m hm => hS m (Finset.mem_cons_of_mem hm))
    exact hfin (Finset.Icc 1 N) hprod_m
  have hprod_comb : HasProd (fun p : Nat.Primes => 1 + z * (p : ℂ) ^ (-s))
      (estProd N z s * ∏ m ∈ Finset.Icc 1 N, Complex.exp (estCoeff z m * logZeta ((m : ℂ) * s))) := by
    refine (hprod_est.mul hprod_fin).congr_fun fun p => ?_
    simp only [estFactor, mul_assoc, ← Finset.prod_mul_distrib, ← Complex.exp_add]
    have h1 : ∀ m ∈ Finset.Icc 1 N,
        Complex.exp (estCoeff z m * Complex.log (1 - (p : ℂ) ^ (-(m : ℂ) * s)) +
          -estCoeff z m * Complex.log (1 - (p : ℂ) ^ (-(m : ℂ) * s))) = 1 := fun m _ => by
      have h0 : estCoeff z m * Complex.log (1 - (p : ℂ) ^ (-(m : ℂ) * s)) +
          -estCoeff z m * Complex.log (1 - (p : ℂ) ^ (-(m : ℂ) * s)) = 0 := by ring
      rw [h0, Complex.exp_zero]
    rw [Finset.prod_eq_one h1, mul_one]
  exact (F_eulerProduct_hasProd z hs).unique hprod_comb

private lemma exp_logZeta_eq {s : ℂ} (hs : 1 < s.re) {m : ℕ} (hm : 1 ≤ m) :
    Complex.exp (logZeta ((m : ℂ) * s)) = riemannZeta ((m : ℂ) * s) := by
  have hms : 1 < ((m : ℂ) * s).re := by
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    simp only [mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
    nlinarith
  exact riemannZeta_eulerProduct_exp_log hms

end OMA.S_mo_216323.Proof

theorem OMA.solution : type_of% @OMA.S_mo_216323.main := fun z _ hN =>
  ⟨OMA.S_mo_216323.Proof.estProd_differentiableOn hN z, fun _ hs =>
    ⟨OMA.S_mo_216323.Proof.factorization_on_gt_one hN z hs, fun _ hm =>
      OMA.S_mo_216323.Proof.exp_logZeta_eq hs (Finset.mem_Icc.mp hm).1⟩⟩
