import OMAStatements.S_arxiv_2405_13756

/-!
Take (A(x)=B(x)=(1+x)/4) and the numerator ((y-z)^2+32(1-x)).
The logarithmic normals at ((1,1,1)) are proportional to ((1,1,1))
and ((1,0,0)). Both local poles are present, since the numerator is
nonzero at points of their intersection arbitrarily close to ((1,1,1)).

The term (32(1-x)) leaves a smooth-pole contribution after division.
It survives on the facet ray and is absent on the interior ray ((3,1,1)).
The remaining term has negative diagonal coefficients, as follows from the
difference between a central binomial coefficient and its neighbor. On the
facet ray the smooth-pole term dominates, giving opposite eventual signs.
-/

open OMA.S_arxiv_2405_13756 Polynomial Filter
open scoped BigOperators Topology

private noncomputable def aPoly : Polynomial ℝ := C (1 / 4) * (1 + X)

/-- The numerator ((y-z)^2+32(1-x)). -/
private noncomputable def numerator : Numerator :=
  [(2, 0, 1), (1, 1, C (-2)), (0, 2, 1), (0, 0, C 32 * (1 - X))]

private lemma aPoly_coeff (d i : ℕ) :
    (aPoly ^ d).coeff i = (Nat.choose d i : ℝ) / 4 ^ d := by
  rw [aPoly, mul_pow, ← C_pow, coeff_C_mul, coeff_one_add_X_pow]
  simp [div_eq_mul_inv, mul_comm]

private lemma prefix_sub_X (p : Polynomial ℝ) (i : ℕ) :
    ∑ a ∈ Finset.range (i + 1), ((1 - X) * p).coeff a = p.coeff i := by
  induction i with
  | zero => simp [sub_mul]
  | succ i ih =>
    rw [Finset.sum_range_succ, ih, sub_mul, coeff_sub, one_mul, coeff_X_mul]
    ring

private noncomputable def partialBinom (d i : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (i + 1), (Nat.choose d a : ℝ)

private lemma partialBinom_nonneg (d i : ℕ) : 0 ≤ partialBinom d i := by
  apply Finset.sum_nonneg
  intro a ha
  positivity

private lemma partialBinom_full {d i : ℕ} (hi : d ≤ i) :
    partialBinom d i = 2 ^ d := by
  unfold partialBinom
  have hsum : (∑ a ∈ Finset.range (d + 1), (Nat.choose d a : ℝ)) = 2 ^ d := by
    exact_mod_cast Nat.sum_range_choose d
  rw [← hsum]
  exact (Finset.sum_subset (Finset.range_mono (by omega)) (fun a _ hna => by
    rw [Nat.choose_eq_zero_of_lt (by
      simp only [Finset.mem_range, not_lt] at hna
      omega), Nat.cast_zero])).symm

private lemma partialBinom_le (d i : ℕ) : partialBinom d i ≤ 2 ^ d := by
  calc
    partialBinom d i ≤ partialBinom d (max d i) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun _ _ _ => by positivity)
    _ = 2 ^ d := partialBinom_full (le_max_left _ _)

private lemma coefficient_base {i n : ℕ} (hn : 2 ≤ n) :
    seriesCoeff aPoly aPoly numerator i n n =
      (2 * ((2 * (n - 1)).choose (n - 2) : ℝ) -
          2 * (Nat.centralBinom (n - 1) : ℝ)) *
        (partialBinom (2 * (n - 1)) i / 4 ^ (2 * (n - 1))) +
      32 * (Nat.centralBinom n : ℝ) * ((2 * n).choose i : ℝ) / 4 ^ (2 * n) := by
  have h01 : 1 ≤ n := by omega
  have h20 : n - 2 + n = 2 * (n - 1) := by omega
  have h02 : n + (n - 2) = 2 * (n - 1) := by omega
  have h11 : n - 1 + (n - 1) = 2 * (n - 1) := by omega
  have h00 : n + n = 2 * n := by omega
  have hs : (2 * (n - 1)).choose n = (2 * (n - 1)).choose (n - 2) := by
    apply Nat.choose_symm_of_eq_add
    omega
  have hconst (c : ℝ) (d : ℕ) :
      ∑ a ∈ Finset.range (i + 1), (C c * aPoly ^ d).coeff a =
        c * (partialBinom d i / 4 ^ d) := by
    unfold partialBinom
    simp only [coeff_C_mul, aPoly_coeff, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  have hone (d : ℕ) :
      ∑ a ∈ Finset.range (i + 1), (1 * aPoly ^ d).coeff a =
        partialBinom d i / 4 ^ d := by
    simpa only [C_1, one_mul] using hconst 1 d
  have hshift :
      ∑ a ∈ Finset.range (i + 1), ((C 32 * (1 - X)) * aPoly ^ (2 * n)).coeff a =
        32 * ((2 * n).choose i : ℝ) / 4 ^ (2 * n) := by
    simp only [mul_assoc, coeff_C_mul, ← Finset.mul_sum, prefix_sub_X, aPoly_coeff]
    rw [← mul_div_assoc]
  simp only [seriesCoeff, numerator, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    zero_le, hn, h01, and_self, if_true, Nat.sub_zero, ← pow_add, h20, h02, h11, h00,
    hone, hconst, hshift, hs, Nat.centralBinom_eq_two_mul_choose]
  ring

private lemma binomial_neighbor {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * ((2 * (n - 1)).choose (n - 2) : ℝ) =
      ((n : ℝ) - 1) * (Nat.centralBinom (n - 1) : ℝ) := by
  have h := Nat.choose_succ_right_eq (2 * (n - 1)) (n - 2)
  rw [show n - 2 + 1 = n - 1 by omega, show 2 * (n - 1) - (n - 2) = n by omega] at h
  have hNat : n * (2 * (n - 1)).choose (n - 2) =
      (n - 1) * (n - 1).centralBinom := by
    simpa [Nat.centralBinom, mul_comm] using h.symm
  have hv := congrArg (fun t : ℕ => (t : ℝ)) hNat
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at hv
  exact hv

private lemma coeff_closed {i n : ℕ} (hn : 2 ≤ n) :
    seriesCoeff aPoly aPoly numerator i n n =
      -(2 * (Nat.centralBinom (n - 1) : ℝ) / n) *
        (partialBinom (2 * (n - 1)) i / 4 ^ (2 * (n - 1))) +
      32 * (Nat.centralBinom n : ℝ) * ((2 * n).choose i : ℝ) / 4 ^ (2 * n) := by
  rw [coefficient_base hn]
  congr 1
  congr 1
  have hp : (n : ℝ) ≠ 0 := by positivity
  field_simp
  linarith [binomial_neighbor hn]

private lemma interior_neg {n : ℕ} (hn : 2 ≤ n) :
    seriesCoeff aPoly aPoly numerator (3 * n) n n < 0 := by
  rw [coeff_closed hn, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_div,
    add_zero, partialBinom_full (by omega)]
  have hb : 0 < (Nat.centralBinom (n - 1) : ℝ) := by
    exact_mod_cast Nat.centralBinom_pos (n - 1)
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

private noncomputable def centralMass (n : ℕ) : ℝ :=
  (Nat.centralBinom n : ℝ) / 4 ^ n

private lemma centralMass_pos (n : ℕ) : 0 < centralMass n := by
  exact div_pos (by exact_mod_cast Nat.centralBinom_pos n) (by positivity)

private lemma centralMass_big {n : ℕ} (hn : 4 ≤ n) :
    1 < (n : ℝ) * centralMass n := by
  unfold centralMass
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity), one_mul]
  exact_mod_cast Nat.four_pow_lt_mul_centralBinom n hn

private lemma centralMass_half {n : ℕ} (hn : 1 ≤ n) :
    centralMass (n - 1) ≤ 2 * centralMass n := by
  have hn' : 2 * (Nat.centralBinom (n - 1) : ℝ) ≤ Nat.centralBinom n := by
    have h := Nat.succ_mul_centralBinom_succ (n - 1)
    rw [show n - 1 + 1 = n by omega] at h
    have h' := congrArg (fun t : ℕ => (t : ℝ)) h
    push_cast [Nat.cast_sub hn] at h'
    have hn0 : 0 < (n : ℝ) := by positivity
    have hc : 0 ≤ (Nat.centralBinom (n - 1) : ℝ) := by positivity
    apply (mul_le_mul_iff_right₀ hn0).mp
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn1) hc]
  have hp : (4 : ℝ) ^ n = 4 ^ (n - 1) * 4 := by
    rw [← pow_succ, show n - 1 + 1 = n by omega]
  unfold centralMass
  rw [hp]
  have hpos : 0 < (4 : ℝ) ^ (n - 1) := by positivity
  field_simp
  linarith

private lemma facet_pos {n : ℕ} (hn : 4 ≤ n) :
    0 < seriesCoeff aPoly aPoly numerator n n n := by
  have h2 : 2 ≤ n := by omega
  rw [coeff_closed h2]
  have hn0 : 0 < (n : ℝ) := by positivity
  have hb : 0 < centralMass n := centralMass_pos n
  have hbprev : 0 < centralMass (n - 1) := centralMass_pos _
  have hP := partialBinom_le (2 * (n - 1)) n
  have hP0 := partialBinom_nonneg (2 * (n - 1)) n
  have hp4 : (4 : ℝ) ^ (2 * (n - 1)) = 2 ^ (2 * (n - 1)) * 4 ^ (n - 1) := by
    rw [pow_mul, pow_mul]
    rw [show (4 : ℝ) ^ 2 = 16 by norm_num, show (2 : ℝ) ^ 2 = 4 by norm_num, ← mul_pow]
    norm_num
  have hterm : (Nat.centralBinom (n - 1) : ℝ) *
        (partialBinom (2 * (n - 1)) n / 4 ^ (2 * (n - 1))) ≤ centralMass (n - 1) := by
    rw [hp4, div_mul_eq_div_div, ← mul_div_assoc, centralMass]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (div_le_one₀ (by positivity) |>.2 hP))
      (by positivity)
  have hterm2 := hterm.trans (centralMass_half (show 1 ≤ n by omega))
  have hn1 := centralMass_big hn
  have hmain : 32 * (Nat.centralBinom n : ℝ) * ((2 * n).choose n : ℝ) / 4 ^ (2 * n)
      = 32 * (centralMass n)^2 := by
    rw [← Nat.centralBinom_eq_two_mul_choose, centralMass, div_pow, ← pow_mul]
    rw [mul_comm n 2]
    ring
  rw [hmain]
  apply (mul_pos_iff_of_pos_left hn0).mp
  apply (show _ from ?_ : 0 < (n : ℝ) * _)
  rw [mul_add]
  rw [show (n : ℝ) * (-(2 * (Nat.centralBinom (n - 1) : ℝ) / n) *
            (partialBinom (2 * (n - 1)) n / 4 ^ (2 * (n - 1)))) =
       -2 * ((Nat.centralBinom (n - 1) : ℝ) *
            (partialBinom (2 * (n - 1)) n / 4 ^ (2 * (n - 1)))) by field_simp]
  nlinarith [mul_pos hb (sub_pos.mpr hn1)]

private lemma eq_one_of_re {z : ℂ} (hz : ‖z‖ ≤ 1) (hr : z.re = 1) : z = 1 := by
  have hi := Complex.sq_norm_sub_sq_re z
  have hc : ‖z‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg z]
  rw [hr] at hi
  have hz0 : z.im = 0 := by nlinarith [sq_nonneg z.im]
  exact Complex.ext (by simpa using hr) (by simpa using hz0)

private lemma kernel_unique : uniquePolydiscZero aPoly aPoly := by
  intro x y z hx hy hz h
  have hc : (aPoly.map Complex.ofRealHom).eval x = (1 + x) / 4 := by
    simp [aPoly, div_eq_mul_inv, mul_comm]
  rw [hc] at h
  have hsum : y + z + x * y + x * z = (4 : ℂ) := by
    linear_combination 4 * h
  have hreal := congrArg Complex.re hsum
  have hFour : (4 : ℂ).re = 4 := by norm_num
  simp only [Complex.add_re, hFour] at hreal
  have uy := (Complex.re_le_norm y).trans hy
  have uz := (Complex.re_le_norm z).trans hz
  have uxy : (x * y).re ≤ 1 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (norm_nonneg y)]
  have uxz : (x * z).re ≤ 1 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (norm_nonneg z)]
  have hy1 := eq_one_of_re hy (by linarith)
  have hz1 := eq_one_of_re hz (by linarith)
  rw [hy1, hz1] at hsum
  exact ⟨by linear_combination (1 / 2 : ℂ) * hsum, hy1, hz1⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2405_13756.main) := by
  intro h
  have hs : aPoly.eval 1 + aPoly.eval 1 = 1 := by norm_num [aPoly]
  have hG : ∃ y z : ℝ, aPoly.eval 1 * y + aPoly.eval 1 * z = 1 ∧
      evalNumerator numerator 1 y z ≠ 0 := by
    refine ⟨2, 0, ?_, ?_⟩
    · norm_num [aPoly]
    · norm_num [evalNumerator, numerator]
  have hd : facetDirection aPoly aPoly 1 1 1 := by
    refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> norm_num [aPoly, derivative_mul]
  have hequiv := h aPoly aPoly numerator 1 1 1 2
    (by omega) (by omega) (by omega) (by omega) hs kernel_unique hG hd
  simp only [one_mul] at hequiv
  change Asymptotics.IsLittleO atTop
    ((fun n => seriesCoeff aPoly aPoly numerator n n n) -
      (fun n => 1 / 2 * seriesCoeff aPoly aPoly numerator (3 * n) n n))
    (fun n => 1 / 2 * seriesCoeff aPoly aPoly numerator (3 * n) n n) at hequiv
  have hbound := hequiv.bound (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbound
  let n := max 4 N
  have hn : 4 ≤ n := le_max_left _ _
  specialize hN n (le_max_right _ _)
  have hp := facet_pos hn
  have hm : (1 / 2 : ℝ) * seriesCoeff aPoly aPoly numerator (3 * n) n n < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) (interior_neg (by omega))
  simp only [Pi.sub_apply, one_mul, Real.norm_eq_abs] at hN
  rw [abs_of_pos (sub_pos.mpr (hm.trans hp)), abs_of_neg hm] at hN
  linarith
