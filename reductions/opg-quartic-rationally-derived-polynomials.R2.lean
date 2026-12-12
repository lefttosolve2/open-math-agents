import OMAStatements.S_opg_quartic_rationally_derived_polynomials
import Mathlib

/-
A monic depressed quartic has roots a, b, c, d with sum zero. Its three
pair sums a+b, a+c, b+c give the quartic data, and two roots of the
first derivative give the cubic data. Rescale by a nonzero root of the
second derivative to obtain the two rational systems below.
-/

namespace OMA.R_opg_quartic_rationally_derived_polynomials_R2

open OMA.S_opg_quartic_rationally_derived_polynomials Polynomial

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7bda652e95701d2869f97313e99d4f70c85d8f0a/reductions/opg-quartic-rationally-derived-polynomials.R1.lean#L8-L52 (via LTS Wiki)
/-- `3` is not the square of any rational number. -/
private lemma three_not_rat_square (r : ℚ) : r ^ 2 ≠ 3 := by
  intro hr
  have hnum : (r.num.natAbs) ^ 2 = 3 * r.den ^ 2 := by
    have hq : ((r.num : ℚ) / (r.den : ℚ)) ^ 2 = 3 := by rwa [Rat.num_div_den]
    have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have h1 : (r.num : ℚ) ^ 2 = 3 * (r.den : ℚ) ^ 2 := by field_simp at hq; linarith
    have h2 : (r.num ^ 2 : ℤ) = 3 * (r.den : ℤ) ^ 2 := by exact_mod_cast h1
    rw [← Int.natAbs_sq r.num] at h2
    exact_mod_cast h2
  have hex : ∃ b : ℕ, 0 < b ∧ ∃ a : ℕ, a ^ 2 = 3 * b ^ 2 :=
    ⟨r.den, r.pos, r.num.natAbs, hnum⟩
  let b₀ := Nat.find hex
  obtain ⟨hb₀_pos, a₀, ha₀⟩ := Nat.find_spec hex
  have h3a' : 3 ∣ a₀ := Nat.Prime.dvd_of_dvd_pow Nat.prime_three ⟨b₀ ^ 2, ha₀⟩
  obtain ⟨k, rfl⟩ := h3a'
  have hb₀_sq : b₀ ^ 2 = 3 * k ^ 2 := by nlinarith
  have h3b' : 3 ∣ b₀ := Nat.Prime.dvd_of_dvd_pow Nat.prime_three ⟨k ^ 2, hb₀_sq⟩
  obtain ⟨m, hm⟩ := h3b'
  have hm_lt : m < b₀ := by omega
  have hm_pos : 0 < m := by omega
  have hm_sq : k ^ 2 = 3 * m ^ 2 := by rw [hm] at hb₀_sq; nlinarith
  exact Nat.find_min hex hm_lt ⟨hm_pos, k, hm_sq⟩

private lemma iterate_derivative_C_mul_comp (c s : ℚ) (p : ℚ[X]) :
    ∀ k : ℕ, (derivative^[k]) (C c * p.comp (X - C s)) =
      C c * ((derivative^[k]) p).comp (X - C s)
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply', iterate_derivative_C_mul_comp c s p k,
        derivative_C_mul, derivative_comp]
      simp [Function.iterate_succ_apply']

private lemma rationallyDerived_shift {p : ℚ[X]} (hp : RationallyDerived p)
    (c s : ℚ) :
    RationallyDerived (C c * p.comp (X - C s)) := by
  intro k q hq
  dsimp only [q] at hq ⊢
  rw [iterate_derivative_C_mul_comp] at hq ⊢
  have hpk : (derivative^[k]) p ≠ 0 := by
    intro h0
    apply hq
    simp [h0]
  have hsp : ((derivative^[k]) p).Splits := hp k hpk
  exact Splits.mul (Splits.C c) (hsp.comp_X_sub_C s)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7bda652e95701d2869f97313e99d4f70c85d8f0a/reductions/opg-quartic-rationally-derived-polynomials.R1.lean#L169-L239 (via LTS Wiki)
private lemma exists_depressed_monic {p : ℚ[X]} (hdeg : p.natDegree = 4)
    (hcard : p.roots.toFinset.card = 4) (hrd : RationallyDerived p) :
    ∃ q : ℚ[X], q.Monic ∧ q.natDegree = 4 ∧ q.coeff 3 = 0 ∧
      q.roots.toFinset.card = 4 ∧ RationallyDerived q := by
  have hp0 : p ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
  set c := p.leadingCoeff
  have hc0 : c ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  set s := p.coeff 3 / (4 * c)
  set q := C c⁻¹ * p.comp (X - C s)
  have hlin : (X - C s).natDegree = 1 := by compute_degree!
  have hq_deg : q.natDegree = 4 := by
    rw [natDegree_C_mul (inv_ne_zero hc0), natDegree_comp, hdeg, hlin, mul_one]
  have hq_monic : q.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_comp (by rw [hlin]; omega), (monic_X_sub_C s).leadingCoeff, one_pow,
      mul_one, inv_mul_cancel₀ hc0]
  have hp_exp : p = C c * X ^ 4 + C (p.coeff 3) * X ^ 3 + C (p.coeff 2) * X ^ 2 +
      C (p.coeff 1) * X + C (p.coeff 0) := by
    ext n
    rcases n with _ | _ | _ | _ | _ | n
    · simp [coeff_X_pow]
    · simp [coeff_X_pow]
    · simp [coeff_X_pow]
    · simp [coeff_X_pow]
    · simp only [coeff_add, coeff_C]
      have h4 : p.coeff 4 = c := by dsimp only [c]; rw [Polynomial.leadingCoeff, hdeg]
      simp [coeff_X_pow, h4]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have hq3 : q.coeff 3 = 0 := by
    dsimp only [q]
    rw [coeff_C_mul]
    conv_lhs => rw [hp_exp]
    simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp]
    simp only [coeff_add, coeff_C_mul]
    have h_c0 : (C (p.coeff 0)).coeff 3 = 0 := by simp
    have h_c1 : (X - C s).coeff 3 = 0 := by simp [coeff_X]
    have h_c2 : ((X - C s) ^ 2).coeff 3 = 0 := by
      have h2 : (X - C s) ^ 2 = X ^ 2 - C (2 * s) * X + C (s ^ 2) := by
        have h2c : C (2 : ℚ) = 2 := map_ofNat C 2
        simp only [map_mul, h2c, map_pow]
        ring
      rw [h2]
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    have h_c3 : (X - C s) ^ 3 = X ^ 3 - C (3 * s) * X ^ 2 + C (3 * s ^ 2) * X - C (s ^ 3) := by
      simp only [map_mul, map_ofNat, map_pow]
      ring
    have h_c4 : (X - C s) ^ 4 = X ^ 4 - C (4 * s) * X ^ 3 +
        (C (6 * s ^ 2) * X ^ 2 - C (4 * s ^ 3) * X + C (s ^ 4)) := by
      simp only [map_mul, map_ofNat, map_pow]
      ring
    have h3_val : ((X - C s) ^ 3).coeff 3 = 1 := by
      rw [h_c3]
      simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
      norm_num
    have h4_val : ((X - C s) ^ 4).coeff 3 = -(4 * s) := by
      rw [h_c4]
      simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
      norm_num
    rw [h_c0, h_c1, h_c2, h3_val, h4_val]
    dsimp only [s]
    field_simp [hc0]
    ring
  have hq_roots : q.roots.toFinset.card = 4 := by
    have h1r : q.roots = (p.comp (X - C s)).roots := roots_C_mul _ (inv_ne_zero hc0)
    have h2r := roots_comp_C_mul_X_add_C p 1 (-s) isUnit_one
    have hsub : (C (1 : ℚ) * X + C (-s)) = X - C s := by simp [sub_eq_add_neg]
    rw [hsub] at h2r
    simp only [Ring.inverse_one, one_mul, sub_neg_eq_add] at h2r
    rw [h1r, h2r, Multiset.toFinset_map, Finset.card_image_of_injective _ (add_left_injective s),
      hcard]
  have hq_rd : RationallyDerived q := rationallyDerived_shift hrd c⁻¹ s
  exact ⟨q, hq_monic, hq_deg, hq3, hq_roots, hq_rd⟩

private lemma quartic_expansion (a b c d : ℚ) :
    (X - C a) * (X - C b) * (X - C c) * (X - C d) =
      X ^ 4 - C (a + b + c + d) * X ^ 3 +
        C (a * b + a * c + a * d + b * c + b * d + c * d) * X ^ 2 -
        C (a * b * c + a * b * d + a * c * d + b * c * d) * X + C (a * b * c * d) := by
  simp only [map_add, map_mul]
  ring

private lemma cubic_expansion (u v w : ℚ) :
    C (4 : ℚ) * (X - C u) * (X - C v) * (X - C w) =
      C 4 * (X ^ 3 - C (u + v + w) * X ^ 2 +
        C (u * v + u * w + v * w) * X - C (u * v * w)) := by
  simp only [map_add, map_mul]
  ring

private lemma pair_squares_ne {x y : ℚ} (hadd : x + y ≠ 0) (hsub : x - y ≠ 0) :
    x ^ 2 ≠ y ^ 2 := by
  intro h
  apply mul_ne_zero hadd hsub
  linear_combination h

set_option maxHeartbeats 600000 in
private lemma rational_system {q : ℚ[X]} (hm : q.Monic) (hdeg : q.natDegree = 4)
    (hcenter : q.coeff 3 = 0) (hcard : q.roots.toFinset.card = 4)
    (hrd : RationallyDerived q) :
    ∃ x y z u v : ℚ, x ^ 2 ≠ y ^ 2 ∧ x ^ 2 ≠ z ^ 2 ∧ y ^ 2 ≠ z ^ 2 ∧
      x * y * z ≠ 0 ∧ x ^ 2 + y ^ 2 + z ^ 2 = 12 ∧
      u ^ 2 + u * v + v ^ 2 = 3 ∧ x * y * z = 4 * u * v * (u + v) := by
  have hq0 := hm.ne_zero
  have hsplit : q.Splits := hrd 0 hq0
  have hroots : q.roots.card = 4 := hsplit.natDegree_eq_card_roots.symm.trans hdeg
  obtain ⟨a, b, c, d, hfactor⟩ := Multiset.card_eq_four.mp hroots
  have hn : q.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (hcard.trans hroots.symm)
  rw [hfactor] at hn
  change (a ::ₘ b ::ₘ c ::ₘ {d}).Nodup at hn
  have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [Multiset.nodup_cons, Multiset.mem_cons, not_or, and_assoc] using hn
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hne
  have hqfac := hsplit.eq_prod_roots_of_monic hm
  rw [hfactor] at hqfac
  change q = ((X - C a) ::ₘ (X - C b) ::ₘ (X - C c) ::ₘ {X - C d}).prod at hqfac
  rw [Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_singleton] at hqfac
  have hqexp := hqfac.trans (by simpa only [mul_assoc] using quartic_expansion a b c d)
  have hsum : a + b + c + d = 0 := by
    have h := congrArg (fun p : ℚ[X] => p.coeff 3) hqexp
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    norm_num [hcenter] at h
    linarith
  have he2 : q.coeff 2 = a * b + a * c + a * d + b * c + b * d + c * d := by
    have h := congrArg (fun p : ℚ[X] => p.coeff 2) hqexp
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    norm_num at h
    exact h
  have he3 : q.coeff 1 = -(a * b * c + a * b * d + a * c * d + b * c * d) := by
    have h := congrArg (fun p : ℚ[X] => p.coeff 1) hqexp
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    norm_num at h
    linear_combination h
  have hdeg1 : q.derivative.natDegree = 3 := by simp [natDegree_derivative, hdeg]
  have hdeg2 : q.derivative.derivative.natDegree = 2 := by
    simp [natDegree_derivative, hdeg1]
  have hne1 : q.derivative ≠ 0 := by simp [derivative_eq_zero, hdeg]
  have hne2 : q.derivative.derivative ≠ 0 := by simp [derivative_eq_zero, hdeg1]
  have hsplit1 : q.derivative.Splits := hrd 1 (by simpa using hne1)
  have hsplit2 : q.derivative.derivative.Splits := by
    simpa [Function.iterate_succ_apply'] using hrd 2 (by
      simpa [Function.iterate_succ_apply'] using hne2)
  obtain ⟨u, v, w, hfactor1⟩ := Multiset.card_eq_three.mp
    (hsplit1.natDegree_eq_card_roots.symm.trans hdeg1)
  have hlead1 : q.derivative.leadingCoeff = 4 := by simp [hm.leadingCoeff, hdeg]
  have hdFac := hsplit1.eq_prod_roots
  rw [hfactor1, hlead1] at hdFac
  change q.derivative = C 4 * ((X - C u) ::ₘ (X - C v) ::ₘ {X - C w}).prod at hdFac
  rw [Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_singleton] at hdFac
  have hdExp := hdFac.trans (by simpa only [mul_assoc] using cubic_expansion u v w)
  have hsum1 : u + v + w = 0 := by
    have h := congrArg (fun p : ℚ[X] => p.coeff 2) hdExp
    simp only [coeff_derivative, coeff_C_mul, coeff_add, coeff_sub, coeff_X_pow,
      coeff_X, coeff_C] at h
    norm_num [hcenter] at h
    linarith
  have he21 : 2 * q.coeff 2 = 4 * (u * v + u * w + v * w) := by
    have h := congrArg (fun p : ℚ[X] => p.coeff 1) hdExp
    simp only [coeff_derivative, coeff_C_mul, coeff_add, coeff_sub, coeff_X_pow,
      coeff_X, coeff_C] at h
    norm_num at h
    linarith
  have he31 : q.coeff 1 = -(4 * (u * v * w)) := by
    have h := congrArg (fun p : ℚ[X] => p.coeff 0) hdExp
    simpa [coeff_derivative, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow,
      coeff_X, mul_neg, mul_assoc] using h
  have hdeg2' : q.derivative.derivative.degree ≠ 0 := by
    rw [degree_eq_natDegree hne2, hdeg2]
    decide
  obtain ⟨t, ht⟩ := hsplit2.exists_eval_eq_zero hdeg2'
  have hder2 : q.derivative.derivative = C (12 : ℚ) * X ^ 2 + C (2 * q.coeff 2) := by
    have h4 : q.coeff 4 = 1 := by rw [← hdeg, ← leadingCoeff, hm.leadingCoeff]
    ext n
    rcases n with _ | _ | _ | n
    · norm_num [coeff_derivative, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
      ring
    · norm_num [coeff_derivative, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, hcenter]
    · norm_num [coeff_derivative, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, h4]
    · have hz : q.coeff (n + 3 + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [coeff_derivative, hz]
  have hscale : q.coeff 2 = -6 * t ^ 2 := by
    rw [hder2] at ht
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at ht
    linarith
  have hdt : d = -(a + b + c) := by linarith
  have hwt : w = -(u + v) := by linarith
  have hquad : (a + b) ^ 2 + (a + c) ^ 2 + (b + c) ^ 2 = 12 * t ^ 2 := by
    rw [hdt] at he2
    linear_combination -2 * (hscale - he2)
  have hcub : u ^ 2 + u * v + v ^ 2 = 3 * t ^ 2 := by
    rw [hwt, hscale] at he21
    linear_combination he21 / 4
  have hcompat : (a + b) * (a + c) * (b + c) = 4 * u * v * (u + v) := by
    rw [hdt] at he3
    rw [hwt] at he31
    linear_combination he31 - he3
  have ht0 : t ≠ 0 := by
    intro ht0
    rw [ht0] at hquad
    have h₁ : a + b = 0 := by
      have h : (a + b) ^ 2 = 0 := by nlinarith [sq_nonneg (a + c), sq_nonneg (b + c)]
      exact sq_eq_zero_iff.mp h
    have h₂ : a + c = 0 := by
      have h : (a + c) ^ 2 = 0 := by nlinarith [sq_nonneg (a + b), sq_nonneg (b + c)]
      exact sq_eq_zero_iff.mp h
    exact hbc (by linarith)
  have huv : u * v * (u + v) ≠ 0 := by
    intro h
    have absurd (r : ℚ) (hr : r ^ 2 = 3 * t ^ 2) : False := by
      apply three_not_rat_square (r / t)
      field_simp [ht0]
      simpa only [mul_comm (t ^ 2) 3] using hr
    rcases mul_eq_zero.mp h with huv | huv
    · rcases mul_eq_zero.mp huv with hu | hv
      · exact absurd v (by simpa [hu] using hcub)
      · exact absurd u (by simpa [hv] using hcub)
    · have hv : v = -u := by linarith only [huv]
      exact absurd u (by rw [hv] at hcub; linear_combination hcub)
  have hxy : (a + b) ^ 2 ≠ (a + c) ^ 2 := pair_squares_ne
    (fun h => had (by linarith)) (fun h => hbc (by linarith))
  have hxz : (a + b) ^ 2 ≠ (b + c) ^ 2 := pair_squares_ne
    (fun h => hbd (by linarith)) (fun h => hac (by linarith))
  have hyz : (a + c) ^ 2 ≠ (b + c) ^ 2 := pair_squares_ne
    (fun h => hcd (by linarith)) (fun h => hab (by linarith))
  refine ⟨(a + b) / t, (a + c) / t, (b + c) / t, u / t, v / t,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hxy
    field_simp [ht0] at h
    exact h
  · intro h
    apply hxz
    field_simp [ht0] at h
    exact h
  · intro h
    apply hyz
    field_simp [ht0] at h
    exact h
  · intro h
    apply huv
    field_simp [ht0] at h
    exact (mul_eq_zero.mp (show 4 * (u * v * (u + v)) = 0 by
      rw [h] at hcompat
      linear_combination -hcompat)).resolve_left (by norm_num)
  · field_simp [ht0]
    linear_combination hquad
  · field_simp [ht0]
    linear_combination hcub
  · field_simp [ht0]
    linear_combination hcompat

/-- Positive constant term, expressed through the pair sums rather than polynomial coefficients. -/
def H1 : Prop :=
  ¬ ∃ x y z u v : ℚ, x ^ 2 ≠ y ^ 2 ∧ x ^ 2 ≠ z ^ 2 ∧ y ^ 2 ≠ z ^ 2 ∧
    x * y * z ≠ 0 ∧ x ^ 2 + y ^ 2 + z ^ 2 = 12 ∧ u ^ 2 + u * v + v ^ 2 = 3 ∧
    x * y * z = 4 * u * v * (u + v) ∧
    (x + y + z) * (x + y - z) * (x + z - y) * (y + z - x) < 0

/-- The remaining constant terms, including a root at zero. -/
def H2 : Prop :=
  ¬ ∃ x y z u v : ℚ, x ^ 2 ≠ y ^ 2 ∧ x ^ 2 ≠ z ^ 2 ∧ y ^ 2 ≠ z ^ 2 ∧
    x * y * z ≠ 0 ∧ x ^ 2 + y ^ 2 + z ^ 2 = 12 ∧ u ^ 2 + u * v + v ^ 2 = 3 ∧
    x * y * z = 4 * u * v * (u + v) ∧
    0 ≤ (x + y + z) * (x + y - z) * (x + z - y) * (y + z - x)

theorem main : H1 → H2 → type_of% @OMA.S_opg_quartic_rationally_derived_polynomials.main := by
  intro hpos hnonpos ⟨p, hdeg, hcard, hrd⟩
  obtain ⟨q, hm, hqdeg, hcenter, hqcard, hqrd⟩ := exists_depressed_monic hdeg hcard hrd
  obtain ⟨x, y, z, u, v, hxy, hxz, hyz, hnz, hquad, hcub, hcompat⟩ :=
    rational_system hm hqdeg hcenter hqcard hqrd
  rcases lt_or_ge ((x + y + z) * (x + y - z) * (x + z - y) * (y + z - x)) 0 with h | h
  · exact hpos ⟨x, y, z, u, v, hxy, hxz, hyz, hnz, hquad, hcub, hcompat, h⟩
  · exact hnonpos ⟨x, y, z, u, v, hxy, hxz, hyz, hnz, hquad, hcub, hcompat, h⟩

end OMA.R_opg_quartic_rationally_derived_polynomials_R2
