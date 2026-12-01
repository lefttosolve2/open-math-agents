import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R3

/-!
# Zsigmondy's theorem for `1 + q^e` (`q` odd prime, `e ≥ 3` odd)

Let `M = (Polynomial.cyclotomic (2 * e) ℤ).eval (q : ℤ)`.
1. `(q + 1) * M ∣ q^e + 1`, so `M ∣ q^e + 1` and `Odd M` (hence `2 ∤ M`).
2. Over `ℂ`, every primitive `(2 * e)`-th root of unity `ζ` has `‖q - ζ‖ ≥ q - 1 ≥ 2`,
   giving `M.natAbs ≥ 2 ^ φ(e) > e`.
3. Every prime `r ∣ M.natAbs` that divides `q^k - 1` for some `0 < k < 2 * e` is odd,
   divides `e`, and satisfies `r^2 ∤ M.natAbs` (via `(1 + t * r)^i ≡ 1 + i * t * r [MOD r^2]`).
4. If every prime factor of `M.natAbs` were non-primitive, then `M.natAbs` would be squarefree
   with all prime factors dividing `e`, forcing `M.natAbs ∣ e` and `M.natAbs ≤ e`, contradiction.
-/

section ZsigmondyOddHelpers

open Polynomial

private lemma two_pow_pred_gt (n : ℕ) (hn : 3 ≤ n) : n < 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [hsub, pow_succ]
    omega

private lemma le_pow_pred (p a : ℕ) (hp : 3 ≤ p) (ha : 1 ≤ a) : a ≤ p ^ (a - 1) := by
  induction a, ha using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [hsub, pow_succ]
    have hpos : 1 ≤ p ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
    nlinarith

private lemma prime_pow_lt_two_pow_totient (p a : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (ha : 1 ≤ a) :
    p ^ a < 2 ^ Nat.totient (p ^ a) := by
  rw [Nat.totient_prime_pow hp (by omega)]
  have h1 : p < 2 ^ (p - 1) := two_pow_pred_gt p hp3
  have h2 : a ≤ p ^ (a - 1) := le_pow_pred p a hp3 ha
  have hpow_pos : 0 < p ^ (a - 1) := Nat.pos_of_ne_zero (by positivity)
  calc
    p ^ a ≤ p ^ (p ^ (a - 1)) := Nat.pow_le_pow_right (by omega) h2
    _ < (2 ^ (p - 1)) ^ (p ^ (a - 1)) := Nat.pow_lt_pow_left h1 (by omega)
    _ = 2 ^ ((p - 1) * p ^ (a - 1)) := by rw [← pow_mul]
    _ = 2 ^ (p ^ (a - 1) * (p - 1)) := by rw [mul_comm]

private lemma odd_lt_two_pow_totient (e : ℕ) (he3 : 3 ≤ e) (heodd : Odd e) :
    e < 2 ^ Nat.totient e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    set p := e.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpe : p ∣ e := Nat.minFac_dvd e
    have hp2 : p ≠ 2 := by
      intro h2
      rw [h2] at hpe
      obtain ⟨k, hk⟩ := heodd
      omega
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    set a := e.factorization p
    have ha : 1 ≤ a := by
      have := hp.dvd_iff_one_le_factorization (by omega : e ≠ 0)
      exact this.mp hpe
    set b := ordCompl[p] e
    have he_eq : p ^ a * b = e := Nat.ordProj_mul_ordCompl_eq_self e p
    have hcop : Nat.Coprime (p ^ a) b := (Nat.coprime_ordCompl hp (by omega : e ≠ 0)).pow_left a
    have hb_pos : 0 < b := by
      apply Nat.pos_of_ne_zero
      intro hb0
      rw [hb0, mul_zero] at he_eq
      omega
    by_cases hb1 : b = 1
    · have : e = p ^ a := by rw [← he_eq, hb1, mul_one]
      rw [this]
      exact prime_pow_lt_two_pow_totient p a hp hp3 ha
    · have hb_odd : Odd b := by
        obtain ⟨k, hk⟩ := heodd
        by_contra hev
        rw [Nat.not_odd_iff_even] at hev
        obtain ⟨m, hm⟩ := hev
        have h2e : 2 ∣ e := by rw [← he_eq, hm]; exact ⟨p ^ a * m, by ring⟩
        omega
      have hb3 : 3 ≤ b := by
        obtain ⟨m, hm⟩ := hb_odd
        omega
      have hpa_ge : 2 ≤ p ^ a := by
        calc 2 ≤ p := by omega
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha
      have hb_lt : b < e := by
        rw [← he_eq]
        nlinarith
      have h1 : p ^ a < 2 ^ Nat.totient (p ^ a) := prime_pow_lt_two_pow_totient p a hp hp3 ha
      have h2 : b < 2 ^ Nat.totient b := ih b hb_lt hb3 hb_odd
      have hphi1 : 2 ≤ Nat.totient (p ^ a) := by
        rw [Nat.totient_prime_pow hp (by omega)]
        have : 1 ≤ p ^ (a - 1) := Nat.one_le_pow _ _ (by omega)
        have hp1 : 2 ≤ p - 1 := by omega
        nlinarith
      have hphi2 : 2 ≤ Nat.totient b := by
        have hpos : 0 < Nat.totient b := Nat.totient_pos.mpr hb_pos
        have hev : Even (Nat.totient b) := Nat.totient_even (by omega)
        obtain ⟨m, hm⟩ := hev
        omega
      have hsum_le : Nat.totient (p ^ a) + Nat.totient b ≤ Nat.totient (p ^ a) * Nat.totient b := by
        nlinarith
      calc
        e = p ^ a * b := he_eq.symm
        _ < 2 ^ Nat.totient (p ^ a) * 2 ^ Nat.totient b := Nat.mul_lt_mul'' h1 h2
        _ = 2 ^ (Nat.totient (p ^ a) + Nat.totient b) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (Nat.totient (p ^ a) * Nat.totient b) := Nat.pow_le_pow_right (by omega) hsum_le
        _ = 2 ^ Nat.totient (p ^ a * b) := by rw [Nat.totient_mul hcop]
        _ = 2 ^ Nat.totient e := by rw [he_eq]

private lemma cyclotomic_dvd_geom_sum (n d : ℕ) (hd : d ∣ n) (hlt : d < n) :
    cyclotomic n ℤ ∣ ∑ i ∈ Finset.range (n / d), (X ^ d : ℤ[X]) ^ i := by
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, zero_dvd_iff] at hd
    omega
  have hn_pos : 0 < n := by omega
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
  have hgeom : (X ^ d - 1 : ℤ[X]) * ∑ i ∈ Finset.range (n / d), (X ^ d : ℤ[X]) ^ i = X ^ n - 1 := by
    rw [mul_comm, geom_sum_mul, ← pow_mul, hmul]
  have hprod_n : ∏ i ∈ n.divisors, cyclotomic i ℤ = X ^ n - 1 :=
    prod_cyclotomic_eq_X_pow_sub_one hn_pos ℤ
  have hprod_d : ∏ i ∈ d.divisors, cyclotomic i ℤ = X ^ d - 1 :=
    prod_cyclotomic_eq_X_pow_sub_one hd_pos ℤ
  have hsub : d.divisors ⊆ n.divisors := Nat.divisors_subset_of_dvd (by omega) hd
  have hsplit : (∏ i ∈ d.divisors, cyclotomic i ℤ) *
      (∏ i ∈ n.divisors \ d.divisors, cyclotomic i ℤ) = X ^ n - 1 := by
    rw [mul_comm, Finset.prod_sdiff hsub, hprod_n]
  rw [hprod_d] at hsplit
  have hXd_ne : (X ^ d - 1 : ℤ[X]) ≠ 0 := by
    intro h0
    have hval := congrArg (fun P => P.eval 0) h0
    simp [zero_pow (by omega : d ≠ 0)] at hval
  have heq : ∑ i ∈ Finset.range (n / d), (X ^ d : ℤ[X]) ^ i =
      ∏ i ∈ n.divisors \ d.divisors, cyclotomic i ℤ :=
    mul_left_cancel₀ hXd_ne (hgeom.trans hsplit.symm)
  rw [heq]
  apply Finset.dvd_prod_of_mem
  rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
  exact ⟨⟨dvd_refl n, by omega⟩, fun h => by have := Nat.le_of_dvd hd_pos h.1; omega⟩

private lemma cyclotomic_two_mul_dvd_div (e : ℕ) (he3 : 3 ≤ e) (heodd : Odd e) :
    (X + 1 : ℤ[X]) * cyclotomic (2 * e) ℤ ∣ X ^ e + 1 := by
  have he_pos : 0 < e := by omega
  have h2e_pos : 0 < 2 * e := by omega
  have hprod_2e : ∏ i ∈ (2 * e).divisors, cyclotomic i ℤ = X ^ (2 * e) - 1 :=
    prod_cyclotomic_eq_X_pow_sub_one h2e_pos ℤ
  have hprod_e : ∏ i ∈ e.divisors, cyclotomic i ℤ = X ^ e - 1 :=
    prod_cyclotomic_eq_X_pow_sub_one he_pos ℤ
  have hsub : e.divisors ⊆ (2 * e).divisors :=
    Nat.divisors_subset_of_dvd (by omega) ⟨2, by ring⟩
  have hsplit : (X ^ e - 1 : ℤ[X]) * (∏ i ∈ (2 * e).divisors \ e.divisors, cyclotomic i ℤ) =
      (X ^ e - 1 : ℤ[X]) * (X ^ e + 1) := by
    calc (X ^ e - 1 : ℤ[X]) * (∏ i ∈ (2 * e).divisors \ e.divisors, cyclotomic i ℤ)
        = (∏ i ∈ (2 * e).divisors \ e.divisors, cyclotomic i ℤ) * (∏ i ∈ e.divisors, cyclotomic i ℤ) := by
            rw [hprod_e, mul_comm]
      _ = ∏ i ∈ (2 * e).divisors, cyclotomic i ℤ := Finset.prod_sdiff hsub
      _ = X ^ (2 * e) - 1 := hprod_2e
      _ = (X ^ e - 1 : ℤ[X]) * (X ^ e + 1) := by
            rw [mul_comm 2 e, pow_mul]
            ring
  have hXe_ne : (X ^ e - 1 : ℤ[X]) ≠ 0 := by
    intro h0
    have hval := congrArg (fun P => P.eval 0) h0
    simp [zero_pow (by omega : e ≠ 0)] at hval
  have heq : ∏ i ∈ (2 * e).divisors \ e.divisors, cyclotomic i ℤ = X ^ e + 1 :=
    mul_left_cancel₀ hXe_ne hsplit
  rw [← heq]
  have h2_mem : 2 ∈ (2 * e).divisors \ e.divisors := by
    rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
    refine ⟨⟨⟨e, rfl⟩, by omega⟩, fun h => ?_⟩
    obtain ⟨k, hk⟩ := heodd
    obtain ⟨m, hm⟩ := h.1
    omega
  have h2e_mem : 2 * e ∈ (2 * e).divisors \ e.divisors := by
    rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
    exact ⟨⟨dvd_refl _, by omega⟩, fun h => by have := Nat.le_of_dvd he_pos h.1; omega⟩
  have hpair_sub : ({2, 2 * e} : Finset ℕ) ⊆ (2 * e).divisors \ e.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hdvd_pair := Finset.prod_dvd_prod_of_subset _ _ (fun i => cyclotomic i ℤ) hpair_sub
  rw [Finset.prod_pair (by omega : 2 ≠ 2 * e), cyclotomic_two] at hdvd_pair
  exact hdvd_pair

private lemma eval_cyclotomic_natAbs_ge (q e : ℕ) (hq3 : 3 ≤ q) (he3 : 3 ≤ e) (heodd : Odd e) :
    2 ^ Nat.totient e ≤ ((cyclotomic (2 * e) ℤ).eval (q : ℤ)).natAbs := by
  have h2e_pos : 0 < 2 * e := by omega
  have hC : (cyclotomic (2 * e) ℂ).eval (q : ℂ) = (((cyclotomic (2 * e) ℤ).eval (q : ℤ) : ℤ) : ℂ) := by
    have hmap := Polynomial.map_cyclotomic (2 * e) (Int.castRingHom ℂ)
    rw [← hmap, Polynomial.eval_map]
    simp
  have hprod : cyclotomic (2 * e) ℂ =
      ∏ ζ ∈ primitiveRoots (2 * e) ℂ, (X - C ζ) :=
    cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp (2 * e) (by omega))
  have heval_prod : (((cyclotomic (2 * e) ℤ).eval (q : ℤ) : ℤ) : ℂ) =
      ∏ ζ ∈ primitiveRoots (2 * e) ℂ, ((q : ℂ) - ζ) := by
    rw [← hC, hprod, Polynomial.eval_prod]
    simp
  have hnorm_eq : (((cyclotomic (2 * e) ℤ).eval (q : ℤ)).natAbs : ℝ) =
      ∏ ζ ∈ primitiveRoots (2 * e) ℂ, ‖(q : ℂ) - ζ‖ := by
    have h1 := congrArg (fun z : ℂ => ‖z‖) heval_prod
    rw [Complex.norm_intCast, norm_prod] at h1
    simpa [Int.cast_abs] using h1
  have hfactor : ∀ ζ ∈ primitiveRoots (2 * e) ℂ, (2 : ℝ) ≤ ‖(q : ℂ) - ζ‖ := by
    intro ζ hζ
    have hprim : IsPrimitiveRoot ζ (2 * e) := (mem_primitiveRoots h2e_pos).mp hζ
    have hpow1 : ζ ^ (2 * e) = 1 := hprim.pow_eq_one
    have hnormζ : ‖ζ‖ = 1 := by
      have hnp : ‖ζ‖ ^ (2 * e) = 1 := by rw [← norm_pow, hpow1, norm_one]
      exact (pow_left_inj₀ (norm_nonneg ζ) zero_le_one (by omega : 2 * e ≠ 0)).mp (by simpa using hnp)
    have htri : ‖(q : ℂ)‖ - ‖ζ‖ ≤ ‖(q : ℂ) - ζ‖ := norm_sub_norm_le (q : ℂ) ζ
    rw [Complex.norm_natCast, hnormζ] at htri
    have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    linarith
  have hcard : (primitiveRoots (2 * e) ℂ).card = Nat.totient e := by
    rw [(Complex.isPrimitiveRoot_exp (2 * e) (by omega)).card_primitiveRoots]
    have hcop : Nat.Coprime 2 e := by
      obtain ⟨k, hk⟩ := heodd
      rw [Nat.coprime_two_left]
      exact ⟨k, hk⟩
    rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
  have hreal : ((2 ^ Nat.totient e : ℕ) : ℝ) ≤ (((cyclotomic (2 * e) ℤ).eval (q : ℤ)).natAbs : ℝ) := by
    rw [hnorm_eq, Nat.cast_pow, Nat.cast_ofNat, ← hcard, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by positivity) hfactor
  exact_mod_cast hreal

private lemma geom_sum_not_dvd_sq (r y : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hdiv : r ∣ y - 1) (hy : 1 ≤ y) :
    ¬ (r ^ 2 ∣ ∑ i ∈ Finset.range r, y ^ i) := by
  obtain ⟨t, ht⟩ := hdiv
  have hy_eq : y = 1 + t * r := by
    have htr : y - 1 = t * r := by rw [ht, mul_comm]
    omega
  have hpow : ∀ i : ℕ, y ^ i ≡ 1 + i * t * r [MOD r ^ 2] := by
    intro i
    induction i with
    | zero => simp [Nat.ModEq]
    | succ k ih =>
      rw [pow_succ]
      have hmul := ih.mul_right y
      have hexp : (1 + k * t * r) * y = 1 + (k + 1) * t * r + k * t * t * r ^ 2 := by
        rw [hy_eq]; ring
      rw [hexp] at hmul
      refine hmul.trans ?_
      rw [Nat.ModEq, Nat.add_mul_mod_self_right]
  have hsum : (∑ i ∈ Finset.range r, y ^ i) ≡ ∑ i ∈ Finset.range r, (1 + i * t * r) [MOD r ^ 2] := by
    have haux : ∀ n : ℕ, (∑ i ∈ Finset.range n, y ^ i) ≡
        ∑ i ∈ Finset.range n, (1 + i * t * r) [MOD r ^ 2] := by
      intro n
      induction n with
      | zero => simp [Nat.ModEq]
      | succ m ihm =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        exact ihm.add (hpow m)
    exact haux r
  have hr_odd : Odd r := hr.odd_of_ne_two hr2
  obtain ⟨m, hm⟩ := hr_odd
  have hsum_val : ∑ i ∈ Finset.range r, (1 + i * t * r) = r + m * t * r ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have h2 : ∑ i ∈ Finset.range r, i * t * r = (∑ i ∈ Finset.range r, i) * (t * r) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h2, Finset.sum_range_id, hm]
    have hcancel : (2 * m + 1) * (2 * m + 1 - 1) / 2 = (2 * m + 1) * m := by
      have hsub : 2 * m + 1 - 1 = 2 * m := by omega
      rw [hsub]
      have : (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    rw [hcancel]
    ring
  intro hdvd
  have hmod0 : (∑ i ∈ Finset.range r, y ^ i) % r ^ 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hmodr : (∑ i ∈ Finset.range r, y ^ i) % r ^ 2 = r := by
    rw [hsum, hsum_val, Nat.add_mul_mod_self_right]
    apply Nat.mod_eq_of_lt
    have hr2' : 2 ≤ r := hr.two_le
    nlinarith
  have hr_pos : 0 < r := hr.pos
  omega

end ZsigmondyOddHelpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R3.H1 := by
  intro q e hq hq2 he3 heodd
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  set M : ℤ := (Polynomial.cyclotomic (2 * e) ℤ).eval (q : ℤ)
  have hM_ge_pow : 2 ^ Nat.totient e ≤ M.natAbs := eval_cyclotomic_natAbs_ge q e hq3 he3 heodd
  have he_lt_pow : e < 2 ^ Nat.totient e := odd_lt_two_pow_totient e he3 heodd
  have he_lt_M : e < M.natAbs := lt_of_lt_of_le he_lt_pow hM_ge_pow
  have hM_pos : 0 < M.natAbs := by omega
  have hM_dvd_pair : ((q : ℤ) + 1) * M ∣ (q : ℤ) ^ e + 1 := by
    have hd := cyclotomic_two_mul_dvd_div e he3 heodd
    obtain ⟨P, hP⟩ := hd
    refine ⟨P.eval (q : ℤ), ?_⟩
    have := congrArg (fun R => R.eval (q : ℤ)) hP
    simpa [M] using this
  have hM_dvd_pow : M.natAbs ∣ 1 + q ^ e := by
    have hd1 : M ∣ (q : ℤ) ^ e + 1 := dvd_trans (dvd_mul_left M ((q : ℤ) + 1)) hM_dvd_pair
    obtain ⟨c, hc⟩ := hd1
    have hcast : ((1 + q ^ e : ℕ) : ℤ) = (q : ℤ) ^ e + 1 := by push_cast; ring
    refine ⟨c.natAbs, ?_⟩
    rw [← Int.natAbs_natCast (1 + q ^ e), hcast, hc, Int.natAbs_mul]
  have h2_ndvd_M : ¬ 2 ∣ M.natAbs := by
    have hq_odd : Odd q := hq.odd_of_ne_two hq2
    obtain ⟨K, hK⟩ := hM_dvd_pair
    have hsum_alt : ((q : ℤ) + 1) * ∑ i ∈ Finset.range e, (-1 : ℤ) ^ i * (q : ℤ) ^ i =
        (q : ℤ) ^ e + 1 := by
      have hgeom : (∑ i ∈ Finset.range e, (-(q : ℤ)) ^ i) * (-(q : ℤ) - 1) = (-(q : ℤ)) ^ e - 1 :=
        geom_sum_mul (-(q : ℤ)) e
      have hneg_pow : (-(q : ℤ)) ^ e = -((q : ℤ) ^ e) := by
        rw [heodd.neg_pow]
      have hsum_eq : ∑ i ∈ Finset.range e, (-1 : ℤ) ^ i * (q : ℤ) ^ i =
          ∑ i ∈ Finset.range e, (-(q : ℤ)) ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_pow, neg_one_mul]
      rw [hsum_eq]
      calc ((q : ℤ) + 1) * ∑ i ∈ Finset.range e, (-(q : ℤ)) ^ i
          = -((∑ i ∈ Finset.range e, (-(q : ℤ)) ^ i) * (-(q : ℤ) - 1)) := by ring
        _ = -((-(q : ℤ)) ^ e - 1) := by rw [hgeom]
        _ = -(-((q : ℤ) ^ e) - 1) := by rw [hneg_pow]
        _ = (q : ℤ) ^ e + 1 := by ring
    have hq1_ne : (q : ℤ) + 1 ≠ 0 := by omega
    have hMK : M * K = ∑ i ∈ Finset.range e, (-1 : ℤ) ^ i * (q : ℤ) ^ i := by
      apply mul_left_cancel₀ hq1_ne
      calc
        ((q : ℤ) + 1) * (M * K) = ((q : ℤ) + 1) * M * K := by ring
        _ = (q : ℤ) ^ e + 1 := hK.symm
        _ = ((q : ℤ) + 1) * ∑ i ∈ Finset.range e, (-1 : ℤ) ^ i * (q : ℤ) ^ i := hsum_alt.symm
    intro h2
    have h2Z : (2 : ℤ) ∣ M := Int.natCast_dvd.mpr h2
    have h2S : (2 : ℤ) ∣ ∑ i ∈ Finset.range e, (-1 : ℤ) ^ i * (q : ℤ) ^ i := by
      rw [← hMK]; exact dvd_mul_of_dvd_left h2Z K
    have hS_mod : ((∑ i ∈ Finset.range e, (-1 : ℤ) ^ i * (q : ℤ) ^ i : ℤ) : ZMod 2) = (e : ZMod 2) := by
      push_cast
      have hqZ : (q : ZMod 2) = 1 := by
        obtain ⟨t, ht⟩ := hq_odd
        rw [ht]; push_cast
        have : (2 : ZMod 2) = 0 := by decide
        simp [this]
      have hneg1 : (-1 : ZMod 2) = 1 := by decide
      simp [hqZ, hneg1]
    have h0 : ((∑ i ∈ Finset.range e, (-1 : ℤ) ^ i * (q : ℤ) ^ i : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2S
    rw [hS_mod] at h0
    have h2e : 2 ∣ e := (ZMod.natCast_eq_zero_iff e 2).mp h0
    obtain ⟨t, ht⟩ := heodd
    obtain ⟨s, hs⟩ := h2e
    omega
  by_contra hno
  push Not at hno
  -- Every prime factor of M.natAbs is odd, divides e, and its square does not divide M.natAbs.
  have hfac : ∀ r ∈ M.natAbs.primeFactors, r ∣ e ∧ ¬ r ^ 2 ∣ M.natAbs := by
    intro r hr
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hrd : r ∣ M.natAbs := Nat.dvd_of_mem_primeFactors hr
    have hr2 : r ≠ 2 := fun h2 => h2_ndvd_M (h2 ▸ hrd)
    have hr_pow : r ∣ 1 + q ^ e := dvd_trans hrd hM_dvd_pow
    obtain ⟨k, hk0, hklt, hrk⟩ := hno r hrp hr2 hr_pow
    -- Order of q mod r divides k and 2*e, so d < 2*e and d ∣ 2*e.
    have hq_pow_k : (q : ZMod r) ^ k = 1 := by
      have hsub : ((q ^ k - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).mpr hrk
      have h1 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
      rw [Nat.cast_sub h1] at hsub
      push_cast at hsub
      exact sub_eq_zero.mp hsub
    have hq_pow_2e : (q : ZMod r) ^ (2 * e) = 1 := by
      have h2e_div : r ∣ q ^ (2 * e) - 1 := by
        have hfac2 : q ^ (2 * e) - 1 = (q ^ e - 1) * (1 + q ^ e) := by
          have h1 : 1 ≤ q ^ e := Nat.one_le_pow e q (by omega)
          zify [h1, Nat.one_le_pow (2 * e) q (by omega)]
          ring
        rw [hfac2]
        exact dvd_mul_of_dvd_right hr_pow _
      have hsub : ((q ^ (2 * e) - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).mpr h2e_div
      rw [Nat.cast_sub (Nat.one_le_pow (2 * e) q (by omega))] at hsub
      push_cast at hsub
      exact sub_eq_zero.mp hsub
    set d := orderOf (q : ZMod r)
    have hd_dvd_k : d ∣ k := orderOf_dvd_of_pow_eq_one hq_pow_k
    have hd_dvd_2e : d ∣ 2 * e := orderOf_dvd_of_pow_eq_one hq_pow_2e
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_k hk0
    have hd_lt : d < 2 * e := lt_of_le_of_lt (Nat.le_of_dvd hk0 hd_dvd_k) hklt
    -- Show r ∣ (2 * e) / d via cyclotomic_dvd_geom_sum.
    have hr_dvd_m : r ∣ (2 * e) / d := by
      have hpoly := cyclotomic_dvd_geom_sum (2 * e) d hd_dvd_2e hd_lt
      obtain ⟨P, hP⟩ := hpoly
      have heval := congrArg (fun R => R.eval (q : ℤ)) hP
      simp only [Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_pow,
        Polynomial.eval_X] at heval
      have hrM : (r : ℤ) ∣ M := Int.natCast_dvd.mpr hrd
      have hrSum : (r : ℤ) ∣ ∑ i ∈ Finset.range ((2 * e) / d), ((q : ℤ) ^ d) ^ i := by
        rw [heval]
        exact dvd_mul_of_dvd_left hrM _
      have hmod0 : ((∑ i ∈ Finset.range ((2 * e) / d), ((q : ℤ) ^ d) ^ i : ℤ) : ZMod r) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr hrSum
      have hqd1 : (q : ZMod r) ^ d = 1 := pow_orderOf_eq_one (q : ZMod r)
      have hmodm : ((∑ i ∈ Finset.range ((2 * e) / d), ((q : ℤ) ^ d) ^ i : ℤ) : ZMod r) =
          (((2 * e) / d : ℕ) : ZMod r) := by
        push_cast
        simp [hqd1]
      rw [hmodm] at hmod0
      exact (ZMod.natCast_eq_zero_iff _ r).mp hmod0
    have hr_dvd_2e : r ∣ 2 * e := dvd_trans hr_dvd_m (Nat.div_dvd_of_dvd hd_dvd_2e)
    have hr_dvd_e : r ∣ e := by
      rcases hrp.dvd_mul.mp hr_dvd_2e with h2 | he'
      · exfalso
        have : r ≤ 2 := Nat.le_of_dvd (by omega) h2
        have := hrp.two_le
        omega
      · exact he'
    refine ⟨hr_dvd_e, ?_⟩
    -- Show ¬ r ^ 2 ∣ M.natAbs using u = (2 * e) / r.
    set u := (2 * e) / r
    have hu_dvd : u ∣ 2 * e := Nat.div_dvd_of_dvd hr_dvd_2e
    have hu_lt : u < 2 * e := Nat.div_lt_self (by omega) hrp.one_lt
    have hd_dvd_u : d ∣ u := by
      obtain ⟨w, hw⟩ := hr_dvd_m
      have h1 : d * (r * w) = 2 * e := by
        rw [← hw]
        exact Nat.mul_div_cancel' hd_dvd_2e
      have h2 : r * u = 2 * e := Nat.mul_div_cancel' hr_dvd_2e
      have h3 : r * (d * w) = r * u := by linarith
      exact ⟨w, (mul_left_cancel₀ hrp.ne_zero h3).symm⟩
    have hru_div : r ∣ q ^ u - 1 := by
      have hqu1 : (q : ZMod r) ^ u = 1 := by
        obtain ⟨w, hw⟩ := hd_dvd_u
        rw [hw, pow_mul, pow_orderOf_eq_one, one_pow]
      have hsub : ((q ^ u - 1 : ℕ) : ZMod r) = 0 := by
        rw [Nat.cast_sub (Nat.one_le_pow u q (by omega))]
        push_cast
        rw [hqu1, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ r).mp hsub
    have hpoly_u := cyclotomic_dvd_geom_sum (2 * e) u hu_dvd hu_lt
    have h2e_div_u : (2 * e) / u = r := by
      have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd (by omega) hr_dvd_2e) hrp.pos
      have hru : u * r = 2 * e := by rw [mul_comm]; exact Nat.mul_div_cancel' hr_dvd_2e
      rw [← hru, Nat.mul_div_cancel_left _ hu_pos]
    rw [h2e_div_u] at hpoly_u
    obtain ⟨P, hP⟩ := hpoly_u
    have heval := congrArg (fun R => R.eval (q : ℤ)) hP
    simp only [Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_pow,
      Polynomial.eval_X] at heval
    have hM_dvd_sum : M.natAbs ∣ ∑ i ∈ Finset.range r, (q ^ u) ^ i := by
      have hcast : ((∑ i ∈ Finset.range r, (q ^ u) ^ i : ℕ) : ℤ) =
          ∑ i ∈ Finset.range r, ((q : ℤ) ^ u) ^ i := by push_cast; rfl
      refine ⟨(P.eval (q : ℤ)).natAbs, ?_⟩
      rw [← Int.natAbs_natCast (∑ i ∈ Finset.range r, (q ^ u) ^ i), hcast, heval, Int.natAbs_mul]
    intro hr2_dvd
    have hbad : r ^ 2 ∣ ∑ i ∈ Finset.range r, (q ^ u) ^ i := dvd_trans hr2_dvd hM_dvd_sum
    exact geom_sum_not_dvd_sq r (q ^ u) hrp hr2 hru_div (Nat.one_le_pow u q (by omega)) hbad
  -- Since M.natAbs is squarefree and all its prime factors divide e, M.natAbs ∣ e.
  have hM_dvd_e : M.natAbs ∣ e := by
    rw [← Nat.factorization_le_iff_dvd (by omega) (by omega)]
    intro p
    by_cases hpM : p ∈ M.natAbs.primeFactors
    · obtain ⟨hpe, hnsq⟩ := hfac p hpM
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hpM
      have hle1 : M.natAbs.factorization p ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have h2 : 2 ≤ M.natAbs.factorization p := hgt
        have hd2 : p ^ 2 ∣ M.natAbs :=
          (hp.pow_dvd_iff_le_factorization (by omega)).mpr h2
        exact hnsq hd2
      have h1e : 1 ≤ e.factorization p := (hp.dvd_iff_one_le_factorization (by omega)).mp hpe
      omega
    · have h0 : M.natAbs.factorization p = 0 := by
        rw [Nat.mem_primeFactors] at hpM
        by_contra hne
        have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne)
        have hd : p ∣ M.natAbs := (hp.dvd_iff_one_le_factorization (by omega)).mpr (by omega)
        exact hpM ⟨hp, hd, by omega⟩
      omega
  have hM_le_e : M.natAbs ≤ e := Nat.le_of_dvd (by omega) hM_dvd_e
  omega
