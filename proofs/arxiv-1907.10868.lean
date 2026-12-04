import OMAStatements.S_arxiv_1907_10868

namespace OMA.P_arxiv_1907_10868

open OMA.S_arxiv_1907_10868

private lemma m_odd (j : ℕ) : Odd (m j) := by
  induction j with
  | zero => exact ⟨0, by simp [m]⟩
  | succ k _ =>
    rw [m]
    exact Finset.prod_induction (fun l : Fin (k + 1) => 2 * m l ^ 4 + 1) Odd
      (fun _ _ ha hb => ha.mul hb) odd_one (fun l _ => ⟨m l ^ 4, by ring⟩)

private lemma term_mod_four (j : ℕ) : (2 * m j ^ 4 + 1) % 4 = 3 := by
  obtain ⟨t, ht⟩ := m_odd j
  rw [ht]
  have : 2 * (2 * t + 1) ^ 4 + 1 = 4 * (8 * t ^ 4 + 16 * t ^ 3 + 12 * t ^ 2 + 4 * t) + 3 := by
    ring
  rw [this]
  omega

private lemma term_coprime {j k : ℕ} (hjk : j < k) :
    Nat.Coprime (2 * m j ^ 4 + 1) (2 * m k ^ 4 + 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
  have hdvd_m : (2 * m j ^ 4 + 1) ∣ m (k' + 1) := by
    rw [m]
    exact Finset.dvd_prod_of_mem (fun l : Fin (k' + 1) => 2 * m l ^ 4 + 1)
      (Finset.mem_univ ⟨j, hjk⟩)
  have hdvd_pow : (2 * m j ^ 4 + 1) ∣ 2 * m (k' + 1) ^ 4 :=
    dvd_mul_of_dvd_right (dvd_pow hdvd_m (by decide)) 2
  rw [Nat.coprime_iff_gcd_eq_one]
  have h1 : Nat.gcd (2 * m j ^ 4 + 1) (2 * m (k' + 1) ^ 4 + 1) ∣ 1 := by
    have ha : Nat.gcd (2 * m j ^ 4 + 1) (2 * m (k' + 1) ^ 4 + 1) ∣ 2 * m (k' + 1) ^ 4 :=
      (Nat.gcd_dvd_left _ _).trans hdvd_pow
    have hb : Nat.gcd (2 * m j ^ 4 + 1) (2 * m (k' + 1) ^ 4 + 1) ∣ 2 * m (k' + 1) ^ 4 + 1 :=
      Nat.gcd_dvd_right _ _
    exact (Nat.dvd_add_right ha).mp hb
  exact Nat.eq_one_of_dvd_one h1

private lemma exists_prime_mod4_three_odd_val {N : ℕ} (hN : N % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ Odd (N.factorization p) := by
  have hN0 : N ≠ 0 := by omega
  by_contra h
  push Not at h
  have hprod : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
    (Nat.prod_factorization_pow_eq_self hN0).symm
  have hmod1 : (∏ p ∈ N.primeFactors, p ^ N.factorization p) % 4 = 1 := by
    have hterm : ∀ p ∈ N.primeFactors, p ^ N.factorization p % 4 = 1 := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := by
        intro h2
        subst h2
        omega
      have hp_odd : p % 2 = 1 := Nat.Prime.eq_two_or_odd hpp |>.resolve_left hp2
      have hcases : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hcases with h1 | h3
      · rw [Nat.pow_mod, h1, one_pow]
        rfl
      · have heven : Even (N.factorization p) := Nat.not_odd_iff_even.mp (h p hpp h3)
        obtain ⟨e, he⟩ := heven
        rw [he, ← two_mul, pow_mul, Nat.pow_mod, Nat.pow_mod p 2 4, h3]
        norm_num
    clear h hprod
    generalize N.primeFactors = S at hterm ⊢
    induction S using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Nat.mul_mod, hterm a (Finset.mem_insert_self a s),
        ih (fun p hp => hterm p (Finset.mem_insert_of_mem hp))]
  rw [← hprod] at hmod1
  omega

private lemma even_factorization_sq_add_sq {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) :
    ∀ n : ℕ, ∀ u v : ℕ, u ^ 2 + v ^ 2 = n → n ≠ 0 → Even (n.factorization p) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v huv hn0
    by_cases hp_dvd : p ∣ n
    · have hp_uv : p ∣ u ∧ p ∣ v := by
        have h0 : ((u : ZMod p) ^ 2 + (v : ZMod p) ^ 2) = 0 := by
          have := (ZMod.natCast_eq_zero_iff (u ^ 2 + v ^ 2) p).mpr (huv.symm ▸ hp_dvd)
          simpa using this
        have : Fact p.Prime := ⟨hp⟩
        by_cases hv : (v : ZMod p) = 0
        · have hu : (u : ZMod p) = 0 := by
            rw [hv, zero_pow two_ne_zero, add_zero] at h0
            exact eq_zero_of_pow_eq_zero h0
          exact ⟨(ZMod.natCast_eq_zero_iff u p).mp hu, (ZMod.natCast_eq_zero_iff v p).mp hv⟩
        · exfalso
          have hsq : ((u : ZMod p) * (v : ZMod p)⁻¹) ^ 2 = -1 := by
            rw [mul_pow, inv_pow]
            have hu2 : (u : ZMod p) ^ 2 = -((v : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_left h0
            rw [hu2, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hv)]
          have h4 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp ⟨(u : ZMod p) * (v : ZMod p)⁻¹, by
            simpa [sq] using hsq.symm⟩
          omega
      obtain ⟨u', rfl⟩ := hp_uv.1
      obtain ⟨v', rfl⟩ := hp_uv.2
      let n' := u' ^ 2 + v' ^ 2
      have hn_eq : n = p ^ 2 * n' := by
        rw [← huv]
        dsimp only [n']
        ring
      have hn'0 : n' ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hn_eq
        exact hn0 hn_eq
      have hn'_lt : n' < n := by
        rw [hn_eq]
        have hp2 : 1 < p ^ 2 := by nlinarith [hp.two_le]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hn'0) hp2
      have hfac : n.factorization p = 2 + n'.factorization p := by
        rw [hn_eq, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hn'0,
          Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same]
      rw [hfac]
      exact even_two.add (ih n' hn'_lt u' v' rfl hn'0)
    · rw [Nat.factorization_eq_zero_of_not_dvd hp_dvd]
      exact Even.zero

private lemma not_sum_two_rat_sq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (p : ℕ) (hp : p.Prime) (hp3 : p % 4 = 3)
    (hodd : Odd ((a * b).factorization p)) :
    ¬ ∃ x y : ℚ, (x, y) ≠ (0, 0) ∧ x ^ 2 + y ^ 2 = (a : ℚ) / (b : ℚ) := by
  rintro ⟨x, y, hxy, heq⟩
  let d : ℕ := x.den * y.den
  have hd : d ≠ 0 := mul_ne_zero x.den_nz y.den_nz
  let u : ℤ := x.num * y.den
  let v : ℤ := y.num * x.den
  have hx : x = (u : ℚ) / (d : ℚ) := by
    dsimp only [u, d]
    push_cast
    rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr y.den_nz)]
    exact (Rat.num_div_den x).symm
  have hy : y = (v : ℚ) / (d : ℚ) := by
    dsimp only [v, d]
    push_cast
    rw [mul_comm (x.den : ℚ), mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr x.den_nz)]
    exact (Rat.num_div_den y).symm
  rw [hx, hy] at heq
  have hd_q : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hb_q : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hq : (b : ℚ) * ((u : ℚ) ^ 2 + (v : ℚ) ^ 2) = (a : ℚ) * (d : ℚ) ^ 2 := by
    field_simp [hd_q, hb_q] at heq
    linarith
  have hnat : (b * u.natAbs) ^ 2 + (b * v.natAbs) ^ 2 = a * b * d ^ 2 := by
    have hint : (b : ℤ) * (u ^ 2 + v ^ 2) = (a : ℤ) * (d : ℤ) ^ 2 := by
      exact_mod_cast hq
    have hint2 : ((b : ℤ) * u) ^ 2 + ((b : ℤ) * v) ^ 2 = (a : ℤ) * (b : ℤ) * (d : ℤ) ^ 2 := by
      linear_combination (b : ℤ) * hint
    have hnat_z : (((b * u.natAbs) ^ 2 + (b * v.natAbs) ^ 2 : ℕ) : ℤ) =
        ((a * b * d ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [mul_pow, mul_pow, sq_abs, sq_abs]
      linear_combination hint2
    exact_mod_cast hnat_z
  have hne0 : a * b * d ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) (pow_ne_zero 2 hd)
  have heven : Even ((a * b * d ^ 2).factorization p) :=
    even_factorization_sq_add_sq hp hp3 (a * b * d ^ 2) (b * u.natAbs) (b * v.natAbs) hnat hne0
  have hfac : (a * b * d ^ 2).factorization p = (a * b).factorization p + 2 * d.factorization p := by
    rw [Nat.factorization_mul (mul_ne_zero ha hb) (pow_ne_zero 2 hd), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  rw [hfac] at heven
  have hodd' : Odd ((a * b).factorization p + 2 * d.factorization p) :=
    hodd.add_even (even_two_mul _)
  exact (Nat.not_odd_iff_even.mpr heven) hodd'

theorem solution : (∀ j : ℕ, ¬ ∃ x y : ℚ, (x, y) ≠ (0, 0) ∧
      x ^ 2 + y ^ 2 = ((2 * m j ^ 4 + 1 : ℕ) : ℚ)) ∧
    (∀ j k : ℕ, j ≠ k → ¬ ∃ x y : ℚ, (x, y) ≠ (0, 0) ∧
      x ^ 2 + y ^ 2 = ((2 * m j ^ 4 + 1 : ℕ) : ℚ) / ((2 * m k ^ 4 + 1 : ℕ) : ℚ)) := by
  constructor
  · intro j
    obtain ⟨p, hp, hp3, hodd⟩ := exists_prime_mod4_three_odd_val (term_mod_four j)
    have h1 := not_sum_two_rat_sq (a := 2 * m j ^ 4 + 1) (b := 1) (by omega) one_ne_zero
      p hp hp3 (by simpa using hodd)
    simpa using h1
  · intro j k hjk
    obtain ⟨p, hp, hp3, hodd⟩ := exists_prime_mod4_three_odd_val (term_mod_four j)
    have hcop : Nat.Coprime (2 * m j ^ 4 + 1) (2 * m k ^ 4 + 1) := by
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · exact term_coprime hlt
      · exact (term_coprime hgt).symm
    have hp_dvd_j : p ∣ 2 * m j ^ 4 + 1 :=
      Nat.dvd_of_factorization_pos (by rcases hodd with ⟨t, ht⟩; omega)
    have hp_ndvd_k : ¬ p ∣ 2 * m k ^ 4 + 1 := by
      intro hd
      have h1 : p ∣ Nat.gcd (2 * m j ^ 4 + 1) (2 * m k ^ 4 + 1) := Nat.dvd_gcd hp_dvd_j hd
      rw [hcop.gcd_eq_one] at h1
      exact hp.ne_one (Nat.eq_one_of_dvd_one h1)
    have hfac_prod : ((2 * m j ^ 4 + 1) * (2 * m k ^ 4 + 1)).factorization p =
        (2 * m j ^ 4 + 1).factorization p := by
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hp_ndvd_k, add_zero]
    exact not_sum_two_rat_sq (by omega) (by omega) p hp hp3 (hfac_prod ▸ hodd)

end OMA.P_arxiv_1907_10868

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_10868.main := OMA.P_arxiv_1907_10868.solution
