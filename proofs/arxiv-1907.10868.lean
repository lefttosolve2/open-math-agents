import OMAStatements.S_arxiv_1907_10868

namespace OMA.X_arxiv_1907_10868

open OMA.S_arxiv_1907_10868

private abbrev a (j : ℕ) := 2 * m j ^ 4 + 1

private lemma m_odd (j : ℕ) : Odd (m j) := by
  cases j with
  | zero => simp [m]
  | succ j =>
      rw [m]
      have h (s : Finset (Fin (j + 1))) :
          Odd (∏ i ∈ s, (2 * m i ^ 4 + 1)) := by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
            rw [Finset.prod_insert hi]
            exact (show Odd (2 * m i ^ 4 + 1) from ⟨m i ^ 4, rfl⟩).mul ih
      exact h Finset.univ

private lemma a_mod (j : ℕ) : a j % 4 = 3 := by
  obtain ⟨r, hr⟩ := m_odd j
  have ha : a j = 4 * (8*r^4 + 16*r^3 + 12*r^2 + 4*r) + 3 := by
    change 2 * m j ^ 4 + 1 = _
    rw [hr]
    ring
  omega

private lemma a_coprime {j k : ℕ} (h : j < k) : Nat.Coprime (a j) (a k) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hd : a j ∣ m (k + 1) := by
    rw [m]
    exact Finset.dvd_prod_of_mem (fun l : Fin (k + 1) ↦ a l)
      (Finset.mem_univ ⟨j, h⟩)
  obtain ⟨b, hb⟩ := hd
  have ha : a (k + 1) = 1 + (2 * a j ^ 3 * b ^ 4) * a j := by
    change 2 * m (k + 1) ^ 4 + 1 = _
    rw [hb]
    ring
  rw [ha, Nat.coprime_add_mul_right_right]
  exact Nat.coprime_one_right (a j)

private lemma even_factorization {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hp4 : p % 4 = 3)
    {x y : ℚ} (hxy : x ^ 2 + y ^ 2 = n) : Even (n.factorization p) := by
  let c := x.den * y.den
  let u : ℤ := x.num * y.den
  let v : ℤ := y.num * x.den
  have hc : c ≠ 0 := mul_ne_zero x.den_nz y.den_nz
  have hx : x * c = u := by
    change x * (↑(x.den * y.den) : ℚ) = ↑(x.num * (y.den : ℤ))
    push_cast
    conv_lhs => arg 1; rw [← x.num_div_den]
    field_simp [x.den_nz]
  have hy : y * c = v := by
    change y * (↑(x.den * y.den) : ℚ) = ↑(y.num * (x.den : ℤ))
    push_cast
    conv_lhs => arg 1; rw [← y.num_div_den]
    field_simp [y.den_nz]
  have hrat : (↑n : ℚ) * (↑c : ℚ) ^ 2 = (u : ℚ) ^ 2 + (v : ℚ) ^ 2 := by
    rw [← hxy, ← hx, ← hy]
    ring
  have hint : (↑n : ℤ) * (↑c : ℤ) ^ 2 = u ^ 2 + v ^ 2 := by exact_mod_cast hrat
  have hnat : n * c ^ 2 = u.natAbs ^ 2 + v.natAbs ^ 2 := by
    have hnatAbs := congrArg Int.natAbs hint
    simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_add_of_nonneg (sq_nonneg u)
      (sq_nonneg v)] using hnatAbs
  by_cases hpn : p ∣ n
  · have hmem : p ∈ (n * c ^ 2).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_left hpn _, mul_ne_zero hn (pow_ne_zero _ hc)⟩
    have he := (Nat.eq_sq_add_sq_iff.mp ⟨_, _, hnat⟩) p hmem hp4
    rw [← Nat.factorization_def _ hp, Nat.factorization_mul hn (pow_ne_zero _ hc),
      Nat.factorization_pow] at he
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at he
    obtain ⟨k, hk⟩ := he
    exact even_iff_two_dvd.mpr (by omega)
  · simp [Nat.factorization_eq_zero_of_not_dvd hpn]

private lemma odd_prime_factor (j : ℕ) :
    ∃ p ∈ (a j).primeFactors, p % 4 = 3 ∧ ¬ Even ((a j).factorization p) := by
  classical
  by_contra! h
  have hf : ∀ p ∈ (a j).primeFactors, p % 4 = 3 → Even (padicValNat p (a j)) := by
    intro p hp hp4
    rw [← Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp)]
    exact h p hp hp4
  obtain ⟨x, y, hxy⟩ := Nat.eq_sq_add_sq_iff.mpr hf
  have hx : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have hmod := Nat.mod_lt x (by decide : 0 < 4)
    interval_cases x % 4 <;> decide
  have hy : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have hmod := Nat.mod_lt y (by decide : 0 < 4)
    interval_cases y % 4 <;> decide
  have hj := a_mod j
  rw [hxy, Nat.add_mod] at hj
  omega

end OMA.X_arxiv_1907_10868

open OMA.X_arxiv_1907_10868 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1907_10868.main := by
  constructor
  · rintro j ⟨x, y, _, h⟩
    obtain ⟨p, hp, hp4, hodd⟩ := odd_prime_factor j
    exact hodd (even_factorization (by unfold a; omega) (Nat.prime_of_mem_primeFactors hp) hp4 h)
  · rintro j k hjk ⟨x, y, _, h⟩
    have hcop : Nat.Coprime (a j) (a k) := by
      rcases lt_or_gt_of_ne hjk with hlt | hlt
      · exact a_coprime hlt
      · exact (a_coprime hlt).symm
    have hj : a j ≠ 0 := by unfold a; omega
    have hk : a k ≠ 0 := by unfold a; omega
    have hq : (↑(a k) : ℚ) ≠ 0 := by exact_mod_cast hk
    have hs : (x * (a k : ℚ)) ^ 2 + (y * (a k : ℚ)) ^ 2 = (↑(a j * a k) : ℚ) := by
      calc
        _ = (x ^ 2 + y ^ 2) * (a k : ℚ) ^ 2 := by ring
        _ = (↑(a j) : ℚ) / (a k : ℚ) * (a k : ℚ) ^ 2 := congrArg (· * (a k : ℚ) ^ 2) h
        _ = _ := by push_cast; field_simp
    obtain ⟨p, hp, hp4, hodd⟩ := odd_prime_factor j
    have hnd : ¬ p ∣ a k := by
      intro hd
      have hdg := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hd
      rw [hcop.gcd_eq_one] at hdg
      exact (Nat.prime_of_mem_primeFactors hp).ne_one (Nat.dvd_one.mp hdg)
    have he := even_factorization (mul_ne_zero hj hk) (Nat.prime_of_mem_primeFactors hp) hp4 hs
    rw [Nat.factorization_mul hj hk, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd,
      add_zero] at he
    exact hodd he
