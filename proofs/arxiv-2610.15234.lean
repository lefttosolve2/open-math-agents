import OMAStatements.S_arxiv_2610_15234

namespace OMA.P_arxiv_2610_15234

open OMA.S_arxiv_2610_15234

theorem solution : type_of% @OMA.S_arxiv_2610_15234.main := by
  intro p hp a n ha
  have hprime : p.Prime := hp.out
  -- Helper: closure of {q : ℚ | ¬ p ∣ q.den} under +, -, *, integers, and 1 / d (¬ p ∣ d)!
  have hmem_add : ∀ x y : ℚ, ¬ p ∣ x.den → ¬ p ∣ y.den → ¬ p ∣ (x + y).den := fun x y hx hy hd =>
    (hprime.dvd_mul.mp (dvd_trans hd (Rat.add_den_dvd x y))).elim hx hy
  have hmem_mul : ∀ x y : ℚ, ¬ p ∣ x.den → ¬ p ∣ y.den → ¬ p ∣ (x * y).den := fun x y hx hy hd =>
    (hprime.dvd_mul.mp (dvd_trans hd (Rat.mul_den_dvd x y))).elim hx hy
  have hmem_int : ∀ m : ℤ, ¬ p ∣ (m : ℚ).den := fun m => by
    simp [hprime.not_dvd_one]
  have hmem_div : ∀ (u : ℤ) (d : ℕ), 0 < d → ¬ p ∣ d → ¬ p ∣ ((u : ℚ) / (d : ℚ)).den := by
    intro u d _ hnd hd
    have h1 : ((u : ℚ) / (d : ℚ)) = Rat.divInt u (d : ℤ) := by
      rw [Rat.divInt_eq_div, Int.cast_natCast]
    have hdvd : ((u : ℚ) / (d : ℚ)).den ∣ d := by
      rw [h1]
      exact Int.natCast_dvd_natCast.mp (Rat.den_dvd u d)
    exact hnd (dvd_trans hd hdvd)
  -- Factor n! = M * d where M = p ^ e and ¬ p ∣ d!
  let e : ℕ := n.factorial.factorization p
  let M : ℕ := p ^ e
  have hM_dvd : M ∣ n.factorial := Nat.ordProj_dvd n.factorial p
  let d : ℕ := n.factorial / M
  have hfac_eq : M * d = n.factorial := Nat.mul_div_cancel' hM_dvd
  have hd_pos : 0 < d := by
    have hfac_pos : 0 < n.factorial := Nat.factorial_pos n
    have hM_pos : 0 < M := pow_pos hprime.pos e
    exact Nat.div_pos (Nat.le_of_dvd hfac_pos hM_dvd) hM_pos
  have hnd : ¬ p ∣ d := by
    intro hpd
    have hM1 : p ^ (e + 1) ∣ n.factorial := by
      rcases hpd with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      calc n.factorial = M * d := hfac_eq.symm
        _ = p ^ e * (p * r) := by rw [hr]
        _ = p ^ (e + 1) * r := by rw [pow_succ]; ring
    have hle := (hprime.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mp hM1
    omega
  -- Since ¬ p ∣ a.den, Nat.Coprime a.den M, so pick k : ℤ with (M : ℤ) ∣ a.num - k * a.den!
  have hcop : Nat.Coprime a.den M :=
    (hprime.coprime_iff_not_dvd.mpr ha).symm.pow_right e
  have hbez : (a.den : ℤ) * Nat.gcdA a.den M + (M : ℤ) * Nat.gcdB a.den M = 1 := by
    have h := Nat.gcd_eq_gcd_ab a.den M
    rw [hcop.gcd_eq_one] at h
    exact h.symm
  let k : ℤ := a.num * Nat.gcdA a.den M
  let r : ℤ := a.num * Nat.gcdB a.den M
  have hnum_eq : a.num = (k : ℤ) * (a.den : ℤ) + (M : ℤ) * r := by
    calc a.num = a.num * 1 := (mul_one _).symm
      _ = a.num * ((a.den : ℤ) * Nat.gcdA a.den M + (M : ℤ) * Nat.gcdB a.den M) := by rw [hbez]
      _ = k * (a.den : ℤ) + (M : ℤ) * r := by dsimp only [k, r]; ring
  let t : ℚ := (r : ℚ) / (a.den : ℚ)
  have ht : ¬ p ∣ t.den := hmem_div r a.den a.pos ha
  have ha_eq : a = (k : ℚ) + (M : ℚ) * t := by
    have hden_ne : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.pos.ne'
    have hnum_q : (a.num : ℚ) = (k : ℚ) * (a.den : ℚ) + (M : ℚ) * (r : ℚ) := by
      exact_mod_cast hnum_eq
    rw [← Rat.num_div_den a, hnum_q]
    dsimp only [t]
    field_simp [hden_ne]
  -- By induction on m, ∏ i ∈ range m, (a - i) - ∏ i ∈ range m, ((k : ℚ) - i) = M * u with ¬ p ∣ u.den!
  have hprod_diff : ∀ m : ℕ, ∃ u : ℚ, ¬ p ∣ u.den ∧
      (∏ i ∈ Finset.range m, (a - (i : ℚ))) =
        (∏ i ∈ Finset.range m, ((k : ℚ) - (i : ℚ))) + (M : ℚ) * u := by
    intro m
    induction m with
    | zero =>
      exact ⟨0, by simp [hprime.not_dvd_one], by simp⟩
    | succ m ih =>
      obtain ⟨u, hu, heq⟩ := ih
      have hterm : a - (m : ℚ) = ((k : ℚ) - (m : ℚ)) + (M : ℚ) * t := by
        rw [ha_eq]; ring
      let P_k : ℚ := ∏ i ∈ Finset.range m, ((k : ℚ) - (i : ℚ))
      have hPk_int : ∃ z : ℤ, P_k = (z : ℚ) :=
        ⟨∏ i ∈ Finset.range m, (k - (i : ℤ)), by simp [P_k]⟩
      obtain ⟨z, hz⟩ := hPk_int
      have hPk_mem : ¬ p ∣ P_k.den := hz ▸ hmem_int z
      let u' : ℚ := P_k * t + u * (((k : ℚ) - (m : ℚ)) + (M : ℚ) * t)
      have hkm_mem : ¬ p ∣ ((k : ℚ) - (m : ℚ)).den := by
        rw [show (k : ℚ) - (m : ℚ) = ((k - (m : ℤ) : ℤ) : ℚ) by push_cast; ring]
        exact hmem_int _
      have hM_mem : ¬ p ∣ (M : ℚ).den := by
        rw [show (M : ℚ) = ((M : ℤ) : ℚ) by norm_cast]; exact hmem_int _
      have hu' : ¬ p ∣ u'.den :=
        hmem_add _ _ (hmem_mul _ _ hPk_mem ht)
          (hmem_mul _ _ hu (hmem_add _ _ hkm_mem (hmem_mul _ _ hM_mem ht)))
      refine ⟨u', hu', ?_⟩
      rw [Finset.prod_range_succ, Finset.prod_range_succ, heq, hterm]
      dsimp only [P_k, u']
      ring
  obtain ⟨u, hu, hprod_eq⟩ := hprod_diff n
  -- Express Ring.choose a n in terms of the product ∏ i ∈ range n, (a - i) / n!
  have hchoose_eq : ∀ x : ℚ, Ring.choose x n =
      (n.factorial : ℚ)⁻¹ * ∏ i ∈ Finset.range n, (x - (i : ℚ)) := by
    intro x
    rw [Ring.choose_eq_smul, smul_eq_mul]
    congr 1
    clear * -
    induction n with
    | zero => simp
    | succ m ih =>
      rw [descPochhammer_succ_right, Finset.prod_range_succ, Polynomial.smeval_mul,
        Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, ih]
      simp [pow_one, pow_zero, nsmul_eq_mul]
  have hchoose_int : ((Ring.choose k n : ℤ) : ℚ) = Ring.choose (k : ℚ) n := by
    exact (Ring.map_choose (Int.castRingHom ℚ) k n)
  rw [hchoose_eq a, hprod_eq, mul_add, ← hchoose_eq (k : ℚ), ← hchoose_int]
  have hterm2 : (n.factorial : ℚ)⁻¹ * ((M : ℚ) * u) = ((1 : ℚ) / (d : ℚ)) * u := by
    have hfac_q : (n.factorial : ℚ) = (M : ℚ) * (d : ℚ) := by exact_mod_cast hfac_eq.symm
    have hM_ne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero e hprime.ne_zero)
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    rw [hfac_q]
    field_simp [hM_ne, hd_ne]
  rw [hterm2]
  exact hmem_add _ _ (hmem_int (Ring.choose k n))
    (hmem_mul _ _ (hmem_div 1 d hd_pos hnd) hu)

end OMA.P_arxiv_2610_15234

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_15234.main :=
  OMA.P_arxiv_2610_15234.solution
