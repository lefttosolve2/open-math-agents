import OMAStatements.S_arxiv_1809_02116

namespace OMA.S_arxiv_1809_02116

private lemma asComplex_zero : asComplex 0 = 1 := rfl

private lemma asComplex_add (x y : Values) :
    asComplex (x + y) = asComplex x * asComplex y := by
  simp [asComplex, toMul_add]

private lemma asComplex_nsmul (k : ℕ) (x : Values) :
    asComplex (k • x) = asComplex x ^ k := by
  induction k with
  | zero => simp [asComplex_zero]
  | succ k ih =>
    rw [succ_nsmul, asComplex_add, ih, pow_succ]

private lemma gcd_nsmul_eq_zero {a b : ℕ} {z : Values}
    (ha : a • z = 0) (hb : b • z = 0) :
    Nat.gcd a b • z = 0 := by
  have haZ : (a : ℤ) • z = 0 := by rwa [natCast_zsmul]
  have hbZ : (b : ℤ) • z = 0 := by rwa [natCast_zsmul]
  rw [← natCast_zsmul, Nat.gcd_eq_gcd_ab a b, add_zsmul,
    mul_comm (a : ℤ) (Nat.gcdA a b), mul_comm (b : ℤ) (Nat.gcdB a b),
    mul_zsmul, mul_zsmul, haZ, hbZ, zsmul_zero, zsmul_zero, add_zero]

private lemma exists_unique_root_pow {k : ℕ} (hk : 0 < k) {w : ℂ} (hw : w ^ k = 1) :
    ∃! r : ℕ, r < k ∧ w = root k ^ r := by
  have hnorm : ‖w‖ = 1 := by
    have h1 : ‖w‖ ^ k = 1 := by
      rw [← norm_pow, hw, norm_one]
    have hnn : 0 ≤ ‖w‖ := norm_nonneg w
    nlinarith [(pow_eq_one_iff_of_nonneg hnn hk.ne').mp h1]
  have hw_exp : w = Complex.exp (↑w.arg * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hnorm, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hexp1 : Complex.exp ((k : ℂ) * (↑w.arg * Complex.I)) = 1 := by
    rw [Complex.exp_nat_mul, ← hw_exp, hw]
  rcases Complex.exp_eq_one_iff.mp hexp1 with ⟨m, hm⟩
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    apply mul_ne_zero
    · exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    · exact Complex.I_ne_zero
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have harg : (↑w.arg : ℂ) * Complex.I = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / k) := by
    apply mul_left_cancel₀ hkC
    calc
      (k : ℂ) * (↑w.arg * Complex.I) = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
      _ = (k : ℂ) * ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / k)) := by
          field_simp [hkC]
  let r : ℕ := (m % (k : ℤ)).toNat
  have hr_lt : r < k := by
    have hmod_nn : 0 ≤ m % (k : ℤ) := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hk.ne')
    have hmod_lt : m % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hk)
    omega
  have hr_eq : w = root k ^ r := by
    have hmod_nn : 0 ≤ m % (k : ℤ) := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hk.ne')
    have hdiv : (m : ℤ) = (k : ℤ) * (m / (k : ℤ)) + (r : ℤ) := by
      have h1 := Int.mul_ediv_add_emod m (k : ℤ)
      have hrZ : (r : ℤ) = m % (k : ℤ) := Int.toNat_of_nonneg hmod_nn
      linarith
    rw [hw_exp, harg, root, ← Complex.exp_nat_mul]
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨m / (k : ℤ), ?_⟩
    have hdivC : (m : ℂ) = (k : ℂ) * ((m / (k : ℤ) : ℤ) : ℂ) + (r : ℂ) := by
      exact_mod_cast hdiv
    rw [hdivC]
    field_simp [hkC]
    ring
  refine ⟨r, ⟨hr_lt, hr_eq⟩, ?_⟩
  rintro r' ⟨hr'_lt, hr'_eq⟩
  have hpow : root k ^ r' = root k ^ r := hr'_eq.symm.trans hr_eq
  rw [root, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int] at hpow
  rcases hpow with ⟨q, hq⟩
  have hqC : ((r' : ℤ) : ℂ) = ((r : ℤ) : ℂ) + ((q : ℤ) : ℂ) * (k : ℂ) := by
    apply mul_right_cancel₀ (div_ne_zero hpi hkC)
    calc
      ((r' : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / k)
        = (r' : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / k) := by push_cast; rfl
      _ = (r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / k) +
          (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hq
      _ = (((r : ℤ) : ℂ) + ((q : ℤ) : ℂ) * (k : ℂ)) *
          (2 * (Real.pi : ℂ) * Complex.I / k) := by
          push_cast
          field_simp [hkC]
  have hqZ : (r' : ℤ) = (r : ℤ) + q * (k : ℤ) := by
    exact_mod_cast hqC
  have hq0 : q = 0 := by
    nlinarith
  rw [hq0, zero_mul, add_zero] at hqZ
  exact Int.ofNat.inj hqZ

private lemma order_generator {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    (m i) • generator m i = 0 := by
  ext j
  simp only [Pi.smul_apply, generator, Pi.zero_apply]
  by_cases h : j = i
  · subst h
    simp [Pi.single_eq_same]
  · simp [Pi.single_eq_of_ne h]

private lemma polar_self_eq_two_nsmul {n : ℕ} {m : Fin n → ℕ}
    (Q : QuadraticMap ℤ (CyclicProduct m) Values) (x : CyclicProduct m) :
    QuadraticMap.polar Q x x = (2 : ℕ) • Q x := by
  have h2 : x + x = (2 : ℤ) • x := (two_zsmul x).symm
  have hQ2 : Q ((2 : ℤ) • x) = (4 : ℤ) • Q x := by
    rw [QuadraticMap.map_smul]
    norm_num
  rw [QuadraticMap.polar, h2, hQ2]
  have h4 : (4 : ℤ) • Q x = (2 : ℕ) • Q x + Q x + Q x := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, natCast_zsmul,
      show (4 : ℕ) = 2 + 1 + 1 by rfl, add_nsmul, add_nsmul, one_nsmul]
  rw [h4]
  abel

private lemma cyclic_eq_sum_generators {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (x : CyclicProduct m) :
    x = ∑ i : Fin n, ((x i).val : ℤ) • generator m i := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, generator]
  rw [Finset.sum_eq_single j]
  · have : NeZero (m j) := ⟨(hm j).ne'⟩
    simp [Pi.single_eq_same]
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij.symm]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

end OMA.S_arxiv_1809_02116

open OMA.S_arxiv_1809_02116 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_02116.main := by
  intro n m hm Q
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hk : 0 < Nat.gcd 2 (m i) * m i :=
      Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (by norm_num)) (hm i)
    have h1 : (m i * m i) • Q (generator m i) = 0 := by
      have h0 := QuadraticMap.map_smul Q (m i : ℤ) (generator m i)
      rw [natCast_zsmul, order_generator, map_zero] at h0
      have hcast : ((m i * m i : ℕ) : ℤ) = (m i : ℤ) * (m i : ℤ) := by push_cast; rfl
      rw [← natCast_zsmul, hcast]
      exact h0.symm
    have h2 : (2 * m i) • Q (generator m i) = 0 := by
      have hp : (m i : ℤ) • QuadraticMap.polar Q (generator m i) (generator m i) = 0 := by
        rw [← QuadraticMap.polarBilin_apply_apply, ← map_smul,
          natCast_zsmul, order_generator, map_zero]
      rw [polar_self_eq_two_nsmul, natCast_zsmul, ← mul_nsmul', mul_comm] at hp
      exact hp
    have hgcd : (Nat.gcd 2 (m i) * m i) • Q (generator m i) = 0 := by
      rw [← Nat.gcd_mul_right 2 (m i) (m i)]
      exact gcd_nsmul_eq_zero h2 h1
    have hpow : asComplex (Q (generator m i)) ^ (Nat.gcd 2 (m i) * m i) = 1 := by
      rw [← asComplex_nsmul, hgcd, asComplex_zero]
    exact exists_unique_root_pow hk hpow
  · intro i j _
    have hk : 0 < Nat.gcd (m i) (m j) := Nat.gcd_pos_of_pos_left _ (hm i)
    have hi : (m i) • QuadraticMap.polar Q (generator m i) (generator m j) = 0 := by
      rw [QuadraticMap.polar_comm, ← natCast_zsmul, ← QuadraticMap.polarBilin_apply_apply,
        ← map_smul, natCast_zsmul, order_generator, map_zero]
    have hj : (m j) • QuadraticMap.polar Q (generator m i) (generator m j) = 0 := by
      rw [← natCast_zsmul, ← QuadraticMap.polarBilin_apply_apply, ← map_smul,
        natCast_zsmul, order_generator, map_zero]
    have hgcd : Nat.gcd (m i) (m j) • QuadraticMap.polar Q (generator m i) (generator m j) = 0 :=
      gcd_nsmul_eq_zero hi hj
    have hpow : asComplex (QuadraticMap.polar Q (generator m i) (generator m j)) ^
        Nat.gcd (m i) (m j) = 1 := by
      rw [← asComplex_nsmul, hgcd, asComplex_zero]
    exact exists_unique_root_pow hk hpow
  · intro Q' hgen hpol
    have hpol_all : ∀ i j,
        QuadraticMap.polar Q (generator m i) (generator m j) =
        QuadraticMap.polar Q' (generator m i) (generator m j) := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hpol i j hij
      · rw [polar_self_eq_two_nsmul, polar_self_eq_two_nsmul, hgen]
      · rw [QuadraticMap.polar_comm, QuadraticMap.polar_comm Q', hpol j i hji]
    have hpol_eq : ∀ x y : CyclicProduct m,
        QuadraticMap.polar Q x y = QuadraticMap.polar Q' x y := by
      intro x y
      rw [cyclic_eq_sum_generators m hm x, cyclic_eq_sum_generators m hm y]
      rw [← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        QuadraticMap.polarBilin_apply_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpol_all j i]
    apply QuadraticMap.ext
    intro x
    rw [cyclic_eq_sum_generators m hm x]
    have hsub : ∀ (s : Finset (Fin n)) (a : Fin n → ℤ),
        Q (∑ i ∈ s, a i • generator m i) = Q' (∑ i ∈ s, a i • generator m i) := by
      intro s a
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        have hadd : ∀ (R : QuadraticMap ℤ (CyclicProduct m) Values) (u v : CyclicProduct m),
            R (u + v) = R u + R v + QuadraticMap.polar R u v := by
          intro R u v
          rw [QuadraticMap.polar]
          abel
        rw [hadd Q, hadd Q', QuadraticMap.map_smul, QuadraticMap.map_smul,
          hgen i, ih, hpol_eq]
    exact hsub Finset.univ (fun i => ((x i).val : ℤ))
