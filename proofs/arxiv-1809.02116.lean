import OMAStatements.S_arxiv_1809_02116

open OMA.S_arxiv_1809_02116

private lemma asComplex_nsmul (k : ℕ) (v : Values) :
    asComplex (k • v) = (asComplex v) ^ k := by
  unfold asComplex
  rw [toMul_nsmul, Units.val_pow_eq_pow_val]

private lemma asComplex_zero : asComplex (0 : Values) = 1 := by
  unfold asComplex
  simp

private lemma values_gcd_nsmul_eq_zero {v : Values} {a b : ℕ} (ha : a • v = 0) (hb : b • v = 0) :
    Nat.gcd a b • v = 0 := by
  have haz : (a : ℤ) • v = 0 := by rwa [natCast_zsmul]
  have hbz : (b : ℤ) • v = 0 := by rwa [natCast_zsmul]
  have hbez : ((Nat.gcd a b : ℕ) : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b :=
    Nat.gcd_eq_gcd_ab a b
  rw [← natCast_zsmul, hbez, add_zsmul, mul_comm (a : ℤ), mul_comm (b : ℤ),
    mul_zsmul, mul_zsmul, haz, hbz, smul_zero, smul_zero, add_zero]

private lemma exists_unique_root_pow {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : z ^ k = 1) :
    ∃! r : ℕ, r < k ∧ z = root k ^ r := by
  haveI : NeZero k := ⟨hk.ne'⟩
  have hprim : IsPrimitiveRoot (root k) k := Complex.isPrimitiveRoot_exp k hk.ne'
  obtain ⟨r, hr_lt, hr_eq⟩ := hprim.eq_pow_of_pow_eq_one hz
  refine ⟨r, ⟨hr_lt, hr_eq.symm⟩, ?_⟩
  rintro r' ⟨hr'_lt, hr'_eq⟩
  exact hprim.pow_inj hr'_lt hr_lt (hr'_eq.symm.trans hr_eq.symm)

private lemma order_generator {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    m i • generator m i = 0 := by
  ext j
  simp only [Pi.smul_apply, Pi.zero_apply, generator]
  by_cases hji : j = i
  · subst hji
    simp [Pi.single_eq_same]
  · simp [Pi.single_eq_of_ne hji]

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_02116.main := by
  intro n m hm Q
  haveI : ∀ i : Fin n, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
  have horder_z : ∀ i : Fin n, (m i : ℤ) • generator m i = 0 := fun i => by
    rw [natCast_zsmul]
    exact order_generator m i
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have h2m : (2 * m i) • Q (generator m i) = 0 := by
      calc (2 * m i) • Q (generator m i)
          = (m i) • (2 • Q (generator m i)) := by rw [mul_nsmul]
        _ = (m i) • QuadraticMap.polar Q (generator m i) (generator m i) := by
            rw [QuadraticMap.polar_self]
        _ = QuadraticMap.polar Q ((m i) • generator m i) (generator m i) := by
            rw [QuadraticMap.polar_smul_left_of_tower]
        _ = QuadraticMap.polar Q 0 (generator m i) := by rw [order_generator]
        _ = 0 := QuadraticMap.polar_zero_left Q _
    have hm2 : (m i * m i) • Q (generator m i) = 0 := by
      have hz : ((m i : ℤ) * (m i : ℤ)) • Q (generator m i) = 0 := by
        rw [← Q.map_smul, horder_z, map_zero]
      rw [← Nat.cast_mul, natCast_zsmul] at hz
      exact hz
    have hgcd : (Nat.gcd 2 (m i) * m i) • Q (generator m i) = 0 := by
      rw [← Nat.gcd_mul_right 2 (m i) (m i)]
      exact values_gcd_nsmul_eq_zero h2m hm2
    have hpow : asComplex (Q (generator m i)) ^ (Nat.gcd 2 (m i) * m i) = 1 := by
      rw [← asComplex_nsmul, hgcd, asComplex_zero]
    have hpos : 0 < Nat.gcd 2 (m i) * m i :=
      Nat.mul_pos (Nat.gcd_pos_of_pos_left (m i) (by omega)) (hm i)
    exact exists_unique_root_pow hpos hpow
  · intro i j _
    have hmi : m i • QuadraticMap.polar Q (generator m i) (generator m j) = 0 := by
      rw [← QuadraticMap.polar_smul_left_of_tower, order_generator, QuadraticMap.polar_zero_left]
    have hmj : m j • QuadraticMap.polar Q (generator m i) (generator m j) = 0 := by
      rw [← QuadraticMap.polar_smul_right_of_tower, order_generator, QuadraticMap.polar_zero_right]
    have hgcd : Nat.gcd (m i) (m j) • QuadraticMap.polar Q (generator m i) (generator m j) = 0 :=
      values_gcd_nsmul_eq_zero hmi hmj
    have hpow : asComplex (QuadraticMap.polar Q (generator m i) (generator m j)) ^
        Nat.gcd (m i) (m j) = 1 := by
      rw [← asComplex_nsmul, hgcd, asComplex_zero]
    have hpos : 0 < Nat.gcd (m i) (m j) := Nat.gcd_pos_of_pos_left (m j) (hm i)
    exact exists_unique_root_pow hpos hpow
  · intro Q' hgen hpol
    have hpol_all : ∀ i j : Fin n,
        QuadraticMap.polar Q (generator m i) (generator m j) =
        QuadraticMap.polar Q' (generator m i) (generator m j) := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hpol i j hij
      · rw [QuadraticMap.polar_self, QuadraticMap.polar_self, hgen i]
      · rw [QuadraticMap.polar_comm Q, QuadraticMap.polar_comm Q', hpol j i hji]
    have hpol_sum_right : ∀ (i : Fin n) (s : Finset (Fin n)) (c : Fin n → ℕ),
        QuadraticMap.polar Q (generator m i) (∑ j ∈ s, c j • generator m j) =
        QuadraticMap.polar Q' (generator m i) (∑ j ∈ s, c j • generator m j) := by
      intro i s c
      classical
      induction s using Finset.induction_on with
      | empty => simp [QuadraticMap.polar_zero_right]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, QuadraticMap.polar_add_right, QuadraticMap.polar_add_right,
          QuadraticMap.polar_smul_right_of_tower, QuadraticMap.polar_smul_right_of_tower,
          hpol_all i a, ih]
    have hQ_sum : ∀ (s : Finset (Fin n)) (c : Fin n → ℕ),
        Q (∑ i ∈ s, c i • generator m i) = Q' (∑ i ∈ s, c i • generator m i) := by
      intro s c
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha,
          QuadraticMap.map_add Q (c a • generator m a) (∑ i ∈ s, c i • generator m i),
          QuadraticMap.map_add Q' (c a • generator m a) (∑ i ∈ s, c i • generator m i)]
        have hQa : Q (c a • generator m a) = Q' (c a • generator m a) := by
          rw [← natCast_zsmul, Q.map_smul, Q'.map_smul, hgen a]
        have hpa : QuadraticMap.polar Q (c a • generator m a) (∑ i ∈ s, c i • generator m i) =
            QuadraticMap.polar Q' (c a • generator m a) (∑ i ∈ s, c i • generator m i) := by
          rw [QuadraticMap.polar_smul_left_of_tower, QuadraticMap.polar_smul_left_of_tower,
            hpol_sum_right a s c]
        rw [hQa, ih, hpa]
    refine QuadraticMap.ext fun x => ?_
    have hx : x = ∑ i : Fin n, (x i).val • generator m i := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [generator, Pi.single_eq_same, ZMod.natCast_zmod_val]
      · intro b _ hbj
        simp [generator, Pi.single_eq_of_ne (Ne.symm hbj)]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hx]
    exact hQ_sum Finset.univ (fun i => (x i).val)
