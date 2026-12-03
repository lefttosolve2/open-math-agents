import OMAStatements.S_arxiv_1809_02116

namespace OMA.X_arxiv_1809_02116

open OMA.S_arxiv_1809_02116

theorem single_eq {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) (x : CyclicProduct m) (j : Fin n) :
    Pi.single j (x j) = (x j).val • generator m j := by
  ext k
  by_cases h : k = j
  · subst h
    have : NeZero (m k) := ⟨(hm k).ne'⟩
    simp [generator]
  · simp [generator, Pi.single_apply, h]

theorem decomp {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) (x : CyclicProduct m) :
    x = ∑ j, (x j).val • generator m j := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  exact Finset.sum_congr rfl fun j _ => single_eq m hm x j

theorem gen_smul {n : ℕ} (m : Fin n → ℕ) (i : Fin n) : (m i) • generator m i = 0 := by
  ext k
  by_cases h : k = i
  · subst h
    simp [generator]
  · simp [generator, Pi.single_apply, h]

theorem asComplex_pow (z : Values) (N : ℕ) : asComplex (N • z) = asComplex z ^ N := by
  simp [asComplex, toMul_nsmul]

theorem unique_root (z : Values) (N : ℕ) (hN : 0 < N) (hz : N • z = 0) :
    ∃! r : ℕ, r < N ∧ asComplex z = root N ^ r := by
  have hprim : IsPrimitiveRoot (root N) N := Complex.isPrimitiveRoot_exp N hN.ne'
  haveI : NeZero N := ⟨hN.ne'⟩
  have h1 : asComplex z ^ N = 1 := by
    rw [← asComplex_pow, hz]
    simp [asComplex]
  obtain ⟨r, hr, hr'⟩ := hprim.eq_pow_of_pow_eq_one h1
  refine ⟨r, ⟨hr, hr'.symm⟩, fun r' ⟨h1', h2'⟩ => hprim.pow_inj h1' hr (h2'.symm.trans hr'.symm)⟩

theorem gcd_smul {N : Type*} [AddCommGroup N] (a b : ℕ) (v : N) (ha : a • v = 0)
    (hb : b • v = 0) : (Nat.gcd a b) • v = 0 := by
  have h1 : addOrderOf v ∣ a := addOrderOf_dvd_of_nsmul_eq_zero ha
  have h2 : addOrderOf v ∣ b := addOrderOf_dvd_of_nsmul_eq_zero hb
  exact addOrderOf_dvd_iff_nsmul_eq_zero.1 (Nat.dvd_gcd h1 h2)

theorem X_main : ∀ (n : ℕ) (m : Fin n → ℕ), (∀ i, 0 < m i) →
    ∀ Q : QuadraticMap ℤ (CyclicProduct m) Values,
    (∀ i, ∃! r : ℕ, r < Nat.gcd 2 (m i) * m i ∧
      asComplex (Q (generator m i)) = root (Nat.gcd 2 (m i) * m i) ^ r) ∧
    (∀ i j, i < j → ∃! r : ℕ, r < Nat.gcd (m i) (m j) ∧
      asComplex (QuadraticMap.polar Q (generator m i) (generator m j)) =
        root (Nat.gcd (m i) (m j)) ^ r) ∧
    (∀ Q' : QuadraticMap ℤ (CyclicProduct m) Values,
      (∀ i, Q (generator m i) = Q' (generator m i)) →
      (∀ i j, i < j →
        QuadraticMap.polar Q (generator m i) (generator m j) =
        QuadraticMap.polar Q' (generator m i) (generator m j)) → Q = Q') := by
  intro n m hm Q
  refine ⟨fun i => ?_, fun i j _ => ?_, fun Q' h1 h2 => ?_⟩
  · apply unique_root _ _ (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ two_pos) (hm i))
    have ha : (m i * m i) • Q (generator m i) = 0 := by
      have := Q.map_smul ((m i : ℤ)) (generator m i)
      rw [natCast_zsmul, gen_smul, QuadraticMap.map_zero] at this
      rw [← natCast_zsmul, Nat.cast_mul]
      exact this.symm
    have hb : (2 * m i) • Q (generator m i) = 0 := by
      have := QuadraticMap.polar_smul_left (Q := Q) ((m i : ℤ)) (generator m i) (generator m i)
      rw [natCast_zsmul, gen_smul, QuadraticMap.polar_zero_left, QuadraticMap.polar_self] at this
      calc (2 * m i) • Q (generator m i) = (m i) • (2 • Q (generator m i)) := by
            rw [mul_comm, mul_nsmul]
            exact smul_comm _ _ _
        _ = ((m i : ℤ)) • (2 • Q (generator m i)) := by rw [natCast_zsmul]
        _ = 0 := this.symm
    have := gcd_smul _ _ _ hb ha
    rwa [Nat.gcd_mul_right] at this
  · apply unique_root _ _ (Nat.gcd_pos_of_pos_left _ (hm i))
    apply gcd_smul
    · have := QuadraticMap.polar_smul_left (Q := Q) ((m i : ℤ)) (generator m i) (generator m j)
      rw [natCast_zsmul, gen_smul, QuadraticMap.polar_zero_left] at this
      rw [← natCast_zsmul]
      exact this.symm
    · have := QuadraticMap.polar_smul_right (Q := Q) ((m j : ℤ)) (generator m i) (generator m j)
      rw [natCast_zsmul, gen_smul, QuadraticMap.polar_zero_right] at this
      rw [← natCast_zsmul]
      exact this.symm
  · -- the difference of the two polar forms vanishes
    have hgg : ∀ i j, QuadraticMap.polar Q (generator m i) (generator m j) =
        QuadraticMap.polar Q' (generator m i) (generator m j) := by
      intro i j
      rcases lt_trichotomy i j with h | h | h
      · exact h2 i j h
      · subst h
        rw [QuadraticMap.polar_self, QuadraticMap.polar_self, h1]
      · rw [QuadraticMap.polar_comm, h2 j i h, QuadraticMap.polar_comm]
    have hB : QuadraticMap.polarBilin Q = QuadraticMap.polarBilin Q' := by
      refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
      rw [decomp m hm x, decomp m hm y]
      simp only [map_sum, map_nsmul, LinearMap.sum_apply, LinearMap.smul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply, hgg]
    have hadd : ∀ x y, Q (x + y) - Q' (x + y) = (Q x - Q' x) + (Q y - Q' y) := by
      intro x y
      have := congrArg (fun B => B x y) hB
      simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar] at this
      calc Q (x + y) - Q' (x + y) = (Q (x + y) - Q x - Q y) - (Q' (x + y) - Q' x - Q' y) +
            (Q x - Q' x) + (Q y - Q' y) := by abel
        _ = (Q x - Q' x) + (Q y - Q' y) := by rw [this]; abel
    let f : CyclicProduct m →+ Values :=
      AddMonoidHom.mk' (fun x => Q x - Q' x) hadd
    refine QuadraticMap.ext fun x => ?_
    have hf : f x = 0 := by
      rw [decomp m hm x, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_nsmul]
      show (x j).val • (Q (generator m j) - Q' (generator m j)) = 0
      rw [h1, sub_self, smul_zero]
    exact sub_eq_zero.1 hf

end OMA.X_arxiv_1809_02116

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_02116.main := OMA.X_arxiv_1809_02116.X_main
