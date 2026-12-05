import OMAStatements.S_arxiv_1809_02116
import Mathlib

open OMA.S_arxiv_1809_02116 in
theorem OMA.rootLemma_1809 (N : ℕ) (hN : 0 < N) (z : Values) (hz : N • z = 0) :
    ∃! r : ℕ, r < N ∧ asComplex z = root N ^ r := by
  have hp : IsPrimitiveRoot (root N) N := by
    unfold root; exact Complex.isPrimitiveRoot_exp N hN.ne'
  have hz' : (asComplex z) ^ N = 1 := by
    have h1 : asComplex (N • z) = (asComplex z) ^ N := by
      simp only [asComplex, toMul_nsmul, Units.val_pow_eq_pow_val]
    rw [← h1, hz]; simp [asComplex]
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨r, hr, he⟩ := hp.eq_pow_of_pow_eq_one hz'
  exact ⟨r, ⟨hr, he.symm⟩, fun s hs => hp.pow_inj hs.1 hr (hs.2.symm.trans he.symm)⟩

open OMA.S_arxiv_1809_02116 in
theorem OMA.genZero_1809 {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    ((m i : ℕ) : ℤ) • generator m i = 0 := by
  funext j
  simp only [generator, Pi.smul_apply, Pi.zero_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_apply, h]

open OMA.S_arxiv_1809_02116 in
theorem OMA.decomp_1809 {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) (x : CyclicProduct m) :
    x = ∑ i, (fun i => (((x i).val : ℕ) : ℤ)) i • generator m i := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  refine Finset.sum_congr rfl fun i _ => ?_
  haveI : NeZero (m i) := ⟨(hm i).ne'⟩
  funext j
  simp only [generator, Pi.smul_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_apply, h]

open OMA.S_arxiv_1809_02116 in
theorem OMA.diag_1809 {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (Q : QuadraticMap ℤ (CyclicProduct m) Values) (i : Fin n) :
    (Nat.gcd 2 (m i) * m i) • Q (generator m i) = 0 := by
  set g := generator m i
  have h1 : (m i * m i) • Q g = 0 := by
    have := Q.map_smul ((m i : ℕ) : ℤ) g
    rw [OMA.genZero_1809, QuadraticMap.map_zero] at this
    rw [← natCast_zsmul]; push_cast; exact this.symm
  have h2 : (2 * m i) • Q g = 0 := by
    have := QuadraticMap.polar_smul_left Q ((m i : ℕ) : ℤ) g g
    rw [OMA.genZero_1809, QuadraticMap.polar_zero_left, QuadraticMap.polar_self] at this
    rw [mul_nsmul, ← natCast_zsmul]; exact this.symm
  have hd : addOrderOf (Q g) ∣ Nat.gcd (2 * m i) (m i * m i) :=
    Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h2) (addOrderOf_dvd_of_nsmul_eq_zero h1)
  rw [Nat.gcd_mul_right] at hd
  exact addOrderOf_dvd_iff_nsmul_eq_zero.1 hd

open OMA.S_arxiv_1809_02116 in
theorem OMA.offdiag_1809 {n : ℕ} (m : Fin n → ℕ)
    (Q : QuadraticMap ℤ (CyclicProduct m) Values) (i j : Fin n) :
    (Nat.gcd (m i) (m j)) • QuadraticMap.polar Q (generator m i) (generator m j) = 0 := by
  have h1 : (m i) • QuadraticMap.polar Q (generator m i) (generator m j) = 0 := by
    have := QuadraticMap.polar_smul_left Q ((m i : ℕ) : ℤ) (generator m i) (generator m j)
    rw [OMA.genZero_1809, QuadraticMap.polar_zero_left] at this
    rw [← natCast_zsmul]; exact this.symm
  have h2 : (m j) • QuadraticMap.polar Q (generator m i) (generator m j) = 0 := by
    have := QuadraticMap.polar_smul_right Q ((m j : ℕ) : ℤ) (generator m i) (generator m j)
    rw [OMA.genZero_1809, QuadraticMap.polar_zero_right] at this
    rw [← natCast_zsmul]; exact this.symm
  exact addOrderOf_dvd_iff_nsmul_eq_zero.1
    (Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h1) (addOrderOf_dvd_of_nsmul_eq_zero h2))

open OMA.S_arxiv_1809_02116 in
theorem OMA.uniq_1809 {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (Q Q' : QuadraticMap ℤ (CyclicProduct m) Values)
    (hd : ∀ i, Q (generator m i) = Q' (generator m i))
    (ho : ∀ i j, i < j →
        QuadraticMap.polar Q (generator m i) (generator m j) =
        QuadraticMap.polar Q' (generator m i) (generator m j)) : Q = Q' := by
  have hall : ∀ i j, QuadraticMap.polar Q (generator m i) (generator m j) =
      QuadraticMap.polar Q' (generator m i) (generator m j) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · exact ho i j h
    · subst h; rw [QuadraticMap.polar_self, QuadraticMap.polar_self, hd]
    · rw [QuadraticMap.polar_comm Q, QuadraticMap.polar_comm Q']; exact ho j i h
  have hsym : ∀ p : Sym2 (Fin n), QuadraticMap.polarSym2 Q (p.map (generator m)) =
      QuadraticMap.polarSym2 Q' (p.map (generator m)) := by
    intro p
    induction p using Sym2.ind with
    | h i j => simp only [Sym2.map_mk, QuadraticMap.polarSym2_sym2Mk]; exact hall i j
  ext x
  rw [OMA.decomp_1809 m hm x]
  set l : Fin n → ℤ := fun i => (((x i).val : ℕ) : ℤ)
  have hf : (fun i => l i • generator m i) = l • generator m := rfl
  rw [QuadraticMap.map_sum', QuadraticMap.map_sum', hf]
  simp only [QuadraticMap.polarSym2_map_smul, hsym, QuadraticMap.map_smul, hd]

open OMA.S_arxiv_1809_02116 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_02116.main := by
  intro n m hm Q
  refine ⟨fun i => ?_, fun i j _ => ?_, fun Q' hd ho => OMA.uniq_1809 m hm Q Q' hd ho⟩
  · exact OMA.rootLemma_1809 _ (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ two_pos) (hm i)) _
      (OMA.diag_1809 m hm Q i)
  · exact OMA.rootLemma_1809 _ (Nat.gcd_pos_of_pos_left _ (hm i)) _ (OMA.offdiag_1809 m Q i j)
