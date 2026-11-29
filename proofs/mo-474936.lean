import OMAStatements.S_mo_474936

open OMA.S_mo_474936 Polynomial
open scoped BigOperators Matrix

theorem OMA.solution : type_of% @OMA.S_mo_474936.main := by
  classical
  intro d A B full j singular
  let M := affinePencil A B
  let N := M.submatrix id j.succAbove
  let kerN (v : Fin d → ℂ[X]) : Prop := v ≠ 0 ∧ v ᵥ* N = 0
  let weight (v : Fin d → ℂ[X]) := ∑ i, (v i).natDegree
  have ex : ∃ n, ∃ v, kerN v ∧ weight v = n := by
    obtain ⟨v,hv,h⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr singular
    exact ⟨weight v,v,⟨hv,h⟩,rfl⟩
  obtain ⟨v,⟨hv,hN⟩,hmin⟩ := Nat.find_spec ex
  have rest (z : Fin (d+1)) (hz : z ≠ j) : (v ᵥ* M) z = 0 := by
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hz
    exact congrFun hN k
  have pointwise (z : ℂ) : (fun i => (v i).eval z) ≠ 0 := by
    intro vanished
    have split (i : Fin d) : X - C z ∣ v i := dvd_iff_isRoot.mpr (congrFun vanished i)
    choose w hw using split
    have hw0 : w ≠ 0 := by
      rintro rfl
      apply hv
      funext i
      simp [hw i]
    have hwN : w ᵥ* N = 0 := by
      funext k
      have h := congrFun hN k
      change (∑ i, v i * N i k) = 0 at h
      simp only [hw, mul_assoc, ← Finset.mul_sum] at h
      exact (mul_eq_zero.mp h).resolve_left (X_sub_C_ne_zero z)
    have less : weight w < weight v := by
      apply Finset.sum_lt_sum
      · intro i _
        by_cases h : w i = 0
        · simp [h]
        · rw [hw i, natDegree_mul (X_sub_C_ne_zero z) h, natDegree_X_sub_C]
          omega
      · obtain ⟨i,hi⟩ := Function.ne_iff.mp hw0
        exact ⟨i,Finset.mem_univ i,by
          rw [hw i, natDegree_mul (X_sub_C_ne_zero z) hi, natDegree_X_sub_C]
          omega⟩
    exact (Nat.find_min ex (hmin ▸ less)) ⟨w,⟨hw0,hwN⟩,rfl⟩
  let p := (v ᵥ* M) j
  have evaluate (z : ℂ) (k : Fin (d+1)) :
      ((v ᵥ* M) k).eval z = ((fun i => (v i).eval z) ᵥ* pencil A B 1 z) k := by
    change (evalRingHom z) (∑ i, v i * M i k) = _
    simp [M, affinePencil, pencil, Matrix.vecMul, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have inj (s t : ℂ) (h : s ≠ 0 ∨ t ≠ 0) :
      Function.Injective ((pencil A B s t).vecMul ·) := by
    exact Matrix.vecMul_injective_iff.mpr (full s t h)
  have hp (z : ℂ) : p.eval z ≠ 0 := by
    intro h
    have zero : (fun i => (v i).eval z) ᵥ* pencil A B 1 z = 0 := by
      funext k
      rw [← evaluate]
      by_cases hkj : k = j
      · simpa [hkj,p] using h
      · simp [rest k hkj]
    apply pointwise z
    apply inj 1 z (Or.inl one_ne_zero)
    simpa using zero
  have const : p = C (p.coeff 0) := by
    apply eq_C_of_natDegree_eq_zero
    by_contra h
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root p (by exact degree_ne_of_natDegree_ne h)
    exact hp z hz
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  let m := Finset.univ.sup (fun i => (v i).natDegree)
  have top : (fun i => (v i).coeff m) ≠ 0 := by
    obtain ⟨k,_,hk⟩ := Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty_iff.mpr ⟨i⟩) (fun i => (v i).natDegree)
    intro h
    have nz : v k ≠ 0 := by
      intro hk0
      have hm : m = 0 := by simpa [m,hk0] using hk
      apply hi
      ext n
      have hle : (v i).natDegree ≤ m := Finset.le_sup (s := Finset.univ) (f := fun k => (v k).natDegree) (Finset.mem_univ i)
      by_cases hn : n = 0
      · simpa [hm, hn] using congrFun h i
      · simp [coeff_eq_zero_of_natDegree_lt (show (v i).natDegree < n by omega), hn]
    exact (leadingCoeff_ne_zero.mpr nz) (by simpa [leadingCoeff, ← hk] using congrFun h k)
  have high (k : Fin (d+1)) : ((v ᵥ* M) k).coeff (m+1) = 0 := by
    by_cases h : k = j
    · rw [h]; change p.coeff (m+1) = 0; rw [const]; simp
    · simp [rest k h]
  apply top
  apply inj 0 1 (Or.inr one_ne_zero)
  funext k
  have h := high k
  change (∑ i, v i * M i k).coeff (m+1) = 0 at h
  simp only [Matrix.zero_vecMul, Pi.zero_apply]
  change (∑ i, (v i).coeff m * (0 * A i k + 1 * B i k)) = 0
  simp only [zero_mul, one_mul, zero_add]
  have vanish (i : Fin d) : (v i).coeff (m+1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (Finset.le_sup (s := Finset.univ) (f := fun k => (v k).natDegree) (Finset.mem_univ i)))
  simpa [M, affinePencil, finsetSum_coeff, coeff_add, coeff_X_mul, ← mul_assoc, coeff_mul_X, coeff_mul_C,
    vanish, mul_add] using h
