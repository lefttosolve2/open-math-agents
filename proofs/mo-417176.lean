import OMAStatements.S_mo_417176

open OMA.S_mo_417176

private theorem isSu_zero {ι : Type} [Fintype ι] : IsSu (0 : Matrix ι ι ℂ) := by
  refine ⟨?_, Matrix.trace_zero ι ℂ⟩
  rw [Matrix.conjTranspose_zero, neg_zero]

private theorem isSu_add {ι : Type} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : IsSu A) (hB : IsSu B) : IsSu (A + B) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_add, hA.1, hB.1, neg_add]
  · rw [Matrix.trace_add, hA.2, hB.2, add_zero]

private theorem isSu_smul {ι : Type} [Fintype ι] (r : ℝ) {A : Matrix ι ι ℂ}
    (hA : IsSu A) : IsSu ((r : ℂ) • A) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.1, smul_neg]
  · rw [Matrix.trace_smul, hA.2, smul_zero]

private theorem isSu_comm {ι : Type} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : IsSu A) (hB : IsSu B) : IsSu (matComm A B) := by
  unfold matComm
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hA.1, hB.1, neg_mul_neg, neg_mul_neg, neg_sub]
  · rw [Matrix.trace_sub, Matrix.trace_mul_comm B A, sub_self]

private theorem isSu_subalgebra (ι : Type) [Fintype ι] :
    IsRealLieSubalgebraSu (IsSu (ι := ι)) :=
  ⟨fun _ h => h, isSu_zero, fun _ _ => isSu_add, fun r _ => isSu_smul r, fun _ _ => isSu_comm⟩

private theorem cartan_comm {ι : Type} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : IsCartanSu A) (hB : IsCartanSu B) : matComm A B = 0 := by
  ext i j
  simp only [matComm, Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply]
  have h1 : ∑ k : ι, A i k * B k j = ∑ k : ι, B i k * A k j := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hik : i = k
    · subst hik
      by_cases hij : i = j
      · subst hij; ring
      · rw [hB.2 i j hij, hA.2 i j hij, mul_zero, mul_zero]
    · rw [hA.2 i k hik, hB.2 i k hik, zero_mul, zero_mul]
  rw [h1, sub_self]

private theorem cartan_subalgebra (ι : Type) [Fintype ι] :
    IsRealLieSubalgebraSu (IsCartanSu (ι := ι)) := by
  refine ⟨fun _ h => h.1, ⟨isSu_zero, fun _ _ _ => rfl⟩, ?_, ?_, ?_⟩
  · intro A B hA hB
    refine ⟨isSu_add hA.1 hB.1, fun i j hij => ?_⟩
    simp [hA.2 i j hij, hB.2 i j hij]
  · intro r A hA
    refine ⟨isSu_smul r hA.1, fun i j hij => ?_⟩
    simp [hA.2 i j hij]
  · intro A B hA hB
    rw [cartan_comm hA hB]
    exact ⟨isSu_zero, fun _ _ _ => rfl⟩

private theorem cartan_maximal {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (hB : IsSu B)
    (hcomm : ∀ A : Matrix ι ι ℂ, IsCartanSu A → matComm A B = 0) :
    IsCartanSu B := by
  refine ⟨hB, fun i j hij => ?_⟩
  let D : Matrix ι ι ℂ := Matrix.of fun p q =>
    if p = q then (if p = i then Complex.I else if p = j then -Complex.I else 0) else 0
  have hD_diag : ∀ p q, p ≠ q → D p q = 0 := by
    intro p q hpq
    simp [D, hpq]
  have hD_su : IsSu D := by
    refine ⟨?_, ?_⟩
    · ext p q
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, D, Matrix.of_apply]
      by_cases hpq : p = q
      · subst hpq
        simp only [ite_true]
        by_cases hpi : p = i
        · subst hpi; simp
        · by_cases hpj : p = j
          · subst hpj; simp [hpi]
          · simp [hpi, hpj]
      · have hqp : q ≠ p := fun h => hpq h.symm
        simp [hpq, hqp]
    · simp only [Matrix.trace, Matrix.diag_apply, D, Matrix.of_apply, ite_true]
      have hsplit : ∑ x : ι, (if x = i then Complex.I else if x = j then -Complex.I else 0) =
          (∑ x : ι, if x = i then Complex.I else (0 : ℂ)) +
          (∑ x : ι, if x = j then -Complex.I else (0 : ℂ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hxi : x = i
        · subst hxi; simp [hij]
        · by_cases hxj : x = j
          · subst hxj; simp [hxi]
          · simp [hxi, hxj]
      rw [hsplit, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp
  have h0 : (matComm D B) i j = 0 := congrFun (congrFun (hcomm D ⟨hD_su, hD_diag⟩) i) j
  simp only [matComm, Matrix.sub_apply, Matrix.mul_apply] at h0
  have hDB : ∑ k : ι, D i k * B k j = Complex.I * B i j := by
    have hsum : ∑ k : ι, D i k * B k j = ∑ k : ι, if i = k then Complex.I * B k j else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hik : i = k
      · subst hik; simp [D]
      · simp [D, hik]
    rw [hsum, Finset.sum_ite_eq]
    simp
  have hBD : ∑ k : ι, B i k * D k j = B i j * (-Complex.I) := by
    have hsum : ∑ k : ι, B i k * D k j = ∑ k : ι, if k = j then B i k * (-Complex.I) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hkj : k = j
      · subst hkj; simp [D, hij.symm]
      · simp [D, hkj]
    rw [hsum, Finset.sum_ite_eq']
    simp
  rw [hDB, hBD] at h0
  have h2I : (2 * Complex.I) * B i j = 0 := by
    calc
      (2 * Complex.I) * B i j = Complex.I * B i j - B i j * (-Complex.I) := by ring
      _ = 0 := h0
  have hne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  exact (mul_eq_zero.mp h2I).resolve_left hne

private theorem sum_im_zero {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℂ)
    (hf : ∀ k, (f k).im = 0) : (∑ k ∈ s, f k).im = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Complex.add_im, hf a, ih, add_zero]

private theorem isSo_to_isSu {ι : Type} [Fintype ι] {A : Matrix ι ι ℂ} (hA : IsSo A) :
    IsSu A := by
  refine ⟨?_, ?_⟩
  · ext i j
    have htr : A j i = -A i j := congrFun (congrFun hA.1 i) j
    have him1 : (A j i).im = 0 := hA.2 j i
    have him2 : (A i j).im = 0 := hA.2 i j
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def]
    apply Complex.ext
    · simp [htr]
    · simp [him1, him2]
  · simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hdiag : A i i = -A i i := congrFun (congrFun hA.1 i) i
    have h2 : (2 : ℂ) * A i i = 0 := by
      calc
        (2 : ℂ) * A i i = A i i - (-A i i) := by ring
        _ = A i i - A i i := by rw [← hdiag]
        _ = 0 := sub_self _
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private theorem isSo_subalgebra (ι : Type) [Fintype ι] [DecidableEq ι] :
    IsRealLieSubalgebraSu (IsSo (ι := ι)) := by
  refine ⟨fun _ => isSo_to_isSu, ?_, ?_, ?_, ?_⟩
  · exact ⟨by rw [Matrix.transpose_zero, neg_zero], fun _ _ => rfl⟩
  · intro A B hA hB
    refine ⟨by rw [Matrix.transpose_add, hA.1, hB.1, neg_add], fun i j => ?_⟩
    simp [hA.2 i j, hB.2 i j]
  · intro r A hA
    refine ⟨by rw [Matrix.transpose_smul, hA.1, smul_neg], fun i j => ?_⟩
    simp [hA.2 i j]
  · intro A B hA hB
    unfold matComm
    refine ⟨?_, fun i j => ?_⟩
    · rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
          hA.1, hB.1, neg_mul_neg, neg_mul_neg, neg_sub]
    · simp only [Matrix.sub_apply, Matrix.mul_apply, Complex.sub_im]
      rw [sum_im_zero Finset.univ (fun k => A i k * B k j) (fun k => by
            rw [Complex.mul_im, hA.2 i k, hB.2 k j]; ring),
          sum_im_zero Finset.univ (fun k => B i k * A k j) (fun k => by
            rw [Complex.mul_im, hB.2 i k, hA.2 k j]; ring),
          sub_self]

private theorem su2_entries {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsSu A) :
    (A 0 0).re = 0 ∧
    A 1 1 = -A 0 0 ∧
    (A 1 0).re = -(A 0 1).re ∧
    (A 1 0).im = (A 0 1).im := by
  have h00 : star (A 0 0) = -A 0 0 := congrFun (congrFun hA.1 0) 0
  have h10 : star (A 0 1) = -A 1 0 := congrFun (congrFun hA.1 1) 0
  have htr : A 0 0 + A 1 1 = 0 := by
    have ht := hA.2
    simpa [Matrix.trace, Fin.sum_univ_two] using ht
  have hre00 : (A 0 0).re = 0 := by
    have h := congrArg Complex.re h00
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h
    have h2 : (2 : ℝ) * (A 0 0).re = 0 := by
      calc
        (2 : ℝ) * (A 0 0).re = (A 0 0).re - (-(A 0 0).re) := by ring
        _ = (A 0 0).re - (A 0 0).re := by rw [← h]
        _ = 0 := sub_self _
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have h11 : A 1 1 = -A 0 0 := eq_neg_of_add_eq_zero_right htr
  have hre10 : (A 1 0).re = -(A 0 1).re := by
    have h := congrArg Complex.re h10
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h
    calc
      (A 1 0).re = -(-(A 1 0).re) := (neg_neg _).symm
      _ = -(A 0 1).re := by rw [← h]
  have him10 : (A 1 0).im = (A 0 1).im := by
    have h := congrArg Complex.im h10
    simp only [Complex.star_def, Complex.conj_im, Complex.neg_im] at h
    exact neg_inj.mp h.symm
  exact ⟨hre00, h11, hre10, him10⟩

private theorem su2_eq_zero_of_coords {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsSu A)
    (hx : (A 0 1).re = 0) (hy : (A 0 1).im = 0) (hz : (A 0 0).im = 0) : A = 0 := by
  rcases su2_entries hA with ⟨hre00, h11, hre10, him10⟩
  have hA00 : A 0 0 = 0 := Complex.ext hre00 hz
  have hA11 : A 1 1 = 0 := by rw [h11, hA00, neg_zero]
  have hA01 : A 0 1 = 0 := Complex.ext hx hy
  have hA10 : A 1 0 = 0 := Complex.ext (by simp [hre10, hx]) (by simp [him10, hy])
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hA00, hA01, hA10, hA11]

private theorem sum_three_sq_eq_zero {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hab_nn : 0 ≤ a ^ 2 + b ^ 2 := add_nonneg (sq_nonneg a) (sq_nonneg b)
  have h1 := (add_eq_zero_iff_of_nonneg hab_nn (sq_nonneg c)).mp h
  have h2 := (add_eq_zero_iff_of_nonneg (sq_nonneg a) (sq_nonneg b)).mp h1.1
  exact ⟨sq_eq_zero_iff.mp h2.1, sq_eq_zero_iff.mp h2.2, sq_eq_zero_iff.mp h1.2⟩

private theorem su2_no_2d_subalgebra (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : IsSu A) (hB : IsSu B)
    (hind : ∀ r s : ℝ, (r : ℂ) • A + (s : ℂ) • B = 0 → r = 0 ∧ s = 0) :
    ∀ r s : ℝ, matComm A B ≠ (r : ℂ) • A + (s : ℂ) • B := by
  intro r s heq
  rcases su2_entries hA with ⟨hAre00, hA11, hAre10, hAim10⟩
  rcases su2_entries hB with ⟨hBre00, hB11, hBre10, hBim10⟩
  let x₁ : ℝ := (A 0 1).re
  let y₁ : ℝ := (A 0 1).im
  let z₁ : ℝ := (A 0 0).im
  let x₂ : ℝ := (B 0 1).re
  let y₂ : ℝ := (B 0 1).im
  let z₂ : ℝ := (B 0 0).im
  have hC01_re : ((matComm A B) 0 1).re = 2 * (y₁ * z₂ - z₁ * y₂) := by
    have h01 : (matComm A B) 0 1 =
        (A 0 0 * B 0 1 + A 0 1 * (-B 0 0)) - (B 0 0 * A 0 1 + B 0 1 * (-A 0 0)) := by
      simp [matComm, Matrix.mul_apply, Fin.sum_univ_two, hA11, hB11]
    rw [h01]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
               hAre00, hBre00]
    ring
  have hC01_im : ((matComm A B) 0 1).im = 2 * (z₁ * x₂ - x₁ * z₂) := by
    have h01 : (matComm A B) 0 1 =
        (A 0 0 * B 0 1 + A 0 1 * (-B 0 0)) - (B 0 0 * A 0 1 + B 0 1 * (-A 0 0)) := by
      simp [matComm, Matrix.mul_apply, Fin.sum_univ_two, hA11, hB11]
    rw [h01]
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
               hAre00, hBre00]
    ring
  have hC00_im : ((matComm A B) 0 0).im = 2 * (x₁ * y₂ - y₁ * x₂) := by
    have h00 : (matComm A B) 0 0 =
        (A 0 0 * B 0 0 + A 0 1 * B 1 0) - (B 0 0 * A 0 0 + B 0 1 * A 1 0) := by
      simp [matComm, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h00]
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im,
               hAre00, hBre00, hAre10, hAim10, hBre10, hBim10]
    ring
  have hx3 : 2 * (y₁ * z₂ - z₁ * y₂) = r * x₁ + s * x₂ := by
    have h := congrArg Complex.re (congrFun (congrFun heq 0) 1)
    rw [hC01_re] at h
    simpa [x₁, x₂] using h
  have hy3 : 2 * (z₁ * x₂ - x₁ * z₂) = r * y₁ + s * y₂ := by
    have h := congrArg Complex.im (congrFun (congrFun heq 0) 1)
    rw [hC01_im] at h
    simpa [y₁, y₂] using h
  have hz3 : 2 * (x₁ * y₂ - y₁ * x₂) = r * z₁ + s * z₂ := by
    have h := congrArg Complex.im (congrFun (congrFun heq 0) 0)
    rw [hC00_im] at h
    simpa [z₁, z₂] using h
  have hsq : (2 * (y₁ * z₂ - z₁ * y₂)) ^ 2 + (2 * (z₁ * x₂ - x₁ * z₂)) ^ 2 +
      (2 * (x₁ * y₂ - y₁ * x₂)) ^ 2 = 0 := by
    calc
      (2 * (y₁ * z₂ - z₁ * y₂)) ^ 2 + (2 * (z₁ * x₂ - x₁ * z₂)) ^ 2 +
          (2 * (x₁ * y₂ - y₁ * x₂)) ^ 2
        = (2 * (y₁ * z₂ - z₁ * y₂)) * (r * x₁ + s * x₂) +
          (2 * (z₁ * x₂ - x₁ * z₂)) * (r * y₁ + s * y₂) +
          (2 * (x₁ * y₂ - y₁ * x₂)) * (r * z₁ + s * z₂) := by rw [← hx3, ← hy3, ← hz3]; ring
      _ = 0 := by ring
  rcases sum_three_sq_eq_zero hsq with ⟨hc1, hc2, hc3⟩
  have hcross1 : y₁ * z₂ - z₁ * y₂ = 0 := (mul_eq_zero.mp hc1).resolve_left two_ne_zero
  have hcross2 : z₁ * x₂ - x₁ * z₂ = 0 := (mul_eq_zero.mp hc2).resolve_left two_ne_zero
  have hcross3 : x₁ * y₂ - y₁ * x₂ = 0 := (mul_eq_zero.mp hc3).resolve_left two_ne_zero
  by_cases hx1 : x₁ = 0
  · by_cases hy1 : y₁ = 0
    · by_cases hz1 : z₁ = 0
      · have hA0 : A = 0 := su2_eq_zero_of_coords hA hx1 hy1 hz1
        have h10 := hind 1 0 (by simp [hA0])
        exact one_ne_zero h10.1
      · have hcomb0 : ((-z₂ : ℝ) : ℂ) • A + (z₁ : ℂ) • B = 0 := by
          apply su2_eq_zero_of_coords (isSu_add (isSu_smul (-z₂) hA) (isSu_smul z₁ hB))
          · simp only [Matrix.add_apply, Matrix.smul_apply, Complex.add_re]
            change (-z₂) * x₁ - 0 * y₁ + (z₁ * x₂ - 0 * y₂) = 0
            calc (-z₂) * x₁ - 0 * y₁ + (z₁ * x₂ - 0 * y₂) = z₁ * x₂ - x₁ * z₂ := by ring
              _ = 0 := hcross2
          · simp only [Matrix.add_apply, Matrix.smul_apply, Complex.add_im]
            change (-z₂) * y₁ + 0 * x₁ + (z₁ * y₂ + 0 * x₂) = 0
            calc (-z₂) * y₁ + 0 * x₁ + (z₁ * y₂ + 0 * x₂) = -(y₁ * z₂ - z₁ * y₂) := by ring
              _ = 0 := by rw [hcross1, neg_zero]
          · simp only [Matrix.add_apply, Matrix.smul_apply, Complex.add_im]
            change (-z₂) * z₁ + 0 * (A 0 0).re + (z₁ * z₂ + 0 * (B 0 0).re) = 0
            ring
        exact hz1 (hind (-z₂) z₁ hcomb0).2
    · have hcomb0 : ((-y₂ : ℝ) : ℂ) • A + (y₁ : ℂ) • B = 0 := by
        apply su2_eq_zero_of_coords (isSu_add (isSu_smul (-y₂) hA) (isSu_smul y₁ hB))
        · simp only [Matrix.add_apply, Matrix.smul_apply, Complex.add_re]
          change (-y₂) * x₁ - 0 * y₁ + (y₁ * x₂ - 0 * y₂) = 0
          calc (-y₂) * x₁ - 0 * y₁ + (y₁ * x₂ - 0 * y₂) = -(x₁ * y₂ - y₁ * x₂) := by ring
            _ = 0 := by rw [hcross3, neg_zero]
        · simp only [Matrix.add_apply, Matrix.smul_apply, Complex.add_im]
          change (-y₂) * y₁ + 0 * x₁ + (y₁ * y₂ + 0 * x₂) = 0
          ring
        · simp only [Matrix.add_apply, Matrix.smul_apply, Complex.add_im]
          change (-y₂) * z₁ + 0 * (A 0 0).re + (y₁ * z₂ + 0 * (B 0 0).re) = 0
          calc (-y₂) * z₁ + 0 * (A 0 0).re + (y₁ * z₂ + 0 * (B 0 0).re) = y₁ * z₂ - z₁ * y₂ := by ring
            _ = 0 := hcross1
      exact hy1 (hind (-y₂) y₁ hcomb0).2
  · have hcomb0 : ((-x₂ : ℝ) : ℂ) • A + (x₁ : ℂ) • B = 0 := by
      apply su2_eq_zero_of_coords (isSu_add (isSu_smul (-x₂) hA) (isSu_smul x₁ hB))
      · simp only [Matrix.add_apply, Matrix.smul_apply, Complex.add_re]
        change (-x₂) * x₁ - 0 * y₁ + (x₁ * x₂ - 0 * y₂) = 0
        ring
      · simp only [Matrix.add_apply, Matrix.smul_apply, Complex.add_im]
        change (-x₂) * y₁ + 0 * x₁ + (x₁ * y₂ + 0 * x₂) = 0
        calc (-x₂) * y₁ + 0 * x₁ + (x₁ * y₂ + 0 * x₂) = x₁ * y₂ - y₁ * x₂ := by ring
          _ = 0 := hcross3
      · simp only [Matrix.add_apply, Matrix.smul_apply, Complex.add_im]
        change (-x₂) * z₁ + 0 * (A 0 0).re + (x₁ * z₂ + 0 * (B 0 0).re) = 0
        calc (-x₂) * z₁ + 0 * (A 0 0).re + (x₁ * z₂ + 0 * (B 0 0).re) = -(z₁ * x₂ - x₁ * z₂) := by ring
          _ = 0 := by rw [hcross2, neg_zero]
    exact hx1 (hind (-x₂) x₁ hcomb0).2

private theorem kronLeft_isSu {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (hA : IsSu A) : IsSu (kronLeft (κ := κ) A) := by
  refine ⟨?_, ?_⟩
  · ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    have hct : star (A i₂ i₁) = -A i₁ i₂ := congrFun (congrFun hA.1 i₁) i₂
    simp only [kronLeft, Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.kroneckerMap_apply,
               Matrix.one_apply, star_mul']
    by_cases hk : k₁ = k₂
    · subst hk; simp [hct]
    · have hk' : k₂ ≠ k₁ := fun h => hk h.symm
      simp [hk, hk']
  · simp only [Matrix.trace, Matrix.diag_apply, kronLeft, Matrix.kroneckerMap_apply,
               Matrix.one_apply_eq, mul_one]
    rw [Fintype.sum_prod_type_right]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have htr : ∑ x : ι, A x x = 0 := hA.2
    rw [htr, mul_zero]

private theorem kronRight_isSu {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : Matrix κ κ ℂ) (hB : IsSu B) : IsSu (kronRight (ι := ι) B) := by
  refine ⟨?_, ?_⟩
  · ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    have hct : star (B k₂ k₁) = -B k₁ k₂ := congrFun (congrFun hB.1 k₁) k₂
    simp only [kronRight, Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.kroneckerMap_apply,
               Matrix.one_apply, star_mul']
    by_cases hi : i₁ = i₂
    · subst hi; simp [hct]
    · have hi' : i₂ ≠ i₁ := fun h => hi h.symm
      simp [hi, hi']
  · simp only [Matrix.trace, Matrix.diag_apply, kronRight, Matrix.kroneckerMap_apply,
               Matrix.one_apply_eq, one_mul]
    rw [Fintype.sum_prod_type]
    have htr : ∑ y : κ, B y y = 0 := hB.2
    simp [htr]

private theorem kronLeft_mul {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A₁ A₂ : Matrix ι ι ℂ) :
    kronLeft (κ := κ) (A₁ * A₂) = kronLeft A₁ * kronLeft A₂ := by
  unfold kronLeft
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

private theorem kronRight_mul {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B₁ B₂ : Matrix κ κ ℂ) :
    kronRight (ι := ι) (B₁ * B₂) = kronRight B₁ * kronRight B₂ := by
  unfold kronRight
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

private theorem kronLeft_sub {ι κ : Type} [DecidableEq κ]
    (A₁ A₂ : Matrix ι ι ℂ) :
    kronLeft (κ := κ) (A₁ - A₂) = kronLeft A₁ - kronLeft A₂ := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  simp [kronLeft, Matrix.kroneckerMap_apply, sub_mul]

private theorem kronRight_sub {ι κ : Type} [DecidableEq ι]
    (B₁ B₂ : Matrix κ κ ℂ) :
    kronRight (ι := ι) (B₁ - B₂) = kronRight B₁ - kronRight B₂ := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  simp [kronRight, Matrix.kroneckerMap_apply, mul_sub]

private theorem kronLeft_comm {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A₁ A₂ : Matrix ι ι ℂ) :
    kronLeft (κ := κ) (matComm A₁ A₂) = matComm (kronLeft A₁) (kronLeft A₂) := by
  unfold matComm
  rw [kronLeft_sub, kronLeft_mul, kronLeft_mul]

private theorem kronRight_comm {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B₁ B₂ : Matrix κ κ ℂ) :
    kronRight (ι := ι) (matComm B₁ B₂) = matComm (kronRight B₁) (kronRight B₂) := by
  unfold matComm
  rw [kronRight_sub, kronRight_mul, kronRight_mul]

private theorem kronLeft_inj {ι κ : Type} [DecidableEq κ] [Nonempty κ] :
    Function.Injective (kronLeft (ι := ι) (κ := κ)) := by
  intro A₁ A₂ h
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  ext i₁ i₂
  have h1 := congrFun (congrFun h (i₁, k₀)) (i₂, k₀)
  simpa [kronLeft, Matrix.kroneckerMap_apply, Matrix.one_apply_eq] using h1

private theorem kronRight_inj {ι κ : Type} [DecidableEq ι] [Nonempty ι] :
    Function.Injective (kronRight (ι := ι) (κ := κ)) := by
  intro B₁ B₂ h
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  ext k₁ k₂
  have h1 := congrFun (congrFun h (i₀, k₁)) (i₀, k₂)
  simpa [kronRight, Matrix.kroneckerMap_apply, Matrix.one_apply_eq] using h1

private theorem kron_left_right_comm {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    matComm (kronLeft A) (kronRight B) = 0 := by
  unfold matComm kronLeft kronRight
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, sub_self]

private theorem kron_triv_inter {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (_hA : IsSu A) (hB : IsSu B)
    (heq : kronLeft A = kronRight B) : A = 0 ∧ B = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hBdiag : ∀ k₁ k₂, B k₁ k₂ = A i₀ i₀ * (1 : Matrix κ κ ℂ) k₁ k₂ := by
    intro k₁ k₂
    have h := congrFun (congrFun heq (i₀, k₁)) (i₀, k₂)
    simpa [kronLeft, kronRight, Matrix.kroneckerMap_apply, Matrix.one_apply_eq] using h.symm
  have htrB : (Fintype.card κ : ℂ) * A i₀ i₀ = 0 := by
    have htr := hB.2
    simp only [Matrix.trace, Matrix.diag_apply] at htr
    have hsum : ∑ k : κ, B k k = ∑ _k : κ, A i₀ i₀ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hBdiag k k, Matrix.one_apply_eq, mul_one]
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htr
    exact htr
  have hcard : (Fintype.card κ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hAi0 : A i₀ i₀ = 0 := (mul_eq_zero.mp htrB).resolve_left hcard
  have hB0 : B = 0 := by
    ext k₁ k₂
    rw [hBdiag k₁ k₂, hAi0, zero_mul]
    rfl
  have hA0 : A = 0 := by
    apply kronLeft_inj (κ := κ)
    rw [heq, hB0]
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp [kronLeft, kronRight, Matrix.kroneckerMap_apply]
  exact ⟨hA0, hB0⟩

private theorem kron_sum_subalgebra (ι κ : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] :
    IsRealLieSubalgebraSu (fun M : Matrix (ι × κ) (ι × κ) ℂ =>
      ∃ (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ), IsSu A ∧ IsSu B ∧ M = kronLeft A + kronRight B) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro M ⟨A, B, hA, hB, rfl⟩
    exact isSu_add (kronLeft_isSu A hA) (kronRight_isSu B hB)
  · refine ⟨0, 0, isSu_zero, isSu_zero, ?_⟩
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp [kronLeft, kronRight]
  · rintro _ _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ ⟨A₂, B₂, hA₂, hB₂, rfl⟩
    refine ⟨A₁ + A₂, B₁ + B₂, isSu_add hA₁ hA₂, isSu_add hB₁ hB₂, ?_⟩
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp only [kronLeft, kronRight, Matrix.add_apply, Matrix.kroneckerMap_apply]
    ring
  · rintro r _ ⟨A, B, hA, hB, rfl⟩
    refine ⟨(r : ℂ) • A, (r : ℂ) • B, isSu_smul r hA, isSu_smul r hB, ?_⟩
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp only [kronLeft, kronRight, Matrix.smul_apply, Matrix.add_apply,
               Matrix.kroneckerMap_apply, smul_eq_mul]
    ring
  · rintro _ _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ ⟨A₂, B₂, hA₂, hB₂, rfl⟩
    refine ⟨matComm A₁ A₂, matComm B₁ B₂, isSu_comm hA₁ hA₂, isSu_comm hB₁ hB₂, ?_⟩
    rw [kronLeft_comm, kronRight_comm]
    have hc12 : kronLeft A₁ * kronRight B₂ = kronRight B₂ * kronLeft A₁ :=
      sub_eq_zero.mp (kron_left_right_comm A₁ B₂)
    have hc21 : kronLeft A₂ * kronRight B₁ = kronRight B₁ * kronLeft A₂ :=
      sub_eq_zero.mp (kron_left_right_comm A₂ B₁)
    unfold matComm
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, hc12, hc21]
    abel

theorem OMA.solution : type_of% @OMA.S_mo_417176.main := by
  refine ⟨?_, su2_no_2d_subalgebra, ?_⟩
  · intro ι _ _
    exact ⟨isSu_subalgebra ι, cartan_subalgebra ι, fun _ _ => cartan_comm,
           cartan_maximal, isSo_subalgebra ι⟩
  · intro ι κ _ _ _ _ _ _
    exact ⟨kronLeft_isSu, kronRight_isSu, kronLeft_comm, kronRight_comm,
           kronLeft_inj, kronRight_inj, kron_left_right_comm, kron_triv_inter,
           kron_sum_subalgebra ι κ⟩
