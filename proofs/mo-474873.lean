import OMAStatements.S_mo_474873

open OMA.S_mo_474873

namespace OMA.P_mo_474873

open Matrix Kronecker

lemma kron_eq {a b c e : Type} (X : Matrix a b ℂ) (Y : Matrix c e ℂ) :
    Matrix.kronecker X Y = X ⊗ₖ Y := rfl

lemma fwd {d m N : ℕ} (A : Fin N → Mat (Fin d × Fin m)) (h : HasTensorForm A) :
    HasMatrixUnits A := by
  obtain ⟨U, hU1, hU2, B, -, hB⟩ := h
  simp only [kron_eq] at hB
  let K : Fin m → Fin m → Mat (Fin d × Fin m) := fun a b =>
    (1 : Mat (Fin d)) ⊗ₖ (Matrix.single a b (1 : ℂ))
  refine ⟨fun a b => Uᴴ * K a b * U, ?_, ?_, ?_, ?_⟩
  · intro a b c e
    have : Uᴴ * K a b * U * (Uᴴ * K c e * U) = Uᴴ * (K a b * K c e) * U := by grind
    have hKK : K a b * K c e = (1 : Mat (Fin d)) ⊗ₖ (single a b (1:ℂ) * single c e 1) := by
      simp only [K]; rw [← mul_kronecker_mul, Matrix.mul_one]
    rw [this, hKK]
    split_ifs with hbc
    · subst hbc; simp [K]
    · simp_all
  · intro a b
    simp [K, conjTranspose_mul, conjTranspose_kronecker, Matrix.mul_assoc]
  · have hs : (∑ a, K a a) = 1 := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [K, Matrix.sum_apply, kronecker_apply, Matrix.single, Matrix.of_apply, one_apply]
      by_cases hab : a = b
      · subst hab; simp [Prod.ext_iff, one_apply]
      · simp only [hab, Prod.ext_iff, and_false, if_false]
        refine Finset.sum_eq_zero (fun c _ => ?_)
        grind
    rw [← Finset.sum_mul, ← Finset.mul_sum, hs, Matrix.mul_one, hU2]
  · intro i a b
    have hA : A i = Uᴴ * (B i ⊗ₖ (1 : Mat (Fin m))) * U := by
      rw [← hB i]
      grind
    rw [hA]
    have hc : K a b * (B i ⊗ₖ (1 : Mat (Fin m)))
        = (B i ⊗ₖ (1 : Mat (Fin m))) * K a b := by
      simp only [K]
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one, Matrix.one_mul]
    calc Uᴴ * K a b * U * (Uᴴ * (B i ⊗ₖ (1 : Mat (Fin m))) * U)
        = Uᴴ * K a b * (U * Uᴴ) * (B i ⊗ₖ (1 : Mat (Fin m))) * U := by grind
      _ = Uᴴ * (K a b * (B i ⊗ₖ (1 : Mat (Fin m)))) * U := by grind
      _ = Uᴴ * ((B i ⊗ₖ (1 : Mat (Fin m))) * K a b) * U := by rw [hc]
      _ = Uᴴ * (B i ⊗ₖ (1 : Mat (Fin m))) * (U * Uᴴ) * K a b * U := by grind
      _ = _ := by grind

/-- An isometry onto a subspace of the range of a projection of trace `d`. -/
lemma iso {n : Type} [Fintype n] [DecidableEq n] (d : ℕ) (P : Matrix n n ℂ)
    (hP : P.IsHermitian) (hPP : P * P = P) (htr : P.trace = (d : ℂ)) :
    ∃ S : Matrix n (Fin d) ℂ, Sᴴ * S = 1 ∧ P * S = S := by
  set Q : Matrix n n ℂ := (hP.eigenvectorUnitary : Matrix n n ℂ) with hQdef
  set μ : n → ℂ := RCLike.ofReal ∘ hP.eigenvalues with hμ
  have hQ1 : Qᴴ * Q = 1 := by
    have := Unitary.coe_star_mul_self hP.eigenvectorUnitary
    omega
  have hQ2 : Q * Qᴴ = 1 := by
    have := Unitary.coe_mul_star_self hP.eigenvectorUnitary
    omega
  have hspec : P = Q * diagonal μ * Qᴴ := by
    have := hP.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simp only [Matrix.star_eq_conjTranspose] at this
    exact this
  have hD : diagonal μ = Qᴴ * P * Q := by grind
  have hDD : diagonal μ * diagonal μ = diagonal μ := by grind
  have hμ01 : ∀ i, μ i = 0 ∨ μ i = 1 := by
    intro i
    have := congrFun (congrFun hDD i) i
    simp only [diagonal_mul_diagonal, diagonal_apply_eq] at this
    have h2 : μ i * (μ i - 1) = 0 := by rw [mul_sub, this]; ring
    rcases mul_eq_zero.mp h2 with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  let s : Finset n := Finset.univ.filter (fun i => μ i = 1)
  have htrD : P.trace = (s.card : ℂ) := by
    rw [hspec, trace_mul_comm, ← Matrix.mul_assoc, hQ1, Matrix.one_mul, trace_diagonal]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    grind
  have hcard : Fintype.card s = d := by
    rw [Fintype.card_coe]
    have := htrD.symm.trans htr
    exact_mod_cast this
  let e : Fin d ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let Sel : Matrix n (Fin d) ℂ := Matrix.of fun i k => if i = (e k : n) then 1 else 0
  refine ⟨Q * Sel, ?_, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, hQ1, Matrix.one_mul]
    ext k l
    simp only [Sel, Matrix.mul_apply, conjTranspose_apply, of_apply, one_apply]
    simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    by_cases hkl : k = l
    · subst hkl; simp
    · simp
  · have hDS : diagonal μ * Sel = Sel := by
      ext i k
      simp only [Sel, diagonal_mul, of_apply]
      split_ifs with h
      · grind
      · simp
    rw [hspec]
    calc Q * diagonal μ * Qᴴ * (Q * Sel) = Q * diagonal μ * (Qᴴ * Q) * Sel := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQ1, Matrix.mul_one, Matrix.mul_assoc, hDS]

lemma bwd {d m N : ℕ} (A : Fin N → Mat (Fin d × Fin m)) (hm : 0 < m)
    (hA : ∀ i, (A i).conjTranspose = A i) (h : HasMatrixUnits A) :
    HasTensorForm A := by
  obtain ⟨E, hmul, hstar, hsum, hcomm⟩ := h
  let z : Fin m := ⟨0, hm⟩
  have htrE : ∀ a, (E a a).trace = (E z z).trace := by
    intro a
    have h1 : E a a = E a z * E z a := by rw [hmul]; simp
    have h2 : E z z = E z a * E a z := by rw [hmul]; simp
    rw [h1, h2, trace_mul_comm]
  have htr : (E z z).trace = (d : ℂ) := by
    have := congrArg Matrix.trace hsum
    rw [trace_sum, trace_one] at this
    simp only [htrE, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fintype.card_prod, Nat.cast_mul] at this
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have := this.trans (mul_comm _ _)
    grind
  have hPP : E z z * E z z = E z z := by rw [hmul]; simp
  have hPH : (E z z).IsHermitian := hstar z z
  obtain ⟨S, hS1, hPS⟩ := iso d (E z z) hPH hPP htr
  let C : Fin m → Matrix (Fin d × Fin m) (Fin d) ℂ := fun a => E a z * S
  let V : Mat (Fin d × Fin m) := Matrix.of fun x p => C p.2 x p.1
  have hV : ∀ (M : Mat (Fin d × Fin m)) k a l b,
      (Vᴴ * M * V) (k, a) (l, b) = ((C a)ᴴ * M * C b) k l := by
    intro M k a l b
    simp only [V, Matrix.mul_apply, conjTranspose_apply, of_apply]
  have hblock : ∀ (M : Mat (Fin d × Fin m)) (M' : Mat (Fin d)),
      (∀ a b, (C a)ᴴ * M * C b = if a = b then M' else 0) →
      Vᴴ * M * V = Matrix.kronecker M' (1 : Mat (Fin m)) := by
    intro M M' hM
    ext ⟨k, a⟩ ⟨l, b⟩
    rw [hV, hM, kron_eq, kronecker_apply]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, one_apply]
  have hC : ∀ (M : Mat (Fin d × Fin m)) a b,
      (C a)ᴴ * M * C b = Sᴴ * (E z a * M * E b z) * S := by
    intro M a b
    simp only [C, conjTranspose_mul, hstar, Matrix.mul_assoc]
  have hVV : Vᴴ * V = 1 := by
    have := hblock 1 1 (fun a b => by
      rw [hC, Matrix.mul_one, hmul]
      split_ifs with hab
      · rw [Matrix.mul_assoc, hPS, hS1]
      · simp)
    rw [Matrix.mul_one, kron_eq, one_kronecker_one] at this
    exact this
  refine ⟨Vᴴ, ?_, ?_, fun i => Sᴴ * A i * S, ?_, ?_⟩
  · rw [conjTranspose_conjTranspose]; exact hVV
  · rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hVV
  · intro i
    simp [conjTranspose_mul, hA, Matrix.mul_assoc]
  · intro i
    rw [conjTranspose_conjTranspose]
    apply hblock
    intro a b
    rw [hC, hcomm i z a, Matrix.mul_assoc (A i), hmul]
    split_ifs with hab
    · simp only [Matrix.mul_assoc, hPS]
    · simp

end OMA.P_mo_474873

theorem OMA.solution : type_of% @OMA.S_mo_474873.main := by
  intro d m N A _hd hm hA
  exact ⟨OMA.P_mo_474873.fwd A, OMA.P_mo_474873.bwd A hm hA⟩
