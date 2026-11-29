import OMAStatements.S_mo_93774

/-!
# Proof of mo-93774

For any complex unitary matrix `U`, the matrix `M = Uᵀ * U` is complex symmetric and unitary.
Writing `M = A + i B` with real matrices `A, B`, symmetry of `M` makes `A` and `B` real
symmetric, and unitarity `M * Mᴴ = 1` yields `A^2 + B^2 = 1` and `A * B = B * A`.

Commuting self-adjoint real operators admit an orthonormal basis of simultaneous eigenvectors,
giving a real orthogonal matrix `Q` such that `A = Q * diag α * Qᵀ` and `B = Q * diag β * Qᵀ`,
with `α j ^ 2 + β j ^ 2 = 1`. Taking unit-modulus square roots `s j` of `α j + i β j`, the
complex symmetric unitary matrix `S = Q * diag s * Qᵀ` satisfies `S^2 = M`. Setting
`Kc = S * Uᴴ` gives both `Kc * Kcᴴ = 1` and `Kcᵀ * Kc = 1`, hence `Kcᵀ = Kcᴴ`, so `Kc` has
purely real entries and descends to `K ∈ O(n, ℝ)` with `K * U = S` symmetric.
-/

namespace OMA.S_mo_93774.Proof

open scoped Matrix ComplexOrder

private lemma exists_orthonormal_simul_eigenvectors :
    ∀ (d : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = d →
      ∀ (f g : V →ₗ[ℝ] V),
        f.IsSymmetric → g.IsSymmetric → f.comp g = g.comp f →
        ∃ (v : Fin d → V) (α β : Fin d → ℝ),
          Orthonormal ℝ v ∧
          (∀ i, f (v i) = α i • v i) ∧
          (∀ i, g (v i) = β i • v i) := by
  intro d
  induction d with
  | zero =>
    intro V _ _ _ _ f g _ _ _
    exact ⟨Fin.elim0, Fin.elim0, Fin.elim0,
      ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    intro V _ _ _ hd f g hf hg hfg
    have hcomm : ∀ x : V, f (g x) = g (f x) := fun x =>
      congrArg (fun T : V →ₗ[ℝ] V => T x) hfg
    let α0 : ℝ := hf.eigenvalues hd 0
    let E : Submodule ℝ V := Module.End.eigenspace f α0
    have hE_inv : ∀ x ∈ E, g x ∈ E := by
      intro x hx
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      rw [hcomm x, hx, map_smul]
    have hE_nontriv : 0 < Module.finrank ℝ E := by
      have hb0_mem : hf.eigenvectorBasis hd 0 ∈ E := by
        rw [Module.End.mem_eigenspace_iff]
        exact hf.apply_eigenvectorBasis hd 0
      have hb0_ne : hf.eigenvectorBasis hd 0 ≠ 0 := by
        intro h0
        have hnorm : ‖hf.eigenvectorBasis hd 0‖ = 1 := (hf.eigenvectorBasis hd).orthonormal.1 0
        rw [h0, norm_zero] at hnorm
        norm_num at hnorm
      exact Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨hf.eigenvectorBasis hd 0, hb0_mem⟩, fun h => hb0_ne (congrArg Subtype.val h)⟩
    let gE : E →ₗ[ℝ] E := g.restrict hE_inv
    have hgE : gE.IsSymmetric := hg.restrict_invariant hE_inv
    let e : ℕ := Module.finrank ℝ E
    let i0 : Fin e := ⟨0, hE_nontriv⟩
    let uE : E := hgE.eigenvectorBasis (rfl : Module.finrank ℝ E = e) i0
    let β0 : ℝ := hgE.eigenvalues (rfl : Module.finrank ℝ E = e) i0
    let u : V := uE.1
    have hu_norm : ‖u‖ = 1 :=
      (hgE.eigenvectorBasis (rfl : Module.finrank ℝ E = e)).orthonormal.1 i0
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hu_norm
      norm_num at hu_norm
    have hfu : f u = α0 • u := (Module.End.mem_eigenspace_iff).mp uE.2
    have hgu : g u = β0 • u := by
      have h1 : gE uE = β0 • uE :=
        hgE.apply_eigenvectorBasis (rfl : Module.finrank ℝ E = e) i0
      exact congrArg Subtype.val h1
    let W : Submodule ℝ V := (ℝ ∙ u)ᗮ
    have hW_finrank : Module.finrank ℝ W = m := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
      have hspan : Module.finrank ℝ (ℝ ∙ u) = 1 := finrank_span_singleton hu_ne
      dsimp only [W]
      omega
    have hWf : ∀ w ∈ W, f w ∈ W := by
      intro w hw
      rw [Submodule.mem_orthogonal] at hw ⊢
      intro y hy
      rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
      have h1 : inner ℝ u w = 0 := hw u (Submodule.mem_span_singleton_self u)
      calc
        inner ℝ (c • u) (f w) = inner ℝ (f (c • u)) w := (hf (c • u) w).symm
        _ = inner ℝ ((c * α0) • u) w := by rw [map_smul, hfu, smul_smul]
        _ = (c * α0) * inner ℝ u w := real_inner_smul_left u w (c * α0)
        _ = 0 := by rw [h1, mul_zero]
    have hWg : ∀ w ∈ W, g w ∈ W := by
      intro w hw
      rw [Submodule.mem_orthogonal] at hw ⊢
      intro y hy
      rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
      have h1 : inner ℝ u w = 0 := hw u (Submodule.mem_span_singleton_self u)
      calc
        inner ℝ (c • u) (g w) = inner ℝ (g (c • u)) w := (hg (c • u) w).symm
        _ = inner ℝ ((c * β0) • u) w := by rw [map_smul, hgu, smul_smul]
        _ = (c * β0) * inner ℝ u w := real_inner_smul_left u w (c * β0)
        _ = 0 := by rw [h1, mul_zero]
    let fW : W →ₗ[ℝ] W := f.restrict hWf
    let gW : W →ₗ[ℝ] W := g.restrict hWg
    have hfgW : fW.comp gW = gW.comp fW := by
      ext ⟨w, hw⟩
      exact hcomm w
    rcases ih W hW_finrank fW gW (hf.restrict_invariant hWf) (hg.restrict_invariant hWg) hfgW with
      ⟨vW, αW, βW, hvW_orth, hvW_f, hvW_g⟩
    refine ⟨Fin.cons u (fun i => (vW i).1), Fin.cons α0 αW, Fin.cons β0 βW, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · simpa using hu_norm
        · intro j
          simpa using hvW_orth.1 j
      · intro i j
        refine Fin.cases ?_ (fun a => ?_) i
        · refine Fin.cases (fun hij => absurd rfl hij) (fun k _ => ?_) j
          have hk : (vW k).1 ∈ W := (vW k).2
          rw [Submodule.mem_orthogonal] at hk
          simpa using hk u (Submodule.mem_span_singleton_self u)
        · refine Fin.cases (fun _ => ?_) (fun b hij => ?_) j
          · have hk : (vW a).1 ∈ W := (vW a).2
            rw [Submodule.mem_orthogonal] at hk
            have h0 : inner ℝ u (vW a).1 = 0 := hk u (Submodule.mem_span_singleton_self u)
            simpa [real_inner_comm] using h0
          · have hab : a ≠ b := fun h => hij (congrArg Fin.succ h)
            simpa using hvW_orth.2 hab
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa using hfu
      · intro j
        simpa [fW] using congrArg Subtype.val (hvW_f j)
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa using hgu
      · intro j
        simpa [gW] using congrArg Subtype.val (hvW_g j)

private lemma toLpLin_isSymmetric_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (Matrix.toLpLin 2 2 A).IsSymmetric := by
  intro x y
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, star_trivial,
    dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [hA.apply i j]
  ring

private lemma toLpLin_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.toLpLin 2 2 (A * B) = (Matrix.toLpLin 2 2 A).comp (Matrix.toLpLin 2 2 B) := by
  ext x i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma map_ofReal_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_ofReal_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal := by
  ext i j
  simp

private lemma map_ofReal_one {n : ℕ} :
    ((1 : Matrix (Fin n) (Fin n) ℝ)).map Complex.ofReal = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma map_ofReal_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (Aᵀ).map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by
  ext i j
  simp

private lemma star_map_ofReal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    star (A.map Complex.ofReal) = (A.map Complex.ofReal)ᵀ := by
  ext i j
  simp

private lemma map_ofReal_diagonal {n : ℕ} (a : Fin n → ℝ) :
    (Matrix.diagonal a).map Complex.ofReal = Matrix.diagonal (fun i => (a i : ℂ)) := by
  ext i j
  by_cases h : i = j <;> simp [h]

private theorem mo_93774_main : ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ),
    U ∈ Matrix.unitaryGroup (Fin n) ℂ →
    ∃ K : Matrix (Fin n) (Fin n) ℝ,
      K ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      (K.map Complex.ofReal * U).IsSymm := by
  intro n U hU
  have hUU : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  have hU'U : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have hUt_mul : Uᵀ * (star U)ᵀ = 1 := by
    have h := congrArg Matrix.transpose hU'U
    simpa [Matrix.transpose_mul] using h
  have hUt_mul' : (star U)ᵀ * Uᵀ = 1 := by
    have h := congrArg Matrix.transpose hUU
    simpa [Matrix.transpose_mul] using h
  have hstar_Ut : star (Uᵀ) = (star U)ᵀ := by
    ext i j
    simp [Matrix.star_eq_conjTranspose]
  let M : Matrix (Fin n) (Fin n) ℂ := Uᵀ * U
  have hM_symm : M.IsSymm := by
    show (Uᵀ * U)ᵀ = Uᵀ * U
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hM_unit : M * star M = 1 := by
    show (Uᵀ * U) * star (Uᵀ * U) = 1
    rw [star_mul, hstar_Ut]
    calc
      Uᵀ * U * (star U * (star U)ᵀ) = Uᵀ * (U * star U) * (star U)ᵀ := by
        simp [Matrix.mul_assoc]
      _ = Uᵀ * 1 * (star U)ᵀ := by rw [hUU]
      _ = Uᵀ * (star U)ᵀ := by rw [Matrix.mul_one]
      _ = 1 := hUt_mul
  let A : Matrix (Fin n) (Fin n) ℝ := M.map Complex.re
  let B : Matrix (Fin n) (Fin n) ℝ := M.map Complex.im
  have hA_symm : A.IsSymm := by
    ext i j
    simp [A, hM_symm.apply j i]
  have hB_symm : B.IsSymm := by
    ext i j
    simp [B, hM_symm.apply j i]
  have hM_decomp : M = A.map Complex.ofReal + Complex.I • B.map Complex.ofReal := by
    ext i j
    simp [A, B, mul_comm Complex.I, Complex.re_add_im]
  have hstarM_decomp : star M = A.map Complex.ofReal - Complex.I • B.map Complex.ofReal := by
    ext i j
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.sub_apply,
      Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, A, B]
    rw [hM_symm.apply j i]
    apply Complex.ext <;> simp
  have hM_expand :
      M * star M =
        (A * A + B * B).map Complex.ofReal + Complex.I • (B * A - A * B).map Complex.ofReal := by
    rw [hstarM_decomp, hM_decomp]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_sum,
      Complex.ofReal_mul]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -((B i k : ℂ) * (B k j : ℂ)) * hI
  have hAA_BB : A * A + B * B = 1 := by
    ext i j
    have hij := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => (X i j).re) (hM_expand.symm.trans hM_unit)
    by_cases h : i = j <;> simpa [Matrix.one_apply, h] using hij
  have hAB_comm : A * B = B * A := by
    have hsub : B * A - A * B = 0 := by
      ext i j
      have hij := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => (X i j).im) (hM_expand.symm.trans hM_unit)
      by_cases h : i = j <;> simpa [Matrix.one_apply, h] using hij
    exact (sub_eq_zero.mp hsub).symm
  have hfg : (Matrix.toLpLin 2 2 A).comp (Matrix.toLpLin 2 2 B) =
      (Matrix.toLpLin 2 2 B).comp (Matrix.toLpLin 2 2 A) := by
    rw [← toLpLin_mul, ← toLpLin_mul, hAB_comm]
  rcases exists_orthonormal_simul_eigenvectors n (EuclideanSpace ℝ (Fin n))
      finrank_euclideanSpace_fin (Matrix.toLpLin 2 2 A) (Matrix.toLpLin 2 2 B)
      (toLpLin_isSymmetric_of_isSymm hA_symm) (toLpLin_isSymmetric_of_isSymm hB_symm) hfg with
    ⟨v, α, β, hv_orth, hv_A, hv_B⟩
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => (v j).ofLp i)
  have hQtQ : Qᵀ * Q = 1 := by
    ext j k
    have hinner : inner ℝ (v k) (v j) = ∑ i : Fin n, (v j).ofLp i * (v k).ofLp i := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hmul : (Qᵀ * Q) j k = inner ℝ (v k) (v j) := by
      rw [hinner]
      simp [Q, Matrix.mul_apply]
    rw [hmul]
    by_cases hjk : j = k
    · subst hjk
      have h1 : ‖v j‖ = 1 := hv_orth.1 j
      rw [real_inner_self_eq_norm_sq, h1, one_pow, Matrix.one_apply_eq]
    · rw [hv_orth.2 (Ne.symm hjk), Matrix.one_apply_ne hjk]
  have hQQt : Q * Qᵀ = 1 := by rwa [mul_eq_one_comm]
  have hAQ : A * Q = Q * Matrix.diagonal α := by
    ext i j
    have h1 : ((Matrix.toLpLin 2 2 A) (v j)).ofLp i = (α j • v j).ofLp i :=
      congrArg (fun w : EuclideanSpace ℝ (Fin n) => w.ofLp i) (hv_A j)
    simpa [Q, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, mul_comm] using h1
  have hBQ : B * Q = Q * Matrix.diagonal β := by
    ext i j
    have h1 : ((Matrix.toLpLin 2 2 B) (v j)).ofLp i = (β j • v j).ofLp i :=
      congrArg (fun w : EuclideanSpace ℝ (Fin n) => w.ofLp i) (hv_B j)
    simpa [Q, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, mul_comm] using h1
  have hA_diag : A = Q * Matrix.diagonal α * Qᵀ := by
    calc
      A = A * (Q * Qᵀ) := by rw [hQQt, Matrix.mul_one]
      _ = (A * Q) * Qᵀ := by rw [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal α * Qᵀ := by rw [hAQ]
  have hB_diag : B = Q * Matrix.diagonal β * Qᵀ := by
    calc
      B = B * (Q * Qᵀ) := by rw [hQQt, Matrix.mul_one]
      _ = (B * Q) * Qᵀ := by rw [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal β * Qᵀ := by rw [hBQ]
  have hαβ : ∀ j, α j ^ 2 + β j ^ 2 = 1 := by
    have hdiag : Matrix.diagonal (fun j => α j ^ 2 + β j ^ 2) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      have h1 : Qᵀ * (A * A + B * B) * Q = 1 := by
        rw [hAA_BB, Matrix.mul_one, hQtQ]
      have hA2 : Qᵀ * (A * A) * Q = Matrix.diagonal (fun j => α j ^ 2) := by
        calc
          Qᵀ * (A * A) * Q = Qᵀ * (A * (A * Q)) := by simp [Matrix.mul_assoc]
          _ = Qᵀ * (A * (Q * Matrix.diagonal α)) := by rw [hAQ]
          _ = Qᵀ * ((A * Q) * Matrix.diagonal α) := by rw [← Matrix.mul_assoc A Q]
          _ = (Qᵀ * Q) * Matrix.diagonal α * Matrix.diagonal α := by
            rw [hAQ]; simp [Matrix.mul_assoc]
          _ = Matrix.diagonal α * Matrix.diagonal α := by rw [hQtQ, Matrix.one_mul]
          _ = Matrix.diagonal (fun j => α j ^ 2) := by
            ext i j
            by_cases h : i = j <;> simp [h, sq]
      have hB2 : Qᵀ * (B * B) * Q = Matrix.diagonal (fun j => β j ^ 2) := by
        calc
          Qᵀ * (B * B) * Q = Qᵀ * (B * (B * Q)) := by simp [Matrix.mul_assoc]
          _ = Qᵀ * (B * (Q * Matrix.diagonal β)) := by rw [hBQ]
          _ = Qᵀ * ((B * Q) * Matrix.diagonal β) := by rw [← Matrix.mul_assoc B Q]
          _ = (Qᵀ * Q) * Matrix.diagonal β * Matrix.diagonal β := by
            rw [hBQ]; simp [Matrix.mul_assoc]
          _ = Matrix.diagonal β * Matrix.diagonal β := by rw [hQtQ, Matrix.one_mul]
          _ = Matrix.diagonal (fun j => β j ^ 2) := by
            ext i j
            by_cases h : i = j <;> simp [h, sq]
      have hsum : Qᵀ * (A * A + B * B) * Q =
          Matrix.diagonal (fun j => α j ^ 2 + β j ^ 2) := by
        rw [Matrix.mul_add, Matrix.add_mul, hA2, hB2]
        ext i j
        by_cases h : i = j <;> simp [h]
      exact hsum.symm.trans h1
    intro j
    have hj := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X j j) hdiag
    simpa [Matrix.diagonal_apply, Matrix.one_apply] using hj
  let Qc : Matrix (Fin n) (Fin n) ℂ := Q.map Complex.ofReal
  have hQctQc : Qcᵀ * Qc = 1 := by
    rw [← map_ofReal_transpose, ← map_ofReal_mul, hQtQ, map_ofReal_one]
  have hQcQct : Qc * Qcᵀ = 1 := by
    rw [← map_ofReal_transpose, ← map_ofReal_mul, hQQt, map_ofReal_one]
  let d : Fin n → ℂ := fun j => (α j : ℂ) + (β j : ℂ) * Complex.I
  have hM_diag : M = Qc * Matrix.diagonal d * Qcᵀ := by
    have hAc : A.map Complex.ofReal = Qc * Matrix.diagonal (fun j => (α j : ℂ)) * Qcᵀ := by
      conv_lhs => rw [hA_diag]
      rw [map_ofReal_mul, map_ofReal_mul, map_ofReal_diagonal, map_ofReal_transpose]
    have hBc : B.map Complex.ofReal = Qc * Matrix.diagonal (fun j => (β j : ℂ)) * Qcᵀ := by
      conv_lhs => rw [hB_diag]
      rw [map_ofReal_mul, map_ofReal_mul, map_ofReal_diagonal, map_ofReal_transpose]
    rw [hM_decomp, hAc, hBc]
    have hdiag_add :
        Matrix.diagonal (fun j => (α j : ℂ)) + Complex.I • Matrix.diagonal (fun j => (β j : ℂ)) =
          Matrix.diagonal d := by
      ext i j
      by_cases h : i = j <;> simp [d, h, mul_comm Complex.I]
    calc
      Qc * Matrix.diagonal (fun j => (α j : ℂ)) * Qcᵀ +
          Complex.I • (Qc * Matrix.diagonal (fun j => (β j : ℂ)) * Qcᵀ)
          = Qc * (Matrix.diagonal (fun j => (α j : ℂ)) +
              Complex.I • Matrix.diagonal (fun j => (β j : ℂ))) * Qcᵀ := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = Qc * Matrix.diagonal d * Qcᵀ := by rw [hdiag_add]
  have hnorm_d : ∀ j, ‖d j‖ = 1 := by
    intro j
    have hnsq : Complex.normSq (d j) = 1 := by
      have hre : (d j).re = α j := by simp [d]
      have him : (d j).im = β j := by simp [d]
      rw [Complex.normSq_apply, hre, him, ← sq, ← sq]
      exact hαβ j
    have hsq : ‖d j‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, hnsq]
    nlinarith [norm_nonneg (d j)]
  let s : Fin n → ℂ := fun j => Complex.exp (((Complex.arg (d j) / 2 : ℝ) : ℂ) * Complex.I)
  have hs_sq : ∀ j, s j * s j = d j := by
    intro j
    simp only [s, ← Complex.exp_add]
    have hadd :
        (((Complex.arg (d j) / 2 : ℝ) : ℂ) * Complex.I +
          ((Complex.arg (d j) / 2 : ℝ) : ℂ) * Complex.I) =
          (Complex.arg (d j) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hadd]
    have hpolar := Complex.norm_mul_exp_arg_mul_I (d j)
    rw [hnorm_d j, Complex.ofReal_one, one_mul] at hpolar
    exact hpolar
  have hs_unit : ∀ j, s j * star (s j) = 1 := by
    intro j
    have hstar : star (s j) =
        Complex.exp (-(((Complex.arg (d j) / 2 : ℝ) : ℂ) * Complex.I)) := by
      change starRingEnd ℂ (Complex.exp (((Complex.arg (d j) / 2 : ℝ) : ℂ) * Complex.I)) = _
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    rw [hstar, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  let S : Matrix (Fin n) (Fin n) ℂ := Qc * Matrix.diagonal s * Qcᵀ
  have hS_symm : S.IsSymm := by
    show (Qc * Matrix.diagonal s * Qcᵀ)ᵀ = Qc * Matrix.diagonal s * Qcᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hS_sq : S * S = M := by
    rw [hM_diag]
    calc
      (Qc * Matrix.diagonal s * Qcᵀ) * (Qc * Matrix.diagonal s * Qcᵀ)
          = Qc * Matrix.diagonal s * (Qcᵀ * Qc) * Matrix.diagonal s * Qcᵀ := by
            simp [Matrix.mul_assoc]
      _ = Qc * (Matrix.diagonal s * Matrix.diagonal s) * Qcᵀ := by
            rw [hQctQc, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = Qc * Matrix.diagonal d * Qcᵀ := by
            congr 2
            ext i j
            by_cases h : i = j <;> simp [h, hs_sq]
  have hS_unit : S * star S = 1 := by
    have hstarS : star S = Qc * Matrix.diagonal (fun j => star (s j)) * Qcᵀ := by
      have h1 : star (Qcᵀ) = Qc := by
        ext i j
        simp [Qc]
      have h2 : star (Matrix.diagonal s) = Matrix.diagonal (fun j => star (s j)) := by
        ext i j
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
      show star (Qc * Matrix.diagonal s * Qcᵀ) = _
      rw [star_mul, star_mul, h1, h2, star_map_ofReal, Matrix.mul_assoc]
    rw [hstarS]
    calc
      (Qc * Matrix.diagonal s * Qcᵀ) * (Qc * Matrix.diagonal (fun j => star (s j)) * Qcᵀ)
          = Qc * Matrix.diagonal s * (Qcᵀ * Qc) * Matrix.diagonal (fun j => star (s j)) * Qcᵀ := by
            simp [Matrix.mul_assoc]
      _ = Qc * (Matrix.diagonal s * Matrix.diagonal (fun j => star (s j))) * Qcᵀ := by
            rw [hQctQc, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = Qc * 1 * Qcᵀ := by
            congr 2
            ext i j
            by_cases h : i = j
            · subst h
              simpa [Complex.star_def] using hs_unit i
            · simp [h]
      _ = 1 := by rw [Matrix.mul_one, hQcQct]
  let Kc : Matrix (Fin n) (Fin n) ℂ := S * star U
  have hKc_unit : Kc * star Kc = 1 := by
    show (S * star U) * star (S * star U) = 1
    rw [star_mul, star_star]
    calc
      S * star U * (U * star S) = S * (star U * U) * star S := by simp [Matrix.mul_assoc]
      _ = S * 1 * star S := by rw [hU'U]
      _ = S * star S := by rw [Matrix.mul_one]
      _ = 1 := hS_unit
  have hKc_orth : Kcᵀ * Kc = 1 := by
    show (S * star U)ᵀ * (S * star U) = 1
    rw [Matrix.transpose_mul, hS_symm.eq]
    calc
      (star U)ᵀ * S * (S * star U) = (star U)ᵀ * (S * S) * star U := by simp [Matrix.mul_assoc]
      _ = (star U)ᵀ * (Uᵀ * U) * star U := by rw [hS_sq]
      _ = ((star U)ᵀ * Uᵀ) * (U * star U) := by simp [Matrix.mul_assoc]
      _ = 1 * 1 := by rw [hUt_mul', hUU]
      _ = 1 := Matrix.one_mul 1
  have hKc_real : Kcᵀ = star Kc := by
    calc
      Kcᵀ = Kcᵀ * 1 := (Matrix.mul_one _).symm
      _ = Kcᵀ * (Kc * star Kc) := by rw [hKc_unit]
      _ = (Kcᵀ * Kc) * star Kc := (Matrix.mul_assoc Kcᵀ Kc (star Kc)).symm
      _ = 1 * star Kc := by rw [hKc_orth]
      _ = star Kc := Matrix.one_mul _
  have hKc_im : ∀ i j, (Kc i j).im = 0 := by
    intro i j
    have hij := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => (X j i).im) hKc_real
    simp only [Matrix.transpose_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.conj_im] at hij
    linarith
  let K : Matrix (Fin n) (Fin n) ℝ := Kc.map Complex.re
  have hK_map : K.map Complex.ofReal = Kc := by
    ext i j
    apply Complex.ext
    · simp [K]
    · simp [K, hKc_im i j]
  refine ⟨K, ?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    have hij : ((Kᵀ * K).map Complex.ofReal) i j = ((1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal) i j := by
      rw [map_ofReal_mul, map_ofReal_transpose, hK_map, hKc_orth, map_ofReal_one]
    exact Complex.ofReal_injective hij
  · rw [hK_map]
    have hKU : Kc * U = S := by
      show S * star U * U = S
      rw [Matrix.mul_assoc, hU'U, Matrix.mul_one]
    rw [hKU]
    exact hS_symm

end OMA.S_mo_93774.Proof

theorem OMA.solution : type_of% @OMA.S_mo_93774.main :=
  OMA.S_mo_93774.Proof.mo_93774_main
