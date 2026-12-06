import OMAStatements.S_arxiv_2312_14875

/-!
# Proof of arxiv-2312.14875

Proves Theorem 1 (Section 2.2) of Schmitt: for `G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ`,
`G ^ k → 0` as `k → ∞` (in the maximum absolute row sum operator norm) if and only if
`spectralRadius ℂ G < 1`.

- Forward (`→`): every `μ ∈ spectrum ℂ G` satisfies `det (μ • 1 - G) = 0`, producing a nonzero
  eigenvector `v` with `(G ^ k *ᵥ v) i = μ ^ k * v i → 0`, hence `‖μ‖ < 1`. Finiteness of
  `spectrum ℂ G` (via roots of `G.charpoly`) yields `spectralRadius ℂ G < 1`.
- Backward (`←`): induction on dimension `m` over algebraically closed `ℂ` gives an explicit
  invertible conjugation `Pinv * G * P = U` into upper-triangular form. Every diagonal entry
  `U i i` lies in `spectrum ℂ G` (`det_upper`) and hence has norm `< 1`. Scaling `U` by
  `diag(1, ε, …, ε ^ n)` for small `ε ∈ (0, 1]` yields a conjugate `U'` with operator norm
  `‖U'‖ < 1`, so `‖U' ^ k‖ ≤ ‖U'‖ ^ k → 0`, and continuity of matrix multiplication gives
  `G ^ k → 0`.
-/

namespace OMA.P_arxiv_2312_14875

open Filter Topology
open scoped Matrix.Norms.Operator

private lemma det_upper {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (hM : ∀ i j : Fin m, j < i → M i j = 0) :
    M.det = ∏ i : Fin m, M i i := by
  rw [Matrix.det_apply']
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
  · simp
  · intro σ _ hσ
    have hne : ∃ i, σ i ≠ i := by
      by_contra h
      push Not at h
      exact hσ (Equiv.Perm.ext h)
    let S : Finset (Fin m) := Finset.univ.filter fun i => σ i ≠ i
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := hne
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i₀ := S.min' hS
    have hi₀_ne : σ i₀ ≠ i₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hmin : ∀ j < i₀, σ j = j := by
      intro j hj
      by_contra hjne
      have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjne⟩
      exact (Finset.min'_le S j hmem).not_gt hj
    have hgt : i₀ < σ i₀ := by
      rcases lt_trichotomy (σ i₀) i₀ with hlt | heq | hgt
      · have h1 := hmin (σ i₀) hlt
        exact absurd (σ.injective h1) hi₀_ne
      · exact absurd heq hi₀_ne
      · exact hgt
    have hzero : ∏ i, M (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (hM (σ i₀) i₀ hgt)
    simp [hzero]
  · intro h
    exact absurd (Finset.mem_univ _) h

private noncomputable def liftBlock {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of (Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases 0 (fun j => M i j)))

@[simp]
private lemma liftBlock_zero_zero {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    liftBlock M 0 0 = 1 := rfl

@[simp]
private lemma liftBlock_zero_succ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (j : Fin m) :
    liftBlock M 0 j.succ = 0 := rfl

@[simp]
private lemma liftBlock_succ_zero {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) :
    liftBlock M i.succ 0 = 0 := rfl

@[simp]
private lemma liftBlock_succ_succ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    liftBlock M i.succ j.succ = M i j := rfl

private lemma liftBlock_one {m : ℕ} :
    liftBlock (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  ext i j
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, eq_comm]

private lemma liftBlock_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    liftBlock A * liftBlock B = liftBlock (A * B) := by
  ext i j
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

private lemma exists_upper_triangular :
    ∀ (m : ℕ) (G : Matrix (Fin m) (Fin m) ℂ),
      ∃ P Pinv U : Matrix (Fin m) (Fin m) ℂ,
        P * Pinv = 1 ∧ Pinv * P = 1 ∧
        (∀ i j : Fin m, j < i → U i j = 0) ∧
        U = Pinv * G * P := by
  intro m
  induction m with
  | zero =>
      intro G
      exact ⟨1, 1, G, by simp, by simp, fun i => Fin.elim0 i, by simp⟩
  | succ m ih =>
      intro G
      let T : Module.End ℂ (Fin (m + 1) → ℂ) := Matrix.toLin' G
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
      obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
      have hv_eig : Matrix.mulVec G v = μ • v := by
        simpa [T, Matrix.toLin'_apply] using hv.apply_eq_smul
      have hv_ne : v ≠ 0 := hv.2
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
      let Pσ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
        Matrix.of fun i j => if i = σ j then 1 else 0
      have hPσ_sq : Pσ * Pσ = 1 := by
        ext i k
        simp only [Matrix.mul_apply, Pσ, Matrix.of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (σ k)]
        · simp [σ, Equiv.swap_apply_self]
        · intro j _ hj
          simp [hj]
        · intro h
          exact absurd (Finset.mem_univ _) h
      let v' : Fin (m + 1) → ℂ := fun i => v (σ i)
      have hv'0 : v' 0 ≠ 0 := by simpa [v', σ] using hi₀
      have hPσ_v' : Matrix.mulVec Pσ v' = v := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Pσ, Matrix.of_apply]
        rw [Finset.sum_eq_single (σ i)]
        · simp [v', σ]
        · intro j _ hj
          have hne : i ≠ σ j := fun h => hj (by rw [h]; simp [σ])
          simp [hne]
        · intro h
          exact absurd (Finset.mem_univ _) h
      have hPσ_v : Matrix.mulVec Pσ v = v' := by
        calc
          Matrix.mulVec Pσ v = Matrix.mulVec Pσ (Matrix.mulVec Pσ v') := by rw [hPσ_v']
          _ = Matrix.mulVec (Pσ * Pσ) v' := Matrix.mulVec_mulVec v' Pσ Pσ
          _ = v' := by rw [hPσ_sq, Matrix.one_mulVec]
      let G₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Pσ * G * Pσ
      have hG₁_v' : Matrix.mulVec G₁ v' = μ • v' := by
        calc
          Matrix.mulVec G₁ v' = Matrix.mulVec (Pσ * G) (Matrix.mulVec Pσ v') := by
              simp [G₁, Matrix.mul_assoc, Matrix.mulVec_mulVec]
          _ = Matrix.mulVec Pσ (Matrix.mulVec G v) := by rw [hPσ_v', ← Matrix.mulVec_mulVec]
          _ = Matrix.mulVec Pσ (μ • v) := by rw [hv_eig]
          _ = μ • (Matrix.mulVec Pσ v) := Matrix.mulVec_smul Pσ μ v
          _ = μ • v' := by rw [hPσ_v]
      let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
        Matrix.of fun i j => if j = 0 then v' i else if i = j then 1 else 0
      let Qinv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
        Matrix.of fun i j =>
          if j = 0 then (if i = 0 then (v' 0)⁻¹ else -(v' 0)⁻¹ * v' i)
          else if i = j then 1 else 0
      have hne0 : ∀ r : Fin m, (0 : Fin (m + 1)) ≠ r.succ := fun r => (Fin.succ_ne_zero r).symm
      have hQQinv : Q * Qinv = 1 := by
        ext i k
        simp only [Matrix.mul_apply, Q, Qinv, Matrix.of_apply, Matrix.one_apply]
        by_cases hk : k = 0
        · subst hk
          rw [Fin.sum_univ_succ]
          refine Fin.cases ?_ ?_ i
          · simp [hne0, mul_inv_cancel₀ hv'0]
          · intro r
            rw [Finset.sum_eq_single r]
            · simp [Fin.succ_ne_zero]
              ring
            · intro s _ hs
              simp [Fin.succ_ne_zero, hs.symm]
            · intro h
              exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_single k]
          · simp [hk]
          · intro j _ hj
            simp [hk, hj]
          · intro h
            exact absurd (Finset.mem_univ _) h
      have hQinvQ : Qinv * Q = 1 := by
        ext i k
        simp only [Matrix.mul_apply, Q, Qinv, Matrix.of_apply, Matrix.one_apply]
        by_cases hk : k = 0
        · subst hk
          rw [Fin.sum_univ_succ]
          refine Fin.cases ?_ ?_ i
          · simp [hne0, inv_mul_cancel₀ hv'0]
          · intro r
            rw [Finset.sum_eq_single r]
            · simp only [Fin.succ_ne_zero, ↓reduceIte, one_mul]
              field_simp [hv'0]
              ring
            · intro s _ hs
              simp [Fin.succ_ne_zero, hs.symm]
            · intro h
              exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_single k]
          · simp [hk]
          · intro j _ hj
            simp [hk, hj]
          · intro h
            exact absurd (Finset.mem_univ _) h
      let G₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Qinv * G₁ * Q
      have hQ_e0 : Matrix.mulVec Q (Pi.single 0 1) = v' := by
        ext i
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
        · simp [Q]
        · intro k _ hk
          simp [hk]
        · intro h
          exact absurd (Finset.mem_univ _) h
      have hG₂_col0 : ∀ r : Fin m, G₂ r.succ 0 = 0 := by
        intro r
        have hcol : Matrix.mulVec G₂ (Pi.single 0 1) = μ • Pi.single 0 1 := by
          calc
            Matrix.mulVec G₂ (Pi.single 0 1) =
                Matrix.mulVec (Qinv * G₁ * Q) (Pi.single 0 1) := rfl
            _ = Matrix.mulVec (Qinv * G₁) (Matrix.mulVec Q (Pi.single 0 1)) :=
                (Matrix.mulVec_mulVec (Pi.single 0 1) (Qinv * G₁) Q).symm
            _ = Matrix.mulVec (Qinv * G₁) v' := by rw [hQ_e0]
            _ = Matrix.mulVec Qinv (Matrix.mulVec G₁ v') :=
                (Matrix.mulVec_mulVec v' Qinv G₁).symm
            _ = Matrix.mulVec Qinv (μ • v') := by rw [hG₁_v']
            _ = μ • (Matrix.mulVec Qinv (Matrix.mulVec Q (Pi.single 0 1))) := by
                rw [Matrix.mulVec_smul, hQ_e0]
            _ = μ • (Matrix.mulVec (Qinv * Q) (Pi.single 0 1)) := by
                rw [Matrix.mulVec_mulVec]
            _ = μ • Pi.single 0 1 := by rw [hQinvQ, Matrix.one_mulVec]
        have heval : Matrix.mulVec G₂ (Pi.single 0 1) r.succ = 0 := by
          rw [hcol]
          simp [Fin.succ_ne_zero]
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0] at heval
        · simpa using heval
        · intro k _ hk
          simp [hk]
        · intro h
          exact absurd (Finset.mem_univ _) h
      let H : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => G₂ i.succ j.succ
      obtain ⟨P₁, P₁inv, U₁, hP₁_r, hP₁_l, hU₁_tri, hU₁_eq⟩ := ih H
      let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Pσ * Q * liftBlock P₁
      let Pinv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := liftBlock P₁inv * Qinv * Pσ
      let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Pinv * G * P
      refine ⟨P, Pinv, U, ?_, ?_, ?_, rfl⟩
      · calc
          P * Pinv = Pσ * (Q * ((liftBlock P₁ * liftBlock P₁inv) * Qinv)) * Pσ := by
              simp only [P, Pinv, Matrix.mul_assoc]
          _ = Pσ * (Q * (liftBlock 1 * Qinv)) * Pσ := by rw [liftBlock_mul, hP₁_r]
          _ = Pσ * ((Q * Qinv) * Pσ) := by simp [liftBlock_one, Matrix.mul_assoc]
          _ = Pσ * Pσ := by rw [hQQinv, Matrix.one_mul]
          _ = 1 := hPσ_sq
      · calc
          Pinv * P = liftBlock P₁inv * (Qinv * ((Pσ * Pσ) * Q)) * liftBlock P₁ := by
              simp only [P, Pinv, Matrix.mul_assoc]
          _ = liftBlock P₁inv * ((Qinv * Q) * liftBlock P₁) := by
              rw [hPσ_sq, Matrix.one_mul, Matrix.mul_assoc]
          _ = liftBlock (P₁inv * P₁) := by rw [hQinvQ, Matrix.one_mul, liftBlock_mul]
          _ = 1 := by rw [hP₁_l, liftBlock_one]
      · have hU_eq : U = liftBlock P₁inv * G₂ * liftBlock P₁ := by
          simp only [U, P, Pinv, G₂, G₁, Matrix.mul_assoc]
        intro i j hij
        rw [hU_eq]
        revert j hij
        refine Fin.cases ?_ ?_ i
        · intro j hij
          exact absurd hij (Fin.not_lt_zero _)
        · intro r j
          refine Fin.cases ?_ ?_ j
          · intro _
            simp [Matrix.mul_apply, Fin.sum_univ_succ, hG₂_col0]
          · intro s hij
            have hrs : s < r := by simpa using hij
            have hsub : (liftBlock P₁inv * G₂ * liftBlock P₁) r.succ s.succ = U₁ r s := by
              rw [hU₁_eq]
              simp [Matrix.mul_apply, Fin.sum_univ_succ, H, Finset.sum_mul]
            rw [hsub]
            exact hU₁_tri r s hrs

private lemma spectrum_subset_of_conj {m : ℕ} (G P Pinv U : Matrix (Fin m) (Fin m) ℂ)
    (h1 : P * Pinv = 1) (h2 : Pinv * P = 1) (hU : U = Pinv * G * P) :
    spectrum ℂ U ⊆ spectrum ℂ G := by
  intro μ hμ hG
  apply hμ
  have halg : ∀ c : ℂ, algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ) c = c • 1 := fun c =>
    (by rw [Algebra.smul_def, mul_one] : c • (1 : Matrix (Fin m) (Fin m) ℂ) =
      algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ) c).symm
  change IsUnit (algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ) μ - G) at hG
  change IsUnit (algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ) μ - U)
  rw [halg μ] at hG ⊢
  obtain ⟨u, hu⟩ := hG
  let uVal : Matrix (Fin m) (Fin m) ℂ := u.val
  let uInv : Matrix (Fin m) (Fin m) ℂ := (u⁻¹ : (Matrix (Fin m) (Fin m) ℂ)ˣ).val
  have hu_mul : uVal * uInv = 1 := u.val_inv
  have hu_inv_mul : uInv * uVal = 1 := u.inv_val
  have hu' : IsUnit (Pinv * (μ • 1 - G) * P) := by
    refine ⟨⟨Pinv * uVal * P, Pinv * uInv * P, ?_, ?_⟩, ?_⟩
    · calc
        (Pinv * uVal * P) * (Pinv * uInv * P)
            = Pinv * (uVal * ((P * Pinv) * uInv)) * P := by simp only [Matrix.mul_assoc]
        _ = Pinv * (uVal * uInv) * P := by rw [h1, Matrix.one_mul]
        _ = Pinv * P := by rw [hu_mul, Matrix.mul_one]
        _ = 1 := h2
    · calc
        (Pinv * uInv * P) * (Pinv * uVal * P)
            = Pinv * (uInv * ((P * Pinv) * uVal)) * P := by simp only [Matrix.mul_assoc]
        _ = Pinv * (uInv * uVal) * P := by rw [h1, Matrix.one_mul]
        _ = Pinv * P := by rw [hu_inv_mul, Matrix.mul_one]
        _ = 1 := h2
    · simp [uVal, hu]
  convert hu' using 1
  calc
    μ • (1 : Matrix (Fin m) (Fin m) ℂ) - U
        = μ • (Pinv * P) - Pinv * G * P := by rw [h2, hU]
    _ = Pinv * (μ • 1 - G) * P := by
        simp [Matrix.mul_sub, Matrix.sub_mul]

private lemma diag_mem_spectrum_upper {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (hU : ∀ i j : Fin m, j < i → U i j = 0) (i : Fin m) :
    U i i ∈ spectrum ℂ U := by
  rw [spectrum.mem_iff]
  intro hunit
  have halg : algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ) (U i i) = U i i • 1 :=
    (by rw [Algebra.smul_def, mul_one] : U i i • (1 : Matrix (Fin m) (Fin m) ℂ) =
      algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ) (U i i)).symm
  rw [halg] at hunit
  have hdet_unit : IsUnit (U i i • (1 : Matrix (Fin m) (Fin m) ℂ) - U).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hdet0 : (U i i • (1 : Matrix (Fin m) (Fin m) ℂ) - U).det = 0 := by
    rw [det_upper]
    · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · intro r s hrs
      simp [hrs.ne', hU r s hrs]
  exact hdet_unit.ne_zero hdet0

private lemma matrix_mulVec_pow {m : ℕ} (G : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → ℂ)
    (μ : ℂ) (hv : Matrix.mulVec G v = μ • v) :
    ∀ k : ℕ, Matrix.mulVec (G ^ k) v = (μ ^ k) • v := by
  intro k
  induction k with
  | zero => simp [Matrix.one_mulVec]
  | succ k ih =>
      calc
        Matrix.mulVec (G ^ (k + 1)) v = Matrix.mulVec (G * G ^ k) v := by rw [pow_succ']
        _ = Matrix.mulVec G (Matrix.mulVec (G ^ k) v) := (Matrix.mulVec_mulVec v G (G ^ k)).symm
        _ = Matrix.mulVec G (μ ^ k • v) := by rw [ih]
        _ = μ ^ k • (Matrix.mulVec G v) := Matrix.mulVec_smul G (μ ^ k) v
        _ = μ ^ k • (μ • v) := by rw [hv]
        _ = (μ ^ (k + 1)) • v := by rw [smul_smul, mul_comm, ← pow_succ']

private lemma matrix_pow_conj {m : ℕ} (G P Pinv U : Matrix (Fin m) (Fin m) ℂ)
    (h1 : P * Pinv = 1) (h2 : Pinv * P = 1) (hU : G = P * U * Pinv) :
    ∀ k : ℕ, G ^ k = P * U ^ k * Pinv := by
  intro k
  induction k with
  | zero => simp [h1]
  | succ k ih =>
      calc
        G ^ (k + 1) = (G ^ k) * G := pow_succ G k
        _ = (P * U ^ k * Pinv) * (P * U * Pinv) := by rw [ih, hU]
        _ = P * (U ^ k * ((Pinv * P) * U)) * Pinv := by
            simp only [Matrix.mul_assoc]
        _ = P * (U ^ k * U) * Pinv := by rw [h2, Matrix.one_mul]
        _ = P * U ^ (k + 1) * Pinv := by rw [← pow_succ U k]

private lemma scale_upper_matrix {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (hU : ∀ i j : Fin m, j < i → U i j = 0) (hdiag : ∀ i : Fin m, ‖U i i‖ < 1) :
    ∃ D Dinv U' : Matrix (Fin m) (Fin m) ℂ,
      D * Dinv = 1 ∧ Dinv * D = 1 ∧ U = D * U' * Dinv ∧ ‖U'‖ < 1 := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨1, 1, U, by simp, by simp, by simp, ?_⟩
    have hnorm0 : ‖U‖ = 0 := by
      have : U = 0 := by ext i; exact Fin.elim0 i
      rw [this, norm_zero]
    linarith
  have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
  let M : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m => ∑ j : Fin m, ‖U i j‖)
  have hM_pos : 0 < M := by
    have h0 : 0 ≤ ∑ j : Fin m, ‖U ⟨0, Nat.pos_of_ne_zero hm⟩ j‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hsup := Finset.le_sup' (fun i : Fin m => ∑ j : Fin m, ‖U i j‖)
      (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hm⟩)
    linarith
  let rmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m => ‖U i i‖)
  have hrmax_lt : rmax < 1 := by
    rw [Finset.sup'_lt_iff]
    intro i _
    exact hdiag i
  have hrmax_nn : 0 ≤ rmax :=
    (norm_nonneg (U ⟨0, Nat.pos_of_ne_zero hm⟩ ⟨0, Nat.pos_of_ne_zero hm⟩)).trans
      (Finset.le_sup' (fun i : Fin m => ‖U i i‖) (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hm⟩))
  let δ : ℝ := (1 - rmax) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let ε : ℝ := min 1 (δ / M)
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ_pos hM_pos)
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hε_le_δM : ε ≤ δ / M := min_le_right _ _
  let D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun i : Fin m => ((ε : ℂ) ^ i.val)
  let Dinv : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun i : Fin m => ((ε : ℂ) ^ i.val)⁻¹
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
  have hDDinv : D * Dinv = 1 := by
    ext i j
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact mul_inv_cancel₀ (pow_ne_zero _ hεc)
    · rfl
  have hDinvD : Dinv * D = 1 := by
    ext i j
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact inv_mul_cancel₀ (pow_ne_zero _ hεc)
    · rfl
  let U' : Matrix (Fin m) (Fin m) ℂ := Dinv * U * D
  have hU_eq : U = D * U' * Dinv := by
    symm
    calc
      D * U' * Dinv = (D * Dinv) * U * (D * Dinv) := by
          simp only [U', Matrix.mul_assoc]
      _ = U := by rw [hDDinv, Matrix.one_mul, Matrix.mul_one]
  refine ⟨D, Dinv, U', hDDinv, hDinvD, hU_eq, ?_⟩
  let R : ℝ := (1 + rmax) / 2
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hR_lt : R < 1 := by dsimp [R]; linarith
  suffices hnorm : ‖U'‖ ≤ R from hnorm.trans_lt hR_lt
  suffices hrows : ∀ i : Fin m, ∑ j : Fin m, ‖U' i j‖ ≤ R by
    rw [Matrix.linfty_opNorm_def]
    have hsup : Finset.univ.sup (fun i : Fin m => ∑ j : Fin m, ‖U' i j‖₊) ≤ ⟨R, hR_pos.le⟩ := by
      refine Finset.sup_le fun i _ => ?_
      exact Subtype.coe_le_coe.mp (by simpa using hrows i)
    exact_mod_cast hsup
  intro i
  have hrow_entry : ∀ j : Fin m, U' i j = (ε : ℂ) ^ j.val / (ε : ℂ) ^ i.val * U i j := by
    intro j
    simp only [U', D, Dinv, Matrix.mul_diagonal, Matrix.diagonal_mul, div_eq_mul_inv]
    ring
  have hrow_norm : ∀ j : Fin m, ‖U' i j‖ = (ε ^ j.val / ε ^ i.val) * ‖U i j‖ := by
    intro j
    rw [hrow_entry j, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hε_pos.le]
  have hdiag_term : ‖U' i i‖ = ‖U i i‖ := by
    rw [hrow_norm i, div_self (pow_ne_zero _ hε_pos.ne'), one_mul]
  have hoff_bound : ∀ j : Fin m, j ≠ i → ‖U' i j‖ ≤ ε * ‖U i j‖ := by
    intro j hji
    rw [hrow_norm j]
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · simp only [hU i j hlt, norm_zero, mul_zero, le_rfl]
    · have hexp : ε ^ j.val / ε ^ i.val = ε ^ (j.val - i.val) := by
        rw [div_eq_mul_inv, ← pow_sub₀ _ hε_pos.ne' (le_of_lt hgt)]
      have hdiff_ge : 1 ≤ j.val - i.val := by
        have : i.val < j.val := hgt
        omega
      have hpow_le : ε ^ (j.val - i.val) ≤ ε ^ 1 :=
        pow_le_pow_of_le_one hε_pos.le hε_le_one hdiff_ge
      rw [pow_one] at hpow_le
      rw [hexp]
      exact mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
  have hsum_split : ∑ j : Fin m, ‖U' i j‖ =
      ‖U' i i‖ + ∑ j ∈ Finset.univ.erase i, ‖U' i j‖ :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  rw [hsum_split, hdiag_term]
  have hoff_sum : ∑ j ∈ Finset.univ.erase i, ‖U' i j‖ ≤ ε * ∑ j : Fin m, ‖U i j‖ := by
    calc
      ∑ j ∈ Finset.univ.erase i, ‖U' i j‖
          ≤ ∑ j ∈ Finset.univ.erase i, ε * ‖U i j‖ := by
              refine Finset.sum_le_sum fun j hj => hoff_bound j (Finset.ne_of_mem_erase hj)
      _ = ε * ∑ j ∈ Finset.univ.erase i, ‖U i j‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ ε * ∑ j : Fin m, ‖U i j‖ := by
            refine mul_le_mul_of_nonneg_left ?_ hε_pos.le
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => norm_nonneg _
  have hrow_le_M : ∑ j : Fin m, ‖U i j‖ ≤ M := by
    have hsup := Finset.le_sup' (fun r : Fin m => ∑ j : Fin m, ‖U r j‖) (Finset.mem_univ i)
    dsimp [M]
    linarith
  have hεM : ε * ∑ j : Fin m, ‖U i j‖ ≤ δ := by
    calc
      ε * ∑ j : Fin m, ‖U i j‖ ≤ (δ / M) * M :=
          mul_le_mul hε_le_δM hrow_le_M (Finset.sum_nonneg fun _ _ => norm_nonneg _) (div_nonneg hδ_pos.le hM_pos.le)
      _ = δ := div_mul_cancel₀ _ hM_pos.ne'
  have hii_le : ‖U i i‖ ≤ rmax :=
    Finset.le_sup' (fun r : Fin m => ‖U r r‖) (Finset.mem_univ i)
  have : rmax + δ = R := by dsimp [R, δ]; ring
  linarith

end OMA.P_arxiv_2312_14875

open OMA.S_arxiv_2312_14875 OMA.P_arxiv_2312_14875 Filter Topology
open scoped Matrix.Norms.Operator in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_14875.main := by
  intro n G
  constructor
  · intro hG
    have hnorm0 : Tendsto (fun k : ℕ => ‖G ^ k‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hG
    have hspec_lt : ∀ μ ∈ spectrum ℂ G, ‖μ‖ < 1 := by
      intro μ hμ
      rw [spectrum.mem_iff] at hμ
      have hdet0 : (μ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - G).det = 0 := by
        by_contra hne
        apply hμ
        have halg : algebraMap ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) μ = μ • 1 :=
          (by rw [Algebra.smul_def, mul_one] : μ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
            algebraMap ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) μ).symm
        rw [halg]
        exact (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne)
      obtain ⟨v, hv_ne, hv_eq⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet0
      have hv_eig : Matrix.mulVec G v = μ • v := by
        have hsub : Matrix.mulVec (μ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) v -
            Matrix.mulVec G v = 0 := by
          simpa [Matrix.sub_mulVec] using hv_eq
        have hmul1 : Matrix.mulVec (μ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) v = μ • v := by
          simp [Matrix.smul_mulVec]
        rw [hmul1, sub_eq_zero] at hsub
        exact hsub.symm
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
      have hmulvec_tend : Tendsto (fun k : ℕ => ‖Matrix.mulVec (G ^ k) v‖) atTop (𝓝 0) := by
        have hbd : ∀ k : ℕ, ‖Matrix.mulVec (G ^ k) v‖ ≤ ‖G ^ k‖ * ‖v‖ := fun k =>
          Matrix.linfty_opNorm_mulVec (G ^ k) v
        have hmul0 : Tendsto (fun k : ℕ => ‖G ^ k‖ * ‖v‖) atTop (𝓝 0) := by
          simpa using hnorm0.mul_const ‖v‖
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul0
          (fun k => norm_nonneg _) hbd
      have hcoord : ∀ k : ℕ, ‖μ‖ ^ k * ‖v i‖ ≤ ‖Matrix.mulVec (G ^ k) v‖ := by
        intro k
        have heq := congrArg (fun f : Fin (n + 1) → ℂ => ‖f i‖) (matrix_mulVec_pow G v μ hv_eig k)
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow] at heq
        rw [← heq]
        exact norm_le_pi_norm (Matrix.mulVec (G ^ k) v) i
      have hpow0 : Tendsto (fun k : ℕ => ‖μ‖ ^ k) atTop (𝓝 0) := by
        have hvi_pos : 0 < ‖v i‖ := norm_pos_iff.mpr hi
        have hle_div : ∀ k : ℕ, ‖μ‖ ^ k ≤ ‖Matrix.mulVec (G ^ k) v‖ / ‖v i‖ := fun k =>
          (le_div_iff₀ hvi_pos).mpr (hcoord k)
        have hdiv0 : Tendsto (fun k : ℕ => ‖Matrix.mulVec (G ^ k) v‖ / ‖v i‖) atTop (𝓝 0) := by
          simpa using hmulvec_tend.div_const ‖v i‖
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv0
          (fun k => pow_nonneg (norm_nonneg _) k) hle_div
      by_contra hge
      push Not at hge
      have h1_le : ∀ k : ℕ, 1 ≤ ‖μ‖ ^ k := fun k => one_le_pow₀ hge
      have hlt := (hpow0.eventually (Iio_mem_nhds zero_lt_one)).exists
      obtain ⟨k, hk⟩ := hlt
      linarith [h1_le k]
    have hsub : spectrum ℂ G ⊆ (G.charpoly.roots.toFinset : Set ℂ) := by
      intro μ hμ
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots G.charpoly_monic.ne_zero,
        Polynomial.IsRoot, Matrix.eval_charpoly]
      rw [spectrum.mem_iff] at hμ
      by_contra hdet
      apply hμ
      have halg : algebraMap ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) μ = μ • 1 :=
        (by rw [Algebra.smul_def, mul_one] : μ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
          algebraMap ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) μ).symm
      have hsc : Matrix.scalar (Fin (n + 1)) μ = μ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
        ext i j; simp [Matrix.scalar, Matrix.diagonal_apply, Matrix.one_apply]
      rw [halg]
      rw [hsc] at hdet
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet)
    classical
    let s : Finset ℂ := G.charpoly.roots.toFinset.filter fun μ => μ ∈ spectrum ℂ G
    have hs_iff : ∀ μ : ℂ, μ ∈ spectrum ℂ G ↔ μ ∈ s := fun μ =>
      ⟨fun h => Finset.mem_filter.mpr ⟨hsub h, h⟩, fun h => (Finset.mem_filter.mp h).2⟩
    by_cases hs : s.Nonempty
    · obtain ⟨μ₀, hμ₀s, hmax⟩ := s.exists_max_image (fun μ : ℂ => ‖μ‖) hs
      have hμ₀ : μ₀ ∈ spectrum ℂ G := (hs_iff μ₀).mpr hμ₀s
      have hμ₀_lt : ‖μ₀‖ < 1 := hspec_lt μ₀ hμ₀
      have hbound : spectralRadius ℂ G ≤ ‖μ₀‖ₑ := by
        rw [spectralRadius]
        refine iSup₂_le fun μ hμ => ?_
        have hμs : μ ∈ s := (hs_iff μ).mp hμ
        rw [enorm_eq_nnnorm]
        exact ENNReal.coe_le_coe.mpr (Subtype.coe_le_coe.mp (hmax μ hμs))
      have hlt_one : ‖μ₀‖ₑ < 1 := by
        rw [enorm_eq_nnnorm, ← ENNReal.coe_one]
        exact ENNReal.coe_lt_coe.mpr (Subtype.coe_lt_coe.mp hμ₀_lt)
      exact hbound.trans_lt hlt_one
    · have hempty : ∀ μ : ℂ, μ ∉ spectrum ℂ G := fun μ h => hs ⟨μ, (hs_iff μ).mp h⟩
      have h0 : spectralRadius ℂ G = 0 := by
        rw [spectralRadius]
        simp [hempty]
      rw [h0]
      exact zero_lt_one
  · intro hrad
    obtain ⟨P, Pinv, U, hPPinv, hPinvP, hUtri, hUeq⟩ := exists_upper_triangular (n + 1) G
    have hdiag_lt : ∀ i : Fin (n + 1), ‖U i i‖ < 1 := by
      intro i
      have hmem : U i i ∈ spectrum ℂ G :=
        spectrum_subset_of_conj G P Pinv U hPPinv hPinvP hUeq
          (diag_mem_spectrum_upper U hUtri i)
      have hen : ‖U i i‖ₑ ≤ spectralRadius ℂ G := by
        rw [spectralRadius]
        exact le_iSup₂ (f := fun μ (_ : μ ∈ spectrum ℂ G) => ‖μ‖ₑ) (U i i) hmem
      have hlt : ‖U i i‖ₑ < 1 := hen.trans_lt hrad
      rw [enorm_eq_nnnorm, ← ENNReal.coe_one] at hlt
      exact Subtype.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hlt)
    obtain ⟨D, Dinv, U', hDDinv, hDinvD, hUD, hU'norm⟩ :=
      scale_upper_matrix U hUtri hdiag_lt
    let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := P * D
    let Qinv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Dinv * Pinv
    have hQQinv : Q * Qinv = 1 := by
      calc
        Q * Qinv = P * (D * Dinv) * Pinv := by simp only [Q, Qinv, Matrix.mul_assoc]
        _ = P * Pinv := by rw [hDDinv, Matrix.mul_one]
        _ = 1 := hPPinv
    have hQinvQ : Qinv * Q = 1 := by
      calc
        Qinv * Q = Dinv * (Pinv * P) * D := by simp only [Q, Qinv, Matrix.mul_assoc]
        _ = Dinv * D := by rw [hPinvP, Matrix.mul_one]
        _ = 1 := hDinvD
    have hGQ : G = Q * U' * Qinv := by
      calc
        G = 1 * G * 1 := by simp
        _ = (P * Pinv) * G * (P * Pinv) := by rw [hPPinv]
        _ = P * (Pinv * G * P) * Pinv := by simp only [Matrix.mul_assoc]
        _ = P * U * Pinv := by rw [← hUeq]
        _ = P * (D * U' * Dinv) * Pinv := by rw [hUD]
        _ = Q * U' * Qinv := by simp only [Q, Qinv, Matrix.mul_assoc]
    have hpow_le : ∀ k : ℕ, 1 ≤ k → ‖U' ^ k‖ ≤ ‖U'‖ ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
          rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
          · simp
          · calc
              ‖U' ^ (k + 1)‖ = ‖U' ^ k * U'‖ := by rw [pow_succ]
              _ ≤ ‖U' ^ k‖ * ‖U'‖ := norm_mul_le _ _
              _ ≤ ‖U'‖ ^ k * ‖U'‖ :=
                  mul_le_mul_of_nonneg_right (ih hkpos) (norm_nonneg _)
              _ = ‖U'‖ ^ (k + 1) := (pow_succ _ _).symm
    have hU'tend : Tendsto (fun k : ℕ => U' ^ k) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hp : Tendsto (fun k : ℕ => ‖U'‖ ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hU'norm
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp ?_ ?_
      · exact Eventually.of_forall fun _ => norm_nonneg _
      · filter_upwards [eventually_ge_atTop 1] with k hk
        exact hpow_le k hk
    have hconj : Tendsto (fun k : ℕ => Q * U' ^ k * Qinv) atTop (𝓝 (Q * 0 * Qinv)) :=
      (tendsto_const_nhds.mul hU'tend).mul tendsto_const_nhds
    simp only [mul_zero, zero_mul] at hconj
    refine hconj.congr fun k => ?_
    exact (matrix_pow_conj G Q Qinv U' hQQinv hQinvQ hGQ k).symm
