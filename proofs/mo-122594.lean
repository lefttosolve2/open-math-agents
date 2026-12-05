import OMAStatements.S_mo_122594
import Mathlib

namespace OMA.Aux122594

open Matrix

lemma hasSum_exp {N : Type*} [Fintype N] [DecidableEq N] (X : Matrix N N ℝ) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • X ^ n) (NormedSpace.exp X) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X

lemma exp_orth {N : Type*} [Fintype N] [DecidableEq N] (X : Matrix N N ℝ) (hX : Xᵀ = -X) :
    (NormedSpace.exp X)ᵀ * NormedSpace.exp X = 1 := by
  rw [← Matrix.exp_transpose, hX,
    ← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl X))]
  simp [NormedSpace.exp_zero]

lemma exp_mem_SO {N : Type*} [Fintype N] [DecidableEq N] (X : Matrix N N ℝ) (hX : Xᵀ = -X) :
    NormedSpace.exp X ∈ Matrix.specialOrthogonalGroup N ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  refine ⟨exp_orth X hX, ?_⟩
  · have h2 : ((1 / 2 : ℝ) • X)ᵀ = -((1 / 2 : ℝ) • X) := by
      rw [Matrix.transpose_smul, hX, smul_neg]
    have h3 := exp_orth _ h2
    have h4 : NormedSpace.exp X
        = NormedSpace.exp ((1 / 2 : ℝ) • X) * NormedSpace.exp ((1 / 2 : ℝ) • X) := by
      rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _)]
      congr 1
      rw [← add_smul]
      norm_num
    rw [h4, Matrix.det_mul]
    have h5 := congrArg Matrix.det h3
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h5
    exact h5

lemma H_le (n : ℕ) :
    OMA.S_mo_122594.H n ≤ Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ := by
  unfold OMA.S_mo_122594.H
  rw [Submonoid.closure_le]
  rintro _ ⟨X, hX, rfl⟩
  exact exp_mem_SO X hX.1

lemma rot {N : Type*} [Fintype N] [DecidableEq N] (l : N) (u : N → ℝ) (hu0 : u l = 0)
    (hu1 : u ⬝ᵥ u = 1) (θ : ℝ) :
    NormedSpace.exp (θ • (vecMulVec u (Pi.single l 1) - vecMulVec (Pi.single l 1) u))
        *ᵥ (Pi.single l 1)
      = Real.cos θ • (Pi.single l 1 : N → ℝ) + Real.sin θ • u := by
  set e : N → ℝ := Pi.single l 1 with he
  set X : Matrix N N ℝ := θ • (vecMulVec u e - vecMulVec e u) with hXdef
  have hee : e ⬝ᵥ e = 1 := by simp [he]
  have hue : u ⬝ᵥ e = 0 := by simp [he, hu0]
  have heu : e ⬝ᵥ u = 0 := by simp [he, hu0]
  have hXe : X *ᵥ e = θ • u := by
    rw [hXdef, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
      Matrix.vecMulVec_mulVec, hee, hue]
    simp
  have hXu : X *ᵥ u = -(θ • e) := by
    rw [hXdef, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
      Matrix.vecMulVec_mulVec, heu, hu1]
    simp
  have hpow : ∀ k : ℕ, (X ^ (2 * k)) *ᵥ e = ((-1) ^ k * θ ^ (2 * k)) • e ∧
      (X ^ (2 * k + 1)) *ᵥ e = ((-1) ^ k * θ ^ (2 * k + 1)) • u := by
    intro k
    induction k with
    | zero => simp [hXe]
    | succ k ih =>
      have h1 : (X ^ (2 * (k + 1))) *ᵥ e = ((-1) ^ (k + 1) * θ ^ (2 * (k + 1))) • e := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ', ← Matrix.mulVec_mulVec, ih.2,
          Matrix.mulVec_smul, hXu, smul_neg, smul_smul, ← neg_smul]
        congr 1
        ring
      refine ⟨h1, ?_⟩
      rw [pow_succ', ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, hXe, smul_smul]
      congr 1
      ring
  have hs := hasSum_exp X
  have hs2 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • ((X ^ n) *ᵥ e))
      (NormedSpace.exp X *ᵥ e) := by
    have hc : Continuous (fun A : Matrix N N ℝ => A *ᵥ e) :=
      continuous_id.matrix_mulVec continuous_const
    have := hs.map (AddMonoidHom.mk' (fun A : Matrix N N ℝ => A *ᵥ e)
      (fun A B => Matrix.add_mulVec A B e)) hc
    simpa [Function.comp_def, Matrix.smul_mulVec] using this
  have hs3 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • ((X ^ n) *ᵥ e))
      (Real.cos θ • e + Real.sin θ • u) := by
    refine HasSum.even_add_odd ?_ ?_
    · convert (Real.hasSum_cos θ).smul_const e using 1
      funext k
      rw [(hpow k).1, smul_smul]
      congr 1
      ring
    · convert (Real.hasSum_sin θ).smul_const u using 1
      funext k
      rw [(hpow k).2, smul_smul]
      congr 1
      ring
  exact hs2.unique hs3

lemma X_mem (n : ℕ) (u : Fin (n + 1) → ℝ) (θ : ℝ) :
    θ • (vecMulVec u (Pi.single (Fin.last n) 1) - vecMulVec (Pi.single (Fin.last n) 1) u)
      ∈ OMA.S_mo_122594.hSet n := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp [Matrix.vecMulVec_apply]
    ring
  · intro i j hi hj
    simp [Matrix.vecMulVec_apply, hi, hj]


lemma exists_h (n : ℕ) (hn : 0 < n) (v : Fin (n + 1) → ℝ) (hv : v ⬝ᵥ v = 1) :
    ∃ h ∈ OMA.S_mo_122594.H n, h *ᵥ (Pi.single (Fin.last n) 1) = v := by
  set e : Fin (n + 1) → ℝ := Pi.single (Fin.last n) 1 with he
  set c := v (Fin.last n) with hc
  have hc1 : c ^ 2 ≤ 1 := by
    have h1 : v (Fin.last n) * v (Fin.last n) ≤ ∑ i, v i * v i :=
      Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _)
        (Finset.mem_univ _)
    have h2 : ∑ i, v i * v i = 1 := hv
    nlinarith
  have hcl : -1 ≤ c := by nlinarith
  have hcu : c ≤ 1 := by nlinarith
  set s := Real.sqrt (1 - c ^ 2) with hs
  set θ := Real.arccos c with hθ
  have hcos : Real.cos θ = c := Real.cos_arccos hcl hcu
  have hsin : Real.sin θ = s := Real.sin_arccos c
  set w : Fin (n + 1) → ℝ := v - c • e with hw
  have hwl : w (Fin.last n) = 0 := by simp [hw, he, hc]
  have hww : w ⬝ᵥ w = s ^ 2 := by
    rw [hs, Real.sq_sqrt (by nlinarith)]
    have h1 : w ⬝ᵥ e = 0 := by
      rw [he, dotProduct_single_one]
      exact hwl
    have h2 : e ⬝ᵥ v = c := by rw [he, single_one_dotProduct]
    calc w ⬝ᵥ w = w ⬝ᵥ (v - c • e) := rfl
      _ = w ⬝ᵥ v - c * (w ⬝ᵥ e) := by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      _ = (v - c • e) ⬝ᵥ v := by rw [h1, mul_zero, sub_zero]
      _ = 1 - c ^ 2 := by
        rw [sub_dotProduct, smul_dotProduct, hv, h2, smul_eq_mul]
        ring
  obtain ⟨u, hu0, hu1, hus⟩ :
      ∃ u : Fin (n + 1) → ℝ, u (Fin.last n) = 0 ∧ u ⬝ᵥ u = 1 ∧ s • u = w := by
    by_cases hs0 : s = 0
    · refine ⟨Pi.single 0 1, ?_, ?_, ?_⟩
      · have h0 : (0 : Fin (n + 1)) ≠ Fin.last n := by
          intro h
          have := congrArg Fin.val h
          simp at this
          omega
        simp [h0.symm]
      · simp
      · rw [hs0, zero_smul]
        rw [hs0] at hww
        symm
        simpa using hww
    · refine ⟨s⁻¹ • w, ?_, ?_, ?_⟩
      · simp [hwl]
      · rw [smul_dotProduct, dotProduct_smul, hww]
        simp only [smul_eq_mul]
        field_simp
      · rw [smul_smul, mul_inv_cancel₀ hs0, one_smul]
  refine ⟨NormedSpace.exp (θ • (vecMulVec u e - vecMulVec e u)),
    Submonoid.subset_closure ⟨_, X_mem n u θ, rfl⟩, ?_⟩
  rw [he, rot (Fin.last n) u hu0 hu1 θ, hcos, hsin, hus, hw, he]
  abel

lemma fin_one (k : Matrix (Fin 1) (Fin 1) ℝ) (hk : k.det = 1) :
    k *ᵥ (Pi.single (Fin.last 0) 1) = Pi.single (Fin.last 0) 1 := by
  rw [Matrix.det_fin_one] at hk
  ext i
  fin_cases i
  simp [Matrix.mulVec, dotProduct, hk]

lemma forward (n : ℕ) (k : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hk : k ∈ Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) :
    ∃ h ∈ OMA.S_mo_122594.H n, ∃ m ∈ OMA.S_mo_122594.M n, k = h * m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_mem _, k, ⟨hk, ?_⟩, (one_mul k).symm⟩
    exact fin_one k (Matrix.mem_specialOrthogonalGroup_iff.mp hk).2
  · have hko := (Matrix.mem_specialOrthogonalGroup_iff.mp hk).1
    have hkk : kᵀ * k = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hko
    have hv : (k *ᵥ (Pi.single (Fin.last n) 1)) ⬝ᵥ (k *ᵥ (Pi.single (Fin.last n) 1)) = 1 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hkk,
        Matrix.one_mulVec]
      simp
    obtain ⟨h, hH, hhe⟩ := exists_h n hn _ hv
    have hSO := H_le n hH
    have hho := (Matrix.mem_specialOrthogonalGroup_iff.mp hSO).1
    have hdet := (Matrix.mem_specialOrthogonalGroup_iff.mp hSO).2
    have hth : hᵀ * h = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hho
    have hht : h * hᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hho
    have htSO : hᵀ ∈ Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff,
        Matrix.transpose_transpose, Matrix.det_transpose]
      exact ⟨hth, hdet⟩
    refine ⟨h, hH, hᵀ * k, ⟨mul_mem htSO hk, ?_⟩, ?_⟩
    · rw [← Matrix.mulVec_mulVec, ← hhe, Matrix.mulVec_mulVec, hth, Matrix.one_mulVec]
    · rw [← mul_assoc, hht, one_mul]

end OMA.Aux122594

theorem OMA.solution : type_of% @OMA.S_mo_122594.main := by
  intro n k
  constructor
  · exact OMA.Aux122594.forward n k
  · rintro ⟨h, hH, m, hm, rfl⟩
    exact mul_mem (OMA.Aux122594.H_le n hH) hm.1
