import OMAStatements.S_mo_122594
import Mathlib

/-!
`exp X` (X skew) is orthogonal with `det = det (exp (X/2))² = 1`; for `K = v eᵀ - e vᵀ`, `K³ = -K` gives
`exp (θK) = 1 + sin θ K + (1 - cos θ) K²`, so `exp (θK) e` reaches every unit vector; `k = h (hᵀ k)`.
Joint work of MELBKIMT and Claude.
-/

namespace OMA.P_mo_122594

open Matrix OMA.S_mo_122594
open scoped Nat

abbrev e (n : ℕ) : Fin (n + 1) → ℝ := Pi.single (Fin.last n) 1

lemma exp_mem_SO {n : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hX : Xᵀ = -X) :
    NormedSpace.exp X ∈ Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ := by
  have horth : NormedSpace.exp X * (NormedSpace.exp X)ᵀ = 1 := by
    rw [← Matrix.exp_transpose, hX, Matrix.exp_neg]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp X))
  have hdet2 : (NormedSpace.exp X).det * (NormedSpace.exp X).det = 1 := by
    have := congrArg Matrix.det horth
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have hdet0 : 0 ≤ (NormedSpace.exp X).det := by
    have hsplit : X = (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • X := by
      rw [← add_smul]; norm_num
    rw [hsplit, Matrix.exp_add_of_commute _ _ (Commute.refl _), Matrix.det_mul]
    exact mul_self_nonneg _
  have hdet : (NormedSpace.exp X).det = 1 := by nlinarith
  exact Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 horth, hdet⟩

lemma H_le_SO (n : ℕ) : H n ≤ Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ := by
  apply Submonoid.closure_le.2
  rintro _ ⟨X, hX, rfl⟩
  exact exp_mem_SO hX.1

section K

variable {n : ℕ}

noncomputable def K (v : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  vecMulVec v (e n) - vecMulVec (e n) v

variable {v : Fin (n + 1) → ℝ}

lemma ee : e n ⬝ᵥ e n = 1 := by simp [e, dotProduct_single]

lemma ve (hv0 : v (Fin.last n) = 0) : v ⬝ᵥ e n = 0 := by simp [e, dotProduct_single, hv0]

lemma ev (hv0 : v (Fin.last n) = 0) : e n ⬝ᵥ v = 0 := by simp [e, single_dotProduct, hv0]

lemma K_sq (hv0 : v (Fin.last n) = 0) (hv1 : v ⬝ᵥ v = 1) :
    K v * K v = -(vecMulVec v v) - vecMulVec (e n) (e n) := by
  unfold K
  rw [sub_mul, mul_sub, mul_sub, vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec,
    vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, ee, ve hv0, ev hv0, hv1]
  simp

lemma K_cube (hv0 : v (Fin.last n) = 0) (hv1 : v ⬝ᵥ v = 1) :
    K v * (K v * K v) = -K v := by
  rw [K_sq hv0 hv1]
  unfold K
  rw [sub_mul, mul_sub, mul_sub, mul_neg, mul_neg, vecMulVec_mul_vecMulVec,
    vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, ee, ve hv0,
    ev hv0, hv1]
  simp only [zero_smul, one_smul, vecMulVec_zero, neg_zero, zero_sub, sub_zero]
  abel

lemma K_pow_odd (hv0 : v (Fin.last n) = 0) (hv1 : v ⬝ᵥ v = 1) (k : ℕ) :
    K v ^ (2 * k + 1) = (-1 : ℝ) ^ k • K v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add, ih, sq, smul_mul_assoc,
      K_cube hv0 hv1, smul_neg, pow_succ, mul_neg_one, neg_smul]

lemma K_pow_even (hv0 : v (Fin.last n) = 0) (hv1 : v ⬝ᵥ v = 1) (k : ℕ) :
    K v ^ (2 * k + 2) = (-1 : ℝ) ^ k • (K v * K v) := by
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring, pow_succ, K_pow_odd hv0 hv1, smul_mul_assoc]

lemma exp_K (hv0 : v (Fin.last n) = 0) (hv1 : v ⬝ᵥ v = 1) (θ : ℝ) :
    NormedSpace.exp (θ • K v) = 1 + Real.sin θ • K v + (1 - Real.cos θ) • (K v * K v) := by
  rw [congrFun (NormedSpace.exp_eq_tsum ℝ) (θ • K v)]
  apply HasSum.tsum_eq
  have hodd : HasSum (fun k : ℕ => (((2 * k + 1)! : ℕ) : ℝ)⁻¹ • (θ • K v) ^ (2 * k + 1))
      (Real.sin θ • K v) := by
    have h := (Real.hasSum_sin θ).smul_const (K v)
    have hfun : (fun k : ℕ => ((-1) ^ k * θ ^ (2 * k + 1) / ((2 * k + 1)! : ℝ)) • K v) =
        fun k : ℕ => (((2 * k + 1)! : ℕ) : ℝ)⁻¹ • (θ • K v) ^ (2 * k + 1) := by
      funext k
      rw [smul_pow, K_pow_odd hv0 hv1, smul_smul, smul_smul]
      congr 1
      ring
    rw [hfun] at h
    exact h
  have heven : HasSum (fun k : ℕ => (((2 * k)! : ℕ) : ℝ)⁻¹ • (θ • K v) ^ (2 * k))
      (1 + (1 - Real.cos θ) • (K v * K v)) := by
    have h1 : HasSum (fun k : ℕ => if k = 0 then (1 + K v * K v) else 0) (1 + K v * K v) :=
      hasSum_ite_eq 0 _
    have h2 := (Real.hasSum_cos θ).smul_const (K v * K v)
    have h := h1.sub h2
    have hfun : (fun k : ℕ => (if k = 0 then (1 + K v * K v) else 0) -
          ((-1) ^ k * θ ^ (2 * k) / ((2 * k)! : ℝ)) • (K v * K v)) =
        fun k : ℕ => (((2 * k)! : ℕ) : ℝ)⁻¹ • (θ • K v) ^ (2 * k) := by
      funext k
      rcases k with _ | j
      · simp
      · rw [if_neg (by omega : j + 1 ≠ 0), zero_sub, show 2 * (j + 1) = 2 * j + 2 by ring,
          smul_pow, K_pow_even hv0 hv1, smul_smul, smul_smul, ← neg_smul]
        congr 1
        ring
    rw [hfun] at h
    have hval : (1 + K v * K v) - Real.cos θ • (K v * K v) =
        1 + (1 - Real.cos θ) • (K v * K v) := by
      rw [sub_smul, one_smul]; abel
    rw [hval] at h
    exact h
  have := HasSum.even_add_odd (f := fun k : ℕ => ((k ! : ℕ) : ℝ)⁻¹ • (θ • K v) ^ k) heven hodd
  rw [show (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) + Real.sin θ • K v +
      (1 - Real.cos θ) • (K v * K v) =
      (1 + (1 - Real.cos θ) • (K v * K v)) + Real.sin θ • K v by abel]
  exact this

lemma K_mulVec_e (hv0 : v (Fin.last n) = 0) : K v *ᵥ e n = v := by
  unfold K
  rw [sub_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, ee, ve hv0]
  simp

lemma K_mulVec_v (hv0 : v (Fin.last n) = 0) (hv1 : v ⬝ᵥ v = 1) : K v *ᵥ v = -e n := by
  unfold K
  rw [sub_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, ev hv0, hv1]
  simp

lemma exp_K_mulVec (hv0 : v (Fin.last n) = 0) (hv1 : v ⬝ᵥ v = 1) (θ : ℝ) :
    NormedSpace.exp (θ • K v) *ᵥ e n = Real.cos θ • e n + Real.sin θ • v := by
  rw [exp_K hv0 hv1 θ, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec,
    ← mulVec_mulVec, K_mulVec_e hv0, K_mulVec_v hv0 hv1, smul_neg, sub_smul, one_smul]
  abel

lemma K_mem (hv0 : v (Fin.last n) = 0) (θ : ℝ) : θ • K v ∈ hSet n := by
  refine ⟨?_, ?_⟩
  · unfold K
    rw [transpose_smul, transpose_sub, transpose_vecMulVec, transpose_vecMulVec, ← smul_neg,
      neg_sub]
  · intro i j hi hj
    unfold K
    simp [vecMulVec_apply, e, Pi.single_apply, hi, hj]

end K

lemma reach (n : ℕ) (hn : 0 < n) (w : Fin (n + 1) → ℝ) (hww : w ⬝ᵥ w = 1) :
    ∃ X ∈ hSet n, NormedSpace.exp X *ᵥ e n = w := by
  set t := w (Fin.last n) with ht
  set u := w - t • e n with hu
  have hwe : w ⬝ᵥ e n = t := by simp [e, dotProduct_single, ht]
  have hew : e n ⬝ᵥ w = t := by rw [dotProduct_comm]; exact hwe
  have huu : u ⬝ᵥ u = 1 - t ^ 2 := by
    simp only [hu, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hww, hwe,
      hew, ee, smul_eq_mul]
    ring
  have hu0 : u (Fin.last n) = 0 := by simp [hu, ht, e]
  have hnn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i))
  have ht1 : -1 ≤ t ∧ t ≤ 1 := by
    constructor <;> nlinarith
  have hcos : Real.cos (Real.arccos t) = t := Real.cos_arccos ht1.1 ht1.2
  have hsin : Real.sin (Real.arccos t) = √(u ⬝ᵥ u) := by rw [Real.sin_arccos, huu]
  have hwdec : w = t • e n + u := by rw [hu]; abel
  by_cases hz : u ⬝ᵥ u = 0
  · have huz : u = 0 := dotProduct_self_eq_zero.1 hz
    have h0 : (0 : Fin (n + 1)) ≠ Fin.last n := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    set v : Fin (n + 1) → ℝ := Pi.single 0 1 with hv
    have hv0 : v (Fin.last n) = 0 := by simp [hv, Pi.single_apply, h0.symm]
    have hv1 : v ⬝ᵥ v = 1 := by simp [hv, dotProduct_single]
    refine ⟨Real.arccos t • K v, K_mem hv0 _, ?_⟩
    rw [exp_K_mulVec hv0 hv1, hcos, hsin, hz, Real.sqrt_zero, zero_smul, add_zero, hwdec, huz,
      add_zero]
  · have hpos : 0 < u ⬝ᵥ u := lt_of_le_of_ne hnn (Ne.symm hz)
    have hr : 0 < √(u ⬝ᵥ u) := Real.sqrt_pos.2 hpos
    set v : Fin (n + 1) → ℝ := (√(u ⬝ᵥ u))⁻¹ • u with hv
    have hv0 : v (Fin.last n) = 0 := by simp [hv, hu0]
    have hv1 : v ⬝ᵥ v = 1 := by
      rw [hv, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ← mul_inv, Real.mul_self_sqrt hnn, inv_mul_cancel₀ hz]
    refine ⟨Real.arccos t • K v, K_mem hv0 _, ?_⟩
    rw [exp_K_mulVec hv0 hv1, hcos, hsin, hv, smul_smul, mul_inv_cancel₀ hr.ne', one_smul,
      hwdec]

lemma exists_h (n : ℕ) (k : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hkt : kᵀ * k = 1)
    (hkdet : k.det = 1) : ∃ h ∈ H n, h *ᵥ e n = k *ᵥ e n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, Submonoid.one_mem _, ?_⟩
    have hk1 : k = 1 := by
      ext i j
      fin_cases i; fin_cases j
      rw [Matrix.det_fin_one] at hkdet
      simpa using hkdet
    rw [hk1]
  · have hww : (k *ᵥ e n) ⬝ᵥ (k *ᵥ e n) = 1 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hkt, one_mulVec, ee]
    obtain ⟨X, hX, hXe⟩ := reach n hn (k *ᵥ e n) hww
    exact ⟨NormedSpace.exp X, Submonoid.subset_closure (Set.mem_image_of_mem _ hX), hXe⟩

end OMA.P_mo_122594

open OMA.P_mo_122594 OMA.S_mo_122594 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_122594.main := by
  intro n k
  constructor
  · intro hk
    obtain ⟨hko, hkdet⟩ := Matrix.mem_specialOrthogonalGroup_iff.1 hk
    have hkt : kᵀ * k = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hko
    have hkt' : k * kᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).1 hko
    obtain ⟨h, hhH, hhe⟩ := exists_h n k hkt hkdet
    obtain ⟨hho, hhdet⟩ := Matrix.mem_specialOrthogonalGroup_iff.1 (H_le_SO n hhH)
    have hht : hᵀ * h = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hho
    have hht' : h * hᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).1 hho
    have hmSO : hᵀ * k ∈ Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ := by
      refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨?_, ?_⟩
      · rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_assoc, ← Matrix.mul_assoc k, hkt', Matrix.one_mul, hht]
      · rw [Matrix.det_mul, Matrix.det_transpose, hhdet, hkdet, mul_one]
    have hme : (hᵀ * k) *ᵥ e n = e n := by
      rw [← mulVec_mulVec, ← hhe, mulVec_mulVec, hht, one_mulVec]
    have hmM : hᵀ * k ∈ M n := by
      simp only [M, Set.mem_ofPred_eq]
      exact ⟨hmSO, hme⟩
    refine ⟨h, hhH, hᵀ * k, hmM, ?_⟩
    rw [← Matrix.mul_assoc, hht', Matrix.one_mul]
  · rintro ⟨h, hh, m, hm, rfl⟩
    simp only [M, Set.mem_ofPred_eq] at hm
    exact Submonoid.mul_mem _ (H_le_SO n hh) hm.1
