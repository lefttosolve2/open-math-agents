import OMAStatements.S_mo_483846
import Mathlib

open scoped InnerProductSpace
open Set OMA.S_mo_483846

namespace OMA483846

lemma H_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : Module.End ℝ E) (hQ : Q.IsSymmetric) (hs : spectrum ℝ Q ⊆ Icc 0 1) (k : ℕ) (y : E) :
    0 ≤ ⟪(Q ^ k - Q ^ (k + 1)) y, y⟫_ℝ := by
  have hH : (Q ^ k - Q ^ (k + 1)).IsSymmetric := (hQ.pow k).sub (hQ.pow (k + 1))
  have hn : Module.finrank ℝ E = Module.finrank ℝ E := rfl
  have key : ∀ i, ∃ q : ℝ, q ∈ Icc (0 : ℝ) 1 ∧
      Q.HasEigenvector q (hQ.eigenvectorBasis hn i) := by
    intro i
    refine ⟨hQ.eigenvalues hn i, ?_, ?_⟩
    · exact hs (by simpa using (hQ.hasEigenvalue_eigenvalues hn i).mem_spectrum)
    · simpa using hQ.hasEigenvector_eigenvectorBasis hn i
  rw [← OrthonormalBasis.sum_inner_mul_inner (hQ.eigenvectorBasis hn)]
  refine Finset.sum_nonneg fun i _ => ?_
  obtain ⟨q, hq, hv⟩ := key i
  have h1 : (Q ^ k - Q ^ (k + 1)) (hQ.eigenvectorBasis hn i)
      = (q ^ k - q ^ (k + 1)) • hQ.eigenvectorBasis hn i := by
    rw [LinearMap.sub_apply, hv.pow_apply, hv.pow_apply, sub_smul]
  rw [hH y (hQ.eigenvectorBasis hn i), h1, inner_smul_right,
    real_inner_comm (hQ.eigenvectorBasis hn i) y]
  have h2 : 0 ≤ q ^ k - q ^ (k + 1) := by
    have : q ^ k - q ^ (k + 1) = q ^ k * (1 - q) := by ring
    rw [this]
    exact mul_nonneg (pow_nonneg hq.1 k) (by linarith [hq.2])
  nlinarith [mul_self_nonneg (⟪hQ.eigenvectorBasis hn i, y⟫_ℝ)]

noncomputable def outer {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Frobenius d :=
  WithLp.toLp 2 fun p ↦ x p.1 * x p.2

lemma inner_frob {d : ℕ} (u v : Frobenius d) :
    ⟪u, v⟫_ℝ = ∑ i, ∑ j, u (i, j) * v (i, j) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp [mul_comm]

lemma inner_euc {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫_ℝ = ∑ i, u i * v i := by
  rw [PiLp.inner_apply]
  simp [mul_comm]

lemma norm_P (d : ℕ) : ‖(flatten (1 : Matrix (Fin d) (Fin d) ℝ))‖ ^ 2 = d := by
  rw [← real_inner_self_eq_norm_sq, inner_frob]
  simp [flatten, Matrix.one_apply]

lemma inner_P_outer {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ⟪flatten (1 : Matrix (Fin d) (Fin d) ℝ), outer x⟫_ℝ = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_frob, inner_euc]
  simp [flatten, outer, Matrix.one_apply]

lemma norm_outer {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖outer x‖ ^ 2 = (‖x‖ ^ 2) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_frob, inner_euc, sq,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [outer]
  ring

lemma quad_eq {d : ℕ} (y : Frobenius d) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪(unflatten y).toEuclideanLin x, x⟫_ℝ = ⟪y, outer x⟫_ℝ := by
  rw [inner_frob, inner_euc]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, unflatten, outer,
    Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma polar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : Module.End ℝ E) (hH : H.IsSymmetric) (h0 : ∀ y, 0 ≤ ⟪H y, y⟫_ℝ) (L : ℝ)
    (hL : ∀ y, ⟪H y, y⟫_ℝ ≤ L * ‖y‖ ^ 2) (a b : E) :
    4 * ⟪H a, b⟫_ℝ ≤ L * ‖a + b‖ ^ 2 := by
  have h1 := hL (a + b)
  have h2 := h0 (a - b)
  have h3 : ⟪H b, a⟫_ℝ = ⟪H a, b⟫_ℝ := by rw [hH b a, real_inner_comm]
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right] at h1 h2
  linarith

lemma le_lambda {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : Module.End ℝ E) (hpos : 0 < largestEigenvalue H) (y : E) :
    ⟪H y, y⟫_ℝ ≤ largestEigenvalue H * ‖y‖ ^ 2 := by
  by_cases hy : y = 0
  · subst hy; simp
  have hbdd : BddAbove (range fun x : {x : E // x ≠ 0} => ⟪H x, (x : E)⟫_ℝ / ‖(x : E)‖ ^ 2) := by
    by_contra hcon
    have := Real.iSup_of_not_bddAbove hcon
    unfold largestEigenvalue at hpos
    linarith
  have h := le_ciSup hbdd ⟨y, hy⟩
  have hn : 0 < ‖y‖ ^ 2 := by positivity
  have h' : ⟪H y, y⟫_ℝ / ‖y‖ ^ 2 ≤ largestEigenvalue H := h
  rwa [div_le_iff₀ hn] at h'

lemma upper {d : ℕ} (hd : 0 < d) (H : Module.End ℝ (Frobenius d)) (hH : H.IsSymmetric)
    (h0 : ∀ y, 0 ≤ ⟪H y, y⟫_ℝ) (hpos : 0 < largestEigenvalue H) :
    ratio H ≤ (1 + Real.sqrt d) / 2 := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdr
  have hss : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hdr.le
  unfold ratio
  rw [div_le_iff₀ hpos]
  unfold largestEigenvalue
  refine Real.iSup_le ?_ (by positivity)
  rintro ⟨x, hx⟩
  have hxn : 0 < ‖x‖ ^ 2 := by positivity
  rw [div_le_iff₀ hxn]
  show ⟪(unflatten (H (flatten 1))).toEuclideanLin x, x⟫_ℝ ≤ _
  rw [quad_eq]
  have hp := polar H hH h0 (largestEigenvalue H) (le_lambda H hpos)
    ((‖x‖ ^ 2) • flatten 1) (Real.sqrt d • outer x)
  rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, norm_P, norm_outer,
    map_smul, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_P_outer] at hp
  simp only [Real.norm_eq_abs, sq_abs, conj_trivial] at hp
  set n := ‖x‖ ^ 2 with hn
  set s := Real.sqrt d with hsdef
  set L := largestEigenvalue H with hLdef
  set v := ⟪H (flatten 1), outer x⟫_ℝ with hv
  have e1 : n ^ 2 * (d : ℝ) + 2 * (n * (s * n)) + s ^ 2 * n ^ 2 = 2 * n ^ 2 * s * (s + 1) := by
    rw [← hss]; ring
  rw [e1] at hp
  have e2 : 4 * (n * (s * v)) ≤ 4 * (n * (s * ((1 + s) / 2 * L * n))) := by
    have : 4 * (n * (s * ((1 + s) / 2 * L * n))) = L * (2 * n ^ 2 * s * (s + 1)) := by ring
    rw [this]; exact hp
  have hns : 0 < 4 * (n * s) := by positivity
  have e3 : 4 * (n * s) * v ≤ 4 * (n * s) * ((1 + s) / 2 * L * n) := by
    calc 4 * (n * s) * v = 4 * (n * (s * v)) := by ring
      _ ≤ 4 * (n * (s * ((1 + s) / 2 * L * n))) := e2
      _ = 4 * (n * s) * ((1 + s) / 2 * L * n) := by ring
  exact le_of_mul_le_mul_left e3 hns


-- The rank one map sending y to c * inner N y • N.
noncomputable def rk {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : ℝ) (N : E) :
    Module.End ℝ E where
  toFun y := (c * ⟪N, y⟫_ℝ) • N
  map_add' y z := by rw [inner_add_right, mul_add, add_smul]
  map_smul' t y := by
    simp only [inner_smul_right, RingHom.id_apply, smul_smul]
    congr 1; ring

section rk
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma rk_apply (c : ℝ) (N y : E) : rk c N y = (c * ⟪N, y⟫_ℝ) • N := rfl

lemma rk_symm (c : ℝ) (N : E) : (rk c N).IsSymmetric := by
  intro y z
  rw [rk_apply, rk_apply, inner_smul_left, inner_smul_right, real_inner_comm N y]
  simp only [conj_trivial]
  ring

lemma rk_quad (c : ℝ) (N y : E) : ⟪rk c N y, y⟫_ℝ = c * ⟪N, y⟫_ℝ ^ 2 := by
  rw [rk_apply, inner_smul_left]
  simp only [conj_trivial]
  ring

lemma rk_pow (c : ℝ) (N : E) (m : ℕ) :
    (rk c N) ^ (m + 1) = (c * ‖N‖ ^ 2) ^ m • rk c N := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    ext y
    simp only [Module.End.mul_apply, LinearMap.smul_apply, rk_apply, inner_smul_right,
      real_inner_self_eq_norm_sq, smul_smul]
    congr 1; ring

lemma rk_H (c : ℝ) (N : E) (m : ℕ) :
    (rk c N) ^ (m + 1) - (rk c N) ^ (m + 1 + 1)
      = rk ((c * ‖N‖ ^ 2) ^ m * (1 - c * ‖N‖ ^ 2) * c) N := by
  rw [rk_pow, rk_pow]
  ext y
  simp only [LinearMap.smul_apply, rk_apply, smul_smul, ← sub_smul]
  congr 1; ring

lemma inner_sq_le (N v : E) : ⟪N, v⟫_ℝ ^ 2 ≤ ‖N‖ ^ 2 * ‖v‖ ^ 2 := by
  have h := abs_real_inner_le_norm N v
  calc ⟪N, v⟫_ℝ ^ 2 = |⟪N, v⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖N‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = _ := by ring

lemma rk_spec [FiniteDimensional ℝ E] (c : ℝ) (N : E) (hc : 0 ≤ c) (h1 : c * ‖N‖ ^ 2 ≤ 1) :
    spectrum ℝ (rk c N) ⊆ Icc 0 1 := by
  intro μ hμ
  have hev := Module.End.HasEigenvalue.of_mem_spectrum hμ
  obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have happ : rk c N v = μ • v := hv.apply_eq_smul
  have hq : ⟪rk c N v, v⟫_ℝ = μ * ‖v‖ ^ 2 := by
    rw [happ, inner_smul_left, real_inner_self_eq_norm_sq]; simp
  rw [rk_quad] at hq
  have hcs := inner_sq_le N v
  have hvn : 0 < ‖v‖ ^ 2 := by positivity
  have hnn : 0 ≤ c * ⟪N, v⟫_ℝ ^ 2 := mul_nonneg hc (sq_nonneg _)
  have hle : c * ⟪N, v⟫_ℝ ^ 2 ≤ 1 * ‖v‖ ^ 2 := by
    calc c * ⟪N, v⟫_ℝ ^ 2 ≤ c * (‖N‖ ^ 2 * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hcs hc
      _ = (c * ‖N‖ ^ 2) * ‖v‖ ^ 2 := by ring
      _ ≤ 1 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right h1 hvn.le
  rw [hq] at hnn hle
  exact ⟨nonneg_of_mul_nonneg_left hnn hvn, le_of_mul_le_mul_right hle hvn⟩

lemma rk_largest (c : ℝ) (N : E) (hc : 0 ≤ c) (hN : N ≠ 0) :
    largestEigenvalue (rk c N) = c * ‖N‖ ^ 2 := by
  have hbound : ∀ x : {x : E // x ≠ 0},
      ⟪rk c N x, (x : E)⟫_ℝ / ‖(x : E)‖ ^ 2 ≤ c * ‖N‖ ^ 2 := by
    rintro ⟨x, hx⟩
    have hxn : 0 < ‖x‖ ^ 2 := by positivity
    rw [div_le_iff₀ hxn, rk_quad, mul_assoc]
    exact mul_le_mul_of_nonneg_left (inner_sq_le N x) hc
  unfold largestEigenvalue
  apply le_antisymm
  · exact Real.iSup_le hbound (by positivity)
  · have hNn : 0 < ‖N‖ ^ 2 := by positivity
    refine le_ciSup_of_le ⟨c * ‖N‖ ^ 2, ?_⟩ ⟨N, hN⟩ ?_
    · rintro _ ⟨x, rfl⟩; exact hbound x
    · show c * ‖N‖ ^ 2 ≤ ⟪rk c N N, N⟫_ℝ / ‖N‖ ^ 2
      rw [le_div_iff₀ hNn, rk_quad, real_inner_self_eq_norm_sq]
      exact le_of_eq (by ring)

end rk


lemma inner_diag {d : ℕ} (w : Fin d → ℝ) (y : Frobenius d) :
    ⟪flatten (Matrix.diagonal w), y⟫_ℝ = ∑ a, w a * y (a, a) := by
  rw [inner_frob]
  simp [flatten, Matrix.diagonal_apply]

lemma norm_diag {d : ℕ} (w : Fin d → ℝ) :
    ‖flatten (Matrix.diagonal w)‖ ^ 2 = ∑ a, w a ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_diag]
  simp [flatten, sq]

lemma unflatten_smul_diag {d : ℕ} (t : ℝ) (w : Fin d → ℝ) :
    unflatten (t • flatten (Matrix.diagonal w)) = Matrix.diagonal (fun a => t * w a) := by
  ext i j
  simp [unflatten, flatten, Matrix.diagonal_apply]

lemma diag_largest {d : ℕ} (v : Fin d → ℝ) (i0 : Fin d) (hv : ∀ i, v i ≤ v i0) (h0 : 0 ≤ v i0) :
    largestEigenvalue (Matrix.diagonal v).toEuclideanLin = v i0 := by
  have hq : ∀ x : EuclideanSpace ℝ (Fin d),
      ⟪(Matrix.diagonal v).toEuclideanLin x, x⟫_ℝ = ∑ i, v i * x i ^ 2 := by
    intro x
    rw [inner_euc]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    ring
  have hn : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
    intro x
    rw [← real_inner_self_eq_norm_sq, inner_euc]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  have hbound : ∀ x : {x : EuclideanSpace ℝ (Fin d) // x ≠ 0},
      ⟪(Matrix.diagonal v).toEuclideanLin x, (x : EuclideanSpace ℝ (Fin d))⟫_ℝ
        / ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤ v i0 := by
    rintro ⟨x, hx⟩
    have hxn : 0 < ‖x‖ ^ 2 := by positivity
    rw [div_le_iff₀ hxn, hq, hn, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hv i) (sq_nonneg _)
  unfold largestEigenvalue
  apply le_antisymm
  · exact Real.iSup_le hbound h0
  · have he : (EuclideanSpace.single i0 (1 : ℝ)) ≠ 0 := by
      intro h
      have := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x i0) h
      simp at this
    refine le_ciSup_of_le ⟨v i0, ?_⟩ ⟨EuclideanSpace.single i0 (1 : ℝ), he⟩ ?_
    · rintro _ ⟨x, rfl⟩; exact hbound x
    · show v i0 ≤ ⟪(Matrix.diagonal v).toEuclideanLin (EuclideanSpace.single i0 (1 : ℝ)),
        EuclideanSpace.single i0 (1 : ℝ)⟫_ℝ / ‖EuclideanSpace.single i0 (1 : ℝ)‖ ^ 2
      rw [hq]
      simp

lemma cp_rk {d : ℕ} (c : ℝ) (hc : 0 ≤ c) (w : Fin d → ℝ) (hw : ∀ a, 0 ≤ w a) :
    IsCompletelyPositive (rk c (flatten (Matrix.diagonal w))) := by
  intro n A hA
  have hT : (c • ∑ a, w a • A.submatrix (fun i : Fin n => (i, a)) (fun i => (i, a))).PosSemidef := by
    refine Matrix.PosSemidef.smul ?_ hc
    refine Matrix.posSemidef_sum _ fun a _ => ?_
    exact (hA.submatrix _).smul (hw a)
  have hD : (Matrix.diagonal w).PosSemidef := Matrix.PosSemidef.diagonal hw
  have hK : (Matrix.kroneckerMap (fun x1 x2 : ℝ => x1 * x2)
      (c • ∑ a, w a • A.submatrix (fun i : Fin n => (i, a)) (fun i => (i, a)))
      (Matrix.diagonal w)).PosSemidef := hT.kronecker hD
  have heq : (Matrix.of fun i j ↦ rk c (flatten (Matrix.diagonal w))
      (flatten (Matrix.of fun a b ↦ A (i.1, a) (j.1, b)))
      (i.2, j.2) : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)
      = Matrix.kroneckerMap (fun x1 x2 : ℝ => x1 * x2)
      (c • ∑ a, w a • A.submatrix (fun i : Fin n => (i, a)) (fun i => (i, a)))
      (Matrix.diagonal w) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.of_apply, rk_apply, inner_diag, Matrix.kroneckerMap_apply, Matrix.smul_apply,
      Matrix.sum_apply, Matrix.submatrix_apply, smul_eq_mul, PiLp.smul_apply]
    simp [flatten]
  rw [heq]
  exact hK


lemma attained {d : ℕ} (hd : 0 < d) (m : ℕ) :
    ∃ Q : Module.End ℝ (Frobenius d), Admissible Q ∧
      0 < largestEigenvalue (Q ^ (m + 1) - Q ^ (m + 1 + 1)) ∧
      (1 + Real.sqrt (d : ℝ)) / 2 = ratio (Q ^ (m + 1) - Q ^ (m + 1 + 1)) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt (d : ℝ) := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hsdef]; exact Real.sqrt_pos.mpr hdr
  have hss : s * s = d := by rw [hsdef]; exact Real.mul_self_sqrt hdr.le
  rw [← hsdef]
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin d, i0 = ⟨0, hd⟩ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin d → ℝ, w = fun a => if a = i0 then 1 + s else 1 := ⟨_, rfl⟩
  have hw0 : ∀ a, 0 ≤ w a := fun a => by
    rw [hw]; dsimp only; split_ifs <;> linarith
  have hwi0 : w i0 = 1 + s := by rw [hw]; simp
  have hwle : ∀ a, w a ≤ 1 + s := fun a => by
    rw [hw]; dsimp only; split_ifs <;> linarith
  have hsum1 : ∑ a, w a = d + s := by
    have h : ∀ a, w a = 1 + if a = i0 then s else 0 := fun a => by
      rw [hw]; dsimp only; split_ifs <;> simp
    simp [h, Finset.sum_add_distrib]
  have hsum2 : ∑ a, w a ^ 2 = 2 * d + 2 * s := by
    have h : ∀ a, w a ^ 2 = 1 + if a = i0 then 2 * s + s * s else 0 := fun a => by
      rw [hw]; dsimp only; split_ifs <;> ring
    simp [h, Finset.sum_add_distrib]
    rw [hss]; ring
  have hNn : ‖flatten (Matrix.diagonal w)‖ ^ 2 = 2 * d + 2 * s := by rw [norm_diag, hsum2]
  have hN0 : flatten (Matrix.diagonal w) ≠ 0 := by
    intro h
    rw [h] at hNn
    simp at hNn
    linarith
  have hNP : ⟪flatten (Matrix.diagonal w), flatten (1 : Matrix (Fin d) (Fin d) ℝ)⟫_ℝ = d + s := by
    rw [inner_diag, ← hsum1]
    simp [flatten]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / (2 * (d + s) * (1 + s)) := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; positivity
  have hq : c * ‖flatten (Matrix.diagonal w)‖ ^ 2 = 1 / (1 + s) := by
    rw [hNn, hc]; field_simp
  have hq1 : 1 / (1 + s) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hq0 : 0 < 1 / (1 + s) := by positivity
  have hcd : c * (d + s) * (1 + s) = 1 / 2 := by
    rw [hc]; field_simp
  have hgam : 0 < (1 / (1 + s)) ^ m * (1 - 1 / (1 + s)) * c :=
    mul_pos (mul_pos (pow_pos hq0 m) (by linarith)) hcpos
  refine ⟨rk c (flatten (Matrix.diagonal w)), ⟨rk_symm _ _, cp_rk c hcpos.le w hw0,
    rk_spec _ _ hcpos.le (by rw [hq]; exact hq1.le), ?_⟩, ?_, ?_⟩
  · rw [rk_apply, hNP, unflatten_smul_diag]
    have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.diagonal (fun a => c * (d + s) * w a)
        = Matrix.diagonal (fun a => 1 - c * (d + s) * w a) := by
      rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    rw [h1]
    refine Matrix.PosSemidef.diagonal fun a => ?_
    have h2 : c * (d + s) * w a ≤ c * (d + s) * (1 + s) :=
      mul_le_mul_of_nonneg_left (hwle a) (by positivity)
    show (0 : ℝ) ≤ 1 - c * (d + s) * w a
    linarith
  · rw [rk_H, rk_largest _ _ (by rw [hq]; exact hgam.le) hN0, hq]
    exact mul_pos hgam (by rw [hNn]; positivity)
  · rw [rk_H]
    unfold ratio
    rw [rk_largest _ _ (by rw [hq]; exact hgam.le) hN0, hq, rk_apply, hNP, unflatten_smul_diag,
      diag_largest _ i0 (fun i => mul_le_mul_of_nonneg_left (by rw [hwi0]; exact hwle i)
        (by positivity)) (by rw [hwi0]; positivity), hwi0, hNn]
    generalize (1 / (1 + s)) ^ m * (1 - 1 / (1 + s)) * c = g at hgam
    have hds : (0 : ℝ) < 2 * d + 2 * s := by positivity
    rw [eq_div_iff (mul_pos hgam hds).ne']
    ring

end OMA483846

theorem OMA.solution : type_of% @OMA.S_mo_483846.main := by
  intro d k hd hk
  constructor
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact OMA483846.attained hd m
  · rintro r ⟨Q, ⟨hsym, _, hspec, _⟩, hpos, rfl⟩
    exact OMA483846.upper hd _ ((hsym.pow k).sub (hsym.pow (k + 1)))
      (OMA483846.H_nonneg Q hsym hspec k) hpos
