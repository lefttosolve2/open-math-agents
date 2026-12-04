import OMAStatements.S_mo_460225

-- Proof of pending statement mo-460225 (pull request 121615), verified faithful against
-- MathOverflow 460225: counterexample for k = 4, n = 9 via the conjugation representation
-- of SO(4) on the 9-dimensional space Sym^2_0(R^4) of traceless symmetric 4x4 matrices,
-- with orthogonal basis E(a,b) = Jp(a) * Jm(b) formed from the self-dual and anti-self-dual
-- complex structures Jp(0..2), Jm(0..2) in SO(4).
-- By Jacobi's 2x2 complementary minor identity for g in SO(4), SO(4) preserves self-duality
-- and anti-self-duality, so rho(g) factors as the Kronecker product rho_+(g) x rho_-(g).
-- Complex irreducibility is proved purely algebraically using six rational SO(4) elements:
-- Jp(0), Jp(1), Jm(0), Jm(1) (whose joint +-1 eigenspaces isolate all 9 basis vectors) and
-- Qp = (I + Jp0 + Jp1 + Jp2)/2, Qm = (I + Jm0 + Jm1 + Jm2)/2 (which cyclically permute the
-- two Fin 3 factors). Taking sigma = span{E(0,0), E(1,0)} (dim 2) and
-- tau = {v | v(2,1) = v(2,2) = 0} (dim 7 = 9 - 2) gives sigma <= tau and for every g in SO(4)
-- a nonzero v = c1*e_{0,0} - c0*e_{1,0} in sigma whose image rho(g)v vanishes on row a'=2.

open Matrix Finset

namespace Mo460225Proof

noncomputable section

def idx (a b : Fin 3) : Fin 9 := ⟨3 * a.val + b.val, by omega⟩
def fst9 (p : Fin 9) : Fin 3 := ⟨p.val / 3, by omega⟩
def snd9 (p : Fin 9) : Fin 3 := ⟨p.val % 3, by omega⟩

lemma idx_fst_snd (p : Fin 9) : idx (fst9 p) (snd9 p) = p := by
  ext; dsimp [idx, fst9, snd9]; omega

lemma fst9_idx (a b : Fin 3) : fst9 (idx a b) = a := by
  ext; dsimp [idx, fst9]; omega

lemma snd9_idx (a b : Fin 3) : snd9 (idx a b) = b := by
  ext; dsimp [idx, snd9]; omega

def Jp : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]
  | 1 => !![0, 0, -1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, -1, 0, 0]
  | 2 => !![0, 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0]

def Jm : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]
  | 1 => !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]
  | 2 => !![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, 0; 1, 0, 0, 0]

def E (p : Fin 9) : Matrix (Fin 4) (Fin 4) ℝ :=
  Jp (fst9 p) * Jm (snd9 p)

def IsSym0 (X : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  Xᵀ = X ∧ Matrix.trace X = 0

lemma isSym0_E (p : Fin 9) : IsSym0 (E p) := by
  constructor
  · ext i j
    fin_cases p <;> fin_cases i <;> fin_cases j <;>
      simp [E, Jp, Jm, fst9, snd9, Matrix.mul_apply, Fin.sum_univ_four]
  · fin_cases p <;>
      simp [E, Jp, Jm, fst9, snd9, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four]

lemma trace_E_mul_E (p q : Fin 9) :
    Matrix.trace (E p * E q) = if p = q then 4 else 0 := by
  have hexp : Matrix.trace (E p * E q) = ∑ i : Fin 4, ∑ j : Fin 4, E p i j * E q j i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [hexp]
  fin_cases p <;> fin_cases q <;>
    (simp [E, Jp, Jm, fst9, snd9, Matrix.mul_apply, Fin.sum_univ_four]; try norm_num)

def EMat : Fin 9 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => !![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  | 1 => !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, 0]
  | 2 => !![0, 0, -1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, -1, 0, 0]
  | 3 => !![0, 0, 0, -1; 0, 0, -1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
  | 4 => !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]
  | 5 => !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0]
  | 6 => !![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0]
  | 7 => !![0, -1, 0, 0; -1, 0, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0]
  | 8 => !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]

lemma E_eq_EMat (p : Fin 9) : E p = EMat p := by
  ext i j
  change (∑ k : Fin 4, Jp (fst9 p) i k * Jm (snd9 p) k j) = EMat p i j
  fin_cases p <;> fin_cases i <;> fin_cases j <;>
    simp [EMat, Jp, Jm, fst9, snd9, Fin.sum_univ_four]

lemma trace_E_mul_explicit (X : Matrix (Fin 4) (Fin 4) ℝ) :
    (Matrix.trace (E 0 * X) = -X 0 0 - X 1 1 + X 2 2 + X 3 3) ∧
    (Matrix.trace (E 1 * X) = X 3 0 - X 2 1 - X 1 2 + X 0 3) ∧
    (Matrix.trace (E 2 * X) = -X 2 0 - X 3 1 - X 0 2 - X 1 3) ∧
    (Matrix.trace (E 3 * X) = -X 3 0 - X 2 1 - X 1 2 - X 0 3) ∧
    (Matrix.trace (E 4 * X) = -X 0 0 + X 1 1 - X 2 2 + X 3 3) ∧
    (Matrix.trace (E 5 * X) = X 1 0 + X 0 1 - X 3 2 - X 2 3) ∧
    (Matrix.trace (E 6 * X) = X 2 0 - X 3 1 + X 0 2 - X 1 3) ∧
    (Matrix.trace (E 7 * X) = -X 1 0 - X 0 1 - X 3 2 - X 2 3) ∧
    (Matrix.trace (E 8 * X) = -X 0 0 + X 1 1 + X 2 2 - X 3 3) := by
  have htrE : ∀ p : Fin 9, Matrix.trace (E p * X) =
      ∑ r : Fin 4, ∑ s : Fin 4, EMat p r s * X s r := fun p => by
    rw [E_eq_EMat p]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [htrE]; simp [EMat, Fin.sum_univ_four]; ring)

lemma sym0_decomp {X : Matrix (Fin 4) (Fin 4) ℝ} (hX : IsSym0 X) :
    X = ∑ p : Fin 9, ((1 / 4 : ℝ) * Matrix.trace (E p * X)) • E p := by
  have hsym : ∀ i j : Fin 4, X j i = X i j := fun i j => congrFun (congrFun hX.1 i) j
  have htr : X 0 0 + X 1 1 + X 2 2 + X 3 3 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_four] using hX.2
  obtain ⟨ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8⟩ := trace_E_mul_explicit X
  have hsum9 : ∀ f : Fin 9 → ℝ,
      ∑ p : Fin 9, f p = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := fun f => by
    simp [Fin.sum_univ_succ]; ring
  ext i j
  simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hsum9,
    ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, E_eq_EMat]
  have h01 := hsym 0 1
  have h02 := hsym 0 2
  have h03 := hsym 0 3
  have h12 := hsym 1 2
  have h13 := hsym 1 3
  have h23 := hsym 2 3
  fin_cases i <;> fin_cases j <;> simp [EMat] <;> linarith

lemma isSym0_conj (g : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    {X : Matrix (Fin 4) (Fin 4) ℝ} (hX : IsSym0 X) :
    IsSym0 (g.1 * X * g.1ᵀ) := by
  have hgg : g.1ᵀ * g.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using g.2.1.1
  constructor
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX.1, Matrix.mul_assoc]
  · rw [Matrix.trace_mul_cycle, hgg, Matrix.one_mul, hX.2]

def rhoMat (g : Matrix.specialOrthogonalGroup (Fin 4) ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  fun p q => (1 / 4 : ℝ) * Matrix.trace (E p * (g.1 * E q * g.1ᵀ))

lemma rhoMat_one : rhoMat 1 = 1 := by
  ext p q
  have h1 : (1 : Matrix.specialOrthogonalGroup (Fin 4) ℝ).1 = (1 : Matrix (Fin 4) (Fin 4) ℝ) :=
    OneMemClass.coe_one _
  change (1 / 4 : ℝ) * Matrix.trace (E p * ((1 : Matrix.specialOrthogonalGroup (Fin 4) ℝ).1 * E q *
    (1 : Matrix.specialOrthogonalGroup (Fin 4) ℝ).1ᵀ)) = (1 : Matrix (Fin 9) (Fin 9) ℝ) p q
  rw [h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, trace_E_mul_E, Matrix.one_apply]
  split_ifs <;> norm_num

lemma rhoMat_mul (g h : Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    rhoMat (g * h) = rhoMat g * rhoMat h := by
  ext p q
  have hsym : IsSym0 (h.1 * E q * h.1ᵀ) := isSym0_conj h (isSym0_E q)
  have hdec := sym0_decomp hsym
  have hmul : (g * h).1 = g.1 * h.1 := rfl
  have hconj : (g * h).1 * E q * (g * h).1ᵀ =
      ∑ r : Fin 9, (rhoMat h r q) • (g.1 * E r * g.1ᵀ) := by
    calc (g * h).1 * E q * (g * h).1ᵀ
        = g.1 * (h.1 * E q * h.1ᵀ) * g.1ᵀ := by
          rw [hmul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = g.1 * (∑ r : Fin 9, (rhoMat h r q) • E r) * g.1ᵀ := by
          have hdec' : h.1 * E q * h.1ᵀ = ∑ r : Fin 9, (rhoMat h r q) • E r := hdec
          rw [hdec']
      _ = ∑ r : Fin 9, (rhoMat h r q) • (g.1 * E r * g.1ᵀ) := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Matrix.mul_smul, Matrix.smul_mul]
  change (1 / 4 : ℝ) * Matrix.trace (E p * ((g * h).1 * E q * (g * h).1ᵀ)) = (rhoMat g * rhoMat h) p q
  rw [hconj, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  dsimp only [rhoMat]
  ring

def rho : Matrix.specialOrthogonalGroup (Fin 4) ℝ →* Matrix (Fin 9) (Fin 9) ℝ where
  toFun := rhoMat
  map_one' := rhoMat_one
  map_mul' := rhoMat_mul

lemma continuous_rho : Continuous rho := by
  have hent : ∀ a b : Fin 4, Continuous fun g : Matrix.specialOrthogonalGroup (Fin 4) ℝ => g.1 a b := by
    intro a b
    exact (continuous_apply b).comp
      ((continuous_apply a).comp
        (continuous_subtype_val : Continuous fun g : Matrix.specialOrthogonalGroup (Fin 4) ℝ =>
          (g.1 : Fin 4 → Fin 4 → ℝ)))
  refine continuous_pi fun p => continuous_pi fun q => ?_
  change Continuous fun g : Matrix.specialOrthogonalGroup (Fin 4) ℝ =>
    (1 / 4 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, E p i j *
      ∑ k : Fin 4, (∑ l : Fin 4, g.1 j l * E q l k) * g.1 i k
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_finsetSum _ fun k _ => ?_))
  refine (continuous_finsetSum _ fun l _ => ?_).mul (hent i k)
  exact (hent j l).mul continuous_const

-- Jacobi 2x2 complementary minor identity for g in SO(4):
-- for any rows a, b and complementary rows a', b', and columns c, d with complementary c', d',
-- taking P = ![row a of g, row b of g, e_{c'}, e_{d'}] gives det(P * g^T) = det(P).
lemma det_four_expand (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
        M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
        M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  have hs1 : Fin.succAbove (2 : Fin 3) 1 = 1 := by decide
  have hs2 : Fin.succAbove (1 : Fin 4) 1 = 2 := by decide
  have hs3 : Fin.succAbove (1 : Fin 4) 2 = 3 := by decide
  have hs4 : Fin.succAbove (2 : Fin 4) 1 = 1 := by decide
  have hs5 : Fin.succAbove (2 : Fin 4) 2 = 3 := by decide
  have hs6 : Fin.succAbove (3 : Fin 4) 1 = 1 := by decide
  have hs7 : Fin.succAbove (3 : Fin 4) 2 = 2 := by decide
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  ring

lemma so4_minor_aux (g : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (a b c' d' : Fin 4) :
    (Matrix.of ![g.1 a, g.1 b, Pi.single c' 1, Pi.single d' 1]).det =
      (Matrix.of ![Pi.single a 1, Pi.single b 1, fun j => g.1 j c', fun j => g.1 j d']).det := by
  let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![g.1 a, g.1 b, Pi.single c' 1, Pi.single d' 1]
  let Q : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![Pi.single a 1, Pi.single b 1, fun j => g.1 j c', fun j => g.1 j d']
  change P.det = Q.det
  have hgg : g.1 * g.1ᵀ = 1 := by simpa [Matrix.star_eq_conjTranspose] using g.2.1.2
  have hPQ : P * g.1ᵀ = Q := by
    ext i j
    fin_cases i
    · have h := congrFun (congrFun hgg a) j
      simpa [P, Q, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h
    · have h := congrFun (congrFun hgg b) j
      simpa [P, Q, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h
    · simp [P, Q, Matrix.mul_apply, Pi.single_apply]
    · simp [P, Q, Matrix.mul_apply, Pi.single_apply]
  have hdet_g : g.1ᵀ.det = 1 := by rw [Matrix.det_transpose]; exact g.2.2
  rw [← hPQ, Matrix.det_mul, hdet_g, mul_one]

lemma so4_preserves_sd_asd (g : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (a b : Fin 3) :
    Matrix.trace (Jm b * (g.1 * Jp a * g.1ᵀ)) = 0 := by
  have m01_01 : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = g.1 2 2 * g.1 3 3 - g.1 2 3 * g.1 3 2 := by
    have h := so4_minor_aux g 0 1 2 3; rw [det_four_expand, det_four_expand] at h; simp at h; linarith
  have m01_02 : g.1 0 0 * g.1 1 2 - g.1 0 2 * g.1 1 0 = -(g.1 2 1 * g.1 3 3 - g.1 2 3 * g.1 3 1) := by
    have h := so4_minor_aux g 0 1 1 3; rw [det_four_expand, det_four_expand] at h; simp at h; linarith
  have m01_03 : g.1 0 0 * g.1 1 3 - g.1 0 3 * g.1 1 0 = g.1 2 1 * g.1 3 2 - g.1 2 2 * g.1 3 1 := by
    have h := so4_minor_aux g 0 1 1 2; rw [det_four_expand, det_four_expand] at h; simp at h; linarith
  have m01_12 : g.1 0 1 * g.1 1 2 - g.1 0 2 * g.1 1 1 = g.1 2 0 * g.1 3 3 - g.1 2 3 * g.1 3 0 := by
    have h := so4_minor_aux g 0 1 0 3; rw [det_four_expand, det_four_expand] at h; simp at h; linarith
  have m01_13 : g.1 0 1 * g.1 1 3 - g.1 0 3 * g.1 1 1 = -(g.1 2 0 * g.1 3 2 - g.1 2 2 * g.1 3 0) := by
    have h := so4_minor_aux g 0 1 0 2; rw [det_four_expand, det_four_expand] at h; simp at h; linarith
  have m01_23 : g.1 0 2 * g.1 1 3 - g.1 0 3 * g.1 1 2 = g.1 2 0 * g.1 3 1 - g.1 2 1 * g.1 3 0 := by
    have h := so4_minor_aux g 0 1 0 1; rw [det_four_expand, det_four_expand] at h; simp at h; linarith
  have m02_01 : g.1 0 0 * g.1 2 1 - g.1 0 1 * g.1 2 0 = -(g.1 1 2 * g.1 3 3 - g.1 1 3 * g.1 3 2) := by
    have h := so4_minor_aux g 0 2 2 3; rw [det_four_expand, det_four_expand] at h; simp at h; linarith
  have m02_02 : g.1 0 0 * g.1 2 2 - g.1 0 2 * g.1 2 0 = g.1 1 1 * g.1 3 3 - g.1 1 3 * g.1 3 1 := by
    have h := so4_minor_aux g 0 2 1 3; rw [det_four_expand, det_four_expand] at h; simp at h; linarith
  have m02_03 : g.1 0 0 * g.1 2 3 - g.1 0 3 * g.1 2 0 = -(g.1 1 1 * g.1 3 2 - g.1 1 2 * g.1 3 1) := by
    have h := so4_minor_aux g 0 2 1 2; rw [det_four_expand, det_four_expand] at h; simp at h; linarith
  have m02_12 : g.1 0 1 * g.1 2 2 - g.1 0 2 * g.1 2 1 = -(g.1 1 0 * g.1 3 3 - g.1 1 3 * g.1 3 0) := by
    have h := so4_minor_aux g 0 2 0 3; rw [det_four_expand, det_four_expand] at h; simp at h; linarith
  have m02_13 : g.1 0 1 * g.1 2 3 - g.1 0 3 * g.1 2 1 = g.1 1 0 * g.1 3 2 - g.1 1 2 * g.1 3 0 := by
    have h := so4_minor_aux g 0 2 0 2; rw [det_four_expand, det_four_expand] at h; simp at h; linarith
  have m02_23 : g.1 0 2 * g.1 2 3 - g.1 0 3 * g.1 2 2 = -(g.1 1 0 * g.1 3 1 - g.1 1 1 * g.1 3 0) := by
    have h := so4_minor_aux g 0 2 0 1; rw [det_four_expand, det_four_expand] at h; simp at h; linarith
  have m03_01 : g.1 0 0 * g.1 3 1 - g.1 0 1 * g.1 3 0 = g.1 1 2 * g.1 2 3 - g.1 1 3 * g.1 2 2 := by
    have h := so4_minor_aux g 0 3 2 3; rw [det_four_expand, det_four_expand] at h; simp at h; linarith
  have m03_02 : g.1 0 0 * g.1 3 2 - g.1 0 2 * g.1 3 0 = -(g.1 1 1 * g.1 2 3 - g.1 1 3 * g.1 2 1) := by
    have h := so4_minor_aux g 0 3 1 3; rw [det_four_expand, det_four_expand] at h; simp at h; linarith
  have m03_03 : g.1 0 0 * g.1 3 3 - g.1 0 3 * g.1 3 0 = g.1 1 1 * g.1 2 2 - g.1 1 2 * g.1 2 1 := by
    have h := so4_minor_aux g 0 3 1 2; rw [det_four_expand, det_four_expand] at h; simp at h; linarith
  have m03_12 : g.1 0 1 * g.1 3 2 - g.1 0 2 * g.1 3 1 = g.1 1 0 * g.1 2 3 - g.1 1 3 * g.1 2 0 := by
    have h := so4_minor_aux g 0 3 0 3; rw [det_four_expand, det_four_expand] at h; simp at h; linarith
  have m03_13 : g.1 0 1 * g.1 3 3 - g.1 0 3 * g.1 3 1 = -(g.1 1 0 * g.1 2 2 - g.1 1 2 * g.1 2 0) := by
    have h := so4_minor_aux g 0 3 0 2; rw [det_four_expand, det_four_expand] at h; simp at h; linarith
  have m03_23 : g.1 0 2 * g.1 3 3 - g.1 0 3 * g.1 3 2 = g.1 1 0 * g.1 2 1 - g.1 1 1 * g.1 2 0 := by
    have h := so4_minor_aux g 0 3 0 1; rw [det_four_expand, det_four_expand] at h; simp at h; linarith
  have htr_conj : Matrix.trace (Jm b * (g.1 * Jp a * g.1ᵀ)) =
      ∑ i : Fin 4, ∑ j : Fin 4, Jm b i j *
        (∑ k : Fin 4, (∑ l : Fin 4, g.1 j l * Jp a l k) * g.1 i k) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [htr_conj]
  fin_cases a <;> fin_cases b <;>
    simp [Jp, Jm, Fin.sum_univ_four] <;> linarith

lemma so4_preserves_asd_sd (g : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (a b : Fin 3) :
    Matrix.trace (Jp a * (g.1 * Jm b * g.1ᵀ)) = 0 := by
  have h := so4_preserves_sd_asd g⁻¹ a b
  have hinv : (g⁻¹).1 = g.1ᵀ := by
    have h1 : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
    have h2 : g.1 * g.1ᵀ = 1 := by simpa [Matrix.star_eq_conjTranspose] using g.2.1.2
    calc (g⁻¹).1 = (g⁻¹).1 * (g.1 * g.1ᵀ) := by rw [h2, Matrix.mul_one]
      _ = ((g⁻¹).1 * g.1) * g.1ᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = g.1ᵀ := by rw [h1, Matrix.one_mul]
  rw [hinv, Matrix.transpose_transpose] at h
  have hcyc : Matrix.trace (Jp a * (g.1 * Jm b * g.1ᵀ)) =
      Matrix.trace (Jm b * (g.1ᵀ * Jp a * g.1)) := by
    calc Matrix.trace (Jp a * (g.1 * Jm b * g.1ᵀ))
        = Matrix.trace ((Jp a * (g.1 * Jm b)) * g.1ᵀ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (g.1ᵀ * (Jp a * (g.1 * Jm b))) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((g.1ᵀ * Jp a * g.1) * Jm b) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Jm b * (g.1ᵀ * Jp a * g.1)) := Matrix.trace_mul_comm _ _
  rw [hcyc]
  exact h

def rhop (g : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (a' a : Fin 3) : ℝ :=
  -(1 / 4 : ℝ) * Matrix.trace (Jp a' * (g.1 * Jp a * g.1ᵀ))

def rhom (g : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (b' b : Fin 3) : ℝ :=
  -(1 / 4 : ℝ) * Matrix.trace (Jm b' * (g.1 * Jm b * g.1ᵀ))

lemma trace_mul_four (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix.trace (A * B) = ∑ i : Fin 4, ∑ j : Fin 4, A i j * B j i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]

lemma skew_sd_decomp {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hskew : Xᵀ = -X) (hasd : ∀ b : Fin 3, Matrix.trace (Jm b * X) = 0) :
    X = ∑ a' : Fin 3, (-(1 / 4 : ℝ) * Matrix.trace (Jp a' * X)) • Jp a' := by
  have hsk : ∀ i j : Fin 4, X j i = -X i j := fun i j => congrFun (congrFun hskew i) j
  have h00 := hsk 0 0; have h11 := hsk 1 1; have h22 := hsk 2 2; have h33 := hsk 3 3
  have h01 := hsk 0 1; have h02 := hsk 0 2; have h03 := hsk 0 3
  have h12 := hsk 1 2; have h13 := hsk 1 3; have h23 := hsk 2 3
  have ha0 := hasd 0; have ha1 := hasd 1; have ha2 := hasd 2
  rw [trace_mul_four] at ha0 ha1 ha2
  simp [Jm, Fin.sum_univ_four] at ha0 ha1 ha2
  ext i j
  simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, trace_mul_four]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, Jp, Fin.sum_univ_four] <;> linarith

lemma skew_asd_decomp {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hskew : Xᵀ = -X) (hsd : ∀ a : Fin 3, Matrix.trace (Jp a * X) = 0) :
    X = ∑ b' : Fin 3, (-(1 / 4 : ℝ) * Matrix.trace (Jm b' * X)) • Jm b' := by
  have hsk : ∀ i j : Fin 4, X j i = -X i j := fun i j => congrFun (congrFun hskew i) j
  have h00 := hsk 0 0; have h11 := hsk 1 1; have h22 := hsk 2 2; have h33 := hsk 3 3
  have h01 := hsk 0 1; have h02 := hsk 0 2; have h03 := hsk 0 3
  have h12 := hsk 1 2; have h13 := hsk 1 3; have h23 := hsk 2 3
  have ha0 := hsd 0; have ha1 := hsd 1; have ha2 := hsd 2
  rw [trace_mul_four] at ha0 ha1 ha2
  simp [Jp, Fin.sum_univ_four] at ha0 ha1 ha2
  ext i j
  simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, trace_mul_four]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, Jm, Fin.sum_univ_four] <;> linarith

lemma Jp_skew (a : Fin 3) : (Jp a)ᵀ = -Jp a := by
  ext i j; fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [Jp]

lemma Jm_skew (b : Fin 3) : (Jm b)ᵀ = -Jm b := by
  ext i j; fin_cases b <;> fin_cases i <;> fin_cases j <;> simp [Jm]

lemma rho_kron (g : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (a' b' a b : Fin 3) :
    rho g (idx a' b') (idx a b) = rhop g a' a * rhom g b' b := by
  have hgg : g.1ᵀ * g.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using g.2.1.1
  have hskew_p : (g.1 * Jp a * g.1ᵀ)ᵀ = -(g.1 * Jp a * g.1ᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Jp_skew a,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hskew_m : (g.1 * Jm b * g.1ᵀ)ᵀ = -(g.1 * Jm b * g.1ᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Jm_skew b,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hdp : g.1 * Jp a * g.1ᵀ = ∑ i : Fin 3, (rhop g i a) • Jp i :=
    skew_sd_decomp hskew_p (fun c => so4_preserves_sd_asd g a c)
  have hdm : g.1 * Jm b * g.1ᵀ = ∑ j : Fin 3, (rhom g j b) • Jm j :=
    skew_asd_decomp hskew_m (fun c => so4_preserves_asd_sd g c b)
  have hconj : g.1 * E (idx a b) * g.1ᵀ =
      ∑ i : Fin 3, ∑ j : Fin 3, (rhop g i a * rhom g j b) • E (idx i j) := by
    have hsplit : g.1 * E (idx a b) * g.1ᵀ = (g.1 * Jp a * g.1ᵀ) * (g.1 * Jm b * g.1ᵀ) := by
      simp only [E, fst9_idx, snd9_idx]
      calc g.1 * (Jp a * Jm b) * g.1ᵀ
          = g.1 * Jp a * (1 * Jm b) * g.1ᵀ := by simp only [Matrix.one_mul, Matrix.mul_assoc]
        _ = g.1 * Jp a * ((g.1ᵀ * g.1) * Jm b) * g.1ᵀ := by rw [hgg]
        _ = (g.1 * Jp a * g.1ᵀ) * (g.1 * Jm b * g.1ᵀ) := by simp [Matrix.mul_assoc]
    rw [hsplit, hdp, hdm, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp [E, fst9_idx, snd9_idx]
  change (1 / 4 : ℝ) * Matrix.trace (E (idx a' b') * (g.1 * E (idx a b) * g.1ᵀ)) = _
  rw [hconj, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  rw [Finset.sum_eq_single a']
  · rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    rw [Finset.sum_eq_single b']
    · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_E_mul_E, if_pos rfl]
      ring
    · intro j _ hjb
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_E_mul_E, if_neg]
      · ring
      · intro heq
        have h := congrArg snd9 heq
        simp [snd9_idx] at h
        exact hjb h.symm
    · intro hb'; exact absurd (Finset.mem_univ b') hb'
  · intro i _ hia
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_E_mul_E, if_neg]
    · ring
    · intro heq
      have h := congrArg fst9 heq
      simp [fst9_idx] at h
      exact hia h.symm
  · intro ha'; exact absurd (Finset.mem_univ a') ha'

-- Six explicit rational matrices in SO(4) proving complex irreducibility of rho.
def mkSO4 (M : Matrix (Fin 4) (Fin 4) ℝ)
    (horth : M * Mᵀ = 1) (hdet : M.det = 1) : Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  have horth' : Mᵀ * M = 1 := by
    have hunit : IsUnit M.det := by rw [hdet]; exact isUnit_one
    have hM : Mᵀ = M⁻¹ := by
      calc Mᵀ = 1 * Mᵀ := (Matrix.one_mul _).symm
        _ = (M⁻¹ * M) * Mᵀ := by rw [Matrix.nonsing_inv_mul _ hunit]
        _ = M⁻¹ * (M * Mᵀ) := Matrix.mul_assoc _ _ _
        _ = M⁻¹ := by rw [horth, Matrix.mul_one]
    rw [hM]
    exact Matrix.nonsing_inv_mul _ hunit
  ⟨M, ⟨by simpa [Matrix.star_eq_conjTranspose] using horth',
       by simpa [Matrix.star_eq_conjTranspose] using horth⟩, hdet⟩

def gJp0 : Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  mkSO4 (Jp 0)
    (by ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [Jp, Fin.sum_univ_four])
    (by rw [det_four_expand]; simp [Jp])

def gJp1 : Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  mkSO4 (Jp 1)
    (by ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [Jp, Fin.sum_univ_four])
    (by rw [det_four_expand]; simp [Jp])

def gJm0 : Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  mkSO4 (Jm 0)
    (by ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [Jm, Fin.sum_univ_four])
    (by rw [det_four_expand]; simp [Jm])

def gJm1 : Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  mkSO4 (Jm 1)
    (by ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [Jm, Fin.sum_univ_four])
    (by rw [det_four_expand]; simp [Jm])

def QpMat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 2, -1 / 2, -1 / 2, -1 / 2;
     1 / 2,  1 / 2, -1 / 2,  1 / 2;
     1 / 2,  1 / 2,  1 / 2, -1 / 2;
     1 / 2, -1 / 2,  1 / 2,  1 / 2]

def QmMat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 2, -1 / 2, -1 / 2, -1 / 2;
     1 / 2,  1 / 2,  1 / 2, -1 / 2;
     1 / 2, -1 / 2,  1 / 2,  1 / 2;
     1 / 2,  1 / 2, -1 / 2,  1 / 2]

def gQp : Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  mkSO4 QpMat
    (by ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [QpMat, Fin.sum_univ_four] <;> norm_num)
    (by rw [det_four_expand]; simp [QpMat]; norm_num)

def gQm : Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  mkSO4 QmMat
    (by ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [QmMat, Fin.sum_univ_four] <;> norm_num)
    (by rw [det_four_expand]; simp [QmMat]; norm_num)

lemma trace_Jp_mul_Jp (a' a : Fin 3) :
    Matrix.trace (Jp a' * Jp a) = if a' = a then -4 else 0 := by
  have hexp : Matrix.trace (Jp a' * Jp a) = ∑ i : Fin 4, ∑ j : Fin 4, Jp a' i j * Jp a j i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [hexp]
  fin_cases a' <;> fin_cases a <;> (simp [Jp, Fin.sum_univ_four]; try norm_num)

lemma trace_Jm_mul_Jm (b' b : Fin 3) :
    Matrix.trace (Jm b' * Jm b) = if b' = b then -4 else 0 := by
  have hexp : Matrix.trace (Jm b' * Jm b) = ∑ i : Fin 4, ∑ j : Fin 4, Jm b' i j * Jm b j i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [hexp]
  fin_cases b' <;> fin_cases b <;> (simp [Jm, Fin.sum_univ_four]; try norm_num)

lemma conj_entry_eq (g B : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (g * B * gᵀ) i j = ∑ k : Fin 4, (∑ l : Fin 4, g i l * B l k) * g j k := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]

lemma Jp0_conj_Jp (a : Fin 3) : Jp 0 * Jp a * (Jp 0)ᵀ = (if a = 0 then (1 : ℝ) else -1) • Jp a := by
  ext i j; rw [conj_entry_eq]
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [Jp, Fin.sum_univ_four]

lemma Jp0_conj_Jm (b : Fin 3) : Jp 0 * Jm b * (Jp 0)ᵀ = Jm b := by
  ext i j; rw [conj_entry_eq]
  fin_cases b <;> fin_cases i <;> fin_cases j <;> simp [Jp, Jm, Fin.sum_univ_four]

lemma Jp1_conj_Jp (a : Fin 3) : Jp 1 * Jp a * (Jp 1)ᵀ = (if a = 1 then (1 : ℝ) else -1) • Jp a := by
  ext i j; rw [conj_entry_eq]
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [Jp, Fin.sum_univ_four]

lemma Jp1_conj_Jm (b : Fin 3) : Jp 1 * Jm b * (Jp 1)ᵀ = Jm b := by
  ext i j; rw [conj_entry_eq]
  fin_cases b <;> fin_cases i <;> fin_cases j <;> simp [Jp, Jm, Fin.sum_univ_four]

lemma Jm0_conj_Jp (a : Fin 3) : Jm 0 * Jp a * (Jm 0)ᵀ = Jp a := by
  ext i j; rw [conj_entry_eq]
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [Jp, Jm, Fin.sum_univ_four]

lemma Jm0_conj_Jm (b : Fin 3) : Jm 0 * Jm b * (Jm 0)ᵀ = (if b = 0 then (1 : ℝ) else -1) • Jm b := by
  ext i j; rw [conj_entry_eq]
  fin_cases b <;> fin_cases i <;> fin_cases j <;> simp [Jm, Fin.sum_univ_four]

lemma Jm1_conj_Jp (a : Fin 3) : Jm 1 * Jp a * (Jm 1)ᵀ = Jp a := by
  ext i j; rw [conj_entry_eq]
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [Jp, Jm, Fin.sum_univ_four]

lemma Jm1_conj_Jm (b : Fin 3) : Jm 1 * Jm b * (Jm 1)ᵀ = (if b = 1 then (1 : ℝ) else -1) • Jm b := by
  ext i j; rw [conj_entry_eq]
  fin_cases b <;> fin_cases i <;> fin_cases j <;> simp [Jm, Fin.sum_univ_four]

lemma rhop_gJp0 (a' a : Fin 3) :
    rhop gJp0 a' a = if a' = a then (if a = 0 then 1 else -1) else 0 := by
  change -(1 / 4 : ℝ) * Matrix.trace (Jp a' * (Jp 0 * Jp a * (Jp 0)ᵀ)) = _
  rw [Jp0_conj_Jp, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_Jp_mul_Jp]
  split_ifs <;> norm_num

lemma rhom_gJp0 (b' b : Fin 3) : rhom gJp0 b' b = if b' = b then 1 else 0 := by
  change -(1 / 4 : ℝ) * Matrix.trace (Jm b' * (Jp 0 * Jm b * (Jp 0)ᵀ)) = _
  rw [Jp0_conj_Jm, trace_Jm_mul_Jm]
  split_ifs <;> norm_num

lemma rhop_gJp1 (a' a : Fin 3) :
    rhop gJp1 a' a = if a' = a then (if a = 1 then 1 else -1) else 0 := by
  change -(1 / 4 : ℝ) * Matrix.trace (Jp a' * (Jp 1 * Jp a * (Jp 1)ᵀ)) = _
  rw [Jp1_conj_Jp, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_Jp_mul_Jp]
  split_ifs <;> norm_num

lemma rhom_gJp1 (b' b : Fin 3) : rhom gJp1 b' b = if b' = b then 1 else 0 := by
  change -(1 / 4 : ℝ) * Matrix.trace (Jm b' * (Jp 1 * Jm b * (Jp 1)ᵀ)) = _
  rw [Jp1_conj_Jm, trace_Jm_mul_Jm]
  split_ifs <;> norm_num

lemma rhop_gJm0 (a' a : Fin 3) : rhop gJm0 a' a = if a' = a then 1 else 0 := by
  change -(1 / 4 : ℝ) * Matrix.trace (Jp a' * (Jm 0 * Jp a * (Jm 0)ᵀ)) = _
  rw [Jm0_conj_Jp, trace_Jp_mul_Jp]
  split_ifs <;> norm_num

lemma rhom_gJm0 (b' b : Fin 3) :
    rhom gJm0 b' b = if b' = b then (if b = 0 then 1 else -1) else 0 := by
  change -(1 / 4 : ℝ) * Matrix.trace (Jm b' * (Jm 0 * Jm b * (Jm 0)ᵀ)) = _
  rw [Jm0_conj_Jm, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_Jm_mul_Jm]
  split_ifs <;> norm_num

lemma rhop_gJm1 (a' a : Fin 3) : rhop gJm1 a' a = if a' = a then 1 else 0 := by
  change -(1 / 4 : ℝ) * Matrix.trace (Jp a' * (Jm 1 * Jp a * (Jm 1)ᵀ)) = _
  rw [Jm1_conj_Jp, trace_Jp_mul_Jp]
  split_ifs <;> norm_num

lemma rhom_gJm1 (b' b : Fin 3) :
    rhom gJm1 b' b = if b' = b then (if b = 1 then 1 else -1) else 0 := by
  change -(1 / 4 : ℝ) * Matrix.trace (Jm b' * (Jm 1 * Jm b * (Jm 1)ᵀ)) = _
  rw [Jm1_conj_Jm, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_Jm_mul_Jm]
  split_ifs <;> norm_num

lemma Qp_conj_Jp (a : Fin 3) : QpMat * Jp a * QpMatᵀ = Jp (a + 1) := by
  ext i j
  rw [conj_entry_eq]
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [QpMat, Jp, Fin.sum_univ_four] <;> norm_num

lemma Qp_conj_Jm (b : Fin 3) : QpMat * Jm b * QpMatᵀ = Jm b := by
  ext i j
  rw [conj_entry_eq]
  fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [QpMat, Jm, Fin.sum_univ_four] <;> norm_num

lemma Qm_conj_Jp (a : Fin 3) : QmMat * Jp a * QmMatᵀ = Jp a := by
  ext i j
  rw [conj_entry_eq]
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [QmMat, Jp, Fin.sum_univ_four] <;> norm_num

lemma Qm_conj_Jm (b : Fin 3) : QmMat * Jm b * QmMatᵀ = Jm (b - 1) := by
  ext i j
  rw [conj_entry_eq]
  fin_cases b
  · change _ = Jm 2 i j
    fin_cases i <;> fin_cases j <;> simp [QmMat, Jm, Fin.sum_univ_four] <;> norm_num
  · change _ = Jm 0 i j
    fin_cases i <;> fin_cases j <;> simp [QmMat, Jm, Fin.sum_univ_four] <;> norm_num
  · change _ = Jm 1 i j
    fin_cases i <;> fin_cases j <;> simp [QmMat, Jm, Fin.sum_univ_four] <;> norm_num

lemma rhop_gQp (a' a : Fin 3) :
    rhop gQp a' a = if a' = a + 1 then 1 else 0 := by
  change -(1 / 4 : ℝ) * Matrix.trace (Jp a' * (QpMat * Jp a * QpMatᵀ)) = _
  rw [Qp_conj_Jp, trace_Jp_mul_Jp]
  split_ifs <;> norm_num

lemma rhom_gQp (b' b : Fin 3) : rhom gQp b' b = if b' = b then 1 else 0 := by
  change -(1 / 4 : ℝ) * Matrix.trace (Jm b' * (QpMat * Jm b * QpMatᵀ)) = _
  rw [Qp_conj_Jm, trace_Jm_mul_Jm]
  split_ifs <;> norm_num

lemma rhop_gQm (a' a : Fin 3) : rhop gQm a' a = if a' = a then 1 else 0 := by
  change -(1 / 4 : ℝ) * Matrix.trace (Jp a' * (QmMat * Jp a * QmMatᵀ)) = _
  rw [Qm_conj_Jp, trace_Jp_mul_Jp]
  split_ifs <;> norm_num

lemma rhom_gQm (b' b : Fin 3) :
    rhom gQm b' b = if b = b' + 1 then 1 else 0 := by
  change -(1 / 4 : ℝ) * Matrix.trace (Jm b' * (QmMat * Jm b * QmMatᵀ)) = _
  rw [Qm_conj_Jm, trace_Jm_mul_Jm]
  have hiff : b' = b - 1 ↔ b = b' + 1 := by
    fin_cases b' <;> fin_cases b <;> decide
  by_cases h : b' = b - 1
  · rw [if_pos h, if_pos (hiff.mp h)]; norm_num
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]; norm_num

def actC (g : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (v : Fin 9 → ℂ) : Fin 9 → ℂ :=
  Matrix.mulVec (fun i j : Fin 9 => ((rho g i j : ℝ) : ℂ)) v

lemma actC_diag (g : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (d : Fin 9 → ℝ)
    (hd : ∀ p q : Fin 9, rho g p q = if p = q then d p else 0) (v : Fin 9 → ℂ) :
    actC g v = fun p => (d p : ℂ) * v p := by
  ext p
  simp only [actC, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single p]
  · rw [hd p p, if_pos rfl]
  · intro q _ hqp
    rw [hd p q, if_neg (Ne.symm hqp)]
    simp
  · intro hp; exact absurd (Finset.mem_univ p) hp

lemma actC_gJp0 (v : Fin 9 → ℂ) :
    actC gJp0 v = fun p => (if fst9 p = 0 then (1 : ℂ) else -1) * v p := by
  have hd : ∀ p q : Fin 9, rho gJp0 p q = if p = q then (if fst9 p = 0 then (1 : ℝ) else -1) else 0 := by
    intro p q
    conv_lhs => rw [← idx_fst_snd p, ← idx_fst_snd q]
    rw [rho_kron, rhop_gJp0, rhom_gJp0]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [if_neg hpq]
      by_cases hf : fst9 p = fst9 q
      · have hs : snd9 p ≠ snd9 q := fun h => hpq (by rw [← idx_fst_snd p, ← idx_fst_snd q, hf, h])
        simp [hs]
      · simp [hf]
  simpa [apply_ite] using actC_diag gJp0 _ hd v

lemma actC_gJp1 (v : Fin 9 → ℂ) :
    actC gJp1 v = fun p => (if fst9 p = 1 then (1 : ℂ) else -1) * v p := by
  have hd : ∀ p q : Fin 9, rho gJp1 p q = if p = q then (if fst9 p = 1 then (1 : ℝ) else -1) else 0 := by
    intro p q
    conv_lhs => rw [← idx_fst_snd p, ← idx_fst_snd q]
    rw [rho_kron, rhop_gJp1, rhom_gJp1]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [if_neg hpq]
      by_cases hf : fst9 p = fst9 q
      · have hs : snd9 p ≠ snd9 q := fun h => hpq (by rw [← idx_fst_snd p, ← idx_fst_snd q, hf, h])
        simp [hs]
      · simp [hf]
  simpa [apply_ite] using actC_diag gJp1 _ hd v

lemma actC_gJm0 (v : Fin 9 → ℂ) :
    actC gJm0 v = fun p => (if snd9 p = 0 then (1 : ℂ) else -1) * v p := by
  have hd : ∀ p q : Fin 9, rho gJm0 p q = if p = q then (if snd9 p = 0 then (1 : ℝ) else -1) else 0 := by
    intro p q
    conv_lhs => rw [← idx_fst_snd p, ← idx_fst_snd q]
    rw [rho_kron, rhop_gJm0, rhom_gJm0]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [if_neg hpq]
      by_cases hf : fst9 p = fst9 q
      · have hs : snd9 p ≠ snd9 q := fun h => hpq (by rw [← idx_fst_snd p, ← idx_fst_snd q, hf, h])
        simp [hs]
      · simp [hf]
  simpa [apply_ite] using actC_diag gJm0 _ hd v

lemma actC_gJm1 (v : Fin 9 → ℂ) :
    actC gJm1 v = fun p => (if snd9 p = 1 then (1 : ℂ) else -1) * v p := by
  have hd : ∀ p q : Fin 9, rho gJm1 p q = if p = q then (if snd9 p = 1 then (1 : ℝ) else -1) else 0 := by
    intro p q
    conv_lhs => rw [← idx_fst_snd p, ← idx_fst_snd q]
    rw [rho_kron, rhop_gJm1, rhom_gJm1]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [if_neg hpq]
      by_cases hf : fst9 p = fst9 q
      · have hs : snd9 p ≠ snd9 q := fun h => hpq (by rw [← idx_fst_snd p, ← idx_fst_snd q, hf, h])
        simp [hs]
      · simp [hf]
  simpa [apply_ite] using actC_diag gJm1 _ hd v

lemma actC_gQp_single (a b : Fin 3) :
    actC gQp (Pi.single (idx a b) (1 : ℂ)) = Pi.single (idx (a + 1) b) (1 : ℂ) := by
  ext p
  simp only [actC, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (idx a b)]
  · conv_lhs => rw [← idx_fst_snd p]
    rw [rho_kron, rhop_gQp, rhom_gQp, Pi.single_eq_same, mul_one]
    by_cases hp : p = idx (a + 1) b
    · subst hp; simp [fst9_idx, snd9_idx]
    · rw [Pi.single_eq_of_ne hp]
      have hne : ¬ (fst9 p = a + 1 ∧ snd9 p = b) := by
        rintro ⟨h1, h2⟩; exact hp (by rw [← idx_fst_snd p, h1, h2])
      by_cases h1 : fst9 p = a + 1
      · have h2 : snd9 p ≠ b := fun h => hne ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
  · intro q _ hq; simp [Pi.single_eq_of_ne hq]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma actC_gQm_single (a b : Fin 3) :
    actC gQm (Pi.single (idx a b) (1 : ℂ)) = Pi.single (idx a (b - 1)) (1 : ℂ) := by
  ext p
  simp only [actC, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (idx a b)]
  · conv_lhs => rw [← idx_fst_snd p]
    rw [rho_kron, rhop_gQm, rhom_gQm, Pi.single_eq_same, mul_one]
    by_cases hp : p = idx a (b - 1)
    · subst hp
      have hb : b - 1 + 1 = b := sub_add_cancel b 1
      simp [fst9_idx, snd9_idx, hb]
    · rw [Pi.single_eq_of_ne hp]
      have hne : ¬ (fst9 p = a ∧ b = snd9 p + 1) := by
        rintro ⟨h1, h2⟩
        have h2' : snd9 p = b - 1 := by rw [h2, add_sub_cancel_right]
        exact hp (by rw [← idx_fst_snd p, h1, h2'])
      by_cases h1 : fst9 p = a
      · have h2 : b ≠ snd9 p + 1 := fun h => hne ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
  · intro q _ hq; simp [Pi.single_eq_of_ne hq]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma proj3_eq (a a₀ : Fin 3) :
    ((1 / 2 : ℂ) * (1 + (if a₀ = 0 then (1 : ℂ) else -1) * (if a = 0 then 1 else -1))) *
    ((1 / 2 : ℂ) * (1 + (if a₀ = 1 then (1 : ℂ) else -1) * (if a = 1 then 1 else -1))) =
      if a = a₀ then 1 else 0 := by
  fin_cases a <;> fin_cases a₀ <;> norm_num

lemma fin3_cycle_add (a₀ a : Fin 3) : a = a₀ ∨ a = a₀ + 1 ∨ a = a₀ + 1 + 1 := by
  fin_cases a₀ <;> fin_cases a <;> decide

lemma fin3_cycle_sub (b₀ b : Fin 3) : b = b₀ ∨ b = b₀ - 1 ∨ b = b₀ - 1 - 1 := by
  fin_cases b₀ <;> fin_cases b <;> decide

lemma irred_rho (W : Submodule ℂ (Fin 9 → ℂ))
    (hW : ∀ (g : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (v : Fin 9 → ℂ), v ∈ W → actC g v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ v ∈ W, v ≠ 0 := by
      by_contra hall
      apply hbot
      ext v
      simp only [Submodule.mem_bot]
      exact ⟨fun hv => by_contra fun hne => hall ⟨v, hv, hne⟩, fun h => h ▸ W.zero_mem⟩
    obtain ⟨v, hvW, hvne⟩ := hex
    have hexp : ∃ p₀ : Fin 9, v p₀ ≠ 0 := by
      by_contra hall
      exact hvne (funext fun p => by_contra fun hp => hall ⟨p, hp⟩)
    obtain ⟨p₀, hp0⟩ := hexp
    let a₀ := fst9 p₀
    let b₀ := snd9 p₀
    let s1 : ℂ := if a₀ = 0 then 1 else -1
    let s2 : ℂ := if a₀ = 1 then 1 else -1
    let s3 : ℂ := if b₀ = 0 then 1 else -1
    let s4 : ℂ := if b₀ = 1 then 1 else -1
    let v1 : Fin 9 → ℂ := ((1 / 2 : ℂ)) • (v + s1 • actC gJp0 v)
    let v2 : Fin 9 → ℂ := ((1 / 2 : ℂ)) • (v1 + s2 • actC gJp1 v1)
    let v3 : Fin 9 → ℂ := ((1 / 2 : ℂ)) • (v2 + s3 • actC gJm0 v2)
    let v4 : Fin 9 → ℂ := ((1 / 2 : ℂ)) • (v3 + s4 • actC gJm1 v3)
    have hv1W : v1 ∈ W := W.smul_mem _ (W.add_mem hvW (W.smul_mem _ (hW gJp0 v hvW)))
    have hv2W : v2 ∈ W := W.smul_mem _ (W.add_mem hv1W (W.smul_mem _ (hW gJp1 v1 hv1W)))
    have hv3W : v3 ∈ W := W.smul_mem _ (W.add_mem hv2W (W.smul_mem _ (hW gJm0 v2 hv2W)))
    have hv4W : v4 ∈ W := W.smul_mem _ (W.add_mem hv3W (W.smul_mem _ (hW gJm1 v3 hv3W)))
    have hv1_p : ∀ p : Fin 9, v1 p = (1 / 2 : ℂ) * (1 + s1 * (if fst9 p = 0 then 1 else -1)) * v p := by
      intro p; simp only [v1, Pi.smul_apply, Pi.add_apply, smul_eq_mul, actC_gJp0]; ring
    have hv2_p : ∀ p : Fin 9, v2 p = (1 / 2 : ℂ) * (1 + s2 * (if fst9 p = 1 then 1 else -1)) * v1 p := by
      intro p; simp only [v2, Pi.smul_apply, Pi.add_apply, smul_eq_mul, actC_gJp1]; ring
    have hv3_p : ∀ p : Fin 9, v3 p = (1 / 2 : ℂ) * (1 + s3 * (if snd9 p = 0 then 1 else -1)) * v2 p := by
      intro p; simp only [v3, Pi.smul_apply, Pi.add_apply, smul_eq_mul, actC_gJm0]; ring
    have hv4_p : ∀ p : Fin 9, v4 p = (1 / 2 : ℂ) * (1 + s4 * (if snd9 p = 1 then 1 else -1)) * v3 p := by
      intro p; simp only [v4, Pi.smul_apply, Pi.add_apply, smul_eq_mul, actC_gJm1]; ring
    have hv4_eq : v4 = v p₀ • Pi.single p₀ (1 : ℂ) := by
      ext p
      rw [hv4_p p, hv3_p p, hv2_p p, hv1_p p]
      have hrearr :
          (1 / 2 : ℂ) * (1 + s4 * if snd9 p = 1 then 1 else -1) *
            ((1 / 2 : ℂ) * (1 + s3 * if snd9 p = 0 then 1 else -1) *
              ((1 / 2 : ℂ) * (1 + s2 * if fst9 p = 1 then 1 else -1) *
                ((1 / 2 : ℂ) * (1 + s1 * if fst9 p = 0 then 1 else -1) * v p))) =
          (((1 / 2 : ℂ) * (1 + s1 * if fst9 p = 0 then 1 else -1)) *
            ((1 / 2 : ℂ) * (1 + s2 * if fst9 p = 1 then 1 else -1))) *
          (((1 / 2 : ℂ) * (1 + s3 * if snd9 p = 0 then 1 else -1)) *
            ((1 / 2 : ℂ) * (1 + s4 * if snd9 p = 1 then 1 else -1))) * v p := by ring
      rw [hrearr]
      dsimp only [s1, s2, s3, s4]
      rw [proj3_eq (fst9 p) a₀, proj3_eq (snd9 p) b₀]
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hp : p = p₀
      · subst hp
        rw [Pi.single_eq_same, mul_one]
        simp [a₀, b₀]
      · rw [Pi.single_eq_of_ne hp, mul_zero]
        by_cases h1 : fst9 p = a₀
        · have h2 : snd9 p ≠ b₀ := fun h => hp (by rw [← idx_fst_snd p, ← idx_fst_snd p₀, h1, h])
          simp [h1, h2]
        · simp [h1]
    have hsingle0 : Pi.single (idx a₀ b₀) (1 : ℂ) ∈ W := by
      rw [idx_fst_snd]
      have hsmul : (v p₀)⁻¹ • v4 ∈ W := W.smul_mem _ hv4W
      rw [hv4_eq, smul_smul, inv_mul_cancel₀ hp0, one_smul] at hsmul
      exact hsmul
    have hsingle_a : ∀ a : Fin 3, Pi.single (idx a b₀) (1 : ℂ) ∈ W := by
      have h1 : Pi.single (idx (a₀ + 1) b₀) (1 : ℂ) ∈ W := by
        simpa [actC_gQp_single] using hW gQp _ hsingle0
      have h2 : Pi.single (idx (a₀ + 1 + 1) b₀) (1 : ℂ) ∈ W := by
        simpa [actC_gQp_single] using hW gQp _ h1
      intro a
      rcases fin3_cycle_add a₀ a with rfl | rfl | rfl
      · exact hsingle0
      · exact h1
      · exact h2
    have hsingle_all : ∀ a b : Fin 3, Pi.single (idx a b) (1 : ℂ) ∈ W := by
      intro a
      have hb0 := hsingle_a a
      have hb1 : Pi.single (idx a (b₀ - 1)) (1 : ℂ) ∈ W := by
        simpa [actC_gQm_single] using hW gQm _ hb0
      have hb2 : Pi.single (idx a (b₀ - 1 - 1)) (1 : ℂ) ∈ W := by
        simpa [actC_gQm_single] using hW gQm _ hb1
      intro b
      rcases fin3_cycle_sub b₀ b with rfl | rfl | rfl
      · exact hb0
      · exact hb1
      · exact hb2
    rw [eq_top_iff]
    intro w _
    have hw_eq : w = ∑ p : Fin 9, w p • Pi.single p (1 : ℂ) := by
      ext q
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hw_eq]
    refine W.sum_mem fun p _ => W.smul_mem (w p) ?_
    rw [← idx_fst_snd p]
    exact hsingle_all (fst9 p) (snd9 p)

-- Subspaces sigma (dim 2) and tau (dim 7 = 9 - 2).
def sigmaSub : Submodule ℝ (Fin 9 → ℝ) where
  carrier := {v | ∀ p : Fin 9, p ≠ idx 0 0 → p ≠ idx 1 0 → v p = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' ha hb p h0 h1 := by simp [ha p h0 h1, hb p h0 h1]
  smul_mem' c _ hv p h0 h1 := by simp [hv p h0 h1]

def tauSub : Submodule ℝ (Fin 9 → ℝ) where
  carrier := {v | v (idx 2 1) = 0 ∧ v (idx 2 2) = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  smul_mem' c _ hv := ⟨by simp [hv.1], by simp [hv.2]⟩

lemma finrank_sigmaSub : Module.finrank ℝ sigmaSub = 2 := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] sigmaSub :=
    { toFun := fun u =>
        ⟨u 0 • Pi.single (idx 0 0) 1 + u 1 • Pi.single (idx 1 0) 1,
          fun p h0 h1 => by simp [Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1]⟩
      invFun := fun v => ![v.1 (idx 0 0), v.1 (idx 1 0)]
      map_add' := fun u w => by ext p; simp; ring
      map_smul' := fun c u => by ext p; simp; ring
      left_inv := fun u => by
        ext i; fin_cases i <;> simp [idx]
      right_inv := fun v => by
        ext p
        by_cases h0 : p = idx 0 0
        · subst h0; simp [idx]
        · by_cases h1 : p = idx 1 0
          · subst h1; simp [idx]
          · simp [Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1, v.2 p h0 h1] }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

lemma finrank_tauSub : Module.finrank ℝ tauSub = 7 := by
  let inc : Fin 7 → Fin 9 := fun i => ⟨i.val, by omega⟩
  let e : (Fin 7 → ℝ) ≃ₗ[ℝ] tauSub :=
    { toFun := fun u =>
        ⟨fun p => if h : p.val < 7 then u ⟨p.val, h⟩ else 0,
          ⟨by simp [idx], by simp [idx]⟩⟩
      invFun := fun v i => v.1 (inc i)
      map_add' := fun u w => by
        ext p; by_cases h : p.val < 7 <;> simp [h]
      map_smul' := fun c u => by
        ext p; by_cases h : p.val < 7 <;> simp [h]
      left_inv := fun u => by
        ext i; simp [inc]
      right_inv := fun v => by
        ext p
        dsimp only
        split_ifs with hp
        · rfl
        · have hp78 : p = idx 2 1 ∨ p = idx 2 2 := by
            fin_cases p <;> simp [idx] at hp ⊢
          rcases hp78 with rfl | rfl
          · exact v.2.1.symm
          · exact v.2.2.symm }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

lemma sigma_le_tau : sigmaSub ≤ tauSub := by
  intro v hv
  exact ⟨hv (idx 2 1) (by decide) (by decide), hv (idx 2 2) (by decide) (by decide)⟩

lemma orbit_meets_tau (g : Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    ∃ v : Fin 9 → ℝ, v ∈ sigmaSub ∧ v ≠ 0 ∧ Matrix.mulVec (rho g) v ∈ tauSub := by
  let c0 : ℝ := rhop g 2 0
  let c1 : ℝ := rhop g 2 1
  have hmul_row2 : ∀ (x0 x1 : ℝ) (b' : Fin 3),
      Matrix.mulVec (rho g) (x0 • Pi.single (idx 0 0) 1 + x1 • Pi.single (idx 1 0) 1) (idx 2 b') =
        (c0 * x0 + c1 * x1) * rhom g b' 0 := by
    intro x0 x1 b'
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ j : Fin 9, rho g (idx 2 b') j * (x0 * (Pi.single (M := fun _ => ℝ) (idx 0 0) 1) j) =
        rho g (idx 2 b') (idx 0 0) * x0 := by
      rw [Finset.sum_eq_single (idx 0 0)]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∑ j : Fin 9, rho g (idx 2 b') j * (x1 * (Pi.single (M := fun _ => ℝ) (idx 1 0) 1) j) =
        rho g (idx 2 b') (idx 1 0) * x1 := by
      rw [Finset.sum_eq_single (idx 1 0)]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2, rho_kron, rho_kron]
    dsimp only [c0, c1]
    ring
  by_cases hc : c0 = 0 ∧ c1 = 0
  · refine ⟨(1 : ℝ) • Pi.single (idx 0 0) 1 + (0 : ℝ) • Pi.single (idx 1 0) 1, ?_, ?_, ?_⟩
    · intro p h0 _; simp [Pi.single_eq_of_ne h0]
    · intro hzero
      have h0 := congrFun hzero (idx 0 0)
      simp [idx] at h0
    · exact ⟨by rw [hmul_row2, hc.1, hc.2]; ring, by rw [hmul_row2, hc.1, hc.2]; ring⟩
  · refine ⟨c1 • Pi.single (idx 0 0) 1 + (-c0) • Pi.single (idx 1 0) 1, ?_, ?_, ?_⟩
    · intro p h0 h1; simp [Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1]
    · intro hzero
      have h0 := congrFun hzero (idx 0 0)
      have h1 := congrFun hzero (idx 1 0)
      simp [idx] at h0 h1
      exact hc ⟨h1, h0⟩
    · exact ⟨by rw [hmul_row2]; ring, by rw [hmul_row2]; ring⟩

end

end Mo460225Proof

theorem OMA.solution : type_of% @OMA.S_mo_460225.main := by
  intro hall
  exact hall 4 9 (by norm_num) (by norm_num) Mo460225Proof.rho Mo460225Proof.continuous_rho
    Mo460225Proof.irred_rho
    ⟨Mo460225Proof.sigmaSub, Mo460225Proof.tauSub,
      Mo460225Proof.finrank_sigmaSub, Mo460225Proof.finrank_tauSub,
      Mo460225Proof.sigma_le_tau, Mo460225Proof.orbit_meets_tau⟩
