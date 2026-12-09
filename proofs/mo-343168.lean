import OMAStatements.S_mo_343168

open OMA.S_mo_343168 Matrix

namespace MO343168

def A3m {R : Type} [CommRing R] (k : R) : Matrix (Fin 6) (Fin 6) R :=
  !![1, 0, 0, 0, 0, 0;
     0, 1 + k^2, 0, k, 0, 0;
     0, 0, 1 + k^2, 0, -k, 0;
     0, k, 0, 1, 0, 0;
     0, 0, -k, 0, 1, 0;
     0, 0, 0, 0, 0, 1]

def A1m {R : Type} [CommRing R] (k : R) : Matrix (Fin 6) (Fin 6) R :=
  !![1 + k^2, k, 0, 0, 0, 0;
     k, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 1 + k^2, -k;
     0, 0, 0, 0, -k, 1]

def A2m {R : Type} [CommRing R] (k : R) : Matrix (Fin 6) (Fin 6) R :=
  !![1, 0, 0, 0, 0, 0;
     0, 1 + k^2, k, 0, 0, 0;
     0, k, 1, 0, 0, 0;
     0, 0, 0, 1 + k^2, -k, 0;
     0, 0, 0, -k, 1, 0;
     0, 0, 0, 0, 0, 1]

def gm {R : Type} [CommRing R] (k : R) : Matrix (Fin 6) (Fin 6) R :=
  !![1 + k^2, k * (1 + k^2), k^2, 0, 0, 0;
     k * (1 + k^2), (1 + k^2)^2, k * (1 + k^2), k * (1 + k^2), -k^2, 0;
     0, k * (1 + k^2), 1 + k^2, k^2 * (1 + k^2), -(k * (1 + k^2)), k^2;
     k^2, k * (1 + k^2), k^2, 1 + k^2, -k, 0;
     0, -k^2, -k, -(k * (1 + k^2)), 1 + k^2, -k;
     0, 0, 0, k^2, -k, 1]

theorem gm_eq {R : Type} [CommRing R] (k : R) : A3m k * A1m k * A2m k = gm k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A3m, A1m, A2m, gm, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem gm_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (k : R) :
    (gm k).map f = gm (f k) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gm]

def N1 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -1;
     0, 0, 0, 0, 0, 0]

def N2 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, -1, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0]

def N3 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, -1, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0]

theorem Jmat_lit (R : Type) [Zero R] [One R] : Jmat R =
    !![0, 0, 0, 0, 0, 1;
       0, 0, 0, 0, 1, 0;
       0, 0, 0, 1, 0, 0;
       0, 0, 1, 0, 0, 0;
       0, 1, 0, 0, 0, 0;
       1, 0, 0, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Jmat]

theorem pow_one_add (N : Matrix (Fin 6) (Fin 6) ℤ) (h : N * N = 0) (n : ℕ) :
    (1 + N) ^ n = 1 + (n : ℤ) • N := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    have e : (1 + (n : ℤ) • N) * (1 + N) = 1 + ((n : ℤ) + 1) • N + (n : ℤ) • (N * N) := by
      simp only [mul_add, add_mul, smul_mul_assoc, mul_one, one_mul, add_smul, one_smul]
      abel
    rw [e, h]
    simp

theorem det_one_add_upper (N : Matrix (Fin 6) (Fin 6) ℤ) (h : (1 + N).BlockTriangular id)
    (hd : ∀ i, N i i = 0) : (1 + N).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular h]
  simp [hd]

theorem N1_sq : N1 * N1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N1, Matrix.mul_apply, Fin.sum_univ_succ]

theorem N2_sq : N2 * N2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N2, Matrix.mul_apply, Fin.sum_univ_succ]

theorem N3_sq : N3 * N3 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N3, Matrix.mul_apply, Fin.sum_univ_succ]

theorem N1T_sq : N1ᵀ * N1ᵀ = 0 := by
  rw [← Matrix.transpose_mul, N1_sq]; simp

theorem N2T_sq : N2ᵀ * N2ᵀ = 0 := by
  rw [← Matrix.transpose_mul, N2_sq]; simp

theorem N3T_sq : N3ᵀ * N3ᵀ = 0 := by
  rw [← Matrix.transpose_mul, N3_sq]; simp

theorem tri1 : (1 + N1).BlockTriangular id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) | simp [N1]

theorem tri2 : (1 + N2).BlockTriangular id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) | simp [N2]

theorem tri3 : (1 + N3).BlockTriangular id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) | simp [N3]

theorem det1 : (1 + N1).det = 1 :=
  det_one_add_upper N1 tri1 (by intro i; fin_cases i <;> simp [N1])
theorem det2 : (1 + N2).det = 1 :=
  det_one_add_upper N2 tri2 (by intro i; fin_cases i <;> simp [N2])
theorem det3 : (1 + N3).det = 1 :=
  det_one_add_upper N3 tri3 (by intro i; fin_cases i <;> simp [N3])

theorem det1T : (1 + N1ᵀ).det = 1 := by
  have : (1 + N1ᵀ) = (1 + N1)ᵀ := by simp [Matrix.transpose_add]
  rw [this, Matrix.det_transpose, det1]

theorem det2T : (1 + N2ᵀ).det = 1 := by
  have : (1 + N2ᵀ) = (1 + N2)ᵀ := by simp [Matrix.transpose_add]
  rw [this, Matrix.det_transpose, det2]

theorem det3T : (1 + N3ᵀ).det = 1 := by
  have : (1 + N3ᵀ) = (1 + N3)ᵀ := by simp [Matrix.transpose_add]
  rw [this, Matrix.det_transpose, det3]

theorem lit1 : (1 + N1) =
    !![1, 1, 0, 0, 0, 0;
       0, 1, 0, 0, 0, 0;
       0, 0, 1, 0, 0, 0;
       0, 0, 0, 1, 0, 0;
       0, 0, 0, 0, 1, -1;
       0, 0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N1]

theorem lit2 : (1 + N2) =
    !![1, 0, 0, 0, 0, 0;
       0, 1, 1, 0, 0, 0;
       0, 0, 1, 0, 0, 0;
       0, 0, 0, 1, -1, 0;
       0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N2]

theorem lit3 : (1 + N3) =
    !![1, 0, 0, 0, 0, 0;
       0, 1, 0, 1, 0, 0;
       0, 0, 1, 0, -1, 0;
       0, 0, 0, 1, 0, 0;
       0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N3]

theorem lit1T : (1 + N1ᵀ) = (1 + N1)ᵀ := by simp [Matrix.transpose_add]
theorem lit2T : (1 + N2ᵀ) = (1 + N2)ᵀ := by simp [Matrix.transpose_add]
theorem lit3T : (1 + N3ᵀ) = (1 + N3)ᵀ := by simp [Matrix.transpose_add]

theorem orth1 : (1 + N1)ᵀ * Jmat ℤ * (1 + N1) = Jmat ℤ := by
  rw [lit1, Jmat_lit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem orth2 : (1 + N2)ᵀ * Jmat ℤ * (1 + N2) = Jmat ℤ := by
  rw [lit2, Jmat_lit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem orth3 : (1 + N3)ᵀ * Jmat ℤ * (1 + N3) = Jmat ℤ := by
  rw [lit3, Jmat_lit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem orth1T : (1 + N1ᵀ)ᵀ * Jmat ℤ * (1 + N1ᵀ) = Jmat ℤ := by
  rw [lit1T, lit1, Jmat_lit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem orth2T : (1 + N2ᵀ)ᵀ * Jmat ℤ * (1 + N2ᵀ) = Jmat ℤ := by
  rw [lit2T, lit2, Jmat_lit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem orth3T : (1 + N3ᵀ)ᵀ * Jmat ℤ * (1 + N3ᵀ) = Jmat ℤ := by
  rw [lit3T, lit3, Jmat_lit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]


def mkS (M : Matrix (Fin 6) (Fin 6) ℤ) (hd : M.det = 1) (ho : Mᵀ * Jmat ℤ * M = Jmat ℤ) :
    SO6Z :=
  ⟨⟨M, hd⟩, ho⟩

def y1 : SO6Z := mkS (1 + N1) det1 orth1
def y2 : SO6Z := mkS (1 + N2) det2 orth2
def y3 : SO6Z := mkS (1 + N3) det3 orth3
def z1 : SO6Z := mkS (1 + N1ᵀ) det1T orth1T
def z2 : SO6Z := mkS (1 + N2ᵀ) det2T orth2T
def z3 : SO6Z := mkS (1 + N3ᵀ) det3T orth3T

theorem hA3 (k : ℤ) : (1 + k • N3) * (1 + k • N3ᵀ) = A3m k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A3m, N3, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, -zsmul_eq_mul] <;> ring

theorem hA1 (k : ℤ) : (1 + k • N1) * (1 + k • N1ᵀ) = A1m k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A1m, N1, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, -zsmul_eq_mul] <;> ring

theorem hA2 (k : ℤ) : (1 + k • N2) * (1 + k • N2ᵀ) = A2m k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A2m, N2, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, -zsmul_eq_mul] <;> ring

theorem coe_gZ (k : ℕ) :
    ((((y3 ^ k * z3 ^ k) * (y1 ^ k * z1 ^ k) * (y2 ^ k * z2 ^ k) : SO6Z) :
      Matrix.SpecialLinearGroup (Fin 6) ℤ) : Matrix (Fin 6) (Fin 6) ℤ) = gm (k : ℤ) := by
  simp only [Subgroup.coe_mul, Subgroup.coe_pow, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_pow]
  have h3 : ((y3 : Matrix.SpecialLinearGroup (Fin 6) ℤ) : Matrix (Fin 6) (Fin 6) ℤ) = 1 + N3 :=
    rfl
  have h1 : ((y1 : Matrix.SpecialLinearGroup (Fin 6) ℤ) : Matrix (Fin 6) (Fin 6) ℤ) = 1 + N1 :=
    rfl
  have h2 : ((y2 : Matrix.SpecialLinearGroup (Fin 6) ℤ) : Matrix (Fin 6) (Fin 6) ℤ) = 1 + N2 :=
    rfl
  have k3 : ((z3 : Matrix.SpecialLinearGroup (Fin 6) ℤ) : Matrix (Fin 6) (Fin 6) ℤ) = 1 + N3ᵀ :=
    rfl
  have k1 : ((z1 : Matrix.SpecialLinearGroup (Fin 6) ℤ) : Matrix (Fin 6) (Fin 6) ℤ) = 1 + N1ᵀ :=
    rfl
  have k2 : ((z2 : Matrix.SpecialLinearGroup (Fin 6) ℤ) : Matrix (Fin 6) (Fin 6) ℤ) = 1 + N2ᵀ :=
    rfl
  rw [h3, h1, h2, k3, k1, k2, pow_one_add _ N3_sq, pow_one_add _ N1_sq, pow_one_add _ N2_sq,
    pow_one_add _ N3T_sq, pow_one_add _ N1T_sq, pow_one_add _ N2T_sq, hA3, hA1, hA2, gm_eq]

def Bm {R : Type} [CommRing R] (p q r : R) : Matrix (Fin 6) (Fin 6) R :=
  !![1, 0, 0, q, r, 0;
     0, 1, 0, p, 0, -r;
     0, 0, 1, 0, -p, -q;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1]

theorem Bm_mul_neg {R : Type} [CommRing R] (p q r : R) :
    Bm p q r * Bm (-p) (-q) (-r) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Bm, Matrix.mul_apply, Fin.sum_univ_succ]

def Orth (M : Matrix (Fin 6) (Fin 6) ℂ) : Prop := Mᵀ * Jmat ℂ * M = Jmat ℂ

theorem Orth_mul {A B : Matrix (Fin 6) (Fin 6) ℂ} (hA : Orth A) (hB : Orth B) : Orth (A * B) := by
  unfold Orth at *
  calc (A * B)ᵀ * Jmat ℂ * (A * B) = Bᵀ * (Aᵀ * Jmat ℂ * A) * B := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Jmat ℂ := by rw [hA, hB]

theorem Bm_orth (p q r : ℂ) : Orth (Bm p q r) := by
  unfold Orth
  rw [Jmat_lit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Bm, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Bm_tri (p q r : ℂ) : (Bm p q r).BlockTriangular id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) | simp [Bm]

theorem e11_mul_T : e11 * e11ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e11, Matrix.mul_apply, Fin.sum_univ_succ]

theorem e11_orth_T : Orth e11ᵀ := by
  unfold Orth
  rw [Jmat_lit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e11, Matrix.mul_apply, Fin.sum_univ_succ]

theorem gm_orth (k : ℂ) : Orth (gm k) := by
  unfold Orth
  rw [Jmat_lit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gm, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem b2_tri (k : ℂ) (hk : k ≠ 0) :
    (e11ᵀ * Bm (-((1 + k^2) / k)) (-((1 + k^2) / k^2)) (-((1 + k^2) / k^3)) * gm k).BlockTriangular
      id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) |
    (simp [e11, Bm, gm, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp <;> ring)

theorem main_thm : ∀ G : Subgroup SO6Z, G.Normal → G.index ≠ 0 →
    ∃ g ∈ G, ∃ b₁ b₂ : Matrix (Fin 6) (Fin 6) ℂ, IsBorel b₁ ∧ IsBorel b₂ ∧
      ((g : Matrix.SpecialLinearGroup (Fin 6) ℤ) : Matrix (Fin 6) (Fin 6) ℤ).map
        (Int.castRingHom ℂ) = b₁ * e11 * b₂ := by
  intro G hG hk
  have hy : ∀ y : SO6Z, y ^ G.index ∈ G := fun y => G.pow_index_mem y
  have hmem : (y3 ^ G.index * z3 ^ G.index) * (y1 ^ G.index * z1 ^ G.index) *
      (y2 ^ G.index * z2 ^ G.index) ∈ G :=
    G.mul_mem (G.mul_mem (G.mul_mem (hy y3) (hy z3)) (G.mul_mem (hy y1) (hy z1)))
      (G.mul_mem (hy y2) (hy z2))
  refine ⟨_, hmem, ?_⟩
  rw [coe_gZ, gm_map]
  have hk0 : ((G.index : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hk
  have hcast : (Int.castRingHom ℂ) ((G.index : ℕ) : ℤ) = ((G.index : ℕ) : ℂ) := by simp
  rw [hcast]
  generalize ((G.index : ℕ) : ℂ) = kC at hk0 ⊢
  refine ⟨Bm ((1 + kC^2) / kC) ((1 + kC^2) / kC^2) ((1 + kC^2) / kC^3),
    e11ᵀ * Bm (-((1 + kC^2) / kC)) (-((1 + kC^2) / kC^2)) (-((1 + kC^2) / kC^3)) * gm kC,
    ⟨Bm_tri _ _ _, Bm_orth _ _ _⟩,
    ⟨b2_tri kC hk0, Orth_mul (Orth_mul e11_orth_T (Bm_orth _ _ _)) (gm_orth kC)⟩, ?_⟩
  calc gm kC = (Bm ((1 + kC^2) / kC) ((1 + kC^2) / kC^2) ((1 + kC^2) / kC^3) *
        Bm (-((1 + kC^2) / kC)) (-((1 + kC^2) / kC^2)) (-((1 + kC^2) / kC^3))) * gm kC := by
        rw [Bm_mul_neg, one_mul]
    _ = Bm ((1 + kC^2) / kC) ((1 + kC^2) / kC^2) ((1 + kC^2) / kC^3) * (e11 * e11ᵀ) *
        Bm (-((1 + kC^2) / kC)) (-((1 + kC^2) / kC^2)) (-((1 + kC^2) / kC^3)) * gm kC := by
        rw [e11_mul_T, mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

end MO343168

theorem OMA.solution : type_of% @OMA.S_mo_343168.main := MO343168.main_thm
