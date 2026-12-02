import OMAStatements.S_mo_455888
import Mathlib

open Matrix
open OMA.S_mo_455888

namespace OMA.P_mo_455888

/-- The index bijection between `Fin 2 ⊕ Fin 2` and `Fin 4`. -/
def e : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun := Sum.elim ![0, 1] ![2, 3]
  invFun := ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]
  left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Reindex a sum-indexed matrix by `Fin 4`. -/
def down (g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  g.submatrix e.symm e.symm

/-- Reindex a `Fin 4` matrix by the sum type. -/
def up (M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  M.submatrix e e

/-- The standard symplectic matrix, indexed by `Fin 4`. -/
def J4 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]

/-- `down` is multiplicative. -/
lemma down_mul (g h : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
    down (g * h) = down g * down h := by
  simp [down, Matrix.submatrix_mul_equiv]

/-- `up` is multiplicative. -/
lemma up_mul (g h : Matrix (Fin 4) (Fin 4) ℂ) : up (g * h) = up g * up h := by
  simp [up, Matrix.submatrix_mul_equiv]

/-- `down` of one. -/
lemma down_one : down 1 = 1 := by simp [down]

/-- `up` of one. -/
lemma up_one : up 1 = 1 := by simp [up]

/-- `down` after `up`. -/
lemma down_up (M : Matrix (Fin 4) (Fin 4) ℂ) : down (up M) = M := by
  simp [down, up]

/-- `up` after `down`. -/
lemma up_down (g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) : up (down g) = g := by
  simp [down, up]

/-- `down` commutes with transpose. -/
lemma down_transpose (g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
    down gᵀ = (down g)ᵀ := by
  simp [down]

/-- The reindexed standard symplectic matrix. -/
lemma down_J : down (J (Fin 2) ℂ) = J4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [down, e, J, J4]

/-- The standard symplectic matrix is `up J4`. -/
lemma up_J4 : up J4 = J (Fin 2) ℂ := by
  rw [← down_J, up_down]

/-- Symplectic matrices in `Fin 4` coordinates. -/
lemma down_symp {g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ}
    (hg : g ∈ symplecticGroup (Fin 2) ℂ) : (down g)ᵀ * J4 * down g = J4 := by
  have h := SymplecticGroup.mem_iff'.mp hg
  rw [← down_J, ← down_transpose, ← down_mul, ← down_mul, h]

/-- The basis of the five dimensional space `W` of antisymmetric matrices. -/
def A : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; -1, 0, 0, 0],
    !![0, 0, 0, 0; 0, 0, 1, 0; 0, -1, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0],
    !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]]

/-- Row index of the coordinate functionals. -/
def P : Fin 5 → Fin 4 := ![0, 0, 1, 2, 0]

/-- Column index of the coordinate functionals. -/
def Q : Fin 5 → Fin 4 := ![1, 3, 2, 3, 2]

/-- The five dimensional representation on `W`, as a function of a `4 × 4` matrix. -/
def R (g : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j => (g * A j * gᵀ) (P i) (Q i)

/-- Membership in the space `W`. -/
def InW (X : Matrix (Fin 4) (Fin 4) ℂ) : Prop := Xᵀ = -X ∧ X 0 2 + X 1 3 = 0

/-- Elements of `W` are recovered from their coordinates. -/
lemma recon {X : Matrix (Fin 4) (Fin 4) ℂ} (h : InW X) :
    X = ∑ k, X (P k) (Q k) • A k := by
  obtain ⟨h1, h2⟩ := h
  have ha : ∀ i j, X j i = -X i j := fun i j => by
    have := congrFun (congrFun h1 i) j
    simpa using this
  have h00 := ha 0 0
  have h11 := ha 1 1
  have h22 := ha 2 2
  have h33 := ha 3 3
  have d0 : X 0 0 = 0 := by linear_combination (1 / 2 : ℂ) * h00
  have d1 : X 1 1 = 0 := by linear_combination (1 / 2 : ℂ) * h11
  have d2 : X 2 2 = 0 := by linear_combination (1 / 2 : ℂ) * h22
  have d3 : X 3 3 = 0 := by linear_combination (1 / 2 : ℂ) * h33
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_five, A, P, Q, Matrix.add_apply, d0, d1, d2, d3,
      ha 0 1, ha 0 2, ha 0 3, ha 1 2, ha 1 3, ha 2 3] <;>
    first
      | linear_combination h2
      | linear_combination (-1 : ℂ) * h2

/-- The basis matrices lie in `W`. -/
lemma A_InW (j : Fin 5) : InW (A j) := by
  constructor
  · ext a b
    fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [A]
  · fin_cases j <;> simp [A]

/-- For antisymmetric matrices, the defining functional of `W` is a trace. -/
lemma trace_J4 {X : Matrix (Fin 4) (Fin 4) ℂ} (h1 : Xᵀ = -X) :
    (X * J4).trace = 2 * (X 0 2 + X 1 3) := by
  have ha : ∀ i j, X j i = -X i j := fun i j => by
    have := congrFun (congrFun h1 i) j
    simpa using this
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, J4, ha 0 2, ha 1 3]
  ring

/-- The space `W` is stable under the action of symplectic matrices. -/
lemma act_InW {g : Matrix (Fin 4) (Fin 4) ℂ} (hg : gᵀ * J4 * g = J4)
    {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : InW X) : InW (g * X * gᵀ) := by
  have h1 : (g * X * gᵀ)ᵀ = -(g * X * gᵀ) := by
    simp [Matrix.transpose_mul, hX.1, Matrix.mul_assoc]
  refine ⟨h1, ?_⟩
  have h2 := trace_J4 h1
  have h3 := trace_J4 hX.1
  have h4 : (g * X * gᵀ * J4).trace = (X * J4).trace := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc gᵀ, hg]
  rw [h4, h3, hX.2] at h2
  linear_combination (-1 / 2 : ℂ) * h2

/-- `R` is multiplicative on symplectic matrices. -/
lemma R_mul (g : Matrix (Fin 4) (Fin 4) ℂ) {h : Matrix (Fin 4) (Fin 4) ℂ}
    (hh : hᵀ * J4 * h = J4) : R (g * h) = R g * R h := by
  ext i j
  have hY := recon (act_InW hh (A_InW j))
  have e1 : g * h * A j * (g * h)ᵀ = g * (h * A j * hᵀ) * gᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have e2 : g * (h * A j * hᵀ) * gᵀ
      = ∑ k, (h * A j * hᵀ) (P k) (Q k) • (g * A k * gᵀ) := by
    conv_lhs => rw [hY]
    simp [Matrix.mul_sum, Matrix.sum_mul]
  rw [Matrix.mul_apply]
  simp only [R, Matrix.of_apply]
  rw [e1, e2]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- `R 1 = 1`. -/
lemma R_one : R 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R, A, P, Q]

/-- The five dimensional representation of `Sp(2)`. -/
def rho : ↥(Sp 2) →* Matrix (Fin 5) (Fin 5) ℂ where
  toFun g := R (down g.1)
  map_one' := by simp [down_one, R_one]
  map_mul' g h := by
    simp only [Submonoid.coe_mul, down_mul]
    exact R_mul _ (down_symp h.2.1)

/-- `rho` is continuous. -/
lemma rho_continuous : Continuous rho := by
  have h0 : Continuous fun g : ↥(Sp 2) => down g.1 :=
    Continuous.matrix_submatrix continuous_subtype_val _ _
  refine continuous_matrix fun i j => ?_
  exact ((h0.matrix_mul continuous_const).matrix_mul h0.matrix_transpose).matrix_elem _ _

/-- The trace of an idempotent complex matrix is a natural number. -/
lemma idem_trace {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (hT : T * T = T) :
    ∃ k : ℕ, T.trace = k := by
  have h1 : IsIdempotentElem (Matrix.toLin' T) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hT]
  refine ⟨Module.finrank ℂ (LinearMap.range (Matrix.toLin' T)), ?_⟩
  rw [← Matrix.trace_toLin'_eq]
  exact (LinearMap.IsIdempotentElem.isProj_range _ h1).trace

/-- A `Fin 4` unitary matrix gives a sum-indexed unitary matrix. -/
lemma up_unitary {M : Matrix (Fin 4) (Fin 4) ℂ} (h : M * Mᴴ = 1) :
    up M ∈ unitaryGroup (Fin 2 ⊕ Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have : (up M)ᴴ = up Mᴴ := by simp [up]
  rw [this, ← up_mul, h, up_one]

/-- A `Fin 4` symplectic unitary matrix gives an element of `Sp 2`. -/
lemma up_mem_Sp {M : Matrix (Fin 4) (Fin 4) ℂ} (h1 : M * J4 * Mᵀ = J4) (h2 : M * Mᴴ = 1) :
    up M ∈ Sp 2 := by
  refine ⟨?_, up_unitary h2⟩
  show up M ∈ symplecticGroup (Fin 2) ℂ
  rw [SymplecticGroup.mem_iff, ← up_J4]
  have : (up M)ᵀ = up Mᵀ := by simp [up]
  rw [this, ← up_mul, ← up_mul, h1]

/-- Transposed symplectic condition from the usual one. -/
lemma symp_transpose {M : Matrix (Fin 4) (Fin 4) ℂ} (h1 : M * J4 * Mᵀ = J4) (h2 : M * Mᴴ = 1) :
    Mᵀ * J4 * M = J4 := by
  have := down_symp (up_mem_Sp h1 h2).1
  rwa [down_up] at this

/-- Value of `rho` on an explicit element. -/
lemma rho_up {M : Matrix (Fin 4) (Fin 4) ℂ} (h : up M ∈ Sp 2) : rho ⟨up M, h⟩ = R M := by
  show R (down (up M)) = R M
  rw [down_up]

/-- The diagonal matrix `diag(-1,-1,1,1)`. -/
def Mg : Matrix (Fin 4) (Fin 4) ℂ := !![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The diagonal matrix `diag(-1,1,-1,1)`. -/
def Mh : Matrix (Fin 4) (Fin 4) ℂ := !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]

/-- The permutation matrix swapping coordinates 1 and 2. -/
def S12 : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1]

/-- The permutation matrix swapping coordinates 0 and 1. -/
def S01 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- Explicit computation. -/
lemma Mg_unit : Mg * Mgᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Mg, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit computation. -/
lemma Mh_unit : Mh * Mhᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Mh, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit computation. -/
lemma S12_unit : S12 * S12ᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S12, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit computation. -/
lemma S01_unit : S01 * S01ᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S01, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit computation. -/
lemma Mh_symp : Mh * J4 * Mhᵀ = J4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Mh, J4, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit computation. -/
lemma Mg_sq : Mg * Mg = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Mg, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit computation. -/
lemma Mh_sq : Mh * Mh = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Mh, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit computation. -/
lemma S12_sq : S12 * S12 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S12, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit computation. -/
lemma S01_sq : S01 * S01 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S01, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit computation. -/
lemma Mg_Mh : Mg * Mh = Mh * Mg := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Mg, Mh, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit computation. -/
lemma conj12 : S12 * Mg * S12 = Mh := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S12, Mg, Mh, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit computation. -/
lemma conj01 : S01 * (Mg * Mh) * S01 = Mh := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S01, Mg, Mh, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit computation. -/
lemma trace_R_Mh : (R Mh).trace = -3 := by
  simp [R, Matrix.trace, Fin.sum_univ_five, A, P, Q, Mh, Matrix.mul_apply, Fin.sum_univ_four]
  norm_num

/-- Key algebraic obstruction: three commuting involutions of trace `-3` in dimension five. -/
lemma no_invol (X Y : Matrix (Fin 5) (Fin 5) ℂ) (hX : X * X = 1) (hY : Y * Y = 1)
    (hXY : X * Y = Y * X) (tX : X.trace = -3) (tY : Y.trace = -3) (tXY : (X * Y).trace = -3) :
    False := by
  have c1 : (1 + Y) * (1 + X) = (1 + X) * (1 + Y) := by
    simp only [mul_add, add_mul, mul_one, one_mul, hXY]
    abel
  have sX : (1 + X) * (1 + X) = (2 : ℂ) • (1 + X) := by
    simp only [mul_add, add_mul, mul_one, one_mul, hX, two_smul]
    abel
  have sY : (1 + Y) * (1 + Y) = (2 : ℂ) • (1 + Y) := by
    simp only [mul_add, add_mul, mul_one, one_mul, hY, two_smul]
    abel
  have hT : ((1 + X) * (1 + Y)) * ((1 + X) * (1 + Y)) = (4 : ℂ) • ((1 + X) * (1 + Y)) := by
    calc ((1 + X) * (1 + Y)) * ((1 + X) * (1 + Y))
        = (1 + X) * ((1 + Y) * (1 + X)) * (1 + Y) := by simp only [mul_assoc]
      _ = ((1 + X) * (1 + X)) * ((1 + Y) * (1 + Y)) := by rw [c1]; simp only [mul_assoc]
      _ = (4 : ℂ) • ((1 + X) * (1 + Y)) := by
        rw [sX, sY, smul_mul_smul_comm]; norm_num
  have hQ : ((1 / 4 : ℂ) • ((1 + X) * (1 + Y))) * ((1 / 4 : ℂ) • ((1 + X) * (1 + Y)))
      = (1 / 4 : ℂ) • ((1 + X) * (1 + Y)) := by
    rw [smul_mul_smul_comm, hT, smul_smul]; norm_num
  obtain ⟨k, hk⟩ := idem_trace _ hQ
  have ht : ((1 + X) * (1 + Y)).trace = -4 := by
    simp only [mul_add, add_mul, mul_one, one_mul, Matrix.trace_add, tX, tY, tXY,
      Matrix.trace_one, Fintype.card_fin]
    norm_num
  rw [Matrix.trace_smul, ht] at hk
  have hk' : (k : ℂ) = -1 := by
    rw [← hk]; norm_num
  have : ((k + 1 : ℕ) : ℂ) = 0 := by
    push_cast
    rw [hk']; norm_num
  exact absurd (by exact_mod_cast this) (Nat.succ_ne_zero k)

/-- No extension of `rho` to the unitary group, even as an abstract homomorphism. -/
lemma no_ext (ρ' : ↥(Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ) →* Matrix (Fin 5) (Fin 5) ℂ)
    (hρ : ∀ g : ↥(Sp 2), ρ' ⟨g.1, g.2.2⟩ = rho g) : False := by
  let Ug : ↥(Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ) := ⟨up Mg, up_unitary Mg_unit⟩
  let Uh : ↥(Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ) := ⟨up Mh, up_unitary Mh_unit⟩
  let U12 : ↥(Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ) := ⟨up S12, up_unitary S12_unit⟩
  let U01 : ↥(Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ) := ⟨up S01, up_unitary S01_unit⟩
  have r1 : Ug * Ug = 1 := Subtype.ext (by
    show up Mg * up Mg = 1
    rw [← up_mul, Mg_sq, up_one])
  have r2 : Uh * Uh = 1 := Subtype.ext (by
    show up Mh * up Mh = 1
    rw [← up_mul, Mh_sq, up_one])
  have r3 : U12 * U12 = 1 := Subtype.ext (by
    show up S12 * up S12 = 1
    rw [← up_mul, S12_sq, up_one])
  have r4 : U01 * U01 = 1 := Subtype.ext (by
    show up S01 * up S01 = 1
    rw [← up_mul, S01_sq, up_one])
  have r5 : Ug * Uh = Uh * Ug := Subtype.ext (by
    show up Mg * up Mh = up Mh * up Mg
    rw [← up_mul, ← up_mul, Mg_Mh])
  have r6 : U12 * Ug * U12 = Uh := Subtype.ext (by
    show up S12 * up Mg * up S12 = up Mh
    rw [← up_mul, ← up_mul, conj12])
  have r7 : U01 * (Ug * Uh) * U01 = Uh := Subtype.ext (by
    show up S01 * (up Mg * up Mh) * up S01 = up Mh
    rw [← up_mul, ← up_mul, ← up_mul, conj01])
  have hB : ρ' Uh = R Mh := by
    have := hρ ⟨up Mh, up_mem_Sp Mh_symp Mh_unit⟩
    rw [rho_up] at this
    exact this
  have tB : (ρ' Uh).trace = -3 := by rw [hB, trace_R_Mh]
  have tA : (ρ' Ug).trace = -3 := by
    rw [← tB, ← r6, map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul, r3, map_one,
      Matrix.one_mul]
  have tAB : (ρ' Ug * ρ' Uh).trace = -3 := by
    rw [← tB]
    conv_rhs => rw [← r7, map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul ρ' U01, r4, map_one,
      Matrix.one_mul, map_mul]
  refine no_invol (ρ' Ug) (ρ' Uh) ?_ ?_ ?_ tA tB tAB
  · rw [← map_mul, r1, map_one]
  · rw [← map_mul, r2, map_one]
  · rw [← map_mul, r5, map_mul]

/-- A torus element of order four. -/
def T1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![Complex.I, 0, 0, 0; 0, 1, 0, 0; 0, 0, -Complex.I, 0; 0, 0, 0, 1]

/-- A second torus element of order four. -/
def T2 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, Complex.I, 0, 0; 0, 0, 1, 0; 0, 0, 0, -Complex.I]

/-- A rational rotation in the unitary subgroup of `Sp(2)`. -/
noncomputable def S1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![3 / 5, -4 / 5, 0, 0; 4 / 5, 3 / 5, 0, 0; 0, 0, 3 / 5, -4 / 5; 0, 0, 4 / 5, 3 / 5]

/-- A rational rotation in the plane of coordinates 0 and 2. -/
noncomputable def S2 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![3 / 5, 0, -4 / 5, 0; 0, 1, 0, 0; 4 / 5, 0, 3 / 5, 0; 0, 0, 0, 1]

/-- Explicit computation. -/
lemma T1_unit : T1 * T1ᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T1, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit computation. -/
lemma T2_unit : T2 * T2ᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T2, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit computation. -/
lemma S1_unit : S1 * S1ᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S1, Matrix.mul_apply, Fin.sum_univ_four, map_ofNat] <;> norm_num

/-- Explicit computation. -/
lemma S2_unit : S2 * S2ᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S2, Matrix.mul_apply, Fin.sum_univ_four, map_ofNat] <;> norm_num

/-- Explicit computation. -/
lemma T1_symp : T1 * J4 * T1ᵀ = J4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T1, J4, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit computation. -/
lemma T2_symp : T2 * J4 * T2ᵀ = J4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T2, J4, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit computation. -/
lemma S1_symp : S1 * J4 * S1ᵀ = J4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S1, J4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Explicit computation. -/
lemma S2_symp : S2 * J4 * S2ᵀ = J4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S2, J4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Eigenvalues of `R T1`. -/
def d1 : Fin 5 → ℂ := ![Complex.I, Complex.I, -Complex.I, -Complex.I, 1]

/-- Eigenvalues of `R T2`. -/
def d2 : Fin 5 → ℂ := ![Complex.I, -Complex.I, Complex.I, -Complex.I, 1]

/-- Explicit computation. -/
lemma d1_0 : d1 0 = Complex.I := rfl

/-- Explicit computation. -/
lemma d2_0 : d2 0 = Complex.I := rfl

/-- Explicit computation. -/
lemma d1_1 : d1 1 = Complex.I := rfl

/-- Explicit computation. -/
lemma d2_1 : d2 1 = -Complex.I := rfl

/-- Explicit computation. -/
lemma d1_2 : d1 2 = -Complex.I := rfl

/-- Explicit computation. -/
lemma d2_2 : d2 2 = Complex.I := rfl

/-- Explicit computation. -/
lemma d1_3 : d1 3 = -Complex.I := rfl

/-- Explicit computation. -/
lemma d2_3 : d2 3 = -Complex.I := rfl

/-- Explicit computation. -/
lemma d1_4 : d1 4 = 1 := rfl

/-- Explicit computation. -/
lemma d2_4 : d2 4 = 1 := rfl

/-- Explicit computation. -/
lemma R_T1 : R T1 = Matrix.diagonal d1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [R, A, P, Q, T1, d1, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit computation. -/
lemma R_T2 : R T2 = Matrix.diagonal d2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [R, A, P, Q, T2, d2, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit computation. -/
lemma e_S2_20 : R S2 2 0 ≠ 0 := by
  simp [R, A, P, Q, S2, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit computation. -/
lemma e_S2_02 : R S2 0 2 ≠ 0 := by
  simp [R, A, P, Q, S2, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit computation. -/
lemma e_S2_13 : R S2 1 3 ≠ 0 := by
  simp [R, A, P, Q, S2, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit computation. -/
lemma e_S2_31 : R S2 3 1 ≠ 0 := by
  simp [R, A, P, Q, S2, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit computation. -/
lemma e_S1_12 : R S1 1 2 ≠ 0 := by
  simp [R, A, P, Q, S1, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit computation. -/
lemma e_S1_21 : R S1 2 1 ≠ 0 := by
  simp [R, A, P, Q, S1, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit computation. -/
lemma e_S1_14 : R S1 1 4 ≠ 0 := by
  simp [R, A, P, Q, S1, Matrix.mul_apply, Fin.sum_univ_four]
  norm_num

/-- Explicit computation. -/
lemma e_S1_41 : R S1 4 1 ≠ 0 := by
  simp [R, A, P, Q, S1, Matrix.mul_apply, Fin.sum_univ_four]

/-- A vector supported at one coordinate gives the coordinate vector. -/
lemma supp_mem (p : Submodule ℂ (Fin 5 → ℂ)) {w : Fin 5 → ℂ} (hw : w ∈ p) (k : Fin 5)
    (h0 : ∀ j, j ≠ k → w j = 0) (hk : w k ≠ 0) : Pi.single k (1 : ℂ) ∈ p := by
  have : Pi.single k (1 : ℂ) = (w k)⁻¹ • w := by
    ext j
    by_cases hj : j = k
    · subst hj; simp [hk]
    · simp [hj, h0 j hj]
  rw [this]
  exact p.smul_mem _ hw

/-- Multiply coordinates by `d k - c` inside a subspace stable under `diagonal d`. -/
lemma diag_filter (p : Submodule ℂ (Fin 5 → ℂ)) (d : Fin 5 → ℂ)
    (hD : ∀ v ∈ p, Matrix.diagonal d *ᵥ v ∈ p) (c : ℂ) {v : Fin 5 → ℂ} (hv : v ∈ p) :
    (fun k => (d k - c) * v k) ∈ p := by
  have : (fun k => (d k - c) * v k) = Matrix.diagonal d *ᵥ v - c • v := by
    ext k
    simp [Matrix.mulVec_diagonal]
    ring
  rw [this]
  exact p.sub_mem (hD v hv) (p.smul_mem _ hv)

/-- Explicit computation. -/
lemma ne0_re {z : ℂ} (h : z.re ≠ 0) : z ≠ 0 := fun hz => h (by rw [hz]; rfl)

/-- Explicit computation. -/
lemma ne0_im {z : ℂ} (h : z.im ≠ 0) : z ≠ 0 := fun hz => h (by rw [hz]; rfl)

/-- A stable subspace contains the coordinate vectors of the support of its elements. -/
lemma coord_mem (p : Submodule ℂ (Fin 5 → ℂ))
    (h1 : ∀ v ∈ p, Matrix.diagonal d1 *ᵥ v ∈ p) (h2 : ∀ v ∈ p, Matrix.diagonal d2 *ᵥ v ∈ p)
    {v : Fin 5 → ℂ} (hv : v ∈ p) (k : Fin 5) (hk : v k ≠ 0) : Pi.single k (1 : ℂ) ∈ p := by
  fin_cases k
  · refine supp_mem p (diag_filter p d2 h2 (-Complex.I) (diag_filter p d1 h1 (-Complex.I)
      (diag_filter p d1 h1 1 hv))) 0 ?_ ?_
    · intro j hj
      fin_cases j <;> simp [d1, d2] at hj ⊢
    · exact mul_ne_zero (ne0_im (by norm_num [d1_0, d1_1, d1_2, d1_3, d1_4, d2_0, d2_1, d2_2, d2_3, d2_4])) (mul_ne_zero (ne0_im (by norm_num [d1_0, d1_1, d1_2, d1_3, d1_4, d2_0, d2_1, d2_2, d2_3, d2_4]))
        (mul_ne_zero (ne0_re (by norm_num [d1_0, d1_1, d1_2, d1_3, d1_4, d2_0, d2_1, d2_2, d2_3, d2_4])) hk))
  · refine supp_mem p (diag_filter p d2 h2 Complex.I (diag_filter p d1 h1 (-Complex.I)
      (diag_filter p d1 h1 1 hv))) 1 ?_ ?_
    · intro j hj
      fin_cases j <;> simp [d1, d2] at hj ⊢
    · exact mul_ne_zero (ne0_im (by norm_num [d1_0, d1_1, d1_2, d1_3, d1_4, d2_0, d2_1, d2_2, d2_3, d2_4])) (mul_ne_zero (ne0_im (by norm_num [d1_0, d1_1, d1_2, d1_3, d1_4, d2_0, d2_1, d2_2, d2_3, d2_4]))
        (mul_ne_zero (ne0_re (by norm_num [d1_0, d1_1, d1_2, d1_3, d1_4, d2_0, d2_1, d2_2, d2_3, d2_4])) hk))
  · refine supp_mem p (diag_filter p d2 h2 (-Complex.I) (diag_filter p d1 h1 Complex.I
      (diag_filter p d1 h1 1 hv))) 2 ?_ ?_
    · intro j hj
      fin_cases j <;> simp [d1, d2] at hj ⊢
    · exact mul_ne_zero (ne0_im (by norm_num [d1_0, d1_1, d1_2, d1_3, d1_4, d2_0, d2_1, d2_2, d2_3, d2_4])) (mul_ne_zero (ne0_im (by norm_num [d1_0, d1_1, d1_2, d1_3, d1_4, d2_0, d2_1, d2_2, d2_3, d2_4]))
        (mul_ne_zero (ne0_re (by norm_num [d1_0, d1_1, d1_2, d1_3, d1_4, d2_0, d2_1, d2_2, d2_3, d2_4])) hk))
  · refine supp_mem p (diag_filter p d2 h2 Complex.I (diag_filter p d1 h1 Complex.I
      (diag_filter p d1 h1 1 hv))) 3 ?_ ?_
    · intro j hj
      fin_cases j <;> simp [d1, d2] at hj ⊢
    · exact mul_ne_zero (ne0_im (by norm_num [d1_0, d1_1, d1_2, d1_3, d1_4, d2_0, d2_1, d2_2, d2_3, d2_4])) (mul_ne_zero (ne0_im (by norm_num [d1_0, d1_1, d1_2, d1_3, d1_4, d2_0, d2_1, d2_2, d2_3, d2_4]))
        (mul_ne_zero (ne0_re (by norm_num [d1_0, d1_1, d1_2, d1_3, d1_4, d2_0, d2_1, d2_2, d2_3, d2_4])) hk))
  · refine supp_mem p (diag_filter p d1 h1 Complex.I (diag_filter p d1 h1 (-Complex.I) hv)) 4 ?_ ?_
    · intro j hj
      fin_cases j <;> simp [d1] at hj ⊢
    · exact mul_ne_zero (ne0_re (by norm_num [d1_0, d1_1, d1_2, d1_3, d1_4, d2_0, d2_1, d2_2, d2_3, d2_4])) (mul_ne_zero (ne0_re (by norm_num [d1_0, d1_1, d1_2, d1_3, d1_4, d2_0, d2_1, d2_2, d2_3, d2_4])) hk)

/-- `rho` is irreducible. -/
lemma rho_irred : IsIrreducibleRep rho := by
  refine ⟨by norm_num, fun p hp => ?_⟩
  by_cases hb : p = ⊥
  · exact Or.inl hb
  right
  have hR : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, M * J4 * Mᵀ = J4 → M * Mᴴ = 1 →
      ∀ v ∈ p, R M *ᵥ v ∈ p := by
    intro M hs hu v hv
    have := hp ⟨up M, up_mem_Sp hs hu⟩ v hv
    rwa [rho_up] at this
  have h1 : ∀ v ∈ p, Matrix.diagonal d1 *ᵥ v ∈ p := by
    intro v hv
    have := hR T1 T1_symp T1_unit v hv
    rwa [R_T1] at this
  have h2 : ∀ v ∈ p, Matrix.diagonal d2 *ᵥ v ∈ p := by
    intro v hv
    have := hR T2 T2_symp T2_unit v hv
    rwa [R_T2] at this
  have st : ∀ k : Fin 5, Pi.single k (1 : ℂ) ∈ p → ∀ M : Matrix (Fin 4) (Fin 4) ℂ,
      M * J4 * Mᵀ = J4 → M * Mᴴ = 1 → ∀ j : Fin 5, R M j k ≠ 0 → Pi.single j (1 : ℂ) ∈ p := by
    intro k hk M hs hu j hne
    refine coord_mem p h1 h2 (hR M hs hu _ hk) j ?_
    simpa [Matrix.mulVec_single_one] using hne
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra hc
    exact hv0 (funext fun i => by
      by_contra hi
      exact hc ⟨i, hi⟩)
  have hk1 := coord_mem p h1 h2 hv k hk
  have m1 : Pi.single (1 : Fin 5) (1 : ℂ) ∈ p := by
    fin_cases k
    · exact st 2 (st 0 hk1 S2 S2_symp S2_unit 2 e_S2_20) S1 S1_symp S1_unit 1 e_S1_12
    · exact hk1
    · exact st 2 hk1 S1 S1_symp S1_unit 1 e_S1_12
    · exact st 3 hk1 S2 S2_symp S2_unit 1 e_S2_13
    · exact st 4 hk1 S1 S1_symp S1_unit 1 e_S1_14
  have m2 := st 1 m1 S1 S1_symp S1_unit 2 e_S1_21
  have m0 := st 2 m2 S2 S2_symp S2_unit 0 e_S2_02
  have m3 := st 1 m1 S2 S2_symp S2_unit 3 e_S2_31
  have m4 := st 1 m1 S1 S1_symp S1_unit 4 e_S1_41
  rw [eq_top_iff]
  intro w _
  have hw : w = ∑ j, w j • Pi.single j (1 : ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hw]
  refine p.sum_mem fun j _ => p.smul_mem _ ?_
  fin_cases j <;> assumption

end OMA.P_mo_455888

theorem OMA.solution : type_of% @OMA.S_mo_455888.main :=
  ⟨2, 5, OMA.P_mo_455888.rho, OMA.P_mo_455888.rho_continuous, OMA.P_mo_455888.rho_irred,
    fun ⟨ρ', _, h⟩ => OMA.P_mo_455888.no_ext ρ' h⟩
