import OMAStatements.S_mo_384647

open Matrix
open scoped Kronecker ComplexOrder

namespace OMA.S_mo_384647

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev M4 := Matrix (Fin 4) (Fin 4) ℂ
abbrev M8 := Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ
abbrev M16 := Matrix Idx Idx ℂ
abbrev SU (n : ℕ) := specialUnitaryGroup (Fin n) ℂ
abbrev UG (n : ℕ) := unitaryGroup (Fin n) ℂ

def cj {n : Type*} (A : Matrix n n ℂ) : Matrix n n ℂ := A.map star

def bd (P Q : M8) : M16 := fun a b =>
  if a.1 = b.1 then (if a.1 = 0 then P a.2 b.2 else Q a.2 b.2) else 0

def sb (X : M8) (i k : Fin 4) : M2 := fun j j' => X (i, j) (k, j')

def zMat : M16 := bd (-1) 1

def swapOp (b : Bool) : M16 := if b then swapMat else 1

def inH (M : M16) : Prop :=
  ∃ A ∈ SU 4, ∃ B ∈ SU 2, ∃ C ∈ SU 2, M = rhoMat A B C

section
variable {n : Type*}

lemma mU [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} :
    A ∈ unitaryGroup n ℂ ↔ A * star A = 1 := mem_unitaryGroup_iff

lemma mU' [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} :
    A ∈ unitaryGroup n ℂ ↔ star A * A = 1 := mem_unitaryGroup_iff'

lemma star_smul_mul [Fintype n] (c : ℂ) (A B : Matrix n n ℂ) :
    star (c • A) * (c • B) = (star c * c) • (star A * B) := by
  rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]

lemma cj_mul [Fintype n] (A B : Matrix n n ℂ) : cj (A * B) = cj A * cj B := by
  ext; simp [cj, mul_apply]

lemma cj_one [DecidableEq n] : cj (1 : Matrix n n ℂ) = 1 := by ext; simp [cj, one_apply]
lemma cj_cj (A : Matrix n n ℂ) : cj (cj A) = A := by ext; simp [cj]
lemma cj_star (A : Matrix n n ℂ) : cj (star A) = star (cj A) := by ext; simp [cj]
lemma cj_smul (c : ℂ) (A : Matrix n n ℂ) : cj (c • A) = star c • cj A := by ext; simp [cj]

lemma cj_U [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (h : A ∈ unitaryGroup n ℂ) : cj A ∈ unitaryGroup n ℂ :=
  mU.2 <| by rw [← cj_star, ← cj_mul, mU.1 h, cj_one]

end

lemma mSU {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} : A ∈ SU n ↔ A ∈ UG n ∧ A.det = 1 :=
  mem_specialUnitaryGroup_iff

lemma cj_SU {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (h : A ∈ SU n) : cj A ∈ SU n :=
  mSU.2 ⟨cj_U (mSU.1 h).1, by
    have h1 := RingHom.map_det (starRingEnd ℂ) A
    change ((starRingEnd ℂ).mapMatrix A).det = 1
    rw [← h1, (mSU.1 h).2, map_one]⟩

lemma kstar (A : M4) (B : M2) : star (A ⊗ₖ B) = star A ⊗ₖ star B := by
  simp only [star_eq_conjTranspose, conjTranspose_kronecker]

lemma rho_eq (A : M4) (B C : M2) : rhoMat A B C = bd (A ⊗ₖ B) (cj A ⊗ₖ C) := by
  ext ⟨s, i, j⟩ ⟨t, k, l⟩; simp [rhoMat, bd, cj, kroneckerMap_apply]

lemma bd_mul (P Q P' Q' : M8) : bd P Q * bd P' Q' = bd (P * P') (Q * Q') := by
  ext ⟨s, x⟩ ⟨t, y⟩
  rw [mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases s <;> fin_cases t <;> simp [bd, mul_apply]

lemma bd_one : bd 1 1 = 1 := by
  ext ⟨s, x⟩ ⟨t, y⟩; fin_cases s <;> fin_cases t <;> simp [bd, one_apply]

lemma bd_star (P Q : M8) : star (bd P Q) = bd (star P) (star Q) := by
  ext ⟨s, x⟩ ⟨t, y⟩; fin_cases s <;> fin_cases t <;> simp [bd]

lemma bd_inj {P Q P' Q' : M8} (h : bd P Q = bd P' Q') : P = P' ∧ Q = Q' :=
  ⟨by ext x y; simpa [bd] using ext_iff.2 h (0, x) (0, y),
   by ext x y; simpa [bd] using ext_iff.2 h (1, x) (1, y)⟩

lemma bd_unitary {P Q : M8} (h : star (bd P Q) * bd P Q = 1) :
    star P * P = 1 ∧ star Q * Q = 1 := by
  rw [bd_star, bd_mul, ← bd_one] at h; exact bd_inj h

lemma blockScalar_eq (z₁ z₂ : ℂ) : blockScalar z₁ z₂ = bd (z₁ • 1) (z₂ • 1) := by
  ext ⟨s, i, j⟩ ⟨t, k, l⟩
  fin_cases s <;> fin_cases t <;> simp [blockScalar, bd, one_apply, Prod.ext_iff]

lemma swap_mul (U : M16) (s t : Fin 2) (i k : Fin 4) (j l : Fin 2) :
    (swapMat * U) (s, i, j) (t, k, l) = U (s + 1, i, j) (t, k, l) := by
  simp only [mul_apply, swapMat, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases s <;> fin_cases j <;> simp

lemma mul_swap (U : M16) (s t : Fin 2) (i k : Fin 4) (j l : Fin 2) :
    (U * swapMat) (s, i, j) (t, k, l) = U (s, i, j) (t + 1, k, l) := by
  simp only [mul_apply, swapMat, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases t <;> fin_cases l <;> simp [eq_comm]

lemma swap_bd (P Q : M8) : swapMat * bd P Q * swapMat = bd Q P := by
  ext ⟨s, i, j⟩ ⟨t, k, l⟩; fin_cases s <;> fin_cases t <;> simp [mul_swap, swap_mul, bd]

lemma swapOp_mul (b : Bool) : swapOp b * swapOp b = 1 := by
  cases b
  · simp [swapOp]
  · ext ⟨s, i, j⟩ ⟨t, k, l⟩
    fin_cases s <;> fin_cases t <;> simp [swapOp, swap_mul, swapMat, one_apply, Prod.ext_iff]

lemma star_swapOp (b : Bool) : star (swapOp b) = swapOp b := by
  cases b
  · simp [swapOp]
  · ext ⟨s, i, j⟩ ⟨t, k, l⟩; fin_cases s <;> fin_cases t <;> simp [swapOp, swapMat, eq_comm]

lemma inH_swapOp (b : Bool) {M : M16} (h : inH M) : inH (swapOp b * M * swapOp b) := by
  cases b
  · simpa [swapOp] using h
  · obtain ⟨A, hA, B, hB, C, hC, rfl⟩ := h
    exact ⟨cj A, cj_SU hA, C, hC, B, hB, by rw [swapOp, if_pos rfl, rho_eq, rho_eq, swap_bd, cj_cj]⟩

lemma inH_B {B : M2} (h : B ∈ SU 2) : inH (bd ((1 : M4) ⊗ₖ B) 1) :=
  ⟨1, one_mem _, B, h, 1, one_mem _, by rw [rho_eq, cj_one, one_kronecker_one]⟩

lemma inH_A {A : M4} (h : A ∈ SU 4) : inH (bd (A ⊗ₖ (1 : M2)) (cj A ⊗ₖ 1)) :=
  ⟨A, h, 1, one_mem _, 1, one_mem _, rho_eq _ _ _⟩

lemma rho_mul (A A' : M4) (B B' C C' : M2) :
    rhoMat A B C * rhoMat A' B' C' = rhoMat (A * A') (B * B') (C * C') := by
  rw [rho_eq, rho_eq, rho_eq, bd_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, cj_mul]

lemma rho_star (A : M4) (B C : M2) :
    star (rhoMat A B C) = rhoMat (star A) (star B) (star C) := by
  rw [rho_eq, rho_eq, bd_star, cj_star, kstar, kstar]

lemma inH_unitary {M : M16} (h : inH M) : M ∈ unitaryGroup Idx ℂ := by
  obtain ⟨A, hA, B, hB, C, hC, rfl⟩ := h
  rw [mU, rho_star, rho_mul, mU.1 (mSU.1 hA).1, mU.1 (mSU.1 hB).1, mU.1 (mSU.1 hC).1,
    rho_eq, cj_one, one_kronecker_one, bd_one]

lemma offdiag_zero {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ} {e : n → ℂ}
    (h : X * diagonal e = diagonal e * X) {i j : n} (hij : e i ≠ e j) : X i j = 0 := by
  have h1 := ext_iff.2 h i j
  simp only [mul_diagonal, diagonal_mul] at h1
  rcases mul_eq_zero.1 (show X i j * (e j - e i) = 0 by linear_combination h1) with h2 | h2
  · exact h2
  · exact absurd (sub_eq_zero.1 h2).symm hij

lemma diag_mem_SU {n : ℕ} (d : Fin n → ℂ) (hu : ∀ i, d i * star (d i) = 1)
    (hd : ∏ i, d i = 1) : diagonal d ∈ SU n := by
  rw [mSU, mU]
  refine ⟨?_, by rw [det_diagonal, hd]⟩
  rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  ext i j; by_cases h : i = j
  · subst h; simpa [one_apply] using hu i
  · simp [h, one_apply]

lemma comm2 (X : M2) (h : ∀ B ∈ SU 2, X * B = B * X) : X = X 0 0 • 1 := by
  have h1 := h (diagonal ![Complex.I, -Complex.I])
    (diag_mem_SU _ (fun i => by fin_cases i <;> simp) (by simp [Fin.prod_univ_two]))
  have h2 := h !![0, 1; -1, 0] (mSU.2 ⟨mU.2 <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two],
    by simp [det_fin_two]⟩)
  have hI : Complex.I ≠ -Complex.I := fun h => Complex.I_ne_zero (by linear_combination h / 2)
  have z01 : X 0 1 = 0 := offdiag_zero h1 (by simpa using hI)
  have z10 : X 1 0 = 0 := offdiag_zero h1 (by simpa using hI.symm)
  have e := ext_iff.2 h2 0 1
  simp [mul_apply, Fin.sum_univ_two, z01] at e
  ext i j; fin_cases i <;> fin_cases j <;> simp [z01, z10, e]

lemma comm4sq (X : M4) (h : ∀ T ∈ SU 4, X * (T * T) = (T * T) * X) : X = X 0 0 • 1 := by
  have hd (d : Fin 4 → ℂ) (hu : ∀ i, d i * star (d i) = 1) (hp : ∏ i, d i = 1) :
      X * diagonal (fun i => d i * d i) = diagonal (fun i => d i * d i) * X := by
    simpa [diagonal_mul_diagonal] using h (diagonal d) (diag_mem_SU d hu hp)
  have h1 := hd ![Complex.I, -Complex.I, 1, 1] (fun i => by fin_cases i <;> simp) (by simp [Fin.prod_univ_four])
  have h2 := hd ![Complex.I, 1, -Complex.I, 1] (fun i => by fin_cases i <;> simp) (by simp [Fin.prod_univ_four])
  have Z : ∀ i j, i ≠ j → X i j = 0 := fun i j hij => by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (apply offdiag_zero h1; simp; norm_num; done)
      | (apply offdiag_zero h2; simp; norm_num)
  have hperm (σ : Equiv.Perm (Fin 4)) (hσ : Equiv.Perm.sign σ = 1) (i : Fin 4) :
      X i i = X (σ (σ i)) (σ (σ i)) := by
    let P : M4 := (1 : M4).submatrix σ id
    have hP : P ∈ SU 4 := mSU.2 ⟨mU.2 <| by
      ext a b; simp [P, mul_apply, one_apply, σ.injective.eq_iff],
      by rw [det_permute, hσ, det_one]; simp⟩
    have e := ext_iff.2 (h P hP) i (σ (σ i))
    rw [show X = diagonal (fun k => X k k) by ext a b; by_cases hab : a = b <;> simp [hab, Z],
      mul_diagonal, diagonal_mul] at e
    simpa [show (P * P) i (σ (σ i)) = 1 by simp [P, mul_apply, one_apply]] using e
  let s1 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
  have e1 := hperm s1 (by simp [s1]) 0
  have e2 := hperm s1 (by simp [s1]) 1
  have e3 := hperm (Equiv.swap 1 2 * Equiv.swap 2 3) (by simp) 1
  simp [s1, Equiv.Perm.mul_apply, Equiv.swap_apply_def] at e1 e2 e3
  ext i j; by_cases hij : i = j
  · subst hij; fin_cases i
    · simp
    · simp [e2]
    · simp [← e1]
    · simp [← e3, e2]
  · simp [hij, Z i j hij]

lemma sb_kron (x : M4) (N : M2) (i k : Fin 4) : sb (x ⊗ₖ N) i k = x i k • N := by
  ext; simp [sb, kroneckerMap_apply]

lemma eq_of_sb {X Y : M8} (h : ∀ i k, sb X i k = sb Y i k) : X = Y := by
  ext ⟨i, j⟩ ⟨k, j'⟩; exact ext_iff.2 (h i k) j j'

lemma sb_mul_IB (X : M8) (B : M2) (i k : Fin 4) :
    sb (X * ((1 : M4) ⊗ₖ B)) i k = sb X i k * B := by
  ext; simp [sb, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, one_apply]

lemma sb_IB_mul (X : M8) (B : M2) (i k : Fin 4) :
    sb (((1 : M4) ⊗ₖ B) * X) i k = B * sb X i k := by
  ext; simp [sb, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, one_apply]

lemma comm_IB (X : M8) (h : ∀ B ∈ SU 2, X * ((1 : M4) ⊗ₖ B) = ((1 : M4) ⊗ₖ B) * X) :
    X = (of fun i k => X (i, 0) (k, 0)) ⊗ₖ (1 : M2) :=
  eq_of_sb fun i k => by
    rw [sb_kron, of_apply]
    exact comm2 (sb X i k) fun B hB => by
      simpa [sb_mul_IB, sb_IB_mul] using congrArg (fun Y => sb Y i k) (h B hB)

lemma kron_one_inj {x y : M4} (h : x ⊗ₖ (1 : M2) = y ⊗ₖ (1 : M2)) : x = y := by
  ext i k; simpa [kroneckerMap_apply] using ext_iff.2 h (i, 0) (k, 0)

lemma kron_one_eq {X Y : M4} {Z : M2} (hY : Y ≠ 0) (h : X ⊗ₖ (1 : M2) = Y ⊗ₖ Z) :
    ∃ b : ℂ, Z = b • 1 ∧ X = b • Y := by
  obtain ⟨i, k, hik⟩ : ∃ i k, Y i k ≠ 0 := by
    by_contra! hc; exact hY (by ext i k; exact hc i k)
  have hs : X i k • (1 : M2) = Y i k • Z := by
    simpa [sb_kron] using congrArg (fun W => sb W i k) h
  have hZ : Z = (X i k / Y i k) • 1 := by
    rw [div_eq_inv_mul, ← smul_smul, hs, smul_smul, inv_mul_cancel₀ hik, one_smul]
  exact ⟨_, hZ, kron_one_inj (by rw [h, hZ, kronecker_smul, smul_kronecker])⟩

lemma kron_eq_one {x : M4} {N : M2} (h : x ⊗ₖ N = 1) :
    ∃ d : ℂ, x = d⁻¹ • 1 ∧ N = d • 1 := by
  have hx : x ≠ 0 := by rintro rfl; simp at h
  obtain ⟨d, hN, hx1⟩ := kron_one_eq hx (by rw [one_kronecker_one, h])
  have hd : d ≠ 0 := by rintro rfl; simp at hx1
  exact ⟨d, by rw [← one_smul ℂ x, ← inv_mul_cancel₀ hd, mul_smul, ← hx1], hN⟩

lemma tensor_form {P : M8} (hP : star P * P = 1)
    (h : ∀ B ∈ SU 2, ∃ B'' : M2, P * ((1 : M4) ⊗ₖ B) = ((1 : M4) ⊗ₖ B'') * P) :
    ∃ x ∈ UG 4, ∃ N ∈ UG 2, P = x ⊗ₖ N := by
  have hP' : P * star P = 1 := mul_eq_one_comm.1 hP
  obtain ⟨i0, k0, hN0⟩ : ∃ i k, sb P i k ≠ 0 := by
    by_contra! hc
    have : P = 0 := eq_of_sb fun i k => by rw [hc i k]; rfl
    rw [this, mul_zero] at hP; exact zero_ne_one hP
  set N := sb P i0 k0
  have hsc : ∀ i k, star N * sb P i k = (star N * sb P i k) 0 0 • 1 := fun i k =>
    comm2 _ fun B hB => by
      obtain ⟨B'', hB''⟩ := h B hB
      have h2 : star P * ((1 : M4) ⊗ₖ B'') = ((1 : M4) ⊗ₖ B) * star P := by
        have := congrArg (fun M => star P * M * star P) hB''
        simpa only [mul_assoc, hP', mul_one, ← mul_assoc (star P) P, hP, one_mul] using this.symm
      have e1 : star N * B'' = B * star N := by
        have hs : sb (star P) k0 i0 = star N := by ext; simp [sb, N]
        simpa [sb_mul_IB, sb_IB_mul, hs] using congrArg (fun Y => sb Y k0 i0) h2
      have e2 := congrArg (fun Y => sb Y i k) hB''
      simp only [sb_mul_IB, sb_IB_mul] at e2
      rw [mul_assoc, e2, ← mul_assoc, e1, mul_assoc]
  set t : ℝ := ‖N 0 0‖ ^ 2 + ‖N 1 0‖ ^ 2
  have hNN : star N * N = (t : ℂ) • 1 := by
    rw [show (t : ℂ) = (star N * N) 0 0 by simp [t, mul_apply, Fin.sum_univ_two, Complex.conj_mul']]
    exact hsc i0 k0
  have ht : 0 < t := lt_of_le_of_ne (by positivity) fun h0 =>
    hN0 <| conjTranspose_mul_self_eq_zero.1 <| by rw [← star_eq_conjTranspose, hNN, ← h0]; simp
  set r : ℝ := Real.sqrt t
  set N₀ : M2 := ((r : ℂ)⁻¹) • N
  have hN₀ : star N₀ * N₀ = 1 := by
    have h1 : star ((r : ℂ)⁻¹) * (r : ℂ)⁻¹ * t = 1 := by
      rw [show star ((r : ℂ)⁻¹) = (r : ℂ)⁻¹ by simp]
      norm_cast; rw [← mul_inv, Real.mul_self_sqrt ht.le, inv_mul_cancel₀ ht.ne']
    rw [star_smul_mul, hNN, smul_smul, h1, one_smul]
  have hN₀' : N₀ * star N₀ = 1 := mul_eq_one_comm.1 hN₀
  set x : M4 := of fun i k => (star N₀ * sb P i k) 0 0
  have hxP : P = x ⊗ₖ N₀ := eq_of_sb fun i k => by
    have hc : star N₀ * sb P i k = x i k • 1 := by
      simpa [N₀, x, star_smul, smul_mul_assoc, smul_smul] using
        congrArg (fun M => star ((r : ℂ)⁻¹) • M) (hsc i k)
    rw [sb_kron, ← one_mul (sb P i k), ← hN₀', mul_assoc, hc, mul_smul_comm, mul_one]
  refine ⟨x, mU'.2 (kron_one_inj ?_), N₀, mU'.2 hN₀, hxP⟩
  rw [one_kronecker_one, ← hP, hxP, ← hN₀, kstar, mul_kronecker_mul]

lemma zMat_inH : inH zMat := by
  have h := inH_B (mSU.2 ⟨mU.2 (by simp), by simp [det_neg]⟩ : (-1 : M2) ∈ SU 2)
  rwa [show (-1 : M2) = (-1 : ℂ) • 1 by simp, kronecker_smul, one_kronecker_one,
    neg_one_smul] at h

lemma diag_of_comm {W : M16} (h : W * zMat = zMat * W) :
    W = bd (fun x y => W (0, x) (0, y)) (fun x y => W (1, x) (1, y)) := by
  have hz : zMat = diagonal (fun p : Idx => if p.1 = 0 then (-1 : ℂ) else 1) := by
    ext ⟨s, x⟩ ⟨t, y⟩
    fin_cases s <;> fin_cases t <;> by_cases hxy : x = y <;> simp [zMat, bd, diagonal, one_apply, hxy]
  rw [hz] at h
  ext ⟨s, x⟩ ⟨t, y⟩
  fin_cases s <;> fin_cases t <;> simp [bd] <;> exact offdiag_zero h (by norm_num)

lemma centr (W : M16) (h : ∀ M, inH M → W * M = M * W) :
    ∃ z₁ z₂ : ℂ, W = bd (z₁ • 1) (z₂ • 1) := by
  have hW := diag_of_comm (h zMat zMat_inH)
  set P : M8 := fun x y => W (0, x) (0, y)
  set Q : M8 := fun x y => W (1, x) (1, y)
  have key : ∀ X Y : M8, inH (bd X Y) → P * X = X * P ∧ Q * Y = Y * Q := fun X Y hXY => by
    have := h _ hXY; rw [hW, bd_mul, bd_mul] at this; exact bd_inj this
  have hP := comm_IB P fun B hB => (key _ _ (inH_B hB)).1
  have hQ := comm_IB Q fun C hC =>
    (key _ _ (by simpa [swapOp, swap_bd] using inH_swapOp true (inH_B hC))).2
  set p := of fun i k => P (i, 0) (k, 0)
  set q := of fun i k => Q (i, 0) (k, 0)
  have hA : ∀ A ∈ SU 4, p * A = A * p ∧ q * cj A = cj A * q := fun A hA => by
    have := key _ _ (inH_A hA)
    simp only [hP, hQ, ← mul_kronecker_mul, one_mul] at this
    exact ⟨kron_one_inj this.1, kron_one_inj this.2⟩
  have hp := comm4sq p fun T hT => (hA _ (mul_mem hT hT)).1
  have hq := comm4sq q fun T hT => by
    have := (hA _ (cj_SU (mul_mem hT hT))).2; rwa [cj_cj] at this
  refine ⟨p 0 0, q 0 0, ?_⟩
  rw [hW, hP, hQ]; conv_lhs => rw [hp, hq]
  rw [smul_kronecker, smul_kronecker, one_kronecker_one]

lemma eq_one_of_smul {c : ℂ} (h : c • (1 : M8) = 1) : c = 1 := by
  simpa using ext_iff.2 h (0, 0) (0, 0)

lemma norm_one_of {z : ℂ} (h : star z * z = 1) : ‖z‖ = 1 := by
  have := congrArg norm h
  rw [norm_mul, norm_star, norm_one, ← sq] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 this

lemma unit_smul {n : ℕ} {z : ℂ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hz : ‖z‖ = 1) (hM : M ∈ UG n) : z • M ∈ UG n := by
  rw [mU'] at hM ⊢
  rw [star_smul_mul, hM, Complex.star_def, Complex.conj_mul', hz]; simp

lemma block_case {P Q : M8} (hP : star P * P = 1) (hQ : star Q * Q = 1)
    (hn : ∀ M, inH M → inH (bd P Q * M * star (bd P Q))) :
    ∃ A ∈ SU 4, ∃ B ∈ UG 2, ∃ C ∈ UG 2, bd P Q = rhoMat A B C := by
  have fac : ∀ {P Q : M8}, star P * P = 1 → star Q * Q = 1 →
      (∀ M, inH M → inH (bd P Q * M * star (bd P Q))) →
      ∃ x ∈ UG 4, ∃ N ∈ UG 2, P = x ⊗ₖ N := fun {P Q} hP hQ hn =>
    tensor_form hP fun B hB => by
      obtain ⟨A', -, B', -, C', -, h⟩ := hn _ (inH_B hB)
      rw [bd_star, bd_mul, bd_mul, mul_one, mul_eq_one_comm.1 hQ, rho_eq] at h
      obtain ⟨h1, h2⟩ := bd_inj h
      obtain ⟨d, hA', -⟩ := kron_eq_one h2.symm
      rw [show A' = star d⁻¹ • 1 by rw [← cj_cj A', hA', cj_smul, cj_one],
        smul_kronecker, ← kronecker_smul] at h1
      exact ⟨_, by rw [← h1, mul_assoc _ (star P), hP, mul_one]⟩
  obtain ⟨x, hxU, N, hNU, rfl⟩ := fac hP hQ hn
  obtain ⟨x', hx'U, N', hN'U, rfl⟩ := fac hQ hP fun M hM => by
    have := inH_swapOp true (hn _ (inH_swapOp true hM))
    have hsw : swapMat * bd (x ⊗ₖ N) Q * swapMat = bd Q (x ⊗ₖ N) := swap_bd _ _
    have hs : star swapMat = swapMat := star_swapOp true
    simpa only [swapOp, if_true, ← hsw, star_mul, hs, mul_assoc] using this
  have hcx := mU'.1 (cj_U hxU)
  have hx's := mU'.1 hx'U
  set R := star (cj x) * x'
  have hR : R = R 0 0 • 1 := comm4sq R fun T hT => by
    obtain ⟨A'', hA'', B'', hB'', C'', hC'', h⟩ := hn _ (inH_A (cj_SU hT))
    rw [bd_star, bd_mul, bd_mul, rho_eq] at h
    have kc (y : M4) (M : M2) (S : M4) (hM : M ∈ UG 2) :
        (y ⊗ₖ M) * (S ⊗ₖ (1 : M2)) * star (y ⊗ₖ M) = (y * S * star y) ⊗ₖ 1 := by
      rw [kstar, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, mU.1 hM]
    rw [kc x N _ hNU, kc x' N' _ hN'U, cj_cj] at h
    obtain ⟨h1, h2⟩ := bd_inj h
    have hnz : ∀ {A : M4}, A ∈ SU 4 → A ≠ 0 := fun hA h0 => by rw [h0, mSU] at hA; simp at hA
    obtain ⟨b, hb, hb'⟩ := kron_one_eq (hnz hA'') h1
    obtain ⟨c, hc, hc'⟩ := kron_one_eq (hnz (cj_SU hA'')) h2
    have hb2 : b * b = 1 := by simpa [hb, sq] using (mSU.1 hB'').2
    have hc2 : c * c = 1 := by simpa [hc, sq] using (mSU.1 hC'').2
    have hconj : x' * T * star x' = (c * b) • (cj x * T * star (cj x)) := by
      have hsb : star b = b := by rcases mul_self_eq_one_iff.1 hb2 with rfl | rfl <;> simp
      have hcj := congrArg cj hb'
      rw [cj_mul, cj_mul, cj_star, cj_cj, cj_smul, hsb] at hcj
      rw [hc', ← one_smul ℂ (cj A''), ← hb2, mul_smul, ← hcj, smul_smul]
    have hRT : R * T = (c * b) • (T * R) := by
      have h3 := congrArg (fun M => star (cj x) * M * x') hconj
      simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, hx's, mul_one] at h3
      rw [← mul_assoc (star (cj x)) (cj x), hcx, one_mul] at h3
      simpa only [R, mul_assoc] using h3
    rw [← mul_assoc, hRT, smul_mul_assoc, mul_assoc, hRT, mul_smul_comm, smul_smul,
      show c * b * (c * b) = 1 by linear_combination (c * c) * hb2 + hc2, one_smul, mul_assoc]
  have hx'eq : x' = R 0 0 • cj x := by
    rw [← one_mul x', ← mU.1 (cj_U hxU), mul_assoc]; change cj x * R = _
    conv_lhs => rw [hR]
    rw [mul_smul_comm, mul_one]
  have hR0 : ‖R 0 0‖ = 1 := norm_one_of <| by
    have h1 := hx's; rw [hx'eq, star_smul_mul, hcx] at h1; simpa using ext_iff.2 h1 0 0
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq x.det (by norm_num : 0 < 4)
  have hdetx : ‖x.det‖ = 1 := norm_one_of <| by
    have := congrArg det (mU'.1 hxU)
    rwa [det_mul, star_eq_conjTranspose, det_conjTranspose, det_one] at this
  have hδ1 : ‖δ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg δ) (by norm_num : 4 ≠ 0)).1
    (by rw [← norm_pow, hδ, hdetx])
  have hδ0 : δ ≠ 0 := by rintro rfl; simp at hδ1
  refine ⟨δ⁻¹ • x, mSU.2 ⟨unit_smul (by simp [hδ1]) hxU, by rw [det_smul]; simp [← hδ, hδ0]⟩,
    δ • N, unit_smul hδ1 hNU, (star δ * R 0 0) • N', unit_smul (by simp [hδ1, hR0]) hN'U, ?_⟩
  rw [rho_eq, hx'eq]
  congr 1
  · rw [smul_kronecker, kronecker_smul, smul_smul, inv_mul_cancel₀ hδ0, one_smul]
  · rw [cj_smul, smul_kronecker, smul_kronecker, kronecker_smul, smul_smul, star_inv₀,
      ← mul_assoc, inv_mul_cancel₀ (star_ne_zero.2 hδ0), one_mul]

lemma conj_SU {n : ℕ} {U M : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ UG n) (hM : M ∈ SU n) :
    U * M * star U ∈ SU n := by
  rw [mSU] at hM ⊢
  refine ⟨mul_mem (mul_mem hU hM.1) (Unitary.star_mem hU), ?_⟩
  have h1 := congrArg det (mU.1 hU)
  rw [det_mul, det_one] at h1
  rw [det_mul, det_mul, hM.2]; linear_combination h1

lemma mem_HSet (h : unitaryGroup Idx ℂ) : h ∈ HSet ↔ inH h.1 :=
  ⟨fun ⟨A, B, C, hh⟩ => ⟨A.1, A.2, B.1, B.2, C.1, C.2, hh⟩,
   fun ⟨A, hA, B, hB, C, hC, hh⟩ => ⟨⟨A, hA⟩, ⟨B, hB⟩, ⟨C, hC⟩, hh⟩⟩

end OMA.S_mo_384647

theorem OMA.solution : type_of% @OMA.S_mo_384647.main := by
  open OMA.S_mo_384647 in
  refine ⟨?_, ?_, ?_⟩
  · intro U
    refine ⟨fun h => ?_, fun ⟨z₁, z₂, _, _, hU⟩ h hh => ?_⟩
    · obtain ⟨z₁, z₂, hW⟩ := centr U.1 fun M hM =>
        congrArg Subtype.val (h ⟨M, inH_unitary hM⟩ ((mem_HSet _).2 hM))
      have hu := mU'.1 U.2; rw [hW] at hu
      obtain ⟨e1, e2⟩ := bd_unitary hu
      rw [star_smul_mul, star_one, one_mul] at e1 e2
      exact ⟨z₁, z₂, norm_one_of (eq_one_of_smul e1), norm_one_of (eq_one_of_smul e2),
        by rw [hW, blockScalar_eq]⟩
    · obtain ⟨A, -, B, -, C, -, hM⟩ := (mem_HSet h).1 hh
      apply Subtype.ext; show U.1 * h.1 = h.1 * U.1
      rw [hU, hM, blockScalar_eq, rho_eq, bd_mul, bd_mul]; simp
  · intro U
    have hU := mU'.1 U.2
    have hU' := mU.1 U.2
    have conjval : ∀ h : unitaryGroup Idx ℂ, (U * h * U⁻¹).1 = U.1 * h.1 * star U.1 := fun _ => rfl
    refine ⟨fun h => ?_, fun ⟨swap, A, B, C, hEq⟩ h => ?_⟩
    · have N1 : ∀ M, inH M → inH (U.1 * M * star U.1) := fun M hM => by
        have := (h ⟨M, inH_unitary hM⟩).2 ((mem_HSet _).2 hM); rwa [mem_HSet, conjval] at this
      have N2 : ∀ M, inH M → inH (star U.1 * M * U.1) := fun M hM => by
        have key : U * (U⁻¹ * ⟨M, inH_unitary hM⟩ * U) * U⁻¹ = ⟨M, inH_unitary hM⟩ := by group
        have := (h (U⁻¹ * ⟨M, inH_unitary hM⟩ * U)).1 (by rw [key]; exact (mem_HSet _).2 hM)
        rwa [mem_HSet] at this
      set W := U.1 * zMat * star U.1
      have hWc : ∀ M, inH M → W * M = M * W := fun M hM => by
        obtain ⟨A, -, B, -, C, -, hM'⟩ := N2 M hM
        have hc : zMat * (star U.1 * M * U.1) = (star U.1 * M * U.1) * zMat := by
          rw [hM', rho_eq, zMat, bd_mul, bd_mul]; simp
        calc W * M = U.1 * (zMat * (star U.1 * M * U.1)) * star U.1 := by simp only [W, mul_assoc, hU', mul_one]
          _ = U.1 * ((star U.1 * M * U.1) * zMat) * star U.1 := by rw [hc]
          _ = M * W := by simp only [W, mul_assoc, ← mul_assoc U.1 (star U.1), hU', one_mul]
      obtain ⟨z₁, z₂, hW⟩ := centr W hWc
      have hWW : W * W = 1 := by
        have hz2 : zMat * zMat = 1 := by rw [zMat, bd_mul]; simp [bd_one]
        simp only [W, mul_assoc]
        rw [← mul_assoc (star U.1) U.1, hU, one_mul, ← mul_assoc zMat, hz2, one_mul, hU']
      rw [hW, bd_mul, ← bd_one] at hWW
      obtain ⟨e1, e2⟩ := bd_inj hWW
      rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul] at e1 e2
      have hneq : z₁ ≠ z₂ := by
        rintro rfl
        have hWs : W = z₁ • 1 := by
          rw [hW]; ext ⟨s, x⟩ ⟨t, y⟩; fin_cases s <;> fin_cases t <;> simp [bd, one_apply]
        have hzs : zMat = z₁ • 1 := by
          have : star U.1 * W * U.1 = zMat := by
            simp only [W, mul_assoc, ← mul_assoc (star U.1) U.1, hU, one_mul, mul_one]
          rw [← this, hWs, mul_smul_comm, mul_one, smul_mul_assoc, hU]
        have : (-1 : ℂ) = 1 := by
          simpa [zMat, bd] using (ext_iff.2 hzs (0, 0, 0) (0, 0, 0)).trans
            (ext_iff.2 hzs (1, 0, 0) (1, 0, 0)).symm
        norm_num at this
      have hsw : ∃ swap : Bool, swapOp swap * W * swapOp swap = zMat := by
        rcases mul_self_eq_one_iff.1 (eq_one_of_smul e1) with rfl | rfl <;>
          rcases mul_self_eq_one_iff.1 (eq_one_of_smul e2) with rfl | rfl
        · exact absurd rfl hneq
        · exact ⟨true, by rw [hW, swapOp, if_pos rfl, swap_bd, zMat]; simp⟩
        · exact ⟨false, by rw [hW, swapOp, if_neg (by decide), zMat]; simp⟩
        · exact absurd rfl hneq
      obtain ⟨swap, hSW⟩ := hsw
      set V := swapOp swap * U.1
      have hVu : star V * V = 1 := by
        simp only [V, star_mul, star_swapOp, mul_assoc]
        rw [← mul_assoc (swapOp swap), swapOp_mul, one_mul, hU]
      have hcomm : V * zMat = zMat * V := by
        calc V * zMat = swapOp swap * (U.1 * zMat * star U.1) * U.1 := by simp only [V, mul_assoc, hU, mul_one]
          _ = (swapOp swap * W * swapOp swap) * V := by
              simp only [V, W, mul_assoc]
              rw [← mul_assoc (swapOp swap) (swapOp swap), swapOp_mul, one_mul]
          _ = zMat * V := by rw [hSW]
      have hV := diag_of_comm hcomm
      rw [hV] at hVu
      obtain ⟨hP, hQ⟩ := bd_unitary hVu
      obtain ⟨A, hA, B, hB, C, hC, hEq⟩ := block_case hP hQ fun M hM => by
        rw [← hV]; simpa only [V, star_mul, star_swapOp, mul_assoc] using inH_swapOp swap (N1 M hM)
      exact ⟨swap, ⟨A, hA⟩, ⟨B, hB⟩, ⟨C, hC⟩, by
        change U.1 = swapOp swap * rhoMat A B C
        rw [← hEq, ← hV, ← mul_assoc, swapOp_mul, one_mul]⟩
    · change U.1 = swapOp swap * rhoMat A.1 B.1 C.1 at hEq
      have hcr : ∀ {A0 : M4} {B0 C0 : M2}, A0 ∈ UG 4 → B0 ∈ UG 2 → C0 ∈ UG 2 →
          ∀ {M}, inH M → inH (rhoMat A0 B0 C0 * M * star (rhoMat A0 B0 C0)) := by
        rintro A0 B0 C0 hA0 hB0 hC0 M ⟨A', hA', B', hB', C', hC', rfl⟩
        exact ⟨_, conj_SU hA0 hA', _, conj_SU hB0 hB', _, conj_SU hC0 hC', by rw [rho_star, rho_mul, rho_mul]⟩
      rw [mem_HSet, mem_HSet, conjval]
      refine ⟨fun hh => ?_, fun hh => ?_⟩
      · have h2 : ∀ {M}, inH M → inH (star U.1 * M * U.1) := fun hM => by
          have h1 := hcr (Unitary.star_mem (mSU.1 A.2).1) (Unitary.star_mem B.2)
            (Unitary.star_mem C.2) (inH_swapOp swap hM)
          rw [← rho_star, star_star] at h1
          rw [hEq, star_mul, star_swapOp]; simpa only [mul_assoc] using h1
        simpa only [mul_assoc, hU, mul_one, ← mul_assoc (star U.1) U.1, one_mul] using h2 hh
      · have h1 := inH_swapOp swap (hcr (mSU.1 A.2).1 B.2 C.2 hh)
        rw [hEq, star_mul, star_swapOp]; simpa only [mul_assoc] using h1
  · intro A B C
    constructor
    · intro h
      rw [rho_eq, ← bd_one] at h
      obtain ⟨h1, h2⟩ := bd_inj h
      obtain ⟨d, hA, hB⟩ := kron_eq_one h1
      obtain ⟨d', hA', hC⟩ := kron_eq_one h2
      have hd2 : d ^ 2 = 1 := by simpa [hB] using (mSU.1 B.2).2
      have hd'eq : d'⁻¹ = star d⁻¹ := by
        have := ext_iff.2 hA' 0 0; rw [hA] at this; simpa [cj] using this.symm
      rcases sq_eq_one_iff.1 hd2 with rfl | rfl
      · left; simp [hA, hB, hC, show d' = 1 by simpa using hd'eq]
      · right; simp [hA, hB, hC, show d' = -1 by simpa [inv_eq_iff_eq_inv] using hd'eq]
    · rintro (⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩) <;>
        (rw [hA, hB, hC]; ext ⟨s, i, j⟩ ⟨t, k, l⟩
         fin_cases s <;> fin_cases t <;> by_cases hi : i = k <;> by_cases hj : j = l <;>
           simp [rhoMat, one_apply, hi, hj])
