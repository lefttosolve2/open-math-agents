-- Upstream: statements/mo-470476.lean (declaration OMA.S_mo_470476.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_470476
import Mathlib.Tactic.Ring
import Mathlib

namespace OMA.S_mo_470476

theorem fs4 (f : Fin 4 → Int) : finSum 4 f = f 0 + f 1 + f 2 + f 3 := by
  simp [finSum]

def PH : Fin 4 → Fin 4 → Int := ![![1, 0, 0, 5], ![1, 1, 1, -1], ![1, -1, 1, -1], ![1, 0, -2, -1]]
def QH : Fin 4 → Fin 4 → Int := ![![-6, -10, -10, -10], ![0, -18, 18, 0], ![0, -6, -6, 12], ![-6, 2, 2, 2]]
def DH : Fin 4 → Int := ![18, -4, -12, -18]

theorem hodgeT : HasHodgeSignature 4 targetMat := by
  refine ⟨PH, QH, -36, DH, by decide, by decide, by decide, by decide, by decide⟩

def e8inv : Fin 8 → Fin 8 → Int := ![![-4, -7, -10, -8, -6, -4, -2, -5], ![-7, -14, -20, -16, -12, -8, -4, -10], ![-10, -20, -30, -24, -18, -12, -6, -15], ![-8, -16, -24, -20, -15, -10, -5, -12], ![-6, -12, -18, -15, -12, -8, -4, -9], ![-4, -8, -12, -10, -8, -6, -3, -6], ![-2, -4, -6, -5, -4, -3, -2, -3], ![-5, -10, -15, -12, -9, -6, -3, -8]]

def k3inv : Fin 22 → Fin 22 → Int :=
  fun i j =>
    if i.val < 6 ∧ j.val < 6 then k3LatticeMat i j
    else if h1 : 6 ≤ i.val ∧ i.val < 14 ∧ 6 ≤ j.val ∧ j.val < 14 then
      e8inv ⟨i.val - 6, by omega⟩ ⟨j.val - 6, by omega⟩
    else if h2 : 14 ≤ i.val ∧ 14 ≤ j.val then
      e8inv ⟨i.val - 14, by omega⟩ ⟨j.val - 14, by omega⟩
    else 0

set_option maxRecDepth 100000 in
theorem k3sym : IsSymmetric 22 k3LatticeMat := by
  unfold IsSymmetric; decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem k3uni : IsUnimodular 22 k3LatticeMat := by
  refine ⟨k3inv, ?_, ?_⟩ <;> decide


theorem finSum_eq : ∀ (n : Nat) (f : Fin n → Int), finSum n f = ∑ i, f i
  | 0, f => by simp [finSum]
  | n + 1, f => by
    rw [finSum, finSum_eq n, Fin.sum_univ_castSucc]
    rfl

theorem bil_eq (n : Nat) (M : Fin n → Fin n → Int) (u v : Fin n → Int) :
    bilinForm n M u v = ∑ i, ∑ j, u i * M i j * v j := by
  unfold bilinForm
  rw [finSum_eq]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [finSum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

theorem even_of (n : Nat) (M : Fin n → Fin n → Int) (hs : IsSymmetric n M)
    (hd : ∀ i, 2 ∣ M i i) : IsEvenLattice n M := by
  intro v
  let A : Fin n → Fin n → Int := fun i j =>
    if i.val < j.val then M i j else if i = j then M i i / 2 else 0
  have hA : ∀ i j, M i j = A i j + A j i := by
    intro i j
    simp only [A]
    rcases lt_trichotomy i.val j.val with h | h | h
    · have h2 : ¬ j.val < i.val := by omega
      have h3 : j ≠ i := fun e => by rw [e] at h; omega
      simp [h, h2, h3]
    · have e : i = j := Fin.ext h
      subst e
      simp
      obtain ⟨c, hc⟩ := hd i
      rw [hc]; omega
    · have h2 : ¬ i.val < j.val := by omega
      have h3 : i ≠ j := fun e => by rw [e] at h; omega
      simp [h, h2, h3, hs i j]
  have key : quadForm n M v = 2 * ∑ i, ∑ j, v i * A i j * v j := by
    unfold quadForm
    rw [bil_eq]
    have : ∀ i j, v i * M i j * v j = v i * A i j * v j + v j * A j i * v i := by
      intro i j; rw [hA i j]; ring
    simp only [this, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => v j * A j i * v i)]
    ring
  rw [key]
  exact dvd_mul_right 2 _

theorem det4_eq (M : Fin 4 → Fin 4 → Int) : det4 M = (Matrix.of M).det := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, det4, det3, Fin.succAbove]
  ring

theorem matMul4 (M N : Fin 4 → Fin 4 → Int) :
    Matrix.of (matMul 4 M N) = Matrix.of M * Matrix.of N := by
  ext i j
  simp [matMul, finSum_eq, Matrix.mul_apply]

theorem uni_det (M : Fin 4 → Fin 4 → Int) (h : IsUnimodular 4 M) :
    det4 M = 1 ∨ det4 M = -1 := by
  obtain ⟨N, h1, _⟩ := h
  have e : Matrix.of M * Matrix.of N = 1 := by
    rw [← matMul4, h1]
    ext i j
    simp [matId, Matrix.one_apply]
  have := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_one] at this
  rw [det4_eq]
  exact Int.eq_one_or_neg_one_of_mul_eq_one this


theorem mulId (n : Nat) (A : Fin n → Fin n → Int) : matMul n A (matId n) = A := by
  funext i j
  rw [matMul, finSum_eq, Finset.sum_eq_single j]
  · simp [matId]
  · intro b _ hb; simp [matId, hb]
  · simp

theorem idMul (n : Nat) (A : Fin n → Fin n → Int) : matMul n (matId n) A = A := by
  funext i j
  rw [matMul, finSum_eq, Finset.sum_eq_single i]
  · simp [matId]
  · intro b _ hb; simp [matId, Ne.symm hb]
  · simp

theorem trId (n : Nat) : matTranspose n (matId n) = matId n := by
  funext i j
  simp only [matTranspose, matId]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem blP2_diag (r : Nat) :
    blP2Mat r = matDiag (r + 1) (fun i => if i.val = 0 then 1 else -1) := rfl

theorem blP2_sq (r : Nat) : matMul (r + 1) (blP2Mat r) (blP2Mat r) = matId (r + 1) := by
  funext i j
  rw [matMul, finSum_eq, Finset.sum_eq_single i]
  · unfold blP2Mat matId
    by_cases h : i = j
    · subst h; split_ifs <;> simp
    · simp [h]
  · intro b _ hb; simp [blP2Mat, Ne.symm hb]
  · simp

theorem blP2_part (r : Nat) :
    IsSymmetric (r + 1) (blP2Mat r) ∧ IsUnimodular (r + 1) (blP2Mat r) ∧
      HasHodgeSignature (r + 1) (blP2Mat r) := by
  refine ⟨?_, ⟨blP2Mat r, blP2_sq r, blP2_sq r⟩, ?_⟩
  · intro i j
    unfold blP2Mat
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]
  · refine ⟨matId (r + 1), matId (r + 1), 1, fun i => if i.val = 0 then 1 else -1,
      one_ne_zero, ?_, ?_, ?_, ?_⟩
    · rw [mulId]; funext i j; simp [matScale]
    · rw [mulId]; funext i j; simp [matScale]
    · rw [trId, idMul, mulId]; rfl
    · intro i
      by_cases h : i.val = 0 <;> simp [h]

def colsQ : Fin 4 → Fin 8 → Int := ![![1, 0, 0, 0, 0, 0, 0, 0], ![1, 1, -1, -1, 0, 0, 0, 0],
  ![1, 1, 0, 0, -1, -1, 0, 0], ![1, 1, 0, 0, 0, 0, -1, -1]]

def colsP : Fin 4 → Fin 8 → Int := ![![1, -1, 0, 0, 0, 0, 0, 0], ![2, -1, -1, -1, -1, 0, 0, 0],
  ![2, -1, -1, 0, 0, -1, -1, 0], ![2, -1, 0, -1, 0, -1, 0, -1]]

def colsK : Fin 4 → Fin 22 → Int := fun i r =>
  ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![2, 1, 1, -2, 0, 0], ![2, 1, 1, 0, 1, -2]] i
    (if h : r.val < 6 then ⟨r.val, h⟩ else 0) * (if r.val < 6 then 1 else 0)

theorem fs8 (f : Fin 8 → Int) : finSum 8 f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp [finSum]

set_option maxHeartbeats 4000000 in
theorem embQ : ∃ cols : Fin 4 → Fin 8 → Int,
      IsPrimitiveIsometricEmbedding 4 8 targetMat (blQuadMat 6) cols ∧
      ∀ i : Fin 4,
        quadForm 8 (blQuadMat 6) (cols i) +
          bilinForm 8 (blQuadMat 6) (cols i) (blQuadCanonical 6) = -2 ∧
        0 ≤ bilinForm 8 (blQuadMat 6) (cols i) (blQuadRuling1 6) ∧
        0 ≤ bilinForm 8 (blQuadMat 6) (cols i) (blQuadRuling2 6) := by
  refine ⟨colsQ, ⟨by decide, ?_⟩, by decide⟩
  intro k v _ h
  have h2 := h 2
  have h4 := h 4
  have h6 := h 6
  have h0 := h 0
  simp [fs4, colsQ] at h0 h2 h4 h6
  have e0 : k ∣ v 0 := by
    have q : v 0 = (v 0 + v 1 + v 2 + v 3) - v 1 - v 2 - v 3 := by ring
    rw [q]; exact dvd_sub (dvd_sub (dvd_sub h0 h2) h4) h6
  have e1 := h2
  have e2 := h4
  have e3 := h6
  intro i
  fin_cases i <;> assumption

set_option maxHeartbeats 4000000 in
theorem embP : ∃ cols : Fin 4 → Fin 8 → Int,
      IsPrimitiveIsometricEmbedding 4 8 targetMat (blP2Mat 7) cols ∧
      ∀ i : Fin 4,
        quadForm 8 (blP2Mat 7) (cols i) +
          bilinForm 8 (blP2Mat 7) (cols i) (blP2Canonical 7) = -2 ∧
        0 < bilinForm 8 (blP2Mat 7) (cols i) (blP2Hyperplane 7) := by
  refine ⟨colsP, ⟨by decide, ?_⟩, by decide⟩
  intro k v _ h
  have h4 := h 4
  have h6 := h 6
  have h7 := h 7
  have h0 := h 0
  simp [fs4, colsP] at h0 h4 h6 h7
  have e0 : k ∣ v 0 := by
    have q : v 0 = (v 0 + v 1 * 2 + v 2 * 2 + v 3 * 2) - v 1 * 2 - v 2 * 2 - v 3 * 2 := by ring
    rw [q]
    exact dvd_sub (dvd_sub (dvd_sub h0 (dvd_mul_of_dvd_left h4 2))
      (dvd_mul_of_dvd_left h6 2)) (dvd_mul_of_dvd_left h7 2)
  have e1 := h4
  have e2 := h6
  have e3 := h7
  intro i
  fin_cases i <;> assumption

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem embK : ∃ cols : Fin 4 → Fin 22 → Int,
    IsPrimitiveIsometricEmbedding 4 22 targetMat k3LatticeMat cols := by
  refine ⟨colsK, by decide, ?_⟩
  intro k v _ h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h4 := h 4
  simp [fs4, colsK] at h0 h1 h2 h4
  have e2 : k ∣ v 2 := by
    have q : v 2 = (v 2 + v 3) - v 3 := by ring
    rw [q]; exact dvd_sub h2 h4
  have e1 : k ∣ v 1 := by
    have q : v 1 = (v 1 + v 2 + v 3) - (v 2 + v 3) := by ring
    rw [q]; exact dvd_sub h1 h2
  have e0 : k ∣ v 0 := by
    have q : v 0 = (v 0 + v 2 * 2 + v 3 * 2) - (v 2 + v 3) * 2 := by ring
    rw [q]; exact dvd_sub h0 (dvd_mul_of_dvd_left h2 2)
  intro i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact h4

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem k3diag : ∀ i : Fin 22, 2 ∣ k3LatticeMat i i := by decide

theorem negdef : ∀ v : Fin 4 → Int, bilinForm 4 targetMat (fun _ => 1) v = 0 →
    (∃ i : Fin 4, v i ≠ 0) → quadForm 4 targetMat v < 0 := by
  intro v hb hv
  simp only [quadForm, bilinForm, fs4] at hb ⊢
  simp [targetMat] at hb ⊢
  have hs : 0 < v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    by_contra hc
    have a1 : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have a2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have a3 : v 3 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have a0 : v 0 = 0 := by rw [a1, a2, a3] at hb; linarith
    obtain ⟨i, hi⟩ := hv
    fin_cases i <;> simp_all
  have h' : (v 1 + v 2 + v 3 + (v 0 + 2 * v 2 + 2 * v 3) + (v 0 + 2 * v 1 + 2 * v 3) +
      (v 0 + 2 * v 1 + 2 * v 2)) * (v 1 + v 2 + v 3) = 0 := by rw [hb]; ring
  nlinarith [sq_nonneg (v 1 + v 2 + v 3)]

theorem part1 : IsSymmetric 4 targetMat ∧
      IsEvenLattice 4 targetMat ∧
      det4 targetMat = -12 ∧
      ¬ IsUnimodular 4 targetMat ∧
      HasHodgeSignature 4 targetMat ∧
      (let e : Fin 4 → Int := fun _ => 1
       0 < quadForm 4 targetMat e ∧
       ∀ v : Fin 4 → Int, bilinForm 4 targetMat e v = 0 →
         (∃ i : Fin 4, v i ≠ 0) → quadForm 4 targetMat v < 0) := by
  have hs : IsSymmetric 4 targetMat := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  have hd : det4 targetMat = -12 := by decide
  refine ⟨hs, even_of 4 targetMat hs (by decide), hd, ?_, hodgeT, by decide, negdef⟩
  intro hu
  rcases uni_det _ hu with h | h <;> rw [hd] at h <;> omega

end OMA.S_mo_470476

open OMA.S_mo_470476 in
theorem OMA.solution : type_of% @OMA.S_mo_470476.main :=
  ⟨part1, embQ, embP, ⟨k3sym, even_of 22 _ k3sym k3diag, k3uni, embK⟩,
    ⟨uni_det, blP2_part⟩⟩

