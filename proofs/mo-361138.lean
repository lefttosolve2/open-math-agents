-- Upstream: statements/mo-361138.lean (declaration OMA.S_mo_361138.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_361138
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib

namespace OMA.S_mo_361138

theorem sumk (n : Nat) (k : Fin (n + 1) → Nat) (hk : ∀ i, 1 ≤ k i) :
    ∑ i, (k i - 1) + (n + 1) = ∑ i, k i := by
  have e : ∑ i, k i = ∑ i, ((k i - 1) + 1) :=
    Finset.sum_congr rfl (fun i _ => by have := hk i; omega)
  rw [e, Finset.sum_add_distrib]
  simp

theorem part1 : ∀ (n a m : Nat) (k : Fin (n + 1) → Nat),
      1 ≤ m →
      (∀ i : Fin (n + 1), 1 ≤ k i) →
      (∑ i : Fin (n + 1), k i) - 1 ≤ a →
      (a + 1) * m = n + 1 →
      a = n ∧ m = 1 ∧ ∀ i : Fin (n + 1), k i = 1 := by
  intro n a m k hm hk hs he
  have hS := sumk n k hk
  have h1 : a + 1 ≤ n + 1 := by
    rw [← he]; exact Nat.le_mul_of_pos_right _ hm
  have ha : a = n := by omega
  subst ha
  have hm1 : m = 1 := by
    have : (a + 1) * m = (a + 1) * 1 := by rw [he, mul_one]
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos a) this
  refine ⟨rfl, hm1, fun i => ?_⟩
  have h0 : ∑ i, (k i - 1) = 0 := by omega
  have := (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
  have := hk i
  omega

theorem pull_eq {R : Type} [CommRing R] (n : Nat) (t : R) (k : Fin (n + 1) → Nat)
    (h dh_t : Fin (n + 1) → R) (dh_u : Fin (n + 1) → Fin n → R) (hk : ∀ i, 1 ≤ k i) :
    weightedPullbackJac t k h dh_t dh_u =
      Matrix.diagonal (fun i => t ^ (k i - 1)) * weightedReducedJac t k h dh_t dh_u *
        Matrix.diagonal (Fin.cases (1 : R) (fun _ => t)) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have p : t ^ (k i) = t ^ (k i - 1) * t := by
    rw [← pow_succ]; congr 1; have := hk i; omega
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [weightedPullbackJac, weightedReducedJac, Fin.cases_zero]
    rw [p]; ring
  · simp only [weightedPullbackJac, weightedReducedJac, Fin.cases_succ]
    rw [p]; ring

theorem part2 : ∀ (R : Type) [CommRing R] (n : Nat) (t : R) (k : Fin (n + 1) → Nat)
      (h dh_t : Fin (n + 1) → R) (dh_u : Fin (n + 1) → Fin n → R),
      (∀ i : Fin (n + 1), 1 ≤ k i) →
      (weightedPullbackJac t k h dh_t dh_u).det =
        t ^ ((∑ i : Fin (n + 1), k i) - 1) * (weightedReducedJac t k h dh_t dh_u).det ∧
      ((∃ i : Fin (n + 1), 2 ≤ k i) →
        t ^ (n + 1) ∣ (weightedPullbackJac t k h dh_t dh_u).det) := by
  intro R _ n t k h dh_t dh_u hk
  have hS := sumk n k hk
  have hdet : (weightedPullbackJac t k h dh_t dh_u).det =
      t ^ ((∑ i : Fin (n + 1), k i) - 1) * (weightedReducedJac t k h dh_t dh_u).det := by
    have d1 : (Matrix.diagonal (fun i => t ^ (k i - 1))).det = t ^ (∑ i, (k i - 1)) := by
      rw [Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
    have d2 : (Matrix.diagonal (Fin.cases (1 : R) (fun _ => t) : Fin (n + 1) → R)).det = t ^ n := by
      rw [Matrix.det_diagonal, Fin.prod_univ_succ]
      simp
    rw [pull_eq n t k h dh_t dh_u hk, Matrix.det_mul, Matrix.det_mul, d1, d2]
    rw [show (∑ i : Fin (n + 1), k i) - 1 = ∑ i, (k i - 1) + n by omega, pow_add]
    ring
  refine ⟨hdet, fun ⟨i, hi⟩ => ?_⟩
  have h2 : 1 ≤ ∑ i, (k i - 1) := by
    have := Finset.single_le_sum (f := fun i => k i - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  rw [hdet, show (∑ i : Fin (n + 1), k i) - 1 = (n + 1) + (∑ i, (k i - 1) - 1) by omega, pow_add t (n + 1), mul_assoc]
  exact dvd_mul_right _ _

theorem part3 : ∀ (R : Type) [CommRing R] (n : Nat)
      (h : Fin (n + 1) → R) (dh_u : Fin (n + 1) → Fin n → R),
      IsUnit (leadingJac h dh_u).det →
      ∃ c : Fin (n + 1) → R, ∑ i : Fin (n + 1), c i * h i = 1 := by
  intro R _ n h dh_u hu
  obtain ⟨u, hu⟩ := hu
  have e := Matrix.det_succ_column_zero (leadingJac h dh_u)
  refine ⟨fun i => (↑u⁻¹ : R) * ((-1) ^ (i : ℕ) *
    ((leadingJac h dh_u).submatrix i.succAbove Fin.succ).det), ?_⟩
  have e2 : ∀ i, leadingJac h dh_u i 0 = h i := fun i => rfl
  simp only [e2] at e
  calc ∑ i : Fin (n + 1), (↑u⁻¹ : R) * ((-1) ^ (i : ℕ) * ((leadingJac h dh_u).submatrix i.succAbove Fin.succ).det) * h i
      = (↑u⁻¹ : R) * ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) * h i * ((leadingJac h dh_u).submatrix i.succAbove Fin.succ).det := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_); ring
    _ = 1 := by rw [← e, ← hu, Units.inv_mul]


theorem blow_det {R : Type} [CommRing R] (n : Nat) (h : Fin (n + 1) → R) (h0_inv : R)
    (dw_t : Fin n → R) (dh_u : Fin (n + 1) → Fin n → R) :
    (blowupFactorJac h h0_inv dw_t dh_u).det =
      h 0 * ((h0_inv ^ 2) ^ n * (Matrix.of fun i j : Fin n =>
        h 0 * dh_u i.succ j - h i.succ * dh_u 0 j).det) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have z : ∀ j : Fin n, blowupFactorJac h h0_inv dw_t dh_u 0 j.succ = 0 := fun j => rfl
  simp only [z, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have s : (blowupFactorJac h h0_inv dw_t dh_u).submatrix Fin.succ (Fin.succAbove 0) =
      (h0_inv ^ 2) • (Matrix.of fun i j : Fin n => h 0 * dh_u i.succ j - h i.succ * dh_u 0 j) := by
    ext i j
    simp [blowupFactorJac]
  rw [s, Matrix.det_smul]
  simp [blowupFactorJac]

def elimMat {R : Type} [CommRing R] (n : Nat) (h : Fin (n + 1) → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Fin.cases (Fin.cases 1 (fun _ => 0))
    (fun i => Fin.cases (-h i.succ) (fun j => if i = j then h 0 else 0))

theorem elim_det {R : Type} [CommRing R] (n : Nat) (h : Fin (n + 1) → R) :
    (elimMat n h).det = h 0 ^ n := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have z : ∀ j : Fin n, elimMat n h 0 j.succ = 0 := fun j => rfl
  simp only [z, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have s : (elimMat n h).submatrix Fin.succ (Fin.succAbove 0) = Matrix.diagonal (fun _ => h 0) := by
    ext i j
    simp [elimMat, Matrix.diagonal_apply]
  rw [s, Matrix.det_diagonal]
  simp [elimMat]

theorem lead_det {R : Type} [CommRing R] (n : Nat) (h : Fin (n + 1) → R)
    (dh_u : Fin (n + 1) → Fin n → R) :
    h 0 ^ n * (leadingJac h dh_u).det =
      h 0 * (Matrix.of fun i j : Fin n => h 0 * dh_u i.succ j - h i.succ * dh_u 0 j).det := by
  rw [← elim_det n h, ← Matrix.det_mul, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have z : ∀ i : Fin n, (elimMat n h * leadingJac h dh_u) i.succ 0 = 0 := by
    intro i
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [elimMat, leadingJac]
    ring
  simp only [z, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have a : (elimMat n h * leadingJac h dh_u) 0 0 = h 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [elimMat, leadingJac]
  have s : (elimMat n h * leadingJac h dh_u).submatrix (Fin.succAbove 0) Fin.succ =
      Matrix.of fun i j : Fin n => h 0 * dh_u i.succ j - h i.succ * dh_u 0 j := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.of_apply]
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [elimMat, leadingJac]
    ring
  rw [a, s]
  simp

theorem part4 : ∀ (R : Type) [CommRing R] (n : Nat)
      (h : Fin (n + 1) → R) (h0_inv : R)
      (dw_t : Fin n → R) (dh_u : Fin (n + 1) → Fin n → R),
      h 0 * h0_inv = 1 →
      (h 0) ^ n * (blowupFactorJac h h0_inv dw_t dh_u).det = (leadingJac h dh_u).det ∧
      (IsUnit (leadingJac h dh_u).det ↔
        IsUnit (blowupFactorJac h h0_inv dw_t dh_u).det) := by
  intro R _ n h h0_inv dw_t dh_u hinv
  have u : (h 0 * h0_inv) ^ n = 1 := by rw [hinv, one_pow]
  have key := lead_det n h dh_u
  set dM := (Matrix.of fun i j : Fin n => h 0 * dh_u i.succ j - h i.succ * dh_u 0 j).det
  have eL : (leadingJac h dh_u).det = h0_inv ^ n * (h 0 * dM) := by
    rw [← key]
    calc (leadingJac h dh_u).det = (h 0 * h0_inv) ^ n * (leadingJac h dh_u).det := by rw [u, one_mul]
      _ = _ := by ring
  have e1 : (h 0) ^ n * (blowupFactorJac h h0_inv dw_t dh_u).det = (leadingJac h dh_u).det := by
    rw [eL, blow_det]
    calc h 0 ^ n * (h 0 * ((h0_inv ^ 2) ^ n * dM))
        = (h 0 * h0_inv) ^ n * (h0_inv ^ n * (h 0 * dM)) := by ring
      _ = _ := by rw [u, one_mul]
  refine ⟨e1, ?_⟩
  have hu : IsUnit (h 0 ^ n) := (show IsUnit (h 0) from ⟨⟨h 0, h0_inv, hinv, by rw [mul_comm]; exact hinv⟩, rfl⟩).pow n
  rw [← e1, IsUnit.mul_iff]
  exact ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩

theorem part5 : ∀ (R : Type) [CommRing R] (n : Nat) (t : R)
      (h : Fin (n + 1) → R) (h0_inv : R),
      h 0 * h0_inv = 1 →
      (∀ a b : R, t * a = t * b → a = b) →
      ∃! lift : R × (Fin n → R),
        lift.1 = t * h 0 ∧ ∀ i : Fin n, lift.1 * lift.2 i = t * h i.succ := by
  intro R _ n t h h0_inv hinv hc
  refine ⟨(t * h 0, fun i => h0_inv * h i.succ), ⟨rfl, fun i => ?_⟩, ?_⟩
  · dsimp only
    rw [show t * h 0 * (h0_inv * h i.succ) = t * (h 0 * h0_inv) * h i.succ by ring, hinv, mul_one]
  · rintro ⟨y1, y2⟩ ⟨hy1, hy2⟩
    dsimp only at hy1 hy2
    subst hy1
    refine Prod.ext rfl (funext fun i => ?_)
    have a : h 0 * y2 i = h i.succ := hc _ _ (by rw [← hy2 i]; ring)
    dsimp only
    calc y2 i = (h 0 * h0_inv) * y2 i := by rw [hinv, one_mul]
      _ = h0_inv * (h 0 * y2 i) := by ring
      _ = h0_inv * h i.succ := by rw [a]

end OMA.S_mo_361138

open OMA.S_mo_361138 in
theorem OMA.solution : type_of% @OMA.S_mo_361138.main :=
  ⟨part1, part2, part3, part4, part5⟩
