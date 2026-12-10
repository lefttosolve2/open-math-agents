import OMAStatements.S_mo_361138
import Mathlib.Tactic

open OMA.S_mo_361138
open Finset

namespace OMA.P_mo_361138

lemma sum_bound {n : Nat} (k : Fin (n+1) → Nat) (hk : ∀ i, 1 ≤ k i) :
    n+1 ≤ ∑ i, k i := by
  calc
    n+1 = ∑ _i : Fin (n+1), (1 : Nat) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hk i)

lemma sum_strict {n : Nat} (k : Fin (n+1) → Nat) (hk : ∀ i, 1 ≤ k i)
    (hx : ∃ i, 2 ≤ k i) : n+1 < ∑ i, k i := by
  calc
    n+1 = ∑ _i : Fin (n+1), (1 : Nat) := by simp
    _ < _ := Finset.sum_lt_sum (fun i _ => hk i) (by
      obtain ⟨i, hi⟩ := hx
      exact ⟨i, mem_univ i, by omega⟩)

lemma weight_det {R : Type} [CommRing R] {n : Nat} (t : R)
    (k : Fin (n+1) → Nat) (h dt : Fin (n+1) → R)
    (du : Fin (n+1) → Fin n → R) (hk : ∀ i, 1 ≤ k i) :
    (weightedPullbackJac t k h dt du).det =
      t ^ ((∑ i, k i) - 1) * (weightedReducedJac t k h dt du).det := by
  let v : Fin (n+1) → R := fun i => t ^ (k i - 1)
  let w : Fin (n+1) → R := Fin.cases 1 (fun _ => t)
  let A := weightedReducedJac t k h dt du
  let B : Matrix (Fin (n+1)) (Fin (n+1)) R := Matrix.of fun i j => w j * A i j
  have he : weightedPullbackJac t k h dt du = Matrix.of (fun i j => v i * B i j) := by
    ext i j
    have hp : t ^ (k i) = t ^ (k i - 1) * t := by
      rw [← pow_succ]
      congr 1
      have := hk i
      omega
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [weightedPullbackJac, v, B, w, A, weightedReducedJac, hp]
      ring
    · simp [weightedPullbackJac, v, B, w, A, weightedReducedJac, hp]
      ring
  have hs : ∑ i, (k i - 1) + (n+1) = ∑ i, k i := by
    calc
      _ = (∑ i, (k i - 1)) + ∑ _i : Fin (n+1), (1 : Nat) := by simp
      _ = ∑ i, (k i - 1 + 1) := by rw [sum_add_distrib]
      _ = _ := sum_congr rfl fun i _ => by have := hk i; omega
  rw [he, Matrix.det_mul_column, show B.det = (∏ j, w j) * A.det from Matrix.det_mul_row w A]
  simp only [v, Finset.prod_pow_eq_pow_sum, w, Fin.prod_univ_succ, Fin.cases_zero,
    Fin.cases_succ, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_assoc, ← pow_add]
  congr 2
  omega

lemma blow_det {R : Type} [CommRing R] {n : Nat}
    (h : Fin (n+1) → R) (inv : R) (dt : Fin n → R)
    (du : Fin (n+1) → Fin n → R) (hi : h 0 * inv = 1) :
    h 0 ^ n * (blowupFactorJac h inv dt du).det = (leadingJac h du).det := by
  let L := leadingJac h du
  let A := blowupFactorJac h inv dt du
  let U : Matrix (Fin (n+1)) (Fin (n+1)) R := fun i =>
    Fin.cases (Fin.cases 1 (fun j => - inv * du 0 j))
      (fun i => Fin.cases 0 (fun j => (1 : Matrix (Fin n) (Fin n) R) i j)) i
  have hu : U.det = 1 := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp [U, Matrix.submatrix] <;> exact Matrix.det_one
  have hm : (L * U).det = L.det := by rw [Matrix.det_mul, hu, mul_one]
  have h0 : ∀ i : Fin (n+1), (L * U) i 0 = h i := by
    intro i
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [L, U, leadingJac]
  have hj : ∀ (i : Fin (n+1)) (j : Fin n),
      (L * U) i j.succ = du i j - h i * inv * du 0 j := by
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [L, U, leadingJac, Matrix.one_apply,
      mul_ite, Finset.sum_ite_eq', sub_eq_add_neg]
    ring
  have hc : (L * U).submatrix Fin.succ Fin.succ = h 0 • A.submatrix Fin.succ Fin.succ := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, hj, A,
      blowupFactorJac, Fin.cases_succ]
    linear_combination (-(1 + h 0 * inv) * du i.succ j + inv * h i.succ * du 0 j) * hi
  have hb : (L * U).det = h 0 * ((L * U).submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp [h0, hj, hi, mul_assoc]
  have ha : A.det = h 0 * (A.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp [A, blowupFactorJac]
  change h 0 ^ n * A.det = L.det
  rw [← hm, hb, hc, Matrix.det_smul, Fintype.card_fin, ha]
  ring

end OMA.P_mo_361138

open OMA.P_mo_361138

theorem OMA.solution : type_of% @OMA.S_mo_361138.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n a m k hm hk ha he
    have hb := sum_bound k hk
    have hl : n ≤ a := by omega
    have hu : a+1 ≤ (a+1)*m := by nlinarith
    have han : a = n := by omega
    have hmn : m = 1 := by subst a; nlinarith
    refine ⟨han, hmn, fun i => ?_⟩
    by_contra hn
    have hs := sum_strict k hk ⟨i, by have := hk i; omega⟩
    omega
  · intro R _ n t k h dt du hk
    rw [weight_det t k h dt du hk]
    refine ⟨rfl, fun hx => ?_⟩
    have hs := sum_strict k hk hx
    refine ⟨t ^ ((∑ i, k i) - 1 - (n+1)) * (weightedReducedJac t k h dt du).det, ?_⟩
    rw [← mul_assoc, ← pow_add]
    congr 2
    omega
  · intro R _ n h du hh
    let A := leadingJac h du
    obtain ⟨u, hu⟩ := hh
    refine ⟨fun i => ↑u⁻¹ * ((-1 : R) ^ (i : Nat) * (A.submatrix i.succAbove Fin.succ).det), ?_⟩
    have he := Matrix.det_succ_column_zero A
    simp only [A, leadingJac, Fin.cases_zero] at he
    change _ = A.det at hu
    calc
      _ = ↑u⁻¹ * A.det := by
        rw [Matrix.det_succ_column_zero A, Finset.mul_sum]
        apply sum_congr rfl
        intro i _
        simp [A, leadingJac]
        ring
      _ = 1 := by rw [← hu]; simp
  · intro R _ n h inv dt du hi
    have he := blow_det h inv dt du hi
    refine ⟨he, ?_⟩
    have hu : IsUnit (h 0) := IsUnit.of_mul_eq_one inv hi
    rw [← he]
    exact ⟨fun hh => isUnit_of_mul_isUnit_right hh, fun hh => (hu.pow n).mul hh⟩
  · intro R _ n t h inv hi ht
    refine ⟨(t * h 0, fun i => inv * h i.succ), ⟨rfl, fun i => ?_⟩, ?_⟩
    · simp only
      rw [mul_assoc, ← mul_assoc (h 0), hi, one_mul]
    · rintro ⟨x, w⟩ ⟨hx, hw⟩
      dsimp at hx hw
      subst x
      congr
      funext i
      have he := ht _ _ (by simpa [mul_assoc] using hw i)
      calc
        w i = inv * (h 0 * w i) := by rw [← mul_assoc, mul_comm inv (h 0), hi, one_mul]
        _ = _ := by rw [he]
