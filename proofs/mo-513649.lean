import OMAStatements.S_mo_513649
import Mathlib

namespace W236
open Polynomial

noncomputable def phi (a : ZMod 2) : ℚ[X] := if a = 0 then 1 else X
noncomputable def eps (a : ZMod 2) : ℚ[X] := if a = 0 then 1 else -1

lemma sum_zmod2 (f : ZMod 2 → ℚ[X]) : ∑ x, f x = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl, Finset.sum_pair (by decide)]

lemma z2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
lemma one_ne : (1 : ZMod 2) ≠ 0 := by decide
lemma one_one : (1 : ZMod 2) + 1 = 0 := by decide

lemma eps_add (a b : ZMod 2) : eps (a + b) = eps a * eps b := by
  rcases z2 a with rfl | rfl <;> rcases z2 b with rfl | rfl <;> simp [eps, one_ne, one_one]

lemma eps_sq (a : ZMod 2) : eps a * eps a = 1 := by
  rcases z2 a with rfl | rfl <;> simp [eps, one_ne]

lemma eps_sum {n : ℕ} (d : Fin n → ZMod 2) : eps (∑ i, d i) = ∏ i, eps (d i) := by
  classical
  have : ∀ s : Finset (Fin n), eps (∑ i ∈ s, d i) = ∏ i ∈ s, eps (d i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [eps]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eps_add, ih]
  exact this _

lemma sumP (n : ℕ) : ∑ d : Fin n → ZMod 2, ∏ i, phi (d i) = (1 + X) ^ n := by
  have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (ZMod 2)))
    (fun _ x => phi x)
  rw [Fintype.piFinset_univ] at this
  rw [← this, sum_zmod2]
  simp [phi]

lemma sumQ (n : ℕ) : ∑ d : Fin n → ZMod 2, eps (∑ i, d i) * ∏ i, phi (d i) = (1 - X) ^ n := by
  have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (ZMod 2)))
    (fun _ x => eps x * phi x)
  rw [Fintype.piFinset_univ] at this
  simp_rw [eps_sum, ← Finset.prod_mul_distrib]
  rw [← this, sum_zmod2]
  simp [phi, eps]
  ring

lemma phi_pow (a : ZMod 2) (k : ℕ) : 2 * phi a ^ k = (1 + X ^ k) + (1 - X ^ k) * eps a := by
  rcases z2 a with rfl | rfl <;> simp [phi, eps, one_ne] <;> ring


open OMA.S_mo_513649 in
lemma X_pow_weight {n : ℕ} (w : Fin n → ZMod 2) : (X : ℚ[X]) ^ weight w = ∏ j, phi (w j) := by
  classical
  unfold weight phi
  rw [Finset.prod_ite]
  simp

open OMA.S_mo_513649 in
lemma entry_right (k : ℕ) (c : Fin (k+3) → ZMod 2) (i : Fin (k+3)) :
    Matrix.vecMul c (G (k+3)) (Fin.natAdd (k+3) i) = c i := by
  simp only [Matrix.vecMul, dotProduct, G, Fin.natAdd]
  simp only [show ¬ (k + 3 + i.val < k + 3) by omega, if_false]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    have : ¬ (k + 3 + i.val = k + 3 + b.val) := by
      intro h; exact hb (Fin.ext (by omega))
    have h2 : ¬ (i.val = b.val) := by
      intro h; exact hb (Fin.ext (by omega))
    simp [h2]
  · simp

open OMA.S_mo_513649 in
lemma entry_left (k : ℕ) (c : Fin (k+3) → ZMod 2) (i : Fin (k+3)) :
    Matrix.vecMul c (G (k+3)) (Fin.castAdd (k+3) i) =
      (if i.val < 3 then c 1 else c 0) + ∑ r : Fin (k+1), c r.succ.succ := by
  simp only [Matrix.vecMul, dotProduct]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h1 : ∀ r : Fin (k+1), G (k+3) r.succ.succ (Fin.castAdd (k+3) i) = 1 := by
    intro r
    simp [G]
  simp only [h1, mul_one]
  by_cases hi : i.val < 3
  · simp [G, hi]
  · simp [G, hi]


open OMA.S_mo_513649 in
lemma wt_eq (k : ℕ) (c : Fin (k+3) → ZMod 2) :
    (X : ℚ[X]) ^ weight (Matrix.vecMul c (G (k+3))) =
      phi (c 1 + ∑ r : Fin (k+1), c r.succ.succ) ^ 3 *
      phi (c 0 + ∑ r : Fin (k+1), c r.succ.succ) ^ k * ∏ i, phi (c i) := by
  rw [X_pow_weight, Fin.prod_univ_add]
  simp_rw [entry_left, entry_right]
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h3 : ∀ i : Fin k, ¬ ((i.succ.succ.succ : Fin (k+3)).val < 3) := by
    intro i; simp
  simp only [h3, if_false, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp
  split_ifs with h
  · left
    simp only [h, ↓reduceIte]
    ring
  · exact absurd (lt_of_le_of_lt (Nat.mod_le _ _) (by norm_num)) h

lemma summand (k : ℕ) (x0 x1 : ZMod 2) (D : ZMod 2) (P : ℚ[X]) :
    4 * (phi (x1 + D) ^ 3 * phi (x0 + D) ^ k * (phi x0 * (phi x1 * P))) =
      phi x0 * phi x1 * (((1 + X^3) * (1 + X^k) + (1 - X^3) * (1 - X^k) * eps x0 * eps x1) * P
        + ((1 + X^3) * (1 - X^k) * eps x0 + (1 - X^3) * (1 + X^k) * eps x1) * (eps D * P)) := by
  have e1 := phi_pow (x1 + D) 3
  have e2 := phi_pow (x0 + D) k
  rw [eps_add] at e1 e2
  have e3 := eps_sq D
  linear_combination (2 * phi (x0 + D) ^ k * (phi x0 * (phi x1 * P))) * e1
    + ((1 + X ^ 3 + (1 - X ^ 3) * (eps x1 * eps D)) * (phi x0 * (phi x1 * P))) * e2
    + ((1 - X^3) * (1 - X^k) * eps x1 * eps x0 * phi x0 * phi x1 * P) * e3

lemma inner (k : ℕ) (x0 x1 : ZMod 2) :
    4 * ∑ d : Fin (k+1) → ZMod 2, phi (x1 + ∑ i, d i) ^ 3 * phi (x0 + ∑ i, d i) ^ k *
        (phi x0 * (phi x1 * ∏ i, phi (d i))) =
      phi x0 * phi x1 * (((1 + X^3) * (1 + X^k) + (1 - X^3) * (1 - X^k) * eps x0 * eps x1)
        * (1 + X) ^ (k+1)
        + ((1 + X^3) * (1 - X^k) * eps x0 + (1 - X^3) * (1 + X^k) * eps x1) * (1 - X) ^ (k+1)) := by
  rw [Finset.mul_sum]
  simp_rw [summand]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sumP, sumQ]

open OMA.S_mo_513649 in
lemma enum_eq (k : ℕ) : weightEnum (k+3) =
    ∑ c : Fin (k+3) → ZMod 2, (X : ℚ[X]) ^ weight (Matrix.vecMul c (G (k+3))) := by
  unfold weightEnum code
  rw [Finset.sum_image]
  intro c1 _ c2 _ h
  funext i
  have := congrFun h (Fin.natAdd _ i)
  simp only at this
  rwa [entry_right, entry_right] at this

open OMA.S_mo_513649 in
lemma enum_split (k : ℕ) : weightEnum (k+3) =
    ∑ x0 : ZMod 2, ∑ x1 : ZMod 2, ∑ d : Fin (k+1) → ZMod 2,
      phi (x1 + ∑ i, d i) ^ 3 * phi (x0 + ∑ i, d i) ^ k *
        (phi x0 * (phi x1 * ∏ i, phi (d i))) := by
  rw [enum_eq]
  simp_rw [wt_eq]
  rw [← (Fin.consEquiv (fun _ => ZMod 2)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x0 _ => ?_)
  rw [← (Fin.consEquiv (fun _ => ZMod 2)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x1 _ => Finset.sum_congr rfl (fun d _ => ?_))
  simp [Fin.consEquiv, Fin.prod_univ_succ]

end W236

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_513649.main := by
  intro m hm h4
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := by
    obtain ⟨t, rfl⟩ := h4
    exact ⟨4 * t - 3, by omega⟩
  rw [W236.enum_split, show k + 3 - 2 = k + 1 by omega]
  apply mul_left_cancel₀ (show (4 : ℚ[X]) ≠ 0 by norm_num)
  have h4 : (4 : ℚ[X]) * C (1 / 2) = 2 := by
    rw [← map_ofNat C 4, ← C_mul, show (4 : ℚ) * (1 / 2) = 2 by norm_num, map_ofNat]
  rw [← mul_assoc, h4]
  simp only [W236.sum_zmod2 (fun x0 => ∑ x1 : ZMod 2, _)]
  simp only [W236.sum_zmod2 (fun x1 => ∑ d : Fin (k+1) → ZMod 2, _)]
  simp only [mul_add, W236.inner]
  simp [W236.phi, W236.eps, W236.one_ne]
  ring
