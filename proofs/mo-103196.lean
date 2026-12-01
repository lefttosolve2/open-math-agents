import OMAStatements.S_mo_103196
import Mathlib

/-!
Proof of mo-103196. Over `F₂`, `(X³ + X² + X + 1)(X + 1) = X⁴ + 1` and
`(X⁴ + X³ + X² + X + 1)(X + 1) = X⁵ + 1`, so `f (X + 1)` and `g (X + 1)` have four terms each,
while `f` and `g` have five and six.
-/

namespace OMA.P_mo_103196

open Polynomial OMA.S_mo_103196

theorem two0 : (2 : (ZMod 2)[X]) = 0 := by
  have : (2 : ZMod 2) = 0 := rfl
  rw [show (2 : (ZMod 2)[X]) = C 2 from (map_ofNat C 2).symm, this, C_0]

theorem fmul (N : ℕ) : f N * (X + 1) = X ^ (N + 1) + X ^ N + X ^ 4 + 1 := by
  unfold f
  linear_combination (X ^ 3 + X ^ 2 + X) * two0

theorem gmul (N : ℕ) : g N * (X + 1) = X ^ (N + 1) + X ^ N + X ^ 5 + 1 := by
  unfold g
  linear_combination (X ^ 4 + X ^ 3 + X ^ 2 + X) * two0

theorem w4 (N a : ℕ) (ha : 0 < a) (haN : a < N) :
    weight (X ^ (N + 1) + X ^ N + X ^ a + 1 : (ZMod 2)[X]) = 4 := by
  unfold weight
  have : (X ^ (N + 1) + X ^ N + X ^ a + 1 : (ZMod 2)[X]).support = {N + 1, N, a, 0} := by
    ext k
    simp only [mem_support_iff, coeff_add, coeff_X_pow, coeff_one, Finset.mem_insert,
      Finset.mem_singleton]
    split_ifs <;> simp <;> omega
  rw [this]
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]

theorem wf (N : ℕ) (hN : 6 ≤ N) : weight (f N) = 5 := by
  unfold weight f
  have : (X ^ N + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).support = {N, 3, 2, 1, 0} := by
    ext k
    simp only [mem_support_iff, coeff_add, coeff_X_pow, coeff_X, coeff_one, Finset.mem_insert,
      Finset.mem_singleton]
    split_ifs <;> simp <;> omega
  rw [this]
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_singleton]

theorem wg (N : ℕ) (hN : 6 ≤ N) : weight (g N) = 6 := by
  unfold weight g
  have : (X ^ N + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).support = {N, 4, 3, 2, 1, 0} := by
    ext k
    simp only [mem_support_iff, coeff_add, coeff_X_pow, coeff_X, coeff_one, Finset.mem_insert,
      Finset.mem_singleton]
    split_ifs <;> simp <;> omega
  rw [this]
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.card_singleton]

end OMA.P_mo_103196

open Polynomial OMA.S_mo_103196 OMA.P_mo_103196 in
theorem OMA.solution : type_of% @OMA.S_mo_103196.main := by
  intro N hN
  refine ⟨by simpa using X_add_C_ne_zero (1 : ZMod 2), ?_⟩
  rw [fmul, gmul, w4 N 4 (by norm_num) (by omega), w4 N 5 (by norm_num) (by omega), wf N hN,
    wg N hN]
  norm_num
