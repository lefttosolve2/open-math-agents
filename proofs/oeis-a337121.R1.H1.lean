import OMAReductions.R_oeis_a337121_R1

-- Step oeis-a337121.R1.H1: hypothesis H1 of reduction oeis-a337121.R1
-- Credit: @58trgrgy2s-oss
-- For 4 ≤ n ≤ 100: pin prime(n) via a table checked against nextPrime, then exhibit an explicit pair (p1, p2) in the filter, checked by decide +kernel.

namespace OMA.P_oeis_a337121_R1_H1
open OMA.S_oeis_a337121

def T : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]
def W1 : List ℕ := [5, 7, 11, 11, 17, 13, 17, 23, 23, 23, 29, 31, 31, 31, 41, 41, 43, 47, 47, 43, 47, 53, 59, 59, 67, 59, 61, 71, 73, 71, 83, 79, 83, 89, 89, 97, 97, 103, 101, 113, 107, 101, 107, 113, 137, 127, 127, 127, 137, 131, 151, 131, 139, 139, 163, 149, 151, 149, 157, 173, 163, 167, 163, 173, 173, 191, 179, 181, 181, 191, 197, 239, 193, 197, 211, 211, 233, 223, 233, 223, 233, 269, 239, 227, 233, 233, 239, 241, 241, 251, 263, 263, 269, 271, 271, 269, 281]
def W2 : List ℕ := [3, 5, 3, 7, 5, 11, 13, 11, 17, 19, 17, 19, 23, 29, 23, 29, 31, 29, 37, 41, 43, 47, 43, 47, 43, 53, 53, 59, 61, 67, 59, 71, 71, 71, 79, 73, 79, 79, 83, 83, 89, 97, 97, 101, 89, 103, 107, 109, 107, 113, 103, 127, 127, 131, 113, 131, 137, 137, 139, 137, 151, 149, 157, 163, 167, 163, 173, 173, 179, 179, 179, 151, 191, 193, 191, 193, 179, 199, 193, 211, 211, 173, 211, 223, 227, 229, 227, 229, 239, 239, 233, 239, 239, 239, 257, 257, 263]

theorem T_next : ∀ i < 99, nextPrime (T.getD i 0) = T.getD (i + 1) 0 := by decide +kernel

theorem prime0_eq : ∀ k, k < 100 → prime0 k = T.getD k 0 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [prime0, ih (by omega)]
    exact T_next k (by omega)

def Q (P : ℕ) (x : ℕ × ℕ) : Prop :=
  x.1 < P ∧ x.2 < P ∧ Nat.Prime x.1 ∧ Nat.Prime x.2 ∧ x.1 ≠ 2 ∧ x.2 ≠ 2 ∧ x.2 < x.1 ∧
    x.2 < x.1 + M (x.1 - x.2) ∧ x.1 + x.2 = P + M (x.1 - x.2)

theorem W_ok : ∀ i < 97, Q (T.getD (i + 3) 0) (W1.getD i 0, W2.getD i 0) := by
  unfold Q; decide +kernel

theorem a_pos_of (n : ℕ) (x : ℕ × ℕ) (h : Q (pr n) x) : 0 < a n := by
  obtain ⟨h1, h2, h3⟩ := h
  apply Finset.card_pos.mpr
  exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩, h3⟩⟩

end OMA.P_oeis_a337121_R1_H1

theorem OMA.solution : OMA.R_oeis_a337121_R1.H1 := by
  intro n h4 h100
  have hq := OMA.P_oeis_a337121_R1_H1.W_ok (n - 4) (by omega)
  have hpr : OMA.S_oeis_a337121.pr n = OMA.P_oeis_a337121_R1_H1.T.getD (n - 4 + 3) 0 := by
    rw [OMA.S_oeis_a337121.pr, OMA.P_oeis_a337121_R1_H1.prime0_eq _ (by omega)]
    congr 1
    omega
  rw [← hpr] at hq
  exact OMA.P_oeis_a337121_R1_H1.a_pos_of n _ hq
