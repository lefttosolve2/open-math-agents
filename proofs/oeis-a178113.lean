import OMAStatements.S_oeis_a178113
import Mathlib

/-!
Proof of Jason Yuen's conjecture on OEIS A178113: a(2n) = A005773(n+1), a(2n+1) = 2 a(2n).

T(n,k) vanishes unless n and k have the same parity, and T(2m,2j) = T(2m+1,2j+1) = C(m,j).
So the defining relation Sum_k T(n,k) a(k) = b(n) splits into two binomial transforms:
Sum_j C(m,j) a(2j) = C(2m+1,m) and Sum_j C(m,j) a(2j+1) = C(2m+2,m+1) = 2 C(2m+1,m).
A binomial transform determines the sequence (the matrix is unitriangular), which gives
a(2j+1) = 2 a(2j) at once. Barry's formula says A005773(j+1) is the j-th forward
difference at 0 of c(i) = C(2i+1,i+1), and Newton's forward difference formula
(`shift_eq_sum_fwdDiff_iter`) shows its binomial transform is c(m) = C(2m+1,m).
-/

namespace OMA.A178113Proof

open OMA.S_oeis_a178113 Finset

theorem key (n : ℕ) : ∑ k ∈ range (n + 1), T n k * a k = b n := by
  have ha : a n = b n - ∑ k : Fin n, T n k * a k := by rw [a]
  rw [sum_range_succ, ha, Fin.sum_univ_eq_sum_range (fun k => T n k * a k) n]
  have : T n n = 1 := by
    unfold T; rw [if_pos ⟨le_rfl, by omega⟩]; simp
  rw [this]; ring

theorem split (f : ℕ → ℤ) (N : ℕ) :
    ∑ k ∈ range (2 * N), f k = ∑ j ∈ range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

theorem evenSys (m : ℕ) :
    ∑ j ∈ range (m + 1), (Nat.choose m j : ℤ) * a (2 * j) = (Nat.choose (2 * m + 1) m : ℤ) := by
  have h := key (2 * m)
  have h0 : T (2 * m) (2 * m + 1) = 0 := by unfold T; rw [if_neg (by omega)]
  rw [← add_zero (∑ k ∈ range (2 * m + 1), T (2 * m) k * a k), ← zero_mul (a (2 * m + 1)),
    ← h0, ← sum_range_succ, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, split] at h
  have hb : b (2 * m) = (Nat.choose (2 * m + 1) m : ℤ) := by
    unfold b; rw [show (2 * m + 1) / 2 = m by omega]
  rw [← hb, ← h]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have e1 : T (2 * m) (2 * j) = (Nat.choose m j : ℤ) := by
    unfold T; rw [if_pos ⟨by omega, by omega⟩, show 2 * m / 2 = m by omega,
      show 2 * j / 2 = j by omega]
  have e2 : T (2 * m) (2 * j + 1) = 0 := by unfold T; rw [if_neg (by omega)]
  rw [e1, e2]; ring

theorem oddSys (m : ℕ) :
    ∑ j ∈ range (m + 1), (Nat.choose m j : ℤ) * a (2 * j + 1) =
      (Nat.choose (2 * m + 2) (m + 1) : ℤ) := by
  have h := key (2 * m + 1)
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, split] at h
  have hb : b (2 * m + 1) = (Nat.choose (2 * m + 2) (m + 1) : ℤ) := by
    unfold b; rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
  rw [← hb, ← h]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have e1 : T (2 * m + 1) (2 * j + 1) = (Nat.choose m j : ℤ) := by
    unfold T; rw [if_pos ⟨by omega, by omega⟩, show (2 * m + 1) / 2 = m by omega,
      show (2 * j + 1) / 2 = j by omega]
  have e2 : T (2 * m + 1) (2 * j) = 0 := by unfold T; rw [if_neg (by omega)]
  rw [e1, e2]; ring

/-- A binomial transform determines the sequence. -/
theorem uniq (f g : ℕ → ℤ)
    (h : ∀ m, ∑ j ∈ range (m + 1), (Nat.choose m j : ℤ) * f j =
      ∑ j ∈ range (m + 1), (Nat.choose m j : ℤ) * g j) : ∀ m, f m = g m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hm := h m
    rw [sum_range_succ, sum_range_succ, Nat.choose_self] at hm
    have : ∑ j ∈ range m, (Nat.choose m j : ℤ) * f j =
        ∑ j ∈ range m, (Nat.choose m j : ℤ) * g j :=
      sum_congr rfl fun j hj => by rw [ih j (mem_range.mp hj)]
    rw [this] at hm
    simpa using hm

theorem a5773 (j : ℕ) :
    A005773 (j + 1) =
      (fwdDiff 1)^[j] (fun i : ℕ => (Nat.choose (2 * i + 1) (i + 1) : ℤ)) 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  unfold A005773
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [smul_eq_mul, smul_eq_mul, mul_one, zero_add]
  have : ((-1 : ℤ) ^ (j + k)) = (-1) ^ (j - k) := by
    rw [show j + k = (j - k) + 2 * k by omega, pow_add, pow_mul]; simp
  rw [this]

theorem evenA (m : ℕ) :
    ∑ j ∈ range (m + 1), (Nat.choose m j : ℤ) * A005773 (j + 1) =
      (Nat.choose (2 * m + 1) m : ℤ) := by
  have h := shift_eq_sum_fwdDiff_iter (h := (1 : ℕ))
    (fun i : ℕ => (Nat.choose (2 * i + 1) (i + 1) : ℤ)) m 0
  simp only [smul_eq_mul, mul_one, zero_add, nsmul_eq_mul] at h
  rw [← Nat.choose_symm_half, h]
  refine sum_congr rfl fun j _ => ?_
  rw [a5773]

end OMA.A178113Proof

open OMA.S_oeis_a178113 OMA.A178113Proof Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a178113.main := by
  intro n
  refine ⟨?_, ?_⟩
  · exact uniq (fun j => a (2 * j)) (fun j => A005773 (j + 1))
      (fun m => by rw [evenSys, evenA]) n
  · refine uniq (fun j => a (2 * j + 1)) (fun j => 2 * a (2 * j)) (fun m => ?_) n
    rw [oddSys]
    have : ∑ j ∈ range (m + 1), (Nat.choose m j : ℤ) * (2 * a (2 * j)) =
        2 * ∑ j ∈ range (m + 1), (Nat.choose m j : ℤ) * a (2 * j) := by
      rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
    rw [this, evenSys, show 2 * m + 2 = (2 * m + 1) + 1 by ring, Nat.choose_succ_succ,
      Nat.choose_symm_half]
    push_cast; ring
