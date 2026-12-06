import OMAStatements.S_oeis_a243516
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.P_oeis_a243516
open OMA.S_oeis_a243516

private inductive WC | c0 | c1 | c2 | c3 | c4 | c5 | c6 deriving DecidableEq

private def cls (s : WordState) : WC := match s.1.val with
  | 0 => .c0 | 1 => .c1 | 2 => .c2 | 3 => .c3 | 4 => .c4 | 5 => .c5 | _ => .c6

private def adm (s : WordState) : Prop := s.2.1 ≤ s.1 ∧ s.2.2 ≤ s.1 ∧ (s.1 = 0 ∨ s.2.1 ≠ s.2.2)
private instance (s : WordState) : Decidable (adm s) := by unfold adm; infer_instance

private def tr : WC → List WC
  | .c0 => [.c0, .c1] | .c1 => [.c2] | .c2 => [.c2, .c3] | .c3 => [.c3, .c3, .c4]
  | .c4 => [.c4, .c4, .c4, .c5] | .c5 => [.c5, .c5, .c5, .c5, .c6] | .c6 => [.c6, .c6, .c6, .c6, .c6, .c6]

set_option maxRecDepth 10000 in set_option maxHeartbeats 4000000 in
private theorem xfer : ∀ s : WordState, adm s → (allowed s).map (fun z => cls (advance s z)) = tr (cls s) := by decide

set_option maxRecDepth 10000 in set_option maxHeartbeats 4000000 in
private theorem aadm : ∀ s : WordState, adm s → ∀ z : Fin 8, z ∈ allowed s → adm (advance s z) := by decide

private def cnt : ℕ → WC → ℕ | 0, _ => 1 | k + 1, c => ((tr c).map (cnt k)).sum

private lemma lsuf (k : ℕ) (s : WordState) (h : adm s) : (suffixes s k).length = cnt k (cls s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [suffixes, List.length_flatMap, List.length_map, cnt]
    rw [← xfer s h, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun z hz => ih _ (aadm s h z hz))

private lemma c6 (k : ℕ) : cnt k .c6 = 6 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change cnt k .c6 + (cnt k .c6 + (cnt k .c6 + (cnt k .c6 + (cnt k .c6 + (cnt k .c6 + 0))))) = 6 ^ (k + 1)
    rw [ih, pow_succ]; omega

private lemma c5 (k : ℕ) : 2 * cnt k .c5 = 6 ^ k + 4 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 2 * (cnt k .c5 + (cnt k .c5 + (cnt k .c5 + (cnt k .c5 + (cnt k .c6 + 0))))) = 6 ^ (k + 1) + 4 ^ (k + 1)
    rw [c6, pow_succ, pow_succ]; omega

private lemma c4 (k : ℕ) : 6 * cnt k .c4 = 6 ^ k + 3 * 4 ^ k + 2 * 3 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 6 * (cnt k .c4 + (cnt k .c4 + (cnt k .c4 + (cnt k .c5 + 0)))) = 6 ^ (k + 1) + 3 * 4 ^ (k + 1) + 2 * 3 ^ (k + 1)
    have h := c5 k; simp only [pow_succ (3 : ℕ), pow_succ (4 : ℕ), pow_succ (6 : ℕ)]; omega

private lemma c3 (k : ℕ) : 24 * cnt k .c3 = 6 ^ k + 6 * 4 ^ k + 8 * 3 ^ k + 9 * 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 24 * (cnt k .c3 + (cnt k .c3 + (cnt k .c4 + 0))) = 6 ^ (k + 1) + 6 * 4 ^ (k + 1) + 8 * 3 ^ (k + 1) + 9 * 2 ^ (k + 1)
    have h := c4 k; simp only [pow_succ (2 : ℕ), pow_succ (3 : ℕ), pow_succ (4 : ℕ), pow_succ (6 : ℕ)]; omega

private lemma c2 (k : ℕ) : 120 * cnt k .c2 = 6 ^ k + 10 * 4 ^ k + 20 * 3 ^ k + 45 * 2 ^ k + 44 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 120 * (cnt k .c2 + (cnt k .c3 + 0)) = 6 ^ (k + 1) + 10 * 4 ^ (k + 1) + 20 * 3 ^ (k + 1) + 45 * 2 ^ (k + 1) + 44
    have h := c3 k; simp only [pow_succ (2 : ℕ), pow_succ (3 : ℕ), pow_succ (4 : ℕ), pow_succ (6 : ℕ)]; omega

private lemma c0 (n : ℕ) : 1800 * cnt (n + 1) .c0 = 2722 + 675 * 2 ^ n + 50 * 4 ^ n + 150 * 3 ^ n + 3 * 6 ^ n + 660 * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change 1800 * (cnt (k + 1) .c0 + (cnt k .c2 + 0)) =
      2722 + 675 * 2 ^ (k + 1) + 50 * 4 ^ (k + 1) + 150 * 3 ^ (k + 1) + 3 * 6 ^ (k + 1) + 660 * (k + 1)
    have h := c2 k; simp only [pow_succ (2 : ℕ), pow_succ (3 : ℕ), pow_succ (4 : ℕ), pow_succ (6 : ℕ)]; omega

private lemma cstd (n : ℕ) (hn : 1 ≤ n) :
    1800 * a n = 2722 + 675 * 2 ^ n + 50 * 4 ^ n + 150 * 3 ^ n + 3 * 6 ^ n + 660 * n := by
  rw [a, if_neg (by omega), lsuf _ _ (by decide)]; exact c0 n

private lemma cld (n : ℕ) (hn : 1 ≤ n) :
    1800 * a n = 2722 + 675 * 2 ^ n + 25 * 2 ^ (1 + 2 * n) + 50 * 3 ^ (1 + n) + 2 ^ n * 3 ^ (1 + n) + 660 * n := by
  rw [cstd n hn, show (6 : ℕ) ^ n = 2 ^ n * 3 ^ n from mul_pow 2 3 n]; simp only [pow_add, pow_mul]; ring

private lemma reca (n : ℕ) (hn : 1 ≤ n) :
    (a (n + 6) : ℤ) - 17 * a (n + 5) + 111 * a (n + 4) - 355 * a (n + 3) + 584 * a (n + 2) - 468 * a (n + 1) + 144 * a n = 0 := by
  have cf (i : ℕ) (hi : 1 ≤ i) : (1800 : ℤ) * a i = 2722 + 675 * 2 ^ i + 50 * 4 ^ i + 150 * 3 ^ i + 3 * 6 ^ i + 660 * i := by
    exact_mod_cast cstd i hi
  have sc : (1800 : ℤ) * (a (n + 6) - 17 * a (n + 5) + 111 * a (n + 4) -
      355 * a (n + 3) + 584 * a (n + 2) - 468 * a (n + 1) + 144 * a n) = 0 := by
    calc _ = 1800 * (a (n + 6) : ℤ) - 17 * (1800 * a (n + 5)) + 111 * (1800 * a (n + 4)) - 355 * (1800 * a (n + 3)) +
        584 * (1800 * a (n + 2)) - 468 * (1800 * a (n + 1)) + 144 * (1800 * a n) := by ring
      _ = 0 := by
        rw [cf (n + 6) (by omega), cf (n + 5) (by omega), cf (n + 4) (by omega), cf (n + 3) (by omega),
          cf (n + 2) (by omega), cf (n + 1) (by omega), cf n hn]
        push_cast; simp only [pow_add]; ring
  exact (mul_eq_zero.mp sc).resolve_left (by decide)

open PowerSeries in
private lemma ser :
    (1 - X) ^ 2 * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) * (1 - 6 * X) * PowerSeries.mk (fun n => (a n : ℤ)) =
      X * (3 - 46 * X + 258 * X ^ 2 - 655 * X ^ 3 + 739 * X ^ 4 - 288 * X ^ 5) := by
  have hd : (1 - X : ℤ⟦X⟧) ^ 2 * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) * (1 - 6 * X) =
      1 - C 17 * X ^ 1 + C 111 * X ^ 2 - C 355 * X ^ 3 + C 584 * X ^ 4 - C 468 * X ^ 5 + C 144 * X ^ 6 := by norm_num; ring
  have hn : (X : ℤ⟦X⟧) * (3 - 46 * X + 258 * X ^ 2 - 655 * X ^ 3 + 739 * X ^ 4 - 288 * X ^ 5) =
      C 3 * X ^ 1 - C 46 * X ^ 2 + C 258 * X ^ 3 - C 655 * X ^ 4 + C 739 * X ^ 5 - C 288 * X ^ 6 := by norm_num; ring
  rw [hd, hn]; ext n
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
  by_cases hn7 : n < 7
  · have h6 : a 6 = 280 := by have h := cstd 6 (by decide); norm_num at h; omega
    interval_cases n <;> norm_num [h6, show a 0 = 0 by decide, show a 1 = 3 by decide,
      show a 2 = 5 by decide, show a 3 = 10 by decide, show a 4 = 25 by decide, show a 5 = 77 by decide]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  simp only [if_pos (by omega : 1 ≤ k + 6), if_pos (by omega : 2 ≤ k + 6), if_pos (by omega : 3 ≤ k + 6),
    if_pos (by omega : 4 ≤ k + 6), if_pos (by omega : 5 ≤ k + 6), if_pos (by omega : 6 ≤ k + 6),
    if_neg (by omega : k + 6 ≠ 1), if_neg (by omega : k + 6 ≠ 2), if_neg (by omega : k + 6 ≠ 3),
    if_neg (by omega : k + 6 ≠ 4), if_neg (by omega : k + 6 ≠ 5), if_neg (by omega : k + 6 ≠ 6)]
  change (a (k + 6) : ℤ) - 17 * a (k + 5) + 111 * a (k + 4) - 355 * a (k + 3) + 584 * a (k + 2) - 468 * a (k + 1) + 144 * a k = _
  have hk := reca k (by omega); omega

end OMA.P_oeis_a243516

theorem OMA.solution : type_of% @OMA.S_oeis_a243516.main := ⟨OMA.P_oeis_a243516.ser, OMA.P_oeis_a243516.cld⟩
