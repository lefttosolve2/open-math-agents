import OMAReductions.R_oeis_a274274_R1
import Mathlib

namespace OMA.Proof_oeis_a274274_R1_H1

open OMA.S_oeis_a274274

private lemma pos_of_ordered_witness {n x y z : ℕ} (h : x ^ 3 + y ^ 2 + z ^ 2 = n)
    (hyz : y ≤ z) : 0 < a n := by
  unfold a
  refine Finset.card_pos.mpr ⟨(x, y, z), ?_⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨⟨?_, ?_, ?_⟩, h, hyz⟩
  · have := Nat.le_self_pow (by omega : 3 ≠ 0) x
    omega
  · have := Nat.le_self_pow (by omega : 2 ≠ 0) y
    omega
  · have := Nat.le_self_pow (by omega : 2 ≠ 0) z
    omega

private def oddPartAux : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 2 = 0 then oddPartAux fuel (n / 2) else n

private def oddPart (n : ℕ) : ℕ := oddPartAux 8 n

private lemma oddPartAux_pow2_mul (fuel k m : ℕ) (hfuel : k ≤ fuel) :
    oddPartAux fuel (2 ^ k * (4 * m + 1)) = 4 * m + 1 := by
  induction k generalizing fuel with
  | zero =>
    cases fuel with
    | zero => simp [oddPartAux]
    | succ f =>
      simp only [pow_zero, one_mul, oddPartAux]
      have hmod : (4 * m + 1) % 2 ≠ 0 := by omega
      simp [hmod]
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [oddPartAux]
      have hdiv : 2 ^ (k + 1) * (4 * m + 1) = 2 * (2 ^ k * (4 * m + 1)) := by
        rw [pow_succ']
        ring
      rw [hdiv]
      simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2)]
      exact ih f (by omega)

private lemma oddPart_pow2_mul (k m : ℕ) (hle : 2 ^ k * (4 * m + 1) ≤ 200) :
    oddPart (2 ^ k * (4 * m + 1)) = 4 * m + 1 := by
  apply oddPartAux_pow2_mul
  by_contra hgt
  have hk : 9 ≤ k := by omega
  have h1 : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have h2 : 1 ≤ 4 * m + 1 := by omega
  have h3 : 2 ^ 9 ≤ 2 ^ k * (4 * m + 1) := by nlinarith
  norm_num at h3
  omega

private def tableA : List (List (ℕ × ℕ × ℕ)) := [
  [(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 1, 1), (0, 0, 2), (0, 1, 2), (1, 1, 2), (0, 0, 0), (0, 2, 2), (0, 0, 3), (0, 1, 3), (1, 1, 3), (2, 0, 2), (0, 2, 3), (1, 2, 3), (0, 0, 0), (0, 0, 4), (0, 1, 4), (0, 3, 3), (1, 3, 3)],
  [(0, 2, 4), (1, 2, 4), (0, 0, 0), (0, 0, 0), (2, 0, 4), (0, 0, 5), (0, 1, 5), (1, 1, 5), (2, 2, 4), (0, 2, 5), (1, 2, 5), (3, 0, 2), (0, 4, 4), (1, 4, 4), (0, 3, 5), (1, 3, 5), (0, 0, 6), (0, 1, 6), (1, 1, 6), (0, 0, 0)],
  [(0, 2, 6), (0, 4, 5), (1, 4, 5), (3, 0, 4), (2, 0, 6), (0, 3, 6), (1, 3, 6), (3, 2, 4), (2, 2, 6), (0, 0, 7), (0, 1, 7), (1, 1, 7), (0, 4, 6), (0, 2, 7), (1, 2, 7), (0, 0, 0), (3, 2, 5), (2, 0, 7), (0, 3, 7), (1, 3, 7)],
  [(2, 4, 6), (0, 5, 6), (1, 5, 6), (3, 0, 6), (0, 0, 8), (0, 1, 8), (1, 1, 8), (3, 2, 6), (0, 2, 8), (1, 2, 8), (0, 0, 0), (0, 0, 0), (0, 6, 6), (0, 3, 8), (0, 5, 7), (1, 5, 7), (2, 2, 8), (3, 1, 7), (0, 0, 0), (3, 4, 6)],
  [(0, 4, 8), (0, 0, 9), (0, 1, 9), (1, 1, 9), (4, 2, 4), (0, 2, 9), (1, 2, 9), (0, 0, 0), (2, 4, 8), (0, 5, 8), (0, 3, 9), (1, 3, 9), (3, 1, 8), (2, 2, 9), (0, 0, 0), (3, 2, 8), (4, 4, 4), (0, 4, 9), (0, 7, 7), (1, 7, 7)],
  [(0, 0, 10), (0, 1, 10), (1, 1, 10), (0, 0, 0), (0, 2, 10), (1, 2, 10), (0, 5, 9), (1, 5, 9), (2, 0, 10), (0, 3, 10), (1, 3, 10), (0, 0, 0), (2, 2, 10), (0, 7, 8), (1, 7, 8), (0, 0, 0), (0, 4, 10), (0, 6, 9), (1, 6, 9), (0, 0, 0)],
  [(0, 0, 0), (0, 0, 11), (0, 1, 11), (1, 1, 11), (2, 4, 10), (0, 2, 11), (1, 2, 11), (3, 0, 10), (0, 8, 8), (1, 8, 8), (0, 3, 11), (1, 3, 11), (4, 2, 8), (2, 2, 11), (5, 0, 3), (5, 1, 3), (0, 6, 10), (0, 4, 11), (1, 4, 11), (0, 0, 0)],
  [(3, 7, 8), (5, 0, 4), (5, 1, 4), (3, 4, 10), (0, 0, 12), (0, 1, 12), (0, 5, 11), (1, 5, 11), (0, 2, 12), (0, 7, 10), (1, 7, 10), (5, 1, 5), (2, 0, 12), (0, 3, 12), (1, 3, 12), (3, 8, 8), (2, 2, 12), (0, 6, 11), (1, 6, 11), (5, 3, 5)],
  [(0, 4, 12), (1, 4, 12), (0, 9, 9), (1, 9, 9), (0, 8, 10), (1, 8, 10), (5, 4, 5), (0, 0, 0), (2, 4, 12), (0, 0, 13), (0, 1, 13), (1, 1, 13), (2, 8, 10), (0, 2, 13), (1, 2, 13), (3, 2, 12), (3, 7, 10), (2, 0, 13), (0, 3, 13), (1, 3, 13)],
  [(0, 6, 12), (0, 9, 10), (1, 9, 10), (5, 3, 7), (3, 6, 11), (0, 4, 13), (1, 4, 13), (3, 4, 12), (2, 6, 12), (2, 9, 10), (5, 1, 8), (3, 8, 10), (4, 8, 8), (0, 7, 12), (0, 5, 13), (1, 5, 13), (0, 0, 14), (0, 1, 14), (1, 1, 14), (5, 5, 7)],
  [(0, 2, 14)]
]

private def table3 : List (List (ℕ × ℕ × ℕ)) := [
  [(0, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1), (0, 1, 1), (1, 1, 1), (0, 0, 0), (0, 2, 1), (1, 2, 1), (0, 3, 0), (1, 3, 0), (2, 0, 1), (0, 0, 2), (0, 1, 2), (1, 1, 2), (2, 2, 1), (0, 2, 2), (1, 2, 2), (0, 0, 0), (0, 4, 1)],
  [(1, 4, 1), (0, 3, 2), (1, 3, 2), (0, 0, 0), (2, 2, 2), (0, 5, 0), (1, 5, 0), (0, 0, 3), (0, 1, 3), (1, 1, 3), (3, 0, 1), (0, 2, 3), (1, 2, 3), (2, 5, 0), (3, 2, 1), (2, 0, 3), (0, 3, 3), (0, 5, 2), (1, 5, 2), (0, 6, 1)],
  [(1, 6, 1), (0, 0, 0), (0, 0, 0), (0, 4, 3), (1, 4, 3), (2, 5, 2), (3, 4, 1), (2, 6, 1), (0, 0, 4), (0, 1, 4), (1, 1, 4), (2, 4, 3), (0, 2, 4), (1, 2, 4), (3, 0, 3), (3, 1, 3), (2, 0, 4), (0, 3, 4), (1, 3, 4), (0, 0, 0)],
  [(2, 2, 4), (0, 7, 2), (1, 7, 2), (0, 6, 3), (0, 4, 4), (1, 4, 4), (3, 6, 1), (0, 8, 1), (1, 8, 1), (2, 7, 2), (3, 4, 3), (2, 6, 3), (2, 4, 4), (0, 5, 4), (1, 5, 4), (0, 0, 5), (0, 1, 5), (1, 1, 5), (0, 0, 0), (0, 2, 5)],
  [(1, 2, 5), (0, 9, 0), (1, 9, 0), (2, 0, 5), (0, 3, 5), (1, 3, 5), (0, 0, 0), (2, 2, 5), (3, 7, 2), (2, 9, 0), (3, 6, 3), (0, 4, 5), (1, 4, 5), (0, 9, 2), (1, 9, 2), (4, 2, 3), (0, 0, 0), (0, 7, 4), (1, 7, 4), (2, 4, 5)],
  [(0, 5, 5), (1, 5, 5), (3, 0, 5), (0, 10, 1), (1, 10, 1), (2, 7, 4), (3, 2, 5), (4, 4, 3), (0, 0, 6), (0, 1, 6), (1, 1, 6), (0, 6, 5), (0, 2, 6), (1, 2, 6), (0, 0, 0), (0, 0, 0), (2, 0, 6), (0, 3, 6), (1, 3, 6), (2, 6, 5)],
  [(2, 2, 6), (0, 11, 0), (1, 11, 0), (0, 0, 0), (0, 4, 6), (1, 4, 6), (5, 1, 0), (0, 10, 3), (1, 10, 3), (0, 9, 4), (1, 9, 4), (4, 8, 1), (2, 4, 6), (0, 5, 6), (1, 5, 6), (2, 10, 3), (3, 1, 6), (2, 9, 4), (3, 6, 5), (0, 8, 5)],
  [(1, 8, 5), (2, 5, 6), (0, 0, 0), (4, 2, 5), (0, 6, 6), (1, 6, 6), (5, 3, 2), (0, 0, 7), (0, 1, 7), (1, 1, 7), (5, 5, 0), (0, 2, 7), (1, 2, 7), (5, 1, 3), (3, 10, 3), (2, 0, 7), (0, 3, 7), (0, 7, 6), (1, 7, 6), (2, 2, 7)],
  [(3, 5, 6), (4, 7, 4), (5, 5, 2), (0, 4, 7), (1, 4, 7), (2, 7, 6), (3, 8, 5), (4, 10, 1), (5, 4, 3), (0, 11, 4), (1, 11, 4), (0, 12, 3), (0, 5, 7), (1, 5, 7), (3, 0, 7), (0, 10, 5), (1, 10, 5), (2, 11, 4), (3, 2, 7), (2, 12, 3)],
  [(2, 5, 7), (0, 13, 2), (1, 13, 2), (0, 6, 7), (1, 6, 7), (4, 11, 0), (5, 7, 2), (0, 0, 0), (4, 4, 6), (0, 9, 6), (1, 9, 6), (2, 6, 7), (0, 0, 8), (0, 1, 8), (1, 1, 8), (0, 0, 0), (0, 2, 8), (1, 2, 8), (3, 12, 3), (0, 14, 1)],
  [(1, 14, 1)]
]

private def table2 : List (List (ℕ × ℕ × ℕ)) := [
  [(0, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 1), (0, 2, 0), (1, 2, 0), (0, 2, 1), (1, 2, 1), (0, 0, 2), (0, 1, 2), (1, 1, 2), (0, 3, 1), (0, 2, 2), (1, 2, 2), (2, 2, 1), (0, 0, 0), (0, 4, 0), (0, 3, 2), (0, 0, 3), (0, 1, 3)],
  [(1, 1, 3), (0, 0, 0), (0, 2, 3), (1, 2, 3), (0, 4, 2), (0, 5, 0), (1, 5, 0), (0, 3, 3), (1, 3, 3), (3, 0, 1), (2, 2, 3), (3, 2, 0), (0, 0, 4), (0, 1, 4), (0, 4, 3), (1, 4, 3), (0, 2, 4), (1, 2, 4), (0, 6, 1), (1, 6, 1)],
  [(2, 0, 4), (0, 3, 4), (1, 3, 4), (0, 5, 3), (0, 6, 2), (1, 6, 2), (2, 6, 1), (0, 0, 0), (0, 4, 4), (0, 7, 0), (0, 0, 5), (0, 1, 5), (1, 1, 5), (0, 0, 0), (0, 2, 5), (1, 2, 5), (2, 4, 4), (0, 5, 4), (1, 5, 4), (0, 3, 5)],
  [(1, 3, 5), (3, 4, 3), (2, 2, 5), (3, 2, 4), (0, 8, 0), (1, 8, 0), (0, 4, 5), (0, 7, 3), (0, 6, 4), (1, 6, 4), (3, 5, 3), (3, 6, 2), (0, 0, 6), (0, 1, 6), (1, 1, 6), (0, 5, 5), (0, 2, 6), (1, 2, 6), (3, 1, 5), (0, 0, 0)],
  [(2, 0, 6), (0, 3, 6), (0, 8, 3), (0, 9, 1), (1, 9, 1), (0, 0, 0), (0, 6, 5), (1, 6, 5), (0, 4, 6), (0, 9, 2), (1, 9, 2), (2, 9, 1), (0, 0, 0), (3, 4, 5), (2, 6, 5), (3, 6, 4), (0, 8, 4), (0, 5, 6), (0, 0, 7), (0, 1, 7)],
  [(0, 10, 0), (1, 10, 0), (0, 2, 7), (1, 2, 7), (2, 8, 4), (2, 5, 6), (2, 0, 7), (0, 3, 7), (0, 6, 6), (1, 6, 6), (2, 2, 7), (0, 0, 0), (4, 4, 4), (0, 9, 4), (0, 4, 7), (1, 4, 7), (2, 6, 6), (0, 0, 0), (0, 10, 3), (1, 10, 3)],
  [(0, 0, 0), (0, 7, 6), (1, 7, 6), (0, 5, 7), (1, 5, 7), (3, 0, 7), (2, 10, 3), (3, 10, 0), (0, 0, 8), (0, 1, 8), (1, 1, 8), (0, 9, 5), (0, 2, 8), (1, 2, 8), (0, 6, 7), (1, 6, 7), (0, 8, 6), (0, 3, 8), (1, 3, 8), (0, 11, 3)],
  [(1, 11, 3), (3, 4, 7), (2, 6, 7), (5, 0, 3), (0, 4, 8), (1, 4, 8), (0, 12, 1), (0, 7, 7), (1, 7, 7), (5, 4, 2), (0, 10, 5), (1, 10, 5), (0, 12, 2), (0, 5, 8), (1, 5, 8), (2, 7, 7), (3, 1, 8), (5, 0, 4), (2, 10, 5), (3, 2, 8)],
  [(2, 12, 2), (2, 5, 8), (0, 0, 9), (0, 1, 9), (0, 6, 8), (1, 6, 8), (0, 2, 9), (1, 2, 9), (5, 5, 3), (0, 13, 0), (1, 13, 0), (0, 3, 9), (0, 10, 6), (1, 10, 6), (2, 2, 9), (5, 0, 5), (0, 12, 4), (0, 7, 8), (0, 4, 9), (0, 9, 7)],
  [(1, 9, 7), (0, 0, 0), (4, 10, 3), (0, 0, 0), (2, 12, 4), (2, 7, 8), (2, 4, 9), (0, 5, 9), (1, 5, 9), (3, 0, 9), (3, 1, 9), (3, 6, 8), (0, 8, 8), (0, 11, 6), (0, 12, 5), (1, 12, 5), (0, 14, 0), (1, 14, 0), (0, 6, 9), (1, 6, 9)],
  [(0, 0, 10)]
]

private def getTbl (tbl : List (List (ℕ × ℕ × ℕ))) (n : ℕ) : ℕ × ℕ × ℕ :=
  (tbl.getD (n / 20) []).getD (n % 20) (0, 0, 0)

private def hasA (n : ℕ) : Bool :=
  let w := getTbl tableA n
  (w.1 ^ 3 + w.2.1 ^ 2 + w.2.2 ^ 2 == n) && decide (w.2.1 ≤ w.2.2)

private def hasRep (c : ℕ) (tbl : List (List (ℕ × ℕ × ℕ))) (n : ℕ) : Bool :=
  let w := getTbl tbl n
  w.1 ^ 3 + w.2.1 ^ 2 + c * w.2.2 ^ 2 == n

private lemma pos_of_hasA {n : ℕ} (h : hasA n = true) : 0 < a n := by
  unfold hasA at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact pos_of_ordered_witness h.1 h.2

private lemma rep_of_hasRep {c n : ℕ} {tbl : List (List (ℕ × ℕ × ℕ))}
    (h : hasRep c tbl n = true) : rep c n := by
  unfold hasRep at h
  simp only [beq_iff_eq] at h
  exact ⟨_, _, _, h⟩

private def checkRow (n : ℕ) : Bool :=
  (hasA n || (decide (2 ≤ n) && hasA (n - 2))) &&
  (hasA n || (decide (6 ≤ n) && hasA (n - 6))) &&
  (hasA n || (oddPart n % 4 == 3)) &&
  (hasRep 3 table3 n || (decide (3 ≤ n) && hasRep 3 table3 (n - 3))) &&
  ([4, 5, 11, 12].all fun d => hasRep 2 table2 n || (decide (d ≤ n) && hasRep 2 table2 (n - d)))

private def allNat : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, _ => true
  | count + 1, start, p => p start && allNat count (start + 1) p

private lemma allNat_spec (count start : ℕ) (p : ℕ → Bool)
    (h : allNat count start p = true) :
    ∀ n, start ≤ n → n < start + count → p n = true := by
  induction count generalizing start with
  | zero => intro n h1 h2; omega
  | succ c ih =>
    simp only [allNat, Bool.and_eq_true] at h
    intro n h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (start + 1) h.2 n (by omega) (by omega)

private lemma c0 : allNat 20 0 checkRow = true := by decide
private lemma c1 : allNat 20 20 checkRow = true := by decide
private lemma c2 : allNat 20 40 checkRow = true := by decide
private lemma c3 : allNat 20 60 checkRow = true := by decide
private lemma c4 : allNat 20 80 checkRow = true := by decide
private lemma c5 : allNat 20 100 checkRow = true := by decide
private lemma c6 : allNat 20 120 checkRow = true := by decide
private lemma c7 : allNat 20 140 checkRow = true := by decide
private lemma c8 : allNat 20 160 checkRow = true := by decide
private lemma c9 : allNat 20 180 checkRow = true := by decide
private lemma c10 : allNat 1 200 checkRow = true := by decide

private lemma checkAll (n : ℕ) (hn : n ≤ 200) : checkRow n = true := by
  by_cases h0 : n < 20
  · exact allNat_spec 20 0 checkRow c0 n (by omega) (by omega)
  by_cases h1 : n < 40
  · exact allNat_spec 20 20 checkRow c1 n (by omega) (by omega)
  by_cases h2 : n < 60
  · exact allNat_spec 20 40 checkRow c2 n (by omega) (by omega)
  by_cases h3 : n < 80
  · exact allNat_spec 20 60 checkRow c3 n (by omega) (by omega)
  by_cases h4 : n < 100
  · exact allNat_spec 20 80 checkRow c4 n (by omega) (by omega)
  by_cases h5 : n < 120
  · exact allNat_spec 20 100 checkRow c5 n (by omega) (by omega)
  by_cases h6 : n < 140
  · exact allNat_spec 20 120 checkRow c6 n (by omega) (by omega)
  by_cases h7 : n < 160
  · exact allNat_spec 20 140 checkRow c7 n (by omega) (by omega)
  by_cases h8 : n < 180
  · exact allNat_spec 20 160 checkRow c8 n (by omega) (by omega)
  by_cases h9 : n < 200
  · exact allNat_spec 20 180 checkRow c9 n (by omega) (by omega)
  exact allNat_spec 1 200 checkRow c10 n (by omega) (by omega)

end OMA.Proof_oeis_a274274_R1_H1

theorem OMA.solution : OMA.R_oeis_a274274_R1.H1 := by
  intro n hn
  have hrow := OMA.Proof_oeis_a274274_R1_H1.checkAll n hn
  unfold OMA.Proof_oeis_a274274_R1_H1.checkRow at hrow
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases h1 with h1 | ⟨hle, h1⟩
    · exact Or.inl (OMA.Proof_oeis_a274274_R1_H1.pos_of_hasA h1)
    · exact Or.inr ⟨hle, OMA.Proof_oeis_a274274_R1_H1.pos_of_hasA h1⟩
  · rcases h2 with h2 | ⟨hle, h2⟩
    · exact Or.inl (OMA.Proof_oeis_a274274_R1_H1.pos_of_hasA h2)
    · exact Or.inr ⟨hle, OMA.Proof_oeis_a274274_R1_H1.pos_of_hasA h2⟩
  · intro k m heq _ _ _ _
    rcases h3 with h3 | hmod
    · exact OMA.Proof_oeis_a274274_R1_H1.pos_of_hasA h3
    · have hop := OMA.Proof_oeis_a274274_R1_H1.oddPart_pow2_mul k m (by omega)
      rw [← heq] at hop
      omega
  · rcases h4 with h4 | ⟨hle, h4⟩
    · exact Or.inl (OMA.Proof_oeis_a274274_R1_H1.rep_of_hasRep h4)
    · exact Or.inr ⟨hle, OMA.Proof_oeis_a274274_R1_H1.rep_of_hasRep h4⟩
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases h5 d hd with h5 | ⟨hle, h5⟩
    · exact Or.inl (OMA.Proof_oeis_a274274_R1_H1.rep_of_hasRep h5)
    · exact Or.inr ⟨hle, OMA.Proof_oeis_a274274_R1_H1.rep_of_hasRep h5⟩
