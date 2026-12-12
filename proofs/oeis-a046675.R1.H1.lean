import OMAReductions.R_oeis_a046675_R1
import Mathlib

-- Step oeis-a046675.R1.H1: hypothesis H1 of reduction oeis-a046675.R1
-- Credit: @ehsanmok

namespace A046675H1
open Polynomial

def plist : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

theorem prime_iff_mem : ∀ m, m < 101 → (Nat.Prime m ↔ m ∈ plist) := by
  intro m hm
  interval_cases m <;> simp [plist] <;> norm_num

def step (c : List ℤ) (p : ℕ) : List ℤ :=
  (List.range 101).map (fun k => c.getD k 0 - if p ≤ k then c.getD (k - p) 0 else 0)

def dp : ℕ → List ℤ
  | 0 => (List.range 101).map (fun k => if k = 0 then 1 else 0)
  | m + 1 => if m ∈ plist then step (dp m) m else dp m

noncomputable def Q (m : ℕ) : ℤ[X] :=
  ∏ p ∈ (Finset.range m).filter Nat.Prime, (1 - X ^ p : ℤ[X])

theorem getD_map_range (f : ℕ → ℤ) (k : ℕ) (hk : k < 101) :
    ((List.range 101).map f).getD k 0 = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem coeff_high (P : ℤ[X]) (n : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, n < p) :
    (P * ∏ p ∈ T, (1 - X ^ p : ℤ[X])).coeff n = P.coeff n := by
  induction T using Finset.induction_on generalizing P with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, ← mul_assoc,
      ih _ (fun p hp => hT p (Finset.mem_insert_of_mem hp))]
    have hxn : ¬ x ≤ n := by have := hT x (Finset.mem_insert_self x s); omega
    rw [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', if_neg hxn, sub_zero]

theorem Q_succ (m : ℕ) :
    Q (m + 1) = if Nat.Prime m then (1 - X ^ m : ℤ[X]) * Q m else Q m := by
  unfold Q
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.prod_insert]
    simp
  · rfl

theorem Q_dp (m : ℕ) (hm : m ≤ 101) : ∀ k, k < 101 → (Q m).coeff k = (dp m).getD k 0 := by
  induction m with
  | zero =>
    intro k hk
    simp only [Q, dp, getD_map_range _ k hk]
    simp [coeff_one]
  | succ m ih =>
    intro k hk
    have ih' := ih (by omega)
    rw [Q_succ, dp]
    have hpm := prime_iff_mem m (by omega)
    by_cases h : Nat.Prime m
    · rw [if_pos h, if_pos (hpm.mp h), step, getD_map_range _ k hk, sub_mul, one_mul,
        coeff_sub, coeff_X_pow_mul', ih' k hk]
      split_ifs with hmk
      · rw [ih' (k - m) (by omega)]
      · rfl
    · rw [if_neg h, if_neg (fun h' => h (hpm.mpr h')), ih' k hk]

theorem a_eq (n : ℕ) (hn : n ≤ 100) : OMA.S_oeis_a046675.a n = (Q 101).coeff n := by
  have hsplit : (Finset.range 101).filter Nat.Prime =
      (Finset.range (n + 1)).filter Nat.Prime ∪ (Finset.Ico (n + 1) 101).filter Nat.Prime := by
    rw [← Finset.filter_union]
    congr 1
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint ((Finset.range (n + 1)).filter Nat.Prime)
      ((Finset.Ico (n + 1) 101).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hx hy
    omega
  unfold OMA.S_oeis_a046675.a Q
  rw [hsplit, Finset.prod_union hdisj, coeff_high]
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Ico] at hp
  omega

def table : List ℤ :=
  [1, 0, -1, -1, 0, 0, 0, 0, 1, 1, 0, -1, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, -1, 1, 1, 0, -1, 0,
   -1, 0, -1, 1, 1, 1, -1, 1, -1, -1, -1, 2, 0, 1, -1, 1, 0, 0, -3, 2, 1, 1, -2, 1, -2, 1, -2, 1,
   0, 2, -3, 3, -1, 0, -2, 4, -1, 2, -4, 1, -1, 3, -5, 4, -1, 2, -3, 4, -4, 3, -5, 3, -1, 4, -8,
   6, -1, 2, -7, 6, -4, 8, -6, 3, -4, 6, -10, 8, -4, 5, -6, 10]

theorem dp_eq : dp 101 = table := by decide +kernel

theorem table_ok : ∀ n, 50 ≤ n → n ≤ 100 → 0 ≤ (-1 : ℤ) ^ n * table.getD n 0 := by
  decide +kernel

end A046675H1

theorem OMA.solution : OMA.R_oeis_a046675_R1.H1 := by
  intro n h1 h2
  rw [A046675H1.a_eq n h2, A046675H1.Q_dp 101 le_rfl n (by omega), A046675H1.dp_eq]
  exact A046675H1.table_ok n h1 h2
