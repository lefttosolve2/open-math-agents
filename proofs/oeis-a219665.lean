import OMAStatements.S_oeis_a219665
import Mathlib

namespace OMA.P_oeis_a219665

open scoped BigOperators
open OMA.S_oeis_a219665

private theorem qg (x i : ℕ) :
    digit x i + (i + 1) * (x / (i + 1).factorial) = x / i.factorial := by
  rw [digit, Nat.factorial_succ, mul_comm (i + 1) i.factorial, ← Nat.div_div_eq_div_mul]
  exact Nat.mod_add_div _ _

private theorem q8 (x k : ℕ) :
    (∑ i ∈ Finset.range k, digit x i * i.factorial) + (x / k.factorial) * k.factorial = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_assoc]
    calc
      _ = (∑ i ∈ Finset.range k, digit x i * i.factorial) +
          (digit x k + (k + 1) * (x / (k + 1).factorial)) * k.factorial := by
        rw [Nat.factorial_succ]
        ring
      _ = x := by rw [qg, ih]

private theorem q5 (x : ℕ) :
    (∑ i ∈ Finset.range (x + 1), digit x i * i.factorial) = x := by
  have hx : x < (x + 1).factorial :=
    (Nat.lt_succ_self x).trans_le (Nat.self_le_factorial (x + 1))
  simpa [Nat.div_eq_of_lt hx] using q8 x (x + 1)

private theorem q4 {x i : ℕ} (h : x < i.factorial) : digit x i = 0 := by
  simp [digit, Nat.div_eq_of_lt h]

private theorem qp {x i : ℕ} (h : digit x i ≠ 0) : i ≤ x := by
  by_contra! hix
  exact h (q4 (hix.trans_le (Nat.self_le_factorial i)))

private theorem qd {x n : ℕ} (hx : n.factorial ≤ x) :
    ∃ i : ℕ, n ≤ i ∧ i ≤ x ∧ digit x i ≠ 0 := by
  by_contra! h
  have hn : n ≤ x := (Nat.self_le_factorial n).trans hx
  have hsum : (∑ i ∈ Finset.range n, digit x i * i.factorial) = x := by
    calc
      _ = ∑ i ∈ Finset.range (x + 1), digit x i * i.factorial := by
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro i hi hin
        rw [h i (by simpa using hin) (by simpa using hi), zero_mul]
      _ = x := q5 x
  have hd := Nat.div_pos hx (Nat.factorial_pos n)
  have hp := Nat.mul_pos hd (Nat.factorial_pos n)
  have he := q8 x n
  omega

private theorem q9 {x n : ℕ} (hx : x < n.factorial) :
    parent x = ∑ i ∈ Finset.range n, digit x i * (i.factorial - 1) := by
  let m := max (x + 1) n
  unfold parent
  calc
    _ = ∑ i ∈ Finset.range m, digit x i * (i.factorial - 1) := by
      apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
      intro i _ hi
      have hxi : x < i := by simpa using hi
      rw [q4 (hxi.trans_le (Nat.self_le_factorial i)), zero_mul]
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
      intro i _ hi
      have hni : n ≤ i := by simpa using hi
      rw [q4 (hx.trans_le (Nat.factorial_le hni)), zero_mul]

private theorem qe : parent 0 = 0 := by decide

private theorem qj {x : ℕ} (hx : 0 < x) : parent x < x := by
  have h1 : 1 ≤ x := by omega
  obtain ⟨i, -, hix, hi⟩ := qd (n := 0) (by simpa using h1)
  calc
    parent x < ∑ j ∈ Finset.range (x + 1), digit x j * j.factorial := by
      unfold parent
      apply Finset.sum_lt_sum
      · intro j _
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      · refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
        exact Nat.mul_lt_mul_of_pos_left (by have := Nat.factorial_pos i; omega)
          (Nat.pos_of_ne_zero hi)
    _ = x := q5 x

private theorem q6 (x i : ℕ) (hi : i ≤ x) :
    digit x i * (i.factorial - 1) ≤ parent x := by
  unfold parent
  have hi' : i < x + 1 := by omega
  exact Finset.single_le_sum (f := fun j => digit x j * (j.factorial - 1))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi')

private theorem qa : Nat.factorial 3 = 6 := by decide

private theorem q3 {n : ℕ} (hn : 2 < n) : 6 ≤ n.factorial := by
  rw [← qa]
  exact Nat.factorial_le (by omega)

private theorem qf {x : ℕ} (hx : 6 ≤ x) : 5 ≤ parent x := by
  obtain ⟨i, hi, hix, hd⟩ := qd (n := 3) (by simpa only [qa] using hx)
  have hf := q3 (n := i) (by omega)
  exact (show 5 ≤ i.factorial - 1 by omega).trans
    ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hd)).trans (q6 x i hix))

private theorem q7 {x i n : ℕ} (hi : i < n) :
    digit (n.factorial + x) i = digit x i := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial (show i + 1 ≤ n by omega)
  rw [digit, digit, hc, Nat.factorial_succ]
  rw [show (i + 1) * i.factorial * c + x = x + i.factorial * ((i + 1) * c) by ring]
  rw [Nat.add_mul_div_left _ _ (Nat.factorial_pos i), Nat.add_mul_mod_self_left]

private theorem qk {x n : ℕ} (hx : x < (n + 1).factorial) :
    digit x n = x / n.factorial := by
  apply Nat.mod_eq_of_lt
  apply (Nat.div_lt_iff_lt_mul (Nat.factorial_pos n)).mpr
  simpa only [Nat.factorial_succ, mul_comm] using hx

private theorem q0 {n x : ℕ} (hn : 2 < n) (hx : x < n.factorial) :
    parent (n.factorial + x) = n.factorial - 1 + parent x := by
  have hbelow : n.factorial + x < (n + 1).factorial := by
    rw [Nat.factorial_succ]
    have hmul := Nat.mul_le_mul_right n.factorial (show 2 ≤ n + 1 by omega)
    omega
  have htop : digit (n.factorial + x) n = 1 := by
    rw [qk hbelow]
    calc
      (n.factorial + x) / n.factorial = (x + n.factorial * 1) / n.factorial := by
        rw [mul_one, add_comm]
      _ = 1 := by rw [Nat.add_mul_div_left _ _ (Nat.factorial_pos n), Nat.div_eq_of_lt hx, zero_add]
  rw [q9 hbelow, Finset.sum_range_succ, htop, one_mul, q9 hx, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [q7 (Finset.mem_range.mp hi)]

private theorem qb {n x : ℕ} (hn : 2 < n) (hx : 2 * n.factorial ≤ x) :
    2 * (n.factorial - 1) ≤ parent x := by
  by_cases htop : x < (n + 1).factorial
  · have hq : 2 ≤ x / n.factorial :=
      (Nat.le_div_iff_mul_le (Nat.factorial_pos n)).mpr hx
    have hnx : n ≤ x := (Nat.self_le_factorial n).trans (by omega)
    calc
      2 * (n.factorial - 1) ≤ (x / n.factorial) * (n.factorial - 1) :=
        Nat.mul_le_mul_right _ hq
      _ ≤ parent x := by rw [← qk htop]; exact q6 x n hnx
  · obtain ⟨i, hi, hix, hd⟩ := qd (not_lt.mp htop)
    have hfac := Nat.factorial_le hi
    have hmul := Nat.mul_le_mul_right n.factorial (show 2 ≤ n + 1 by omega)
    rw [Nat.factorial_succ] at hfac
    have hle : 2 * (n.factorial - 1) ≤ i.factorial - 1 := by omega
    exact hle.trans
      ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hd)).trans (q6 x i hix))

private theorem qm : parent 4 = 2 := by decide
private theorem qn : parent 5 = 2 := by decide
private theorem qo : parent 1 = 0 := by decide

private theorem q2 (n : ℕ) (hn : 2 < n) (x : ℕ)
    (hx : n.factorial + 4 ≤ x) : ∃ k : ℕ, (parent^[k]) x = n.factorial + 1 := by
  have hN := q3 hn
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hsmall : x < n.factorial + 6
    · have hx' : x = n.factorial + 4 ∨ x = n.factorial + 5 := by omega
      rcases hx' with h | h
      · refine ⟨1, ?_⟩
        rw [Function.iterate_one, h, q0 hn (by omega), qm]
        omega
      · refine ⟨1, ?_⟩
        rw [Function.iterate_one, h, q0 hn (by omega), qn]
        omega
    · have hp : n.factorial + 4 ≤ parent x := by
        by_cases hd : x < 2 * n.factorial
        · have hsub : x - n.factorial < n.factorial := by omega
          have he : x = n.factorial + (x - n.factorial) := by omega
          have hf := qf (x := x - n.factorial) (by omega)
          calc
            n.factorial + 4 ≤ n.factorial - 1 + parent (x - n.factorial) := by omega
            _ = parent (n.factorial + (x - n.factorial)) := (q0 hn hsub).symm
            _ = parent x := congrArg parent he.symm
        · have hlarge := qb hn (not_lt.mp hd)
          omega
      obtain ⟨k, hk⟩ := ih (parent x) (qj (by omega)) hp
      exact ⟨k + 1, (Function.iterate_succ_apply parent k x).trans hk⟩

private theorem ql (x : ℕ) : ∃ k : ℕ, (parent^[k]) x = 0 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · exact ⟨0, by simpa using hx⟩
    · obtain ⟨k, hk⟩ := ih (parent x) (qj (Nat.pos_of_ne_zero hx))
      exact ⟨k + 1, (Function.iterate_succ_apply parent k x).trans hk⟩

private theorem qi (x : ℕ) : (parent^[depth x]) x = 0 := by
  obtain ⟨k, hk⟩ := ql x
  have hne : {j : ℕ | (parent^[j]) x = 0}.Nonempty := ⟨k, hk⟩
  exact Nat.sInf_mem hne

private theorem qh : depth 0 = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (show (parent^[0]) 0 = 0 from rfl))

private theorem q1 {x : ℕ} (hx : 0 < x) :
    depth x = depth (parent x) + 1 := by
  have hu : depth x ≤ depth (parent x) + 1 := by
    exact Nat.sInf_le ((Function.iterate_succ_apply parent (depth (parent x)) x).trans
      (qi (parent x)))
  have hhit := qi x
  cases he : depth x with
  | zero =>
    rw [he, Function.iterate_zero_apply] at hhit
    omega
  | succ k =>
    rw [he, Function.iterate_succ_apply] at hhit
    have hl : depth (parent x) ≤ k := Nat.sInf_le hhit
    omega

private theorem qc (x k : ℕ) : depth ((parent^[k]) x) = depth x - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let y := (parent^[k]) x
    change depth (parent y) = depth x - (k + 1)
    have hy : depth y = depth x - k := ih
    by_cases hz : y = 0
    · rw [hz, qe, qh]
      rw [hz, qh] at hy
      omega
    · have h := q1 (Nat.pos_of_ne_zero hz)
      omega

private theorem trunk_at_factorial (n : ℕ) (hn : 2 < n) :
    trunk (depth n.factorial) = n.factorial + 1 := by
  have hN := q3 hn
  have hfirst : parent n.factorial = n.factorial - 1 := by
    simpa only [add_zero, qe] using
      q0 (n := n) (x := 0) hn (Nat.factorial_pos n)
  have hsecond : parent (n.factorial + 1) = n.factorial - 1 := by
    simpa only [add_zero, qo] using
      q0 (n := n) (x := 1) hn (by omega)
  have hdepth : depth (n.factorial + 1) = depth n.factorial := by
    rw [q1 (show 0 < n.factorial + 1 by omega),
      q1 (Nat.factorial_pos n), hfirst, hsecond]
  have hpos : 0 < depth n.factorial := by
    rw [q1 (Nat.factorial_pos n)]
    omega
  have hon : OnTrunk (n.factorial + 1) := by
    intro M
    let x := max M (n.factorial + 4)
    exact ⟨x, le_max_left _ _, q2 n hn x (le_max_right _ _)⟩
  have hs : {z : ℕ | OnTrunk z ∧ depth z = depth n.factorial} = {n.factorial + 1} := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz', hd⟩ := (show OnTrunk z ∧ depth z = depth n.factorial from hz)
      obtain ⟨x, hx, k, hk⟩ := hz' (n.factorial + 4)
      obtain ⟨j, hj⟩ := q2 n hn x hx
      have hkdepth := qc x k
      have hjdepth := qc x j
      rw [hk, hd] at hkdepth
      rw [hj, hdepth] at hjdepth
      have he : k = j := by omega
      rw [he, hj] at hk
      exact Set.mem_singleton_iff.mpr hk.symm
    · intro hz
      rw [Set.mem_singleton_iff.mp hz]
      exact ⟨hon, hdepth⟩
  rw [trunk, hs, csInf_singleton]

end OMA.P_oeis_a219665

theorem OMA.solution : type_of% @OMA.S_oeis_a219665.main := by
  exact OMA.P_oeis_a219665.trunk_at_factorial
