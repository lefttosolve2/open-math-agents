import OMAReductions.R_mo_263236_R1
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Bounds

/-!
Multiplication by n! turns the rational symmetric sum into an unsigned Stirling number.
In the upper half, the complementary subset has size d = n-k, so the numerator is at
most choose(n,d) n^d. The resulting size and divisibility tests give an explicit cutoff
for every upper diagonal, not just for k=n or k=n-1.
-/

namespace OMA.R_mo_263236_R1_H2_R1

open Finset OMA.S_mo_263236

def H1 : Prop :=
  {p : ℕ × ℕ | 2 ≤ p.2 ∧ 2 * p.2 ≤ p.1 ∧
    2 ^ (p.1.factorial.factorization 2) ∣ (p.1 + 1).stirlingFirst (p.2 + 1)}.Finite

def H2 : Prop :=
  {d : ℕ | 2 ≤ d ∧ ∃ n : ℕ, 2 * d < n ∧ n ≤ max 63 ((4 * d + 1) ^ 2) ∧
    n.factorial.factorization 2 ≤ 2 * d * (Nat.log 2 n + 1) ∧
    2 ^ (n.factorial.factorization 2) ≤ n.choose d * n ^ d ∧
    2 ^ (n.factorial.factorization 2) ∣ (n + 1).stirlingFirst (n - d + 1)}.Finite

section Assembly

private theorem harmonic_succ (n k : ℕ) :
    H (n + 1) (k + 1) = H n (k + 1) + (1 / ((n + 1 : ℕ) : ℚ)) * H n k := by
  classical
  let entries := Icc 1 n
  have new : n + 1 ∉ entries := by simp [entries]
  have expand : Icc 1 (n + 1) = insert (n + 1) entries := by
    ext i
    simp only [entries, mem_Icc, mem_insert]
    omega
  have avoid {s : Finset ℕ} {j : ℕ} (hs : s ∈ entries.powersetCard j) : n + 1 ∉ s :=
    fun h => new ((mem_powersetCard.mp hs).1 h)
  have apart : Disjoint (entries.powersetCard (k + 1)) ((entries.powersetCard k).image (insert (n+1))) := by
    apply disjoint_left.mpr
    intro s hs im
    obtain ⟨t, _, rfl⟩ := mem_image.mp im
    exact avoid hs (mem_insert_self ..)
  have inj : ∀ ⦃s : Finset ℕ⦄, s ∈ entries.powersetCard k → ∀ ⦃t : Finset ℕ⦄,
      t ∈ entries.powersetCard k → insert (n+1) s = insert (n+1) t → s = t := by
    intro s hs t ht eqn
    simpa only [erase_insert (avoid hs), erase_insert (avoid ht)] using congrArg (fun u : Finset ℕ => u.erase (n+1)) eqn
  unfold H
  rw [expand, powersetCard_succ_insert new, sum_union apart, sum_image inj, mul_sum]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro s hs
  rw [prod_insert (avoid hs)]

theorem cleared (n k : ℕ) : (n.factorial : ℚ) * H n k = ((n+1).stirlingFirst (k+1) : ℚ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [H, Nat.stirlingFirst_one_right]
    | succ k =>
      have empty : (∅ : Finset ℕ).powersetCard (k+1) = ∅ := powersetCard_eq_empty.mpr (by simp)
      simp [H, empty, Nat.stirlingFirst_eq_zero_of_lt (show 1 < k+1+1 by omega)]
  | succ n ih =>
    cases k with
    | zero => simp [H, Nat.stirlingFirst_one_right]
    | succ k =>
      rw [harmonic_succ, Nat.factorial_succ, Nat.stirlingFirst_succ_succ]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      rw [← ih (k+1), ← ih k]
      have nonzero : (n : ℚ) + 1 ≠ 0 := by positivity
      field_simp [nonzero]

private theorem coefficient_pos {n k : ℕ} (hk : k ≤ n) : 0 < (n+1).stirlingFirst (k+1) := by
  have card : (Icc 1 n).card = n := by simp
  have positive : 0 < H n k := by
    unfold H
    apply sum_pos _ (powersetCard_nonempty.mpr (by simpa only [card] using hk))
    intro s hs
    apply prod_pos
    intro i hi
    have at_least := (mem_Icc.mp ((mem_powersetCard.mp hs).1 hi)).1
    exact one_div_pos.mpr (by exact_mod_cast (show 0 < i by omega))
  have h : 0 < ((n+1).stirlingFirst (k+1) : ℚ) := by
    rw [← cleared]
    exact mul_pos (by exact_mod_cast n.factorial_pos) positive
  exact_mod_cast h

theorem integer_test {n k : ℕ} (hk : k ≤ n) :
    0 ≤ padicValRat 2 (H n k) ↔ 2 ^ (n.factorial.factorization 2) ∣ (n+1).stirlingFirst (k+1) := by
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hc := (coefficient_pos hk).ne'
  have hc' : (((n+1).stirlingFirst (k+1)) : ℚ) ≠ 0 := by exact_mod_cast hc
  have divide : H n k = ((n+1).stirlingFirst (k+1) : ℚ) / n.factorial :=
    (eq_div_iff hn).mpr (by simpa only [mul_comm] using cleared n k)
  rw [divide, padicValRat.div hc' hn, padicValRat.of_nat, padicValRat.of_nat,
    Nat.prime_two.pow_dvd_iff_le_factorization hc,
    Nat.factorization_def _ Nat.prime_two, Nat.factorization_def _ Nat.prime_two]
  omega

theorem complement_bound {n k : ℕ} (hk : k ≤ n) :
    (n+1).stirlingFirst (k+1) ≤ n.choose (n-k) * n^(n-k) := by
  classical
  let entries := Icc 1 n
  have card : entries.card = n := by simp [entries]
  have total : (∏ i ∈ entries, i) = n.factorial := by
    simpa only [entries, Finset.Ico_add_one_right_eq_Icc] using prod_Ico_id_eq_factorial n
  have totalQ : (∏ i ∈ entries, (i : ℚ)) = (n.factorial : ℚ) := by
    simpa only [Nat.cast_prod] using congrArg (Nat.cast : ℕ → ℚ) total
  have numerator : (n+1).stirlingFirst (k+1) = ∑ s ∈ entries.powersetCard k, ∏ i ∈ entries \ s, i := by
    have rational : ((n+1).stirlingFirst (k+1) : ℚ) = ∑ s ∈ entries.powersetCard k, ∏ i ∈ entries \ s, (i : ℚ) := by
      rw [← cleared, H, mul_sum]
      apply sum_congr rfl
      intro s hs
      have sub := (mem_powersetCard.mp hs).1
      have nz : ∏ i ∈ s, (i : ℚ) ≠ 0 := prod_ne_zero_iff.mpr fun i hi => by
        have pos := (mem_Icc.mp (sub hi)).1
        exact_mod_cast (show i ≠ 0 by omega)
      rw [← totalQ, ← prod_sdiff (f := fun i : ℕ => (i : ℚ)) sub]
      simp only [one_div, prod_inv_distrib]
      field_simp [nz]
      rfl
    apply (Nat.cast_inj (R := ℚ)).mp
    simpa only [Nat.cast_sum, Nat.cast_prod] using rational
  rw [numerator, Nat.choose_symm hk]
  calc
    _ ≤ ∑ _s ∈ entries.powersetCard k, n ^ (n-k) := by
      apply sum_le_sum
      intro s hs
      obtain ⟨sub, equal⟩ := mem_powersetCard.mp hs
      calc
        _ ≤ ∏ _i ∈ entries \ s, n := prod_le_prod' (fun i hi => (mem_Icc.mp (mem_sdiff.mp hi).1).2)
        _ = _ := by rw [prod_const, card_sdiff_of_subset sub, card, equal]
    _ = _ := by simp [card]

private theorem factorial_floor (n : ℕ) : n / 2 ≤ n.factorial.factorization 2 := by
  rw [Nat.factorization_factorial Nat.prime_two (b := Nat.log 2 n + 2) (by omega)]
  have mem : 1 ∈ Ico 1 (Nat.log 2 n + 2) := by simp only [mem_Ico]; omega
  simpa only [pow_one] using single_le_sum (f := fun i : ℕ => n / 2 ^ i) (fun _ _ => Nat.zero_le _) mem

private theorem bit_square (s : ℕ) (hs : 6 ≤ s) : (s + 1) ^ 2 ≤ 2 ^ s := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hs
  clear hs
  induction extra with
  | zero => decide
  | succ extra ih =>
    calc
      (6 + (extra + 1) + 1) ^ 2 ≤ (6 + (extra + 1) + 1) ^ 2 + (extra^2 + 12*extra + 34) := Nat.le_add_right ..
      _ = (6 + extra + 1) ^ 2 * 2 := by ring
      _ ≤ 2 ^ (6 + extra) * 2 := Nat.mul_le_mul_right _ ih
      _ = 2 ^ (6 + (extra + 1)) := by rw [← pow_succ]; congr 1

theorem diagonal_cutoff {n k : ℕ} (hk : k ≤ n) (valuation : 0 ≤ padicValRat 2 (H n k)) :
    let d := n-k
    2 ^ (n.factorial.factorization 2) ≤ n.choose d * n^d ∧
    n.factorial.factorization 2 ≤ 2 * d * (Nat.log 2 n + 1) ∧ n ≤ max 63 ((4*d+1)^2) := by
  let d := n-k
  have first : 2 ^ (n.factorial.factorization 2) ≤ n.choose d * n^d :=
    (Nat.le_of_dvd (coefficient_pos hk) ((integer_test hk).mp valuation)).trans (complement_bound hk)
  let bits := Nat.log 2 n + 1
  have upper : n ≤ 2^bits := (Nat.lt_pow_succ_log_self (by decide) n).le
  have compare : 2 ^ (n.factorial.factorization 2) ≤ 2 ^ (2*d*bits) := calc
    _ ≤ n.choose d * n^d := first
    _ ≤ n^d * n^d := Nat.mul_le_mul_right _ (Nat.choose_le_pow n d)
    _ = n^(2*d) := by rw [two_mul, pow_add]
    _ ≤ (2^bits)^(2*d) := Nat.pow_le_pow_left upper _
    _ = 2^(2*d*bits) := by rw [← pow_mul, Nat.mul_comm bits (2*d)]
  have second : n.factorial.factorization 2 ≤ 2*d*bits := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp compare
  refine ⟨first, second, ?_⟩
  by_cases small : n ≤ 63
  · exact small.trans (le_max_left ..)
  · have level : 6 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 6 ≤ n)
    have squared : bits^2 ≤ n := (bit_square _ level).trans (Nat.pow_log_le_self 2 (by omega))
    have half := (factorial_floor n).trans second
    have linear : n ≤ (4*d)*bits+1 := calc
      n ≤ 2*(n/2)+1 := by omega
      _ ≤ 2*(2*d*bits)+1 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 half) 1
      _ = _ := by ring
    have short : bits ≤ 4*d+1 := by
      by_contra! long
      have prod := Nat.mul_le_mul_right bits (show 4*d+2 ≤ bits by omega)
      nlinarith only [prod, squared, linear, long, Nat.zero_le d]
    have final_bound : n ≤ (4*d+1)^2 := calc
      n ≤ (4*d)*bits+1 := linear
      _ ≤ (4*d)*(4*d+1)+1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ short) 1
      _ ≤ (4*d+1)^2 := by nlinarith [Nat.zero_le d]
    exact final_bound.trans (le_max_right ..)

theorem main : H1 → H2 → OMA.R_mo_263236_R1.H2 := by
  intro lower upper
  unfold H1 at lower
  unfold H2 at upper
  unfold OMA.R_mo_263236_R1.H2
  let fiber (d : ℕ) := (fun n : ℕ => (n, n-d)) '' Set.Iic (max 63 ((4*d+1)^2))
  have fibers (d : ℕ) : (fiber d).Finite := (Set.finite_Iic _).image _
  apply (lower.union (upper.biUnion fun d _ => fibers d)).subset
  rintro ⟨n, k⟩ ⟨hk, hn, valuation⟩
  change 2 ≤ k at hk
  change k + 2 ≤ n at hn
  change 0 ≤ padicValRat 2 (H n k) at valuation
  have hk' : k ≤ n := by omega
  have divides := (integer_test hk').mp valuation
  by_cases left : 2*k ≤ n
  · exact Or.inl ⟨hk, left, divides⟩
  · obtain ⟨size, logarithmic, quadratic⟩ := diagonal_cutoff hk' valuation
    have undo : n - (n-k) = k := by omega
    apply Or.inr
    apply Set.mem_iUnion₂.mpr
    refine ⟨n-k, ?_, n, quadratic, ?_⟩
    · refine ⟨by omega, n, by omega, quadratic, logarithmic, size, ?_⟩
      simpa only [undo] using divides
    · simp [undo]

end Assembly

end OMA.R_mo_263236_R1_H2_R1
