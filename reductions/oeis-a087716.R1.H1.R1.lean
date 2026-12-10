import OMAReductions.R_oeis_a087716_R1

-- Reduction oeis-a087716.R1.H1.R1 of step oeis-a087716.R1.H1
-- Credit: @para1lel
-- The two remaining certificates evaluate the plus and minus families separately.

namespace OMA.R_oeis_a087716_R1_H1_R1

open OMA.S_oeis_a087716

private def residue (n : ℕ) (e : ℕ) : ℕ :=
  if e = 0 then 1 % n else
    let r := residue n (e / 2)
    (r * r * (if e % 2 = 0 then 1 else 2)) % n
termination_by e
decreasing_by omega

private theorem residue_eq (n e : ℕ) : residue n e = 2 ^ e % n := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [residue]
    split
    · rename_i h
      subst e
      rfl
    · rename_i he
      rw [ih (e / 2) (by omega)]
      have hb : (if e % 2 = 0 then 1 else 2 : ℕ) = 2 ^ (e % 2) := by
        have hr : e % 2 = 0 ∨ e % 2 = 1 := by omega
        rcases hr with hz | ho
        · simp [hz]
        · simp [ho]
      rw [hb]
      let a := (2 : ℕ) ^ (e / 2)
      change (a % n * (a % n) * 2 ^ (e % 2)) % n = 2 ^ e % n
      rw [← Nat.mod_mul_mod (a % n * (a % n)), ← Nat.mul_mod, Nat.mod_mul_mod]
      dsimp [a]
      rw [← Nat.pow_add, ← Nat.pow_add, show e / 2 + e / 2 + e % 2 = e by omega]

private def listed (n : ℕ) : Bool := [341, 1387, 2047, 4681, 13747].contains n

local instance (n : ℕ) : Decidable n.Prime := Nat.decidablePrime' n

private def passes (n : ℕ) : Bool :=
  decide (n ≤ 1) || (residue n (n - 1) != 1) || listed n || decide n.Prime

private theorem listed_of_passes {n : ℕ} (h : IsPsp2 n) (hc : passes n = true) :
    n ∈ ({341, 1387, 2047, 4681, 13747} : Set ℕ) := by
  have hc' : residue n (n - 1) = 1 := by
    rw [residue_eq, h.2.2, Nat.mod_eq_of_lt h.1]
  simpa [passes, not_le.mpr h.1, hc', h.2.1, listed, List.contains_iff_mem] using hc

/-- Check all admissible pairs of coefficient and prime for one primorial. -/
private def checkRow (signed : ℕ → ℕ → ℕ) (p bound prim : ℕ) : Bool :=
  (List.range (bound ^ 2)).all fun q =>
    if p < q ∧ q.Prime then
      (List.range bound).all fun j => j == 0 || passes (signed (j * prim) q)
    else true

private theorem checkRow_spec {signed : ℕ → ℕ → ℕ} {p bound prim : ℕ}
    (h : checkRow signed p bound prim = true) {j q : ℕ}
    (hj : 0 < j) (hjb : j < bound) (hq : q.Prime) (hqp : p < q) (hqb : q < bound ^ 2) :
    passes (signed (j * prim) q) = true := by
  unfold checkRow at h
  have hq' := List.all_eq_true.mp h q (List.mem_range.mpr hqb)
  rw [if_pos (show p < q ∧ q.Prime from ⟨hqp, hq⟩)] at hq'
  have hj' := List.all_eq_true.mp hq' j (List.mem_range.mpr hjb)
  simpa [Nat.ne_of_gt hj] using hj'

private def smallPrime (i : ℕ) : ℕ := [2, 3, 5, 7, 11, 13, 17][i]?.getD 0

private theorem nth_eq_smallPrime (i : ℕ) (hi : i < 7) :
    Nat.nth Nat.Prime i = smallPrime i := by
  have hc : Nat.count Nat.Prime (smallPrime i) = i := by interval_cases i <;> decide +kernel
  have hp : (smallPrime i).Prime := by interval_cases i <;> decide +kernel
  simpa only [hc] using Nat.nth_count hp

private noncomputable def prim (i : ℕ) : ℕ := primorial (Nat.nth Nat.Prime i)

private def Row (signed : ℕ → ℕ → ℕ) (i : ℕ) : Prop :=
  checkRow signed (Nat.nth Nat.Prime i) (Nat.nth Nat.Prime (i + 1)) (prim i) = true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem smallRows (i : ℕ) (hi : i < 6) : Row (· + ·) i ∧ Row (· - ·) i := by
  unfold Row prim
  rw [nth_eq_smallPrime i (by omega), nth_eq_smallPrime (i + 1) (by omega)]
  interval_cases i <;> decide +kernel

/-- The addition certificates from zero-based prime index 6 through 149. -/
def H1 : Prop := ∀ i : ℕ, 6 ≤ i → i < 150 →
  checkRow (· + ·) (Nat.nth Nat.Prime i) (Nat.nth Nat.Prime (i + 1)) (primorial (Nat.nth Nat.Prime i)) = true

/-- The subtraction certificates from zero-based prime index 6 through 149. -/
def H2 : Prop := ∀ i : ℕ, 6 ≤ i → i < 150 →
  checkRow (· - ·) (Nat.nth Nat.Prime i) (Nat.nth Nat.Prime (i + 1)) (primorial (Nat.nth Nat.Prime i)) = true

theorem main : H1 → H2 → OMA.R_oeis_a087716_R1.H1 := by
  intro plus minus n i j q hi hin hn hs
  rcases hin with ⟨hp, hq, hqb, hj, hjb⟩
  have rows : Row (· + ·) i ∧ Row (· - ·) i := by
    by_cases h : i < 6
    · exact smallRows i h
    · exact ⟨plus i (by omega) hi, minus i (by omega) hi⟩
  rcases hs with hs | hs
  · have he : n = j * prim i + q := by
      have hh : (n : ℤ) = (↑(j * prim i + q) : ℤ) := by push_cast; exact hs
      exact_mod_cast hh
    exact listed_of_passes hn (he ▸ checkRow_spec rows.1 hj hjb hp hq hqb)
  · have he : n = j * prim i - q := by
      apply Nat.eq_sub_of_add_eq
      have hh : (↑(n + q) : ℤ) = (↑(j * prim i) : ℤ) := by
        push_cast
        change (n : ℤ) = (j : ℤ) * ↑(prim i) - q at hs
        omega
      exact_mod_cast hh
    exact listed_of_passes hn (he ▸ checkRow_spec rows.2 hj hjb hp hq hqb)

end OMA.R_oeis_a087716_R1_H1_R1
