import Mathlib

namespace TernaryObstructions
open Finset

private def rows (r p : ℕ) :=
  (Finset.range 21).filter (fun i => r = (125*(2*i+1)^2)%p)

private def threeExtra (n : ℕ) :=
  if n%3=0 then 6 else if n%3=1 then 0 else 13

private def extraWith (t p : ℕ) :=
  (if p=3 then t else 0) + (if p=7 then 5 else 0) +
  (if p=11 then 3 else 0) + (if p=19 then 2 else 0) +
  (if p=23 then 1 else 0) + (if p=31 then 1 else 0)

private abbrev extra (n p : ℕ) := extraWith (threeExtra n) p

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem small :
    ∀ p : Fin 42, p.val.Prime → p.val%4=3 →
      ∀ r : Fin p.val, (rows r.val p.val).card ≤ 1+extra r.val p.val := by
  decide +kernel

private theorem large (p n : ℕ) (pr : p.Prime) (big : 41<p) :
    (rows (n%p) p).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  have increasing {a b : ℕ} (ha : a∈rows (n%p) p) (hb : b∈rows (n%p) p) (lt : a<b) : False := by
    obtain ⟨hA,ea⟩ := Finset.mem_filter.mp ha
    obtain ⟨hB,eb⟩ := Finset.mem_filter.mp hb
    rw [Finset.mem_range] at hA hB
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lt.le
    have id : 125*(2*(a+k)+1)^2 = 500*k*(2*a+k+1) + 125*(2*a+1)^2 := by ring
    have eq : 125*(2*a+1)^2 ≡ 125*(2*(a+k)+1)^2 [MOD p] := ea.symm.trans eb
    have dvd := (Nat.modEq_iff_dvd' (show 125*(2*a+1)^2 ≤ 125*(2*(a+k)+1)^2 by rw [id];omega)).mp eq
    rw [id,Nat.add_sub_cancel] at dvd
    rcases pr.dvd_mul.mp dvd with left | right
    · rcases pr.dvd_mul.mp left with bad | divides
      · have factors : p∣2^2*5^3 := by norm_num; exact bad
        rcases pr.dvd_mul.mp factors with two|five
        · have := Nat.le_of_dvd (by decide : 0<2) (pr.dvd_of_dvd_pow two)
          omega
        · have := Nat.le_of_dvd (by decide : 0<5) (pr.dvd_of_dvd_pow five)
          omega
      · have := Nat.le_of_dvd (show 0<k by omega) divides
        omega
    · have := Nat.le_of_dvd (show 0<2*a+k+1 by omega) right
      omega
  intro a ha b hb
  rcases lt_trichotomy a b with h|h|h
  · exact (increasing ha hb h).elim
  · exact h
  · exact (increasing hb ha h).elim

/-- A prime above the largest tested odd argument can obstruct at most one row. -/
theorem large_prime_one_row (n p : ℕ) (pr : p.Prime) (big : 41<p) :
    ((Finset.range 21).filter (fun i => n%p = 125*(2*i+1)^2%p)).card ≤ 1 :=
  large p n pr big

private theorem cap (n p : ℕ) (pr : p.Prime) (res : p%4=3) :
    (rows (n%p) p).card ≤ 1+extra n p := by
  by_cases big : 41<p
  · exact (large p n pr big).trans (by omega)
  · have check := small ⟨p,by omega⟩ pr res ⟨n%p,Nat.mod_lt n pr.pos⟩
    change (rows (n%p) p).card ≤ 1+extra (n%p) p at check
    by_cases three : p=3
    · subst p
      simpa [extra,extraWith,threeExtra] using check
    · simpa [extra,extraWith,three] using check

private theorem extra_total (P : Finset ℕ) (t : ℕ) :
    (∑ p∈P, extraWith t p) ≤ t +12 := by
  simp only [extraWith,Finset.sum_add_distrib,Finset.sum_ite_eq']
  split_ifs <;> omega

/-- If each of the 21 odd arguments up to 41 has two distinct inert prime
obstructions, then their union has at least seventeen primes. The two possible
improvements depend on the residue of n modulo three. -/
theorem two_cover_lower_bounds (n : ℕ) (P : Finset ℕ)
    (inert : ∀ p∈P, p.Prime ∧ p%4=3)
    (cover : ∀ i < 21, 2 ≤ (P.filter (fun p => n%p = 125*(2*i+1)^2%p)).card) :
    17 ≤ P.card ∧ (n%3=0 → 24 ≤ P.card) ∧ (n%3=1 → 30 ≤ P.card) := by
  have incidence : 42 ≤ ∑ p∈P,(rows (n%p) p).card := by
    calc
      42 = ∑ _i ∈ Finset.range 21, (2:ℕ) := by decide
      _ ≤ ∑ i ∈ Finset.range 21, (P.filter (fun p => n%p = 125*(2*i+1)^2%p)).card :=
        Finset.sum_le_sum (fun i hi => cover i (Finset.mem_range.mp hi))
      _ = ∑ p∈P, (rows (n%p) p).card := by
        simp only [rows,Finset.card_filter]
        rw [Finset.sum_comm]
  have bound := incidence.trans (Finset.sum_le_sum (s:=P) (fun p hp => cap n p (inert p hp).1 (inert p hp).2))
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at bound
  have extras := extra_total P (threeExtra n)
  change 42 ≤ P.card + ∑ p∈P, extraWith (threeExtra n) p at bound
  have total : 42 ≤ P.card + threeExtra n + 12 := by omega
  unfold threeExtra at total
  split_ifs at total <;> omega

private def valuationRows (n p : ℕ) :=
  (Finset.range 21).filter (fun i => n%p = 125*(2*i+1)^2%p ∧
    (p≠3 ∨ n%9 ≠ 125*(2*i+1)^2%9 ∨ n%27 = 125*(2*i+1)^2%27))

private def valuationExtra (n : ℕ) :=
  if n%3=0 then 6 else if n%3=1 then 0 else 11

private theorem three_valuation_table : ∀ r : Fin 27,
    (valuationRows r.val 3).card ≤ (if r.val%3=0 then 7 else if r.val%3=1 then 0 else 12) := by decide +kernel

/-- An odd valuation at three excludes divisibility by nine without
divisibility by twenty-seven. Among the 21 rows at most twelve meet the
resulting congruence condition. -/
theorem prime_three_valuation_rows (n : ℕ) :
    ((Finset.range 21).filter (fun i => n%3 = 125*(2*i+1)^2%3 ∧
      (n%9 ≠ 125*(2*i+1)^2%9 ∨ n%27 = 125*(2*i+1)^2%27))).card ≤
        (if n%3=0 then 7 else if n%3=1 then 0 else 12) := by
  have abstract := three_valuation_table ⟨n%27,by omega⟩
  simpa [valuationRows,Nat.mod_mod_of_dvd n (by decide : 3 ∣ 27),
    Nat.mod_mod_of_dvd n (by decide : 9 ∣ 27)] using abstract

private theorem valuation_cap (n p : ℕ) (pr : p.Prime) (res : p%4=3) :
    (valuationRows n p).card ≤ 1 + extraWith (valuationExtra n) p := by
  by_cases three : p=3
  · subst p
    have lower := prime_three_valuation_rows n
    have eq : valuationRows n 3 = (Finset.range 21).filter (fun i => n%3 = 125*(2*i+1)^2%3 ∧
        (n%9 ≠ 125*(2*i+1)^2%9 ∨ n%27 = 125*(2*i+1)^2%27)) := by simp [valuationRows]
    rw [eq,show extraWith (valuationExtra n) 3=valuationExtra n by simp [extraWith]]
    apply lower.trans
    unfold valuationExtra
    split_ifs <;> omega
  · simpa [valuationRows,rows,extra,extraWith,three] using cap n p pr res

/-- Two obstructions per row with the necessary odd-valuation condition at
three require at least nineteen distinct inert primes. -/
theorem two_cover_valuation_lower_bounds (n : ℕ) (P : Finset ℕ)
    (inert : ∀ p∈P, p.Prime ∧ p%4=3)
    (cover : ∀ i < 21, 2 ≤ (P.filter (fun p => n%p = 125*(2*i+1)^2%p ∧
      (p≠3 ∨ n%9 ≠ 125*(2*i+1)^2%9 ∨ n%27 = 125*(2*i+1)^2%27))).card) :
    19 ≤ P.card ∧ (n%3=0 → 24 ≤ P.card) ∧ (n%3=1 → 30 ≤ P.card) := by
  have incidence : 42 ≤ ∑ p∈P,(valuationRows n p).card := by
    calc
      42 = ∑ _i ∈ Finset.range 21, (2:ℕ) := by decide
      _ ≤ ∑ i ∈ Finset.range 21, (P.filter (fun p => n%p = 125*(2*i+1)^2%p ∧
          (p≠3 ∨ n%9 ≠ 125*(2*i+1)^2%9 ∨ n%27 = 125*(2*i+1)^2%27))).card :=
        Finset.sum_le_sum (fun i hi => cover i (Finset.mem_range.mp hi))
      _ = ∑ p∈P, (valuationRows n p).card := by
        simp only [valuationRows,Finset.card_filter]
        rw [Finset.sum_comm]
  have bound := incidence.trans (Finset.sum_le_sum (s:=P) (fun p hp => valuation_cap n p (inert p hp).1 (inert p hp).2))
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at bound
  have extras := extra_total P (valuationExtra n)
  have total : 42 ≤ P.card + valuationExtra n + 12 := by omega
  unfold valuationExtra at total
  split_ifs at total <;> omega

end TernaryObstructions
