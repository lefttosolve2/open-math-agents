import OMAReductions.R_oeis_a308394_R2
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# A308394, the base-two case

Source: https://oeis.org/A308394
Credit: @seanm27lol with Codex.

Since the Jacobi symbol of 2 modulo q is −1, r must be even. Put
u = 2^(r/2) − 1, so u(u+2) = qh. Whichever factor q divides, the other
factor m divides h. As q^s is 1 modulo m and s is odd, the Jacobi symbol
of q modulo m cannot be −1. But m ≡ ±2 modulo q, and in both cases
quadratic reciprocity gives precisely −1. The odd-prime case remains open.
-/

private lemma even_pow_of_symbol_neg {a m e : ℕ} (ha : jacobiSym a m = -1)
    (he : m ∣ a^e-1) (hpos : 0 < a) : Even e := by
  by_contra hn
  have hodd : Odd e := Nat.not_even_iff_odd.mp hn
  have heq : ((a:ℤ)^e) % m = (1:ℤ) % m := by
    obtain ⟨d,hd⟩ := he
    have hp : 0 < a^e := pow_pos hpos _
    have h : a^e = 1 + m*d := by omega
    have h' : (a:ℤ)^e = 1 + (m:ℤ)*d := by exact_mod_cast h
    rw [h', Int.add_mul_emod_self_left]
  have hc := jacobiSym.mod_left' (b := m) heq
  rw [jacobiSym.pow_left, ha, hodd.neg_one_pow, jacobiSym.one_left] at hc
  norm_num at hc

theorem OMA.solution : OMA.R_oeis_a308394_R2.H1 := by
  intro q r s h hq hq8 hh hr _hs er es
  have hodd : Odd q := Nat.odd_iff.mpr (by omega)
  have two : jacobiSym 2 q = -1 := by
    rw [jacobiSym.mod_right 2 hodd]
    change jacobiSym 2 (q%8) = -1
    rw [hq8]
    norm_num
  have heven : Even r := by
    apply even_pow_of_symbol_neg (a := 2) (m := q) _ _ (by decide)
    · exact_mod_cast two
    · rw [er, Nat.add_sub_cancel]
      exact dvd_mul_right _ _
  have hsodd : Odd s := by
    have h2 : 2 ∣ 2^r := dvd_pow_self _ hr.ne'
    have hh2 : h % 2 = 1 := by
      by_contra hn
      have hd : 2 ∣ h := by omega
      have hd' := dvd_mul_of_dvd_right hd q
      omega
    by_contra hn
    obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp hn
    rw [hk, ← two_mul, pow_mul'] at es
    have he : (q^k)^2 % 4 = 3 := by omega
    rw [Nat.pow_mod] at he
    have hlt := Nat.mod_lt (q^k) (by decide : 0 < 4)
    interval_cases t : q^k % 4 <;> norm_num [t] at he
  have exclude (m : ℕ) (hm : m ∣ h) (hj : jacobiSym q m = -1) : False := by
    apply Nat.not_even_iff_odd.mpr hsodd
    apply even_pow_of_symbol_neg hj _ hq.pos
    rw [es, Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_right hm _
  obtain ⟨k,hk⟩ := heven
  have hk2 : 2 ≤ k := by
    have hbig : 2*q ≤ q*h := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hh
    by_contra! hl
    interval_cases k <;> norm_num [hk] at er <;> omega
  let u := 2^k - 1
  have hu : u + 1 = 2^k := Nat.sub_add_cancel (show 0 < 2^k by positivity)
  have hu4 : u % 4 = 3 := by
    have hd : 4 ∣ 2^k := pow_dvd_pow 2 hk2
    omega
  have fac : u*(u+2) = q*h := by
    rw [hk, pow_add, ← hu] at er
    nlinarith
  have hqf : q ∣ u * (u+2) := by rw [fac]; exact dvd_mul_right _ _
  rcases hq.dvd_mul.mp hqf with ⟨d,hd⟩ | ⟨d,hd⟩
  · have hm : u+2 ∣ h := by
      refine ⟨d, Nat.eq_of_mul_eq_mul_left hq.pos ?_⟩
      rw [← fac, hd]
      ring
    apply exclude (u+2) hm
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hodd (by omega)]
    rw [← two]
    apply jacobiSym.mod_left'
    rw [hd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_comm, Int.add_mul_emod_self_left]
  · have hm : u ∣ h := by
      refine ⟨d, Nat.eq_of_mul_eq_mul_left hq.pos ?_⟩
      rw [← fac, hd]
      ring
    apply exclude u hm
    have ntwo : jacobiSym (-2) q = 1 := by
      rw [jacobiSym.mod_right (-2) hodd]
      change jacobiSym (-2) (q%8) = 1
      rw [hq8]
      norm_num
    rw [jacobiSym.quadratic_reciprocity_three_mod_four (by omega) hu4, ← ntwo]
    congr 1
    apply jacobiSym.mod_left'
    have eq : (u:ℤ) + 2 = (q:ℤ) * d := by exact_mod_cast hd
    have eq' : (u:ℤ) = -2 + (q:ℤ)*d := by linarith
    rw [eq', Int.add_mul_emod_self_left]
