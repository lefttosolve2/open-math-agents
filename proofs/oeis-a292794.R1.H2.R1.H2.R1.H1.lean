import OMAReductions.R_oeis_a292794_R1_H2_R1_H2_R1
import Mathlib.Data.Int.Fib.Lemmas

namespace OMA.P_a292794_lucas_crt

open Nat

private theorem cassini (n : ℕ) (hn : 1 ≤ n) :
    (fib (n+1) : ℤ) * (fib (n-1) : ℤ) - (fib n : ℤ)^2 = (-1 : ℤ)^n := by
  have hc := Int.fib_succ_mul_fib_pred_sub_fib_sq (n : ℤ)
  have hplus : (n : ℤ) + 1 = ((n+1 : ℕ) : ℤ) := by push_cast; rfl
  have hminus : (n : ℤ) - 1 = ((n-1 : ℕ) : ℤ) := (Int.ofNat_sub hn).symm
  rw [hplus, hminus] at hc
  simpa only [Int.fib_natCast, Int.natAbs_natCast] using hc

private theorem fib_parity (n : ℕ) : fib n % 2 = if n % 3 = 0 then 0 else 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 3
    · interval_cases n <;> decide
    · let j := n-3
      have hj : j+3 = n := by omega
      have hfib : fib (j+3) = 2 * fib (j+1) + fib j := by
        rw [show j+3 = (j+1)+2 by omega, fib_add_two (n := j+1), fib_add_two (n := j)]
        ring
      have hperiod : fib (j+3) % 2 = fib j % 2 := by rw [hfib]; omega
      rw [← hj, hperiod, ih j (by omega)]
      have hjmod : (j+3)%3 = j%3 := by omega
      rw [hjmod]

private theorem lucas_forms {p : ℕ} (hp : 3 ≤ p) :
    fib (2*p) = fib p * (fib (p-1) + fib (p+1)) ∧
      fib (p-1) + fib (p+1) = 2 * fib (p-1) + fib p := by
  have hs : fib (p+1) = fib (p-1) + fib p := by
    simpa only [show p-1+2=p+1 by omega, show p-1+1=p by omega] using fib_add_two (n := p-1)
  have he := fib_two_mul_add_two (p-1)
  rw [show 2*(p-1)+2=2*p by omega, show p-1+1=p by omega] at he
  constructor
  · rw [he,hs]
    ring
  · rw [hs]
    ring

private theorem modular_roots {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p) :
    (fib p ∣ fib (2*p-1)+1) ∧
      (fib (2*p-1) ≡ 1 [MOD fib (p-1) + fib (p+1)]) := by
  have hpred : Even (p-1) := by
    obtain ⟨k,hk⟩ := hodd
    exact ⟨k,by omega⟩
  have ha := cassini (p-1) (by omega)
  rw [hpred.neg_one_pow, show p-1+1=p by omega, show p-1-1=p-2 by omega] at ha
  have ha' : fib (p-1)^2 + 1 = fib p * fib (p-2) := by
    exact_mod_cast (show (fib (p-1) : ℤ)^2 + 1 =
      (fib p : ℤ) * (fib (p-2) : ℤ) by linarith)
  have hb := cassini p (by omega)
  rw [hodd.neg_one_pow] at hb
  have hb' : fib p^2 = fib (p+1)*fib (p-1)+1 := by
    exact_mod_cast (show (fib p : ℤ)^2 =
      (fib (p+1) : ℤ) * (fib (p-1) : ℤ) + 1 by linarith)
  have ht := fib_two_mul_add_one (p-1)
  rw [show 2*(p-1)+1=2*p-1 by omega, show p-1+1=p by omega] at ht
  constructor
  · refine ⟨fib p + fib (p-2), ?_⟩
    calc fib (2*p-1)+1 = fib p^2 + (fib (p-1)^2 + 1) := by rw [ht, add_assoc]
      _ = fib p * (fib p + fib (p-2)) := by rw [ha']; ring
  · have eq : fib (2*p-1) =
        1 + (fib (p-1) + fib (p+1)) * fib (p-1) := by rw [ht,hb']; ring
    rw [eq]
    exact (modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl 1)).symm

private theorem lucas_coprime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (fib p).Coprime (fib (p-1) + fib (p+1)) := by
  have h3 : ¬ 3 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).1 hd with h | h <;> omega
  have hres : p % 3 ≠ 0 := by
    exact fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  have hfodd : Odd (fib p) := Nat.odd_iff.mpr (by rw [fib_parity, if_neg hres])
  have hprev : (fib p).Coprime (fib (p-1)) := by
    simpa only [show p-1+1=p by omega] using (fib_coprime_fib_succ (p-1)).symm
  rw [(lucas_forms (by omega : 3 ≤ p)).2]
  exact Nat.coprime_add_self_right.mpr ((Nat.coprime_two_right.mpr hfodd).mul_right hprev)

theorem split : OMA.R_oeis_a292794_R1_H2_R1_H2_R1.H1 := by
  intro p hp hp5 A
  have hp3 : 3 ≤ p := by omega
  have hodd : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
  obtain ⟨hplus,hLucas⟩ := modular_roots hp3 hodd
  rw [(lucas_forms hp3).1, ← Nat.modEq_and_modEq_iff_modEq_mul (lucas_coprime hp hp5)]
  constructor
  · intro ⟨hF,hL⟩
    exact ⟨Nat.modEq_zero_iff_dvd.mp ((hF.add_right 1).trans hplus.modEq_zero_nat), hL.trans hLucas⟩
  · intro ⟨hF,hL⟩
    exact ⟨Nat.ModEq.add_right_cancel' 1 (hF.modEq_zero_nat.trans hplus.zero_modEq_nat),
      hL.trans hLucas.symm⟩

end OMA.P_a292794_lucas_crt

theorem OMA.solution : OMA.R_oeis_a292794_R1_H2_R1_H2_R1.H1 :=
  OMA.P_a292794_lucas_crt.split


