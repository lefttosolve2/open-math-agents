import OMAStatements.S_mo_48669
import Mathlib.Tactic

/-!
# Proof for MO 48669 (Parity obstruction for prime polynomial pairs)

If `p ≠ 2`, then `p` is odd so `2 ∣ (p : ℤ) - 1`. Since `(p - 1) ∣ f.eval p - f.eval 1` and
`2 ∣ f.eval 1`, it follows that `2 ∣ (q : ℤ)`, so the prime `q` must equal `2`.
-/

/-- Proves `OMA.S_mo_48669.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_48669.main := by
  intro f he p q hp hq h
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  · right
    have hp_odd : Odd p := hp.eq_two_or_odd'.resolve_left hp2
    have h2p : (2 : ℤ) ∣ (p : ℤ) - 1 := by
      rcases hp_odd with ⟨k, rfl⟩
      exact ⟨k, by omega⟩
    have hdvd : ((p : ℤ) - 1) ∣ f.eval (p : ℤ) - f.eval 1 := Polynomial.sub_dvd_eval_sub (p : ℤ) 1 f
    have h2sub : (2 : ℤ) ∣ (q : ℤ) - f.eval 1 := h ▸ h2p.trans hdvd
    have h2q : (2 : ℤ) ∣ (q : ℤ) := by
      have hadd := Int.dvd_add h2sub he
      simpa using hadd
    have h2q_nat : 2 ∣ q := Int.ofNat_dvd.mp h2q
    exact (hq.eq_one_or_self_of_dvd 2 h2q_nat).resolve_left (by omega) |>.symm
