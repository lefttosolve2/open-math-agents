import OMAStatements.S_mo_10889
import Mathlib
open OMA.S_mo_10889 in
theorem OMA.solution : type_of% @OMA.S_mo_10889.main := by
  rintro L M a b ⟨h1, h2, h3⟩ hmax c d T ⟨hc1, hc2, hc3⟩ hR
  have hadm : Admissible L M (M-2) (M-1) := ⟨by omega, by omega, by omega⟩
  have hl := hmax _ _ hadm
  have hcop : Nat.Coprime (M-2) (M-1) := by
    have : M - 1 = (M-2) + 1 := by omega
    rw [this]; simp
  rw [hcop.lcm_eq_mul] at hl
  have hab : Nat.lcm a b ≤ a * b := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd_mul a b)
  obtain ⟨k, hk⟩ : ∃ k, M = k + 2 := ⟨M-2, by omega⟩
  subst hk
  simp only [Nat.add_sub_cancel] at hl
  have e1 : k + 2 - 1 = k + 1 := by omega
  rw [e1] at hl
  have ha : a = k := by
    by_contra hne
    have : a < k := by omega
    nlinarith
  have hb : b = k + 1 := by
    by_contra hne
    have : b < k + 1 := by omega
    nlinarith
  subst ha hb

  have cpos : 0 < c := Nat.lt_of_le_of_lt (Nat.zero_le L) hc1
  have gpos : 0 < Nat.gcd c d := Nat.gcd_pos_of_pos_left _ cpos
  obtain ⟨c', hc⟩ := Nat.gcd_dvd_left c d
  obtain ⟨d', hd⟩ := Nat.gcd_dvd_right c d
  generalize Nat.gcd c d = g at *
  have hcd : c' < d' := by nlinarith
  have hT : T < d' := by
    by_contra hle
    push_neg at hle
    have := @hR (⟨d', by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨c', by omega⟩) (by
      simp only
      rw [hc, hd]; ring)
    have h0 := congrArg (fun x => x.1.val) this
    simp at h0
    omega
  have hdle : d' ≤ d := by nlinarith
  rintro ⟨⟨x1, hx1⟩, ⟨y1, hy1⟩⟩ ⟨⟨x2, hx2⟩, ⟨y2, hy2⟩⟩ h
  simp only at h
  have hcp : Nat.Coprime (a + 1) a := by simp
  have key : (a+1) ∣ a * x1 - a * x2 ∨ True := Or.inr trivial
  have hx : x1 = x2 := by
    have e : (a+1) * y2 + a * x2 = (a+1) * y1 + a * x1 := by linarith
    have : (a:ℤ) * (x1 - x2) = (a+1) * (y2 - y1) := by
      have := congrArg (fun n : ℕ => (n:ℤ)) h
      simp at this; linarith
    have hd2 : ((a+1 : ℕ):ℤ) ∣ (x1 - x2 : ℤ) := by
      have : ((a+1 : ℕ):ℤ) ∣ (a:ℤ) * (x1 - x2) := ⟨y2 - y1, by push_cast; linarith⟩
      exact (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcp.symm |>.symm ▸ (by simp : Int.gcd (a+1:ℕ) a = 1))).dvd_of_dvd_mul_left this
    have := Int.eq_zero_of_abs_lt_dvd hd2 (by rw [abs_lt]; push_cast; constructor <;> omega)
    omega
  subst hx
  have : (a+1) * y1 = (a+1) * y2 := by omega
  have := Nat.eq_of_mul_eq_mul_left (by omega) this
  subst this
  rfl
