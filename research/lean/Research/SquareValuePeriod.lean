import Mathlib

/-! Periodicity at a fixed exponent modulo the square of its polynomial value. -/

namespace SquareValuePeriod

private theorem square_lt_two_pow (h : ℕ) : (h-1)^2 < 2^h := by
  by_cases hsmall : h < 4
  · interval_cases h <;> decide
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ h by omega)
  have bound (k : ℕ) : (k+3)^2 < 2^(k+4) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k+1+4=k+4+1 by omega, pow_succ 2 (k+4)]
      nlinarith [Nat.zero_le k]
  rw [show 4+k-1=k+3 by omega, show 4+k=k+4 by omega]
  exact bound k

/-- If the part of m already dividing a^h is small, that power has entered
its periodic range modulo m. The period is also a multiple of m. -/
theorem power_period_of_small_gcd {a h m : ℕ} (hm : 0 < m)
    (hs : Nat.gcd m (a^h) < 2^h) :
    ∃ P > 0, m ∣ P ∧ ∀ t : ℕ, a^(h+t*P) ≡ a^h [MOD m] := by
  let g := Nat.gcd m (a^h)
  let c := m/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hgm : g ∣ m := Nat.gcd_dvd_left _ _
  have hga : g ∣ a^h := Nat.gcd_dvd_right _ _
  have heq : g*c = m := Nat.mul_div_cancel' hgm
  have hc : 0 < c := Nat.div_pos (Nat.le_of_dvd hm hgm) hg
  have hcop : a.Coprime c := by
    by_contra hbad
    obtain ⟨q,hq,hqa,hqc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    have hred : c.Coprime (a^h/g) := Nat.coprime_div_gcd_div_gcd hg
    have hqred := Nat.Coprime.of_dvd_left hqc hred
    have hpow : q^h ∣ g*(a^h/g) := by
      rw [Nat.mul_div_cancel' hga]
      exact pow_dvd_pow_of_dvd hqa h
    have hd := (hqred.pow_left h).dvd_of_dvd_mul_right hpow
    have hbig := Nat.le_of_dvd hg hd
    have hlow := Nat.pow_le_pow_left hq.two_le h
    change g < 2^h at hs
    omega
  refine ⟨m*c.totient, Nat.mul_pos hm (Nat.totient_pos.mpr hc), dvd_mul_right _ _, ?_⟩
  intro t
  have hf : a^(t*(m*c.totient)) ≡ 1 [MOD c] := by
    rw [show t*(m*c.totient)=c.totient*(t*m) by ring, pow_mul]
    simpa using (Nat.ModEq.pow_totient hcop).pow (t*m)
  have hd : m ∣ a^h*c := heq ▸ Nat.mul_dvd_mul_right hga c
  rw [pow_add]
  simpa only [mul_one] using (hf.mul_left' (a^h)).of_dvd hd

/-- The common part divides (h−1)ᵏ because h(a^h−1)+1 ≡ −(h−1) modulo a^h. -/
theorem value_power_gcd_dvd (a h k : ℕ) (ha : 2 ≤ a) (hh : 2 ≤ h) :
    Nat.gcd ((h*(a^h-1)+1)^k) (a^h) ∣ (h-1)^k := by
  let v := h*(a^h-1)+1
  let g := Nat.gcd (v^k) (a^h)
  have hga : g ∣ a^h := Nat.gcd_dvd_right _ _
  have hgv : g ∣ v^k := Nat.gcd_dvd_left _ _
  have hrestore : v + (h-1) = h*a^h := by
    dsimp [v]
    rw [Nat.mul_sub, Nat.mul_one]
    have hpos : 0 < a^h := Nat.pow_pos (by omega)
    have hm := Nat.mul_le_mul_left h (show 1 ≤ a^h by omega)
    omega
  have hadd : (v : ZMod g) + ((h-1 : ℕ) : ZMod g) = 0 := by
    rw [← Nat.cast_add,hrestore]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_of_dvd_right hga h)
  have hneg : ((h-1 : ℕ) : ZMod g) = -(v : ZMod g) := by linear_combination hadd
  apply (ZMod.natCast_eq_zero_iff _ g).mp
  rw [Nat.cast_pow,hneg,neg_pow,← Nat.cast_pow,(ZMod.natCast_eq_zero_iff _ _).mpr hgv,mul_zero]

/-- The same argument applies to higher powers while (h−1)ᵏ < 2ʰ. -/
theorem power_period_of_bound (a h k : ℕ) (ha : 2 ≤ a) (hh : 2 ≤ h) (hk : (h-1)^k < 2^h) :
    ∃ P > 0, (h*(a^h-1)+1)^k ∣ P ∧
      ∀ t : ℕ, a^(h+t*P) ≡ a^h [MOD (h*(a^h-1)+1)^k] := by
  apply power_period_of_small_gcd (by positivity)
  have hdiv := value_power_gcd_dvd a h k ha hh
  have hpos : 0 < (h-1)^k := Nat.pow_pos (by omega)
  exact (Nat.le_of_dvd hpos hdiv).trans_lt hk

theorem power_period (a h : ℕ) (ha : 2 ≤ a) (hh : 2 ≤ h) :
    ∃ P > 0, (h*(a^h-1)+1)^2 ∣ P ∧
      ∀ t : ℕ, a^(h+t*P) ≡ a^h [MOD (h*(a^h-1)+1)^2] :=
  power_period_of_bound a h 2 ha hh (square_lt_two_pow h)

/-- All values on the progression retain the anchor value modulo its kth power. -/
theorem value_period_of_bound (a h k : ℕ) (ha : 2 ≤ a) (hh : 2 ≤ h) (hk : (h-1)^k < 2^h) :
    ∃ P > 0, ∀ t : ℕ, (h+t*P)*(a^(h+t*P)-1)+1 ≡ h*(a^h-1)+1 [MOD (h*(a^h-1)+1)^k] := by
  obtain ⟨P,hP,hd,hpow⟩ := power_period_of_bound a h k ha hh hk
  refine ⟨P,hP,fun t => ?_⟩
  let m := (h*(a^h-1)+1)^k
  have he : h+t*P ≡ h [MOD m] := by
    simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr (hd.trans (dvd_mul_left P t))).add_left h
  have ha' : 0 < a := by omega
  have hs := (hpow t).sub_right (Nat.pow_pos ha') (Nat.pow_pos ha')
  exact (he.mul hs).add_right 1

theorem value_period (a h : ℕ) (ha : 2 ≤ a) (hh : 2 ≤ h) :
    ∃ P > 0, ∀ t : ℕ, (h+t*P)*(a^(h+t*P)-1)+1 ≡ h*(a^h-1)+1 [MOD (h*(a^h-1)+1)^2] :=
  value_period_of_bound a h 2 ha hh (square_lt_two_pow h)

end SquareValuePeriod

#print axioms SquareValuePeriod.value_period
