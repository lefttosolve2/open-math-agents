import OMAStatements.S_mo_383083
import Mathlib

namespace MO383083

open OMA.S_mo_383083

lemma Δ_E (n : ℤ) : (E n).Δ = 64 - 432 * (n : ℚ) ^ 2 := by
  simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma c₄_E (n : ℤ) : (E n).c₄ = 48 := by
  simp only [E, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

private lemma not_dvd (n : ℤ) : ¬ (4096 : ℤ) ∣ 64 - 432 * n ^ 2 := by
  intro h
  have hd : (16 : ℤ) * 256 ∣ 16 * (4 - 27 * n ^ 2) := by convert h using 1 <;> ring
  have h16 : (16 : ℤ) ∣ 4 - 27 * n ^ 2 :=
    dvd_trans (by decide : (16 : ℤ) ∣ 256) ((mul_dvd_mul_iff_left (by decide)).mp hd)
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mpr h16
  push_cast at he
  exact (by decide : ∀ t : ZMod 16, 4 - 27 * t ^ 2 ≠ 0) n he

/-- An integral scaled invariant absorbs the corresponding power of the reduced denominator. -/
private lemma denDvd (q : ℚ) (m : ℕ) {u v : ℤ} (h : (v : ℚ) = q ^ m * (u : ℚ)) :
    (q.den : ℤ) ^ m ∣ u := by
  have hcop : IsCoprime (q.den : ℤ) q.num := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd, Nat.coprime_comm] using q.reduced
  apply (hcop.pow (m := m) (n := m)).dvd_of_dvd_mul_right
  refine ⟨v, ?_⟩
  have he : (u : ℚ) * (q.num : ℚ) ^ m = (q.den : ℚ) ^ m * (v : ℚ) := by
    rw [← Rat.mul_den_eq_num, mul_pow, h]
    ring
  exact_mod_cast he

private lemma key (n : ℤ) (q : ℚ) (hq : q ≠ 0) (hk : ∃ k : ℤ, (k : ℚ) = q ^ 4 * 48)
    (hj : ∃ j : ℤ, (j : ℚ) = q ^ 12 * (64 - 432 * (n : ℚ) ^ 2)) : 1 ≤ |q| := by
  obtain ⟨k, hk⟩ := hk
  obtain ⟨j, hj⟩ := hj
  have h4 : (q.den : ℤ) ^ 4 ∣ 48 := denDvd q 4 (by simpa using hk)
  have h12 : (q.den : ℤ) ^ 12 ∣ 64 - 432 * n ^ 2 := denDvd q 12 (by simpa using hj)
  have hle : q.den ≤ 2 := by
    by_contra! h
    have hh : (3 : ℤ) ≤ q.den := by exact_mod_cast h
    have hpow := pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 3) hh 4
    have hb := Int.le_of_dvd (by decide : (0 : ℤ) < 48) h4
    omega
  have hone : q.den = 1 := by
    by_contra h
    have hd : q.den = 2 := by have := q.den_pos; omega
    exact not_dvd n (by simpa [hd] using h12)
  rw [← (Rat.den_eq_one_iff q).mp hone, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (Rat.num_ne_zero.mpr hq)

theorem sol : type_of% @OMA.S_mo_383083.main := by
  intro n
  refine ⟨⟨⟨0, 0, 0, -1, -n⟩, ?_⟩, ?_⟩
  · ext <;> simp [E]
  · rintro C ⟨W', hW'⟩
    set q : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ) with hqdef
    have hq : q ≠ 0 := Units.ne_zero _
    have hc : ((W'.c₄ : ℤ) : ℚ) = q ^ 4 * 48 := by
      have := congrArg WeierstrassCurve.c₄ hW'
      rw [WeierstrassCurve.map_c₄, WeierstrassCurve.variableChange_c₄, c₄_E, eq_intCast] at this
      exact this
    have hdisc : ((W'.Δ : ℤ) : ℚ) = q ^ 12 * (64 - 432 * (n : ℚ) ^ 2) := by
      have := congrArg WeierstrassCurve.Δ hW'
      rw [WeierstrassCurve.map_Δ, WeierstrassCurve.variableChange_Δ, Δ_E, eq_intCast] at this
      exact this
    have h1 := key n q hq ⟨_, hc⟩ ⟨_, hdisc⟩
    rw [WeierstrassCurve.variableChange_Δ, ← hqdef, abs_mul, abs_pow]
    have h12 : 1 ≤ |q| ^ 12 := one_le_pow₀ h1
    nlinarith [abs_nonneg (E n).Δ]

end MO383083

theorem OMA.solution : type_of% @OMA.S_mo_383083.main := MO383083.sol
