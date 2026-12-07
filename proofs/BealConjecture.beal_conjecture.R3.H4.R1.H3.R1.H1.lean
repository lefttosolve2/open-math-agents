import OMAReductions.R_BealConjecture_beal_conjecture_R3_H4_R1_H3_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic

/-!
# Proof of `BealConjecture.beal_conjecture.R3.H4.R1.H3.R1.H1`: Local obstructions and cubic cyclotomic descent

Proves full pairwise coprimality, `u ≠ v`, `2 ≤ w`, mod-7/mod-9/mod-8/mod-16 obstructions for
`r = 4`, and the complete unramified/ramified cubic cyclotomic factorization of `u ^ 3 + v ^ 3 = w ^ r`
with `6 ∣ q - 1` for every prime divisor `q` of the cubic cofactor `b`.
-/

namespace BealCubicR3H4Aux

lemma exists_pow_of_mul_eq_pow_nat {x y m n : ℕ} (hcop : x.Coprime y)
    (hmul : x * y = m ^ n) : ∃ a b : ℕ, x = a ^ n ∧ y = b ^ n := by
  have h1 : IsUnit (gcd x y) := by
    have : gcd x y = 1 := hcop
    rw [this]; exact isUnit_one
  obtain ⟨a, ha⟩ := exists_associated_pow_of_mul_eq_pow h1 hmul
  have h2 : IsUnit (gcd y x) := by
    have : gcd y x = 1 := hcop.symm
    rw [this]; exact isUnit_one
  obtain ⟨b, hb⟩ := exists_associated_pow_of_mul_eq_pow h2 (mul_comm x y ▸ hmul)
  exact ⟨a, b, (associated_iff_eq.mp ha).symm, (associated_iff_eq.mp hb).symm⟩

lemma six_dvd_sub_one_of_dvd_cubic_cofactor {u v q : ℕ} (huv : u.Coprime v)
    (hq : q.Prime) (hq3 : q ≠ 3) (hdvd : q ∣ u ^ 2 + v ^ 2 - u * v)
    (hle : u * v ≤ u ^ 2 + v ^ 2) : 6 ∣ q - 1 := by
  have hq2 : q ≠ 2 := by
    intro h2; subst h2
    rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;>
      rcases Nat.mod_two_eq_zero_or_one v with hv | hv
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨2, Nat.prime_two, Nat.dvd_of_mod_eq_zero hu, Nat.dvd_of_mod_eq_zero hv⟩) huv
    · have h1 : u ^ 2 % 2 = 0 := by rw [Nat.pow_mod, hu]
      have h2 : v ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hv]
      have h3 : (u * v) % 2 = 0 := by rw [Nat.mul_mod, hu, hv]
      have hmod : (u ^ 2 + v ^ 2 - u * v) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      omega
    · have h1 : u ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hu]
      have h2 : v ^ 2 % 2 = 0 := by rw [Nat.pow_mod, hv]
      have h3 : (u * v) % 2 = 0 := by rw [Nat.mul_mod, hu, hv]
      have hmod : (u ^ 2 + v ^ 2 - u * v) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      omega
    · have h1 : (u ^ 2) % 2 = 1 := by rw [Nat.pow_mod, hu]
      have h2 : (v ^ 2) % 2 = 1 := by rw [Nat.pow_mod, hv]
      have h3 : (u * v) % 2 = 1 := by rw [Nat.mul_mod, hu, hv]
      have hmod : (u ^ 2 + v ^ 2 - u * v) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      omega
  have : Fact q.Prime := ⟨hq⟩
  have hqv : ¬ q ∣ v := by
    intro h1
    have hq_uv : q ∣ u * v := dvd_mul_of_dvd_right h1 u
    have hq_sum : q ∣ u ^ 2 + v ^ 2 := by
      have : u ^ 2 + v ^ 2 = (u ^ 2 + v ^ 2 - u * v) + u * v := by omega
      rw [this]; exact dvd_add hdvd hq_uv
    have hq_u2 : q ∣ u ^ 2 := (Nat.dvd_add_left (dvd_pow h1 (by decide))).mp hq_sum
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hq.dvd_of_dvd_pow hq_u2, h1⟩) huv
  have hv0 : (v : ZMod q) ≠ 0 := fun h => hqv ((ZMod.natCast_eq_zero_iff v q).mp h)
  have hZ : (u : ZMod q) ^ 2 - (u : ZMod q) * (v : ZMod q) + (v : ZMod q) ^ 2 = 0 := by
    have h0 : ((u ^ 2 + v ^ 2 - u * v : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul] at h0
    linear_combination h0
  let y : ZMod q := -((u : ZMod q) * (v : ZMod q)⁻¹)
  have hy_eq : y ^ 2 + y + 1 = 0 := by
    have h1 : y ^ 2 + y + 1 =
        ((u : ZMod q) ^ 2 - (u : ZMod q) * (v : ZMod q) + (v : ZMod q) ^ 2) *
          ((v : ZMod q)⁻¹) ^ 2 := by
      dsimp [y]; field_simp [hv0]; ring
    rw [h1, hZ, zero_mul]
  have hy3 : y ^ 3 = 1 := by
    linear_combination (y - 1) * hy_eq
  have hy0 : y ≠ 0 := by
    intro h0; rw [h0] at hy3; norm_num at hy3
  have hy1 : y ≠ 1 := by
    intro h1
    rw [h1] at hy_eq
    have h3 : ((3 : ℕ) : ZMod q) = 0 := by
      push_cast; linear_combination hy_eq
    have hq_dvd3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h3
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq_dvd3)
  let uy : (ZMod q)ˣ := Units.mk0 y hy0
  have huy3 : uy ^ 3 = 1 := by
    ext; simpa [uy] using hy3
  have huy1 : uy ≠ 1 := by
    intro h; exact hy1 (congrArg Units.val h)
  have hord_dvd : orderOf uy ∣ 3 := orderOf_dvd_of_pow_eq_one huy3
  have hord_ne1 : orderOf uy ≠ 1 := fun h => huy1 (orderOf_eq_one_iff.mp h)
  have hord3 : orderOf uy = 3 := (Nat.prime_three.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
  have h3_dvd : 3 ∣ q - 1 := by
    rw [← ZMod.card_units q, ← hord3]
    exact orderOf_dvd_card
  have h2_dvd : 2 ∣ q - 1 := by
    have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    have hq2' := hq.two_le
    omega
  exact (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2_dvd h3_dvd

lemma cubic_cofactor_odd {u v : ℕ} (huv : u.Coprime v) (hle : u * v ≤ u ^ 2 + v ^ 2) :
    (u ^ 2 + v ^ 2 - u * v) % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;>
    rcases Nat.mod_two_eq_zero_or_one v with hv | hv
  · exfalso
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨2, Nat.prime_two, Nat.dvd_of_mod_eq_zero hu, Nat.dvd_of_mod_eq_zero hv⟩) huv
  · have h1 : u ^ 2 % 2 = 0 := by rw [Nat.pow_mod, hu]
    have h2 : v ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hv]
    have h3 : (u * v) % 2 = 0 := by rw [Nat.mul_mod, hu, hv]
    omega
  · have h1 : u ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hu]
    have h2 : v ^ 2 % 2 = 0 := by rw [Nat.pow_mod, hv]
    have h3 : (u * v) % 2 = 0 := by rw [Nat.mul_mod, hu, hv]
    omega
  · have h1 : u ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hu]
    have h2 : v ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hv]
    have h3 : (u * v) % 2 = 1 := by rw [Nat.mul_mod, hu, hv]
    omega

end BealCubicR3H4Aux

open BealCubicR3H4Aux in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H3_R1.H1 := by
  intro r u v w hr hu hv huv heq
  have hr4 : 4 ≤ r := by rcases hr with rfl | ⟨_, h5⟩ <;> omega
  have hr0 : r ≠ 0 := by omega
  have hlt : u * v < u ^ 2 + v ^ 2 := by
    have huv_pos : (0 : ℤ) < (u : ℤ) * v := by positivity
    have hsq : (0 : ℤ) ≤ ((u : ℤ) - v) ^ 2 := sq_nonneg _
    zify; linarith
  have hle : u * v ≤ u ^ 2 + v ^ 2 := hlt.le
  have hfac : (u + v) * (u ^ 2 + v ^ 2 - u * v) = w ^ r := by
    zify [hle]
    have hZ : (u : ℤ) ^ 3 + (v : ℤ) ^ 3 = (w : ℤ) ^ r := by exact_mod_cast heq
    linarith
  have hcop_uw : u.Coprime w := by
    apply Nat.coprime_of_dvd
    intro l hl hlu hlw
    have hlw' : l ∣ u ^ 3 + v ^ 3 := by rw [heq]; exact dvd_pow hlw hr0
    have hlv3 : l ∣ v ^ 3 := (Nat.dvd_add_right (dvd_pow hlu (by decide))).mp hlw'
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hlu, hl.dvd_of_dvd_pow hlv3⟩) huv
  have hcop_vw : v.Coprime w := by
    apply Nat.coprime_of_dvd
    intro l hl hlv hlw
    have hlw' : l ∣ u ^ 3 + v ^ 3 := by rw [heq]; exact dvd_pow hlw hr0
    have hlu3 : l ∣ u ^ 3 := (Nat.dvd_add_left (dvd_pow hlv (by decide))).mp hlw'
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hl.dvd_of_dvd_pow hlu3, hlv⟩) huv
  have huv_ne : u ≠ v := by
    intro h; subst h
    have hu1 : u = 1 := by
      have := huv.gcd_eq_one; simp at this; exact this
    subst hu1
    have h2 : w ^ r = 2 := by omega
    by_cases hw1 : w ≤ 1
    · interval_cases w
      · rw [zero_pow hr0] at h2; omega
      · rw [one_pow] at h2; omega
    · have h2le : 2 ≤ w := by omega
      have hpow : 2 ^ 4 ≤ w ^ r :=
        (Nat.pow_le_pow_right (by decide : 0 < 2) hr4).trans (Nat.pow_le_pow_left h2le r)
      omega
  have hw2 : 2 ≤ w := by
    by_contra h; push Not at h
    interval_cases w
    · rw [zero_pow hr0] at heq
      have : 0 < u ^ 3 + v ^ 3 := by positivity
      omega
    · rw [one_pow] at heq
      have h1 : 1 ≤ u ^ 3 := Nat.one_le_pow 3 u hu
      have h2 : 1 ≤ v ^ 3 := Nat.one_le_pow 3 v hv
      omega
  have hmod4 : r = 4 → w % 7 ≠ 3 ∧ w % 7 ≠ 4 ∧ w % 9 ≠ 4 ∧ w % 9 ≠ 5 ∧
      (Even w → 16 ∣ u + v) ∧ (Even u → v % 8 = 1) ∧ (Even v → u % 8 = 1) := by
    intro hr_eq; subst hr_eq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hw7
      have hw4 : w ^ 4 % 7 = 4 := by rw [Nat.pow_mod, hw7]
      have hsum : (u ^ 3 + v ^ 3) % 7 = 4 := by rw [heq]; exact hw4
      have hu3 : u ^ 3 % 7 = 0 ∨ u ^ 3 % 7 = 1 ∨ u ^ 3 % 7 = 6 := by
        rw [Nat.pow_mod]
        have hlt : u % 7 < 7 := Nat.mod_lt u (by decide)
        generalize u % 7 = a at hlt ⊢
        interval_cases a <;> decide
      have hv3 : v ^ 3 % 7 = 0 ∨ v ^ 3 % 7 = 1 ∨ v ^ 3 % 7 = 6 := by
        rw [Nat.pow_mod]
        have hlt : v % 7 < 7 := Nat.mod_lt v (by decide)
        generalize v % 7 = b at hlt ⊢
        interval_cases b <;> decide
      omega
    · intro hw7
      have hw4 : w ^ 4 % 7 = 4 := by rw [Nat.pow_mod, hw7]
      have hsum : (u ^ 3 + v ^ 3) % 7 = 4 := by rw [heq]; exact hw4
      have hu3 : u ^ 3 % 7 = 0 ∨ u ^ 3 % 7 = 1 ∨ u ^ 3 % 7 = 6 := by
        rw [Nat.pow_mod]
        have hlt : u % 7 < 7 := Nat.mod_lt u (by decide)
        generalize u % 7 = a at hlt ⊢
        interval_cases a <;> decide
      have hv3 : v ^ 3 % 7 = 0 ∨ v ^ 3 % 7 = 1 ∨ v ^ 3 % 7 = 6 := by
        rw [Nat.pow_mod]
        have hlt : v % 7 < 7 := Nat.mod_lt v (by decide)
        generalize v % 7 = b at hlt ⊢
        interval_cases b <;> decide
      omega
    · intro hw9
      have hw4 : w ^ 4 % 9 = 4 := by rw [Nat.pow_mod, hw9]
      have hsum : (u ^ 3 + v ^ 3) % 9 = 4 := by rw [heq]; exact hw4
      have hu3 : u ^ 3 % 9 = 0 ∨ u ^ 3 % 9 = 1 ∨ u ^ 3 % 9 = 8 := by
        rw [Nat.pow_mod]
        have hlt : u % 9 < 9 := Nat.mod_lt u (by decide)
        generalize u % 9 = a at hlt ⊢
        interval_cases a <;> decide
      have hv3 : v ^ 3 % 9 = 0 ∨ v ^ 3 % 9 = 1 ∨ v ^ 3 % 9 = 8 := by
        rw [Nat.pow_mod]
        have hlt : v % 9 < 9 := Nat.mod_lt v (by decide)
        generalize v % 9 = b at hlt ⊢
        interval_cases b <;> decide
      omega
    · intro hw9
      have hw4 : w ^ 4 % 9 = 4 := by rw [Nat.pow_mod, hw9]
      have hsum : (u ^ 3 + v ^ 3) % 9 = 4 := by rw [heq]; exact hw4
      have hu3 : u ^ 3 % 9 = 0 ∨ u ^ 3 % 9 = 1 ∨ u ^ 3 % 9 = 8 := by
        rw [Nat.pow_mod]
        have hlt : u % 9 < 9 := Nat.mod_lt u (by decide)
        generalize u % 9 = a at hlt ⊢
        interval_cases a <;> decide
      have hv3 : v ^ 3 % 9 = 0 ∨ v ^ 3 % 9 = 1 ∨ v ^ 3 % 9 = 8 := by
        rw [Nat.pow_mod]
        have hlt : v % 9 < 9 := Nat.mod_lt v (by decide)
        generalize v % 9 = b at hlt ⊢
        interval_cases b <;> decide
      omega
    · intro hwe
      obtain ⟨w0, rfl⟩ := hwe
      have h16 : 16 ∣ (u + v) * (u ^ 2 + v ^ 2 - u * v) := by
        rw [hfac]; exact ⟨w0 ^ 4, by ring⟩
      have hcop16 : Nat.Coprime 16 (u ^ 2 + v ^ 2 - u * v) := by
        have hodd := cubic_cofactor_odd huv hle
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num]
        exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)).pow_left 4
      exact hcop16.dvd_of_dvd_mul_right h16
    · intro hue
      obtain ⟨u0, rfl⟩ := hue
      have hv_odd : v % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one v with h0 | h1
        · exfalso
          exact (Nat.Prime.not_coprime_iff_dvd.mpr
            ⟨2, Nat.prime_two, ⟨u0, by omega⟩, Nat.dvd_of_mod_eq_zero h0⟩) huv
        · exact h1
      have hw_odd : w % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one w with h0 | h1
        · exfalso
          have h1 : (u0 + u0) ^ 3 % 2 = 0 := by
            rw [show u0 + u0 = 2 * u0 by omega, mul_pow]; omega
          have h2 : v ^ 3 % 2 = 1 := by rw [Nat.pow_mod, hv_odd]
          have h3 : w ^ 4 % 2 = 0 := by rw [Nat.pow_mod, h0]
          omega
        · exact h1
      have hw4_8 : w ^ 4 % 8 = 1 := by
        have : w % 8 = 1 ∨ w % 8 = 3 ∨ w % 8 = 5 ∨ w % 8 = 7 := by omega
        rcases this with h | h | h | h <;> rw [Nat.pow_mod, h] <;> decide
      have hu3_8 : (u0 + u0) ^ 3 % 8 = 0 := by
        rw [show u0 + u0 = 2 * u0 by omega, mul_pow]; omega
      have hv3_8 : v ^ 3 % 8 = 1 := by omega
      have hlt : v % 8 < 8 := Nat.mod_lt v (by decide)
      rw [Nat.pow_mod] at hv3_8
      generalize v % 8 = m at hlt hv3_8
      interval_cases m <;> simp_all
    · intro hve
      obtain ⟨v0, rfl⟩ := hve
      have hu_odd : u % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one u with h0 | h1
        · exfalso
          exact (Nat.Prime.not_coprime_iff_dvd.mpr
            ⟨2, Nat.prime_two, Nat.dvd_of_mod_eq_zero h0, ⟨v0, by omega⟩⟩) huv
        · exact h1
      have hw_odd : w % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one w with h0 | h1
        · exfalso
          have h1 : (v0 + v0) ^ 3 % 2 = 0 := by
            rw [show v0 + v0 = 2 * v0 by omega, mul_pow]; omega
          have h2 : u ^ 3 % 2 = 1 := by rw [Nat.pow_mod, hu_odd]
          have h3 : w ^ 4 % 2 = 0 := by rw [Nat.pow_mod, h0]
          omega
        · exact h1
      have hw4_8 : w ^ 4 % 8 = 1 := by
        have : w % 8 = 1 ∨ w % 8 = 3 ∨ w % 8 = 5 ∨ w % 8 = 7 := by omega
        rcases this with h | h | h | h <;> rw [Nat.pow_mod, h] <;> decide
      have hv3_8 : (v0 + v0) ^ 3 % 8 = 0 := by
        rw [show v0 + v0 = 2 * v0 by omega, mul_pow]; omega
      have hu3_8 : u ^ 3 % 8 = 1 := by omega
      have hlt : u % 8 < 8 := Nat.mod_lt u (by decide)
      rw [Nat.pow_mod] at hu3_8
      generalize u % 8 = m at hlt hu3_8
      interval_cases m <;> simp_all
  refine ⟨⟨hcop_uw, hcop_vw, huv_ne, hw2⟩, hmod4, ?_⟩
  have hcof_odd : (u ^ 2 + v ^ 2 - u * v) % 2 = 1 := cubic_cofactor_odd huv hle
  have hcommon : ∀ {l : ℕ}, l.Prime → l ∣ u + v → l ∣ u ^ 2 + v ^ 2 - u * v → l = 3 := by
    intro l hl hl1 hl2
    have hl3uv : l ∣ 3 * (u * v) := by
      have h1 : (u + v) ^ 2 = (u ^ 2 + v ^ 2 - u * v) + 3 * (u * v) := by
        zify [hle]; ring
      have hsq : l ∣ (u + v) ^ 2 := dvd_pow hl1 (by decide)
      rw [h1] at hsq
      exact (Nat.dvd_add_right hl2).mp hsq
    rcases hl.dvd_mul.mp hl3uv with hl3 | hluv
    · exact (Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp hl3
    · exfalso
      rcases hl.dvd_mul.mp hluv with hlu | hlv
      · have hlv' : l ∣ v := (Nat.dvd_add_right hlu).mp hl1
        exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hlu, hlv'⟩) huv
      · have hlu' : l ∣ u := (Nat.dvd_add_left hlv).mp hl1
        exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hlu', hlv⟩) huv
  by_cases h3 : 3 ∣ u + v
  · right
    have hu3 : ¬ 3 ∣ u := by
      intro h; have h' := (Nat.dvd_add_right h).mp h3
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨3, Nat.prime_three, h, h'⟩) huv
    have hv3 : ¬ 3 ∣ v := by
      intro h; have h' := (Nat.dvd_add_left h).mp h3
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨3, Nat.prime_three, h', h⟩) huv
    have h3_cof : 3 ∣ u ^ 2 + v ^ 2 - u * v := by
      have h1 : (u + v) ^ 2 = (u ^ 2 + v ^ 2 - u * v) + 3 * (u * v) := by
        zify [hle]; ring
      have h3sq : 3 ∣ (u + v) ^ 2 := dvd_pow h3 (by decide)
      rw [h1] at h3sq
      exact (Nat.dvd_add_left ⟨u * v, rfl⟩).mp h3sq
    obtain ⟨B, hB⟩ := h3_cof
    have hB_not3 : ¬ 3 ∣ B := by
      intro h3B
      have h9cof : 9 ∣ u ^ 2 + v ^ 2 - u * v := by
        rw [hB]; obtain ⟨k, rfl⟩ := h3B; exact ⟨k, by ring⟩
      have h9sq : 9 ∣ (u + v) ^ 2 := by
        obtain ⟨k, hk⟩ := h3; rw [hk]; exact ⟨k ^ 2, by ring⟩
      have h1 : (u + v) ^ 2 = (u ^ 2 + v ^ 2 - u * v) + 3 * (u * v) := by
        zify [hle]; ring
      rw [h1] at h9sq
      have h9_3uv : 9 ∣ 3 * (u * v) := (Nat.dvd_add_right h9cof).mp h9sq
      have h3uv : 3 ∣ u * v := by
        obtain ⟨k, hk⟩ := h9_3uv; exact ⟨k, by omega⟩
      rcases Nat.prime_three.dvd_mul.mp h3uv with h | h
      · exact hu3 h
      · exact hv3 h
    have hmul' : (3 * (u + v)) * B = w ^ r := by
      rw [hB] at hfac; linarith
    have hcop' : (3 * (u + v)).Coprime B := by
      apply Nat.coprime_of_dvd
      intro l hl hl1 hlB
      have hlne3 : l ≠ 3 := by intro h; subst h; exact hB_not3 hlB
      have hl_uv : l ∣ u + v := (hl.dvd_mul.mp hl1).resolve_left
        (fun h => hlne3 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp h))
      have hl_cof : l ∣ u ^ 2 + v ^ 2 - u * v := by rw [hB]; exact dvd_mul_of_dvd_right hlB 3
      exact hlne3 (hcommon hl hl_uv hl_cof)
    obtain ⟨a, b, ha_eq, hb_eq⟩ := exists_pow_of_mul_eq_pow_nat hcop' hmul'
    have ha_pos : 0 < a := by
      by_contra h; push Not at h
      have : a = 0 := by omega
      rw [this, zero_pow hr0] at ha_eq; omega
    have hb_pos : 0 < b := by
      by_contra h; push Not at h
      have : b = 0 := by omega
      rw [this, zero_pow hr0] at hb_eq
      rw [hb_eq] at hB
      omega
    have hab_cop : a.Coprime b :=
      (Nat.coprime_pow_right_iff (n := r) (by omega) a b).mp
        ((Nat.coprime_pow_left_iff (n := r) (by omega) a (b ^ r)).mp (by rw [← ha_eq, ← hb_eq]; exact hcop'))
    have ha3 : 3 ∣ a := by
      have : 3 ∣ a ^ r := by rw [← ha_eq]; exact dvd_mul_right 3 (u + v)
      exact Nat.prime_three.dvd_of_dvd_pow this
    have hb3 : ¬ 3 ∣ b := fun h => hB_not3 (by rw [hb_eq]; exact dvd_pow h hr0)
    have hb_odd : b % 2 = 1 := by
      have hB_odd : B % 2 = 1 := by omega
      rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
      · exfalso; have : B % 2 = 0 := by rw [hb_eq, Nat.pow_mod, h0, zero_pow hr0]; rfl
        omega
      · exact h1
    have hq6 : ∀ q : ℕ, q.Prime → q ∣ b → 6 ∣ q - 1 := by
      intro q hqp hqb
      have hqne3 : q ≠ 3 := by intro h; subst h; exact hb3 hqb
      have hqcof : q ∣ u ^ 2 + v ^ 2 - u * v := by
        rw [hB, hb_eq]; exact dvd_mul_of_dvd_right (dvd_pow hqb hr0) 3
      exact six_dvd_sub_one_of_dvd_cubic_cofactor huv hqp hqne3 hqcof hle
    refine ⟨h3, a, b, ha_pos, hb_pos, hab_cop, ha3, hb3, hb_odd, hq6, ha_eq, ?_, ?_⟩
    · have hsub := Nat.sub_add_cancel hle; rw [hB, hb_eq] at hsub; linarith
    · zify
      have hB' : 3 * (b : ℤ) ^ r = (u : ℤ) ^ 2 + (v : ℤ) ^ 2 - (u : ℤ) * v := by
        have h1 : u ^ 2 + v ^ 2 = u * v + 3 * b ^ r := by
          have hsub := Nat.sub_add_cancel hle; rw [hB, hb_eq] at hsub; linarith
        have hZ' : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 = (u : ℤ) * v + 3 * (b : ℤ) ^ r := by exact_mod_cast h1
        linarith
      rw [sq_abs, show (12 : ℤ) * (b : ℤ) ^ r = 4 * (3 * (b : ℤ) ^ r) by ring, hB']
      ring
  · left
    have hcop' : (u + v).Coprime (u ^ 2 + v ^ 2 - u * v) := by
      apply Nat.coprime_of_dvd
      intro l hl hl1 hl2
      have hl3 := hcommon hl hl1 hl2
      subst hl3; exact h3 hl1
    obtain ⟨a, b, ha_eq, hb_eq⟩ := exists_pow_of_mul_eq_pow_nat hcop' hfac
    have ha_pos : 0 < a := by
      by_contra h; push Not at h
      have : a = 0 := by omega
      rw [this, zero_pow hr0] at ha_eq; omega
    have hb_pos : 0 < b := by
      by_contra h; push Not at h
      have : b = 0 := by omega
      rw [this, zero_pow hr0] at hb_eq
      omega
    have hab_cop : a.Coprime b :=
      (Nat.coprime_pow_right_iff (n := r) (by omega) a b).mp
        ((Nat.coprime_pow_left_iff (n := r) (by omega) a (b ^ r)).mp (by rw [← ha_eq, ← hb_eq]; exact hcop'))
    have ha3 : ¬ 3 ∣ a := fun h => h3 (by rw [ha_eq]; exact dvd_pow h hr0)
    have hb3 : ¬ 3 ∣ b := by
      intro h3b
      have h3cof : 3 ∣ u ^ 2 + v ^ 2 - u * v := by rw [hb_eq]; exact dvd_pow h3b hr0
      have h1 : (u + v) ^ 2 = (u ^ 2 + v ^ 2 - u * v) + 3 * (u * v) := by
        zify [hle]; ring
      have h3sq : 3 ∣ (u + v) ^ 2 := by rw [h1]; exact dvd_add h3cof ⟨u * v, rfl⟩
      exact h3 (Nat.prime_three.dvd_of_dvd_pow h3sq)
    have hb_odd : b % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
      · exfalso; have : (u ^ 2 + v ^ 2 - u * v) % 2 = 0 := by
          rw [hb_eq, Nat.pow_mod, h0, zero_pow hr0]; rfl
        omega
      · exact h1
    have hq6 : ∀ q : ℕ, q.Prime → q ∣ b → 6 ∣ q - 1 := by
      intro q hqp hqb
      have hqne3 : q ≠ 3 := by intro h; subst h; exact hb3 hqb
      have hqcof : q ∣ u ^ 2 + v ^ 2 - u * v := by rw [hb_eq]; exact dvd_pow hqb hr0
      exact six_dvd_sub_one_of_dvd_cubic_cofactor huv hqp hqne3 hqcof hle
    refine ⟨h3, a, b, ha_pos, hb_pos, hab_cop, ha3, hb3, hb_odd, hq6, ha_eq, ?_, ?_⟩
    · have hsub := Nat.sub_add_cancel hle; rw [hb_eq] at hsub; linarith
    · zify
      have h1 : (b : ℤ) ^ r = (u : ℤ) ^ 2 + (v : ℤ) ^ 2 - (u : ℤ) * v := by
        have h' : u ^ 2 + v ^ 2 = u * v + b ^ r := by
          have hsub := Nat.sub_add_cancel hle; rw [hb_eq] at hsub; linarith
        have hZ' : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 = (u : ℤ) * v + (b : ℤ) ^ r := by exact_mod_cast h'
        linarith
      have h2 : (a : ℤ) ^ r = (u : ℤ) + v := by exact_mod_cast ha_eq.symm
      have hpow2r : (a : ℤ) ^ (2 * r) = ((a : ℤ) ^ r) ^ 2 := by
        rw [mul_comm, pow_mul]
      rw [sq_abs, hpow2r, h2, h1]
      ring
