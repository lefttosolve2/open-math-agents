import OMAStatements.S_mo_296529
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.LinearCombination

-- Problem: Deciding when certain elements of L[[x]], coming from recursions, are algebraic
-- over L(x) (MathOverflow 296529)
-- Credit: @yhay81
-- With T = ∑_{b ∈ B} x^b and E = expand 4: J + J^2 = x E(T) (the even elements of S cancel
-- against J^2 = ∑_{n ∈ S} x^(2n)), T = (1 + x) E(T), and (1 + x)^4 = 1 + x^4 in
-- characteristic 2, so V = T^3 (1 + x) satisfies V = E(V), V(0) = 1, hence V = 1.

namespace OMA.P296529

open PowerSeries OMA.S_mo_296529

abbrev R := PowerSeries (ZMod 2)

theorem two_eq_zero : (2 : R) = 0 := by
  have : (2 : R) = C (2 : ZMod 2) := (map_ofNat C 2).symm
  rw [this, show (2 : ZMod 2) = 0 from rfl, map_zero]

theorem add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

theorem sq_eq_expand (f : R) : f ^ 2 = expand 2 two_ne_zero f := by
  ext n
  rw [pow_two, coeff_mul_eq_coeff_trunc_mul_trunc f f (Nat.lt_succ_self n),
    ← Polynomial.coe_mul, ← pow_two]
  have hp : (trunc (n + 1) f) ^ 2 = Polynomial.expand (ZMod 2) 2 (trunc (n + 1) f) := by
    have := Polynomial.map_frobenius_expand 2 (trunc (n + 1) f)
    rw [ZMod.frobenius_zmod, Polynomial.map_id] at this
    exact this.symm
  rw [hp, Polynomial.coeff_coe, Polynomial.coeff_expand two_pos, coeff_expand]
  split_ifs with h
  · rw [coeff_trunc, if_pos]; omega
  · rfl

theorem B_step (n : ℕ) (hn : 0 < n) : n ∈ B ↔ n % 4 ≤ 1 ∧ n / 4 ∈ B := by
  simp only [B, Set.mem_setOf_eq]
  rw [Nat.digits_def' (by norm_num) hn, List.forall_mem_cons]

theorem zero_mem_B : 0 ∈ B := by
  simp [B]

open Classical in
noncomputable def t (n : ℕ) : ZMod 2 := if n ∈ B then 1 else 0

theorem t_mod (n : ℕ) : t n = if n % 4 ≤ 1 then t (n / 4) else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · unfold t
    rw [B_step n hn]
    by_cases h : n % 4 ≤ 1
    · rw [if_pos h]
      by_cases hb : n / 4 ∈ B
      · rw [if_pos ⟨h, hb⟩, if_pos hb]
      · rw [if_neg (fun x => hb x.2), if_neg hb]
    · rw [if_neg h, if_neg (fun x => h x.1)]

theorem t_zero : t 0 = 1 := by
  simp [t, zero_mem_B]

noncomputable def T : R := PowerSeries.mk t

theorem T_eq : T = (1 + X) * expand 4 (by norm_num) T := by
  ext n
  rw [add_mul, one_mul, map_add]
  rcases n with _ | n
  · simp [T, coeff_expand]
  · rw [coeff_succ_X_mul, coeff_expand, coeff_expand]
    simp only [T, coeff_mk]
    rw [t_mod (n + 1)]
    have h4 : (n + 1) % 4 = 0 ∨ (n + 1) % 4 = 1 ∨ (n + 1) % 4 = 2 ∨ (n + 1) % 4 = 3 := by
      omega
    rcases h4 with h | h | h | h
    · have d1 : 4 ∣ n + 1 := Nat.dvd_of_mod_eq_zero h
      have d2 : ¬ 4 ∣ n := by omega
      simp [h, d1, d2]
    · have d1 : ¬ 4 ∣ n + 1 := by omega
      have d2 : 4 ∣ n := by omega
      have e : (n + 1) / 4 = n / 4 := by omega
      simp [h, d1, d2, e]
    · have d1 : ¬ 4 ∣ n + 1 := by omega
      have d2 : ¬ 4 ∣ n := by omega
      simp [h, d1, d2]
    · have d1 : ¬ 4 ∣ n + 1 := by omega
      have d2 : ¬ 4 ∣ n := by omega
      simp [h, d1, d2]

theorem zero_mem_S : 0 ∈ S := Or.inl rfl

theorem S_even (n : ℕ) (hn : 0 < n) (he : n % 2 = 0) : n ∈ S ↔ n / 2 ∈ S := by
  constructor
  · rintro (h | ⟨a, b, hb, rfl⟩)
    · omega
    · rcases a with _ | a
      · simp at he; omega
      · right
        refine ⟨a, b, hb, ?_⟩
        rw [pow_succ]
        have : 2 ^ a * 2 * (1 + 4 * b) = 2 * (2 ^ a * (1 + 4 * b)) := by ring
        rw [this]; omega
  · rintro (h | ⟨a, b, hb, h⟩)
    · omega
    · right
      refine ⟨a + 1, b, hb, ?_⟩
      rw [pow_succ]
      have : 2 ^ a * 2 * (1 + 4 * b) = 2 * (2 ^ a * (1 + 4 * b)) := by ring
      rw [this]; omega

theorem S_odd (n : ℕ) (ho : n % 2 = 1) : n ∈ S ↔ n % 4 = 1 ∧ n / 4 ∈ B := by
  constructor
  · rintro (h | ⟨a, b, hb, rfl⟩)
    · omega
    · rcases a with _ | a
      · simp only [pow_zero, one_mul]
        refine ⟨by omega, ?_⟩
        have : (1 + 4 * b) / 4 = b := by omega
        rw [this]; exact hb
      · exfalso
        rw [pow_succ] at ho
        have : 2 ^ a * 2 * (1 + 4 * b) = 2 * (2 ^ a * (1 + 4 * b)) := by ring
        rw [this] at ho; omega
  · rintro ⟨h1, h2⟩
    right
    exact ⟨0, n / 4, h2, by simp only [pow_zero, one_mul]; omega⟩

theorem J_add : J + J ^ 2 = X * expand 4 (by norm_num) T := by
  rw [sq_eq_expand J]
  ext n
  rw [map_add]
  rcases n with _ | n
  · simp [J, coeff_expand, zero_mem_S, add_self]
  · rw [coeff_succ_X_mul, coeff_expand, coeff_expand]
    simp only [J, T, coeff_mk, t]
    rcases Nat.mod_two_eq_zero_or_one (n + 1) with h | h
    · have d1 : 2 ∣ n + 1 := Nat.dvd_of_mod_eq_zero h
      have d2 : ¬ 4 ∣ n := by omega
      rw [if_pos d1, if_neg d2]
      have := S_even (n + 1) (by omega) h
      by_cases hs : n + 1 ∈ S
      · rw [if_pos hs, if_pos (this.1 hs)]; rfl
      · rw [if_neg hs, if_neg (fun h' => hs (this.2 h'))]; rfl
    · have d1 : ¬ 2 ∣ n + 1 := by omega
      rw [if_neg d1, add_zero]
      have := S_odd (n + 1) h
      by_cases h4 : 4 ∣ n
      · have e : (n + 1) / 4 = n / 4 := by omega
        have m1 : (n + 1) % 4 = 1 := by omega
        rw [if_pos h4]
        by_cases hb : n / 4 ∈ B
        · rw [if_pos hb, if_pos (this.2 ⟨m1, e ▸ hb⟩)]
        · rw [if_neg hb, if_neg (fun h' => hb (e ▸ (this.1 h').2))]
      · rw [if_neg h4, if_neg (fun h' => h4 (by have := (this.1 h').1; omega))]

theorem V_eq_one (V : R) (hV : V = expand 4 (by norm_num) V) (h0 : coeff 0 V = 1) : V = 1 := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [h0, coeff_zero_eq_constantCoeff, map_one]
    · have e1 : coeff n (1 : R) = 0 := by rw [coeff_one, if_neg (by omega)]
      rw [e1, hV, coeff_expand]
      split_ifs with h
      · have hlt : n / 4 < n := Nat.div_lt_self hn (by norm_num)
        have hpos : n / 4 ≠ 0 := by omega
        have := ih (n / 4) hlt
        rw [this, coeff_one, if_neg hpos]
      · rfl

theorem sol : (J + J ^ 2) ^ 3 * (1 + PowerSeries.X ^ 4) = PowerSeries.X ^ 3 := by
  have h2 := two_eq_zero
  have h4 : (1 + X : R) ^ 4 = 1 + X ^ 4 := by
    linear_combination (2 * X + 3 * X ^ 2 + 2 * X ^ 3 : R) * h2
  set E := (expand 4 (by norm_num) : R →ₐ[ZMod 2] R) with hE
  have hEX : E (1 + X) = 1 + X ^ 4 := by
    rw [map_add, map_one, hE, expand_X]
  have hV : T ^ 3 * (1 + X) = E (T ^ 3 * (1 + X)) := by
    conv_lhs => rw [T_eq]
    rw [map_mul, map_pow, hEX, ← h4]
    ring
  have h0 : coeff 0 (T ^ 3 * (1 + X)) = 1 := by
    rw [coeff_zero_eq_constantCoeff, map_mul, map_pow, map_add, map_one, constantCoeff_X,
      ← coeff_zero_eq_constantCoeff]
    simp [T, t_zero]
  have hV1 := V_eq_one _ hV h0
  rw [J_add, mul_pow, ← hEX, ← map_pow, mul_assoc, ← map_mul, hV1, map_one, mul_one]

end OMA.P296529

theorem OMA.solution : type_of% @OMA.S_mo_296529.main := OMA.P296529.sol
