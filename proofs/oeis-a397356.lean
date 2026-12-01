import OMAStatements.S_oeis_a397356
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic

namespace OMA.P_oeis_a397356

open OMA.S_oeis_a397356 PowerSeries Finset

private lemma z2_add (x : ZMod 2) : x + x = 0 := by revert x; decide
private lemma z2_eq {x y : ZMod 2} (h : x + y = 0) : x = y := by revert x y h; decide

private lemma odd_z2 (z : ℤ) : Odd z ↔ (z : ZMod 2) = 1 := by
  rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨fun ⟨m, h⟩ => by omega, fun h => ?_⟩
    push_cast at h; rw [z2_add] at h; exact absurd h (by decide)
  · refine ⟨fun _ => ?_, fun _ => ⟨k, rfl⟩⟩
    push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]

private lemma ps_two : (2 : PowerSeries (ZMod 2)) = 0 := by
  rw [← map_ofNat C, show (2 : ZMod 2) = 0 by decide, map_zero]

private lemma ps_add_self (f : PowerSeries (ZMod 2)) : f + f = 0 := by
  rw [← two_mul, ps_two, zero_mul]

private lemma ps_add_sq (f g : PowerSeries (ZMod 2)) : (f + g) ^ 2 = f ^ 2 + g ^ 2 := by
  calc (f + g) ^ 2 = f ^ 2 + 2 * (f * g) + g ^ 2 := by ring
    _ = f ^ 2 + g ^ 2 := by rw [ps_two]; ring

private lemma coeff_sq (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (f ^ 2) = if Even n then coeff (n / 2) f else 0 := by
  induction n using Nat.strong_induction_on generalizing f with | _ n ih =>
  let g : PowerSeries (ZMod 2) := mk fun k => coeff (k + 1) f
  have hf : f = C (coeff 0 f) + X * g := by ext (_ | k) <;> simp [g]
  have hf2 : f ^ 2 = C (coeff 0 f ^ 2) + X * (X * g ^ 2) := by
    conv_lhs => rw [hf]
    rw [ps_add_sq, ← map_pow, mul_pow]; ring
  rcases n with _ | _ | m
  · simp [hf2]
  · simp [hf2]
  · rw [hf2, map_add, coeff_C, if_neg (by omega), zero_add, coeff_succ_X_mul, coeff_succ_X_mul,
      ih m (by omega) g]
    have hev : Even (m + 2) ↔ Even m := ⟨fun ⟨k, h⟩ => ⟨k - 1, by omega⟩, fun ⟨k, h⟩ => ⟨k + 1, by omega⟩⟩
    by_cases hm : Even m <;> simp [hev, hm, g, show (m + 2) / 2 = m / 2 + 1 by omega]

private noncomputable def C0 : PowerSeries (ZMod 2) :=
  letI := Classical.decPred fun n : ℕ => ∃ k : ℕ, n + 1 = 2 ^ k
  mk fun n => if ∃ k : ℕ, n + 1 = 2 ^ k then 1 else 0

private noncomputable def B0 : PowerSeries (ZMod 2) := 1 + X * C0

private lemma C0_quad : C0 = 1 + X * C0 ^ 2 := by
  classical
  ext (_ | m)
  · simp [C0]; exact ⟨0, rfl⟩
  · rw [map_add, coeff_one, if_neg (by omega), zero_add, coeff_succ_X_mul, coeff_sq]
    by_cases hm : Even m
    · rcases hm with ⟨j, rfl⟩
      have hiff : (∃ k, j + j + 1 + 1 = 2 ^ k) ↔ ∃ k, (j + j) / 2 + 1 = 2 ^ k := by
        constructor
        · rintro ⟨_ | k, hk⟩; · omega
          · rw [pow_succ'] at hk; exact ⟨k, by omega⟩
        · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [pow_succ']; omega⟩
      rw [if_pos ⟨j, rfl⟩]; dsimp [C0]; rw [coeff_mk, coeff_mk]
      by_cases h : ∃ k, j + j + 1 + 1 = 2 ^ k
      · rw [if_pos h, if_pos (hiff.1 h)]
      · rw [if_neg h, if_neg (mt hiff.2 h)]
    · have hnot : ¬∃ k, m + 1 + 1 = 2 ^ k := by
        rintro ⟨_ | k, hk⟩; · omega
        · exact hm ⟨2 ^ k - 1, by rw [pow_succ'] at hk; have := Nat.one_le_two_pow (n := k); omega⟩
      rw [if_neg hm]; dsimp [C0]; rw [coeff_mk, if_neg hnot]

private lemma C0_mul_B0 : C0 * B0 = 1 := by
  calc C0 * B0 = C0 + X * C0 ^ 2 := by rw [B0]; ring
    _ = (1 + X * C0 ^ 2) + X * C0 ^ 2 := congrArg (· + X * C0 ^ 2) C0_quad
    _ = 1 := by rw [add_assoc, ps_add_self, add_zero]

private lemma B0_sq : B0 ^ 2 = B0 + X := by
  have hC : X * C0 ^ 2 = C0 + 1 := by
    calc X * C0 ^ 2 = 1 + X * C0 ^ 2 + 1 := by rw [add_right_comm, ps_add_self, zero_add]
      _ = C0 + 1 := by rw [← C0_quad]
  calc B0 ^ 2 = 1 + X * (X * C0 ^ 2) := by rw [B0, ps_add_sq, mul_pow, one_pow]; ring
    _ = B0 + X := by rw [hC, B0]; ring

private lemma diag (n : ℕ) : coeff n (B0 ^ (n + 1)) = if n = 0 then 1 else 0 := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  rcases n with _ | m
  · simp [B0]
  rcases Nat.even_or_odd' (m + 1) with ⟨k, hk | hk⟩
  · have h1 : B0 ^ (m + 1 + 1) = (B0 ^ (k + 1)) ^ 2 + X * (B0 ^ k) ^ 2 := by
      calc B0 ^ (m + 1 + 1) = B0 * B0 ^ (2 * k) := by rw [hk, pow_succ']
        _ = (B0 ^ 2 + X) * B0 ^ (2 * k) := by rw [B0_sq, add_assoc, ps_add_self, add_zero]
        _ = (B0 ^ (k + 1)) ^ 2 + X * (B0 ^ k) ^ 2 := by ring
    rw [if_neg (by omega), h1, map_add, coeff_sq, if_pos ⟨k, by omega⟩,
      show (m + 1) / 2 = k by omega, ih k (by omega), if_neg (by omega), zero_add,
      coeff_succ_X_mul, coeff_sq, if_neg (by rw [Nat.even_iff]; omega)]
  · rw [if_neg (by omega), show m + 1 + 1 = (k + 1) * 2 by omega, pow_mul,
      coeff_sq, if_neg (by rw [Nat.even_iff]; omega)]

private lemma coeff_B0_pow (k : ℕ) : ∀ n, coeff n (B0 ^ (k + n + 1)) = (k.choose n : ZMod 2) := by
  induction k with
  | zero => intro n; rw [zero_add, diag]; cases n <;> simp
  | succ k ih =>
    rintro (_ | n)
    · simp [coeff_zero_eq_constantCoeff, show constantCoeff B0 = 1 by simp [B0]]
    · have h : B0 ^ (k + 1 + (n + 1) + 1) = B0 ^ (k + (n + 1) + 1) + X * B0 ^ (k + n + 1) := by
        calc B0 ^ (k + 1 + (n + 1) + 1) = B0 ^ 2 * B0 ^ (k + n + 1) := by
              rw [← pow_add, show 2 + (k + n + 1) = k + 1 + (n + 1) + 1 by omega]
          _ = B0 ^ (k + (n + 1) + 1) + X * B0 ^ (k + n + 1) := by
              rw [B0_sq, add_mul, ← pow_succ', show k + n + 1 + 1 = k + (n + 1) + 1 by omega]
      rw [h, map_add, coeff_succ_X_mul, ih (n + 1), ih n, Nat.choose_succ_succ, Nat.cast_add, add_comm]

private lemma choose_even_of_bit {v M K : ℕ} (hK : K / 2 ^ v % 2 = 1) (hM : M / 2 ^ v % 2 = 0) :
    (M.choose K : ZMod 2) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  induction v generalizing M K with
  | zero =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := M) (k := K)
    simp only [pow_zero, Nat.div_one] at hK hM
    change M.choose K % 2 = _ at h; rw [hM, hK] at h; simp at h
    rw [← ZMod.natCast_mod, h]; rfl
  | succ v ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := M) (k := K)
    have h0 := (ZMod.natCast_eq_zero_iff _ 2).1 <| ih
      (by rwa [Nat.div_div_eq_div_mul, ← pow_succ']) (by rwa [Nat.div_div_eq_div_mul, ← pow_succ'])
    change M.choose K % 2 = _ at h
    rw [Nat.mul_mod, Nat.mod_eq_zero_of_dvd h0, mul_zero] at h
    rw [← ZMod.natCast_mod, h]; rfl

private lemma choose_nsq_even (k : ℕ) (hk : 1 ≤ k) : ((k * k + k - 2).choose k : ZMod 2) = 0 := by
  have hex m (hm : 1 ≤ m) : ∃ v u, m = 2 ^ v * (2 * u + 1) := by
    induction m using Nat.strong_induction_on with | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · obtain ⟨v, u, h⟩ := ih j (by omega) (by omega)
      exact ⟨v + 1, u, by rw [pow_succ', mul_assoc, ← h]⟩
    · exact ⟨0, j, by simp⟩
  obtain ⟨v, u, rfl⟩ := hex k hk
  refine choose_even_of_bit (v := v) (by rw [Nat.mul_div_cancel_left _ (by positivity)]; omega) ?_
  rcases v with _ | w
  · simp only [pow_zero, one_mul, Nat.div_one]
    have : (2 * u + 1) * (2 * u + 1) + (2 * u + 1) = 2 * (2 * u * u + 3 * u + 1) := by ring
    omega
  · have hp : 2 ≤ 2 ^ (w + 1) := by rw [pow_succ']; have := Nat.one_le_two_pow (n := w); omega
    have h1 : 2 ^ (w + 1) * (2 * u + 1) * (2 ^ (w + 1) * (2 * u + 1)) + 2 ^ (w + 1) * (2 * u + 1) =
        2 ^ (w + 1) * (2 * (2 ^ w * (2 * u + 1) ^ 2 + u)) + 2 ^ (w + 1) := by rw [pow_succ']; ring
    rw [show 2 ^ (w + 1) * (2 * u + 1) * (2 ^ (w + 1) * (2 * u + 1)) + 2 ^ (w + 1) * (2 * u + 1) - 2 =
        2 ^ (w + 1) * (2 * (2 ^ w * (2 * u + 1) ^ 2 + u)) + (2 ^ (w + 1) - 2) by omega,
      Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (by omega)]; omega

private lemma coeff_pow_diff {f g : PowerSeries (ZMod 2)} {n : ℕ}
    (hf0 : constantCoeff f = 1) (hg0 : constantCoeff g = 1)
    (hag : ∀ j < n, coeff j f = coeff j g) (k : ℕ) :
    coeff n (f ^ k) + coeff n (g ^ k) = (k : ZMod 2) * (coeff n f + coeff n g) := by
  have hp (r) : ∀ j < n, coeff j (f ^ r) = coeff j (g ^ r) := by
    induction r with
    | zero => intro _ _; rfl
    | succ r ih =>
      intro j hj; rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
      exact sum_congr rfl fun ⟨a, b⟩ h => by rw [mem_antidiagonal] at h; rw [ih a (by omega), hag b (by omega)]
  induction k with
  | zero => simp [z2_add]
  | succ k ih =>
    rcases n with _ | m
    · simp [coeff_zero_eq_constantCoeff, hf0, hg0, z2_add]
    · have sp (h : PowerSeries (ZMod 2)) (hh : constantCoeff h = 1) :
          coeff (m + 1) (h ^ (k + 1)) =
            (∑ i ∈ range m, coeff (i + 1) (h ^ k) * coeff (m - i) h) + coeff (m + 1) h + coeff (m + 1) (h ^ k) := by
        rw [pow_succ, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (h ^ k) * coeff j h),
          sum_range_succ, sum_range_succ']
        simp [coeff_zero_eq_constantCoeff, hh]
      have hm : ∑ i ∈ range m, coeff (i + 1) (f ^ k) * coeff (m - i) f =
          ∑ i ∈ range m, coeff (i + 1) (g ^ k) * coeff (m - i) g :=
        sum_congr rfl fun i hi => by rw [mem_range] at hi; rw [hp k _ (by omega), hag _ (by omega)]
      rw [sp f hf0, sp g hg0, hm, Nat.cast_add, Nat.cast_one]
      linear_combination ih + z2_add (∑ i ∈ range m, coeff (i + 1) (g ^ k) * coeff (m - i) g)

private theorem full : type_of% @OMA.S_oeis_a397356.main := by
  classical
  intro A hA0 hA1 hEq
  let φ := PowerSeries.map (Int.castRingHom (ZMod 2))
  have hAB : A * Ring.inverse A = 1 :=
    Ring.mul_inverse_cancel A (isUnit_iff_constantCoeff.2 (by rw [hA0]; exact isUnit_one))
  set a2 := φ A; set b2 := φ (Ring.inverse A)
  have ha2b2 : a2 * b2 = 1 := by simpa using congrArg φ hAB
  have ha0 : constantCoeff a2 = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff, hA0, map_one]
  have hb0 : constantCoeff b2 = 1 := by simpa [ha0] using congrArg constantCoeff ha2b2
  have hb1 : coeff 1 b2 = 1 := by
    have h1 := congrArg (coeff 1) ha2b2
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i a2 * coeff j b2),
      sum_range_succ, sum_range_succ, sum_range_zero] at h1
    have ha1 : coeff 1 a2 = 1 := by rw [coeff_map, hA1, map_one]
    simp only [Nat.sub_zero, Nat.sub_self, coeff_zero_eq_constantCoeff, ha0, ha1, hb0, coeff_one,
      one_mul, mul_one, zero_add, show (1 : ℕ) ≠ 0 by omega, if_false] at h1
    exact z2_eq h1
  have hbB : b2 = B0 := by
    ext n; induction n using Nat.strong_induction_on with | _ n ih =>
    rcases n with _ | _ | n'
    · simp [coeff_zero_eq_constantCoeff, hb0, B0]
    · rw [hb1]; simp [B0, C0]; exact ⟨0, rfl⟩
    · set m := n' + 2
      have hm2 : m + 2 ≤ m ^ 2 := by dsimp [m]; nlinarith
      have hB0eq : coeff m (B0 ^ (m ^ 2)) = coeff m (B0 ^ (m ^ 2 - 1)) := by
        have e1 : coeff m (B0 ^ (m ^ 2)) = ((m ^ 2 - m - 1).choose m : ZMod 2) := by
          rw [← coeff_B0_pow (m ^ 2 - m - 1) m]; congr 2; omega
        have e2 : coeff m (B0 ^ (m ^ 2 - 1)) = ((m ^ 2 - m - 2).choose m : ZMod 2) := by
          rw [← coeff_B0_pow (m ^ 2 - m - 2) m]; congr 2; omega
        have e3 : (m ^ 2 - m - 1).choose m = (m ^ 2 - m - 2).choose (m - 1) + (m ^ 2 - m - 2).choose m := by
          have := Nat.choose_succ_succ (m ^ 2 - m - 2) (m - 1)
          simp only [Nat.succ_eq_add_one] at this
          rwa [show m ^ 2 - m - 2 + 1 = m ^ 2 - m - 1 by omega, show m - 1 + 1 = m by omega] at this
        have hz : ((m ^ 2 - m - 2).choose (m - 1) : ZMod 2) = 0 := by
          rw [show m ^ 2 - m - 2 = (m - 1) * (m - 1) + (m - 1) - 2 by
            have : (m - 1 + 1) ^ 2 = (m - 1) * (m - 1) + 2 * (m - 1) + 1 := by ring
            rw [Nat.sub_add_cancel (by omega)] at this; omega]
          exact choose_nsq_even (m - 1) (by omega)
        rw [e1, e2, e3, Nat.cast_add, hz, zero_add]
      have hb2eq : coeff m (b2 ^ (m ^ 2)) = coeff m (b2 ^ (m ^ 2 - 1)) := by
        have h := congrArg (Int.castRingHom (ZMod 2)) (hEq m (by omega))
        simpa only [b2, φ, ← coeff_map, map_pow] using h
      have h1 := coeff_pow_diff hb0 (by simp [B0]) ih (m ^ 2)
      have h2 := coeff_pow_diff hb0 (by simp [B0]) ih (m ^ 2 - 1)
      refine z2_eq ?_
      have hp : ((m ^ 2 : ℕ) : ZMod 2) + ((m ^ 2 - 1 : ℕ) : ZMod 2) = 1 := by
        conv_lhs => rw [show m ^ 2 = (m ^ 2 - 1) + 1 by omega]
        push_cast; rw [add_right_comm, z2_add, zero_add]
      calc coeff m b2 + coeff m B0
          = (((m ^ 2 : ℕ) : ZMod 2) + ((m ^ 2 - 1 : ℕ) : ZMod 2)) * (coeff m b2 + coeff m B0) := by rw [hp, one_mul]
        _ = (coeff m (b2 ^ (m ^ 2 - 1)) + coeff m (B0 ^ (m ^ 2 - 1))) +
              (coeff m (b2 ^ (m ^ 2 - 1)) + coeff m (B0 ^ (m ^ 2 - 1))) := by
            rw [add_mul, ← h1, ← h2, hb2eq, hB0eq]
        _ = 0 := z2_add _
  have haC : a2 = C0 := by
    calc a2 = a2 * (B0 * C0) := by rw [mul_comm B0, C0_mul_B0, mul_one]
      _ = C0 := by rw [← hbB, ← mul_assoc, ha2b2, one_mul]
  intro n; rw [odd_z2]
  have hc : ((coeff n A : ℤ) : ZMod 2) = coeff n C0 := by rw [← haC, coeff_map]; rfl
  rw [hc]; dsimp [C0]; rw [coeff_mk]; split_ifs with h <;> simp [h]

end OMA.P_oeis_a397356

theorem OMA.solution : type_of% @OMA.S_oeis_a397356.main := OMA.P_oeis_a397356.full
