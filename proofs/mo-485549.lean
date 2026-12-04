import OMAStatements.S_mo_485549
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Tactic

open OMA.S_mo_485549 Filter
open scoped Topology
namespace D7Digits485549
noncomputable section

def seven : ℕ → Fin 10 := fun _ => ⟨7, by decide⟩

lemma seven_sum : Real.ofDigits seven = (7 : ℝ)/9 := by
  change (∑' j : ℕ, (7 : ℝ)*((10 : ℝ)^(j+1))⁻¹) = _
  have he : ∀ j : ℕ, (7 : ℝ)*((10 : ℝ)^(j+1))⁻¹ =
      (7/10 : ℝ)*((10 : ℝ)⁻¹)^j := by
    intro j
    rw [pow_succ, mul_inv, ← inv_pow]
    ring
  simp_rw [he]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : 0 ≤ (10 : ℝ)⁻¹)
    (by norm_num : (10 : ℝ)⁻¹ < 1)]
  norm_num

lemma bounded_sum (d : ℕ → Fin 10) (hd : ∀ j, (d j).val ≤ 7) :
    Real.ofDigits d ≤ (7 : ℝ)/9 := by
  rw [← seven_sum]
  unfold Real.ofDigits
  apply Summable.tsum_mono Real.summable_ofDigitsTerm Real.summable_ofDigitsTerm
  intro j
  change ((d j).val : ℝ)*((10 : ℝ)^(j+1))⁻¹ ≤ (7 : ℝ)*((10 : ℝ)^(j+1))⁻¹
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd j) (by positivity)

def pref (d : ℕ → Fin 10) : ℕ → ℕ
  | 0 => 0
  | m+1 => 10*pref d m+(d m).val

lemma prefix_scaled (d : ℕ → Fin 10) (m : ℕ) :
    (10 : ℝ)^m * ∑ j ∈ Finset.range m, Real.ofDigitsTerm d j = (pref d m : ℝ) := by
  induction m with
  | zero => simp [pref]
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    have he : (10 : ℝ)^(m+1)*Real.ofDigitsTerm d m = ((d m).val : ℝ) := by
      unfold Real.ofDigitsTerm
      field_simp <;> ring
    rw [he]
    calc
      _ = 10*((10 : ℝ)^m * ∑ j ∈ Finset.range m, Real.ofDigitsTerm d j)+((d m).val : ℝ) := by
        rw [pow_succ]
        ring
      _ = (pref d (m+1) : ℝ) := by rw [ih]; simp only [pref, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

lemma expansion (d : ℕ → Fin 10) (m : ℕ) :
    Real.ofDigits d*(10 : ℝ)^m = (pref d m : ℝ)+Real.ofDigits (fun j => d (j+m)) := by
  calc
    _ = (10 : ℝ)^m*Real.ofDigits d := mul_comm _ _
    _ = _ := by
      rw [Real.ofDigits_eq_sum_add_ofDigits d m, mul_add, prefix_scaled, ← mul_assoc]
      change (pref d m : ℝ)+((10 : ℝ)^m*((10 : ℝ)^m)⁻¹)*Real.ofDigits (fun j => d (j+m)) = _
      rw [mul_inv_cancel₀ (by positivity), one_mul]

lemma floor_expansion (d : ℕ → Fin 10) (hd : ∀ j, (d j).val ≤ 7) (m : ℕ) :
    ⌊Real.ofDigits d*(10 : ℝ)^m⌋ = (pref d m : ℤ) := by
  apply Int.floor_eq_iff.mpr
  rw [expansion]
  have hl := Real.ofDigits_nonneg (fun j => d (j+m))
  have hu := bounded_sum (fun j => d (j+m)) (fun j => hd (j+m))
  constructor <;> push_cast <;> linarith

lemma pref_mod (d : ℕ → Fin 10) (m : ℕ) : pref d (m+1)%10 = (d m).val := by
  simp only [pref, Nat.add_mod, Nat.mul_mod, Nat.mod_self, zero_mul, Nat.zero_mod,
    zero_add, Nat.mod_eq_of_lt (d m).isLt]

lemma digit_prefix (d : ℕ → Fin 10) (hd : ∀ j, (d j).val ≤ 7) (n i : ℕ) :
    OMA.S_mo_485549.digit (10^n) (Real.ofDigits d) i = pref d (n*(i+1))%(10^n) := by
  unfold OMA.S_mo_485549.digit
  have he : (((10^n : ℕ) : ℝ))^(i+1) = (10 : ℝ)^(n*(i+1)) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  rw [he, floor_expansion d hd]
  simp

lemma digit_ne_last (d : ℕ → Fin 10) (hd : ∀ j, (d j).val ≤ 7)
    (n : ℕ) (hn : 1 ≤ n) (i : ℕ) :
    OMA.S_mo_485549.digit (10^n) (Real.ofDigits d) i ≠ 10^n-1 := by
  intro he
  rw [digit_prefix d hd] at he
  have hb : 0 < 10^n := by positivity
  have hdvd : 10 ∣ 10^n := by
    have hh : n = (n-1)+1 := by omega
    rw [hh,pow_succ]
    exact dvd_mul_left _ _
  have hm : 10^n%10 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hlast : (10^n-1)%10 = 9 := by omega
  have hpos : 0 < n*(i+1) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨m,hme⟩ := Nat.exists_eq_add_one_of_ne_zero (ne_of_gt hpos)
  have hsmall : pref d (n*(i+1))%10 ≤ 7 := by rw [hme,pref_mod]; exact hd m
  have hh := congrArg (fun k : ℕ => k%10) he
  rw [Nat.mod_mod_of_dvd _ hdvd, hlast] at hh
  omega

lemma not_normal (d : ℕ → Fin 10) (hd : ∀ j, (d j).val ≤ 7)
    (n : ℕ) (hn : 1 ≤ n) : ¬ IsNormalIn (10^n) (Real.ofDigits d) := by
  classical
  intro h
  have hb : 0 < 10^n := by positivity
  have hw : ∀ _t : Fin 1, 10^n-1 < 10^n := by intro t; omega
  have hl := h 1 (fun _ => 10^n-1) hw
  have hf : ∀ N : ℕ, (Finset.range N).filter
      (fun i => ∀ t : Fin 1, OMA.S_mo_485549.digit (10^n) (Real.ofDigits d) (i+t) = 10^n-1) = ∅ := by
    intro N
    apply Finset.filter_eq_empty_iff.mpr
    intro i hi hh
    apply digit_ne_last d hd n hn i
    simpa using hh 0
  simp_rw [hf, Finset.card_empty, Nat.cast_zero, zero_div, pow_one] at hl
  have he : (0 : ℝ) = 1/((10^n : ℕ) : ℝ) := tendsto_nhds_unique tendsto_const_nhds hl
  have hp : (0 : ℝ) < 1/((10^n : ℕ) : ℝ) := by positivity
  linarith

lemma dig_bound (j : ℕ) : OMA.S_mo_485549.dig j ≤ 7 := by
  unfold OMA.S_mo_485549.dig
  split_ifs <;> omega

lemma root : ∀ n : ℕ, 1 ≤ n → ¬ IsNormalIn (10^n) x := by
  intro n hn
  let d : ℕ → Fin 10 := fun j => ⟨OMA.S_mo_485549.dig j, by have := dig_bound j; omega⟩
  have hx : Real.ofDigits d = x := by
    unfold Real.ofDigits Real.ofDigitsTerm OMA.S_mo_485549.x
    apply tsum_congr
    intro j
    change (OMA.S_mo_485549.dig j : ℝ)*((10 : ℝ)^(j+1))⁻¹ =
      (OMA.S_mo_485549.dig j : ℝ)/(10 : ℝ)^(j+1)
    rw [div_eq_mul_inv]
  have hh := not_normal d (fun j => dig_bound j) n hn
  simpa only [hx] using hh

end
end D7Digits485549

theorem OMA.solution : type_of% @OMA.S_mo_485549.main := D7Digits485549.root
