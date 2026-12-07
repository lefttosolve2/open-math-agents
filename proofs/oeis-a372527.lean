import OMAStatements.S_oeis_a372527
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Data.ZMod.Basic

namespace A372527
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

private lemma coeff_comp {R : Type*} [CommRing R] (a f : R⟦X⟧) (ha : constantCoeff a = 0) (n : ℕ) :
    coeff n (subst a f) = ∑ j ∈ range (n + 1), coeff j f * coeff n (a ^ j) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' ha)]
  have hb : Function.support (fun j => coeff j f • coeff n (a ^ j)) ⊆ (range (n + 1) : Set ℕ) := fun j hj => by
    by_contra h
    have lt : n < j := by change j ∉ range (n + 1) at h; simp only [mem_range] at h; omega
    obtain ⟨p, ep⟩ := X_dvd_iff.mpr ha
    exact hj (by change coeff j f • coeff n (a ^ j) = 0; rw [ep, mul_pow, coeff_X_pow_mul', if_neg (by omega), smul_zero])
  rw [finsum_eq_sum_of_support_subset _ hb]; simp only [smul_eq_mul]

private def inner {R : Type*} [CommRing R] (u : R⟦X⟧) := (X : R⟦X⟧) ^ 2 * u ^ 2
private def factor {R : Type*} [CommRing R] (u : R⟦X⟧) := subst (inner u) u * (1 - 2 * X * u)

open Classical in
private def dyadic (n : ℕ) := ∃ k : ℕ, n = 2 ^ k
open Classical in
private def indicator : (ZMod 4)⟦X⟧ := mk fun n => if dyadic n then 1 else 0
private def candidate : (ZMod 4)⟦X⟧ := 1 + 2 * indicator

open Classical in
private lemma candidate_solves : constantCoeff candidate = 1 ∧ candidate * factor candidate = 1 := by
  have four0 : (4 : (ZMod 4)⟦X⟧) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C (R := ZMod 4)) (show (4 : ZMod 4) = 0 by decide)
  have h0 : constantCoeff indicator = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, indicator, coeff_mk, if_neg (by rintro ⟨k, h⟩; have := Nat.two_pow_pos k; omega)]
  have hc1 : constantCoeff candidate = 1 := by simp [candidate, h0]
  refine ⟨hc1, ?_⟩
  have hsq : candidate ^ 2 = 1 := by unfold candidate; linear_combination (indicator + indicator ^ 2) * four0
  have hind : indicator = X + expand 2 (by decide) indicator := by
    ext n; rw [map_add, coeff_X]
    by_cases h : 2 ∣ n
    · obtain ⟨m, rfl⟩ := h
      rw [coeff_expand_mul 2 (by decide)]
      have hd : dyadic (2 * m) ↔ dyadic m :=
        ⟨fun ⟨k, hk⟩ => by cases k with | zero => simp at hk | succ k => exact ⟨k, by rw [pow_succ] at hk; omega⟩,
         fun ⟨k, hk⟩ => ⟨k + 1, by rw [hk]; ring⟩⟩
      simp [indicator, coeff_mk, hd, show 2 * m ≠ 1 by omega, show 1 ≠ 2 * m by omega]
    · rw [coeff_expand_of_not_dvd _ _ _ h]
      have hd : dyadic n ↔ n = 1 :=
        ⟨fun ⟨k, hk⟩ => by cases k with | zero => simpa using hk | succ k => rw [hk, pow_succ] at h; exact (h (dvd_mul_left _ _)).elim,
         fun hn => ⟨0, hn⟩⟩
      simp only [indicator, coeff_mk, hd, add_zero]
  have xi : inner candidate = X ^ 2 := by rw [inner, hsq, mul_one]
  have comp : subst ((X : (ZMod 4)⟦X⟧) ^ 2) candidate = 1 + 2 * expand 2 (by decide) indicator := by
    rw [← expand_apply 2 (by decide)]; simp only [candidate, map_add, map_one, map_mul, map_ofNat]
  rw [factor, xi, comp]; unfold candidate
  let d := expand (R := ZMod 4) 2 (by decide) indicator
  change (1 + 2 * indicator) * ((1 + 2 * d) * (1 - 2 * X * (1 + 2 * indicator))) = 1
  rw [hind]
  have hA : (1 + 2 * (X + d)) * (1 + 2 * d) = 1 + 2 * X := by linear_combination (d + X * d + d ^ 2) * four0
  have hB : 1 - 2 * X * (1 + 2 * (X + d)) = 1 - 2 * X := by linear_combination (-X ^ 2 - X * d) * four0
  rw [← mul_assoc, hA, hB]; linear_combination (-X ^ 2) * four0

private lemma unique_mod4 {u : (ZMod 4)⟦X⟧} (hu1 : constantCoeff u = 1) (hue : u * factor u = 1) :
    u = candidate := by
  have hc := candidate_solves
  have hagree : ∀ n : ℕ, X ^ n ∣ u - candidate := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases hn : n = 0
      · subst n; rw [pow_one, X_dvd_iff, map_sub, hu1, hc.1, sub_self]
      · have hin : X ^ (n + 1) ∣ inner u - inner candidate := by
          have p := mul_dvd_mul (dvd_refl (X : (ZMod 4)⟦X⟧)) (ih.trans (sub_dvd_pow_sub_pow u candidate 2))
          rw [← pow_succ'] at p; exact p.trans ⟨X, by unfold inner; ring⟩
        have h1 : X ^ (n + 1) ∣ subst (inner u) u - subst (inner candidate) u := by
          rw [X_pow_dvd_iff]; intro k hk
          rw [map_sub, sub_eq_zero, coeff_comp _ _ (by simp [inner]), coeff_comp _ _ (by simp [inner])]
          refine sum_congr rfl fun j _ => ?_
          have hj := X_pow_dvd_iff.mp (hin.trans (sub_dvd_pow_sub_pow _ _ j)) k hk
          rw [map_sub, sub_eq_zero] at hj; rw [hj]
        have h2 : X ^ (n + 1) ∣ subst (inner candidate) u - subst (inner candidate) candidate := by
          have hs := HasSubst.of_constantCoeff_zero' (by simp [inner, map_mul, map_pow] : constantCoeff (inner candidate) = 0)
          obtain ⟨w, hw⟩ := ih
          rw [← subst_sub hs, hw, subst_mul hs, subst_pow hs, subst_X hs, inner, mul_pow, ← pow_mul]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : n + 1 ≤ 2 * n)) _) _
        have hsub : X ^ (n + 1) ∣ subst (inner u) u - subst (inner candidate) candidate := by
          convert dvd_add h1 h2 using 1; ring
        have hlin : X ^ (n + 1) ∣ (1 - 2 * X * u) - (1 - 2 * X * candidate) := by
          have p := mul_dvd_mul (dvd_refl (X : (ZMod 4)⟦X⟧)) ih
          rw [← pow_succ'] at p; convert dvd_mul_of_dvd_right p (-2) using 1; ring
        have hfac : X ^ (n + 1) ∣ factor u - factor candidate := by
          convert dvd_add (dvd_mul_of_dvd_left hsub (1 - 2 * X * u))
            (dvd_mul_of_dvd_right hlin (subst (inner candidate) candidate)) using 1
          unfold factor; ring
        have hid : u - candidate = -(u * candidate) * (factor u - factor candidate) := by
          linear_combination candidate * hue - u * hc.2
        rw [hid]; exact dvd_mul_of_dvd_right hfac _
  ext n
  have := X_pow_dvd_iff.mp (hagree (n + 1)) n (by omega)
  simpa only [map_sub, sub_eq_zero] using this

theorem main_proof : type_of% @OMA.S_oeis_a372527.main := by
  intro A hzero hone heq n hn
  have hsub : OMA.S_oeis_a372527.compPS A (A ^ 2) = subst (A ^ 2) A :=
    PowerSeries.ext fun i => by rw [OMA.S_oeis_a372527.compPS, coeff_mk, coeff_comp _ _ (by simp [hzero])]
  rw [hsub] at heq
  obtain ⟨u, rfl⟩ := X_dvd_iff.mpr hzero
  have hu1 : constantCoeff u = 1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] at hone; exact hone
  have hun : u ≠ 0 := fun h => by rw [h, map_zero] at hu1; norm_num at hu1
  have hue : u * factor u = 1 := by
    have hs := HasSubst.of_constantCoeff_zero' (by simp : constantCoeff ((X * u) ^ 2) = 0)
    rw [subst_mul hs, subst_X hs, show (X * u) ^ 2 = inner u by simp [inner, mul_pow]] at heq
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 X_ne_zero) hun : (X : ℤ⟦X⟧) ^ 2 * u ≠ 0) ?_
    calc (X : ℤ⟦X⟧) ^ 2 * u * (u * factor u) = inner u * subst (inner u) u * (1 - 2 * (X * u)) := by simp only [factor, inner]; ring
      _ = X * (X * u) := heq
      _ = X ^ 2 * u * 1 := by ring
  let φ : ℤ →+* ZMod 4 := Int.castRingHom _
  have hu4_1 : constantCoeff (map φ u) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hu1, map_one]
  have hu4_e : map φ u * factor (map φ u) = 1 := by
    have e := congrArg (map φ) hue
    have vs := HasSubst.of_constantCoeff_zero' (by simp [inner] : constantCoeff (inner u) = 0)
    change map φ (u * factor u) = map φ 1 at e
    simp only [factor, map_mul, map_sub, map_one, map_ofNat, map_X] at e ⊢
    have comp : map φ (subst (inner u) u) = subst (map φ (inner u)) (map φ u) := map_subst vs u
    rw [comp] at e
    simpa only [inner, map_mul, map_pow, map_X] using e
  have huc : map φ u = candidate := unique_mod4 hu4_1 hu4_e
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [coeff_succ_X_mul]
  change φ (coeff m u) = _
  rw [← coeff_map, huc, candidate, show (2 : (ZMod 4)⟦X⟧) * indicator = indicator + indicator by ring]
  simp only [map_add, coeff_one, if_neg (by omega : m ≠ 0), zero_add, indicator, coeff_mk]
  by_cases h : dyadic m
  · obtain ⟨k, hk⟩ := h
    rw [if_pos ⟨k, hk⟩, if_pos ⟨k, by omega⟩]; decide
  · rw [if_neg h, if_neg (by rintro ⟨k, hk⟩; exact h ⟨k, by omega⟩), add_zero]

end
end A372527

theorem OMA.solution : type_of% @OMA.S_oeis_a372527.main := A372527.main_proof
