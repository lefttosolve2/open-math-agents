import OMAStatements.S_arxiv_2006_02922
import Mathlib

open OMA.S_arxiv_2006_02922

open Polynomial in
theorem char3_2006 : (3 : Plane) = 0 := by
  simpa using CharP.cast_eq_zero Plane 3

open Polynomial in
theorem orbit_shift_2006 :
    orbit.comp shift =
      orbit := by
  simp only [orbit, shift, sub_comp, pow_comp,
    X_comp, mul_comp, C_comp, map_pow]
  linear_combination
    (X ^ 2 * C (X : Coeff) +
      X * C (X : Coeff) ^ 2) * char3_2006

open Polynomial in
theorem orbit_monic_2006 : orbit.Monic := by
  unfold orbit
  apply monic_X_pow_sub
  calc degree (C ((X : Coeff) ^ 2) * X) ≤ 1 := by
        exact degree_C_mul_X_le _
    _ < 3 := by norm_num

open Polynomial in
theorem orbit_deg_2006 : orbit.natDegree = 3 := by
  unfold orbit
  rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp

open Polynomial in
theorem shift_deg_2006 (r : Plane) :
    (r.comp shift).natDegree = r.natDegree := by
  rw [natDegree_comp]
  have : shift.natDegree = 1 := by
    unfold shift
    exact natDegree_X_add_C _
  rw [this, mul_one]

open Polynomial in
theorem small_2006 (p : Plane) (hp : p.natDegree < 3)
    (h : p.comp shift = p) : p = C (p.coeff 0) := by
  set t : Coeff := X
  have hsum : p = C (p.coeff 0) + C (p.coeff 1) * X + C (p.coeff 2) * X ^ 2 := by
    conv_lhs => rw [p.as_sum_range' 3 hp]
    simp [Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial]
  set a := p.coeff 0
  set b := p.coeff 1
  set c := p.coeff 2
  have hcomp : p.comp shift =
      C (a + b * t + c * t ^ 2) + C (b + 2 * c * t) * X + C c * X ^ 2 := by
    rw [hsum]
    simp only [shift, add_comp, mul_comp, C_comp, X_comp, pow_comp]
    simp only [map_add, map_mul, map_pow, map_ofNat, t]
    ring
  rw [hcomp] at h
  conv at h => rhs; rw [hsum]
  have cf : ∀ u v w : Coeff,
      (C u + C v * X + C w * X ^ 2 : Plane).coeff 0 = u ∧
      (C u + C v * X + C w * X ^ 2 : Plane).coeff 1 = v := by
    intro u v w
    constructor <;> simp [coeff_X, coeff_C, coeff_X_pow]
  have h1' := congrArg (fun q : Plane => q.coeff 1) h
  have h0' := congrArg (fun q : Plane => q.coeff 0) h
  simp only [(cf _ _ _).1, (cf _ _ _).2] at h1' h0'
  have h1 : 2 * c * t = 0 := by linear_combination h1'
  have ht : t ≠ 0 := X_ne_zero
  have h2 : (2 : Coeff) ≠ 0 := by
    have : (2 : Coeff) = C (2 : ZMod 3) := (map_ofNat C 2).symm
    rw [this, Ne, C_eq_zero]
    decide
  have hc : c = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h h2
      · exact h
    · exact absurd h ht
  have h0 : b * t = 0 := by rw [hc] at h0'; linear_combination h0'
  have hb : b = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact h
    · exact absurd h ht
  rw [hsum, hb, hc]
  simp

open Polynomial in
theorem main1_2006 : ∀ d : ℕ, ∀ p : Plane, p.natDegree ≤ d →
    p.comp shift = p →
    ∃ q : Plane, p = q.comp orbit := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro p hpd h
  by_cases hp3 : p.natDegree < 3
  · exact ⟨C (p.coeff 0), by rw [C_comp]; exact small_2006 p hp3 h⟩
  · push Not at hp3
    set s := p /ₘ orbit
    set r := p %ₘ orbit
    have hdecomp : r + orbit * s = p := modByMonic_add_div p _
    have hrdeg : degree r < degree orbit :=
      degree_modByMonic_lt p orbit_monic_2006
    have hc : (r.comp shift) +
        orbit * (s.comp shift) = p := by
      conv_rhs => rw [← h, ← hdecomp]
      rw [add_comp, mul_comp, orbit_shift_2006]
    have hrdeg' : degree (r.comp shift) <
        degree orbit := by
      have hor : degree orbit = 3 := by
        rw [degree_eq_natDegree orbit_monic_2006.ne_zero, orbit_deg_2006]; rfl
      rw [hor] at hrdeg ⊢
      by_cases hr0 : r = 0
      · rw [hr0, zero_comp, degree_zero]; exact WithBot.bot_lt_coe 3
      · have hrn : r.natDegree < 3 := by
          rw [degree_eq_natDegree hr0] at hrdeg; exact_mod_cast hrdeg
        calc degree (r.comp shift)
            ≤ (r.comp shift).natDegree := degree_le_natDegree
          _ < 3 := by rw [shift_deg_2006]; exact_mod_cast hrn
    obtain ⟨hs, hr⟩ := div_modByMonic_unique _ _ orbit_monic_2006 ⟨hc, hrdeg'⟩
    have hsdeg : s.natDegree < d := by
      rw [natDegree_divByMonic _ orbit_monic_2006, orbit_deg_2006]; omega
    obtain ⟨q₁, hq₁⟩ := ih s.natDegree hsdeg s le_rfl hs.symm
    have hrn : r.natDegree < 3 := by
      by_cases hr0 : r = 0
      · rw [hr0]; simp
      · have := natDegree_lt_natDegree hr0 hrdeg
        rw [orbit_deg_2006] at this
        exact this
    have hrc := small_2006 r hrn hr.symm
    refine ⟨C (r.coeff 0) + X * q₁, ?_⟩
    rw [add_comp, mul_comp, C_comp, X_comp, ← hq₁, ← hrc]
    exact hdecomp.symm

open Polynomial in
theorem part1_2006 (p : Plane) :
    p.comp shift = p ↔ ∃ q : Plane,
      p = q.comp orbit := by
  constructor
  · exact main1_2006 p.natDegree p le_rfl
  · rintro ⟨q, rfl⟩
    rw [comp_assoc, orbit_shift_2006]

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_02922.main := by
  refine ⟨part1_2006, fun p => ?_⟩
  constructor
  · intro h
    have h1 : p.fst.comp shift = p.fst := congrArg Prod.fst h
    have h2 : p.snd.comp shift = p.snd := congrArg Prod.snd h
    obtain ⟨q, hq⟩ := (part1_2006 _).mp h1
    obtain ⟨r, hr⟩ := (part1_2006 _).mp h2
    exact ⟨q, r, Prod.ext hq hr⟩
  · rintro ⟨q, r, rfl⟩
    exact Prod.ext ((part1_2006 _).mpr ⟨q, rfl⟩) ((part1_2006 _).mpr ⟨r, rfl⟩)
