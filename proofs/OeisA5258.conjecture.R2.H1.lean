import OMAReductions.R_OeisA5258_conjecture_R2

namespace OMA.R_OeisA5258_conjecture_R2_H1

open Polynomial

theorem isPrimitive_of_coeff_zero_eq_one {f : ℤ[X]} (h0 : f.coeff 0 = 1) : f.IsPrimitive := by
  intro r hr
  obtain ⟨q, hq⟩ := hr
  have h : f.coeff 0 = r * q.coeff 0 := by
    rw [hq, coeff_C_mul]
  rw [h0] at h
  exact IsUnit.of_mul_eq_one (q.coeff 0) h.symm

theorem natDegree_pos_of_isPrimitive {a : ℤ[X]} (ha : a.IsPrimitive) (hu : ¬ IsUnit a) :
    0 < a.natDegree := by
  rcases Nat.eq_zero_or_pos a.natDegree with h | h
  · exfalso
    apply hu
    have hC : a = C (a.coeff 0) := eq_C_of_natDegree_eq_zero h
    have hdvd : C (a.coeff 0) ∣ a := by
      rw [← hC]
    rw [hC]
    exact isUnit_C.mpr (ha (a.coeff 0) hdvd)
  · exact h

theorem natDegree_le_of_not_dvd {p d : ℕ} [Fact p.Prime] {f g h : ℤ[X]}
    (hf : f = g * h) (h0 : f.coeff 0 = 1)
    (hcoeff : ∀ k : ℕ, d < k → (p : ℤ) ∣ f.coeff k)
    (hg : ¬ (p : ℤ) ∣ g.leadingCoeff) : g.natDegree ≤ d := by
  have hgdeg : (g.map (Int.castRingHom (ZMod p))).natDegree = g.natDegree := by
    apply natDegree_map_of_leadingCoeff_ne_zero
    intro hz
    apply hg
    rw [eq_intCast] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hfmap : f.map (Int.castRingHom (ZMod p)) =
      g.map (Int.castRingHom (ZMod p)) * h.map (Int.castRingHom (ZMod p)) := by
    rw [hf, Polynomial.map_mul]
  have hf0 : f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro hz
    have hc : (f.map (Int.castRingHom (ZMod p))).coeff 0 = 0 := by
      rw [hz, coeff_zero]
    rw [coeff_map, h0, map_one] at hc
    exact one_ne_zero hc
  have hg0 : g.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro hz
    apply hf0
    rw [hfmap, hz, zero_mul]
  have hh0 : h.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro hz
    apply hf0
    rw [hfmap, hz, mul_zero]
  have hfdeg : (f.map (Int.castRingHom (ZMod p))).natDegree ≤ d := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_map, eq_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hcoeff N hN)
  have hmul := natDegree_mul hg0 hh0
  rw [← hfmap] at hmul
  omega

theorem rat_factor {d : ℕ} {f a : ℤ[X]} (hdvd : a ∣ f) (hpos : 0 < a.natDegree)
    (hle : a.natDegree ≤ d) :
    ∃ g : ℚ[X], g ∣ f.map (Int.castRingHom ℚ) ∧ 0 < g.natDegree ∧ g.natDegree ≤ d := by
  have hdeg : (a.map (Int.castRingHom ℚ)).natDegree = a.natDegree :=
    natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int a
  refine ⟨a.map (Int.castRingHom ℚ), Polynomial.map_dvd _ hdvd, ?_, ?_⟩
  · rw [hdeg]
    exact hpos
  · rw [hdeg]
    exact hle

end OMA.R_OeisA5258_conjecture_R2_H1

open Polynomial OMA.R_OeisA5258_conjecture_R2_H1 in
theorem OMA.solution : OMA.R_OeisA5258_conjecture_R2.H1 := by
  intro p d f hp h0 hlc hlc2 hcoeff hirr
  have : Fact p.Prime := ⟨hp⟩
  have hprim : f.IsPrimitive := isPrimitive_of_coeff_zero_eq_one h0
  have hnirr : ¬ Irreducible f := fun h =>
    hirr ((IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp h)
  have hfu : ¬ IsUnit f := by
    intro hu
    have hdeg : f.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    have hl : f.leadingCoeff = 1 := by
      rw [leadingCoeff, hdeg, h0]
    rw [hl] at hlc
    have h1 : p ∣ 1 := by exact_mod_cast hlc
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b : ℤ[X], f = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    by_contra hcon
    apply hnirr
    refine irreducible_iff.mpr ⟨hfu, fun a b hab => ?_⟩
    rcases em (IsUnit a) with h1 | h1
    · exact Or.inl h1
    rcases em (IsUnit b) with h2 | h2
    · exact Or.inr h2
    exact absurd ⟨a, b, hab, h1, h2⟩ hcon
  have hadvd : a ∣ f := Dvd.intro b hab.symm
  have hbdvd : b ∣ f := Dvd.intro_left a hab.symm
  have haprim : a.IsPrimitive := isPrimitive_of_dvd hprim hadvd
  have hbprim : b.IsPrimitive := isPrimitive_of_dvd hprim hbdvd
  have hapos : 0 < a.natDegree := natDegree_pos_of_isPrimitive haprim ha
  have hbpos : 0 < b.natDegree := natDegree_pos_of_isPrimitive hbprim hb
  have hlcab : f.leadingCoeff = a.leadingCoeff * b.leadingCoeff := by
    rw [hab, leadingCoeff_mul]
  by_cases hpa : (p : ℤ) ∣ a.leadingCoeff
  · have hpb : ¬ (p : ℤ) ∣ b.leadingCoeff := by
      intro hpb
      apply hlc2
      rw [hlcab, pow_two]
      exact mul_dvd_mul hpa hpb
    have hle : b.natDegree ≤ d :=
      natDegree_le_of_not_dvd (by rw [hab, mul_comm]) h0 hcoeff hpb
    exact rat_factor hbdvd hbpos hle
  · have hle : a.natDegree ≤ d := natDegree_le_of_not_dvd hab h0 hcoeff hpa
    exact rat_factor hadvd hapos hle
