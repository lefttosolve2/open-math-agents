-- Upstream: statements/mo-238334.lean (declaration OMA.S_mo_238334.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_238334
import Mathlib

namespace OMA.S_mo_238334

open Polynomial

theorem sb_two (p : ℕ) (hp : 2 ≤ p) : ¬ (p : ℤ) ∣ 1 := by
  intro h
  have := Int.eq_one_of_dvd_one (by positivity) h
  omega

theorem sb_mulC (p : ℕ) (s : Polynomial ℤ) (h0 : s.coeff 0 = 0) :
    zpRel p (C (p : ℤ) * s) 0 := by
  refine ⟨by simp [coeff_C_mul, h0], fun n _ => ?_⟩
  simp [coeff_C_mul]

theorem sb_zero_mem {R : Type} [CommRing R] (S : Submonoid R) (h : (0 : R) ∈ S)
    {M : Type} [AddCommGroup M] [Module R M] : isLocZero (M := M) S :=
  fun m => ⟨⟨0, h⟩, by simp⟩

theorem sb_main :
    (∀ {R H_rel H_X H_F H_rel' : Type} [CommRing R]
      [AddCommGroup H_rel] [Module R H_rel]
      [AddCommGroup H_X] [Module R H_X]
      [AddCommGroup H_F] [Module R H_F]
      [AddCommGroup H_rel'] [Module R H_rel']
      (S : Submonoid R)
      (j : H_rel →ₗ[R] H_X) (iStar : H_X →ₗ[R] H_F) (δ : H_F →ₗ[R] H_rel')
      (hexact₁ : ∀ x : H_X, iStar x = 0 ↔ ∃ u : H_rel, j u = x)
      (hexact₂ : ∀ y : H_F, δ y = 0 ↔ ∃ x : H_X, iStar x = y)
      (hloc₁ : isLocZero (M := H_rel) S)
      (hloc₂ : isLocZero (M := H_rel') S),
      (∀ a b : H_X × S, locRel S a b → locRel S (locMap S iStar a) (locMap S iStar b)) ∧
      (∀ a b : H_X × S, locRel S (locMap S iStar a) (locMap S iStar b) → locRel S a b) ∧
      (∀ y : H_F × S, ∃ x : H_X × S, locRel S (locMap S iStar x) y))
    ∧
    (∀ p : ℕ, 2 ≤ p →
      ¬ zpRel p (Polynomial.C (p : ℤ)) 0 ∧
      ¬ zpRel p Polynomial.X 0 ∧
      zpRel p (Polynomial.C (p : ℤ) * Polynomial.X) 0)
    ∧
    (∀ p : ℕ, 2 ≤ p →
      (∀ s : Polynomial ℤ, s.coeff 0 = 0 → zpRel p (Polynomial.C (p : ℤ) * s) 0) ∧
      (∀ k : ℕ, ¬ zpRel p (Polynomial.X ^ k) 0))
    ∧
    (∀ {R : Type} [CommRing R] (p q : ℕ) (a b : ℤ)
      (hcoprime : a * (p : ℤ) + b * (q : ℤ) = 1)
      (x y : R) (hpx : (p : R) * x = 0) (hqy : (q : R) * y = 0)
      (S : Submonoid R)
      (hxS : ∃ r₁ : R, r₁ * x ∈ S) (hyS : ∃ r₂ : R, r₂ * y ∈ S),
      (0 : R) ∈ S ∧
      ∀ {M : Type} [AddCommGroup M] [Module R M], isLocZero (M := M) S)
    ∧
    (∀ {R : Type} [CommRing R] (p : ℕ) (u : R) (hpu : u * (p : R) = 1)
      (x : R) (hpx : (p : R) * x = 0)
      (S : Submonoid R) (hxS : ∃ r : R, r * x ∈ S),
      x = 0 ∧ (0 : R) ∈ S ∧
      ∀ {M : Type} [AddCommGroup M] [Module R M], isLocZero (M := M) S) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R H_rel H_X H_F H_rel' _ _ _ _ _ _ _ _ _ S j iStar δ hexact₁ hexact₂ hloc₁ hloc₂
    refine ⟨?_, ?_, ?_⟩
    · rintro a b ⟨t, ht⟩
      refine ⟨t, ?_⟩
      simp only [locMap]
      rw [← map_smul, ← map_smul, ← map_sub, ← map_smul, ht, map_zero]
    · rintro a b ⟨t, ht⟩
      simp only [locMap] at ht
      rw [← map_smul, ← map_smul, ← map_sub, ← map_smul] at ht
      obtain ⟨u, hu⟩ := (hexact₁ _).1 ht
      obtain ⟨s, hs⟩ := hloc₁ u
      refine ⟨s * t, ?_⟩
      have : j ((s : R) • u) = 0 := by rw [hs, map_zero]
      rw [map_smul, hu] at this
      rw [Submonoid.coe_mul, mul_smul]
      exact this
    · rintro ⟨y, s⟩
      obtain ⟨s', hs'⟩ := hloc₂ (δ y)
      obtain ⟨x, hx⟩ := (hexact₂ _).1 (by rw [map_smul, hs'])
      refine ⟨(x, s' * s), 1, ?_⟩
      simp only [locMap, hx, Submonoid.coe_mul, OneMemClass.coe_one, one_smul]
      rw [smul_smul, mul_comm, sub_self]
  · intro p hp
    refine ⟨fun h => ?_, fun h => ?_, ?_⟩
    · have := h.1
      simp at this
      omega
    · exact sb_two p hp (by simpa using h.2 1 le_rfl)
    · exact sb_mulC p X (by simp)
  · intro p hp
    refine ⟨fun s hs => sb_mulC p s hs, fun k h => ?_⟩
    rcases k with _ | k
    · simpa using h.1
    · exact sb_two p hp (by simpa using h.2 (k + 1) (by omega))
  · intro R _ p q a b hcop x y hpx hqy S ⟨r₁, h₁⟩ ⟨r₂, h₂⟩
    have hxy : x * y = 0 := by
      have e : ((a * p + b * q : ℤ) : R) = 1 := by rw [hcop]; simp
      calc x * y = ((a * p + b * q : ℤ) : R) * (x * y) := by rw [e, one_mul]
        _ = (a : R) * ((p : R) * x) * y + (b : R) * x * ((q : R) * y) := by push_cast; ring
        _ = 0 := by rw [hpx, hqy]; ring
    have h0 : (0 : R) ∈ S := by
      have := S.mul_mem h₁ h₂
      rwa [show r₁ * x * (r₂ * y) = r₁ * r₂ * (x * y) by ring, hxy, mul_zero] at this
    exact ⟨h0, fun {M} _ _ => sb_zero_mem S h0⟩
  · intro R _ p u hpu x hpx S ⟨r, hr⟩
    have hx : x = 0 := by
      calc x = u * (p : R) * x := by rw [hpu, one_mul]
        _ = 0 := by rw [mul_assoc, hpx, mul_zero]
    have h0 : (0 : R) ∈ S := by rwa [hx, mul_zero] at hr
    exact ⟨hx, h0, fun {M} _ _ => sb_zero_mem S h0⟩

end OMA.S_mo_238334

theorem OMA.solution : type_of% @OMA.S_mo_238334.main := OMA.S_mo_238334.sb_main
