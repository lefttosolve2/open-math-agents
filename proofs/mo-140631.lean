import OMAStatements.S_mo_140631
import Mathlib

namespace OMA140631

/-- Over a local ring in which every element `a` has some `b` with `a * a * b = a`
(so that every non-unit is zero), every module is injective, by Baer's criterion. -/
theorem injective_of_vnr_local (A : Type) [CommRing A] [IsLocalRing A]
    (hA : ∀ a : A, ∃ b : A, a * a * b = a)
    (Q : Type) [AddCommGroup Q] [Module A Q] : Module.Injective A Q := by
  apply Module.Baer.injective
  intro I g
  by_cases hI : I = ⊤
  · subst hI
    refine ⟨g ∘ₗ (LinearMap.codRestrict ⊤ LinearMap.id (fun _ => trivial)), ?_⟩
    intro x mem
    rfl
  · refine ⟨0, ?_⟩
    intro x mem
    have hx : x = 0 := by
      obtain ⟨b, hb⟩ := hA x
      have hnu : ¬ IsUnit x := fun hu => hI (Ideal.eq_top_of_isUnit_mem I mem hu)
      have h1 : IsUnit (1 - x * b) := by
        rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (x * b) with h | h
        · exact absurd (isUnit_of_mul_isUnit_left h) hnu
        · exact h
      have h2 : x * (1 - x * b) = 0 := by
        rw [mul_sub, mul_one, ← mul_assoc, hb, sub_self]
      exact (IsUnit.mul_left_eq_zero h1).mp h2
    subst hx
    have h0 : g ⟨0, mem⟩ = 0 := map_zero g
    rw [h0]
    simp

/-- The von Neumann regularity condition passes to localizations. -/
theorem vnr_localization (R : Type) [CommRing R] (hR : ∀ a : R, ∃ b : R, a * a * b = a)
    (S : Submonoid R) : ∀ a : Localization S, ∃ b : Localization S, a * a * b = a := by
  intro a
  induction a using Localization.induction_on with
  | H y =>
    obtain ⟨r, s⟩ := y
    obtain ⟨b, hb⟩ := hR r
    refine ⟨Localization.mk (b * s) 1, ?_⟩
    rw [Localization.mk_mul, Localization.mk_mul, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_mul, Submonoid.coe_one]
    linear_combination (s : R) * (s : R) * hb

/-- The ideal of eventually zero sequences. -/
def evZero (K : Type) [Field K] : Ideal (ℕ → K) where
  carrier := {f | ∃ N : ℕ, ∀ n, N ≤ n → f n = 0}
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨N', hN'⟩
    refine ⟨max N N', fun n hn => ?_⟩
    simp [hN n (le_trans (le_max_left _ _) hn), hN' n (le_trans (le_max_right _ _) hn)]
  zero_mem' := ⟨0, fun n _ => rfl⟩
  smul_mem' := by
    rintro c x ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    simp [hN n hn]

theorem single_mem_evZero (K : Type) [Field K] (n : ℕ) :
    (Pi.single n (1 : K) : ℕ → K) ∈ evZero K := by
  refine ⟨n + 1, fun m hm => ?_⟩
  have hne : m ≠ n := by omega
  simp [Pi.single_apply, hne]

theorem pi_vnr (K : Type) [Field K] : ∀ a : ℕ → K, ∃ b : ℕ → K, a * a * b = a := by
  intro a
  refine ⟨fun n => (a n)⁻¹, ?_⟩
  funext n
  by_cases h : a n = 0
  · simp [h]
  · simp only [Pi.mul_apply]
    exact mul_inv_cancel_right₀ h (a n)

theorem evZero_not_injective (K : Type) [Field K] :
    ¬ Module.Injective (ℕ → K) (evZero K) := by
  intro hinj
  obtain ⟨h, hh⟩ := hinj.out (evZero K).subtype Subtype.val_injective LinearMap.id
  obtain ⟨N, hN⟩ := (h 1).2
  have key : h (Pi.single N (1 : K)) = ⟨Pi.single N (1 : K), single_mem_evZero K N⟩ :=
    hh ⟨Pi.single N (1 : K), single_mem_evZero K N⟩
  have h2 : h (Pi.single N (1 : K)) = (Pi.single N (1 : K) : ℕ → K) • h 1 := by
    rw [← map_smul]
    congr 1
    simp
  have h3 : ((h (Pi.single N (1 : K)) : evZero K) : ℕ → K) N = 1 := by
    rw [key]
    simp
  rw [h2] at h3
  have h4 : ((h 1 : evZero K) : ℕ → K) N = 0 := hN N le_rfl
  simp [h4] at h3

end OMA140631

theorem OMA.solution : type_of% @OMA.S_mo_140631.main := by
  refine ⟨?_, ?_⟩
  · intro R _ hR M _ _ _ p _
    exact OMA140631.injective_of_vnr_local (Localization.AtPrime p)
      (OMA140631.vnr_localization R hR p.primeCompl) _
  · intro K _ hRef
    apply OMA140631.evZero_not_injective K
    apply hRef
    intro p _
    exact OMA140631.injective_of_vnr_local (Localization.AtPrime p)
      (OMA140631.vnr_localization (ℕ → K) (OMA140631.pi_vnr K) p.primeCompl) _
