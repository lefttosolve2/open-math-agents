import OMAStatements.S_mo_114290
import Mathlib

open OMA.S_mo_114290

theorem OMA.solution : type_of% @OMA.S_mo_114290.main := by
  intro r hr
  have hr' : (1 : ℤ) ≤ r := by exact_mod_cast hr
  set p : ℤ := 3 * (r : ℤ) with hp
  have hp0 : 0 < p := by omega
  refine ⟨{n : ℤ | n % p < 2 * r}, ?_, ?_⟩
  · intro m
    have key : ∀ t : ℤ, 0 ≤ t → t < 2 * r → (m + (t - m) % p) % p = t := by
      intro t h0 h1
      rw [Int.add_emod_emod, show m + (t - m) = t by ring]
      exact Int.emod_eq_of_lt h0 (by omega)
    have hc : ((Finset.Ico (0 : ℤ) (2 * r)).card) = 2 * r := by
      simp [Int.card_Ico]; omega
    rw [← hc]
    apply Finset.card_nbij' (fun x => x % p) (fun t => m + (t - m) % p)
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hx
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨Int.emod_nonneg _ hp0.ne', hx.2⟩
    · intro t ht
      simp only [Finset.coe_Ico, Set.mem_Ico] at ht
      simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq]
      have a1 := Int.emod_nonneg (t - m) hp0.ne'
      have a2 := Int.emod_lt_of_pos (t - m) hp0
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [key t ht.1 ht.2]
      exact ht.2
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hx
      have e : (x % p - m) % p = (x - m) % p := by
        rw [Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl p), ← Int.sub_emod]
      simp only
      rw [e, Int.emod_eq_of_lt (by omega) (by omega)]
      ring
    · intro t ht
      simp only [Finset.coe_Ico, Set.mem_Ico] at ht
      exact key t ht.1 ht.2
  · intro n ⟨h1, h2, h3⟩
    simp only [Set.mem_setOf_eq] at h1 h2 h3
    have hd := Int.emod_add_mul_ediv n p
    have t0 := Int.emod_nonneg n hp0.ne'
    have tp := Int.emod_lt_of_pos n hp0
    have e1 : (n + r) % p = (n % p + r) % p := by
      rw [show n + r = (n % p + r) + p * (n / p) by linarith]
      exact Int.add_mul_emod_self_left _ _ _
    have e2 : (n + 2 * r) % p = (n % p + 2 * r) % p := by
      rw [show n + 2 * r = (n % p + 2 * r) + p * (n / p) by linarith]
      exact Int.add_mul_emod_self_left _ _ _
    rcases lt_or_ge (n % p) r with hlt | hge
    · rw [e2, Int.emod_eq_of_lt (by omega) (by omega)] at h3
      omega
    · rw [e1, Int.emod_eq_of_lt (by omega) (by omega)] at h2
      omega
