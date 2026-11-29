import OMAStatements.S_mo_114290
import Mathlib

/-!
`A = {n : n mod 3r < 2r}`. A window of `3r` consecutive integers is a complete residue system
modulo `3r`, so it meets `A` in `2r` points; and of `n, n + r, n + 2r` one has residue `≥ 2r`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_114290.main := by
  intro r hr
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have hR0 : (3 * (r : ℤ)) ≠ 0 := by omega
  have hRpos : (0 : ℤ) < 3 * r := by omega
  refine ⟨{n : ℤ | n % (3 * (r : ℤ)) < 2 * r}, ?_, ?_⟩
  · intro m
    rw [Finset.filter_congr_decidable]
    trans (Finset.Ico (0 : ℤ) (2 * (r : ℤ))).card
    · apply Finset.card_nbij (fun n : ℤ => n % (3 * (r : ℤ)))
      · intro n hn
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hn
        rw [Finset.mem_coe, Finset.mem_Ico]
        exact ⟨Int.emod_nonneg _ hR0, hn.2⟩
      · intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hx hy
        have hxy' : x % (3 * (r : ℤ)) = y % (3 * (r : ℤ)) := hxy
        have hdvd : (3 * (r : ℤ)) ∣ x - y :=
          Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hxy')
        have habs : |x - y| < 3 * (r : ℤ) := by
          rw [abs_lt]
          constructor <;> omega
        have := Int.eq_zero_of_abs_lt_dvd hdvd habs
        omega
      · intro v hv
        rw [Finset.mem_coe, Finset.mem_Ico] at hv
        have hkey : (m + (v - m) % (3 * (r : ℤ))) % (3 * (r : ℤ)) = v := by
          rw [Int.add_emod_emod, show m + (v - m) = v by ring, Int.emod_eq_of_lt hv.1 (by omega)]
        have h0 := Int.emod_nonneg (v - m) hR0
        have h1 := Int.emod_lt_of_pos (v - m) hRpos
        refine ⟨m + (v - m) % (3 * (r : ℤ)), ?_, hkey⟩
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        show (m + (v - m) % (3 * (r : ℤ))) % (3 * (r : ℤ)) < 2 * r
        rw [hkey]
        exact hv.2
    · rw [Int.card_Ico]
      omega
  · rintro n ⟨h1, h2, h3⟩
    have h1' : n % (3 * (r : ℤ)) < 2 * r := h1
    have h2' : (n + r) % (3 * (r : ℤ)) < 2 * r := h2
    have h3' : (n + 2 * r) % (3 * (r : ℤ)) < 2 * r := h3
    have hρ0 := Int.emod_nonneg n hR0
    have hn : n % (3 * (r : ℤ)) = n - (3 * (r : ℤ)) * (n / (3 * (r : ℤ))) := Int.emod_def n _
    rcases lt_or_ge (n % (3 * (r : ℤ))) r with hc | hc
    · have e : (n + 2 * r) % (3 * (r : ℤ)) = n % (3 * (r : ℤ)) + 2 * r := by
        have : n + 2 * r = (n % (3 * (r : ℤ)) + 2 * r) + (3 * (r : ℤ)) * (n / (3 * (r : ℤ))) := by
          linarith
        rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · have e : (n + r) % (3 * (r : ℤ)) = n % (3 * (r : ℤ)) + r := by
        have : n + r = (n % (3 * (r : ℤ)) + r) + (3 * (r : ℤ)) * (n / (3 * (r : ℤ))) := by
          linarith
        rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
