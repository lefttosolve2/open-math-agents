import OMAStatements.S_mo_402900
import Mathlib

open OMA.S_mo_402900

theorem OMA.solution : type_of% @OMA.S_mo_402900.main := by
  intro m hm hprime
  have hndvd : ∀ s ∈ offsets, ∀ p : ℕ, 2 ≤ p → p ≤ 7 → (m + s) % p ≠ 0 := by
    intro s hs p hp2 hp7 hmod
    have hp := hprime s hs
    have hdvd : p ∣ m + s := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd p hdvd with h1 | hself
    · omega
    · have hs1 : 1 ≤ s := by
        simp only [offsets, Finset.mem_insert, Finset.mem_singleton] at hs
        omega
      omega
  have h2_1 := hndvd 1 (by decide) 2 (by omega) (by omega)
  have h3_1 := hndvd 1 (by decide) 3 (by omega) (by omega)
  have h3_33 := hndvd 33 (by decide) 3 (by omega) (by omega)
  have h5_1 := hndvd 1 (by decide) 5 (by omega) (by omega)
  have h5_33 := hndvd 33 (by decide) 5 (by omega) (by omega)
  have h5_39 := hndvd 39 (by decide) 5 (by omega) (by omega)
  have h5_235 := hndvd 235 (by decide) 5 (by omega) (by omega)
  have h7_1 := hndvd 1 (by decide) 7 (by omega) (by omega)
  have h7_31 := hndvd 31 (by decide) 7 (by omega) (by omega)
  have h7_33 := hndvd 33 (by decide) 7 (by omega) (by omega)
  have h7_39 := hndvd 39 (by decide) 7 (by omega) (by omega)
  have h7_63 := hndvd 63 (by decide) 7 (by omega) (by omega)
  have h7_219 := hndvd 219 (by decide) 7 (by omega) (by omega)
  omega
