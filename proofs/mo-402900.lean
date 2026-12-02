import OMAStatements.S_mo_402900
import Mathlib

open OMA.S_mo_402900

theorem OMA.solution : type_of% @OMA.S_mo_402900.main := by
  intro m hm hp
  have hd (p s : ℕ) (hp' : 2 ≤ p) (hps : p < m+s) (hs : s ∈ offsets) :
      (m+s) % p ≠ 0 := by
    intro he
    rcases (hp s hs).eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
  have h2_1 := hd 2 1 (by decide) (by omega) (by decide)
  have h3_0 := hd 3 33 (by decide) (by omega) (by decide)
  have h3_2 := hd 3 1 (by decide) (by omega) (by decide)
  have h5_0 := hd 5 235 (by decide) (by omega) (by decide)
  have h5_1 := hd 5 39 (by decide) (by omega) (by decide)
  have h5_2 := hd 5 33 (by decide) (by omega) (by decide)
  have h5_4 := hd 5 1 (by decide) (by omega) (by decide)
  have h7_0 := hd 7 63 (by decide) (by omega) (by decide)
  have h7_2 := hd 7 33 (by decide) (by omega) (by decide)
  have h7_3 := hd 7 39 (by decide) (by omega) (by decide)
  have h7_4 := hd 7 31 (by decide) (by omega) (by decide)
  have h7_5 := hd 7 219 (by decide) (by omega) (by decide)
  have h7_6 := hd 7 1 (by decide) (by omega) (by decide)
  omega
