import OMAStatements.S_mo_402900
import Mathlib
open OMA.S_mo_402900
namespace OMAAux_S_mo_402900

theorem main_aux :
    ∀ m : ℕ, 7 ≤ m → (∀ s ∈ offsets, Nat.Prime (m + s)) →
      m % 2 = 0 ∧ m % 3 = 1 ∧ m % 5 = 3 ∧ m % 7 = 1  := by
  intro m hm h
  have key : ∀ s ∈ offsets, 1 ≤ s → ∀ p : ℕ, 1 < p → p ≤ 7 → (m + s) % p ≠ 0 := by
    intro s hs hs1 p hp hp7 h0
    have hd : p ∣ m + s := Nat.dvd_of_mod_eq_zero h0
    rcases (h s hs).eq_one_or_self_of_dvd p hd with h1 | h1
    · omega
    · omega
  have a1 := key 1 (by simp [offsets]) (by norm_num) 2 (by norm_num) (by norm_num)
  have b1 := key 1 (by simp [offsets]) (by norm_num) 3 (by norm_num) (by norm_num)
  have b2 := key 33 (by simp [offsets]) (by norm_num) 3 (by norm_num) (by norm_num)
  have c0 := key 235 (by simp [offsets]) (by norm_num) 5 (by norm_num) (by norm_num)
  have c4 := key 1 (by simp [offsets]) (by norm_num) 5 (by norm_num) (by norm_num)
  have c2 := key 33 (by simp [offsets]) (by norm_num) 5 (by norm_num) (by norm_num)
  have c1 := key 39 (by simp [offsets]) (by norm_num) 5 (by norm_num) (by norm_num)
  have d0 := key 91 (by simp [offsets]) (by norm_num) 7 (by norm_num) (by norm_num)
  have d6 := key 1 (by simp [offsets]) (by norm_num) 7 (by norm_num) (by norm_num)
  have d5 := key 219 (by simp [offsets]) (by norm_num) 7 (by norm_num) (by norm_num)
  have d4 := key 31 (by simp [offsets]) (by norm_num) 7 (by norm_num) (by norm_num)
  have d3 := key 39 (by simp [offsets]) (by norm_num) 7 (by norm_num) (by norm_num)
  have d2 := key 33 (by simp [offsets]) (by norm_num) 7 (by norm_num) (by norm_num)
  refine ⟨by omega, by omega, by omega, by omega⟩
end OMAAux_S_mo_402900

theorem OMA.solution : type_of% @OMA.S_mo_402900.main := by exact @OMAAux_S_mo_402900.main_aux
