import OMAStatements.S_mo_402900
import Mathlib

open OMA.S_mo_402900

theorem OMA.key402900 (m : ℕ) (hm : 7 ≤ m) (h : ∀ s ∈ offsets, Nat.Prime (m + s)) :
    ∀ s ∈ offsets, ∀ q : ℕ, 2 ≤ q → q ≤ 7 → ¬ (m % q + s % q) % q = 0 := by
  intro s hs q hq2 hq7 hd
  have hs1 : ∀ t ∈ offsets, 1 ≤ t := by decide
  have hs1' := hs1 s hs
  have hp := h s hs
  have hdvd : q ∣ m + s := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    exact hd
  rcases Nat.Prime.eq_one_or_self_of_dvd hp q hdvd with h1 | h1 <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_402900.main := by
  intro m hm h
  have key := OMA.key402900 m hm h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have b1 := key 1 (by decide) 2 (by norm_num) (by norm_num)
    have hlt : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
    clear key h
    generalize m % 2 = r at *
    interval_cases r <;> simp_all
  · have b1 := key 1 (by decide) 3 (by norm_num) (by norm_num)
    have b2 := key 33 (by decide) 3 (by norm_num) (by norm_num)
    have hlt : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
    clear key h
    generalize m % 3 = r at *
    interval_cases r <;> simp_all
  · have b1 := key 235 (by decide) 5 (by norm_num) (by norm_num)
    have b2 := key 1 (by decide) 5 (by norm_num) (by norm_num)
    have b3 := key 33 (by decide) 5 (by norm_num) (by norm_num)
    have b4 := key 39 (by decide) 5 (by norm_num) (by norm_num)
    have hlt : m % 5 < 5 := Nat.mod_lt _ (by norm_num)
    clear key h
    generalize m % 5 = r at *
    interval_cases r <;> simp_all
  · have b1 := key 63 (by decide) 7 (by norm_num) (by norm_num)
    have b2 := key 1 (by decide) 7 (by norm_num) (by norm_num)
    have b3 := key 219 (by decide) 7 (by norm_num) (by norm_num)
    have b4 := key 31 (by decide) 7 (by norm_num) (by norm_num)
    have b5 := key 39 (by decide) 7 (by norm_num) (by norm_num)
    have b6 := key 33 (by decide) 7 (by norm_num) (by norm_num)
    have hlt : m % 7 < 7 := Nat.mod_lt _ (by norm_num)
    clear key h
    generalize m % 7 = r at *
    interval_cases r <;> simp_all
