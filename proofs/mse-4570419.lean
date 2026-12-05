import OMAStatements.S_mse_4570419
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4570419.main := by
  intro n
  constructor
  · rintro ⟨h1, h5, h7, h11, h13, h17, h23⟩
    have key : ∀ m : ℕ, m.Prime → 7 ∣ m → m = 7 := fun m hm hd =>
      ((Nat.Prime.eq_one_or_self_of_dvd hm 7 hd).resolve_left (by norm_num)).symm
    have hr : n % 7 < 7 := Nat.mod_lt _ (by norm_num)
    rcases (by omega : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6)
      with h | h | h | h | h | h | h
    · have := key _ h7 (by omega)
      have hn : n = 0 := by omega
      subst hn
      norm_num at h1
    · have := key _ h13 (by omega)
      omega
    · have := key _ h5 (by omega)
      have hn : n = 2 := by omega
      subst hn
      norm_num at h7
    · have := key _ h11 (by omega)
      omega
    · have := key _ h17 (by omega)
      omega
    · have := key _ h23 (by omega)
      omega
    · have := key _ h1 (by omega)
      omega
  · rintro rfl
    norm_num
