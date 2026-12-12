import OMAStatements.S_mo_23916
import Mathlib

open OMA.S_mo_23916

theorem OMA.tower_key (e : ℕ) (he : e % 622300 = 86500) : 113317 ^ e % 622301 = 151627 := by
  have hp : Nat.Prime 622301 := by norm_num
  haveI : Fact (Nat.Prime 622301) := ⟨hp⟩
  have hcop : Nat.Coprime 113317 622301 := by norm_num
  have hF : 113317 ^ 622300 ≡ 1 [MOD 622301] := by
    have := Nat.ModEq.pow_totient hcop
    rwa [Nat.totient_prime hp] at this
  have hF' : 113317 ^ 622300 % 622301 = 1 := by
    have := hF
    unfold Nat.ModEq at this
    simpa using this
  have hd := (Nat.div_add_mod e 622300).symm
  rw [he] at hd
  rw [hd, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hF', one_pow]
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_23916.main := by
  apply OMA.tower_key
  decide +kernel
