import OMAStatements.S_mo_23916

def bitsValLsb : List Bool → ℕ
  | [] => 0
  | bit :: bits => 2 * bitsValLsb bits + bit.toNat

def powModLsb : List Bool → ℕ → ℕ → ℕ
  | [], _, m => 1 % m
  | false :: bits, b, m => (powModLsb bits b m)^2 % m
  | true :: bits, b, m => ((powModLsb bits b m)^2 * b) % m

theorem powModLsb_modEq (bits : List Bool) (b m : ℕ) :
    b ^ bitsValLsb bits ≡ powModLsb bits b m [MOD m] := by
  induction bits with
  | nil =>
      change (1 : ℕ) ≡ 1 % m [MOD m]
      exact (Nat.mod_modEq 1 m).symm
  | cons bit bits ih =>
      cases bit
      · change b ^ (2 * bitsValLsb bits) ≡ (powModLsb bits b m)^2 % m [MOD m]
        rw [Nat.mul_comm 2 (bitsValLsb bits), pow_mul]
        exact (Nat.ModEq.pow 2 ih).trans (Nat.mod_modEq ((powModLsb bits b m)^2) m).symm
      · change b ^ (2 * bitsValLsb bits + 1) ≡ ((powModLsb bits b m)^2 * b) % m [MOD m]
        rw [pow_add, Nat.mul_comm 2 (bitsValLsb bits), pow_mul, pow_one]
        have hbrefl : b ≡ b [MOD m] := Nat.ModEq.rfl
        exact ((Nat.ModEq.pow 2 ih).mul hbrefl).trans
          (Nat.mod_modEq ((powModLsb bits b m)^2 * b) m).symm

theorem exp_mod_cert : 202000 ^ 102007 % 622300 = 86500 := by
  have hval : bitsValLsb [true, true, true, false, true, true, true, false, false,
    true, true, true, false, false, false, true, true] = 102007 := rfl
  have hcomp : powModLsb [true, true, true, false, true, true, true, false, false,
    true, true, true, false, false, false, true, true] 202000 622300 = 86500 := rfl
  have hcong := powModLsb_modEq [true, true, true, false, true, true, true, false, false,
    true, true, true, false, false, false, true, true] 202000 622300
  rw [hval, hcomp] at hcong
  exact Nat.mod_eq_of_modEq hcong (by norm_num)

theorem final_mod_cert : 113317 ^ 86500 % 622301 = 151627 := by
  have hval : bitsValLsb [false, false, true, false, false, true, true, true, true,
    false, false, false, true, false, true, false, true] = 86500 := rfl
  have hcomp : powModLsb [false, false, true, false, false, true, true, true, true,
    false, false, false, true, false, true, false, true] 113317 622301 = 151627 := rfl
  have hcong := powModLsb_modEq [false, false, true, false, false, true, true, true, true,
    false, false, false, true, false, true, false, true] 113317 622301
  rw [hval, hcomp] at hcong
  exact Nat.mod_eq_of_modEq hcong (by norm_num)

theorem OMA.solution : type_of% @OMA.S_mo_23916.main := by
  have hp : Nat.Prime 622301 := by norm_num
  have hphi : Nat.totient 622301 = 622300 := by
    rw [Nat.totient_prime hp]
  have hcop : Nat.Coprime 113317 622301 := by norm_num
  rw [Nat.pow_totient_mod (show 1 < 622301 by norm_num) hcop]
  rw [hphi, exp_mod_cert]
  exact final_mod_cert
