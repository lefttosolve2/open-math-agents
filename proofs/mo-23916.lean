import OMAStatements.S_mo_23916
import Mathlib

/-!
# Proof of mo-23916

Proves `113317 ^ (202000 ^ 102007) % 622301 = 151627` using a fuel-indexed binary
modular exponentiation helper `modPowF` that reduces definitionally by `rfl`, proving
`((modPowF fuel b e m : ℕ) : ZMod m) = (b : ZMod m) ^ e` for `e < 2 ^ fuel` by induction
on `fuel`, and reducing the exponent modulo `622300` via `(113317 : ZMod 622301) ^ 622300 = 1`.
-/

open OMA.S_mo_23916

private def modPowF : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | fuel + 1, b, e, m =>
      if e = 0 then 1 % m
      else
        let half := modPowF fuel b (e / 2) m
        if e % 2 = 0 then (half * half) % m
        else (((half * half) % m) * (b % m)) % m

private lemma modPowF_cast (fuel b e m : ℕ) (he : e < 2 ^ fuel) :
    ((modPowF fuel b e m : ℕ) : ZMod m) = (b : ZMod m) ^ e := by
  induction fuel generalizing e with
  | zero =>
      have h0 : e = 0 := by omega
      subst h0
      simp [modPowF]
  | succ fuel ih =>
      unfold modPowF
      split_ifs with h0 heven
      · subst h0
        simp
      · have hlt : e / 2 < 2 ^ fuel := by omega
        have hih := ih (e / 2) hlt
        simp only [ZMod.natCast_mod, Nat.cast_mul]
        rw [hih, ← pow_add]
        have hsum : e / 2 + e / 2 = e := by omega
        rw [hsum]
      · have hlt : e / 2 < 2 ^ fuel := by omega
        have hih := ih (e / 2) hlt
        simp only [ZMod.natCast_mod, Nat.cast_mul]
        rw [hih, ← pow_add, ← pow_succ]
        have hsum : e / 2 + e / 2 + 1 = e := by omega
        rw [hsum]

theorem OMA.solution : type_of% @OMA.S_mo_23916.main := by
  have hcyc_nat : modPowF 20 113317 622300 622301 = 1 := rfl
  have hcyc : (113317 : ZMod 622301) ^ 622300 = 1 := by
    have hc := modPowF_cast 20 113317 622300 622301 (by decide)
    rw [hcyc_nat] at hc
    simpa using hc.symm
  have hexp_zmod : (202000 : ZMod 622300) ^ 102007 =
      ((modPowF 20 202000 102007 622300 : ℕ) : ZMod 622300) :=
    (modPowF_cast 20 202000 102007 622300 (by decide)).symm
  have hexp_mod : (202000 ^ 102007) % 622300 = modPowF 20 202000 102007 622300 % 622300 := by
    rw [← ZMod.val_natCast (n := 622300) (202000 ^ 102007)]
    rw [← ZMod.val_natCast (n := 622300) (modPowF 20 202000 102007 622300)]
    rw [Nat.cast_pow, Nat.cast_ofNat, hexp_zmod]
  have pow_mod_cyc : ∀ k : ℕ, (113317 : ZMod 622301) ^ k =
      (113317 : ZMod 622301) ^ (k % 622300) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k 622300]
    rw [pow_add, pow_mul, hcyc, one_pow, one_mul]
  have hpow : (113317 : ZMod 622301) ^ (202000 ^ 102007) =
      (113317 : ZMod 622301) ^ (modPowF 20 202000 102007 622300) := by
    rw [pow_mod_cyc (202000 ^ 102007), hexp_mod, ← pow_mod_cyc (modPowF 20 202000 102007 622300)]
  have hr_lt : modPowF 20 202000 102007 622300 < 2 ^ 20 := by decide
  have hfin_nat : modPowF 20 113317 (modPowF 20 202000 102007 622300) 622301 = 151627 := rfl
  have hfin : (113317 : ZMod 622301) ^ (202000 ^ 102007) = (151627 : ZMod 622301) := by
    have hc := modPowF_cast 20 113317 (modPowF 20 202000 102007 622300) 622301 hr_lt
    rw [hfin_nat] at hc
    rw [hpow]
    simpa using hc.symm
  rw [← ZMod.val_natCast (n := 622301) (113317 ^ (202000 ^ 102007))]
  rw [Nat.cast_pow, Nat.cast_ofNat, hfin]
  rfl
