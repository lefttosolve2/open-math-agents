import OMAStatements.S_mo_23916

private def modPow : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then modPow fuel (a * a % m) (e / 2) m
    else a * modPow fuel (a * a % m) (e / 2) m % m

private lemma modPow_eq (m : ℕ) : ∀ fuel e a : ℕ, e < 2 ^ fuel → modPow fuel a e m = a ^ e % m
  | 0, e, a, h => by simp at h; subst h; simp [modPow]
  | fuel + 1, e, a, h => by
    unfold modPow
    split_ifs with h0 he
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at h; omega
      rw [modPow_eq m fuel (e / 2) (a * a % m) hlt, ← Nat.pow_mod, ← sq, ← pow_mul,
          Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero he)]
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at h; omega
      rw [modPow_eq m fuel (e / 2) (a * a % m) hlt, ← Nat.pow_mod, Nat.mul_mod, Nat.mod_mod,
          ← Nat.mul_mod, ← sq, ← pow_mul, ← pow_succ']
      congr 2; omega

theorem OMA.solution : type_of% @OMA.S_mo_23916.main := by
  have : Fact (Nat.Prime 622301) := ⟨by norm_num⟩
  have hr : 202000 ^ 102007 % 622300 = 86500 := by
    rw [← modPow_eq 622300 20 102007 202000 (by norm_num)]; rfl
  have hv : 113317 ^ 86500 % 622301 = 151627 := by
    rw [← modPow_eq 622301 20 86500 113317 (by norm_num)]; rfl
  have hne : (113317 : ZMod 622301) ≠ 0 := by
    intro h0
    have hd : 622301 ∣ 113317 := (ZMod.natCast_eq_zero_iff 113317 622301).mp h0
    have := Nat.le_of_dvd (by decide) hd; omega
  have hflt : (113317 : ZMod 622301) ^ 622300 = 1 :=
    ZMod.pow_card_sub_one_eq_one hne
  have hpow : (113317 : ZMod 622301) ^ (202000 ^ 102007) = (113317 : ZMod 622301) ^ 86500 := by
    have hdiv : 202000 ^ 102007 = 622300 * (202000 ^ 102007 / 622300) + 86500 := by
      have := Nat.div_add_mod (202000 ^ 102007) 622300; omega
    rw [hdiv, pow_add, pow_mul, hflt, one_pow, one_mul]
  have hval := congrArg ZMod.val hpow
  have hcast : ∀ a e : ℕ, ((a : ZMod 622301) ^ e).val = a ^ e % 622301 := fun a e => by
    rw [← Nat.cast_pow, ZMod.val_natCast]
  have h113 : (113317 : ZMod 622301) = ((113317 : ℕ) : ZMod 622301) := by norm_num
  rw [h113, hcast 113317 (202000 ^ 102007), hcast 113317 86500] at hval
  exact hval.trans hv
