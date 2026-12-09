import OMAStatements.S_mo_358583

open OMA.S_mo_358583


theorem OMA.solution : type_of% @OMA.S_mo_358583.main := by
  intro p hp h5
  dsimp only
  set q := p / 24 with hqdef
  set r := p % 24 with hrdef
  have hq : 24 * q + r = p := by
    rw [hqdef, hrdef]
    exact Nat.div_add_mod p 24
  have hrlt : r < 24 := by
    rw [hrdef]
    exact Nat.mod_lt p (by norm_num)
  have hrpos : 0 < r := by
    by_contra hr0
    have hr0' : r = 0 := Nat.eq_zero_of_not_pos hr0
    have h24dvd : 24 ∣ p := by
      refine ⟨q, ?_⟩
      omega
    have hnot : ¬ 24 ∣ p := by
      intro h
      have hp24 : p = 24 := (hp.dvd_iff_eq (by norm_num : 24 ≠ 1)).mp h
      rw [hp24] at hp
      norm_num at hp
    exact hnot h24dvd
  have hpmod : p ≡ r [MOD 24] := by
    rw [hrdef]
    exact (Nat.mod_modEq p 24).symm
  have hp2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hp3 : p % 3 ≠ 0 := by
    intro h
    have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have hp3eq : p = 3 := (hp.dvd_iff_eq (by norm_num : 3 ≠ 1)).mp h3
    omega
  have hr_cases : r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 := by
    rw [hrdef]
    omega
  have hr2 : r ^ 2 ≡ 1 [MOD 24] := by
    rcases hr_cases with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
  have hdiv24 : 24 ∣ p ^ 2 - 1 := by
    have hp2mod : p ^ 2 ≡ 1 [MOD 24] := (hpmod.pow 2).trans hr2
    have hle : 1 ≤ p ^ 2 := by nlinarith [hp.pos]
    exact (Nat.modEq_iff_dvd' hle).mp hp2mod.symm
  have hpr_pos : 0 < p * r := Nat.mul_pos hp.pos hrpos
  have hrr : r * r ≡ 1 [MOD 24] := by simpa [pow_two] using hr2
  have hpr_mod : p * r ≡ 1 [MOD 24] := (hpmod.mul (Nat.ModEq.refl r)).trans hrr
  have hprdiv : 24 ∣ p * r - 1 := by
    exact (Nat.modEq_iff_dvd' (by omega : 1 ≤ p * r)).mp hpr_mod.symm
  have hp2eq : p ^ 2 = 24 * (p * q) + p * r := by nlinarith
  have hsplit : p ^ 2 - 1 = 24 * (p * q) + (p * r - 1) := by
    have hpr : 1 ≤ p * r := by omega
    omega
  have hk : 24 * ((p ^ 2 - 1) / 24) = p ^ 2 - 1 := Nat.mul_div_cancel' hdiv24
  have ha : 24 * ((p * r - 1) / 24) = p * r - 1 := Nat.mul_div_cancel' hprdiv
  have hk_eq : (p ^ 2 - 1) / 24 = p * q + (p * r - 1) / 24 := by
    apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 24)
    calc
      24 * ((p ^ 2 - 1) / 24) = p ^ 2 - 1 := hk
      _ = 24 * (p * q) + (p * r - 1) := hsplit
      _ = 24 * (p * q) + 24 * ((p * r - 1) / 24) := by rw [ha]
      _ = 24 * (p * q + (p * r - 1) / 24) := by ring
  have hx_eq : (p ^ 2 - 1) / 24 - p * q = (p * r - 1) / 24 := by
    rw [hk_eq]
    exact Nat.add_sub_cancel_left (p * q) ((p * r - 1) / 24)
  have hx24 : 24 * ((p ^ 2 - 1) / 24 - p * q) = p * r - 1 := by
    rw [hx_eq]
    exact Nat.mul_div_cancel' hprdiv
  have hx_pos : 0 < (p ^ 2 - 1) / 24 - p * q := by
    apply Nat.pos_of_mul_pos_left (a := 24)
    rw [hx24]
    have hpr_gt1 : 1 < p * r := by
      nlinarith [Nat.mul_pos (by omega : 0 < p) hrpos]
    omega
  have hx_lt_p : (p ^ 2 - 1) / 24 - p * q < p := by
    have h : 24 * ((p ^ 2 - 1) / 24 - p * q) < 24 * p := by
      rw [hx24]
      have hprlt : p * r < p * 24 := Nat.mul_lt_mul_of_pos_left hrlt hp.pos
      omega
    exact Nat.lt_of_mul_lt_mul_left h
  have hxdiv : p ∣ 24 * ((p ^ 2 - 1) / 24 - p * q) + 1 := by
    have hxcong : 24 * ((p ^ 2 - 1) / 24 - p * q) + 1 = p * r := by omega
    rw [hxcong]
    exact dvd_mul_right p r
  have hcop : p.Coprime 24 := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    have hle : p ≤ 24 := Nat.le_of_dvd (by norm_num) h
    interval_cases p <;> norm_num at *
  refine ⟨hx_pos, ?_, hxdiv, ?_⟩
  · omega
  · intro y hy1 hyx hydiv
    have hdiffdiv : p ∣ 24 * ((p ^ 2 - 1) / 24 - p * q - y) := by
      have hsub : p ∣ (24 * ((p ^ 2 - 1) / 24 - p * q) + 1) - (24 * y + 1) :=
        Nat.dvd_sub hxdiv hydiv
      have heq : (24 * ((p ^ 2 - 1) / 24 - p * q) + 1) - (24 * y + 1) =
          24 * ((p ^ 2 - 1) / 24 - p * q - y) := by omega
      rwa [heq] at hsub
    have hp_dvd_xy : p ∣ (p ^ 2 - 1) / 24 - p * q - y :=
      hcop.dvd_of_dvd_mul_left hdiffdiv
    have hxypos : 0 < (p ^ 2 - 1) / 24 - p * q - y := Nat.sub_pos_of_lt hyx
    have hle : p ≤ (p ^ 2 - 1) / 24 - p * q - y := Nat.le_of_dvd hxypos hp_dvd_xy
    have hxy_lt : (p ^ 2 - 1) / 24 - p * q - y < p := by omega
    omega
