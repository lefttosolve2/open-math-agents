import OMAStatements.S_oeis_a257843

namespace OMA.X_oeis_a257843

open OMA.S_oeis_a257843

def denominator (a b : ℕ) : ℕ := 4*a*b - (89*b + 89*a)

def upperB (a : ℕ) : ℕ := 178*a / (4*a-89)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma finite_search :
    ∀ a : Fin 67, 23 ≤ a.val →
      ∀ b : Fin (upperB a.val + 1), a.val < b.val →
        let d := denominator a.val b.val
        0 < d → (89*a.val*b.val) % d = 0 →
        let c := (89*a.val*b.val) / d
        b.val < c → LexLE 23 690 61410 a.val b.val c ∧ c ≤ 108936 := by
  unfold LexLE
  decide

lemma bounds {a b c : ℕ} (hs : Sol 89 a b c) :
    23 ≤ a ∧ a < 67 ∧ b ≤ upperB a ∧ 0 < denominator a b ∧
      89*a*b = denominator a b * c := by
  obtain ⟨ha, hab, hbc, he⟩ := hs
  change (4 : ℚ) / 89 = 1 / (a : ℚ) + 1 / b + 1 / c at he
  have ha' : 0 < (a : ℚ) := by exact_mod_cast ha
  have hab' : (a : ℚ) < b := by exact_mod_cast hab
  have hbc' : (b : ℚ) < c := by exact_mod_cast hbc
  have hb' := ha'.trans hab'
  have hc' := hb'.trans hbc'
  have h₁ := one_div_pos.mpr hb'
  have h₂ := one_div_pos.mpr hc'
  have hlo : (1 : ℚ) / a < 4 / 89 := by
    linarith only [he, h₁, h₂]
  rw [div_lt_div_iff₀ ha' (by norm_num)] at hlo
  have hu₁ := one_div_lt_one_div_of_lt ha' hab'
  have hu₂ := one_div_lt_one_div_of_lt ha' (hab'.trans hbc')
  have hhi : (4 : ℚ) / 89 < 3 / a := by
    rw [show (3 : ℚ)/a = 1/a + 1/a + 1/a by ring]
    linarith only [he, hu₁, hu₂]
  rw [div_lt_div_iff₀ (by norm_num) ha'] at hhi
  have haN : 89 < 4*a := by exact_mod_cast (show (89 : ℚ) < 4*a by linarith only [hlo])
  have haN' : 4*a < 267 := by
    exact_mod_cast (show (4 : ℚ)*a < 267 by linarith only [hhi])
  have hcomp : (4 : ℚ)/89 < 1/a + 2/b := by
    have huc := one_div_lt_one_div_of_lt hb' hbc'
    rw [show (2 : ℚ)/b = 1/b + 1/b by ring]
    linarith only [he, huc]
  have hmul := mul_lt_mul_of_pos_right hcomp (show 0 < (89 : ℚ)*a*b by positivity)
  field_simp at hmul
  have hbN : 4*a*b < 89*b + 178*a := by
    exact_mod_cast (show (4 : ℚ)*a*b < 89*b + 178*a by nlinarith only [hmul])
  have hsub : 89*b + 89*a < 4*a*b := by
    have hp : (1 : ℚ)/a + 1/b < 4/89 := by linarith only [he, h₂]
    have hmp := mul_lt_mul_of_pos_right hp (show 0 < (89 : ℚ)*a*b by positivity)
    field_simp at hmp
    exact_mod_cast (show (89 : ℚ)*b + 89*a < 4*a*b by nlinarith only [hmp])
  have hEq : 4*a*b*c = 89*(b*c + a*c + a*b) := by
    field_simp at he
    exact_mod_cast (show (4 : ℚ)*a*b*c = 89*(b*c + a*c + a*b) by
      linear_combination he)
  have hDen : 89*a*b = denominator a b * c := by
    unfold denominator
    rw [Nat.sub_mul]
    have hSplit : 89*(b*c + a*c + a*b) = (89*b + 89*a)*c + 89*a*b := by ring
    have he := hEq.trans hSplit
    omega
  have hbLe : b ≤ upperB a := by
    unfold upperB
    apply (Nat.le_div_iff_mul_le (show 0 < 4*a-89 by omega)).2
    rw [mul_comm, Nat.sub_mul]
    omega
  exact ⟨by omega, by omega, hbLe, by unfold denominator; omega, hDen⟩

lemma solution_bounds {a b c : ℕ} (hs : Sol 89 a b c) :
    LexLE 23 690 61410 a b c ∧ c ≤ 108936 := by
  obtain ⟨ha, ha', hb, hd, he⟩ := bounds hs
  have hc : (89*a*b) / denominator a b = c := by
    rw [he, Nat.mul_div_cancel_left _ hd]
  have hmod : (89*a*b) % denominator a b = 0 := by rw [he, Nat.mul_mod_right]
  have cert := finite_search ⟨a, ha'⟩ ha ⟨b, Nat.lt_succ_of_le hb⟩ hs.2.1 hd hmod
  simpa only [hc] using cert (by simpa only [hc] using hs.2.2.1)

end OMA.X_oeis_a257843

open OMA.X_oeis_a257843 OMA.S_oeis_a257843

theorem OMA.solution : type_of% @OMA.S_oeis_a257843.main := by
  have h₁ : Sol 89 23 690 61410 := by norm_num [Sol]
  have h₂ : Sol 89 24 306 108936 := by norm_num [Sol]
  have hL a b c (hs : Sol 89 a b c) := (solution_bounds hs).1
  have hM a b c (hs : Sol 89 a b c) := (solution_bounds hs).2
  exact ⟨⟨h₁, hL⟩, ⟨h₂, hM⟩, 23, 690, 61410, 24, 306, 108936,
    ⟨h₁, hL⟩, ⟨h₂, hM⟩, by decide⟩
