import OMAStatements.S_mo_456203
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_456203.main := by
  intro p hp hp2 hns
  have := Fact.mk hp
  have := Fact.mk hp2
  have h3 : p % 4 = 3 := by
    by_contra h
    exact hns (ZMod.exists_sq_eq_neg_one_iff.mpr h)
  refine ⟨ZMod.exists_sq_eq_neg_one_iff.mpr (by omega), ?_⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hden : ∀ t : ZMod p, 1 + t ^ 2 ≠ 0 := by
    intro t h
    apply hns
    exact ⟨t, by linear_combination (-1 : ZMod p) * h⟩
  let fw : Option (ZMod p) → {ab : ZMod p × ZMod p // ab.1 ^ 2 + ab.2 ^ 2 = 1} := fun o =>
    match o with
    | none => ⟨(-1, 0), by ring⟩
    | some t => ⟨((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)), by
        have := hden t
        field_simp
        ring⟩
  let bw : {ab : ZMod p × ZMod p // ab.1 ^ 2 + ab.2 ^ 2 = 1} → Option (ZMod p) := fun ab =>
    if ab.1.1 = -1 then none else some (ab.1.2 / (1 + ab.1.1))
  have e : {ab : ZMod p × ZMod p // ab.1 ^ 2 + ab.2 ^ 2 = 1} ≃ Option (ZMod p) :=
    { toFun := bw
      invFun := fw
      left_inv := by
        rintro ⟨⟨a, b⟩, hab⟩
        by_cases ha : a = -1
        · have hb : b = 0 := by
            subst ha
            have : b ^ 2 = 0 := by linear_combination hab
            exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
          subst ha; subst hb
          simp [bw, fw]
        · have ha' : 1 + a ≠ 0 := by
            intro h; apply ha; linear_combination h
          simp only [bw, fw, if_neg ha]
          apply Subtype.ext
          have hd : 1 + (b / (1 + a)) ^ 2 = 2 / (1 + a) := by
            field_simp
            linear_combination hab
          simp only [hd]
          ext
          · simp only
            field_simp
            linear_combination (-1 : ZMod p) * hab
          · simp only
            field_simp
      right_inv := by
        rintro (_ | t)
        · simp [bw, fw]
        · have ht := hden t
          have hne : (1 - t ^ 2) / (1 + t ^ 2) ≠ -1 := by
            intro h
            field_simp at h
            apply h2
            linear_combination h
          simp only [bw, fw, if_neg hne]
          congr 1
          field_simp
          rw [show (1 : ZMod p) + t ^ 2 + (1 - t ^ 2) = 2 by ring, mul_div_cancel_left₀ t h2] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]
