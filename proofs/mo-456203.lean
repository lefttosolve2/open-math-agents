import OMAStatements.S_mo_456203
import Mathlib

namespace OMA.X_mo_456203

variable {p : ℕ} [Fact p.Prime]

noncomputable def fwd (hnz : ∀ t : ZMod p, 1 + t ^ 2 ≠ 0) :
    Option (ZMod p) → {ab : ZMod p × ZMod p // ab.1 ^ 2 + ab.2 ^ 2 = 1}
  | none => ⟨(-1, 0), by ring⟩
  | some t => ⟨((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)), by
      have := hnz t
      field_simp
      ring⟩

noncomputable def bwd : {ab : ZMod p × ZMod p // ab.1 ^ 2 + ab.2 ^ 2 = 1} → Option (ZMod p) :=
  fun ab => if ab.1.1 = -1 then none else some (ab.1.2 / (1 + ab.1.1))

end OMA.X_mo_456203

open OMA.X_mo_456203 in
theorem OMA.solution : type_of% @OMA.S_mo_456203.main := by
  intro p hp hp2 hns
  haveI := Fact.mk hp
  haveI := Fact.mk hp2
  have h3 : p % 4 = 3 := by
    by_contra h
    exact hns (ZMod.exists_sq_eq_neg_one_iff.2 h)
  refine ⟨ZMod.exists_sq_eq_neg_one_iff.2 (by omega), ?_⟩
  have hnz : ∀ t : ZMod p, 1 + t ^ 2 ≠ 0 := by
    intro t ht
    apply hns
    exact ⟨t, by linear_combination (-1 : ZMod p) * ht⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have e : Option (ZMod p) ≃ {ab : ZMod p × ZMod p // ab.1 ^ 2 + ab.2 ^ 2 = 1} :=
    { toFun := fwd hnz
      invFun := bwd
      left_inv := by
        intro o
        cases o with
        | none => simp [fwd, bwd]
        | some t =>
          have ht := hnz t
          have hne : (1 - t ^ 2) / (1 + t ^ 2) ≠ -1 := by
            intro h
            rw [div_eq_iff ht] at h
            apply h2
            linear_combination h
          simp only [fwd, bwd, hne, if_false, Option.some.injEq]
          have h1a : 1 + (1 - t ^ 2) / (1 + t ^ 2) = 2 / (1 + t ^ 2) := by
            field_simp; ring
          rw [h1a]
          field_simp
      right_inv := by
        rintro ⟨⟨a, b⟩, hab⟩
        by_cases ha : a = -1
        · subst ha
          have hb : b = 0 := by
            have : b ^ 2 = 0 := by linear_combination hab
            exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
          subst hb
          simp [fwd, bwd]
        · have ha1 : 1 + a ≠ 0 := by
            intro h; apply ha; linear_combination h
          simp only [bwd, ha, if_false, fwd]
          apply Subtype.ext
          have hden : 1 + (b / (1 + a)) ^ 2 = 2 / (1 + a) := by
            field_simp
            linear_combination hab
          simp only [Prod.mk.injEq]
          rw [hden]
          constructor
          · field_simp
            linear_combination (-1 : ZMod p) * hab
          · field_simp }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]
