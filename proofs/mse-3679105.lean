import OMAStatements.S_mse_3679105
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3679105.main := by
  intro G G0 _ _ h1 h2 φ g
  have d1 : Nat.card φ.range ∣ 1013 := by
    have := Subgroup.card_range_dvd φ
    rwa [h1] at this
  have d2 : Nat.card φ.range ∣ 55 := by
    have := φ.range.card_subgroup_dvd_card
    rwa [h2] at this
  have d3 : Nat.card φ.range ∣ Nat.gcd 1013 55 := Nat.dvd_gcd d1 d2
  have e : Nat.gcd 1013 55 = 1 := by norm_num
  rw [e, Nat.dvd_one] at d3
  have hb : φ.range = ⊥ := Subgroup.card_eq_one.1 d3
  have hm : φ g ∈ φ.range := ⟨g, rfl⟩
  rw [hb] at hm
  simpa using hm
