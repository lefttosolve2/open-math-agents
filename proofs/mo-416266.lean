import OMAStatements.S_mo_416266

theorem OMA.solution : type_of% @OMA.S_mo_416266.main := by
  intro G _ _ H K hH hK
  have h1 : 696729600 ∣ Nat.card G := hH ▸ Subgroup.card_subgroup_dvd_card H
  have h2 : 10321920 ∣ Nat.card G := hK ▸ Subgroup.card_subgroup_dvd_card K
  have h3 : Nat.lcm 696729600 10321920 ∣ Nat.card G := Nat.lcm_dvd h1 h2
  have h4 : Nat.lcm 696729600 10321920 = 1393459200 := by norm_num
  rw [h4] at h3
  have hpos : 0 < Nat.card G := Nat.card_pos
  exact Nat.le_of_dvd hpos h3
