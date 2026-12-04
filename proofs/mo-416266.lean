import OMAStatements.S_mo_416266

theorem OMA.solution : type_of% @OMA.S_mo_416266.main := by
  intro G _ _ H K hH hK
  have hdH : 696729600 ∣ Nat.card G := by
    rw [← hH]
    exact Subgroup.card_subgroup_dvd_card H
  have hdK : 10321920 ∣ Nat.card G := by
    rw [← hK]
    exact Subgroup.card_subgroup_dvd_card K
  have hlcm : Nat.lcm 696729600 10321920 ∣ Nat.card G := Nat.lcm_dvd hdH hdK
  have hval : Nat.lcm 696729600 10321920 = 1393459200 := by decide
  rw [hval] at hlcm
  exact Nat.le_of_dvd Nat.card_pos hlcm
