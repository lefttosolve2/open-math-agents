import OMAStatements.S_mo_416266

namespace D8OrderBound
lemma whole : ∀ {G : Type*} [Group G] [Finite G] (H K : Subgroup G),
    Nat.card H=696729600 → Nat.card K=10321920 → 1393459200 ≤ Nat.card G := by
  intro G _ _ H K hH hK
  have hdH : 696729600 ∣ Nat.card G := by simpa only [hH] using H.card_subgroup_dvd_card
  have hdK : 10321920 ∣ Nat.card G := by simpa only [hK] using K.card_subgroup_dvd_card
  have hp : 0<Nat.card G := Nat.card_pos
  have hl := Nat.le_of_dvd hp (Nat.lcm_dvd hdH hdK)
  norm_num at hl ⊢
  exact hl
end D8OrderBound
theorem OMA.solution : type_of% @OMA.S_mo_416266.main := D8OrderBound.whole
