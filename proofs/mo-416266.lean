import OMAStatements.S_mo_416266
open OMA.S_mo_416266
namespace OMAAux_S_mo_416266

theorem main_aux : ∀ {G : Type*} [Group G] [Finite G] (H K : Subgroup G) (hH : Nat.card H = 696729600) (hK : Nat.card K = 10321920),
    1393459200 ≤ Nat.card G  := by
  intro G _ _ H K hH hK
  obtain ⟨m, hm⟩ := Subgroup.card_subgroup_dvd_card H
  rw [hH] at hm
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hm1 : m ≠ 1 := by
    intro h
    rw [h, mul_one] at hm
    have hHtop : H = ⊤ := Subgroup.eq_top_of_card_eq H (by rw [hH, hm])
    have h2 := Subgroup.card_dvd_of_le (show K ≤ H by rw [hHtop]; exact le_top)
    rw [hH, hK] at h2
    exact absurd h2 (by decide)
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, mul_zero] at hm
    omega
  rw [hm]
  omega
end OMAAux_S_mo_416266

theorem OMA.solution : type_of% @OMA.S_mo_416266.main := by exact @OMAAux_S_mo_416266.main_aux
