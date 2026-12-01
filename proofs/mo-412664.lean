import OMAStatements.S_mo_412664
import Mathlib

namespace OMA.P412664

open OMA.S_mo_412664

theorem key {n : ℕ} (x y : Finset (Fin n)) (hxy : x ⊆ y) : prec x y := by
  refine ⟨Finset.card_le_card hxy, ?_⟩
  intro k hx hy
  set ex := x.orderEmbOfFin rfl
  set ey := y.orderEmbOfFin rfl
  by_contra hlt
  push_neg at hlt
  set a := ex ⟨x.card - 1 - k, by omega⟩
  set b := ey ⟨y.card - 1 - k, by omega⟩
  have low : ((Finset.Ici (⟨x.card - 1 - k, by omega⟩ : Fin x.card)).map ex.toEmbedding).card
      ≤ (x.filter (fun z => a ≤ z)).card := by
    apply Finset.card_le_card
    intro z hz
    rw [Finset.mem_map] at hz
    obtain ⟨j, hj, rfl⟩ := hz
    rw [Finset.mem_Ici] at hj
    rw [Finset.mem_filter]
    refine ⟨Finset.orderEmbOfFin_mem x rfl j, ?_⟩
    exact ex.monotone hj
  have mid : (x.filter (fun z => a ≤ z)).card ≤ (y.filter (fun z => a ≤ z)).card := by
    apply Finset.card_le_card
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hxy hz.1, hz.2⟩
  have up : (y.filter (fun z => a ≤ z)).card
      ≤ ((Finset.Ioi (⟨y.card - 1 - k, by omega⟩ : Fin y.card)).map ey.toEmbedding).card := by
    apply Finset.card_le_card
    intro z hz
    rw [Finset.mem_filter] at hz
    have hr : z ∈ Set.range ey := by
      rw [Finset.range_orderEmbOfFin]
      exact hz.1
    obtain ⟨j, rfl⟩ := hr
    rw [Finset.mem_map]
    refine ⟨j, ?_, rfl⟩
    rw [Finset.mem_Ioi]
    have h2 : b < ey j := lt_of_lt_of_le hlt hz.2
    exact ey.lt_iff_lt.mp h2
  rw [Finset.card_map, Fin.card_Ici] at low
  rw [Finset.card_map, Fin.card_Ioi] at up
  simp only at low up
  omega

end OMA.P412664

theorem OMA.solution : type_of% @OMA.S_mo_412664.main := by
  intro n A hA
  have h : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n))) := by
    intro a ha b hb hab hsub
    exact hA ha hb hab (OMA.P412664.key a b hsub)
  have := h.sperner
  simpa using this
