import OMAStatements.S_mse_69325
import Mathlib

open OMA.S_mse_69325

namespace OMA_mse_69325

def G0 : Option (ZMod 5) → Golfer → ZMod 5
  | none, p => p.1
  | some s, p => p.2 + s * p.1

theorem G0_valid : valid G0 := by
  unfold valid
  decide +kernel

theorem bound {D : Type} [Fintype D] (g : D → Golfer → ZMod 5) (hv : valid g) :
    Fintype.card D ≤ 6 := by
  classical
  obtain ⟨h1, h2⟩ := hv
  let p0 : Golfer := (0, 0)
  let N : D → Finset Golfer := fun d => (Finset.univ.filter fun q => g d q = g d p0).erase p0
  have hN : ∀ d, (N d).card = 4 := by
    intro d
    simp only [N]
    rw [Finset.card_erase_of_mem (by simp)]
    have := h1 d (g d p0)
    rw [show (Finset.univ.filter fun q => g d q = g d p0) =
      (Finset.univ.filter fun p => g d p = g d p0) from rfl]
    convert congrArg (· - 1) this
  have hsub : Finset.univ.biUnion N ⊆ Finset.univ.erase p0 := by
    intro q hq
    simp only [N, Finset.mem_biUnion, Finset.mem_erase] at hq
    obtain ⟨d, -, hq1, -⟩ := hq
    exact Finset.mem_erase.mpr ⟨hq1, Finset.mem_univ _⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion (by
    intro d _ e _ hde
    rw [Function.onFun, Finset.disjoint_left]
    intro q hqd hqe
    simp only [N, Finset.mem_erase, Finset.mem_filter] at hqd hqe
    exact hqd.1 (h2 d e hde q p0 hqd.2.2 hqe.2.2))] at hcard
  simp only [hN, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hcard
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcard
  have h25 : Fintype.card Golfer = 25 := by decide
  rw [h25] at hcard
  omega

end OMA_mse_69325

theorem OMA.solution : type_of% @OMA.S_mse_69325.main :=
  ⟨⟨OMA_mse_69325.G0, OMA_mse_69325.G0_valid⟩, fun g hv => OMA_mse_69325.bound g hv⟩
