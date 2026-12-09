import OMAStatements.S_mo_112626
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_112626

theorem monoCard {V : Type*} [Fintype V] [DecidableEq V] (e : Finset V) (he : e.card = 3) (b : Bool) :
    (Finset.univ.filter (fun c : V → Bool => ∀ x ∈ e, c x = b)).card = 2 ^ (Fintype.card V - 3) := by
  have : (Finset.univ.filter (fun c : V → Bool => ∀ x ∈ e, c x = b)) =
      Fintype.piFinset (fun x => if x ∈ e then {b} else Finset.univ) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h x
      by_cases hx : x ∈ e <;> simp [hx, h]
    · intro h x hx
      have := h x
      simpa [hx] using this
  rw [this, Fintype.card_piFinset]
  have h2 : ∀ x : V, (if x ∈ e then ({b} : Finset Bool) else Finset.univ).card = if x ∈ e then 1 else 2 := by
    intro x; by_cases hx : x ∈ e <;> simp [hx]
  simp only [h2]
  rw [Finset.prod_ite]
  simp [Finset.filter_not, Finset.card_sdiff, he]

theorem fano : ¬ IsTwoColorable fanoEdges := by
  unfold IsTwoColorable fanoEdges
  set_option maxRecDepth 100000 in decide

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_112626.main := by
  refine ⟨?_, ?_, ?_, OMA_Helpers.fano⟩
  · intro V _ _ E h3 hc
    classical
    by_cases hE : E = ∅
    · subst hE
      exact ⟨fun _ => true, by simp⟩
    obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.mpr hE
    have hn : 3 ≤ Fintype.card V := by
      have := Finset.card_le_univ e0
      rw [h3 e0 he0] at this; exact this
    let bad : Finset (V → Bool) := E.biUnion (fun e =>
      (Finset.univ.filter (fun c : V → Bool => ∀ x ∈ e, c x = true)) ∪
      (Finset.univ.filter (fun c : V → Bool => ∀ x ∈ e, c x = false)))
    have hbad : bad.card ≤ E.card * (2 * 2 ^ (Fintype.card V - 3)) := by
      calc bad.card ≤ ∑ e ∈ E, ((Finset.univ.filter (fun c : V → Bool => ∀ x ∈ e, c x = true)) ∪
          (Finset.univ.filter (fun c : V → Bool => ∀ x ∈ e, c x = false))).card := Finset.card_biUnion_le
        _ ≤ ∑ e ∈ E, (2 * 2 ^ (Fintype.card V - 3)) := by
          apply Finset.sum_le_sum
          intro e he
          refine (Finset.card_union_le _ _).trans ?_
          rw [OMA_Helpers.monoCard e (h3 e he), OMA_Helpers.monoCard e (h3 e he)]
          omega
        _ = _ := by simp
    have hpow : 2 ^ Fintype.card V = 8 * 2 ^ (Fintype.card V - 3) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
      rw [hk]; simp [pow_add]
    have hlt : bad.card < (Finset.univ : Finset (V → Bool)).card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, hpow]
      have hp : 0 < 2 ^ (Fintype.card V - 3) := by positivity
      calc bad.card ≤ E.card * (2 * 2 ^ (Fintype.card V - 3)) := hbad
        _ ≤ 3 * (2 * 2 ^ (Fintype.card V - 3)) := Nat.mul_le_mul_right _ (by omega)
        _ < _ := by omega
    obtain ⟨c, _, hc'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨c, fun e he => ?_⟩
    have : c ∉ bad := hc'
    simp only [bad, Finset.mem_biUnion, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_exists, not_and, not_or] at this
    exact this e he
  · exact ⟨![true, true, false, false], by decide⟩
  · unfold OMA.S_mo_112626.IsTwoColorable
    decide
