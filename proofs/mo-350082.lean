import OMAStatements.S_mo_350082
open OMA.S_mo_350082
namespace OMAAux_S_mo_350082
lemma mem_cand (n : ℕ) : ∀ l : List (Fin n), l ∈ candidates n l.length := by
  intro l
  induction l with
  | nil => simp [candidates]
  | cons a l ih =>
    show a :: l ∈ (candidates n l.length).flatMap fun m => (List.finRange n).map (· :: m)
    exact List.mem_flatMap.mpr ⟨l, ih, List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩⟩
theorem main_aux : ∀ {W : Type*} [AddMonoid W] [DecidableEq W] (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n → Fin n → W) (s : Fin n) (target : W),
    let tours := ((List.range n).flatMap (candidates n)).filter
      (fun l => decide (IsTour G w s target l))
    ∀ l, l ∈ tours ↔ IsTour G w s target l  := by
  intro W _ _ n G _ w s target tours l
  constructor
  · intro h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  · intro h
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨l.length, ?_, mem_cand n l⟩, decide_eq_true h⟩
    have hlen := h.2.1.length_le_card
    rw [Fintype.card_fin, List.length_cons] at hlen
    exact List.mem_range.mpr (by omega)
end OMAAux_S_mo_350082

theorem OMA.solution : type_of% @OMA.S_mo_350082.main := by exact @OMAAux_S_mo_350082.main_aux
