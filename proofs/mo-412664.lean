import OMAStatements.S_mo_412664

/-!
Proof. If `x ⊆ y` then `x` precedes `y`: the `k`-th largest element `a` of `x` has `k + 1`
elements of `x` (hence of `y`) at or above it, while only `k` elements of `y` lie strictly above
the `k`-th largest element `b` of `y`; so `b < a` is impossible. Hence an antichain for the order is
an antichain for inclusion, and Sperner's theorem (`IsAntichain.sperner`) gives the bound.
-/

namespace OMA.P_mo_412664

open OMA.S_mo_412664

lemma card_ge {n : ℕ} (s : Finset (Fin n)) (i : Fin s.card) :
    (s.filter (fun z => s.orderEmbOfFin rfl i ≤ z)).card = s.card - i := by
  have : s.filter (fun z => s.orderEmbOfFin rfl i ≤ z) =
      (Finset.Ici i).map (s.orderEmbOfFin rfl).toEmbedding := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Ici,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hz, hle⟩
      have : z ∈ Set.range (s.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hz
      obtain ⟨j, rfl⟩ := this
      exact ⟨j, (OrderEmbedding.le_iff_le _).1 hle, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem _ _ _, (OrderEmbedding.le_iff_le _).2 hj⟩
  rw [this, Finset.card_map, Fin.card_Ici]

lemma card_gt {n : ℕ} (s : Finset (Fin n)) (i : Fin s.card) :
    (s.filter (fun z => s.orderEmbOfFin rfl i < z)).card = s.card - 1 - i := by
  have : s.filter (fun z => s.orderEmbOfFin rfl i < z) =
      (Finset.Ioi i).map (s.orderEmbOfFin rfl).toEmbedding := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Ioi,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hz, hle⟩
      have : z ∈ Set.range (s.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hz
      obtain ⟨j, rfl⟩ := this
      exact ⟨j, (OrderEmbedding.lt_iff_lt _).1 hle, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem _ _ _, (OrderEmbedding.lt_iff_lt _).2 hj⟩
  rw [this, Finset.card_map, Fin.card_Ioi]

lemma prec_of_subset {n : ℕ} (x y : Finset (Fin n)) (hxy : x ⊆ y) : prec x y := by
  refine ⟨Finset.card_le_card hxy, fun k hx hy => ?_⟩
  by_contra hlt
  push_neg at hlt
  set a := x.orderEmbOfFin rfl ⟨x.card - 1 - k, by omega⟩
  set b := y.orderEmbOfFin rfl ⟨y.card - 1 - k, by omega⟩
  have h1 := card_ge x ⟨x.card - 1 - k, by omega⟩
  have h2 := card_gt y ⟨y.card - 1 - k, by omega⟩
  have hsub : x.filter (fun z => a ≤ z) ⊆ y.filter (fun z => b < z) := by
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hxy hz.1, lt_of_lt_of_le hlt hz.2⟩
  have := Finset.card_le_card hsub
  simp only at h1 h2
  rw [h1, h2] at this
  omega

end OMA.P_mo_412664

open OMA.S_mo_412664 OMA.P_mo_412664 in
theorem OMA.solution : type_of% @OMA.S_mo_412664.main := by
  intro n A hA
  have h : IsAntichain (· ⊆ ·) (SetLike.coe A) :=
    hA.mono fun x y hxy => prec_of_subset x y hxy
  have := h.sperner
  simpa using this
