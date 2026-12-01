import OMAStatements.S_mo_412664

lemma fin_embedding_top {s t : ℕ} (f : Fin s → Fin t) (hf : StrictMono f) :
    ∀ k (hs : k < s) (ht : k < t),
      (f ⟨s - 1 - k, by omega⟩).val ≤ t - 1 - k := by
  intro k
  induction k with
  | zero =>
    intro hs ht
    have := (f ⟨s - 1 - 0, by omega⟩).isLt
    omega
  | succ k ih =>
    intro hs ht
    have hh := ih (by omega) (by omega)
    have hm := hf (show (⟨s - 1 - (k+1), by omega⟩ : Fin s) < ⟨s - 1 - k, by omega⟩ from by
      change s - 1 - (k+1) < s - 1 - k
      omega)
    change (f ⟨s - 1 - (k+1), _⟩).val < (f ⟨s - 1 - k, _⟩).val at hm
    omega

lemma subset_prec {n : ℕ} {x y : Finset (Fin n)} (h : x ⊆ y) :
    OMA.S_mo_412664.prec x y := by
  let f : Fin x.card → Fin y.card := fun i =>
    (y.orderIsoOfFin rfl).symm ⟨x.orderEmbOfFin rfl i, h (x.orderEmbOfFin_mem rfl i)⟩
  have hf : StrictMono f := by
    intro i j hij
    apply (y.orderIsoOfFin rfl).symm.strictMono
    exact (x.orderEmbOfFin rfl).strictMono hij
  have he (i : Fin x.card) : y.orderEmbOfFin rfl (f i) = x.orderEmbOfFin rfl i := by
    change ((y.orderIsoOfFin rfl) ((y.orderIsoOfFin rfl).symm _)).val = _
    rw [OrderIso.apply_symm_apply]
  refine ⟨Finset.card_le_card h, ?_⟩
  intro k hx hy
  have hb := fin_embedding_top f hf k hx hy
  have hb' : f ⟨x.card - 1 - k, by omega⟩ ≤ ⟨y.card - 1 - k, by omega⟩ := hb
  have hm := (y.orderEmbOfFin rfl).monotone hb'
  rw [he] at hm
  exact hm

theorem OMA.solution : type_of% @OMA.S_mo_412664.main := by
  intro n A hA
  have h : IsAntichain (fun x y : Finset (Fin n) => x ⊆ y) (A : Set (Finset (Fin n))) := by
    intro x hx y hy hne hxy
    exact hA hx hy hne (subset_prec hxy)
  simpa using h.sperner
