import OMAStatements.S_mo_152578
open OMA.S_mo_152578
namespace OMAAux_S_mo_152578

theorem main_aux : ∀ (V : Type) (G : SimpleGraph V) (n : ℕ)
    (c : G.Coloring (Fin n)) (e : Equiv.Perm (Fin n)),
    (n : ℕ∞) ≤ G.chromaticNumber →
    ∀ i j, (∃ u v, G.Adj u v ∧ c u = i ∧ e (c v) = j) ↔ e i ≠ j  := by
  intro V G n c e hn i j
  constructor
  · rintro ⟨u, v, huv, hu, hv⟩ h
    have h2 : c u = c v := by
      rw [hu]
      apply e.injective
      rw [h, hv]
    exact c.valid huv h2
  · intro hij
    have hne : i ≠ e.symm j := by
      intro h
      apply hij
      rw [h, e.apply_symm_apply]
    by_contra hcon
    have key : ∀ u v, G.Adj u v → c u = i → c v ≠ e.symm j := by
      intro u v huv hu hv
      exact hcon ⟨u, v, huv, hu, by rw [hv, e.apply_symm_apply]⟩
    classical
    let f : V → {k : Fin n // k ≠ i} := fun v =>
      if h : c v = i then ⟨e.symm j, hne.symm⟩ else ⟨c v, h⟩
    have hf : ∀ u v, G.Adj u v → f u ≠ f v := by
      intro u v huv h
      simp only [f] at h
      by_cases hu : c u = i
      · by_cases hv : c v = i
        · exact c.valid huv (hu.trans hv.symm)
        · rw [dif_pos hu, dif_neg hv] at h
          have h' := congrArg Subtype.val h
          exact key u v huv hu h'.symm
      · by_cases hv : c v = i
        · rw [dif_neg hu, dif_pos hv] at h
          have h' := congrArg Subtype.val h
          exact key v u huv.symm hv h'
        · rw [dif_neg hu, dif_neg hv] at h
          have h' := congrArg Subtype.val h
          exact c.valid huv h'
    let C : G.Coloring {k : Fin n // k ≠ i} := SimpleGraph.Coloring.mk f (fun {u v} huv => hf u v huv)
    have h1 := C.colorable.chromaticNumber_le
    have h2 : Fintype.card {k : Fin n // k ≠ i} = n - 1 := by
      simp [Fintype.card_subtype_compl]
    rw [h2] at h1
    have h3 := le_trans hn h1
    have h4 : n ≤ n - 1 := by exact_mod_cast h3
    have := i.isLt
    omega
end OMAAux_S_mo_152578

theorem OMA.solution : type_of% @OMA.S_mo_152578.main := by exact @OMAAux_S_mo_152578.main_aux
