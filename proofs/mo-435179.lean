import OMAStatements.S_mo_435179

open OMA.S_mo_435179

theorem OMA.solution : type_of% @OMA.S_mo_435179.main := by
  intro L _ w
  constructor
  · intro h a
    rw [← sup_himp_distrib]
    let d := aᶜ ⊔ (aᶜ)ᶜ
    let v := d ⇨ w
    change v ≤ w
    have hreg : ∀ u ∈ [aᶜ], (uᶜ)ᶜ = u := by
      intro u hu
      simp only [List.mem_singleton] at hu
      subst u
      exact compl_compl_compl a
    exact (h v le_himp ⟨[aᶜ], hreg, by
      simpa only [List.foldr_cons, List.foldr_nil, inf_top_eq] using himp_inf_self d w⟩).le
  · intro h v hv
    rintro ⟨us, hregular, he⟩
    have hsingle (u : L) (hu : (uᶜ)ᶜ = u) : ((u ⊔ uᶜ) ⇨ w) ≤ w := by
      simpa only [hu, ← sup_himp_distrib, sup_comm] using h uᶜ
    have hlist (ls : List L) (hr : ∀ u ∈ ls, (uᶜ)ᶜ = u) :
        (ls.foldr (fun u d => (u ⊔ uᶜ) ⊓ d) ⊤ ⇨ w) ≤ w := by
      induction ls with
      | nil => simp
      | cons u ls ih =>
        rw [List.foldr_cons, ← himp_himp]
        exact (himp_le_himp_left (ih fun b hb => hr b (List.mem_cons_of_mem _ hb))).trans
          (hsingle u (hr _ (by simp)))
    apply le_antisymm ?_ hv
    refine le_trans (le_himp_iff.mpr ?_) (hlist us hregular)
    rw [he]
    exact inf_le_left
