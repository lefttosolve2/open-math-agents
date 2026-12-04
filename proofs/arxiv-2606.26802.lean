import OMAStatements.S_arxiv_2606_26802

open OMA.S_arxiv_2606_26802

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_26802.main := by
  intro r d u hu hnd
  classical
  let F (a : Fin r) := Finset.univ.filter (fun i => u i = a)
  have nonempty (a : Fin r) : (F a).Nonempty := by
    obtain ⟨i, hi⟩ := hu a
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  let first (a : Fin r) := (F a).min' (nonempty a)
  have first_eval (a : Fin r) : u (first a) = a :=
    (Finset.mem_filter.mp (Finset.min'_mem (F a) (nonempty a))).2
  have first_le (a : Fin r) (i : Fin (r + d)) (h : u i = a) : first a ≤ i :=
    Finset.min'_le (F a) i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hinj : Function.Injective first := fun a b h => by
    simpa only [first_eval] using congrArg u h
  let T := Set.range first
  let E : Fin r ≃ T := Equiv.ofInjective first hinj
  have hc : Fintype.card T = r := by simpa using (Fintype.card_congr E).symm
  let e : T ≃o Fin r := (Fintype.orderIsoFinOfCardEq T hc).symm
  let σ := E.trans e.toEquiv
  have hσ : StrictMono (first ∘ σ.symm) := by
    have he (a : Fin r) : first (σ.symm a) = (e.symm a : Fin (r + d)) := by
      have h := congrArg Subtype.val (E.apply_symm_apply (e.symm a))
      exact h
    intro a b hab
    change first (σ.symm a) < first (σ.symm b)
    rw [he, he]
    exact e.symm.strictMono hab
  refine ⟨σ, ⟨⟨first ∘ σ.symm, hσ, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro a
    simp [Function.comp_def, first_eval]
  · intro a i hi
    have hh : u i = σ.symm a := by
      simpa [Function.comp_def] using congrArg σ.symm hi
    exact first_le _ _ hh
  · intro i j hij he
    exact hnd i j hij (σ.injective he)
  · rintro τ ⟨⟨g, hg, hgu, hgl⟩, _⟩
    have g_eq (a : Fin r) : g a = first (τ.symm a) := by
      have h₁ : u (g a) = τ.symm a := by
        simpa [Function.comp_def] using congrArg τ.symm (hgu a)
      have h₂ : (τ ∘ u) (first (τ.symm a)) = a := by simp [Function.comp_def, first_eval]
      exact le_antisymm (hgl a _ h₂) (first_le _ _ h₁)
    let θ := σ.symm.trans τ
    have ht : StrictMono θ := by
      intro a b hab
      apply (hg.lt_iff_lt).mp
      rw [g_eq, g_eq]
      simpa [θ] using hσ hab
    have ht' : StrictMono θ.symm := by
      intro a b hab
      by_contra hn
      have h := ht.monotone (le_of_not_gt hn)
      exact hab.not_ge (by simpa using h)
    apply Equiv.ext
    intro a
    have h₁ : σ a ≤ θ (σ a) := ht.id_le (σ a)
    have h₂ : θ (σ a) ≤ σ a := by
      simpa using ht'.id_le (θ (σ a))
    simpa [θ] using le_antisymm h₂ h₁
