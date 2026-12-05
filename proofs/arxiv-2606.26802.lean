import OMAStatements.S_arxiv_2606_26802
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_26802.main := by
  intro r d u hsurj hnd
  have hne : ∀ a : Fin r, (Finset.univ.filter (fun i => u i = a)).Nonempty := by
    intro a
    obtain ⟨i, hi⟩ := hsurj a
    exact ⟨i, by simp [hi]⟩
  -- first occurrence of each label
  obtain ⟨firstpos, F1, F2⟩ : ∃ firstpos : Fin r → Fin (r + d),
      (∀ a, u (firstpos a) = a) ∧ ∀ a i, u i = a → firstpos a ≤ i := by
    refine ⟨fun a => Finset.min' _ (hne a), ?_, ?_⟩
    · intro a
      exact (Finset.mem_filter.mp (Finset.min'_mem _ (hne a))).2
    · intro a i hi
      exact Finset.min'_le _ i (by simp [hi])
  have F3 : Function.Injective firstpos := by
    intro a b hab
    rw [← F1 a, ← F1 b, hab]
  have hτ : StrictMono (firstpos ∘ Tuple.sort firstpos) :=
    (Tuple.monotone_sort firstpos).strictMono_of_injective
      (F3.comp (Tuple.sort firstpos).injective)
  refine ⟨(Tuple.sort firstpos).symm,
    ⟨⟨firstpos ∘ Tuple.sort firstpos, hτ, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro a
    simp [F1]
  · intro a i hi
    have hi' : u i = Tuple.sort firstpos a := by
      have h := congrArg (Tuple.sort firstpos) hi
      simpa using h
    exact F2 _ _ hi'
  · intro i j hij h
    exact hnd i j hij ((Tuple.sort firstpos).symm.injective h)
  · rintro σ' ⟨⟨first', hsm, h1, h2⟩, -⟩
    have hu : ∀ a, u (first' a) = σ'.symm a := by
      intro a
      have h := h1 a
      simp only [Function.comp_apply] at h
      exact (Equiv.eq_symm_apply σ').mpr h
    have hfirst : ∀ a, firstpos (σ'.symm a) = first' a := by
      intro a
      apply le_antisymm
      · exact F2 _ _ (hu a)
      · exact h2 a _ (by simp [F1])
    have hmono : StrictMono (firstpos ∘ σ'.symm) := by
      intro a b hab
      simp only [Function.comp_apply, hfirst]
      exact hsm hab
    have hsort : σ'.symm = Tuple.sort firstpos := by
      refine Tuple.eq_sort_iff.mpr ⟨hmono.monotone, ?_⟩
      intro i j hij hEq
      exact absurd (σ'.symm.injective (F3 hEq)) hij.ne
    rw [← hsort, Equiv.symm_symm]
