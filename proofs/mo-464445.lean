import OMAStatements.S_mo_464445

namespace OMA.S_mo_464445

private lemma filter_symmDiff {α : Type*} [DecidableEq α] (A B : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (symmDiff A B).filter p = symmDiff (A.filter p) (B.filter p) := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_symmDiff]
  tauto

private lemma card_symmDiff_add_two_inter {α : Type*} [DecidableEq α] (X Y : Finset α) :
    (symmDiff X Y).card + 2 * (X ∩ Y).card = X.card + Y.card := by
  have hdisj : Disjoint (X \ Y) (Y \ X) := disjoint_sdiff_sdiff
  have hsymm : symmDiff X Y = (X \ Y) ∪ (Y \ X) := rfl
  rw [hsymm, Finset.card_union_of_disjoint hdisj]
  have h1 : (X \ Y).card + (X ∩ Y).card = X.card := Finset.card_sdiff_add_card_inter X Y
  have h2 : (Y \ X).card + (Y ∩ X).card = Y.card := Finset.card_sdiff_add_card_inter Y X
  rw [Finset.inter_comm] at h2
  omega

private lemma deg_symmDiff_eq {V : Type} [DecidableEq V] (A B : Finset (Sym2 V)) (v : V) :
    deg (symmDiff A B) v + 2 * ((A.filter (fun e => v ∈ e)) ∩ (B.filter (fun e => v ∈ e))).card =
      deg A v + deg B v := by
  unfold deg
  rw [filter_symmDiff]
  exact card_symmDiff_add_two_inter _ _

private lemma symmDiff_subset_of_subset {α : Type*} [DecidableEq α] {A B C : Finset α}
    (hA : A ⊆ C) (hB : B ⊆ C) : symmDiff A B ⊆ C := by
  intro e he
  rw [Finset.mem_symmDiff] at he
  rcases he with ⟨h, _⟩ | ⟨h, _⟩
  · exact hA h
  · exact hB h

private lemma even_of_add_two {d k a b : ℕ} (h : d + 2 * k = a + b)
    (ha : Even a) (hb : Even b) : Even d := by
  rcases ha with ⟨m, rfl⟩
  rcases hb with ⟨n, rfl⟩
  refine ⟨m + n - k, ?_⟩
  omega

private lemma odd_of_add_two {d k a b : ℕ} (h : d + 2 * k = a + b)
    (ha : Odd a) (hb : Even b) : Odd d := by
  rcases ha with ⟨m, rfl⟩
  rcases hb with ⟨n, rfl⟩
  refine ⟨m + n - k, ?_⟩
  omega

private lemma even_of_odd_odd {d k a b : ℕ} (h : d + 2 * k = a + b)
    (ha : Odd a) (hb : Odd b) : Even d := by
  rcases ha with ⟨m, rfl⟩
  rcases hb with ⟨n, rfl⟩
  refine ⟨m + n + 1 - k, ?_⟩
  omega

private lemma isEvenSub_symmDiff {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset (Sym2 V)}
    (hA : IsEvenSub G A) (hB : IsEvenSub G B) : IsEvenSub G (symmDiff A B) :=
  ⟨symmDiff_subset_of_subset hA.1 hB.1, fun v =>
    even_of_add_two (deg_symmDiff_eq A B v) (hA.2 v) (hB.2 v)⟩

private lemma isOddSub_symmDiff_of_odd_even {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {O F : Finset (Sym2 V)}
    (hO : IsOddSub G O) (hF : IsEvenSub G F) : IsOddSub G (symmDiff O F) :=
  ⟨symmDiff_subset_of_subset hO.1 hF.1, fun v =>
    odd_of_add_two (deg_symmDiff_eq O F v) (hO.2 v) (hF.2 v)⟩

private lemma isEvenSub_symmDiff_of_odd_odd {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {O Y : Finset (Sym2 V)}
    (hO : IsOddSub G O) (hY : IsOddSub G Y) : IsEvenSub G (symmDiff O Y) :=
  ⟨symmDiff_subset_of_subset hO.1 hY.1, fun v =>
    even_of_odd_odd (deg_symmDiff_eq O Y v) (hO.2 v) (hY.2 v)⟩

end OMA.S_mo_464445

theorem OMA.solution : type_of% @OMA.S_mo_464445.main := by
  intro V _ _ G _
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨Finset.empty_subset _, fun v => by simp [OMA.S_mo_464445.deg]⟩
  · intro A B hA hB
    exact OMA.S_mo_464445.isEvenSub_symmDiff G hA hB
  · intro O hO
    refine ⟨?_, ?_, ?_⟩
    · intro F hF
      exact OMA.S_mo_464445.isOddSub_symmDiff_of_odd_even G hO hF
    · intro F₁ _ F₂ _ hEq
      have h := congrArg (symmDiff O) hEq
      simpa [symmDiff_symmDiff_cancel_left] using h
    · intro Y hY
      refine ⟨symmDiff O Y, OMA.S_mo_464445.isEvenSub_symmDiff_of_odd_odd G hO hY, ?_⟩
      simp [symmDiff_symmDiff_cancel_left]
