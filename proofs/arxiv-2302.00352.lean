import OMAStatements.S_arxiv_2302_00352

namespace OMA.P_arxiv_2302_00352

open OMA.S_arxiv_2302_00352

private lemma isFlip_compl_iff {V : Type} (G H : SimpleGraph V) (k : ℕ) :
    IsFlip Gᶜ H k ↔ IsFlip G H k := by
  constructor
  · rintro ⟨part, toggle, hsymm, hadj⟩
    refine ⟨part, fun i j => ¬ toggle i j, ⟨fun i j h => mt (hsymm.symm j i) h⟩, fun v w hvw => ?_⟩
    have h1 := hadj v w hvw
    rw [SimpleGraph.compl_adj] at h1
    tauto
  · rintro ⟨part, toggle, hsymm, hadj⟩
    refine ⟨part, fun i j => ¬ toggle i j, ⟨fun i j h => mt (hsymm.symm j i) h⟩, fun v w hvw => ?_⟩
    have h1 := hadj v w hvw
    rw [SimpleGraph.compl_adj]
    tauto

private lemma isFlip_compl_self {V : Type} (G : SimpleGraph V) {k : ℕ} (hk : 0 < k) :
    IsFlip Gᶜ G k := by
  refine ⟨fun _ => ⟨0, hk⟩, fun _ _ => True, ⟨fun _ _ _ => trivial⟩, fun v w hvw => ?_⟩
  rw [SimpleGraph.compl_adj]
  tauto

private lemma wins_compl_of_wins {V : Type} (G : SimpleGraph V) (r : ℕ∞) (k : ℕ)
    (hW : ∀ v, Wins (fun H ↦ IsFlip G H k) r G v) :
    ∀ v, Wins (fun H ↦ IsFlip Gᶜ H k) r Gᶜ v := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro v
    cases hW v with
    | move _ _ _ hH _ =>
      rcases hH with ⟨part, _, _, _⟩
      exact (part v).elim0
  · have hpred : (fun H ↦ IsFlip Gᶜ H k) = (fun H ↦ IsFlip G H k) :=
      funext fun H => propext (isFlip_compl_iff G H k)
    intro v
    refine Wins.move Gᶜ v G (isFlip_compl_self G hk) ?_
    intro w _ _
    rw [hpred]
    exact hW w

theorem solution : type_of% @OMA.S_arxiv_2302_00352.main := by
  intro V _ G r
  unfold flipWidth
  congr 1
  ext k
  exact ⟨fun h => by simpa [compl_compl] using wins_compl_of_wins Gᶜ r k h,
    wins_compl_of_wins G r k⟩

end OMA.P_arxiv_2302_00352

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_00352.main :=
  OMA.P_arxiv_2302_00352.solution
