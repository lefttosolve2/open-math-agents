import OMAStatements.S_arxiv_2302_00352

open OMA.S_arxiv_2302_00352

namespace OMA.X_arxiv_2302_00352

private theorem legal_eq {V : Type} (G : SimpleGraph V) (k : ℕ) :
    (fun H => IsFlip Gᶜ H k) = (fun H => IsFlip G H k) := by
  classical
  funext H
  apply propext
  constructor <;> rintro ⟨p,t,ht,h⟩ <;>
    refine ⟨p,fun a b => ¬ t a b,⟨fun a b hab hba => hab (ht.symm b a hba)⟩,?_⟩ <;>
    intro v w hvw <;>
    specialize h v w hvw <;> simp only [SimpleGraph.compl_adj,hvw,true_and] at * <;> tauto

private theorem change_start {V : Type} (G H S : SimpleGraph V) (k : ℕ) (r : ℕ∞)
    (hw : ∀ v, Wins (fun F => IsFlip G F k) r H v)
    (hH : 0 < k → IsFlip G H k) : ∀ v, Wins (fun F => IsFlip G F k) r S v := by
  intro v
  have hk : 0 < k := by
    cases hw v with
    | move _ _ R hR _ =>
      obtain ⟨p,_,_,_⟩ := hR
      exact Nat.zero_lt_of_lt (p v).isLt
  exact Wins.move S v H (hH hk) (fun w _ _ => hw w)

private theorem self_flip {V : Type} (G : SimpleGraph V) (k : ℕ) (hk : 0 < k) :
    IsFlip G G k := by
  refine ⟨fun _ => ⟨0,hk⟩,fun _ _ => False,⟨fun _ _ h => h⟩,?_⟩
  intro v w _
  simp

end OMA.X_arxiv_2302_00352

open OMA.X_arxiv_2302_00352 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_00352.main := by
  intro V _ G r
  unfold flipWidth
  congr 1
  ext k
  simp only [Set.mem_setOf_eq]
  have hEq := legal_eq G k
  constructor
  · intro h
    refine change_start G Gᶜ G k r ?_ ?_
    · simpa only [hEq] using h
    · intro hk
      have h := self_flip Gᶜ k hk
      exact congrFun hEq Gᶜ ▸ h
  · intro h
    rw [hEq]
    exact change_start G G Gᶜ k r h (self_flip G k)
