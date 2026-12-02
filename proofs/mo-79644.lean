import OMAStatements.S_mo_79644

open Set Finset OMA.S_mo_79644

namespace OMA.X_mo_79644

private def WindowRel (G : Subgroup (Equiv.Perm ℕ)) (n : ℕ) (r : Fin n → Fin n → Prop) : Prop :=
  StrictOrder r ∧ ∀ (g : G) (a b c d : Fin n),
    (g.val a = c) → (g.val b = d) → (r a b ↔ r c d)

private theorem restrict_of_le (G : Subgroup (Equiv.Perm ℕ)) {n m : ℕ} (hnm : n ≤ m)
    {r : ℕ → ℕ → Bool}
    (hm : WindowRel G m (fun i j => r i j = true)) :
    WindowRel G n (fun i j => r i j = true) := by
  let c : Fin n → Fin m := Fin.castLE hnm
  refine ⟨⟨fun i => hm.1.1 (c i), fun i j k => hm.1.2.1 (c i) (c j) (c k), ?_⟩, ?_⟩
  · intro i j hij
    exact hm.1.2.2 (c i) (c j) (fun he => hij (Fin.ext (congrArg (fun j : Fin m => j.val) he)))
  · intro g a b x y hx hy
    exact hm.2 g (c a) (c b) (c x) (c y) hx hy

end OMA.X_mo_79644

open OMA.X_mo_79644

theorem OMA.solution : type_of% @OMA.S_mo_79644.main := by
  classical
  intro G
  constructor
  · rintro ⟨r, ⟨h₁,h₂,h₃⟩, hinv⟩ n
    refine ⟨fun a b => r a b, ⟨fun x => h₁ x, fun x y z => h₂ x y z, ?_⟩, ?_⟩
    · intro x y hxy
      exact h₃ x y (fun he => hxy (Fin.ext he))
    · intro g a b c d ha hb
      simpa only [ha, hb] using hinv g a b
  · intro h
    let C (n : ℕ) : Set (ℕ → ℕ → Bool) :=
      {r | WindowRel G n (fun i j => r i j = true)}
    have hclosed (n : ℕ) : IsClosed (C n) := by
      let V : Set (Fin n → Fin n → Bool) := {r | WindowRel G n (fun i j => r i j = true)}
      have hcont : Continuous (fun (r : ℕ → ℕ → Bool) (i j : Fin n) => r i j) :=
        continuous_pi fun i => continuous_pi fun j => (continuous_apply j.val).comp (continuous_apply i.val)
      exact (isClosed_discrete (s := V)).preimage hcont
    have hone (m : ℕ) : (C m).Nonempty := by
      obtain ⟨o, ho⟩ := h m
      let z (i j : ℕ) : Bool :=
        if hi : i < m then if hj : j < m then decide (o ⟨i,hi⟩ ⟨j,hj⟩) else false else false
      have hz : (fun i j : Fin m => z i j = true) = o := by
        funext i j
        simp [z, i.isLt, j.isLt]
      exact ⟨z, show WindowRel G m (fun i j => z i j = true) from hz.symm ▸ ho⟩
    have hfin (F : Finset ℕ) : (⋂ n ∈ F, C n).Nonempty := by
      obtain ⟨r, hr⟩ := hone (F.sup id)
      exact ⟨r, mem_iInter.2 fun n => mem_iInter.2 fun hn =>
        restrict_of_le G (le_sup (f := id) hn) hr⟩
    obtain ⟨r, hr⟩ := CompactSpace.iInter_nonempty hclosed hfin
    have hs (n : ℕ) : WindowRel G n (fun i j => r i j = true) := mem_iInter.mp hr n
    refine ⟨fun i j => r i j = true, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      exact (hs (i+1)).1.1 ⟨i, by omega⟩
    · intro i j k
      let n := i + j + k + 1
      exact (hs n).1.2.1 ⟨i, by dsimp [n]; omega⟩ ⟨j, by dsimp [n]; omega⟩ ⟨k, by dsimp [n]; omega⟩
    · intro i j hij
      let n := i + j + 1
      exact (hs n).1.2.2 ⟨i, by dsimp [n]; omega⟩ ⟨j, by dsimp [n]; omega⟩
        (fun he => hij (congrArg Fin.val he))
    · intro g i j
      let n := i + j + g.val i + g.val j + 1
      exact (hs n).2 g ⟨i, by dsimp [n]; omega⟩ ⟨j, by dsimp [n]; omega⟩
        ⟨g.val i, by dsimp [n]; omega⟩ ⟨g.val j, by dsimp [n]; omega⟩ rfl rfl
