import OMAReductions.R_Erdos159_erdos_159_R1_H1_R2
-- Step Erdos159.erdos_159.R1.H1.R2.H1: hypothesis H1 of reduction Erdos159.erdos_159.R1.H1.R2
-- Credit: @ehsanmok

open Finset SimpleGraph in
theorem OMA.solution : OMA.R_Erdos159_erdos_159_R1_H1_R2.H1 := by
  classical
  intro m G hC I T
  have c4 : ∀ x y v w : Fin m, x ≠ y → v ≠ w → G.Adj v x → G.Adj v y →
      G.Adj w x → G.Adj w y → False := by
    intro x y v w hxy hvw hvx hvy hwx hwy
    have hxv : x ≠ v := hvx.ne.symm
    have hyv : y ≠ v := hvy.ne.symm
    have hxw : x ≠ w := hwx.ne.symm
    have hyw : y ≠ w := hwy.ne.symm
    have hxv' := hvx.symm
    have hyv' := hvy.symm
    have hxw' := hwx.symm
    have hyw' := hwy.symm
    let f : Fin 4 → Fin m := ![x, v, y, w]
    have hf : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → G.Adj (f i) (f j) := by
      intro i j h
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd h (by decide)
        | simpa [f] using ‹_›
    have hinj : Function.Injective f := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [f]
    exact hC ⟨Hom.toCopy ⟨f, hf _ _⟩ hinj⟩
  calc ∑ v ∈ T, (I.filter (G.Adj v)).offDiag.card
      = (T.biUnion fun v => (I.filter (G.Adj v)).offDiag).card := by
        rw [card_biUnion]
        intro v _ w _ hvw
        rw [Function.onFun, Finset.disjoint_left]
        rintro ⟨x, y⟩ h1 h2
        simp only [mem_offDiag, mem_filter] at h1 h2
        exact c4 x y v w h1.2.2 hvw h1.1.2 h1.2.1.2 h2.1.2 h2.2.1.2
    _ ≤ I.offDiag.card :=
        card_le_card (biUnion_subset.2 fun v _ => offDiag_mono (filter_subset _ _))
