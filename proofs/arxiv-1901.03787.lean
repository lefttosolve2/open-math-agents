import OMAStatements.S_arxiv_1901_03787
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03787.main := by
  intro p w hw c top
  have hc : ∀ i, c i = min (p - 1) (w.1 i + w.2 i) := fun i => by
    simp [c, Finsupp.mapRange_apply]
  have hw' : ∀ i, w.1 i ≤ p - 1 := hw
  refine ⟨fun i => by simp only [top]; rw [hc]; omega, ⟨c - w.1, fun i => ?_, ?_, ?_⟩, ?_⟩
  · simp only [top, Finsupp.tsub_apply]; omega
  · ext i; simp only [top, Finsupp.tsub_apply]; have := hc i; have := hw' i; omega
  · ext i; simp only [top, Finsupp.tsub_apply, Finsupp.add_apply]; have := hc i; omega
  · rintro x hx ⟨m, hm, h1, h2⟩
    have hx' : ∀ i, x.1 i ≤ p - 1 := hx
    refine ⟨c - x.1, fun i => ?_, ?_, ?_⟩
    · simp only [top, Finsupp.tsub_apply]; omega
    · ext i
      have e1 := congrArg (fun f => f i) h1
      have e2 := congrArg (fun f => f i) h2
      simp only [top, Finsupp.tsub_apply, Finsupp.add_apply] at e1 e2 ⊢
      have := hc i; have := hm i; have := hx' i; have := hw' i
      omega
    · ext i
      have e1 := congrArg (fun f => f i) h1
      have e2 := congrArg (fun f => f i) h2
      simp only [top, Finsupp.tsub_apply, Finsupp.add_apply] at e1 e2 ⊢
      have := hc i; have := hm i; have := hx' i; have := hw' i
      omega
