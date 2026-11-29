import OMAStatements.S_mo_381631
import Mathlib

/-!
# Disproof of mo-381631 (MathOverflow 381631)

AI-assisted (Claude). Credit: @timlantin.
Source: https://mathoverflow.net/questions/381631

Counterexample at n = 5: a = (2,1,1,0,0), b = (1,3,0,2,2), a + b = (3,4,1,2,2).
All three are graphical, but vertices 3,4 are isolated in any realisation of a, forcing
edge 01 in G_a; vertex 2 is isolated in any realisation of b, forcing edge 01 in G_b.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381631.main) := by
  intro h
  -- graph from a symmetric irreflexive Bool relation
  have mk : ∀ (M : Fin 5 → Fin 5 → Bool) (d : Fin 5 → ℕ),
      (∀ i j, M i j = true → M j i = true) → (∀ i, ¬ M i i = true) →
      (∀ v, (Finset.univ.filter (fun w => M v w = true)).card = d v) →
      OMA.S_mo_381631.Graphical d := by
    intro M d hs hl hc
    refine ⟨⟨fun i j => M i j = true, by constructor; intros; apply hs; assumption, ⟨fun i => hl i⟩⟩, ?_⟩
    intro v
    exact ⟨Finset.univ.filter (fun w => M v w = true), by simp, hc v⟩
  have key : ∀ (G : SimpleGraph (Fin 5)) (s t : Finset (Fin 5)) (v : Fin 5),
      (∀ w, w ∈ s ↔ G.Adj v w) → (∀ w, w ∉ t → ¬ G.Adj v w) → s.card = t.card → s = t := by
    intro G s t v h1 h2 h3
    exact Finset.eq_of_subset_of_card_le
      (fun w hw => by_contra fun hn => h2 w hn ((h1 w).mp hw)) (le_of_eq h3.symm)
  have iso : ∀ (G : SimpleGraph (Fin 5)) (d : Fin 5 → ℕ) (v : Fin 5),
      OMA.S_mo_381631.HasDegrees G d → d v = 0 → ∀ w, ¬ G.Adj w v := by
    intro G d v hG hv w hw
    obtain ⟨s, hs, hc⟩ := hG v
    have : s = ∅ := Finset.card_eq_zero.mp (hc.trans hv)
    have hm := (hs w).mpr hw.symm
    rw [this] at hm
    exact absurd hm (Finset.notMem_empty w)
  have ga : OMA.S_mo_381631.Graphical (![2,1,1,0,0] : Fin 5 → ℕ) :=
    mk (fun i j => decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0)])) _
      (by decide) (by decide) (by decide)
  have gb : OMA.S_mo_381631.Graphical (![1,3,0,2,2] : Fin 5 → ℕ) :=
    mk (fun i j => decide ((i.val, j.val) ∈ [(0,1),(1,0),(1,3),(3,1),(1,4),(4,1),(3,4),(4,3)])) _
      (by decide) (by decide) (by decide)
  have gc : OMA.S_mo_381631.Graphical ((![2,1,1,0,0] : Fin 5 → ℕ) + ![1,3,0,2,2]) :=
    mk (fun i j => decide ((i.val, j.val) ∈
        [(0,1),(1,0),(1,2),(2,1),(1,3),(3,1),(1,4),(4,1),(0,3),(3,0),(0,4),(4,0)])) _
      (by decide) (by decide) (by decide)
  obtain ⟨Ga, Gb, hd, ha, hb⟩ := h 5 _ _ ga gb gc
  have a3 := iso Ga _ 3 ha rfl
  have a4 := iso Ga _ 4 ha rfl
  have b2 := iso Gb _ 2 hb rfl
  have hA : Ga.Adj 0 1 := by
    obtain ⟨s, hs, hc⟩ := ha 0
    have e : s = {1, 2} := key Ga s {1, 2} 0 hs (by
      intro w hw
      fin_cases w
      · exact Ga.loopless.irrefl _
      · exact absurd (by decide) hw
      · exact absurd (by decide) hw
      · exact a3 0
      · exact a4 0) (hc.trans (by decide))
    exact (hs 1).mp (by rw [e]; decide)
  have hB : Gb.Adj 1 0 := by
    obtain ⟨s, hs, hc⟩ := hb 1
    have e : s = {0, 3, 4} := key Gb s {0, 3, 4} 1 hs (by
      intro w hw
      fin_cases w
      · exact absurd (by decide) hw
      · exact Gb.loopless.irrefl _
      · exact b2 1
      · exact absurd (by decide) hw
      · exact absurd (by decide) hw) (hc.trans (by decide))
    exact (hs 0).mp (by rw [e]; decide)
  have hbot : (Ga ⊓ Gb).Adj 0 1 := ⟨hA, hB.symm⟩
  have := (disjoint_iff_inf_le.mp hd) hbot
  simp at this
