import OMAStatements.S_arxiv_1806_11265
import Mathlib

open OMA.S_arxiv_1806_11265

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1806_11265.main) := by
  intro h
  let par : Fin 14 → Fin 14 := ![1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2]
  let T : SimpleGraph (Fin 14) :=
    { Adj := fun a b => a ≠ b ∧ (par a = b ∨ par b = a)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
  have hpar : ∀ a, a ≠ 1 → T.Adj a (par a) := by decide
  have hreach : ∀ a, T.Reachable a 1 := fun a =>
    if h1 : a = 1 then h1 ▸ .refl _
    else if h2 : par a = 1 then (h2 ▸ hpar a h1).reachable
    else (hpar a h1).reachable.trans
      ((show par (par a) = 1 by revert a h1 h2; decide) ▸ hpar (par a) h2).reachable
  have hconn : T.Connected := ⟨fun u v => (hreach u).trans (hreach v).symm⟩
  have hch : IsChoosable T 2 := by
    intro L hL
    choose g hg1 hg2 using fun v c => Finset.exists_mem_ne (by rw [hL v]; decide) c
    let f a := if a = 1 then g 1 0 else if par a = 1 then g a (g 1 0) else g a (g (par a) (g 1 0))
    have hkey : ∀ a, a ≠ 1 → f a ≠ f (par a) := fun a ha => by
      by_cases hp : par a = 1
      · simp [f, ha, hp, hg2]
      · have hpp : par (par a) = 1 := by revert a ha hp; decide
        simp [f, ha, hp, hpp, hg2]
    refine ⟨f, fun a => by dsimp [f]; split_ifs with h1; (rw [h1]; exact hg1 _ _); exact hg1 _ _; exact hg1 _ _, ?_⟩
    rintro u v ⟨hne, h | h⟩
    · exact h ▸ hkey u (by rintro rfl; exact hne h)
    · exact (h ▸ hkey v (by rintro rfl; exact hne h.symm)).symm
  have hbal : HasBalancedBipartition T := ⟨{1, 3, 4, 5, 11, 12, 13}, by decide, by decide, by decide⟩
  let L : Fin 14 → Finset ℕ :=
    ![{1, 3}, {1, 2}, {2, 3}, {2, 3}, {2, 3}, {2, 3}, {1, 2}, {1, 2}, {1, 2}, {1, 2}, {1, 2},
      {1, 3}, {1, 3}, {1, 3}]
  obtain ⟨f, ⟨hm, hp⟩, hc⟩ := ((h (Fin 14) T hconn).2 ⟨hch, hbal⟩) L (by unfold IsAssignment; decide)
  have q : ∀ v, v ≠ 1 → f v ≠ f (par v) := fun v hv => hp v (par v) (hpar v hv)
  have h0 : f 0 = 1 ∨ f 0 = 3 := by simpa [L] using hm 0
  have h1 : f 1 = 1 ∨ f 1 = 2 := by simpa [L] using hm 1
  have h2 : f 2 = 2 ∨ f 2 = 3 := by simpa [L] using hm 2
  have h01 : f 0 ≠ f 1 := q 0 (by decide)
  have h21 : f 2 ≠ f 1 := q 2 (by decide)
  rcases h1 with h1 | h1
  · have hsub : ({3, 4, 5, 6, 7, 8, 9, 10} : Finset (Fin 14)) ⊆ Finset.univ.filter (f · = 2) := by
      intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hq := q v (by revert v hv; decide)
      have hv' := hm v
      fin_cases v <;> simp_all [L, par]
    have hle := Finset.card_le_card hsub
    have h7 := hc 2; simp at h7
    have h8 : ({3, 4, 5, 6, 7, 8, 9, 10} : Finset (Fin 14)).card = 8 := by decide
    omega
  · have hsub : ({6, 7, 8, 9, 10, 11, 12, 13} : Finset (Fin 14)) ⊆ Finset.univ.filter (f · = 1) := by
      intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hq := q v (by revert v hv; decide)
      have hv' := hm v
      fin_cases v <;> simp_all [L, par]
    have hle := Finset.card_le_card hsub
    have h7 := hc 1; simp at h7
    have h8 : ({6, 7, 8, 9, 10, 11, 12, 13} : Finset (Fin 14)).card = 8 := by decide
    omega
