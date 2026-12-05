import OMAStatements.S_arxiv_2308_04015
import Mathlib

/-!
Disproof. Take g = 1, n = 1, μ = (1), σ = 1. Then d = 1 and r = 2, and a factorization needs
transpositions (a, b) with a < b in Fin 1, which do not exist. So the Hurwitz polynomial is 0,
and 0 is not real-rooted (it vanishes at i).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2308_04015.main) := by
  intro h
  have hd : OMA.S_arxiv_2308_04015.edgeCount (fun _ : Fin 1 => 1) = 1 := by
    simp [OMA.S_arxiv_2308_04015.edgeCount]
  have hc : OMA.S_arxiv_2308_04015.allCycleLengths
      (1 : Equiv.Perm (Fin (OMA.S_arxiv_2308_04015.edgeCount (fun _ : Fin 1 => 1)))) =
      OMA.S_arxiv_2308_04015.faceLengths (fun _ : Fin 1 => 1) := by
    simp [OMA.S_arxiv_2308_04015.allCycleLengths, OMA.S_arxiv_2308_04015.faceLengths, hd]
  obtain ⟨h1, -⟩ := h 1 1 (fun _ => 1) le_rfl (fun _ => le_rfl) 1 hc
  have h0 : OMA.S_arxiv_2308_04015.hurwitz 1 (fun _ : Fin 1 => 1) 1 = 0 := by
    dsimp only [OMA.S_arxiv_2308_04015.hurwitz]
    rw [Finset.sum_eq_zero, mul_zero]
    classical
    intro ab hab'
    have hab := Finset.mem_filter.mp hab'
    have hr : 0 < OMA.S_arxiv_2308_04015.edgeCount (fun _ : Fin 1 => 1) + 2 * 1 + 1 - 2 := by
      rw [hd]
      norm_num
    have h2 := hab.2.1 ⟨0, hr⟩
    have h3 := (ab ⟨0, hr⟩).2.isLt
    rw [Fin.lt_def] at h2
    omega
  have := h1 Complex.I (by simp [h0])
  simp at this
