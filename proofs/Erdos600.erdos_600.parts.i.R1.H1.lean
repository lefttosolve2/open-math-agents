import OMAReductions.R_Erdos600_erdos_600_parts_i_R1
import Mathlib

namespace OMA.Aux_Erdos600_erdos_600_parts_i_R1_H1

open scoped Classical in
/-- Triangles through an edge correspond to common neighbours of its endpoints. -/
lemma tri_card {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) (huv : G.Adj u v) :
    (G.trianglesContaining s(u, v)).card =
      (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w).card := by
  symm
  have hne : u ≠ v := G.ne_of_adj huv
  apply Finset.card_bij (fun w _ => ({u, v, w} : Finset (Fin n)))
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [SimpleGraph.trianglesContaining, Finset.mem_filter,
      SimpleGraph.mem_cliqueFinset_iff]
    refine ⟨SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, hw.1, hw.2⟩, ?_⟩
    intro x hx
    simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> simp
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hau : a ≠ u := (G.ne_of_adj ha.1).symm
    have hav : a ≠ v := (G.ne_of_adj ha.2).symm
    have hmem : a ∈ ({u, v, b} : Finset (Fin n)) := by rw [← hab]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact absurd h hau
    · exact absurd h hav
    · exact h
  · intro t ht
    simp only [SimpleGraph.trianglesContaining, Finset.mem_filter,
      SimpleGraph.mem_cliqueFinset_iff] at ht
    obtain ⟨hclique, hsub⟩ := ht
    have hu : u ∈ t := hsub (by simp)
    have hv : v ∈ t := hsub (by simp)
    have hcard : t.card = 3 := hclique.card_eq
    have h2 : ((t.erase u).erase v).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hv⟩),
        Finset.card_erase_of_mem hu, hcard]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h2
    have hwmem : w ∈ (t.erase u).erase v := by rw [hw]; simp
    simp only [Finset.mem_erase] at hwmem
    obtain ⟨hwv, hwu, hwt⟩ := hwmem
    refine ⟨w, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hclique.isClique hu hwt (Ne.symm hwu), hclique.isClique hv hwt (Ne.symm hwv)⟩
    · apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [hcard]
        exact (Finset.card_eq_three.mpr ⟨u, v, w, hne, Ne.symm hwu, Ne.symm hwv, rfl⟩).ge

open scoped Classical in
lemma prop_top (n r : ℕ) : Erdos600.Erdos600Prop n (n.choose 2 + 1) r := by
  intro G hG
  exfalso
  have h := G.card_edgeFinset_le_card_choose_two
  simp only [Fintype.card_fin] at h
  omega

lemma prop_mem (n r : ℕ) : Erdos600.Erdos600Prop n (Erdos600.eFunction n r) r :=
  Nat.sInf_mem (s := {e : ℕ | Erdos600.Erdos600Prop n e r}) ⟨_, prop_top n r⟩

lemma prop_mono {n e e' r : ℕ} (h : Erdos600.Erdos600Prop n e r) (hle : e ≤ e') :
    Erdos600.Erdos600Prop n e' r :=
  fun G hG => h G (le_trans hle hG)

lemma not_prop_zero (n r : ℕ) : ¬ Erdos600.Erdos600Prop n 0 r := by
  intro h
  obtain ⟨uv, huv, -⟩ := h ⊥ (Nat.zero_le _) (by simp)
  simp at huv

end OMA.Aux_Erdos600_erdos_600_parts_i_R1_H1

open OMA.Aux_Erdos600_erdos_600_parts_i_R1_H1 in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos600_erdos_600_parts_i_R1.H1 := by
  intro h r hr
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨M, hM⟩ := exists_nat_ge b
  obtain ⟨N, hN⟩ := h r M hr
  refine ⟨N, fun n hn => ?_⟩
  have key : Erdos600.eFunction n r + M ≤ Erdos600.eFunction n (r + 1) := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < Erdos600.eFunction n r := by
      rcases Nat.eq_zero_or_pos (Erdos600.eFunction n r) with h0 | h0
      · exact absurd (h0 ▸ prop_mem n r) (not_prop_zero n r)
      · exact h0
    have hnot : ¬ Erdos600.Erdos600Prop n (Erdos600.eFunction n r - 1) r := by
      intro hp
      have h1 : Erdos600.eFunction n r ≤ Erdos600.eFunction n r - 1 :=
        Nat.sInf_le (s := {e : ℕ | Erdos600.Erdos600Prop n e r}) hp
      omega
    unfold Erdos600.Erdos600Prop at hnot
    push Not at hnot
    obtain ⟨G, hGe, htri, hlt'⟩ := hnot
    obtain ⟨H, hHe, hH⟩ := hN n hn (Erdos600.eFunction n r - 1) ⟨G, hGe, fun u v huv => by
      have hmem : s(u, v) ∈ G.edgeFinset := by simpa using huv
      rw [← tri_card G u v huv]
      exact ⟨Finset.card_pos.mpr (htri _ hmem), hlt' _ hmem⟩⟩
    have hP : Erdos600.Erdos600Prop n (Erdos600.eFunction n r - 1 + M) (r + 1) :=
      prop_mono (prop_mem n (r + 1)) (by omega)
    obtain ⟨uv, huv, hc⟩ := hP H hHe (fun uv huv => by
      induction uv using Sym2.ind with
      | _ u v =>
        have hadj : H.Adj u v := by simpa using huv
        rw [← Finset.card_pos, tri_card H u v hadj]
        exact (hH u v hadj).1)
    induction uv using Sym2.ind with
    | _ u v =>
      have hadj : H.Adj u v := by simpa using huv
      have h3 := (hH u v hadj).2
      rw [tri_card H u v hadj] at hc
      omega
  have key' : (Erdos600.eFunction n r : ℝ) + M ≤ Erdos600.eFunction n (r + 1) := by
    exact_mod_cast key
  linarith
