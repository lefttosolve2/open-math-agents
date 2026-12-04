import OMAStatements.S_arxiv_2012_08999
import Mathlib

open OMA.S_arxiv_2012_08999

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_08999.main := by
  intro _X _J _inst _n center radius layer _cover h i x hx
  rw [Set.mem_iUnion] at hx
  rcases hx with ⟨j, hx⟩
  rw [Set.mem_iUnion] at hx
  rcases hx with ⟨hij, hxj⟩
  rw [Metric.mem_ball] at hxj
  by_cases hij_eq : i = layer j
  · rw [Set.mem_iUnion]
    refine ⟨j, ?_⟩
    rw [Set.mem_iUnion]
    refine ⟨Eq.symm hij_eq, ?_⟩
    rw [Metric.mem_ball]
    have hd1 : dist x x ≤ dist x (center j) + dist (center j) x :=
      dist_triangle x (center j) x
    have hd2 : dist x x = 0 := dist_self x
    have hd3 : dist (center j) x = dist x (center j) := dist_comm (center j) x
    linarith
  · have hij_lt : i < layer j := lt_of_le_of_ne hij hij_eq
    rcases h with ⟨_, hlayer⟩
    rcases hlayer i j hij_lt with ⟨k, hk_layer, hk_rad, h_inter⟩
    rcases h_inter with ⟨y, hy⟩
    rw [Set.mem_inter_iff] at hy
    rcases hy with ⟨hyj, hyk⟩
    rw [Metric.mem_ball] at hyj hyk
    rw [Set.mem_iUnion]
    refine ⟨k, ?_⟩
    rw [Set.mem_iUnion]
    refine ⟨hk_layer, ?_⟩
    rw [Metric.mem_ball]
    have ht1 : dist x (center k) ≤ dist x y + dist y (center k) :=
      dist_triangle x y (center k)
    have ht2 : dist x y ≤ dist x (center j) + dist (center j) y :=
      dist_triangle x (center j) y
    have hsymm : dist (center j) y = dist y (center j) := dist_comm (center j) y
    linarith
