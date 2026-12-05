import OMAReductions.R_Erdos713_erdos_713_parts_ii_R2_H2_R1

/-!
Proof of `Erdos713.erdos_713.parts.ii.R2.H2.R1.H1`.

1. **Non-emptiness (`r ≠ 0`)**: if `r = 0`, every graph on `Fin n` contains `F : SimpleGraph (Fin 0)`
   via `Fin.elim0`, so the set of `F`-free graphs on `Fin n` is empty and `extremalNumber n F = 0`
   for all `n`, contradicting `¬ (fun n => (extremalNumber n F : ℝ)) =o[atTop] (fun n => n ^ α)`.
2. **`4 ≤ r`, `r ≤ |E(F)|`, `4 ≤ |E(F)|`**: pick `v₀ : Fin r` and a `2`-coloring `c : F.Coloring (Fin 2)`.
   From `2 ≤ F.degree v₀`, choose distinct neighbors `u ≠ w` of `v₀`; both receive the unique
   color distinct from `c v₀`, so `c u = c w`. From `2 ≤ F.degree u`, choose a neighbor `z ≠ v₀`
   of `u`; then `c z ≠ c u = c w`, forcing `{v₀, u, w, z}` to be four distinct vertices, hence
   `4 ≤ r`. Handshaking `2 * |E(F)| = ∑ v, deg v ≥ 2 * r` gives `r ≤ |E(F)|` and `4 ≤ |E(F)|`.
-/

namespace OMA.P_Erdos713_erdos_713_parts_ii_R2_H2_R1_H1

open Filter Asymptotics SimpleGraph Finset
open scoped Classical

private lemma extremalNumber_fin_zero (F : SimpleGraph (Fin 0)) (n : ℕ) :
    extremalNumber n F = 0 := by
  unfold SimpleGraph.extremalNumber
  have hemp : (Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ F ⊑ G)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro G _
    push Not
    refine ⟨{ toHom := { toFun := Fin.elim0, map_rel' := fun {a _} _ => a.elim0 }, injective' := fun a => a.elim0 }⟩
  rw [hemp, Finset.sup_empty]
  rfl

end OMA.P_Erdos713_erdos_713_parts_ii_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_ii_R2_H2_R1.H1 := by
  classical
  intro r F hbip hdeg α _ hno
  have hrpos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    apply hno
    have hzero : (fun n : ℕ => (SimpleGraph.extremalNumber n F : ℝ)) = (fun _ => (0 : ℝ)) := by
      ext n
      rw [OMA.P_Erdos713_erdos_713_parts_ii_R2_H2_R1_H1.extremalNumber_fin_zero F n]
      simp
    rw [hzero]
    exact Asymptotics.isLittleO_zero _ _
  let v₀ : Fin r := ⟨0, hrpos⟩
  obtain ⟨c⟩ := hbip
  have h1 : 1 < (F.neighborFinset v₀).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg v₀
  obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp h1
  rw [SimpleGraph.mem_neighborFinset] at hu hw
  have h2 : 1 < (F.neighborFinset u).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg u
  obtain ⟨z, hz, hzv₀⟩ := Finset.exists_mem_ne h2 v₀
  rw [SimpleGraph.mem_neighborFinset] at hz
  have hcu : c u ≠ c v₀ := c.valid hu.symm
  have hcw : c w ≠ c v₀ := c.valid hw.symm
  have hcz : c z ≠ c u := c.valid hz.symm
  have hcuw : c u = c w := by
    have h0 := (c v₀).isLt; have h1' := (c u).isLt; have h2' := (c w).isLt
    ext
    have hne1 : (c u).val ≠ (c v₀).val := fun h => hcu (Fin.ext h)
    have hne2 : (c w).val ≠ (c v₀).val := fun h => hcw (Fin.ext h)
    omega
  have hzw : z ≠ w := fun h => hcz (h ▸ hcuw.symm)
  have hzu : z ≠ u := fun h => hcz (h ▸ rfl)
  have hv₀u : v₀ ≠ u := F.ne_of_adj hu
  have hv₀w : v₀ ≠ w := F.ne_of_adj hw
  have h4 : 4 ≤ r := by
    let S : Finset (Fin r) := {v₀, u, w, z}
    have hcard : S.card = 4 := by
      have h_v₀ : v₀ ∉ ({u, w, z} : Finset (Fin r)) := by
        simp [hv₀u, hv₀w, hzv₀.symm]
      have h_u : u ∉ ({w, z} : Finset (Fin r)) := by
        simp [huw, hzu.symm]
      have h_w : w ∉ ({z} : Finset (Fin r)) := by
        simp [hzw.symm]
      simp only [S, Finset.card_insert_of_notMem h_v₀, Finset.card_insert_of_notMem h_u,
        Finset.card_insert_of_notMem h_w, Finset.card_singleton]
    have hle : S.card ≤ (Finset.univ : Finset (Fin r)).card :=
      Finset.card_le_card (Finset.subset_univ S)
    rw [hcard, Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  have hhand := F.sum_degrees_eq_twice_card_edges
  have hsum : 2 * r ≤ ∑ v : Fin r, F.degree v := by
    calc 2 * r = ∑ _v : Fin r, 2 := by simp [mul_comm]
      _ ≤ ∑ v : Fin r, F.degree v := Finset.sum_le_sum fun v _ => hdeg v
  exact ⟨h4, by omega, by omega⟩
