import OMAStatements.S_mo_381631
import Mathlib

namespace OMA.Aux_mo_381631
open OMA.S_mo_381631

def mk (r : Fin 5 → Fin 5 → Bool) : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel (fun a b => r a b = true)

lemma mk_deg (r : Fin 5 → Fin 5 → Bool) (d : Fin 5 → ℕ)
    (h : ∀ v, (Finset.univ.filter (fun w => (v != w && (r v w || r w v)) = true)).card = d v) :
    HasDegrees (mk r) d := fun v =>
  ⟨Finset.univ.filter (fun w => (v != w && (r v w || r w v)) = true), by
    intro w
    simp only [mk, SimpleGraph.fromRel_adj, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true]
    , h v⟩

lemma zero_deg {G : SimpleGraph (Fin 5)} {d : Fin 5 → ℕ} (h : HasDegrees G d) (v : Fin 5)
    (hv : d v = 0) (w : Fin 5) : ¬ G.Adj v w := by
  obtain ⟨s, hs, hc⟩ := h v
  rw [hv, Finset.card_eq_zero] at hc
  subst hc
  simpa using (hs w).not

end OMA.Aux_mo_381631

open OMA.S_mo_381631 OMA.Aux_mo_381631 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381631.main) := by
  intro H
  let a : Fin 5 → ℕ := ![2,1,1,0,0]
  let b : Fin 5 → ℕ := ![1,3,0,2,2]
  have ga : Graphical a := ⟨mk (fun x y => (x = 0 && (y = 1 || y = 2))), mk_deg _ _ (by decide)⟩
  have gb : Graphical b := ⟨mk (fun x y => (x = 1 && (y = 0 || y = 3 || y = 4)) || (x = 3 && y = 4)), mk_deg _ _ (by decide)⟩
  have gc : Graphical (a + b) := ⟨mk (fun x y => (x = 1 && (y = 0 || y = 2 || y = 3 || y = 4)) || (x = 0 && (y = 3 || y = 4))), mk_deg _ _ (by decide)⟩
  obtain ⟨Ga, Gb, hd, ha, hb⟩ := H 5 a b ga gb gc
  have h0 : Ga.Adj 0 1 := by
    obtain ⟨s, hs, hc⟩ := ha 0
    by_contra hn
    have hsub : s ⊆ {2} := by
      intro w hw
      have hadj := (hs w).1 hw
      fin_cases w
      · exact absurd hadj (Ga.irrefl)
      · exact absurd hadj hn
      · simp
      · exact absurd hadj.symm (zero_deg ha 3 rfl 0)
      · exact absurd hadj.symm (zero_deg ha 4 rfl 0)
    have := Finset.card_le_card hsub
    simp [a] at hc this
    omega
  have h1 : Gb.Adj 0 1 := by
    obtain ⟨s, hs, hc⟩ := hb 1
    by_contra hn
    have hsub : s ⊆ {3, 4} := by
      intro w hw
      have hadj := (hs w).1 hw
      fin_cases w
      · exact absurd hadj.symm hn
      · exact absurd hadj (Gb.irrefl)
      · exact absurd hadj (zero_deg hb 2 rfl 1 ∘ SimpleGraph.Adj.symm)
      · simp
      · simp
    have := Finset.card_le_card hsub
    simp [b] at hc
    have h2 : ({3, 4} : Finset (Fin 5)).card = 2 := by decide
    omega
  exact (SimpleGraph.disjoint_left.mp hd) 0 1 h0 h1
