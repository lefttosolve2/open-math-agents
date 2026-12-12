import OMAStatements.S_vizing_independence_critical_graphs
import Mathlib

/-!
Reduction of Vizing's independence number conjecture (`vizing-independence-critical-graphs`)
via minimum-degree lower bounds, bipartite double counting, and complete discharge of `Δ ≤ 2`.

We prove unconditionally that every `Δ`-critical graph `G` on `Fin n` with independent set `S`
satisfies:
1. Minimum degree at least `2`: `∀ v, 2 ≤ G.degree v` (if `G.degree v ≤ 1`, then `v` has a
   unique neighbor `u`, and any `Δ`-edge-coloring of `G - uv` leaves a free color at `u` since
   `u` has at most `Δ - 1` remaining incident edges, extending to a `Δ`-edge-coloring of `G`).
2. Edge double-counting bound across `(S, Sᶜ)`:
   `2 * S.card ≤ ∑ v ∈ S, G.degree v ≤ ∑ w ∈ Sᶜ, G.degree w ≤ G.maxDegree * (n - S.card)`,
   hence `(G.maxDegree + 2) * S.card ≤ G.maxDegree * n`.
3. Complete discharge of `Δ ≤ 2`: for `Δ ≤ 1` no `Δ`-critical graph exists, and for `Δ = 2`
   the double-counting bound immediately yields `4 * S.card ≤ 2 * n`, i.e., `2 * S.card ≤ n`.

The remaining frontier splits into `Δ = 3` (`H1`) and `Δ ≥ 4` (`H2`), each equipped with
`∀ v, 2 ≤ G.degree v`, `G.maxDegree + 1 ≤ n`, and `(G.maxDegree + 2) * S.card ≤ G.maxDegree * n`.
-/

namespace OMA.R_vizing_independence_critical_graphs_R2

open OMA.S_vizing_independence_critical_graphs SimpleGraph
open scoped Classical

private lemma critical_min_degree_ge_two {n : ℕ} (G : SimpleGraph (Fin n)) (hcrit : IsCritical G) :
    ∀ v : Fin n, 2 ≤ G.degree v := by
  intro v
  by_contra hlt
  have hdeg : G.degree v ≤ 1 := by omega
  rcases Nat.eq_zero_or_pos (G.degree v) with h0 | hpos
  · have hno : ∀ u : Fin n, ¬ G.Adj v u := by
      intro u huv
      have hmem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv
      have hcard : 0 < (G.neighborFinset v).card := Finset.card_pos.mpr ⟨u, hmem⟩
      rw [G.card_neighborFinset_eq_degree] at hcard
      omega
    have hall_eq : ∀ u : Fin n, u = v := by
      intro u
      obtain ⟨p⟩ := hcrit.1.preconnected v u
      cases p with
      | nil => rfl
      | cons hadj _ => exact absurd hadj (hno _)
    apply hcrit.2.1
    refine ⟨fun e => False.elim ?_, fun e₁ => False.elim ?_⟩
    · rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := by simpa [SimpleGraph.mem_edgeSet] using he
        exact G.ne_of_adj hab ((hall_eq a).trans (hall_eq b).symm)
    · rcases e₁ with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := by simpa [SimpleGraph.mem_edgeSet] using he
        exact G.ne_of_adj hab ((hall_eq a).trans (hall_eq b).symm)
  · have hdeg1 : G.degree v = 1 := by omega
    have hcard1 : (G.neighborFinset v).card = 1 := by
      rwa [G.card_neighborFinset_eq_degree]
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard1
    have hvu : G.Adj v u := by
      have : u ∈ G.neighborFinset v := by rw [hu_eq]; exact Finset.mem_singleton_self u
      exact (G.mem_neighborFinset v u).mp this
    have hv_only : ∀ w : Fin n, G.Adj v w → w = u := by
      intro w hvw
      have : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hvw
      rwa [hu_eq, Finset.mem_singleton] at this
    let e0 : Sym2 (Fin n) := s(v, u)
    have he0 : e0 ∈ G.edgeSet := hvu
    obtain ⟨c, hc⟩ := hcrit.2.2 e0 he0
    let G' := G.deleteEdges {e0}
    let incU : Finset (Fin n) := (G.neighborFinset u).erase v
    have hv_in_u : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hvu.symm
    have hincU_lt : incU.card < G.maxDegree := by
      have h1 : incU.card + 1 = (G.neighborFinset u).card := Finset.card_erase_add_one hv_in_u
      rw [G.card_neighborFinset_eq_degree] at h1
      have h2 := G.degree_le_maxDegree u
      omega
    let mkEdge : ∀ w ∈ incU, G'.edgeSet := fun w hw =>
      ⟨s(u, w), by
        have hw' := Finset.mem_erase.mp hw
        have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw'.2
        rw [SimpleGraph.edgeSet_deleteEdges]
        refine ⟨huw, ?_⟩
        intro hEq
        rw [Set.mem_singleton_iff] at hEq
        have hv_mem : v ∈ s(u, w) := by
          rw [hEq]
          exact Sym2.mem_mk_left v u
        rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
        · exact G.ne_of_adj hvu rfl
        · exact hw'.1 rfl⟩
    let used : Finset (Fin G.maxDegree) :=
      incU.attach.image (fun w => c (mkEdge w.1 w.2))
    have hused_lt : used.card < Fintype.card (Fin G.maxDegree) := by
      calc
        used.card ≤ incU.attach.card := Finset.card_image_le
        _ = incU.card := Finset.card_attach
        _ < G.maxDegree := hincU_lt
        _ = Fintype.card (Fin G.maxDegree) := (Fintype.card_fin _).symm
    have hex_col : ∃ col : Fin G.maxDegree, col ∉ used := by
      by_contra hall
      push Not at hall
      have hle := Finset.card_le_card
        (show (Finset.univ : Finset (Fin G.maxDegree)) ⊆ used from fun x _ => hall x)
      rw [Finset.card_univ] at hle
      omega
    obtain ⟨col0, hcol0⟩ := hex_col
    apply hcrit.2.1
    refine ⟨fun e => if h : (e : Sym2 (Fin n)) = e0 then col0 else
        c ⟨e.1, by rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨e.2, h⟩⟩, ?_⟩
    intro e₁ e₂ hne ⟨x, hx₁, hx₂⟩
    by_cases h1 : (e₁ : Sym2 (Fin n)) = e0
    · have h2 : (e₂ : Sym2 (Fin n)) ≠ e0 := fun hEq => hne (Subtype.ext (h1.trans hEq.symm))
      simp only [dif_pos h1, dif_neg h2]
      intro hEq
      have hx0 : x = v ∨ x = u := by
        rw [h1] at hx₁
        exact Sym2.mem_iff.mp hx₁
      rcases e₂ with ⟨e₂, he₂⟩
      induction e₂ using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := by simpa [SimpleGraph.mem_edgeSet] using he₂
        rcases hx0 with hxv | hxu
        · rw [hxv] at hx₂
          rcases Sym2.mem_iff.mp hx₂ with rfl | rfl
          · have hbu : b = u := hv_only b hab
            subst hbu
            exact h2 rfl
          · have hau : a = u := hv_only a hab.symm
            subst hau
            exact h2 (Sym2.eq_swap)
        · rw [hxu] at hx₂
          rcases Sym2.mem_iff.mp hx₂ with hua | hub
          · subst hua
            have hbv : b ≠ v := fun hEqb => by subst hEqb; exact h2 Sym2.eq_swap
            have hb_inc : b ∈ incU := Finset.mem_erase.mpr ⟨hbv, (G.mem_neighborFinset u b).mpr hab⟩
            have hmk : mkEdge b hb_inc = ⟨s(u, b), by
                rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨he₂, h2⟩⟩ := Subtype.ext rfl
            apply hcol0
            refine Finset.mem_image.mpr ⟨⟨b, hb_inc⟩, Finset.mem_attach _ _, ?_⟩
            rw [hmk, ← hEq]
          · subst hub
            have hav : a ≠ v := fun hEqa => by subst hEqa; exact h2 rfl
            have ha_inc : a ∈ incU := Finset.mem_erase.mpr ⟨hav, (G.mem_neighborFinset u a).mpr hab.symm⟩
            have hmk : mkEdge a ha_inc = ⟨s(a, u), by
                rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨he₂, h2⟩⟩ := Subtype.ext Sym2.eq_swap
            apply hcol0
            refine Finset.mem_image.mpr ⟨⟨a, ha_inc⟩, Finset.mem_attach _ _, ?_⟩
            rw [hmk, ← hEq]
    · by_cases h2 : (e₂ : Sym2 (Fin n)) = e0
      · simp only [dif_neg h1, dif_pos h2]
        intro hEq
        have hx0 : x = v ∨ x = u := by
          rw [h2] at hx₂
          exact Sym2.mem_iff.mp hx₂
        rcases e₁ with ⟨e₁, he₁⟩
        induction e₁ using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := by simpa [SimpleGraph.mem_edgeSet] using he₁
          rcases hx0 with hxv | hxu
          · rw [hxv] at hx₁
            rcases Sym2.mem_iff.mp hx₁ with rfl | rfl
            · have hbu : b = u := hv_only b hab
              subst hbu
              exact h1 rfl
            · have hau : a = u := hv_only a hab.symm
              subst hau
              exact h1 Sym2.eq_swap
          · rw [hxu] at hx₁
            rcases Sym2.mem_iff.mp hx₁ with hua | hub
            · subst hua
              have hbv : b ≠ v := fun hEqb => by subst hEqb; exact h1 Sym2.eq_swap
              have hb_inc : b ∈ incU := Finset.mem_erase.mpr ⟨hbv, (G.mem_neighborFinset u b).mpr hab⟩
              have hmk : mkEdge b hb_inc = ⟨s(u, b), by
                  rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨he₁, h1⟩⟩ := Subtype.ext rfl
              apply hcol0
              refine Finset.mem_image.mpr ⟨⟨b, hb_inc⟩, Finset.mem_attach _ _, ?_⟩
              rw [hmk, hEq]
            · subst hub
              have hav : a ≠ v := fun hEqa => by subst hEqa; exact h1 rfl
              have ha_inc : a ∈ incU := Finset.mem_erase.mpr ⟨hav, (G.mem_neighborFinset u a).mpr hab.symm⟩
              have hmk : mkEdge a ha_inc = ⟨s(a, u), by
                  rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨he₁, h1⟩⟩ := Subtype.ext Sym2.eq_swap
              apply hcol0
              refine Finset.mem_image.mpr ⟨⟨a, ha_inc⟩, Finset.mem_attach _ _, ?_⟩
              rw [hmk, hEq]
      · simp only [dif_neg h1, dif_neg h2]
        exact hc
          ⟨e₁.1, by rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨e₁.2, h1⟩⟩
          ⟨e₂.1, by rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨e₂.2, h2⟩⟩
          (fun hEq => hne (Subtype.ext (congrArg (Subtype.val : G'.edgeSet → Sym2 (Fin n)) hEq)))
          ⟨x, hx₁, hx₂⟩

private lemma indep_double_count {n : ℕ} (G : SimpleGraph (Fin n))
    (hmin : ∀ v : Fin n, 2 ≤ G.degree v)
    (S : Finset (Fin n)) (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    (G.maxDegree + 2) * S.card ≤ G.maxDegree * n := by
  have h1 : 2 * S.card ≤ ∑ v ∈ S, G.degree v := by
    calc
      2 * S.card = ∑ _v ∈ S, (2 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ S, G.degree v := Finset.sum_le_sum (fun v _ => hmin v)
  have h2 : ∑ v ∈ S, G.degree v ≤ ∑ w ∈ Sᶜ, G.degree w := by
    have hlhs : ∑ v ∈ S, G.degree v = ∑ v ∈ S, ∑ w ∈ Sᶜ, if G.Adj v w then 1 else 0 := by
      refine Finset.sum_congr rfl (fun v hv => ?_)
      rw [← G.card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_compl, G.mem_neighborFinset]
      constructor
      · intro hvw
        exact ⟨fun hw => hind v hv w hw hvw, hvw⟩
      · exact And.right
    have hrhs : ∑ w ∈ Sᶜ, ∑ v ∈ S, (if G.Adj v w then 1 else 0) ≤ ∑ w ∈ Sᶜ, G.degree w := by
      refine Finset.sum_le_sum (fun w _ => ?_)
      rw [← G.card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
      refine Finset.card_le_card (fun v hv => ?_)
      exact (G.mem_neighborFinset w v).mpr (Finset.mem_filter.mp hv).2.symm
    rw [hlhs, Finset.sum_comm]
    exact hrhs
  have h3 : ∑ w ∈ Sᶜ, G.degree w ≤ G.maxDegree * (n - S.card) := by
    calc
      ∑ w ∈ Sᶜ, G.degree w ≤ ∑ _w ∈ Sᶜ, G.maxDegree :=
        Finset.sum_le_sum (fun w _ => G.degree_le_maxDegree w)
      _ = Sᶜ.card * G.maxDegree := by rw [Finset.sum_const, smul_eq_mul]
      _ = G.maxDegree * (n - S.card) := by
        rw [Finset.card_compl, Fintype.card_fin, mul_comm]
  have hScard_le : S.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hcomb : 2 * S.card ≤ G.maxDegree * (n - S.card) := h1.trans (h2.trans h3)
  have hmul_sub : G.maxDegree * (n - S.card) + G.maxDegree * S.card = G.maxDegree * n := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hScard_le]
  nlinarith

/-- The `Δ = 3` case of Vizing's independence number conjecture, with minimum degree `≥ 2`,
order `≥ 4`, and the double-counting bound `5 * |S| ≤ 3 * n`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCritical G → G.maxDegree = 3 →
    4 ≤ n → (∀ v : Fin n, 2 ≤ G.degree v) →
    ∀ S : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) →
      5 * S.card ≤ 3 * n → 2 * S.card ≤ n

/-- The `Δ ≥ 4` case of Vizing's independence number conjecture, with minimum degree `≥ 2`,
order `≥ Δ + 1`, and the double-counting bound `(Δ + 2) * |S| ≤ Δ * n`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCritical G → 4 ≤ G.maxDegree →
    G.maxDegree + 1 ≤ n → (∀ v : Fin n, 2 ≤ G.degree v) →
    ∀ S : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) →
      (G.maxDegree + 2) * S.card ≤ G.maxDegree * n → 2 * S.card ≤ n

theorem main : H1 → H2 → type_of% @OMA.S_vizing_independence_critical_graphs.main := by
  intro h1 h2 n G hcrit S hind
  have hmin : ∀ v : Fin n, 2 ≤ G.degree v := critical_min_degree_ge_two G hcrit
  have hbound : (G.maxDegree + 2) * S.card ≤ G.maxDegree * n :=
    indep_double_count G hmin S hind
  obtain ⟨v₀⟩ := hcrit.1.nonempty
  have : Nonempty (Fin n) := ⟨v₀⟩
  have hdeg2 : 2 ≤ G.maxDegree := (hmin v₀).trans (G.degree_le_maxDegree v₀)
  have hn_ge : G.maxDegree + 1 ≤ n := by
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have hlt : G.degree v < n := by
      have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
        intro w hw
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)).symm, Finset.mem_univ w⟩
      have h1 := Finset.card_le_card hsub
      rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin] at h1
      have hpos : 0 < n := Fin.pos v₀
      omega
    omega
  rcases eq_or_lt_of_le hdeg2 with hEq2 | hge3
  · rw [← hEq2] at hbound
    omega
  · rcases eq_or_lt_of_le (show 3 ≤ G.maxDegree by omega) with hEq3 | hge4
    · exact h1 n G hcrit hEq3.symm (by omega) hmin S hind (by rw [← hEq3] at hbound; omega)
    · exact h2 n G hcrit hge4 hn_ge hmin S hind hbound

end OMA.R_vizing_independence_critical_graphs_R2
