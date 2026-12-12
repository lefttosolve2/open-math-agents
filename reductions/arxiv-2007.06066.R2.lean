import OMAStatements.S_arxiv_2007_06066
import Mathlib

/-!
Reduction of the linear arboricity conjecture for `2`-degenerate graphs with `Δ ∈ {3, 4}`
(`arxiv-2007.06066`) by eliminating the `sInf` definition via the sharp lower bound
`2 ≤ linearArboricity G`, proving the exact `2`-degenerate edge bound `|E(G)| ≤ 2n - 3` and
minimum-degree witness `∃ v, G.degree v ≤ 2`, and splitting `Δ = 3` (`H1`) from `Δ = 4` (`H2`).

We prove unconditionally for every `2`-degenerate graph `G` on `Fin n` with `Δ(G) ∈ {3, 4}`:
1. `G` has no `0`-linear coloring and no `1`-linear coloring (since a single linear forest has
   every vertex degree `≤ 2 < 3 ≤ Δ(G)`), so `linearArboricity G = 2` follows from exhibiting
   a `2`-linear coloring `c : Sym2 (Fin n) → Fin 2`.
2. By peeling a vertex of internal degree `≤ 2` at each step, every nonempty subset `s ⊆ Fin n`
   with `2 ≤ s.card` spans at most `2 * s.card - 3` edges; in particular `G.edgeFinset.card ≤ 2 * n - 3`.
3. `G.maxDegree + 1 ≤ n` and `∃ v, G.degree v ≤ 2`.

The remaining frontier splits into `Δ = 3` (`H1`) and `Δ = 4` (`H2`), both reduced directly to
the existence of a `2`-linear coloring.
-/

namespace OMA.R_arxiv_2007_06066_R2

open OMA.S_arxiv_2007_06066 SimpleGraph
open scoped Classical

private lemma nonempty_of_maxDegree_pos {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hpos : 0 < G.maxDegree) : Nonempty (Fin n) := by
  by_cases hn : n = 0
  · subst hn
    have : G.maxDegree = 0 := by simp [SimpleGraph.maxDegree]
    omega
  · exact ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩

private lemma not_linear_zero {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : 3 ≤ G.maxDegree) :
    ¬ ∃ c : Sym2 (Fin n) → Fin 0, IsLinearColoring G c := by
  rintro ⟨c, _⟩
  obtain ⟨v⟩ := nonempty_of_maxDegree_pos (by omega : 0 < G.maxDegree)
  exact Fin.elim0 (c s(v, v))

private lemma not_linear_one {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : 3 ≤ G.maxDegree) :
    ¬ ∃ c : Sym2 (Fin n) → Fin 1, IsLinearColoring G c := by
  rintro ⟨c, hc⟩
  have : Nonempty (Fin n) := nonempty_of_maxDegree_pos (by omega : 0 < G.maxDegree)
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hncard := (hc 0).2 v
  have hsub : G.neighborSet v ⊆ (colorClass G c 0).neighborSet v := by
    intro w hw
    have hvw : G.Adj v w := hw
    show (colorClass G c 0).Adj v w
    rw [colorClass, SimpleGraph.fromEdgeSet_adj]
    refine ⟨⟨hvw, ?_⟩, G.ne_of_adj hvw⟩
    exact Subsingleton.elim _ _
  have hle : (G.neighborSet v).ncard ≤ ((colorClass G c 0).neighborSet v).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have heq : (G.neighborSet v).ncard = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
    congr 1
    ext w
    simp
  omega

private lemma linearArboricity_eq_two_of_exists {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : 3 ≤ G.maxDegree) (hex : ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c) :
    linearArboricity G = 2 := by
  have hle : linearArboricity G ≤ 2 := Nat.sInf_le hex
  have hge : 2 ≤ linearArboricity G := by
    apply le_csInf ⟨2, hex⟩
    intro k hk
    by_contra hlt
    have hk_le : k = 0 ∨ k = 1 := by omega
    rcases hk_le with rfl | rfl
    · exact not_linear_zero hdeg hk
    · exact not_linear_one hdeg hk
  omega

private lemma degenerate_two_edge_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg2 : IsDegenerate G 2) :
    ∀ m : ℕ, 2 ≤ m → ∀ s : Finset (Fin n), s.card = m →
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ s)).card ≤ 2 * m - 3 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm2 s hscard
    by_cases hm3 : m ≤ 3
    · have hpairs : ∀ e ∈ G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ s),
          e ∈ s.offDiag.image (fun p => s(p.1, p.2)) := by
        intro e he
        have he' := Finset.mem_filter.mp he
        have heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he'.1
        induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := by simpa [SimpleGraph.mem_edgeSet] using heG
          refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr
            ⟨he'.2 a (Sym2.mem_mk_left a b), he'.2 b (Sym2.mem_mk_right a b), G.ne_of_adj hab⟩, rfl⟩
      have hdouble : 2 * (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ s)).card ≤ s.offDiag.card := by
        let E := G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ s)
        let P := s.offDiag.filter (fun p => s(p.1, p.2) ∈ E)
        have hP_le : P.card ≤ s.offDiag.card := Finset.card_filter_le _ _
        have hP_eq : P.card = 2 * E.card := by
          have hfiber : ∀ e ∈ E, (P.filter (fun p => s(p.1, p.2) = e)).card = 2 := by
            intro e he
            have he' := Finset.mem_filter.mp he
            have heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he'.1
            induction e using Sym2.ind with
            | _ a b =>
              have hab : G.Adj a b := by simpa [SimpleGraph.mem_edgeSet] using heG
              have hne : a ≠ b := G.ne_of_adj hab
              have ha : a ∈ s := he'.2 a (Sym2.mem_mk_left a b)
              have hb : b ∈ s := he'.2 b (Sym2.mem_mk_right a b)
              have hset : P.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
                ext ⟨x, y⟩
                simp only [P, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert,
                  Finset.mem_singleton, Prod.mk.injEq]
                constructor
                · rintro ⟨⟨_, _⟩, hEq⟩
                  exact Sym2.eq_iff.mp hEq
                · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                  · exact ⟨⟨⟨ha, hb, hne⟩, he⟩, rfl⟩
                  · exact ⟨⟨⟨hb, ha, hne.symm⟩, by simpa [Sym2.eq_swap] using he⟩, Sym2.eq_swap⟩
              rw [hset, Finset.card_pair (fun hEq => hne (congrArg Prod.fst hEq))]
          have hsum := Finset.card_eq_sum_card_fiberwise (f := fun p : Fin n × Fin n => s(p.1, p.2))
            (s := P) (t := E) (fun p hp => (Finset.mem_filter.mp hp).2)
          rw [hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
        dsimp only [E] at hP_eq
        omega
      have hoff : s.offDiag.card = m * m - m := by
        rw [Finset.offDiag_card, hscard]
      have hsq : m * m - m ≤ 2 * (2 * m - 3) := by
        have hcases : m = 2 ∨ m = 3 := by omega
        rcases hcases with rfl | rfl <;> omega
      omega
    · have hm4 : 4 ≤ m := by omega
      have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvs, hvdeg⟩ := hdeg2 s hsne
      let s' := s.erase v
      have hs'card : s'.card = m - 1 := by
        have h1 : s'.card + 1 = s.card := Finset.card_erase_add_one hvs
        omega
      have hih := ih (m - 1) (by omega) (by omega) s' hs'card
      let E := G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ s)
      let E' := G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ s')
      let Ev := E.filter (fun e => v ∈ e)
      have hsub : E ⊆ E' ∪ Ev := by
        intro e he
        by_cases hve : v ∈ e
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, hve⟩)
        · apply Finset.mem_union_left
          have he' := Finset.mem_filter.mp he
          refine Finset.mem_filter.mpr ⟨he'.1, fun x hx => ?_⟩
          exact Finset.mem_erase.mpr ⟨fun hEq => hve (hEq ▸ hx), he'.2 x hx⟩
      have hEv_sub : Ev ⊆ (s.filter (G.Adj v)).image (fun w => s(v, w)) := by
        intro e he
        have he1 := Finset.mem_filter.mp he
        have he2 := Finset.mem_filter.mp he1.1
        have heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he2.1
        induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := by simpa [SimpleGraph.mem_edgeSet] using heG
          rcases Sym2.mem_iff.mp he1.2 with rfl | rfl
          · refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr
              ⟨he2.2 b (Sym2.mem_mk_right v b), hab⟩, rfl⟩
          · refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
              ⟨he2.2 a (Sym2.mem_mk_left a v), hab.symm⟩, Sym2.eq_swap⟩
      have hEv_le : Ev.card ≤ 2 :=
        ((Finset.card_le_card hEv_sub).trans Finset.card_image_le).trans hvdeg
      have hunion := (Finset.card_le_card hsub).trans (Finset.card_union_le E' Ev)
      change E.card ≤ 2 * m - 3
      change E'.card ≤ 2 * (m - 1) - 3 at hih
      omega

/-- The `Δ = 3` case: every `2`-degenerate graph on `n ≥ 4` vertices with maximum degree `3`,
minimum degree `≤ 2`, and at most `2n - 3` edges admits a `2`-linear coloring. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    IsDegenerate G 2 → G.maxDegree = 3 → 4 ≤ n →
    (∃ v : Fin n, G.degree v ≤ 2) → G.edgeFinset.card ≤ 2 * n - 3 →
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c

/-- The `Δ = 4` case: every `2`-degenerate graph on `n ≥ 5` vertices with maximum degree `4`,
minimum degree `≤ 2`, and at most `2n - 3` edges admits a `2`-linear coloring. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    IsDegenerate G 2 → G.maxDegree = 4 → 5 ≤ n →
    (∃ v : Fin n, G.degree v ≤ 2) → G.edgeFinset.card ≤ 2 * n - 3 →
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2007_06066.main := by
  intro h1 h2 n G _ hdeg2 hmax
  have h34 : G.maxDegree = 3 ∨ G.maxDegree = 4 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmax
  have hge3 : 3 ≤ G.maxDegree := by omega
  have : Nonempty (Fin n) := nonempty_of_maxDegree_pos (by omega : 0 < G.maxDegree)
  have hn_ge : G.maxDegree + 1 ≤ n := by
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have hlt : G.degree v < n := by
      have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
        intro w hw
        exact Finset.mem_erase.mpr
          ⟨(G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)).symm, Finset.mem_univ w⟩
      have h1 := Finset.card_le_card hsub
      rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin] at h1
      have hpos : 0 < n := Fin.pos v
      omega
    omega
  have hmin2 : ∃ v : Fin n, G.degree v ≤ 2 := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
    obtain ⟨v, _, hv⟩ := hdeg2 Finset.univ hne
    refine ⟨v, ?_⟩
    rw [← G.card_neighborFinset_eq_degree]
    have hEq : G.neighborFinset v = Finset.univ.filter (G.Adj v) := by
      ext w; simp [G.mem_neighborFinset]
    rwa [hEq]
  have hedge : G.edgeFinset.card ≤ 2 * n - 3 := by
    have h := degenerate_two_edge_bound G hdeg2 n (by omega) Finset.univ (by simp)
    have hEq : G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ (Finset.univ : Finset (Fin n))) =
        G.edgeFinset := by
      ext e; simp
    rwa [hEq] at h
  apply linearArboricity_eq_two_of_exists hge3
  rcases h34 with h3 | h4
  · exact h1 n G hdeg2 h3 (by omega) hmin2 hedge
  · exact h2 n G hdeg2 h4 (by omega) hmin2 hedge

end OMA.R_arxiv_2007_06066_R2
