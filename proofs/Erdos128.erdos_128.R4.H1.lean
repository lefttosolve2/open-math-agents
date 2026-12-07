import OMAReductions.R_Erdos128_erdos_128_R4
import Mathlib

/-!
# Proof of Erdos128.erdos_128.R4.H1

Proves all four unconditional structural obstructions for any triangle-free counterexample
`G : SimpleGraph (Fin n)` to Erdős Problem 128 (`∀ S, n ≤ 2 * |S| + 1 → n² < 50 * |E(G[S])|`):

1. `4 ≤ n`: For `n ≤ 3`, taking any `⌊n / 2⌋`-subset `S` (size `≤ 1`) gives `|E(G[S])| = 0`,
   contradicting `n² < 50 * 0` (and for `n = 0`, `0 < 0` is impossible).
2. `¬ G.IsBipartite`: Any proper 2-coloring splits `Fin n` into two independent color classes;
   the larger has size `≥ ⌈n / 2⌉` and spans `0` edges.
3. `∀ v, 2 * G.degree v + 1 < n`: Since `G` is triangle-free, `G.neighborFinset v` is an
   independent set spanning `0` edges, so its size `G.degree v` must satisfy `2 * deg v + 1 < n`.
4. `2 * n² < 25 * G.edgeFinset.card`: Exact binomial double-counting of induced edges across
   all `k = n / 2`-element subsets of `Fin n`:
   `∑_{|S|=k} |E(G[S])| = (n - 2).choose (k - 2) * |E(G)|`, combined with
   `n * (n - 1) * (n - 2).choose (k - 2) = k * (k - 1) * n.choose k` and
   `4 * k * (k - 1) ≤ n * (n - 1)`.
-/

open SimpleGraph Finset
open scoped Classical

namespace OMA.P_Erdos128_erdos_128_R4_H1

private lemma empty_edges_of_indep {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hind : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) :
    (G.induce (S : Set (Fin n))).edgeFinset.card = 0 := by
  rw [Finset.card_eq_zero]
  ext e
  simp only [Finset.notMem_empty, iff_false]
  intro he
  rw [SimpleGraph.mem_edgeFinset] at he
  rcases e with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  exact hind u hu v hv he

private lemma induced_card_eq_filter {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (G.induce (S : Set (Fin n))).edgeFinset.card =
      (G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)).card := by
  refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset]
      rcases e with ⟨⟨u, _⟩, ⟨v, _⟩⟩
      exact he
    · rcases e with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      intro x hx
      simp only [Sym2.map_pair_eq, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> assumption
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    obtain ⟨heG, heS⟩ := Finset.mem_filter.mp he
    rw [SimpleGraph.mem_edgeFinset] at heG
    rcases e with ⟨u, v⟩
    have hu : u ∈ S := heS u (Sym2.mem_mk_left u v)
    have hv : v ∈ S := heS v (Sym2.mem_mk_right u v)
    refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]
    exact heG

private lemma choose_two_step (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    n * (n - 1) * (n - 2).choose (k - 2) = k * (k - 1) * n.choose k := by
  have h1 : (n - 1) * (n - 2).choose (k - 2) = (k - 1) * (n - 1).choose (k - 1) := by
    have := Nat.add_one_mul_choose_eq (n - 2) (k - 2)
    have ha : n - 2 + 1 = n - 1 := by omega
    have hb : k - 2 + 1 = k - 1 := by omega
    rw [ha, hb] at this
    linarith
  have h2 : n * (n - 1).choose (k - 1) = k * n.choose k := by
    have := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    have ha : n - 1 + 1 = n := by omega
    have hb : k - 1 + 1 = k := by omega
    rw [ha, hb] at this
    linarith
  calc n * (n - 1) * (n - 2).choose (k - 2)
      = n * ((n - 1) * (n - 2).choose (k - 2)) := by ring
    _ = n * ((k - 1) * (n - 1).choose (k - 1)) := by rw [h1]
    _ = (k - 1) * (n * (n - 1).choose (k - 1)) := by ring
    _ = (k - 1) * (k * n.choose k) := by rw [h2]
    _ = k * (k - 1) * n.choose k := by ring

end OMA.P_Erdos128_erdos_128_R4_H1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R4.H1 := by
  classical
  unfold OMA.R_Erdos128_erdos_128_R4.H1
  intro n G hcf hdense
  -- Part 1: `4 ≤ n`.
  have hn4 : 4 ≤ n := by
    by_contra hlt
    push Not at hlt
    let k : ℕ := n / 2
    have hk_le : k ≤ (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; dsimp [k]; omega
    obtain ⟨S, _, hSc⟩ := Finset.exists_subset_card_eq hk_le
    have hhalf : n ≤ 2 * S.card + 1 := by rw [hSc]; dsimp [k]; omega
    have hgt := hdense S hhalf
    have hind : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
      intro u hu v hv hadj
      have hne : u ≠ v := G.ne_of_adj hadj
      have h2le : 2 ≤ S.card := by
        have hsub : ({u, v} : Finset (Fin n)) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hpair : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair hne
        exact hpair ▸ Finset.card_le_card hsub
      omega
    have h0 := OMA.P_Erdos128_erdos_128_R4_H1.empty_edges_of_indep G S hind
    rw [h0] at hgt
    omega
  -- Part 2: `¬ G.IsBipartite`.
  have hnbip : ¬ G.IsBipartite := by
    rintro ⟨c⟩
    let S0 : Finset (Fin n) := Finset.univ.filter (fun v => c v = 0)
    let S1 : Finset (Fin n) := Finset.univ.filter (fun v => c v = 1)
    have hpart : S0.card + S1.card = n := by
      have hu : S0 ∪ S1 = Finset.univ := by
        ext v
        simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        have : c v = 0 ∨ c v = 1 := by omega
        exact ⟨fun _ => trivial, fun _ => this⟩
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]
        intro v h0 h1
        have hv0 := (Finset.mem_filter.mp h0).2
        have hv1 := (Finset.mem_filter.mp h1).2
        rw [hv0] at hv1
        exact absurd hv1 (by decide)
      rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_univ, Fintype.card_fin]
    have hbig : n ≤ 2 * S0.card + 1 ∨ n ≤ 2 * S1.card + 1 := by omega
    rcases hbig with h0 | h1
    · have hind : ∀ u ∈ S0, ∀ v ∈ S0, ¬ G.Adj u v := fun u hu v hv hadj =>
        c.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
      have hgt := hdense S0 h0
      rw [OMA.P_Erdos128_erdos_128_R4_H1.empty_edges_of_indep G S0 hind] at hgt
      omega
    · have hind : ∀ u ∈ S1, ∀ v ∈ S1, ¬ G.Adj u v := fun u hu v hv hadj =>
        c.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
      have hgt := hdense S1 h1
      rw [OMA.P_Erdos128_erdos_128_R4_H1.empty_edges_of_indep G S1 hind] at hgt
      omega
  -- Part 3: `∀ v, 2 * G.degree v + 1 < n`.
  have hdeg : ∀ v : Fin n, 2 * G.degree v + 1 < n := by
    intro v
    by_contra hge
    push Not at hge
    let S : Finset (Fin n) := G.neighborFinset v
    have hhalf : n ≤ 2 * S.card + 1 := by
      rwa [SimpleGraph.card_neighborFinset_eq_degree]
    have hind : ∀ u ∈ S, ∀ w ∈ S, ¬ G.Adj u w := by
      intro u hu w hw hadj
      have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
      have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      have hcl : G.IsNClique 3 ({v, u, w} : Finset (Fin n)) := by
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact hvu
          · exact hvw
          · exact hvu.symm
          · exact absurd rfl hxy
          · exact hadj
          · exact hvw.symm
          · exact hadj.symm
          · exact absurd rfl hxy
        · rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hvu, G.ne_of_adj hvw]),
            Finset.card_insert_of_notMem (by simp [G.ne_of_adj hadj]), Finset.card_singleton]
      exact hcf _ hcl
    have hgt := hdense S hhalf
    rw [OMA.P_Erdos128_erdos_128_R4_H1.empty_edges_of_indep G S hind] at hgt
    omega
  -- Part 4: Exact binomial double-counting over `k = n / 2`-element subsets gives `2 * n² < 25 * |E(G)|`.
  have hedge : 2 * n ^ 2 < 25 * G.edgeFinset.card := by
    let k : ℕ := n / 2
    have hk2 : 2 ≤ k := by dsimp [k]; omega
    have hkn : k ≤ n := by dsimp [k]; omega
    let U : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
    have hUcard : U.card = n.choose k := by
      simp [U, Finset.card_powersetCard, Fintype.card_fin]
    have hUpos : 0 < n.choose k := Nat.choose_pos hkn
    -- Lower bound on `50 * ∑_{S ∈ U} |E(G[S])|`.
    have hlow : n.choose k * n ^ 2 <
        50 * ∑ S ∈ U, (G.induce (S : Set (Fin n))).edgeFinset.card := by
      have hterm : ∀ S ∈ U, n ^ 2 + 1 ≤ 50 * (G.induce (S : Set (Fin n))).edgeFinset.card := by
        intro S hS
        have hSc : S.card = k := (Finset.mem_powersetCard.mp hS).2
        have hhalf : n ≤ 2 * S.card + 1 := by rw [hSc]; dsimp [k]; omega
        have hgt := hdense S hhalf
        omega
      calc n.choose k * n ^ 2
          < n.choose k * (n ^ 2 + 1) := by nlinarith
        _ = ∑ _S ∈ U, (n ^ 2 + 1) := by rw [Finset.sum_const, hUcard, smul_eq_mul]
        _ ≤ ∑ S ∈ U, 50 * (G.induce (S : Set (Fin n))).edgeFinset.card := Finset.sum_le_sum hterm
        _ = 50 * ∑ S ∈ U, (G.induce (S : Set (Fin n))).edgeFinset.card := (Finset.mul_sum _ _ _).symm
    -- Exact double-counting identity: `∑_{S ∈ U} |E(G[S])| = (n - 2).choose (k - 2) * |E(G)|`.
    have hdouble : ∑ S ∈ U, (G.induce (S : Set (Fin n))).edgeFinset.card =
        (n - 2).choose (k - 2) * G.edgeFinset.card := by
      have h1 : ∑ S ∈ U, (G.induce (S : Set (Fin n))).edgeFinset.card =
          ∑ S ∈ U, (G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)).card :=
        Finset.sum_congr rfl fun S _ => OMA.P_Erdos128_erdos_128_R4_H1.induced_card_eq_filter G S
      rw [h1]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have hedge_cnt : ∀ e ∈ G.edgeFinset,
          (∑ S ∈ U, if ∀ v ∈ e, v ∈ S then 1 else 0) = (n - 2).choose (k - 2) := by
        intro e he
        rw [← Finset.card_filter]
        rw [SimpleGraph.mem_edgeFinset] at he
        rcases e with ⟨u, v⟩
        have huv : u ≠ v := G.ne_of_adj he
        let R : Finset (Fin n) := (Finset.univ.erase u).erase v
        have hRcard : R.card = n - 2 := by
          have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
          rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
            Finset.card_univ, Fintype.card_fin]
          omega
        have hbij : (U.filter (fun S => ∀ w ∈ s(u, v), w ∈ S)).card =
            (R.powersetCard (k - 2)).card := by
          refine Finset.card_bij (fun S _ => (S.erase u).erase v) ?_ ?_ ?_
          · intro S hS
            obtain ⟨hSU, huvS⟩ := Finset.mem_filter.mp hS
            have hSc : S.card = k := (Finset.mem_powersetCard.mp hSU).2
            have huS : u ∈ S := huvS u (Sym2.mem_mk_left u v)
            have hvS : v ∈ S := huvS v (Sym2.mem_mk_right u v)
            have hvSu : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvS⟩
            refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
            · intro x hx
              have hx1 := Finset.mem_erase.mp hx
              have hx2 := Finset.mem_erase.mp hx1.2
              exact Finset.mem_erase.mpr ⟨hx1.1, Finset.mem_erase.mpr ⟨hx2.1, Finset.mem_univ x⟩⟩
            · rw [Finset.card_erase_of_mem hvSu, Finset.card_erase_of_mem huS, hSc]
              omega
          · intro S₁ hS₁ S₂ hS₂ hEq
            have huv1 := (Finset.mem_filter.mp hS₁).2
            have huv2 := (Finset.mem_filter.mp hS₂).2
            have hu1 : u ∈ S₁ := huv1 u (Sym2.mem_mk_left u v)
            have hv1 : v ∈ S₁ := huv1 v (Sym2.mem_mk_right u v)
            have hu2 : u ∈ S₂ := huv2 u (Sym2.mem_mk_left u v)
            have hv2 : v ∈ S₂ := huv2 v (Sym2.mem_mk_right u v)
            ext x
            by_cases hxu : x = u
            · subst hxu; simp [hu1, hu2]
            · by_cases hxv : x = v
              · subst hxv; simp [hv1, hv2]
              · have := Finset.ext_iff.mp hEq x
                simpa [Finset.mem_erase, hxu, hxv] using this
          · intro T hT
            obtain ⟨hTR, hTc⟩ := Finset.mem_powersetCard.mp hT
            have huT : u ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hTR h)).2).1 rfl
            have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (hTR h)).1 rfl
            let S : Finset (Fin n) := insert u (insert v T)
            refine ⟨S, ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
              · have hu_notin : u ∉ insert v T := by simp [huv, huT]
                rw [Finset.card_insert_of_notMem hu_notin, Finset.card_insert_of_notMem hvT, hTc]
                omega
              · intro w hw
                simp only [Sym2.mem_iff] at hw
                rcases hw with rfl | rfl <;> simp [S]
            · ext x
              simp only [S, Finset.mem_erase, Finset.mem_insert]
              by_cases hxv : x = v
              · subst hxv; simp [hvT]
              · by_cases hxu : x = u
                · subst hxu; simp [huT]
                · simp [hxv, hxu]
        rw [hbij, Finset.card_powersetCard, hRcard]
      calc ∑ e ∈ G.edgeFinset, ∑ S ∈ U, (if ∀ v ∈ e, v ∈ S then 1 else 0)
          = ∑ _e ∈ G.edgeFinset, (n - 2).choose (k - 2) := Finset.sum_congr rfl hedge_cnt
        _ = G.edgeFinset.card * (n - 2).choose (k - 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ = (n - 2).choose (k - 2) * G.edgeFinset.card := mul_comm _ _
    rw [hdouble] at hlow
    have hstep := OMA.P_Erdos128_erdos_128_R4_H1.choose_two_step n k (by omega) hk2
    have hmul : n * (n - 1) * (n.choose k * n ^ 2) <
        n * (n - 1) * (50 * ((n - 2).choose (k - 2) * G.edgeFinset.card)) :=
      Nat.mul_lt_mul_of_pos_left hlow (Nat.mul_pos (by omega) (by omega))
    have hrhs : n * (n - 1) * (50 * ((n - 2).choose (k - 2) * G.edgeFinset.card)) =
        50 * k * (k - 1) * n.choose k * G.edgeFinset.card := by
      calc n * (n - 1) * (50 * ((n - 2).choose (k - 2) * G.edgeFinset.card))
          = 50 * (n * (n - 1) * (n - 2).choose (k - 2)) * G.edgeFinset.card := by ring
        _ = 50 * (k * (k - 1) * n.choose k) * G.edgeFinset.card := by rw [hstep]
        _ = 50 * k * (k - 1) * n.choose k * G.edgeFinset.card := by ring
    rw [hrhs] at hmul
    have hcancel_choose : n * (n - 1) * n ^ 2 < 50 * k * (k - 1) * G.edgeFinset.card := by
      have h1 : n.choose k * (n * (n - 1) * n ^ 2) <
          n.choose k * (50 * k * (k - 1) * G.edgeFinset.card) := by linarith
      exact Nat.lt_of_mul_lt_mul_left h1
    have h4k : 4 * k * (k - 1) ≤ n * (n - 1) := by
      have h2k : 2 * k ≤ n := by dsimp [k]; omega
      have h2k1 : 2 * (k - 1) ≤ n - 1 := by dsimp [k]; omega
      have := Nat.mul_le_mul h2k h2k1
      linarith
    have h4mul : (2 * k * (k - 1)) * (2 * n ^ 2) <
        (2 * k * (k - 1)) * (25 * G.edgeFinset.card) := by
      have h1 : (2 * k * (k - 1)) * (2 * n ^ 2) = 4 * k * (k - 1) * n ^ 2 := by ring
      have h2 : (2 * k * (k - 1)) * (25 * G.edgeFinset.card) =
          50 * k * (k - 1) * G.edgeFinset.card := by ring
      rw [h1, h2]
      exact (Nat.mul_le_mul_right (n ^ 2) h4k).trans_lt hcancel_choose
    exact Nat.lt_of_mul_lt_mul_left h4mul
  exact ⟨hn4, hnbip, hdeg, hedge⟩
