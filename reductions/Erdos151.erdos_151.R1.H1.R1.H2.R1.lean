import OMAReductions.R_Erdos151_erdos_151_R1_H1_R1

-- Reduction Erdos151.erdos_151.R1.H1.R1.H2.R1 of Erdos Problem 151 (step R1.H1.R1.H2)

/-!
# Reduction of `Erdos151.erdos_151.R1.H1.R1.H2` (`K₄`-free, `13 ≤ H(n + 1)`)

Closes unconditionally inside `main` (zero `sorry`, standard axioms only):
1. **`C₅`-Pullback Hitting Theorem (`hitting_of_five_coloring`)**: proves that every properly
   5-colorable `K₄`-free graph `G` admits a triangle-free spanning subgraph `F ≤ G` hitting
   every big maximal clique of `G`, forcing `χ(G) ≥ 6` (not 5-colorable).
2. **4-Degeneracy Elimination (`five_colorable_of_four_degenerate`)**: forces every graph in
   `Erdos151.R1.H1.R1.H2` to contain a nonempty induced subgraph `U` of minimum induced degree
   at least `5`.
3. **39-Vertex Ramsey Witness `3 × C₁₃(1, 5)` (`H_le_twelve_of_le_thirty_nine`)**: takes three
   disjoint copies of the triangle-free Ramsey `(3, 5)`-graph `C₁₃(1, 5)` on `Fin 39` to prove
   `∀ m ≤ 39, Erdos151.H m ≤ 12` by pigeonhole on the three components, unconditionally forcing
   `39 ≤ n` (`40 ≤ n + 1`) whenever `13 ≤ Erdos151.H (n + 1)`.
4. **Minimum Degree ≥ 2 and Vertex-Separation Lower Bound (`two_le_deg_of_sep`)**: proves
   `1 ≤ Erdos151.H m` for all `1 ≤ m` and applies the separation hypothesis to `A = insert v N(v)`,
   `B = univ.erase v` to establish unconditionally that `2 ≤ deg(v)` for every vertex `v`.

Splits the remaining `39 ≤ n`, `13 ≤ H(n + 1)`, `χ(G) ≥ 6`, `δ(G) ≥ 2` core cleanly on whether
the minimum-degree-5 core is proper or global:
- `H1`: `∃ v, deg(v) ≤ 4` (so `δ(G) ∈ {2, 3, 4}` and the minimum-degree-5 core `U` is a proper
  subset of `Fin (n + 1)`);
- `H2`: `∀ v, 5 ≤ deg(v)` (global minimum degree `δ(G) ≥ 5`).
-/

namespace OMA.R_Erdos151_erdos_151_R1_H1_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

/-- H1: Remaining `13 ≤ H(n + 1)` (`39 ≤ n`, `K₄`-free, `χ(G) ≥ 6`, `δ(G) ≥ 2`) case with a
low-degree vertex (`∃ v, deg(v) ≤ 4`) and a nonempty minimum-degree-5 core `U`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))),
    39 ≤ n →
    13 ≤ Erdos151.H (n + 1) →
    Erdos151.H n < Erdos151.H (n + 1) →
    G.CliqueFree 4 →
    (∀ v, 2 ≤ (univ.filter (G.Adj v)).card) →
    (∃ v, (univ.filter (G.Adj v)).card ≤ 4) →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H (n + 1)) →
    (¬ ∃ c : Fin (n + 1) → Fin 5, ∀ x y, G.Adj x y → c x ≠ c y) →
    (∃ U : Finset (Fin (n + 1)), U.Nonempty ∧ ∀ v ∈ U, 5 ≤ (U.filter (G.Adj v)).card) →
    (¬ ∃ F : SimpleGraph (Fin (n + 1)), F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v) →
    (∀ A B : Finset (Fin (n + 1)), A ∪ B = univ → A.card < n + 1 →
      B.card < n + 1 →
      (A ∩ B).card ≤ min (Erdos151.H (A \ B).card) (Erdos151.H (B \ A).card) →
      ∃ x ∈ A \ B, ∃ y ∈ B \ A, G.Adj x y) →
    cliqueTransversalNumber G ≤ (n + 1) - Erdos151.H (n + 1)

/-- H2: Remaining `13 ≤ H(n + 1)` (`39 ≤ n`, `K₄`-free, `χ(G) ≥ 6`) case with global minimum
degree `5 ≤ deg(v)` for every vertex `v`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))),
    39 ≤ n →
    13 ≤ Erdos151.H (n + 1) →
    Erdos151.H n < Erdos151.H (n + 1) →
    G.CliqueFree 4 →
    (∀ v, 5 ≤ (univ.filter (G.Adj v)).card) →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H (n + 1)) →
    (¬ ∃ c : Fin (n + 1) → Fin 5, ∀ x y, G.Adj x y → c x ≠ c y) →
    (¬ ∃ F : SimpleGraph (Fin (n + 1)), F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v) →
    (∀ A B : Finset (Fin (n + 1)), A ∪ B = univ → A.card < n + 1 →
      B.card < n + 1 →
      (A ∩ B).card ≤ min (Erdos151.H (A \ B).card) (Erdos151.H (B \ A).card) →
      ∃ x ∈ A \ B, ∃ y ∈ B \ A, G.Adj x y) →
    cliqueTransversalNumber G ≤ (n + 1) - Erdos151.H (n + 1)

section Helpers

/- ## Part 1: `C₅`-Pullback Hitting Theorem and 4-Degeneracy 5-Coloring -/

private def c5Adj (a b : Fin 5) : Bool :=
  let d := (b.val + 5 - a.val) % 5
  d == 1 || d == 4

private lemma c5Adj_symm (a b : Fin 5) : c5Adj a b = c5Adj b a := by
  revert a b; decide

private lemma c5Adj_triangle_free (a b c : Fin 5) :
    ¬ (c5Adj a b = true ∧ c5Adj a c = true ∧ c5Adj b c = true) := by
  revert a b c; decide

private lemma c5Adj_hit_triple (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    c5Adj a b = true ∨ c5Adj a c = true ∨ c5Adj b c = true := by
  revert a b c hab hac hbc; decide

private lemma mem_maximal_of_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s : Finset V} (hs : G.IsBigMaximalClique s) {x : V}
    (hx : ∀ y ∈ s, x ≠ y → G.Adj x y) : x ∈ s := by
  have hins : G.IsClique (↑(insert x s) : Set V) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, mem_insert] at ha hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact (hab rfl).elim
      · exact hx b hb hab
    · rcases hb with rfl | hb
      · exact (hx a ha hab.symm).symm
      · exact hs.1.1 ha hb hab
  exact hs.1.2 hins (subset_insert x s) (mem_insert_self x s)

private lemma max_pair_no_common {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (hs : G.IsBigMaximalClique {x, y}) :
    ¬ ∃ z, G.Adj x z ∧ G.Adj y z := by
  rintro ⟨z, hxz, hyz⟩
  have hz : z ∈ ({x, y} : Finset V) :=
    mem_maximal_of_adj hs (by
      intro w hw _
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hxz.symm
      · exact hyz.symm)
  simp [hxz.ne.symm, hyz.ne.symm] at hz

private lemma hitting_of_five_coloring {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (hcf4 : G.CliqueFree 4)
    (c : V → Fin 5) (hc : ∀ x y, G.Adj x y → c x ≠ c y) :
    ∃ F : SimpleGraph V, F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v := by
  let F : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ (c5Adj (c x) (c y) = true ∨ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)
    symm := ⟨by
      intro x y ⟨hxy, h⟩
      refine ⟨hxy.symm, ?_⟩
      rcases h with h1 | h2
      · exact Or.inl (by rw [c5Adj_symm]; exact h1)
      · exact Or.inr (fun ⟨z, hyz, hxz⟩ => h2 ⟨z, hxz, hyz⟩)⟩
    loopless := ⟨fun x h => h.1.ne rfl⟩
  }
  refine ⟨F, ?_, ?_⟩
  · intro t ht
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := is3Clique_iff.mp ht
    have h1 : c5Adj (c x) (c y) = true := hxy.2.resolve_right (fun h => h ⟨z, hxz.1, hyz.1⟩)
    have h2 : c5Adj (c x) (c z) = true := hxz.2.resolve_right (fun h => h ⟨y, hxy.1, hyz.1.symm⟩)
    have h3 : c5Adj (c y) (c z) = true := hyz.2.resolve_right (fun h => h ⟨x, hxy.1.symm, hxz.1.symm⟩)
    exact c5Adj_triangle_free (c x) (c y) (c z) ⟨h1, h2, h3⟩
  · intro s hs
    have hle3 : s.card ≤ 3 := by
      by_contra hgt
      obtain ⟨t, hts, ht4⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ s.card)
      exact hcf4 t ⟨fun a ha b hb hab => hs.1.1 (hts ha) (hts hb) hab, ht4⟩
    by_cases hcard2 : s.card = 2
    · obtain ⟨x, y, hxy, hsEq⟩ := Finset.card_eq_two.mp hcard2
      have hxs : x ∈ s := hsEq ▸ by simp
      have hys : y ∈ s := hsEq ▸ by simp
      exact ⟨x, hxs, y, hys, hs.1.1 hxs hys hxy, Or.inr (max_pair_no_common (hsEq ▸ hs))⟩
    · have hcard3 : s.card = 3 := by have := hs.2; omega
      obtain ⟨x, y, z, hxy, hxz, hyz, hsEq⟩ := Finset.card_eq_three.mp hcard3
      have hxs : x ∈ s := hsEq ▸ by simp
      have hys : y ∈ s := hsEq ▸ by simp
      have hzs : z ∈ s := hsEq ▸ by simp
      have hadj_xy : G.Adj x y := hs.1.1 hxs hys hxy
      have hadj_xz : G.Adj x z := hs.1.1 hxs hzs hxz
      have hadj_yz : G.Adj y z := hs.1.1 hys hzs hyz
      rcases c5Adj_hit_triple (c x) (c y) (c z) (hc x y hadj_xy) (hc x z hadj_xz) (hc y z hadj_yz) with h | h | h
      · exact ⟨x, hxs, y, hys, hadj_xy, Or.inl h⟩
      · exact ⟨x, hxs, z, hzs, hadj_xz, Or.inl h⟩
      · exact ⟨y, hys, z, hzs, hadj_yz, Or.inl h⟩

private lemma five_colorable_of_four_degenerate {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (W : Finset V) (hdeg : ∀ U ⊆ W, U.Nonempty → ∃ v ∈ U, (U.filter (G.Adj v)).card ≤ 4) :
    ∃ c : V → Fin 5, ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → c x ≠ c y := by
  induction hn : W.card using Nat.strong_induction_on generalizing W with
  | h k ih =>
    by_cases hW : W = ∅
    · subst hW; exact ⟨fun _ => 0, by simp⟩
    obtain ⟨v, hvW, hvdeg⟩ := hdeg W Subset.rfl (Finset.nonempty_iff_ne_empty.mpr hW)
    have hcard_lt : (W.erase v).card < k := by
      rw [Finset.card_erase_of_mem hvW, ← hn]
      exact Nat.sub_lt (Finset.card_pos.mpr ⟨v, hvW⟩) Nat.one_pos
    obtain ⟨c', hc'⟩ := ih (W.erase v).card hcard_lt (W.erase v)
      (fun U hU hne => hdeg U (Subset.trans hU (Finset.erase_subset v W)) hne) rfl
    let used : Finset (Fin 5) := (W.filter (G.Adj v)).image c'
    have hused_lt : used.card < (Finset.univ : Finset (Fin 5)).card := by
      have hle : used.card ≤ (W.filter (G.Adj v)).card := Finset.card_image_le
      have hu5 : (Finset.univ : Finset (Fin 5)).card = 5 := Fintype.card_fin 5
      omega
    obtain ⟨col, _, hcol_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
    refine ⟨Function.update c' v col, ?_⟩
    intro x hx y hy hxy
    by_cases hxv : x = v
    · subst hxv
      have hyv : y ≠ x := hxy.ne.symm
      rw [Function.update_self, Function.update_of_ne hyv]
      intro hEq
      exact hcol_not (Finset.mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, hxy⟩, hEq.symm⟩)
    · by_cases hyv : y = v
      · subst hyv
        rw [Function.update_of_ne hxv, Function.update_self]
        intro hEq
        exact hcol_not (Finset.mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hxy.symm⟩, hEq⟩)
      · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
        exact hc' x (mem_erase.mpr ⟨hxv, hx⟩) y (mem_erase.mpr ⟨hyv, hy⟩) hxy

/- ## Part 2: 39-Vertex Ramsey Witness `3 × C₁₃(1, 5)` (`H(m) ≤ 12` for `m ≤ 39`) -/

private def c13Adj (x y : Fin 13) : Bool :=
  let d := (y.val + 13 - x.val) % 13
  d == 1 || d == 5 || d == 8 || d == 12

private lemma c13Adj_symm (x y : Fin 13) : c13Adj x y = c13Adj y x := by
  revert x y; decide

private lemma c13Adj_irrefl (x : Fin 13) : c13Adj x x = false := by
  revert x; decide

private lemma c13Adj_shift (x y z : Fin 13) : c13Adj (x - z) (y - z) = c13Adj x y := by
  revert x y z; decide

private lemma c13Adj_triangle_free_zero :
    ∀ y z : Fin 13, ¬ (c13Adj 0 y = true ∧ c13Adj 0 z = true ∧ c13Adj y z = true) := by
  decide

private lemma c13Adj_no_indep4_nonnb :
    ∀ a b c d : Fin 13,
      a < b → b < c → c < d → 0 < a →
      c13Adj 0 a = false → c13Adj 0 b = false → c13Adj 0 c = false → c13Adj 0 d = false →
      c13Adj a b = true ∨ c13Adj a c = true ∨ c13Adj a d = true ∨
      c13Adj b c = true ∨ c13Adj b d = true ∨ c13Adj c d = true := by
  decide

private def C13 : SimpleGraph (Fin 13) where
  Adj x y := c13Adj x y = true
  symm := ⟨fun x y h => by rw [c13Adj_symm]; exact h⟩
  loopless := ⟨fun x h => by rw [c13Adj_irrefl] at h; exact Bool.false_ne_true h⟩

private lemma C13_cliqueFree_three : C13.CliqueFree 3 := by
  intro t ht
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := is3Clique_iff.mp ht
  have h1 : c13Adj 0 (y - x) = true := by
    have := c13Adj_shift x y x; rw [sub_self] at this; rw [this]; exact hxy
  have h2 : c13Adj 0 (z - x) = true := by
    have := c13Adj_shift x z x; rw [sub_self] at this; rw [this]; exact hxz
  have h3 : c13Adj (y - x) (z - x) = true := by
    rw [c13Adj_shift]; exact hyz
  exact c13Adj_triangle_free_zero (y - x) (z - x) ⟨h1, h2, h3⟩

private lemma C13_no_indep_five : ∀ s : Finset (Fin 13), ¬ C13.IsNIndepSet 5 s := by
  intro s hs
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [hs.card_eq]; omega : 0 < s.card)
  let s' : Finset (Fin 13) := s.image (fun x => x - x₀)
  have hs'_card : s'.card = 5 := by
    rw [Finset.card_image_of_injective s sub_left_injective, hs.card_eq]
  have h0s' : (0 : Fin 13) ∈ s' := Finset.mem_image.mpr ⟨x₀, hx₀, sub_self x₀⟩
  have hs'_indep : ∀ u ∈ s', ∀ v ∈ s', u ≠ v → c13Adj u v = false := by
    intro u hu v hv huv
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
    have hne : u₀ ≠ v₀ := fun h => huv (by rw [h])
    have hnot : ¬ C13.Adj u₀ v₀ := hs.isIndepSet hu₀ hv₀ hne
    rw [c13Adj_shift]
    cases hb : c13Adj u₀ v₀
    · rfl
    · exact absurd hb hnot
  let r : Finset (Fin 13) := s'.erase 0
  have hr_card : r.card = 4 := by rw [Finset.card_erase_of_mem h0s', hs'_card]
  let l := r.sort (· ≤ ·)
  have hl_len : l.length = 4 := by rw [Finset.length_sort, hr_card]
  have hl_le : l.Pairwise (· ≤ ·) := r.pairwise_sort (· ≤ ·)
  have hl_nd : l.Nodup := r.sort_nodup (· ≤ ·)
  match hl : l with
  | [a, b, c, d] =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hl_le
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hl_nd
    have hab : a < b := lt_of_le_of_ne hl_le.1.1 hl_nd.1.1
    have hbc : b < c := lt_of_le_of_ne hl_le.2.1.1 hl_nd.2.1.1
    have hcd : c < d := lt_of_le_of_ne hl_le.2.2.1 hl_nd.2.2.1
    have hmem_r : ∀ u, u ∈ [a, b, c, d] → u ∈ r := fun u hu => by
      have : u ∈ l := hl ▸ hu
      exact (Finset.mem_sort (· ≤ ·)).mp this
    have ha_r := hmem_r a (by simp)
    have hb_r := hmem_r b (by simp)
    have hc_r := hmem_r c (by simp)
    have hd_r := hmem_r d (by simp)
    have ha_ne0 : a ≠ 0 := (mem_erase.mp ha_r).1
    have ha_pos : 0 < a := Fin.pos_iff_ne_zero.mpr ha_ne0
    have ha_s' := (mem_erase.mp ha_r).2
    have hb_s' := (mem_erase.mp hb_r).2
    have hc_s' := (mem_erase.mp hc_r).2
    have hd_s' := (mem_erase.mp hd_r).2
    have h0a := hs'_indep 0 h0s' a ha_s' ha_ne0.symm
    have h0b := hs'_indep 0 h0s' b hb_s' (mem_erase.mp hb_r).1.symm
    have h0c := hs'_indep 0 h0s' c hc_s' (mem_erase.mp hc_r).1.symm
    have h0d := hs'_indep 0 h0s' d hd_s' (mem_erase.mp hd_r).1.symm
    have hdisj := c13Adj_no_indep4_nonnb a b c d hab hbc hcd ha_pos h0a h0b h0c h0d
    have hfa := hs'_indep a ha_s' b hb_s' (ne_of_lt hab)
    have hfb := hs'_indep a ha_s' c hc_s' (ne_of_lt (lt_trans hab hbc))
    have hfc := hs'_indep a ha_s' d hd_s' (ne_of_lt (lt_trans (lt_trans hab hbc) hcd))
    have hfd := hs'_indep b hb_s' c hc_s' (ne_of_lt hbc)
    have hfe := hs'_indep b hb_s' d hd_s' (ne_of_lt (lt_trans hbc hcd))
    have hff := hs'_indep c hc_s' d hd_s' (ne_of_lt hcd)
    rcases hdisj with h | h | h | h | h | h <;> simp_all
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hl_len

private def mod13 (x : Fin 39) : Fin 13 :=
  ⟨x.val % 13, Nat.mod_lt _ (by omega)⟩

private def F39 : SimpleGraph (Fin 39) where
  Adj x y := x.val / 13 = y.val / 13 ∧ C13.Adj (mod13 x) (mod13 y)
  symm := ⟨fun _ _ ⟨hq, ha⟩ => ⟨hq.symm, ha.symm⟩⟩
  loopless := ⟨fun _ ⟨_, ha⟩ => ha.ne rfl⟩

private lemma F39_cliqueFree_three : F39.CliqueFree 3 := by
  intro t ht
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := is3Clique_iff.mp ht
  exact C13_cliqueFree_three {mod13 x, mod13 y, mod13 z}
    (is3Clique_triple_iff.mpr ⟨hxy.2, hxz.2, hyz.2⟩)

private lemma F39_no_indep_thirteen : ∀ s : Finset (Fin 39), ¬ F39.IsNIndepSet 13 s := by
  intro s hs
  let s0 := s.filter (fun x : Fin 39 => x.val / 13 = 0)
  let s1 := s.filter (fun x : Fin 39 => x.val / 13 = 1)
  let s2 := s.filter (fun x : Fin 39 => x.val / 13 = 2)
  have hsum : s0.card + s1.card + s2.card = 13 := by
    have hu : s = s0 ∪ (s1 ∪ s2) := by
      ext x; simp only [s0, s1, s2, mem_union, mem_filter]
      constructor
      · intro hx
        have hq : x.val / 13 = 0 ∨ x.val / 13 = 1 ∨ x.val / 13 = 2 := by have := x.isLt; omega
        rcases hq with h | h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr (Or.inl ⟨hx, h⟩)
        · exact Or.inr (Or.inr ⟨hx, h⟩)
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hd12 : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hd0 : Disjoint s0 (s1 ∪ s2) := by
      rw [Finset.disjoint_left]; intro x h0 h12
      have := (mem_filter.mp h0).2
      rcases mem_union.mp h12 with h1 | h2 <;> [have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2] <;> omega
    have hc : s.card = s0.card + (s1.card + s2.card) := by
      rw [hu, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd12]
    rw [hs.card_eq] at hc; omega
  have handle_block (k : ℕ) (sk : Finset (Fin 39)) (hsub : sk ⊆ s)
      (hq : ∀ x ∈ sk, x.val / 13 = k) (hge5 : 5 ≤ sk.card) : False := by
    have hinj : Set.InjOn mod13 (sk : Set (Fin 39)) := by
      intro x hx y hy hEq
      have hqx := hq x (Finset.mem_coe.mp hx)
      have hqy := hq y (Finset.mem_coe.mp hy)
      have hm : x.val % 13 = y.val % 13 := congrArg Fin.val hEq
      exact Fin.ext (by omega)
    have hcard_im : (sk.image mod13).card = sk.card := Finset.card_image_of_injOn hinj
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ (sk.image mod13).card)
    refine C13_no_indep_five t ⟨?_, ht_card⟩
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (ht_sub ha)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (ht_sub hb)
    have hxy : x ≠ y := fun h => hab (by rw [h])
    intro hadj
    exact hs.isIndepSet (hsub hx) (hsub hy) hxy ⟨(hq x hx).trans (hq y hy).symm, hadj⟩
  by_cases h0 : 5 ≤ s0.card
  · exact handle_block 0 s0 (Finset.filter_subset _ s) (fun x hx => (mem_filter.mp hx).2) h0
  · by_cases h1 : 5 ≤ s1.card
    · exact handle_block 1 s1 (Finset.filter_subset _ s) (fun x hx => (mem_filter.mp hx).2) h1
    · exact handle_block 2 s2 (Finset.filter_subset _ s) (fun x hx => (mem_filter.mp hx).2) (by omega)

private lemma H_le_twelve_of_le_thirty_nine {m : ℕ} (hm : m ≤ 39) : Erdos151.H m ≤ 12 := by
  let emb : Fin m ↪ Fin 39 := Fin.castLEEmb hm
  let Fm : SimpleGraph (Fin m) := F39.comap emb
  have hFm_tf : Fm.CliqueFree 3 := by
    intro t ht
    apply F39_cliqueFree_three (t.map emb)
    refine ⟨?_, by rw [Finset.card_map, ht.card_eq]⟩
    intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact ht.isClique hx' hy' (fun h => hxy (congrArg emb h))
  obtain ⟨s, hs⟩ := OMA.R_Erdos151_erdos_151_R1.exists_indep_H m Fm hFm_tf
  by_contra hgt
  have h13 : 13 ≤ (s.map emb).card := by rw [Finset.card_map, hs.card_eq]; omega
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq h13
  refine F39_no_indep_thirteen t ⟨?_, ht_card⟩
  intro x hx y hy hxy
  obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp (ht_sub hx)
  obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp (ht_sub hy)
  exact hs.isIndepSet hx' hy' (fun h => hxy (congrArg emb h))

/- ## Part 3: Minimum Degree ≥ 2 via Vertex Separation -/

private lemma one_le_H_of_pos {m : ℕ} (hm : 0 < m) : 1 ≤ Erdos151.H m := by
  have hbdd : BddAbove {k : ℕ | ∀ F : SimpleGraph (Fin m), F.CliqueFree 3 → ∃ s, F.IsNIndepSet k s} := by
    refine ⟨m, ?_⟩
    intro k hk
    obtain ⟨s, hs⟩ := hk ⊥ (cliqueFree_bot (by norm_num))
    simpa [hs.card_eq] using Finset.card_le_univ s
  have hmem : 1 ∈ {k : ℕ | ∀ F : SimpleGraph (Fin m), F.CliqueFree 3 → ∃ s, F.IsNIndepSet k s} := by
    intro F _
    refine ⟨{⟨0, hm⟩}, ?_, Finset.card_singleton _⟩
    intro x hx y hy hxy
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact (hxy (hx.trans hy.symm)).elim
  exact le_csSup hbdd hmem

private lemma two_le_deg_of_sep {n : ℕ} (hn : 39 ≤ n) (G : SimpleGraph (Fin (n + 1)))
    (hsep : ∀ A B : Finset (Fin (n + 1)), A ∪ B = univ → A.card < n + 1 →
      B.card < n + 1 →
      (A ∩ B).card ≤ min (Erdos151.H (A \ B).card) (Erdos151.H (B \ A).card) →
      ∃ x ∈ A \ B, ∃ y ∈ B \ A, G.Adj x y) :
    ∀ v : Fin (n + 1), 2 ≤ (univ.filter (G.Adj v)).card := by
  intro v
  by_contra hlt
  let N := univ.filter (G.Adj v)
  have hNle1 : N.card ≤ 1 := by dsimp only [N]; omega
  let A := insert v N
  let B := univ.erase v
  have hvN : v ∉ N := by simp [N]
  have hAB : A ∪ B = univ := by
    ext x; simp only [A, B, mem_union, mem_insert, mem_erase, mem_univ, iff_true]
    by_cases h : x = v <;> simp [h]
  have hA_card : A.card < n + 1 := by
    rw [Finset.card_insert_of_notMem hvN]; omega
  have hB_card : B.card < n + 1 := by
    rw [Finset.card_erase_of_mem (mem_univ v), Finset.card_univ, Fintype.card_fin]; omega
  have hAinterB : A ∩ B = N := by
    ext x; simp only [A, B, mem_inter, mem_insert, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨rfl | hxN, hxv⟩
      · exact (hxv rfl).elim
      · exact hxN
    · intro hxN
      exact ⟨Or.inr hxN, fun h => hvN (h ▸ hxN)⟩
  have hAsdiffB : A \ B = {v} := by
    ext x; simp only [A, B, mem_sdiff, mem_insert, mem_erase, mem_univ, and_true, mem_singleton, not_not]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
  have hBA_pos : 0 < (B \ A).card := by
    have hsub : B \ A ∪ A = univ := by
      rw [Finset.sdiff_union_self_eq_union, Finset.union_comm, hAB]
    have hle := Finset.card_union_le (B \ A) A
    rw [hsub, Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hmin1 : (A ∩ B).card ≤ min (Erdos151.H (A \ B).card) (Erdos151.H (B \ A).card) := by
    rw [hAinterB, hAsdiffB, Finset.card_singleton]
    have h1 := one_le_H_of_pos (by omega : 0 < 1)
    have h2 := one_le_H_of_pos hBA_pos
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := hsep A B hAB hA_card hB_card hmin1
  rw [hAsdiffB, mem_singleton] at hx
  subst hx
  have hy_notA : y ∉ A := (mem_sdiff.mp hy).2
  exact hy_notA (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hxy⟩))

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R1_H1_R1.H2 := by
  intro h1 h2 n G h13 hjump hcf4 hlow hnohit hsep
  have h39 : 39 ≤ n := by
    by_contra hlt
    have hle12 := H_le_twelve_of_le_thirty_nine (by omega : n + 1 ≤ 39)
    omega
  have hdeg2 : ∀ v, 2 ≤ (univ.filter (G.Adj v)).card := two_le_deg_of_sep h39 G hsep
  have hno5col : ¬ ∃ c : Fin (n + 1) → Fin 5, ∀ x y, G.Adj x y → c x ≠ c y := by
    rintro ⟨c, hc⟩
    exact hnohit (hitting_of_five_coloring G hcf4 c hc)
  have hcore5 : ∃ U : Finset (Fin (n + 1)), U.Nonempty ∧ ∀ v ∈ U, 5 ≤ (U.filter (G.Adj v)).card := by
    by_contra hnoU
    have hdeg_all : ∀ U ⊆ (univ : Finset (Fin (n + 1))), U.Nonempty →
        ∃ v ∈ U, (U.filter (G.Adj v)).card ≤ 4 := by
      intro U _ hUne
      by_contra hgt4
      push Not at hgt4
      exact hnoU ⟨U, hUne, hgt4⟩
    obtain ⟨c, hc⟩ := five_colorable_of_four_degenerate G univ hdeg_all
    exact hno5col ⟨c, fun x y hxy => hc x (mem_univ x) y (mem_univ y) hxy⟩
  by_cases hlow4 : ∃ v, (univ.filter (G.Adj v)).card ≤ 4
  · exact h1 n G h39 h13 hjump hcf4 hdeg2 hlow4 hlow hno5col hcore5 hnohit hsep
  · have hdeg5 : ∀ v, 5 ≤ (univ.filter (G.Adj v)).card := by
      intro v; by_contra hlt; exact hlow4 ⟨v, by omega⟩
    exact h2 n G h39 h13 hjump hcf4 hdeg5 hlow hno5col hnohit hsep

end OMA.R_Erdos151_erdos_151_R1_H1_R1_H2_R1
