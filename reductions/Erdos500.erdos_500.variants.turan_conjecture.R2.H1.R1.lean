import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R2
import Mathlib

-- Reduction Erdos500.erdos_500.variants.turan_conjecture.R2.H1.R1 of step R2.H1

/-!
# Link-Disjointness, Handshaking, and Codegree-Band Reduction for Turán's Tetrahedron Conjecture (`R2.H1`)

Reduces `OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R2.H1` (`K₄³`-free 3-graphs with a pair
`(x, y)` of codegree `> 2n/3`) to two sharper codegree regimes, each enriched with unconditionally
proved structural invariants:
- `H1`: Near-Turán super-critical codegree band `2 * n < 3 * |N(x, y)| ∧ 4 * |N(x, y)| ≤ 3 * n`,
  with link-graph disjointness `|E(L_x[S])| + |E(L_y[S])| ≤ S.card.choose 2` and a high-degree
  vertex `(deg_H(v) : ℝ) > (5/9 + ε) * (n - 1).choose 2`.
- `H2`: Extreme codegree band `3 * n < 4 * |N(x, y)|`, with the same link-graph disjointness
  and high-degree vertex invariants.

Unconditionally proved inside this file (zero `sorry`, standard axioms only):
1. **Link-Triangle Exclusion (`link_triangle_nonedge`)**: in any `K₄³`-free 3-graph, no triangle
   of a vertex link `L_v` is an edge of `H`.
2. **Common-Neighborhood Link Disjointness (`common_links_disjoint_card`)**: for any `x ≠ y` and
   `S = N(x, y)`, the restricted link graphs `L_x[S]` and `L_y[S]` are edge-disjoint, proving
   `|E(L_x[S])| + |E(L_y[S])| ≤ S.card.choose 2`.
3. **3-Graph Handshaking Identity (`three_mul_card_eq_sum_deg`)**: `3 * H.card = ∑ v, deg_H(v)`.
4. **High-Degree Vertex Extraction (`exists_high_deg_of_gt`)**: whenever
   `(H.card : ℝ) > (5/9 + ε) * n.choose 3` (with `n ≥ 3`), there exists `v : Fin n` with
   `((H.filter (v ∈ ·)).card : ℝ) > (5/9 + ε) * (n - 1).choose 2`.
-/

namespace OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R2_H1_R1

open Finset Filter
open scoped Classical

/-- H1: Near-Turán super-critical codegree band `2n/3 < |N(x, y)| ≤ 3n/4`, enriched with
`L_x[S] ∩ L_y[S] = ∅` (`|E(L_x[S])| + |E(L_y[S])| ≤ |S|.choose 2`) and a high-degree vertex. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
    (∀ e ∈ H, e.card = 3) →
    (¬ ∃ S : Finset (Fin n), S.card = 4 ∧ S.powersetCard 3 ⊆ H) →
    (∃ v : Fin n, (5 / 9 + ε) * ((n - 1).choose 2 : ℝ) < ((H.filter (v ∈ ·)).card : ℝ)) →
    (∃ x y : Fin n, x ≠ y ∧
      let S := Finset.univ.filter (fun z => ({x, y, z} : Finset (Fin n)) ∈ H)
      2 * n < 3 * S.card ∧ 4 * S.card ≤ 3 * n ∧
      (S.powersetCard 2 |>.filter (fun p => insert x p ∈ H)).card +
        (S.powersetCard 2 |>.filter (fun p => insert y p ∈ H)).card ≤ S.card.choose 2) →
    (H.card : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ)

/-- H2: Extreme codegree band `3n/4 < |N(x, y)|`, enriched with `|E(L_x[S])| + |E(L_y[S])| ≤ |S|.choose 2`
and a high-degree vertex. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
    (∀ e ∈ H, e.card = 3) →
    (¬ ∃ S : Finset (Fin n), S.card = 4 ∧ S.powersetCard 3 ⊆ H) →
    (∃ v : Fin n, (5 / 9 + ε) * ((n - 1).choose 2 : ℝ) < ((H.filter (v ∈ ·)).card : ℝ)) →
    (∃ x y : Fin n, x ≠ y ∧
      let S := Finset.univ.filter (fun z => ({x, y, z} : Finset (Fin n)) ∈ H)
      3 * n < 4 * S.card ∧
      (S.powersetCard 2 |>.filter (fun p => insert x p ∈ H)).card +
        (S.powersetCard 2 |>.filter (fun p => insert y p ∈ H)).card ≤ S.card.choose 2) →
    (H.card : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ)

section Helpers

/- ## Part 1: Link-Triangle Exclusion and Common-Neighborhood Link Disjointness -/

private lemma link_triangle_nonedge {n : ℕ} (H : Finset (Finset (Fin n)))
    (hfree : ¬ ∃ S : Finset (Fin n), S.card = 4 ∧ S.powersetCard 3 ⊆ H)
    {v a b c : Fin n} (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hvab : ({v, a, b} : Finset (Fin n)) ∈ H)
    (hvac : ({v, a, c} : Finset (Fin n)) ∈ H)
    (hvbc : ({v, b, c} : Finset (Fin n)) ∈ H) :
    ({a, b, c} : Finset (Fin n)) ∉ H := by
  intro habc
  apply hfree
  refine ⟨{v, a, b, c}, ?_, ?_⟩
  · rw [card_insert_of_notMem (by simp [hva, hvb, hvc]),
      card_insert_of_notMem (by simp [hab, hac]),
      card_pair hbc]
  · intro t ht
    rw [mem_powersetCard] at ht
    rcases ht with ⟨htsub, htcard⟩
    by_cases hv : v ∈ t
    · by_cases ha : a ∈ t
      · by_cases hb : b ∈ t
        · have heq : t = {v, a, b} := by
            apply Finset.eq_of_subset_of_card_le
            · intro z hz
              have h1 := htsub hz
              simp only [mem_insert, mem_singleton] at h1 ⊢
              rcases h1 with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exfalso
                have h4 : ({v, a, b, z} : Finset (Fin n)) ⊆ t := by
                  intro u hu
                  simp only [mem_insert, mem_singleton] at hu
                  rcases hu with rfl | rfl | rfl | rfl <;> assumption
                have hle := card_le_card h4
                rw [card_insert_of_notMem (by simp [hva, hvb, hvc]),
                  card_insert_of_notMem (by simp [hab, hac]),
                  card_pair hbc, htcard] at hle
                omega
            · rw [card_insert_of_notMem (by simp [hva, hvb]), card_pair hab, htcard]
          rwa [heq]
        · have heq : t = {v, a, c} := by
            apply Finset.eq_of_subset_of_card_le
            · intro z hz
              have h1 := htsub hz
              simp only [mem_insert, mem_singleton] at h1 ⊢
              rcases h1 with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact (hb hz).elim
              · exact Or.inr (Or.inr rfl)
            · rw [card_insert_of_notMem (by simp [hva, hvc]), card_pair hac, htcard]
          rwa [heq]
      · have heq : t = {v, b, c} := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            have h1 := htsub hz
            simp only [mem_insert, mem_singleton] at h1 ⊢
            rcases h1 with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact (ha hz).elim
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · rw [card_insert_of_notMem (by simp [hvb, hvc]), card_pair hbc, htcard]
        rwa [heq]
    · have heq : t = {a, b, c} := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          have h1 := htsub hz
          simp only [mem_insert, mem_singleton] at h1 ⊢
          rcases h1 with rfl | rfl | rfl | rfl
          · exact (hv hz).elim
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc, htcard]
      rwa [heq]

private lemma common_links_disjoint_card {n : ℕ} (H : Finset (Finset (Fin n)))
    (hunif : ∀ e ∈ H, e.card = 3)
    (hfree : ¬ ∃ S : Finset (Fin n), S.card = 4 ∧ S.powersetCard 3 ⊆ H)
    {x y : Fin n} (hxy : x ≠ y) :
    let S := Finset.univ.filter (fun z => ({x, y, z} : Finset (Fin n)) ∈ H)
    (S.powersetCard 2 |>.filter (fun p => insert x p ∈ H)).card +
      (S.powersetCard 2 |>.filter (fun p => insert y p ∈ H)).card ≤ S.card.choose 2 := by
  intro S
  let Ax := S.powersetCard 2 |>.filter (fun p => insert x p ∈ H)
  let Ay := S.powersetCard 2 |>.filter (fun p => insert y p ∈ H)
  have hdisj : Disjoint Ax Ay := by
    rw [Finset.disjoint_left]
    intro p hpx hpy
    have hpS : p ⊆ S := (mem_powersetCard.mp (mem_filter.mp hpx).1).1
    have hp2 : p.card = 2 := (mem_powersetCard.mp (mem_filter.mp hpx).1).2
    have hxH : insert x p ∈ H := (mem_filter.mp hpx).2
    have hyH : insert y p ∈ H := (mem_filter.mp hpy).2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hp2
    have haS : a ∈ S := hpS (by simp)
    have hbS : b ∈ S := hpS (by simp)
    have hxya : ({x, y, a} : Finset (Fin n)) ∈ H := (mem_filter.mp haS).2
    have hxyb : ({x, y, b} : Finset (Fin n)) ∈ H := (mem_filter.mp hbS).2
    have hxa : x ≠ a := by
      intro h; subst h
      have hcard := hunif _ hxya
      have hle : ({x, y, x} : Finset (Fin n)).card ≤ 2 := by
        rw [show ({x, y, x} : Finset (Fin n)) = {x, y} by ext z; simp [or_comm, or_left_comm]]
        exact card_le_two
      omega
    have hxb : x ≠ b := by
      intro h; subst h
      have hcard := hunif _ hxyb
      have hle : ({x, y, x} : Finset (Fin n)).card ≤ 2 := by
        rw [show ({x, y, x} : Finset (Fin n)) = {x, y} by ext z; simp [or_comm, or_left_comm]]
        exact card_le_two
      omega
    have hya : y ≠ a := by
      intro h; subst h
      have hcard := hunif _ hxya
      have hle : ({x, y, y} : Finset (Fin n)).card ≤ 2 := by
        rw [show ({x, y, y} : Finset (Fin n)) = {x, y} by ext z; simp [or_comm, or_left_comm]]
        exact card_le_two
      omega
    have hyb : y ≠ b := by
      intro h; subst h
      have hcard := hunif _ hxyb
      have hle : ({x, y, y} : Finset (Fin n)).card ≤ 2 := by
        rw [show ({x, y, y} : Finset (Fin n)) = {x, y} by ext z; simp [or_comm, or_left_comm]]
        exact card_le_two
      omega
    exact link_triangle_nonedge H hfree hxy hxa hxb hya hyb hab hxya hxyb hxH hyH
  calc Ax.card + Ay.card = (Ax ∪ Ay).card := (card_union_of_disjoint hdisj).symm
    _ ≤ (S.powersetCard 2).card := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    _ = S.card.choose 2 := card_powersetCard 2 S

/- ## Part 2: 3-Graph Handshaking & High-Degree Vertex Extraction -/

private lemma three_mul_card_eq_sum_deg {n : ℕ} (H : Finset (Finset (Fin n)))
    (hunif : ∀ e ∈ H, e.card = 3) :
    3 * H.card = ∑ v : Fin n, (H.filter (v ∈ ·)).card := by
  have h1 : ∑ e ∈ H, e.card = ∑ v : Fin n, (H.filter (v ∈ ·)).card := by
    calc ∑ e ∈ H, e.card
        = ∑ e ∈ H, ∑ v : Fin n, if v ∈ e then 1 else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          simp
      _ = ∑ v : Fin n, ∑ e ∈ H, if v ∈ e then 1 else 0 := Finset.sum_comm
      _ = ∑ v : Fin n, (H.filter (v ∈ ·)).card := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.card_filter]
  have h2 : ∑ e ∈ H, e.card = 3 * H.card := by
    rw [Finset.sum_congr rfl (fun e he => hunif e he), Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private lemma three_mul_choose_three (n : ℕ) (hn : 3 ≤ n) :
    3 * n.choose 3 = n * (n - 1).choose 2 := by
  have h1 := OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R2.six_mul_choose_three n
  have h2 := OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R2.two_mul_choose_two (n - 1)
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub] at h2
  have h3 : 2 * (3 * n.choose 3) = 2 * (n * (n - 1).choose 2) := by
    calc 2 * (3 * n.choose 3) = 6 * n.choose 3 := by ring
      _ = n * (n - 1) * (n - 2) := h1
      _ = n * ((n - 1) * (n - 2)) := by ring
      _ = n * (2 * (n - 1).choose 2) := by rw [← h2]
      _ = 2 * (n * (n - 1).choose 2) := by ring
  omega

private lemma exists_high_deg_of_gt {n : ℕ} (hn : 3 ≤ n) (H : Finset (Finset (Fin n)))
    (hunif : ∀ e ∈ H, e.card = 3) {α : ℝ}
    (hgt : α * (n.choose 3 : ℝ) < (H.card : ℝ)) :
    ∃ v : Fin n, α * ((n - 1).choose 2 : ℝ) < ((H.filter (v ∈ ·)).card : ℝ) := by
  by_contra h
  push Not at h
  have hsum : (∑ v : Fin n, ((H.filter (v ∈ ·)).card : ℝ)) ≤
      ∑ _v : Fin n, α * ((n - 1).choose 2 : ℝ) :=
    Finset.sum_le_sum fun v _ => h v
  have hhs : (3 * H.card : ℝ) = ∑ v : Fin n, ((H.filter (v ∈ ·)).card : ℝ) := by
    exact_mod_cast three_mul_card_eq_sum_deg H hunif
  have hch : (3 * n.choose 3 : ℝ) = (n : ℝ) * ((n - 1).choose 2 : ℝ) := by
    exact_mod_cast three_mul_choose_three n hn
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hle : (3 * H.card : ℝ) ≤ 3 * (α * (n.choose 3 : ℝ)) := by
    calc (3 * H.card : ℝ) = ∑ v : Fin n, ((H.filter (v ∈ ·)).card : ℝ) := hhs
      _ ≤ (n : ℝ) * (α * ((n - 1).choose 2 : ℝ)) := hsum
      _ = α * ((n : ℝ) * ((n - 1).choose 2 : ℝ)) := by ring
      _ = α * (3 * (n.choose 3 : ℝ)) := by rw [← hch]
      _ = 3 * (α * (n.choose 3 : ℝ)) := by ring
  linarith

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R2.H1 := by
  intro h1 h2 ε hε
  filter_upwards [h1 ε hε, h2 ε hε, eventually_ge_atTop 3] with n hA hB hn3
  intro H hunif hfree ⟨x, y, hxy, hcodeg⟩
  by_contra hgt
  push Not at hgt
  have hdeg := exists_high_deg_of_gt hn3 H hunif hgt
  have hdisj := common_links_disjoint_card H hunif hfree hxy
  let S := Finset.univ.filter (fun z => ({x, y, z} : Finset (Fin n)) ∈ H)
  by_cases h4 : 4 * S.card ≤ 3 * n
  · exact (not_le_of_gt hgt) (hA H hunif hfree hdeg ⟨x, y, hxy, hcodeg, h4, hdisj⟩)
  · exact (not_le_of_gt hgt) (hB H hunif hfree hdeg ⟨x, y, hxy, lt_of_not_ge h4, hdisj⟩)

end OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R2_H1_R1
