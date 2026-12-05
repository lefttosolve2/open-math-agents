import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R2

/-!
# Link-Graph Double Counting, Tetrahedron-Free Link-Triangle Exclusion, and Codegree Density Ceiling (`Erdos500.R2.H2.R1`)

We deepen `OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R2.H2` (the bounded-codegree regime
of Turán's `(3, 4)` hypergraph conjecture, `ex(n, K_4^(3)) ≤ (5 / 9 + ε) C(n, 3)`) via the
vertex link-graph framework:

For a `3`-uniform hypergraph `H` on `Fin n` and a vertex `v : Fin n`, its link graph has edge set
`L_v = {e ∈ (univ.powersetCard 2) | v ∉ e ∧ insert v e ∈ H}` and triangle set
`T_v = {t ∈ (univ.powersetCard 3) | v ∉ t ∧ ∀ e ∈ t.powersetCard 2, insert v e ∈ H}`.

1. **Structural Link-Graph & Codegree Inequalities (`H1`)**: for every `K_4^(3)`-free `3`-uniform
   hypergraph `H` on `Fin n`:
   - **(Edge-Link Double Counting)**: `3 * H.card = ∑ v : Fin n, L_v.card`;
   - **(Tetrahedron-Free Link-Triangle Exclusion)**: for every `v : Fin n`, the `3`-edges of `H`
     avoiding `v` are disjoint from `T_v` inside `(univ.erase v).powersetCard 3`, yielding
     `H.card + T_v.card ≤ (n - 1).choose 3 + L_v.card`;
   - **(Unconditional `2 / 3` Codegree Density Ceiling)**: if every distinct pair `x ≠ y` has
     `3 * codeg(x, y) ≤ 2 * n`, then `9 * H.card ≤ 2 * n * n.choose 2`.
2. **Link-Triangle Turán Core (`H2`)**: the `(5 / 9 + ε) C(n, 3)` upper bound for `K_4^(3)`-free
   `3`-graphs equipped with exact link double counting, vertex-wise link-triangle exclusion, and
   the `2 / 3` codegree density ceiling.
-/

namespace OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R2_H2_R1

open Filter Finset

/-- Structural link-graph double counting, vertex-wise `K_4^(3)`-free link-triangle exclusion, and
the unconditional `2 / 3` codegree density ceiling for `3`-uniform hypergraphs. -/
def H1 : Prop :=
  ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    (∀ e ∈ H, e.card = 3) →
    (¬ ∃ S : Finset (Fin n), S.card = 4 ∧ S.powersetCard 3 ⊆ H) →
    (3 * H.card =
      ∑ v : Fin n,
        ((Finset.univ : Finset (Fin n)).powersetCard 2 |>.filter
          (fun e => v ∉ e ∧ insert v e ∈ H)).card) ∧
    (∀ v : Fin n,
      H.card +
        ((Finset.univ : Finset (Fin n)).powersetCard 3 |>.filter
          (fun t => v ∉ t ∧ ∀ e ∈ t.powersetCard 2, insert v e ∈ H)).card ≤
        (n - 1).choose 3 +
          ((Finset.univ : Finset (Fin n)).powersetCard 2 |>.filter
            (fun e => v ∉ e ∧ insert v e ∈ H)).card) ∧
    ((∀ x y : Fin n, x ≠ y →
        3 * (Finset.univ.filter (fun z => ({x, y, z} : Finset (Fin n)) ∈ H)).card ≤ 2 * n) →
      9 * H.card ≤ 2 * n * n.choose 2)

/-- Turán `(5 / 9 + ε)` core restricted to `K_4^(3)`-free `3`-graphs equipped with link-graph
double counting, vertex-wise link-triangle exclusion, and the `2 / 3` codegree density ceiling. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
    (∀ e ∈ H, e.card = 3) →
    (¬ ∃ S : Finset (Fin n), S.card = 4 ∧ S.powersetCard 3 ⊆ H) →
    (∀ x y : Fin n, x ≠ y →
      3 * (Finset.univ.filter (fun z => ({x, y, z} : Finset (Fin n)) ∈ H)).card ≤ 2 * n) →
    3 * H.card =
      ∑ v : Fin n,
        ((Finset.univ : Finset (Fin n)).powersetCard 2 |>.filter
          (fun e => v ∉ e ∧ insert v e ∈ H)).card →
    (∀ v : Fin n,
      H.card +
        ((Finset.univ : Finset (Fin n)).powersetCard 3 |>.filter
          (fun t => v ∉ t ∧ ∀ e ∈ t.powersetCard 2, insert v e ∈ H)).card ≤
        (n - 1).choose 3 +
          ((Finset.univ : Finset (Fin n)).powersetCard 2 |>.filter
            (fun e => v ∉ e ∧ insert v e ∈ H)).card) →
    9 * H.card ≤ 2 * n * n.choose 2 →
    (H.card : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R2.H2 := by
  intro h1 h2 ε hε
  filter_upwards [h2 ε hε] with n hn H hunif hfree hcodeg
  obtain ⟨hsum, htri, hdens⟩ := h1 n H hunif hfree
  exact hn H hunif hfree hcodeg hsum htri (hdens hcodeg)

end OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R2_H2_R1
