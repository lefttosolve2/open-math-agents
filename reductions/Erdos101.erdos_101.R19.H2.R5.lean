import OMAReductions.R_Erdos101_erdos_101_R19

/-!
# Rich triangles and the rank of the collinearity equations

Fix distinct abscissas and let the ordinates vary. Each prescribed collinear
quadruple gives homogeneous linear equations in those ordinates. After
discarding quadruples with few rich triangles, the remaining problem asks
for a certificate in the span of these equations forcing five points onto
one line.

Such a certificate is a natural obstruction over the reals. For a fixed
five-set, the ordinates making its points collinear form a linear subspace.
If every solution of the block equations has some collinear five-set, a
finite union of these subspaces covers the solution space. One must then
contain the whole solution space, so its equations lie in the block row span.
-/

-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R19_H2_R5

open EuclideanGeometry Finset
open scoped Classical

/-- A generic shear separates the abscissas. Project the four-point lines to
four-element blocks and the rich triangles to triples covered pairwise by
blocks. Noncollinearity prevents any one block from containing the triple. -/
def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∃ (X : Finset ℝ) (y : ℝ → ℝ) (B T : Finset (Finset ℝ)),
      X.card = S.card ∧
      (∀ m d : ℝ, (X.filter fun i => y i = m * i + d).card ≤ 4) ∧
      B ⊆ X.powersetCard 4 ∧
      (∀ e ∈ B, ∃ m d : ℝ, ∀ i ∈ e, y i = m * i + d) ∧
      (∀ e ∈ B, ∀ f ∈ B, e ≠ f → (e ∩ f).card ≤ 1) ∧
      T ⊆ X.powersetCard 3 ∧
      (∀ t ∈ T, (∀ e ∈ B, ¬ t ⊆ e) ∧
        ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ∃ e ∈ B, i ∈ e ∧ j ∈ e) ∧
      ((S.powersetCard 3).filter (fun s : Finset ℝ² =>
        ¬ Collinear ℝ (s : Set ℝ²) ∧ ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
          line[ℝ, p, q] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card ≤ T.card

/-- Peel blocks supporting few external apices. Each deletion destroys at most
six triples per apex, and each pair of vertices belongs to at most one block.
In the surviving family both the block density and the least apex count are
bounded below. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧
    ∀ (X : Finset ℝ) (B T : Finset (Finset ℝ)), 0 < X.card →
    B ⊆ X.powersetCard 4 →
    (∀ e ∈ B, ∀ f ∈ B, e ≠ f → (e ∩ f).card ≤ 1) →
    T ⊆ X.powersetCard 3 →
    (∀ t ∈ T, (∀ e ∈ B, ¬ t ⊆ e) ∧
      ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ∃ e ∈ B, i ∈ e ∧ j ∈ e) →
    c * (X.card : ℝ) ^ 3 ≤ T.card →
    ∃ D ⊆ B, δ * (X.card : ℝ) ^ 2 ≤ D.card ∧ ∀ e ∈ D,
      δ * X.card ≤ ((X \ e).filter fun k =>
        ∃ i ∈ e, ∃ j ∈ e, i ≠ j ∧
          (∃ f ∈ D, i ∈ f ∧ k ∈ f) ∧ (∃ g ∈ D, j ∈ g ∧ k ∈ g)).card

/-- The remaining rigidity question uses only the abscissas and the block
system. Its determinant rows act on a free choice of ordinates. Seek five
indices whose affine dependence on the same two indices follows by row
operations from the block equations. -/
def H3 : Prop :=
  let row (a b k : ℝ) : (ℝ → ℝ) → ℝ := fun z =>
    (b - a) * (z k - z a) - (k - a) * (z b - z a)
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (X : Finset ℝ) (D : Finset (Finset ℝ)),
    N ≤ X.card → D ⊆ X.powersetCard 4 →
    (∀ e ∈ D, ∀ f ∈ D, e ≠ f → (e ∩ f).card ≤ 1) →
    δ * (X.card : ℝ) ^ 2 ≤ D.card →
    (∀ e ∈ D, δ * X.card ≤ ((X \ e).filter fun k =>
      ∃ i ∈ e, ∃ j ∈ e, i ≠ j ∧
        (∃ f ∈ D, i ∈ f ∧ k ∈ f) ∧ (∃ g ∈ D, j ∈ g ∧ k ∈ g)).card) →
    ∃ K ∈ X.powersetCard 5, ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ ∀ k ∈ K,
      row a b k ∈ Submodule.span ℝ
        {r | ∃ e ∈ D, ∃ i ∈ e, ∃ j ∈ e, ∃ l ∈ e, r = row i j l}

private lemma zero_at_of_mem_span (y : ℝ → ℝ) (R : Set ((ℝ → ℝ) → ℝ))
    (hz : ∀ r ∈ R, r y = 0) {r : (ℝ → ℝ) → ℝ}
    (hr : r ∈ Submodule.span ℝ R) : r y = 0 := by
  induction hr using Submodule.span_induction with
  | mem f hf => exact hz f hf
  | zero => rfl
  | add f g _ _ hf hg => simp [Pi.add_apply, hf, hg]
  | smul t f _ hf => simp [Pi.smul_apply, hf]

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R19.H2 := by
  intro chart peel rigidity c hc
  obtain ⟨δ, hδ, core⟩ := peel c hc
  obtain ⟨N, force⟩ := rigidity δ hδ
  refine ⟨max 1 N, ?_⟩
  intro S hS hfive
  obtain ⟨X, y, B, T, hX, cap, blocks, affine, linear, triples, covers, count⟩ :=
    chart S hfive
  by_contra! dense
  have size : max 1 N ≤ X.card := hX.symm ▸ hS
  have hT : c * (X.card : ℝ) ^ 3 ≤ T.card := by
    rw [hX]
    exact dense.trans (Nat.cast_le.mpr count)
  obtain ⟨D, hD, many, fans⟩ := core X B T ((le_max_left 1 N).trans size)
    blocks linear triples covers hT
  obtain ⟨K, hK, a, ha, b, hb, hab, rows⟩ :=
    force X D ((le_max_right 1 N).trans size) (hD.trans blocks)
      (fun e he f hf => linear e (hD he) f (hD hf)) many fans
  obtain ⟨hKX, hKsize⟩ := mem_powersetCard.mp hK
  let m := (y b - y a) / (b - a)
  have hden : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have onLine : K ⊆ X.filter (fun i => y i = m * i + (y a - m * a)) := by
    intro k hk
    refine mem_filter.mpr ⟨hKX hk, ?_⟩
    have eqn := zero_at_of_mem_span y _ (by
      rintro r ⟨e, he, i, hi, j, hj, l, hl, rfl⟩
      obtain ⟨s, d, line_eq⟩ := affine e (hD he)
      dsimp
      rw [line_eq i hi, line_eq j hj, line_eq l hl]
      ring) (rows k hk)
    change (b - a) * (y k - y a) - (k - a) * (y b - y a) = 0 at eqn
    dsimp [m]
    field_simp [hden]
    linarith only [eqn]
  have upper := (card_le_card onLine).trans (cap m (y a - m * a))
  omega

end OMA.R_Erdos101_erdos_101_R19_H2_R5
