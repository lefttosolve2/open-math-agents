import OMAStatements.S_wp_rota_s_basis_conjecture

-- Reduction wp-rota-s-basis-conjecture.R1 of Rota's basis conjecture
-- Credit: @zxcipo753

/-!
# Finite canonicalization, low-rank, and single-defect repair split for Rota's basis conjecture

Pulls back an arbitrary-universe matroid of rank `n` with `n` pairwise disjoint bases onto the
canonical finite ground set `Fin n × Fin n` via `Matroid.comap` (where the `n` rows are bases),
and splits the resulting canonical problem into three universe-monomorphic hypotheses:

* `H1`: small ranks `n ≤ 3` on `Fin n × Fin n`.
* `H2`: existence of a single-defect row arrangement for `4 ≤ n` (all columns except at most
  one are bases).
* `H3`: single-defect repair for `4 ≤ n` (any canonical family admitting a row arrangement with
  at most one non-base column admits one in which every column is a basis).
-/

namespace OMA.R_wp_rota_s_basis_conjecture_R1

private lemma exists_equiv_fin_of_isBase {α : Type*} {M : Matroid α} {n : ℕ}
    (hr : M.eRank = n) {B : Set α} (hB : M.IsBase B) : Nonempty (Fin n ≃ B) := by
  have henc : B.encard = n := hB.encard_eq_eRank.trans hr
  have hfin : B.Finite := Set.finite_of_encard_eq_coe henc
  have : Fintype B := hfin.fintype
  have hcard : Fintype.card B = n := by
    have := Set.encard_eq_coe_toFinset_card B
    rw [Set.toFinset_card] at this
    exact ENat.natCast_inj.mp (this.symm.trans henc)
  exact ⟨(Fintype.equivFinOfCardEq hcard).symm⟩

/-- Rota's basis conjecture for canonical matroids on `Fin n × Fin n` of rank `n ≤ 3`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin n × Fin n)), n ≤ 3 → M.eRank = n →
    (∀ i : Fin n, M.IsBase {p : Fin n × Fin n | p.1 = i}) →
    ∃ A : Fin n → Fin n → Fin n × Fin n,
      (∀ i, Set.range (A i) = {p : Fin n × Fin n | p.1 = i}) ∧
      ∀ j, M.IsBase (Set.range fun i => A i j)

/-- Existence of a row arrangement with at most one non-base column for `4 ≤ n`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin n × Fin n)), 4 ≤ n → M.eRank = n →
    (∀ i : Fin n, M.IsBase {p : Fin n × Fin n | p.1 = i}) →
    ∃ (A : Fin n → Fin n → Fin n × Fin n) (j₀ : Fin n),
      (∀ i, Set.range (A i) = {p : Fin n × Fin n | p.1 = i}) ∧
      ∀ j : Fin n, j ≠ j₀ → M.IsBase (Set.range fun i => A i j)

/-- Single-defect repair for `4 ≤ n`: upgrading a row arrangement with at most one non-base
column to a full basis-column arrangement on `Fin n × Fin n`. -/
def H3 : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin n × Fin n)), 4 ≤ n → M.eRank = n →
    (∀ i : Fin n, M.IsBase {p : Fin n × Fin n | p.1 = i}) →
    ∀ (A : Fin n → Fin n → Fin n × Fin n) (j₀ : Fin n),
      (∀ i, Set.range (A i) = {p : Fin n × Fin n | p.1 = i}) →
      (∀ j : Fin n, j ≠ j₀ → M.IsBase (Set.range fun i => A i j)) →
      ∃ A' : Fin n → Fin n → Fin n × Fin n,
        (∀ i, Set.range (A' i) = {p : Fin n × Fin n | p.1 = i}) ∧
        ∀ j, M.IsBase (Set.range fun i => A' i j)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_rota_s_basis_conjecture.main := by
  intro h1 h2 h3 α M n hr B hB hdisj
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun j => j.elim0⟩
  let e : ∀ i : Fin n, Fin n ≃ B i := fun i =>
    Classical.choice (exists_equiv_fin_of_isBase hr (hB i))
  let f : Fin n × Fin n → α := fun p => (e p.1 p.2).1
  have hf : Function.Injective f := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    have hm₁ : f (i₁, j₁) ∈ B i₁ := (e i₁ j₁).2
    have hm₂ : f (i₂, j₂) ∈ B i₂ := (e i₂ j₂).2
    have hi : i₁ = i₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) hm₁ (heq ▸ hm₂)
    subst hi
    have hj : e i₁ j₁ = e i₁ j₂ := Subtype.ext heq
    exact Prod.ext rfl ((e i₁).injective hj)
  have hrow_img : ∀ i : Fin n, f '' {p : Fin n × Fin n | p.1 = i} = B i := by
    intro i
    ext x
    constructor
    · rintro ⟨⟨i', j⟩, hi', rfl⟩
      dsimp at hi'
      subst hi'
      exact (e i' j).2
    · intro hx
      refine ⟨(i, (e i).symm ⟨x, hx⟩), rfl, ?_⟩
      change (e i ((e i).symm ⟨x, hx⟩)).1 = x
      simp
  let i0 : Fin n := ⟨0, hpos⟩
  let M' : Matroid (Fin n × Fin n) := M.comap f
  have hrow_base : ∀ i : Fin n, M'.IsBase {p : Fin n × Fin n | p.1 = i} := by
    intro i
    have hBi : M.IsBase (f '' {p : Fin n × Fin n | p.1 = i}) := by
      rw [hrow_img i]
      exact hB i
    rw [Matroid.isBase_iff_maximal_indep]
    refine ⟨by rw [Matroid.comap_indep_iff]; exact ⟨hBi.indep, hf.injOn⟩, ?_⟩
    intro T hT hsub
    rw [Matroid.comap_indep_iff] at hT
    exact (hf.image_injective (hBi.eq_of_subset_indep hT.1 (Set.image_mono hsub))).symm.le
  have hr' : M'.eRank = n := by
    rw [← (hrow_base i0).encard_eq_eRank, ← hf.encard_image, hrow_img i0, (hB i0).encard_eq_eRank, hr]
  have hcol_pull : ∀ S : Set (Fin n × Fin n), M'.IsBase S → M.IsBase (f '' S) := by
    intro S hS
    have hind : M.Indep (f '' S) := ((Matroid.comap_indep_iff.mp hS.indep).1)
    have hcard : (f '' S).encard = n := by
      rw [hf.encard_image, hS.encard_eq_eRank, hr']
    obtain ⟨C, hC, hSC⟩ := hind.exists_isBase_superset
    have hCcard : C.encard = n := hC.encard_eq_eRank.trans hr
    have hCfin : C.Finite := Set.finite_of_encard_eq_coe hCcard
    have heq : f '' S = C :=
      (hCfin.subset hSC).eq_of_subset_of_encard_le hSC (by rw [hcard, hCcard])
    exact heq ▸ hC
  have hsol : ∃ A : Fin n → Fin n → Fin n × Fin n,
      (∀ i, Set.range (A i) = {p : Fin n × Fin n | p.1 = i}) ∧
      ∀ j, M'.IsBase (Set.range fun i => A i j) := by
    by_cases hn : n ≤ 3
    · exact h1 n M' hn hr' hrow_base
    · have h4 : 4 ≤ n := by omega
      obtain ⟨A, j₀, hrows, hcols⟩ := h2 n M' h4 hr' hrow_base
      exact h3 n M' h4 hr' hrow_base A j₀ hrows hcols
  obtain ⟨A, hrows, hcols⟩ := hsol
  refine ⟨fun i j => f (A i j), ?_, ?_⟩
  · intro i
    change Set.range (f ∘ A i) = B i
    rw [Set.range_comp, hrows i, hrow_img i]
  · intro j
    change M.IsBase (Set.range (f ∘ fun i => A i j))
    rw [Set.range_comp]
    exact hcol_pull _ (hcols j)

end OMA.R_wp_rota_s_basis_conjecture_R1
