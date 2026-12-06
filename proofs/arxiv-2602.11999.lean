import OMAStatements.S_arxiv_2602_11999
import Mathlib

/-!
# Linear monotonicity of pairwise zero-sum games (arXiv:2602.11999)

Proves via Fubini's theorem (`MeasureTheory.integral_prod_symm` and `MeasureTheory.integral_prod`)
and kernel antisymmetry `k i j z = -k j i z.swap` that each `differencePairing` term flips sign
under swapping `i ↔ j`, forcing the double sum to equal its own negation and hence `0`.
-/

open MeasureTheory
open scoped BigOperators

private lemma integral_swap_neg {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    (f : A × B → ℝ) (g : B × A → ℝ)
    (hfg : ∀ x y, f (x, y) = -g (y, x))
    (hf : Integrable f (μ.prod ν)) (hg : Integrable g (ν.prod μ)) :
    ∫ z, f z ∂μ.prod ν = - ∫ w, g w ∂ν.prod μ := by
  rw [integral_prod_symm f hf, integral_prod g hg]
  simp_rw [hfg, integral_neg]

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_11999.main := by
  intro I _ X _ μ μ' _ _ k hk hint
  let d : I → I → ℝ := fun i j =>
    OMA.S_arxiv_2602_11999.differencePairing (μ i) (μ' i) (μ j) (μ' j) (k i j)
  have hd : ∀ i j, d i j = -d j i := by
    intro i j
    dsimp [d, OMA.S_arxiv_2602_11999.differencePairing]
    obtain ⟨h11, h12, h21, h22⟩ := hint i j
    obtain ⟨g11, g12, g21, g22⟩ := hint j i
    have hswap : ∀ (x : X i) (y : X j), k i j (x, y) = -k j i (y, x) := fun x y => hk i j (x, y)
    have e11 := integral_swap_neg (μ i) (μ j) (k i j) (k j i) hswap h11 g11
    have e12 := integral_swap_neg (μ i) (μ' j) (k i j) (k j i) hswap h12 g21
    have e21 := integral_swap_neg (μ' i) (μ j) (k i j) (k j i) hswap h21 g12
    have e22 := integral_swap_neg (μ' i) (μ' j) (k i j) (k j i) hswap h22 g22
    linarith
  have hsum : ∑ i : I, ∑ j : I, d i j = - ∑ i : I, ∑ j : I, d i j := by
    calc ∑ i : I, ∑ j : I, d i j
        = ∑ j : I, ∑ i : I, d i j := Finset.sum_comm
      _ = ∑ j : I, ∑ i : I, -d j i :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hd i j
      _ = - ∑ j : I, ∑ i : I, d j i := by simp only [Finset.sum_neg_distrib]
  linarith
