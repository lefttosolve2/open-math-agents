import OMAStatements.S_arxiv_1805_09873
import Mathlib

/-!
Both feasible sets are nonempty (they contain 0), closed (intersections of closed half-spaces and a
hyperplane) and convex (the constraints are linear). For a nonempty closed convex set in a Hilbert
space the projection exists (`exists_norm_eq_iInf_of_complete_convex`); any minimiser satisfies the
variational inequality (`norm_eq_iInf_iff_real_inner_le_zero`), and adding the inequalities for two
minimisers gives that their distance squared is at most 0.
-/

open OMA.S_arxiv_1805_09873 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1805_09873.main := by
  have key : ∀ (m : ℕ) (K : Set (Sample m)) (y : Sample m),
      K.Nonempty → IsClosed K → Convex ℝ K → ∃! r, bestFit y K r := by
    intro m K y hne hcl hcv
    have bdd : ∀ u : Sample m, BddBelow (Set.range fun w : K => ‖u - (w : Sample m)‖) :=
      fun u => ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
    have char : ∀ r, bestFit y K r → ∀ w ∈ K, inner ℝ (y - r) (w - r) ≤ 0 := by
      rintro r ⟨hrK, hr⟩
      have : Nonempty K := ⟨⟨r, hrK⟩⟩
      refine (norm_eq_iInf_iff_real_inner_le_zero hcv hrK).1
        (le_antisymm (le_ciInf fun w => ?_) (ciInf_le (bdd y) ⟨r, hrK⟩))
      have h := hr w w.2
      nlinarith [norm_nonneg (y - r), norm_nonneg (y - (w : Sample m))]
    obtain ⟨v, hvK, hv⟩ := exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hcv y
    have hfit : bestFit y K v := by
      refine ⟨hvK, fun s hs => ?_⟩
      have h1 : ‖y - v‖ ≤ ‖y - s‖ := by
        rw [hv]
        exact ciInf_le (bdd y) ⟨s, hs⟩
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith
    refine ⟨v, hfit, fun r hr => ?_⟩
    have i1 := char r hr v hvK
    have i2 := char v hfit r hr.1
    have h3 : inner ℝ (y - r) (v - r) + inner ℝ (y - v) (r - v) = ‖v - r‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, show r - v = -(v - r) by abel, inner_neg_right,
        ← sub_eq_add_neg, ← inner_sub_left, show y - r - (y - v) = v - r by abel]
    have h4 : ‖v - r‖ = 0 := by nlinarith [norm_nonneg (v - r)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp h4)).symm
  have h0 : ∀ (n : ℕ) (x : Fin n → ℝ), (0 : Sample n) ∈ concaveValues x := by
    intro n x i j k _ _
    simp
  have conv1 : ∀ (n : ℕ) (x : Fin n → ℝ), Convex ℝ (concaveValues x) := by
    intro n x r hr s hs a b ha hb _ i j k hij hjk
    have h1 := hr i j k hij hjk
    have h2 := hs i j k hij hjk
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg ha (sub_nonneg.2 h1), mul_nonneg hb (sub_nonneg.2 h2)]
  have closed1 : ∀ (n : ℕ) (x : Fin n → ℝ), IsClosed (concaveValues x) := by
    intro n x
    simp only [concaveValues, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
  refine ⟨fun n x _ y => key _ _ y ⟨0, h0 _ x⟩ (closed1 _ x) (conv1 _ x), fun n x _ y k₀ => ?_⟩
  have hconv : Convex ℝ {r : Sample (n + 1) | r k₀ = 0} := by
    intro r hr s hs a b _ _ _
    have hr' : r k₀ = 0 := hr
    have hs' : s k₀ = 0 := hs
    show (a • r + b • s) k₀ = 0
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, hr', hs']
    simp
  exact key _ _ y ⟨0, h0 _ x, by simp⟩
    ((closed1 _ x).inter (isClosed_eq (by fun_prop) continuous_const)) ((conv1 _ x).inter hconv)
