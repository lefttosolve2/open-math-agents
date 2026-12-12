import OMAStatements.S_arxiv_2611_29587

/-!
# arxiv-2611.29587, Lemma 1: uniqueness from finite power sums

(1) With `v j = c j * d j`, the hypotheses say `∑ⱼ v j * d j ^ i = 0` for `i = 0, …, r - 1`. The
nodes are distinct, so the Vandermonde matrix is invertible and `v = 0`; as `d j > 0`, `c = 0`.
(2) Both measures are supported on the finite set `S = supp μ ∪ supp ν`. Enumerating `S`, equal
moments give `∑ⱼ (μ - ν)(xⱼ) xⱼ ^ i = 0` for every `i`, and Vandermonde again gives `μ = ν` on `S`.
Off `S` both vanish.
-/

-- Problem: arXiv 2611.29587, Lemma 1 (uniqueness from finite power sums)
-- Credit: @SulkBash

open OMA.S_arxiv_2611_29587

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_29587.main := by
  constructor
  · intro r d c hd hpos hsum i
    have hv := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := fun j => c j * d j) hd
      (fun i => by
        have := hsum ((i : ℕ) + 1) (by omega)
        rw [← this]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring)
    have := congrFun hv i
    simp only [Pi.zero_apply, mul_eq_zero] at this
    rcases this with h | h
    · exact h
    · exact absurd h (hpos i).ne'
  · intro μ ν h
    classical
    set S := μ.support ∪ ν.support with hS
    let e := S.equivFin
    let f : Fin S.card → ℝ := fun j => ((e.symm j : S) : ℝ)
    have hf : Function.Injective f := fun a b hab => e.symm.injective (Subtype.ext hab)
    have hmom : ∀ κ : ℝ →₀ ℝ, κ.support ⊆ S → ∀ p : ℕ,
        moment κ p = ∑ j : Fin S.card, κ (f j) * f j ^ p := by
      intro κ hκ p
      unfold moment
      rw [Finsupp.sum_of_support_subset κ hκ _ (by simp), ← Finset.sum_coe_sort S]
      exact (Equiv.sum_comp e.symm (fun x : S => κ x * (x : ℝ) ^ p)).symm
    have hw : (fun j => μ (f j) - ν (f j)) = 0 := by
      apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
      intro i
      have h1 := hmom μ Finset.subset_union_left i
      have h2 := hmom ν Finset.subset_union_right i
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← h1, ← h2, h (i : ℕ), sub_self]
    ext x
    by_cases hx : x ∈ S
    · have := congrFun hw (e ⟨x, hx⟩)
      simp only [f, Equiv.symm_apply_apply, Pi.zero_apply] at this
      linarith
    · have hμ : x ∉ μ.support := fun h' => hx (Finset.mem_union_left _ h')
      have hν : x ∉ ν.support := fun h' => hx (Finset.mem_union_right _ h')
      rw [Finsupp.notMem_support_iff.mp hμ, Finsupp.notMem_support_iff.mp hν]
