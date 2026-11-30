import FormalConjectures.ErdosProblems.«494»

open Finset

theorem OMA.solution : type_of% @Erdos494.erdos_494.variants.product := by
  classical
  have h := Complex.isPrimitiveRoot_exp 3 (by decide)
  set ω := Complex.exp _
  have h3 := h.pow_eq_one
  have h0 : ω ≠ 0 := by rintro h; simp [h] at h3
  let A : Finset ℂ := {1, 2, 3, 4}
  refine ⟨A, A.map (Equiv.mulLeft₀ ω h0).toEmbedding, by simp [A], by simp, by simp [A], by simp [A, h0, h0.symm], ?_, fun e => ?_⟩
  · simp only [Erdos494.prodMultiset, powersetCard_map, map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun s hs => ?_
    simp at hs ⊢
    rw [prod_mul_distrib, prod_const, hs.2, h3, one_mul]
  · have : ω ∈ A := e ▸ mem_map.2 ⟨1, by simp [A], by simp⟩
    simp [A] at this
    rcases this with h1 | h1 | h1 | h1 <;> norm_num [h1] at h3
    exact h.ne_one (by decide) h1
