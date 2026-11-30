import OMAStatements.S_arxiv_2512_24689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24689.main := by
  intro F K _ _ _ _ _ f hf k
  classical
  have hsurj : Function.Surjective f := by
    obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra h
      push_neg at h
      exact hf (LinearMap.ext h)
    intro c
    refine ⟨(c / f x) • x, ?_⟩
    rw [LinearMap.map_smul, smul_eq_mul, div_mul_cancel₀ _ hx]
  obtain ⟨x0, hx0⟩ := hsurj k
  have e : {x : K | f x = k} ≃ LinearMap.ker f :=
    { toFun := fun x => ⟨x.1 - x0, by
        rw [LinearMap.mem_ker, map_sub, hx0]
        have := x.2
        simp only [Set.mem_setOf_eq] at this
        rw [this, sub_self]⟩
      invFun := fun y => ⟨y.1 + x0, by
        have := y.2
        rw [LinearMap.mem_ker] at this
        simp only [Set.mem_setOf_eq, map_add, this, hx0, zero_add]⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F)]
  congr 1
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at h1
  omega
