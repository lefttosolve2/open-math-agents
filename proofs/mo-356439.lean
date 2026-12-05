import OMAStatements.S_mo_356439
import Mathlib

/-!
Surjectivity: lift each patch component of `b` through the surjective `cut i`, extend, and sum.
Kernel: `⊇` is the hypothesis. For `⊆`, write `a = ∑ ext i (res i a)`; `res i a` lies in the
kernel of `cut i`, a left ideal spanned by the `res i (ψ m)`, and by span induction
`ext i (r * y)` lies in `map ψ (ker j)` for every `r` and every `y` in that span (via `ext_mul`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_356439.main := by
  intro M N L P _ _ _ _ j ψ q D hjq hcut hg
  refine ⟨?_, ?_⟩
  · intro b
    choose u hu using fun i => hcut i (D.resZ i b)
    refine ⟨∑ i, D.ext i (u i), ?_⟩
    rw [map_sum]
    conv_rhs => rw [← D.sum_extZ b]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [D.ext_square, hu i]
  · apply le_antisymm
    · intro a ha
      rw [RingHom.mem_ker] at ha
      rw [← D.sum_ext a]
      refine Ideal.sum_mem _ (fun i _ => ?_)
      obtain ⟨g, hgj, hker⟩ := hg i
      have hmem : D.res i a ∈ RingHom.ker (D.cut i) := by
        rw [RingHom.mem_ker, D.square, ha, map_zero]
      rw [hker] at hmem
      have key : ∀ y (hy : y ∈ Ideal.span ((D.res i ∘ ψ) '' (g : Set M))),
          ∀ r, D.ext i (r * y) ∈ Ideal.map ψ (RingHom.ker j) := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem x hx =>
          intro r
          obtain ⟨m, hm, rfl⟩ := hx
          rw [Function.comp_apply, D.ext_mul]
          exact Ideal.mul_mem_left _ _
            (Ideal.mem_map_of_mem ψ ((RingHom.mem_ker).2 (hgj m hm)))
        | zero =>
          intro r
          rw [mul_zero, map_zero]
          exact Ideal.zero_mem _
        | add x y _ _ hx hy =>
          intro r
          rw [mul_add, map_add]
          exact Ideal.add_mem _ (hx r) (hy r)
        | smul c x _ hx =>
          intro r
          rw [smul_eq_mul, ← mul_assoc]
          exact hx (r * c)
      have := key _ hmem 1
      rwa [one_mul] at this
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [RingHom.mem_ker] at ha
      rw [Ideal.mem_comap, RingHom.mem_ker]
      exact hjq a ha
