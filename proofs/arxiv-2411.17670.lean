import OMAStatements.S_arxiv_2411_17670
import Mathlib

open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_arxiv_2411_17670.main := by
  intro I f g hI ⟨hf, hfn⟩ ⟨hg, hgn⟩
  refine ⟨hf.mul hg, fun n x hx => ?_⟩
  by_cases hint : (interior I).Nonempty
  · have hU : UniqueDiffOn ℝ I := uniqueDiffOn_convex hI.convex hint
    have hfx : ContDiffWithinAt ℝ n f I x := (hf x hx).of_le (by exact_mod_cast le_top)
    have hgx : ContDiffWithinAt ℝ n g I x := (hg x hx).of_le (by exact_mod_cast le_top)
    have hfg : (fun x => f x * g x) = f * g := rfl
    rw [hfg, iteratedDerivWithin_mul hx hU hfx hgx, Finset.mul_sum]
    apply Finset.sum_nonneg
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have e : (-1 : ℝ) ^ n = (-1) ^ i * (-1) ^ (n - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hi']
    rw [e]
    have h1 := hfn i x hx
    have h2 := hgn (n - i) x hx
    have h3 : (0 : ℝ) ≤ n.choose i := Nat.cast_nonneg _
    calc (0 : ℝ) ≤ (n.choose i : ℝ) * (((-1) ^ i * iteratedDerivWithin i f I x) *
          ((-1) ^ (n - i) * iteratedDerivWithin (n - i) g I x)) :=
          mul_nonneg h3 (mul_nonneg h1 h2)
      _ = _ := by ring
  · have hsub : I = {x} := by
      ext y
      constructor
      · intro hy
        by_contra hne
        apply hint
        rcases lt_or_gt_of_ne hne with h | h
        · refine ⟨(y + x) / 2, interior_mono (hI.out hy hx) ?_⟩
          rw [interior_Icc]; constructor <;> linarith
        · refine ⟨(x + y) / 2, interior_mono (hI.out hx hy) ?_⟩
          rw [interior_Icc]; constructor <;> linarith
      · rintro rfl; exact hx
    cases n with
    | zero =>
      have h1 := hfn 0 x hx
      have h2 := hgn 0 x hx
      simp only [pow_zero, one_mul, iteratedDerivWithin_zero] at h1 h2 ⊢
      exact mul_nonneg h1 h2
    | succ n =>
      rw [iteratedDerivWithin_succ, hsub, derivWithin_zero_of_not_accPt (fun hacc => by
        obtain ⟨y, hy1, hy2⟩ := (accPt_iff_frequently.mp hacc).exists
        exact hy1 (Set.mem_singleton_iff.mp hy2))]
      simp
