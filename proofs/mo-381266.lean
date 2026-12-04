import OMAStatements.S_mo_381266
import Mathlib

open scoped BigOperators

lemma square_strong : StrongConvexOn Set.univ 1 (fun x : ℝ => x^2 / 2) := by
  constructor
  · exact convex_univ
  · intro x hx y hy α β hα hβ hab
    simp only [smul_eq_mul, one_div, Real.norm_eq_abs, sq_abs]
    rw [show β = 1 - α by linarith]
    apply le_of_eq
    ring

theorem OMA.solution : type_of% @OMA.S_mo_381266.main := by
  intro n hn B
  let i0 : Fin n := ⟨0, hn⟩
  let a : ℝ := 2 * (|B| + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hpop : IsLeast (OMA.S_mo_381266.population a) (a^2 / 2) := by
    refine ⟨?_, ?_⟩
    · refine ⟨fun x => x^2 / 2, fun x => x^2 / 2, square_strong, square_strong, ?_, ?_⟩
      · intro x y; nlinarith [sq_nonneg (x-y)]
      · ring
    · intro s hs
      rcases hs with ⟨f, g, hf, hg, hfg, rfl⟩
      have h0 := hfg 0 0
      have ha' := hfg a a
      nlinarith
  have hemp0 : IsLeast (OMA.S_mo_381266.empirical (fun _ : Fin n => 0) (fun _ => 0)) 0 := by
    refine ⟨?_, ?_⟩
    · refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩ <;> simp
    · intro s hs
      rcases hs with ⟨f,g,df,dg,hfg,hf,hg,hs⟩
      have h := hfg i0 i0
      have hfconst : ∀ i : Fin n, f i = f i0 := by
        intro i
        apply le_antisymm <;> nlinarith [hf i i0, hf i0 i]
      have hgconst : ∀ i : Fin n, g i = g i0 := by
        intro i
        apply le_antisymm <;> nlinarith [hg i i0, hg i0 i]
      rw [hs]
      simp_rw [hfconst, hgconst]
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      field_simp
      nlinarith
  have hempa : IsLeast (OMA.S_mo_381266.empirical (fun _ : Fin n => a) (fun _ => a)) (a^2) := by
    refine ⟨?_, ?_⟩
    · refine ⟨fun _ => a^2/2, fun _ => a^2/2, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩
      · intro i j; nlinarith
      · intro i j; simp
      · intro i j; simp
      · simp
        field_simp
        norm_num
    · intro s hs
      rcases hs with ⟨f,g,df,dg,hfg,hf,hg,hs⟩
      have h := hfg i0 i0
      have hfconst : ∀ i : Fin n, f i = f i0 := by
        intro i
        apply le_antisymm <;> nlinarith [hf i i0, hf i0 i]
      have hgconst : ∀ i : Fin n, g i = g i0 := by
        intro i
        apply le_antisymm <;> nlinarith [hg i i0, hg i0 i]
      rw [hs]
      simp_rw [hfconst, hgconst]
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      field_simp
      simp [i0, a, hgconst, hfconst, hs] at *; field_simp
      linarith
  refine ⟨a, ha, a^2/2, 0, a^2, hpop, hemp0, hempa, ?_, ?_⟩
  · dsimp [a]
    have habs : 0 ≤ |B| := abs_nonneg B
    have hB : B ≤ |B| := le_abs_self B
    nlinarith
  · dsimp [a]
    have habs : 0 ≤ |B| := abs_nonneg B
    have hB : B ≤ |B| := le_abs_self B
    nlinarith
