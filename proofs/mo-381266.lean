import OMAStatements.S_mo_381266

/-! Proof of the two-point empirical-gap example for Yannik's MO381266.
Formalization by AndrewG179. -/
namespace MO381266
open OMA.S_mo_381266 hiding main

private theorem quad : StrongConvexOn Set.univ 1 (fun x : ℝ => x^2/2) := by
  apply strongConvexOn_iff_convex.mpr
  have h : (fun x : ℝ => x ^ 2 / 2 - 1 / (2 : ℝ) * ‖x‖ ^ 2) = fun _ => 0 := by
    funext x
    rw [Real.norm_eq_abs, sq_abs]
    ring
  rw [h]
  exact convexOn_const 0 (convex_univ : Convex ℝ (Set.univ : Set ℝ))

private theorem populationMin (a : ℝ) : IsLeast (population a) (a^2/2) := by
  constructor
  · refine ⟨fun x => x^2/2, fun x => x^2/2, quad, quad, ?_, ?_⟩
    · intro x y; nlinarith [sq_nonneg (x-y)]
    · ring
  · rintro v ⟨f,g,_,_,h,rfl⟩
    nlinarith [h 0 0, h a a]

private theorem sampleMin (n : ℕ) (hn : 0 < n) (z : ℝ) :
    IsLeast (empirical (fun _ : Fin n => z) (fun _ => z)) (z*z) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · refine ⟨fun _ => z*z, fun _ => 0, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩
    · intro i j; simp
    · intro i j; simp
    · intro i j; simp
    · simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt hn']
  · rintro v ⟨f,g,df,dg,h,_,_,rfl⟩
    apply (le_div_iff₀ hn').mpr
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => h i i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib] at hs
    linarith

end MO381266

open MO381266

theorem OMA.solution : type_of% @OMA.S_mo_381266.main := by
  intro n hn B
  let a := |B| + 2
  have hp : 0 < a := by dsimp [a]; positivity
  have hB : B < a^2/2 := by
    dsimp [a]; nlinarith [le_abs_self B, abs_nonneg B, sq_nonneg |B|]
  refine ⟨a, hp, a^2/2, 0, a*a, populationMin a, ?_, sampleMin n hn a, ?_, ?_⟩
  · simpa using sampleMin n hn 0
  · simpa using hB
  · linarith [show a*a-a^2/2 = a^2/2 by ring]
