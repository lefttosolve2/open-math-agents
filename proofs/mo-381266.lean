import OMAStatements.S_mo_381266

open Finset OMA.S_mo_381266

namespace OMA.X_mo_381266

private theorem population_min (a : ℝ) : IsLeast (population a) (a^2/2) := by
  let f (x : ℝ) := x^2/2
  have hf : StrongConvexOn Set.univ 1 f := by
    rw [strongConvexOn_iff_convex]
    have he : (fun x : ℝ => f x - 1 / 2 * ‖x‖ ^ 2) = fun _ => (0 : ℝ) := by
      funext x
      rw [Real.norm_eq_abs, sq_abs]
      dsimp [f]
      ring
    rw [he]
    exact convexOn_const _ convex_univ
  refine ⟨⟨f, f, hf, hf, fun x y => by dsimp [f]; nlinarith [sq_nonneg (x-y)], ?_⟩, ?_⟩
  · dsimp [f]
    ring
  · intro v hv
    obtain ⟨g,h,_,_,hle,rfl⟩ := hv
    have h0 := hle 0 0
    have ha := hle a a
    nlinarith

private theorem empirical_min {n : ℕ} (hn : 0 < n) (a : ℝ) :
    IsLeast (empirical (fun _ : Fin n => a) (fun _ => a)) (a^2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨⟨fun _ => a^2, fun _ => 0, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j
    simp [pow_two]
  · intro i j
    simp
  · intro i j
    simp
  · simp [nsmul_eq_mul, hn'.ne', mul_comm]
  · intro v hv
    obtain ⟨f,g,_,_,hle,_,_,rfl⟩ := hv
    apply (le_div_iff₀ hn').2
    have hs : (∑ i : Fin n, a^2) ≤ ∑ i, (f i + g i) :=
      sum_le_sum fun i _ => by simpa [pow_two] using hle i i
    simpa [sum_add_distrib, nsmul_eq_mul, mul_comm] using hs

end OMA.X_mo_381266

open OMA.X_mo_381266

theorem OMA.solution : type_of% @OMA.S_mo_381266.main := by
  intro n hn B
  let a := 2 * (|B| + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hgap : B < a^2/2 := by
    dsimp [a]
    nlinarith [le_abs_self B, abs_nonneg B, sq_nonneg |B|]
  refine ⟨a, ha, a^2/2, 0, a^2, population_min a, ?_, empirical_min hn a, ?_, ?_⟩
  · simpa using empirical_min hn 0
  · simpa using hgap
  · linarith
