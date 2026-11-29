import OMAStatements.S_mo_251629

/-!
# Proof of mo-251629

We construct an explicit positive 1-homogeneous function on the nonnegative
orthant in dimension four whose coordinate restrictions are convex, strictly
decreasing, and twice continuously differentiable on `[0, ∞)`, yet which fails
to be quasiconvex on the orthant.
-/

open OMA.S_mo_251629

noncomputable section

private def counterexample (x : Fin 4 → ℝ) : ℝ :=
  -2 * (x 0 + x 1 + x 2 + x 3) +
    ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 -
      3 * (x 0 * x 1 + x 2 * x 3)) / (x 0 + x 1 + x 2 + x 3)

private def slice (a b c t : ℝ) : ℝ :=
  -2 * (t + a + b + c) +
    (t ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 - 3 * (t * a + b * c)) / (t + a + b + c)

private lemma counterexample_homog (x : Fin 4 → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    counterexample (t • x) = t * counterexample x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [counterexample]
  · unfold counterexample
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hs : x 0 + x 1 + x 2 + x 3 = 0
    · have hts : t * x 0 + t * x 1 + t * x 2 + t * x 3 = 0 := by
        linear_combination t * hs
      rw [hs, hts]
      simp
    · have hts : t * x 0 + t * x 1 + t * x 2 + t * x 3 ≠ 0 := by
        intro h
        apply hs
        have h' : t * (x 0 + x 1 + x 2 + x 3) = 0 := by linear_combination h
        exact (mul_eq_zero.mp h').resolve_left ht_pos.ne'
      field_simp [hs, hts]

private lemma slice_props {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.Ici 0) (slice a b c) ∧
      StrictAntiOn (slice a b c) (Set.Ici 0) ∧
      ∀ t ∈ Set.Ici 0, ContDiffWithinAt ℝ 2 (slice a b c) (Set.Ici 0) t := by
  set S := a + b + c
  have hS : 0 ≤ S := by linarith
  rcases hS.eq_or_lt with hS0 | hS_pos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hc0 : c = 0 := by linarith
    have hEq : slice a b c = fun t => -t := by
      funext t
      unfold slice
      rw [ha0, hb0, hc0]
      by_cases ht : t = 0
      · subst ht; simp
      · field_simp [ht]; ring
    rw [hEq]
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨convex_Ici 0, fun x _ y _ u v _ _ _ => ?_⟩
      simp only [smul_eq_mul]
      linarith
    · intro x _ y _ hxy
      linarith
    · intro t _
      exact (contDiffAt_id.neg).contDiffWithinAt
  · set N := 5 * a ^ 2 + 2 * b ^ 2 + 2 * c ^ 2 + 5 * a * b + 5 * a * c - b * c
    have hN : 0 ≤ N := by
      have h1 : 0 ≤ (b - c) ^ 2 := sq_nonneg (b - c)
      have h2 : 0 ≤ a * b := mul_nonneg ha hb
      have h3 : 0 ≤ a * c := mul_nonneg ha hc
      have h4 : 0 ≤ b * c := mul_nonneg hb hc
      have h5 : 0 ≤ a ^ 2 := sq_nonneg a
      have h6 : 0 ≤ b ^ 2 := sq_nonneg b
      have h7 : 0 ≤ c ^ 2 := sq_nonneg c
      dsimp only [N]
      nlinarith
    have hform : ∀ t ∈ Set.Ici (0 : ℝ),
        slice a b c t = -t - (3 * S + 3 * a) + N / (t + S) := by
      intro t ht
      have hden : t + S ≠ 0 := by
        have : 0 ≤ t := ht
        linarith
      unfold slice
      have : t + a + b + c = t + S := by ring
      rw [this]
      field_simp [hden]
      dsimp only [S, N]
      ring
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨convex_Ici 0, fun x hx y hy u v hu hv huv => ?_⟩
      have hx' : 0 ≤ x := hx
      have hy' : 0 ≤ y := hy
      have hxy' : 0 ≤ u * x + v * y := by nlinarith
      have hxy : u * x + v * y ∈ Set.Ici (0 : ℝ) := hxy'
      simp only [smul_eq_mul]
      rw [hform _ hxy, hform _ hx, hform _ hy]
      have hxS : 0 < x + S := by linarith
      have hyS : 0 < y + S := by linarith
      have hxyS : 0 < u * x + v * y + S := by linarith
      have hinv : N / (u * x + v * y + S) ≤ u * (N / (x + S)) + v * (N / (y + S)) := by
        have hdiff :
            u * (N / (x + S)) + v * (N / (y + S)) - N / (u * x + v * y + S) =
              N * u * v * (x - y) ^ 2 / ((x + S) * (y + S) * (u * x + v * y + S)) := by
          have h1 : x + S ≠ 0 := hxS.ne'
          have h2 : y + S ≠ 0 := hyS.ne'
          have h3 : u * x + v * y + S ≠ 0 := hxyS.ne'
          field_simp [h1, h2, h3]
          have hv1 : v = 1 - u := by linarith
          rw [hv1]
          ring
        have hnum : 0 ≤ N * u * v * (x - y) ^ 2 := by
          positivity
        have hden : 0 < (x + S) * (y + S) * (u * x + v * y + S) := by
          positivity
        have hge : 0 ≤ N * u * v * (x - y) ^ 2 / ((x + S) * (y + S) * (u * x + v * y + S)) :=
          div_nonneg hnum hden.le
        linarith
      have hlin : -(u * x + v * y) - (3 * S + 3 * a) =
          u * (-x - (3 * S + 3 * a)) + v * (-y - (3 * S + 3 * a)) := by
        have hv1 : v = 1 - u := by linarith
        rw [hv1]
        ring
      linarith
    · intro x hx y hy hxy
      rw [hform _ hx, hform _ hy]
      have hx' : 0 ≤ x := hx
      have hxS : 0 < x + S := by linarith
      have hyS : x + S ≤ y + S := by linarith
      have hdiv : N / (y + S) ≤ N / (x + S) :=
        div_le_div_of_nonneg_left hN hxS hyS
      linarith
    · intro t ht
      have hden : t + S ≠ 0 := by
        have : 0 ≤ t := ht
        linarith
      have hcd : ContDiffAt ℝ 2 (fun s => -s - (3 * S + 3 * a) + N / (s + S)) t := by
        refine ((contDiffAt_id.neg.sub contDiffAt_const).add ?_)
        exact contDiffAt_const.div (contDiffAt_id.add contDiffAt_const) hden
      exact hcd.contDiffWithinAt.congr (fun s hs => hform s hs) (hform t ht)

theorem OMA.solution : type_of% @OMA.S_mo_251629.main := by
  refine ⟨counterexample, ?_, ?_, ?_⟩
  · intro x _ t ht
    exact counterexample_homog x t ht
  · intro x hx i
    fin_cases i <;> dsimp only
    · have hEq : (fun t => counterexample (Function.update x 0 t)) =
          slice (x 1) (x 2) (x 3) := by
        funext t
        simp [counterexample, slice]
      erw [hEq]
      exact slice_props (hx 1) (hx 2) (hx 3)
    · have hEq : (fun t => counterexample (Function.update x 1 t)) =
          slice (x 0) (x 2) (x 3) := by
        funext t
        simp only [counterexample, slice, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
          Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
          Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1)]
        ring
      erw [hEq]
      exact slice_props (hx 0) (hx 2) (hx 3)
    · have hEq : (fun t => counterexample (Function.update x 2 t)) =
          slice (x 3) (x 0) (x 1) := by
        funext t
        simp only [counterexample, slice, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
          Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)]
        ring
      erw [hEq]
      exact slice_props (hx 3) (hx 0) (hx 1)
    · have hEq : (fun t => counterexample (Function.update x 3 t)) =
          slice (x 2) (x 0) (x 1) := by
        funext t
        simp only [counterexample, slice, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
          Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
          Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)]
        ring
      erw [hEq]
      exact slice_props (hx 2) (hx 0) (hx 1)
  · intro hq
    let u : Fin 4 → ℝ := fun i => if i.val < 2 then 1 else 0
    let v : Fin 4 → ℝ := fun i => if i.val < 2 then 0 else 1
    have hu_mem : u ∈ orthant := by
      intro i; fin_cases i <;> norm_num [u]
    have hv_mem : v ∈ orthant := by
      intro i; fin_cases i <;> norm_num [v]
    have hfu : counterexample u = -9 / 2 := by
      norm_num [counterexample, u]
    have hfv : counterexample v = -9 / 2 := by
      norm_num [counterexample, v]
    have hconv := hq (-9 / 2)
    have hmid := hconv ⟨hu_mem, by linarith⟩ ⟨hv_mem, by linarith⟩
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hfmid : counterexample ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) = -17 / 4 := by
      norm_num [counterexample, u, v]
    have hle : counterexample ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) ≤ -9 / 2 := hmid.2
    linarith

end
