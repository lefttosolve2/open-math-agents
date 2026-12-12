import OMAStatements.S_mo_357708

/-!
# Counterexample to uniqueness up to a single scalar on a product of simple Euclidean Jordan algebras (MO 357708)

Proves a counterexample: taking `A = B = ℝ` (both simple
Euclidean Jordan algebras with standard associative inner product `b₀ x y = x * y`), the
scaled product inner product `b ((x₁, x₂), (y₁, y₂)) = x₁ * y₁ + 2 * (x₂ * y₂)` is also an
associative inner product on `ℝ × ℝ`, yet cannot equal `c * (b₀ x₁ y₁ + b₀ x₂ y₂)` for any
single scalar `c : ℝ` since evaluating on `(1, 0)` forces `c = 1` while `(0, 1)` gives `2 = c`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357708.main) := by
  intro hmain
  have hsimple : OMA.S_mo_357708.IsSimpleAlg ℝ := by
    refine ⟨inferInstance, fun I _ => ?_⟩
    by_cases hbot : I = ⊥
    · exact Or.inl hbot
    · right
      rw [eq_top_iff]
      intro y _
      obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ (0 : ℝ) := by
        by_contra hnone
        apply hbot
        rw [eq_bot_iff]
        intro z hz
        by_contra hz0
        exact hnone ⟨z, hz, hz0⟩
      have hy : y = (y * x⁻¹) • x := by
        rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
      rw [hy]
      exact I.smul_mem _ hxI
  let b₀ : LinearMap.BilinForm ℝ ℝ := LinearMap.mul ℝ ℝ
  have hb₀ : OMA.S_mo_357708.IsAssocInner (fun x y : ℝ => x * y) b₀ := by
    refine ⟨fun x y => mul_comm x y, fun x hx => mul_self_pos.mpr hx, fun x y z => ?_⟩
    change (x * y) * z = y * (x * z)
    ring
  let b : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
    { toFun := fun x =>
        { toFun := fun y => x.1 * y.1 + 2 * (x.2 * y.2)
          map_add' := fun y₁ y₂ => by dsimp; ring
          map_smul' := fun r y => by
            change x.1 * (r * y.1) + 2 * (x.2 * (r * y.2)) = r * (x.1 * y.1 + 2 * (x.2 * y.2))
            ring }
      map_add' := fun x₁ x₂ => LinearMap.ext fun y => by
        change (x₁.1 + x₂.1) * y.1 + 2 * ((x₁.2 + x₂.2) * y.2) =
          (x₁.1 * y.1 + 2 * (x₁.2 * y.2)) + (x₂.1 * y.1 + 2 * (x₂.2 * y.2))
        ring
      map_smul' := fun r x => LinearMap.ext fun y => by
        change (r * x.1) * y.1 + 2 * ((r * x.2) * y.2) = r * (x.1 * y.1 + 2 * (x.2 * y.2))
        ring }
  have hb : OMA.S_mo_357708.IsAssocInner (fun x y : ℝ × ℝ => (x.1 * y.1, x.2 * y.2)) b := by
    refine ⟨fun x y => ?_, fun x hx => ?_, fun x y z => ?_⟩
    · change x.1 * y.1 + 2 * (x.2 * y.2) = y.1 * x.1 + 2 * (y.2 * x.2)
      ring
    · change 0 < x.1 * x.1 + 2 * (x.2 * x.2)
      have hne : x.1 ≠ 0 ∨ x.2 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        apply hx
        exact Prod.ext hboth.1 hboth.2
      rcases hne with h1 | h2
      · have : 0 < x.1 * x.1 := mul_self_pos.mpr h1
        have : 0 ≤ x.2 * x.2 := mul_self_nonneg x.2
        linarith
      · have : 0 ≤ x.1 * x.1 := mul_self_nonneg x.1
        have : 0 < x.2 * x.2 := mul_self_pos.mpr h2
        linarith
    · change (x.1 * y.1) * z.1 + 2 * ((x.2 * y.2) * z.2) =
        y.1 * (x.1 * z.1) + 2 * (y.2 * (x.2 * z.2))
      ring
  obtain ⟨c, _, hc⟩ := hmain ℝ ℝ b₀ b₀ hsimple hsimple hb₀ hb₀ b hb
  have hc1 := hc (1, 0) (1, 0)
  have hc2 := hc (0, 1) (0, 1)
  change (1 : ℝ) * 1 + 2 * (0 * 0) = c * (1 * 1 + 0 * 0) at hc1
  change (0 : ℝ) * 0 + 2 * (1 * 1) = c * (0 * 0 + 1 * 1) at hc2
  linarith
