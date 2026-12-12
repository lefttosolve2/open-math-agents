import OMAStatements.S_mo_228833

/- Crux:
   ∀ (c : ℝ) (w : Field),
     assemble mass (⟨c, -c, fun _ : Fin 4 => 0⟩ : Field) w =
       4 * c * (w.north - w.south) / 3.
-/

open OMA.S_mo_228833

noncomputable section

private def poleMode (c : ℝ) : Field := ⟨c, -c, fun _ => 0⟩

private theorem integral_affine (a b A B : ℝ) :
    (∫ x in a..b, A + B * x) = (b - a) * A + B * (b ^ 2 - a ^ 2) / 2 := by
  have h (x : ℝ) : HasDerivAt (fun x : ℝ => A * x + (B / 2) * x ^ 2) (A + B * x) x := by
    convert! ((hasDerivAt_id x).const_mul A).add ((hasDerivAt_pow 2 x).const_mul (B / 2)) using 1
    norm_num <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  ring

private theorem integral_top_weight (A B : ℝ) :
    (∫ y in (0 : ℝ)..2, (2 - y) * y * (A + B * y)) = 4 * (A + B) / 3 := by
  have h (y : ℝ) : HasDerivAt
      (fun y : ℝ => -(B / 4) * y ^ 4 + ((2 * B - A) / 3) * y ^ 3 + A * y ^ 2)
      ((2 - y) * y * (A + B * y)) y := by
    convert! (((hasDerivAt_pow 4 y).const_mul (-(B / 4))).add
      ((hasDerivAt_pow 3 y).const_mul ((2 * B - A) / 3))).add
      ((hasDerivAt_pow 2 y).const_mul A) using 1
    norm_num <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => h y)
    (Continuous.intervalIntegrable (by fun_prop) 0 2)]
  ring

private theorem top_mass (c : ℝ) (f : Face) :
    mass ⟨c, 0, 0⟩ f = c * (2 * f.top + f.left + f.right) / 6 := by
  unfold mass areaInt
  calc
    _ = ∫ y in (0 : ℝ)..2,
        (2 - y) * y * (c * (f.left + f.right) / 4 + (c * dy f / 2) * y) := by
      apply intervalIntegral.integral_congr
      intro y _
      calc
        _ = ∫ x in (y / 2 - 1)..(1 - y / 2),
            c * y / 2 * ((f.left + f.right) / 2 + dy f * y) + (c * y / 2 * dx f) * x := by
          apply intervalIntegral.integral_congr
          intro x _
          simp only [val, dx, dy]
          ring
        _ = _ := by rw [integral_affine]; ring
    _ = _ := by rw [integral_top_weight]; unfold dy; ring

private theorem poleMode_mass (c : ℝ) (w : Field) :
    assemble mass (poleMode c) w = 4 * c * (w.north - w.south) / 3 := by
  unfold assemble
  calc
    _ = ∑ _i : Fin 4, c * (w.north - w.south) / 3 := by
      apply Finset.sum_congr rfl
      intro i _
      change mass ⟨c, 0, 0⟩ (cap w.north w i) + mass ⟨-c, 0, 0⟩ (cap w.south w i) = _
      rw [top_mass, top_mass]
      simp only [cap]
      ring
    _ = _ := by simp <;> ring

private theorem energy_eq (u w : Face) :
    energy u w = 2 * (dx u * dx w + dy u * dy w) := by
  let k := dx u * dx w + dy u * dy w
  change (∫ y in (0 : ℝ)..2, ∫ _ in (y / 2 - 1)..(1 - y / 2), k) = 2 * k
  calc
    _ = ∫ y in (0 : ℝ)..2, 2 * k + (-k) * y := by
      apply intervalIntegral.integral_congr
      intro y _
      change (∫ _ in (y / 2 - 1)..(1 - y / 2), k) = 2 * k + (-k) * y
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ = _ := by rw [integral_affine]; ring

private theorem poleMode_energy (c : ℝ) (w : Field) :
    assemble energy (poleMode c) w = 2 * c * (w.north - w.south) := by
  unfold assemble
  calc
    _ = ∑ _i : Fin 4, c * (w.north - w.south) / 2 := by
      apply Finset.sum_congr rfl
      intro i _
      change energy ⟨c, 0, 0⟩ (cap w.north w i) + energy ⟨-c, 0, 0⟩ (cap w.south w i) = _
      rw [energy_eq, energy_eq]
      simp only [dx, dy, cap]
      ring
    _ = _ := by simp <;> ring

private theorem boundary_eq_energy (u w : Face) : boundaryTerm u w = energy u w := by
  have edgeIntegral (k a b : ℝ) : (∫ s in (0 : ℝ)..1, k * (a + (b - a) * s)) =
      k * (a + b) / 2 := by
    calc
      _ = ∫ s in (0 : ℝ)..1, k * a + (k * (b - a)) * s := by
        apply intervalIntegral.integral_congr
        intro s _
        ring
      _ = _ := by rw [integral_affine]; ring
  have hb : (∫ s in (0 : ℝ)..1, val w (2 * s - 1) 0 * baseFlux u) =
      baseFlux u * (w.left + w.right) / 2 := by
    rw [← edgeIntegral]
    apply intervalIntegral.integral_congr
    intro s _
    unfold val dx dy
    ring
  have hl : (∫ s in (0 : ℝ)..1, val w (s - 1) (2 * s) * leftFlux u) =
      leftFlux u * (w.left + w.top) / 2 := by
    rw [← edgeIntegral]
    apply intervalIntegral.integral_congr
    intro s _
    unfold val dx dy
    ring
  have hr : (∫ s in (0 : ℝ)..1, val w (1 - s) (2 * s) * rightFlux u) =
      rightFlux u * (w.right + w.top) / 2 := by
    rw [← edgeIntegral]
    apply intervalIntegral.integral_congr
    intro s _
    unfold val dx dy
    ring
  rw [boundaryTerm, hb, hl, hr, energy_eq]
  unfold baseFlux leftFlux rightFlux dx dy
  ring

theorem OMA.solution : type_of% @OMA.S_mo_228833.main := by
  refine ⟨?_, ?_, boundary_eq_energy, ?_⟩
  · intro f
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold val dx dy; ring
    · unfold val dx dy; ring
    · unfold val dx dy; ring
    · intro x y
      constructor
      · simpa [val] using
          (((hasDerivAt_id x).const_mul (dx f)).const_add ((f.left + f.right) / 2)).add_const (dy f * y)
      · change HasDerivAt (fun r => (f.left + f.right) / 2 + dx f * x + dy f * r) (dy f) y
        simpa only [id_eq, mul_one] using
          ((hasDerivAt_id y).const_mul (dy f)).const_add ((f.left + f.right) / 2 + dx f * x)
  · intro w p s i
    constructor <;> simp only [cap, val, dx, dy] <;> ring
  · let u : ℝ → Field := fun t => poleMode (Real.exp (-(3 / 2) * t))
    refine ⟨u, ?_, ?_⟩
    · intro w t
      simp only [u, poleMode_mass, poleMode_energy]
      have h : HasDerivAt (fun r : ℝ => Real.exp (-(3 / 2) * r))
          (Real.exp (-(3 / 2) * t) * -(3 / 2)) t := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (-(3 / 2 : ℝ))).exp
      convert! ((h.const_mul 4).mul_const (w.north - w.south)).div_const 3 using 1
      ring
    · intro t
      let q := Real.exp (-(3 / 2) * t)
      have hq : 0 < q := Real.exp_pos _
      constructor
      · change 0 < assemble boundaryTerm (poleMode q) (poleMode q)
        simp only [assemble, boundary_eq_energy]
        change 0 < assemble energy (poleMode q) (poleMode q)
        rw [poleMode_energy]
        change 0 < 2 * q * (q - -q)
        rw [sub_neg_eq_add]
        positivity
      · intro i
        change rightFlux ⟨q, 0, 0⟩ + leftFlux ⟨q, 0, 0⟩ ≠ 0
        have hflux : rightFlux ⟨q, 0, 0⟩ + leftFlux ⟨q, 0, 0⟩ = q := by
          unfold rightFlux leftFlux dx dy
          ring
        rw [hflux]
        exact ne_of_gt hq
