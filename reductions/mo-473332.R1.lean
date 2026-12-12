import OMAStatements.S_mo_473332

-- Reduce the continuous case to normalized real polynomial maps.

namespace OMA.R_mo_473332_R1

open OMA.S_mo_473332
open scoped Topology

/-- Real coordinate polynomials approximate continuous vector-valued maps on the torus. -/
def H1 : Prop :=
  ∀ (n : ℕ) (u : C(Torus n, EuclideanSpace ℝ (Fin 3))) (ε : ℝ), 0 < ε →
    ∃ (p : Fin 3 → MvPolynomial (Fin n × Bool) ℝ)
      (P : C(Torus n, EuclideanSpace ℝ (Fin 3))),
      (∀ x i, P x i = (p i).eval fun j =>
        if j.2 then (x j.1 : ℂ).im else (x j.1 : ℂ).re) ∧
      ∀ x, ‖P x - u x‖ < ε

/-- It suffices to answer the homotopy question for sphere maps obtained by
normalizing the antisymmetric part of a vector of coordinate polynomials. -/
def H2 : Prop :=
  ∀ (n : ℕ) (f : C(Torus n, SphereTwo)),
    (∃ (p : Fin 3 → MvPolynomial (Fin n × Bool) ℝ)
      (P : C(Torus n, EuclideanSpace ℝ (Fin 3))),
      (∀ x i, P x i = (p i).eval fun j =>
        if j.2 then (x j.1 : ℂ).im else (x j.1 : ℂ).re) ∧
      ∀ x, ∃ c : ℝ, 0 < c ∧
        (f x : EuclideanSpace ℝ (Fin 3)) = c • (P x - P (torusAntipode x))) →
    f.Nullhomotopic →
    ∃ g : C(Torus n, SphereTwo), (¬ Function.Surjective g) ∧
      Nonempty (ContinuousMap.HomotopyWith f g
        (fun h => AntipodalEquivariant (fun x => h x)))

private theorem antipode_involutive {n : ℕ} (x : Torus n) :
    torusAntipode (torusAntipode x) = x := by
  funext i
  exact neg_neg (x i)

theorem main : H1 → H2 → type_of% @OMA.S_mo_473332.main := by
  intro approximate polyCase n f hf hnull
  let E := EuclideanSpace ℝ (Fin 3)
  let u : C(Torus n, E) := ⟨fun x => (f x : E), continuous_subtype_val.comp f.continuous⟩
  have hu_norm (x : Torus n) : ‖u x‖ = 1 := mem_sphere_zero_iff_norm.mp (f x).property
  have hu_odd (x : Torus n) : u (torusAntipode x) = -u x :=
    congrArg Subtype.val (hf x)
  have ha_cont : Continuous (torusAntipode : Torus n → Torus n) := by
    exact continuous_pi fun i => (continuous_apply i).neg
  obtain ⟨p, P, hP, hclose⟩ := approximate n u (1 / 2) (by norm_num)
  let v : Torus n → E := fun x => (1 / 2 : ℝ) • (P x - P (torusAntipode x))
  have hv_cont : Continuous v := by
    have hc : Continuous (fun _ : Torus n => (1 / 2 : ℝ)) := continuous_const
    exact hc.smul (P.continuous.sub (P.continuous.comp ha_cont))
  have hv_odd (x : Torus n) : v (torusAntipode x) = -v x := by
    simp only [v, antipode_involutive, ← smul_neg, neg_sub]
  have hv_close (x : Torus n) : ‖v x - u x‖ < 1 / 2 := by
    have hsub : v x - u x = (1 / 2 : ℝ) •
        ((P x - u x) - (P (torusAntipode x) - u (torusAntipode x))) := by
      rw [hu_odd]
      dsimp [v]
      module
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    have htriangle := norm_sub_le (P x - u x) (P (torusAntipode x) - u (torusAntipode x))
    linarith [hclose x, hclose (torusAntipode x)]
  let w : unitInterval × Torus n → E := fun z =>
    u z.2 + (z.1 : ℝ) • (v z.2 - u z.2)
  have hw_cont : Continuous w :=
    (u.continuous.comp continuous_snd).add ((continuous_subtype_val.comp continuous_fst).smul
      ((hv_cont.sub u.continuous).comp continuous_snd))
  have hw_odd (t : unitInterval) (x : Torus n) : w (t, torusAntipode x) = -w (t, x) := by
    simp only [w, hu_odd, hv_odd]
    module
  have hw_ne (z : unitInterval × Torus n) : w z ≠ 0 := by
    intro hz
    have hmove : ‖w z - u z.2‖ < 1 := by
      change ‖u z.2 + (z.1 : ℝ) • (v z.2 - u z.2) - u z.2‖ < 1
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg z.1.2.1]
      calc
        (z.1 : ℝ) * ‖v z.2 - u z.2‖ ≤ 1 * ‖v z.2 - u z.2‖ :=
          mul_le_mul_of_nonneg_right z.1.2.2 (norm_nonneg _)
        _ < 1 := by linarith [hv_close z.2]
    simp [hz, hu_norm] at hmove
  let F : C(unitInterval × Torus n, SphereTwo) :=
    ⟨fun z => ⟨‖w z‖⁻¹ • w z, mem_sphere_zero_iff_norm.mpr (by
        have hpos := norm_pos_iff.mpr (hw_ne z)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'])⟩,
      ((hw_cont.norm.inv₀ fun z => norm_ne_zero_iff.mpr (hw_ne z)).smul hw_cont).subtype_mk _⟩
  let f' : C(Torus n, SphereTwo) := F.comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩
  have hw_zero (x : Torus n) : w (0, x) = u x := by simp [w]
  have hw_one (x : Torus n) : w (1, x) = v x := by
    change u x + (1 : ℝ) • (v x - u x) = v x
    rw [one_smul]
    abel
  let A : ContinuousMap.HomotopyWith f f' (fun h => AntipodalEquivariant (fun x => h x)) :=
    { F with
      map_zero_left := fun x => by
        apply Subtype.ext
        change ‖w (0, x)‖⁻¹ • w (0, x) = u x
        rw [hw_zero, hu_norm, inv_one, one_smul]
      map_one_left := fun _ => rfl
      prop' := fun t x => by
        apply Subtype.ext
        change ‖w (t, torusAntipode x)‖⁻¹ • w (t, torusAntipode x) =
          -(‖w (t, x)‖⁻¹ • w (t, x))
        rw [hw_odd, norm_neg, smul_neg] }
  have hf'_null : f'.Nullhomotopic := by
    obtain ⟨c, hc⟩ := hnull
    have hback : ContinuousMap.Homotopic f' f := ⟨A.toHomotopy.symm⟩
    exact ⟨c, hback.trans hc⟩
  have hf'_poly : ∀ x, ∃ c : ℝ, 0 < c ∧
      (f' x : E) = c • (P x - P (torusAntipode x)) := by
    intro x
    have hpos : 0 < ‖w (1, x)‖ := norm_pos_iff.mpr (hw_ne (1, x))
    refine ⟨‖w (1, x)‖⁻¹ * (1 / 2), mul_pos (inv_pos.mpr hpos) (by norm_num), ?_⟩
    change ‖w (1, x)‖⁻¹ • w (1, x) = _
    rw [hw_one]
    change ‖v x‖⁻¹ • ((1 / 2 : ℝ) • (P x - P (torusAntipode x))) = _
    rw [smul_smul]
  obtain ⟨g, hg, ⟨B⟩⟩ := polyCase n f' ⟨p, P, hP, hf'_poly⟩ hf'_null
  exact ⟨g, hg, (A.trans B).toHomotopy, fun t => (A.trans B).prop t⟩

end OMA.R_mo_473332_R1
