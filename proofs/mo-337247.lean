import OMAStatements.S_mo_337247

/-!
# Decreasing bounded Lipschitz approximation of bounded continuous functions

Source: https://mathoverflow.net/questions/337247 .
Given a bounded continuous real-valued function `f` on a real normed space `X`,
we construct a decreasing sequence of bounded Lipschitz functions converging
pointwise to `f` via the supremal convolution (Moreau-Yosida envelope)
`φ k x := ⨆ y : X, (f y - (k + 1) * dist x y)`.
-/

open Filter Topology

namespace OMA.P_mo_337247

section Envelope

variable {X : Type} [NormedAddCommGroup X]

private noncomputable def phi (f : BoundedContinuousFunction X ℝ) (k : ℕ) (x : X) : ℝ :=
  ⨆ y : X, (f y - ((k : ℝ) + 1) * dist x y)

private lemma abs_apply_le (f : BoundedContinuousFunction X ℝ) (y : X) : |f y| ≤ ‖f‖ := by
  simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y

private lemma phi_bddAbove (f : BoundedContinuousFunction X ℝ) (k : ℕ) (x : X) :
    BddAbove (Set.range fun y : X => f y - ((k : ℝ) + 1) * dist x y) := by
  refine ⟨‖f‖, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hfy : f y ≤ ‖f‖ := (abs_le.mp (abs_apply_le f y)).2
  have hnn : 0 ≤ ((k : ℝ) + 1) * dist x y := by positivity
  linarith

private lemma le_phi (f : BoundedContinuousFunction X ℝ) (k : ℕ) (x : X) :
    f x ≤ phi f k x := by
  have h := le_ciSup (phi_bddAbove f k x) x
  simpa [phi] using h

private lemma phi_abs_le (f : BoundedContinuousFunction X ℝ) (k : ℕ) (x : X) :
    |phi f k x| ≤ ‖f‖ := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hfx : -‖f‖ ≤ f x := (abs_le.mp (abs_apply_le f x)).1
    linarith [le_phi f k x]
  · refine ciSup_le fun y => ?_
    have hfy : f y ≤ ‖f‖ := (abs_le.mp (abs_apply_le f y)).2
    have hnn : 0 ≤ ((k : ℝ) + 1) * dist x y := by positivity
    linarith

private lemma phi_sub_le (f : BoundedContinuousFunction X ℝ) (k : ℕ) (x₁ x₂ : X) :
    phi f k x₁ - phi f k x₂ ≤ ((k : ℝ) + 1) * dist x₁ x₂ := by
  suffices h : phi f k x₁ ≤ phi f k x₂ + ((k : ℝ) + 1) * dist x₁ x₂ by linarith
  refine ciSup_le fun y => ?_
  have hle : f y - ((k : ℝ) + 1) * dist x₂ y ≤ phi f k x₂ := le_ciSup (phi_bddAbove f k x₂) y
  have htri : dist x₂ y ≤ dist x₁ x₂ + dist x₁ y := by
    simpa [dist_comm] using dist_triangle x₂ x₁ y
  have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  nlinarith

private lemma phi_lipschitz (f : BoundedContinuousFunction X ℝ) (k : ℕ) :
    LipschitzWith ((k : NNReal) + 1) (phi f k) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_
  rw [Real.dist_eq, abs_le]
  have h1 := phi_sub_le f k x₁ x₂
  have h2 := phi_sub_le f k x₂ x₁
  rw [dist_comm] at h2
  push_cast
  constructor <;> linarith

private lemma phi_antitone (f : BoundedContinuousFunction X ℝ) (x : X) :
    Antitone (fun k => phi f k x) := by
  intro k₁ k₂ hk
  refine ciSup_mono (phi_bddAbove f k₁ x) fun y => ?_
  have hk' : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk
  have hd : 0 ≤ dist x y := dist_nonneg
  nlinarith

private lemma phi_tendsto (f : BoundedContinuousFunction X ℝ) (x : X) :
    Tendsto (fun k => phi f k x) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * ‖f‖ / δ)
  refine ⟨K, fun k hk => ?_⟩
  have hge : f x ≤ phi f k x := le_phi f k x
  have hle : phi f k x ≤ f x + ε / 2 := by
    refine ciSup_le fun y => ?_
    by_cases hxy : dist x y < δ
    · have hfy : dist (f y) (f x) < ε / 2 := hcont (by rwa [dist_comm])
      rw [Real.dist_eq, abs_lt] at hfy
      have hnn : 0 ≤ ((k : ℝ) + 1) * dist x y := by positivity
      linarith
    · have hxy' : δ ≤ dist x y := le_of_not_gt hxy
      have hKδ : 2 * ‖f‖ < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK
      have hKk : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have hfy : f y ≤ ‖f‖ := (abs_le.mp (abs_apply_le f y)).2
      have hfx : -‖f‖ ≤ f x := (abs_le.mp (abs_apply_le f x)).1
      nlinarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
  linarith

end Envelope

end OMA.P_mo_337247

theorem OMA.solution : type_of% @OMA.S_mo_337247.main := by
  intro X _ _ f
  exact ⟨OMA.P_mo_337247.phi f,
    fun k => ⟨⟨‖f‖, OMA.P_mo_337247.phi_abs_le f k⟩,
      ⟨(k : NNReal) + 1, OMA.P_mo_337247.phi_lipschitz f k⟩⟩,
    fun x => ⟨OMA.P_mo_337247.phi_antitone f x, OMA.P_mo_337247.phi_tendsto f x⟩⟩
