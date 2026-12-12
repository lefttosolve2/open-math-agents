import OMAStatements.S_mo_435078

/-!
A finite lattice certificate suffices to improve the reference covering. Round each
coordinate of a dilated unit direction down to an integer. The resulting lattice
point belongs to a shell of thickness four, and its support error is at most two.
A margin of three on the lattice therefore yields a strict improvement on the sphere.

The algebraic reference cutoff is the one used by @sunidhiashtekar in
https://github.com/lefttosolve2/open-math-agents/pull/221198.
-/

namespace OMA.R_mo_435078_R2

open OMA.S_mo_435078
open scoped RealInnerProductSpace

private theorem lattice_approximation (x : Space) (hx : ‖x‖ = 1) (m : ℕ) :
    ∃ v : Fin 3 → ℤ, (∀ i, -(m : ℤ) ≤ v i ∧ v i ≤ (m : ℤ)) ∧
      ‖WithLp.toLp 2 (fun i => (v i : ℝ)) - (m : ℝ) • x‖ ≤ 2 := by
  let v : Fin 3 → ℤ := fun i => ⌊(m : ℝ) * x i⌋
  refine ⟨v, ?_, ?_⟩
  · intro i
    have hi : |x i| ≤ 1 := by
      simpa only [Real.norm_eq_abs, hx] using PiLp.norm_apply_le x i
    obtain ⟨hlo, hhi⟩ := abs_le.mp hi
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have hlo' : -((m : ℤ) : ℝ) ≤ (m : ℝ) * x i := by
      push_cast
      simpa using mul_le_mul_of_nonneg_left hlo hm
    have hhi' : (m : ℝ) * x i ≤ ((m : ℤ) : ℝ) := by
      push_cast
      simpa using mul_le_mul_of_nonneg_left hhi hm
    exact ⟨Int.le_floor.mpr (by simpa only [Int.cast_neg] using hlo'), by
      simpa only [v, Int.floor_intCast] using Int.floor_mono hhi'⟩
  · let q : Space := WithLp.toLp 2 (fun i => (v i : ℝ))
    change ‖q - (m : ℝ) • x‖ ≤ 2
    have hcoord (i : Fin 3) : ((q - (m : ℝ) • x) i) ^ 2 ≤ 1 := by
      change ((v i : ℝ) - (m : ℝ) * x i) ^ 2 ≤ 1
      have ha := Int.floor_le ((m : ℝ) * x i)
      have hb := Int.lt_floor_add_one ((m : ℝ) * x i)
      change (v i : ℝ) ≤ (m : ℝ) * x i at ha
      change (m : ℝ) * x i < (v i : ℝ) + 1 at hb
      have habs : |(v i : ℝ) - (m : ℝ) * x i| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      simpa only [sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr habs
    have hs : ‖q - (m : ℝ) • x‖ ^ 2 ≤ (3 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc
        _ ≤ ∑ _ : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ => hcoord i
        _ = 3 := by simp
    nlinarith [norm_nonneg (q - (m : ℝ) • x)]

private theorem support_from_lattice {C : Finset Space} {t : ℝ} {m : ℕ}
    (hm : 0 < m) (hc : (C : Set Space) ⊆ Metric.sphere 0 1)
    (hgrid : ∀ v : Fin 3 → ℤ, (∀ i, -(m : ℤ) ≤ v i ∧ v i ≤ (m : ℤ)) →
      let q : Space := WithLp.toLp 2 (fun i => (v i : ℝ))
      (m : ℝ) - 2 ≤ ‖q‖ → ‖q‖ ≤ (m : ℝ) + 2 →
      ∃ c ∈ C, (m : ℝ) * t + 3 ≤ ⟪q, c⟫) :
    ∀ x : Space, ‖x‖ = 1 → ∃ c ∈ C, t + ((m : ℝ)⁻¹) ≤ ⟪x, c⟫ := by
  intro x hx
  obtain ⟨v, hv, hnear⟩ := lattice_approximation x hx m
  let q : Space := WithLp.toLp 2 (fun i => (v i : ℝ))
  change ‖q - (m : ℝ) • x‖ ≤ 2 at hnear
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmx : ‖(m : ℝ) • x‖ = (m : ℝ) := by
    rw [norm_smul_of_nonneg hm'.le, hx, mul_one]
  have hhi := norm_sub_norm_le q ((m : ℝ) • x)
  have hlo := norm_sub_norm_le ((m : ℝ) • x) q
  rw [hmx] at hhi
  rw [hmx, norm_sub_rev] at hlo
  obtain ⟨c, hC, hscore⟩ := hgrid v hv (by linarith) (by linarith)
  change (m : ℝ) * t + 3 ≤ ⟪q, c⟫ at hscore
  have hcn : ‖c‖ = 1 := mem_sphere_zero_iff_norm.mp (hc hC)
  have herr := (real_inner_le_norm (q - (m : ℝ) • x) c).trans
    (by simpa only [hcn, mul_one] using hnear : ‖q - (m : ℝ) • x‖ * ‖c‖ ≤ 2)
  rw [inner_sub_left, real_inner_smul_left] at herr
  refine ⟨c, hC, ?_⟩
  have hmul : (m : ℝ) * ((m : ℝ)⁻¹) = 1 := mul_inv_cancel₀ hm'.ne'
  have hbound : (t + ((m : ℝ)⁻¹)) * (m : ℝ) ≤ ⟪x, c⟫ * (m : ℝ) := by
    rw [add_mul, mul_comm ((m : ℝ)⁻¹), hmul]
    linarith
  exact (mul_le_mul_iff_of_pos_right hm').mp hbound

/-- A positive gap in uniform support is equivalent to a finite lattice certificate. -/
theorem finite_lattice_criterion {C : Finset Space} (hc : (C : Set Space) ⊆ Metric.sphere 0 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (∃ m : ℕ, 3 ≤ m ∧ ∀ v : Fin 3 → ℤ, (∀ i, -(m : ℤ) ≤ v i ∧ v i ≤ (m : ℤ)) →
      let q : Space := WithLp.toLp 2 (fun i => (v i : ℝ))
      (m : ℝ) - 2 ≤ ‖q‖ → ‖q‖ ≤ (m : ℝ) + 2 →
      ∃ c ∈ C, (m : ℝ) * t + 3 ≤ ⟪q, c⟫) ↔
    ∃ s : ℝ, t < s ∧ ∀ x : Space, ‖x‖ = 1 → ∃ c ∈ C, s ≤ ⟪x, c⟫ := by
  constructor
  · rintro ⟨m, hm, hgrid⟩
    have hm' : 0 < m := by omega
    have hmReal : 0 < (m : ℝ) := by exact_mod_cast hm'
    exact ⟨t + ((m : ℝ)⁻¹), lt_add_of_pos_right t (inv_pos.mpr hmReal),
      support_from_lattice hm' hc hgrid⟩
  · rintro ⟨s, hts, hs⟩
    have hgap := sub_pos.mpr hts
    obtain ⟨m, hm⟩ := exists_nat_gt (max 2 ((3 + 2 * s) / (s - t)))
    have hmReal : (2 : ℝ) < m := (le_max_left _ _).trans_lt hm
    have hmNat : 2 < m := by exact_mod_cast hmReal
    have hmargin := (div_lt_iff₀ hgap).mp ((le_max_right _ _).trans_lt hm)
    refine ⟨m, by omega, fun v _ hlow _ => ?_⟩
    let q : Space := WithLp.toLp 2 (fun i => (v i : ℝ))
    change (m : ℝ) - 2 ≤ ‖q‖ at hlow
    have hq : 0 < ‖q‖ := by linarith
    have hunit : ‖‖q‖⁻¹ • q‖ = 1 := by
      rw [norm_smul_of_nonneg (inv_nonneg.mpr hq.le), inv_mul_cancel₀ hq.ne']
    obtain ⟨c, hC, hscore⟩ := hs (‖q‖⁻¹ • q) hunit
    rw [real_inner_smul_left, ← div_eq_inv_mul] at hscore
    have hscore' := (le_div_iff₀ hq).mp hscore
    have hlow' := mul_le_mul_of_nonneg_left hlow (ht.trans hts.le)
    refine ⟨c, hC, ?_⟩
    change (m : ℝ) * t + 3 ≤ ⟪q, c⟫
    linarith

private theorem radius_of_support {C : Finset Space} {t : ℝ}
    (hc : (C : Set Space) ⊆ Metric.sphere 0 1)
    (hs : ∀ x : Space, ‖x‖ = 1 → ∃ c ∈ C, t ≤ ⟪x, c⟫) :
    t ≤ 1 ∧ coveringRadius (C : Set Space) ≤ Real.sqrt (2 - 2 * t) := by
  have hne : (Metric.sphere (0 : Space) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u, hu⟩ := hne
  have hu' := mem_sphere_zero_iff_norm.mp hu
  obtain ⟨c, hC, huc⟩ := hs u hu'
  have hcn := mem_sphere_zero_iff_norm.mp (hc hC)
  have ht : t ≤ 1 := huc.trans (by simpa only [hu', hcn, one_mul] using real_inner_le_norm u c)
  refine ⟨ht, ?_⟩
  unfold coveringRadius
  refine csSup_le ⟨_, Set.mem_image_of_mem _ hu⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx' := mem_sphere_zero_iff_norm.mp hx
  obtain ⟨v, hv, hxv⟩ := hs x hx'
  have hv' := mem_sphere_zero_iff_norm.mp (hc hv)
  refine (Metric.infDist_le_dist_of_mem (show v ∈ (C : Set Space) from hv)).trans ?_
  apply (Real.le_sqrt (dist_nonneg) (by linarith : 0 ≤ 2 - 2 * t)).2
  rw [dist_eq_norm, norm_sub_sq_real, hx', hv']
  linarith

/-- The chordal lower bound from a hole in the reference covering. -/
def H1 : Prop :=
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  let slope := φ * (Real.sqrt (φ + 2) / Real.sqrt 3 - 1)
  let cutoff := (φ / Real.sqrt 3) / ‖point 0 slope 1‖
  Real.sqrt (2 - 2 * cutoff) ≤ coveringRadius centers

/-- Certify the candidate by support comparisons for a finite shell of integer vectors. -/
def H2 : Prop :=
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  let slope := φ * (Real.sqrt (φ + 2) / Real.sqrt 3 - 1)
  let cutoff := (φ / Real.sqrt 3) / ‖point 0 slope 1‖
  ∃ (C : Finset Space) (m : ℕ), C.card = 32 ∧ (C : Set Space) ⊆ Metric.sphere 0 1 ∧
    3 ≤ m ∧ ∀ v : Fin 3 → ℤ, (∀ i, -(m : ℤ) ≤ v i ∧ v i ≤ (m : ℤ)) →
      let q : Space := WithLp.toLp 2 (fun i => (v i : ℝ))
      (m : ℝ) - 2 ≤ ‖q‖ → ‖q‖ ≤ (m : ℝ) + 2 →
      ∃ c ∈ C, (m : ℝ) * cutoff + 3 ≤ ⟪q, c⟫

theorem main : H1 → H2 → type_of% @OMA.S_mo_435078.main := by
  rintro hOld ⟨C, m, hCard, hSphere, hm, hGrid⟩
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  let slope := φ * (Real.sqrt (φ + 2) / Real.sqrt 3 - 1)
  let cutoff := (φ / Real.sqrt 3) / ‖point 0 slope 1‖
  change Real.sqrt (2 - 2 * cutoff) ≤ coveringRadius centers at hOld
  have hCutoff : 0 ≤ cutoff := by dsimp only [cutoff, φ]; positivity
  obtain ⟨s, hs, hSupport⟩ := (finite_lattice_criterion hSphere hCutoff).mp ⟨m, hm, hGrid⟩
  obtain ⟨hLe, hRad⟩ := radius_of_support hSphere hSupport
  refine ⟨C, hCard, hSphere, hRad.trans_lt ?_⟩
  exact (Real.sqrt_lt_sqrt (by linarith) (by linarith :
    2 - 2 * s < 2 - 2 * cutoff)).trans_le hOld

end OMA.R_mo_435078_R2
