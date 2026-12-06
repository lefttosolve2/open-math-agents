import OMAStatements.S_mo_211871

/-!
# Disproof of `OMA.S_mo_211871.main`

We disprove `OMA.S_mo_211871.main` using the deterministic 3-state cyclic shift on
`E = Fin 3` endowed with counting measure `μ = Measure.count` and `P` induced by `x ↦ x + 1`:
* `P` is a positive, norm-preserving linear operator on `Lp ℝ 1 μ`.
* Any `h ∈ Lp ℝ ⊤ μ` invariant under the adjoint `P*` satisfies `h 2 = h 0` and `h 0 = h 1`,
  so `h` is constant a.e. (`P` is ergodic).
* The uniform density `g = (1/3, 1/3, 1/3)` is `P`-invariant (`P g = g`, `‖g‖ = 1`).
* For the density `f₀ = (1, 0, 0)`, since `P` is linear and isometric and fixes `g`, we have
  `‖(P ^ n) f₀ - g‖ = ‖f₀ - g‖ = 4 / 3` for every `n : ℕ`, which does not converge to `0`.
-/

namespace OMA.P_mo_211871

open MeasureTheory Filter Topology ENNReal

private noncomputable abbrev μ3 : Measure (Fin 3) := Measure.count

private theorem memLp_fin3 (u : Fin 3 → ℝ) (p : ℝ≥0∞) : MemLp u p μ3 := by
  refine MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) (|u 0| + |u 1| + |u 2|) ?_
  refine Eventually.of_forall fun i => ?_
  rw [Real.norm_eq_abs]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl <;> linarith [abs_nonneg (u 0), abs_nonneg (u 1), abs_nonneg (u 2)]

private theorem ae_iff_all {u v : Fin 3 → ℝ} : u =ᵐ[μ3] v ↔ ∀ x, u x = v x := by
  constructor
  · intro huv x
    by_contra hne
    have h0 : μ3 {y : Fin 3 | u y ≠ v y} = 0 := huv
    have hsub : ({x} : Set (Fin 3)) ⊆ {y : Fin 3 | u y ≠ v y} := by
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact hne
    have h1 : μ3 {x} ≤ μ3 {y : Fin 3 | u y ≠ v y} := measure_mono hsub
    rw [h0, Measure.count_singleton] at h1
    exact absurd h1 (by simp)
  · intro h
    exact Eventually.of_forall h

private theorem ae_le_iff_all {u v : Fin 3 → ℝ} : u ≤ᵐ[μ3] v ↔ ∀ x, u x ≤ v x := by
  constructor
  · intro huv x
    by_contra hlt
    have h0 : μ3 {y : Fin 3 | ¬ u y ≤ v y} = 0 := huv
    have hsub : ({x} : Set (Fin 3)) ⊆ {y : Fin 3 | ¬ u y ≤ v y} := by
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact hlt
    have h1 : μ3 {x} ≤ μ3 {y : Fin 3 | ¬ u y ≤ v y} := measure_mono hsub
    rw [h0, Measure.count_singleton] at h1
    exact absurd h1 (by simp)
  · intro h
    exact Eventually.of_forall h

private noncomputable def toL1 (u : Fin 3 → ℝ) : Lp ℝ 1 μ3 :=
  (memLp_fin3 u 1).toLp u

private theorem toL1_apply (u : Fin 3 → ℝ) (x : Fin 3) : toL1 u x = u x :=
  (ae_iff_all.mp (MemLp.coeFn_toLp (memLp_fin3 u 1))) x

private theorem integral_count_fin3 (φ : Fin 3 → ℝ) :
    ∫ x, φ x ∂μ3 = φ 0 + φ 1 + φ 2 := by
  rw [integral_count]
  simp [Fin.sum_univ_three, add_assoc]

private theorem norm_L1_fin3 (f : Lp ℝ 1 μ3) :
    ‖f‖ = |f 0| + |f 1| + |f 2| := by
  rw [L1.norm_eq_integral_norm]
  simp_rw [Real.norm_eq_abs]
  exact integral_count_fin3 (fun x => |f x|)

private theorem neg_main : ¬ (type_of% @OMA.S_mo_211871.main) := by
  intro hmain
  let P : Lp ℝ 1 μ3 →ₗ[ℝ] Lp ℝ 1 μ3 :=
    { toFun := fun f => toL1 (fun x => f (x + 1))
      map_add' := by
        intro f g
        apply Lp.ext
        have hall := ae_iff_all.mp (Lp.coeFn_add f g)
        have hrhs := ae_iff_all.mp
          (Lp.coeFn_add (toL1 (fun x => f (x + 1))) (toL1 (fun x => g (x + 1))))
        rw [ae_iff_all]
        intro x
        rw [toL1_apply, hrhs x, Pi.add_apply, toL1_apply, toL1_apply, hall (x + 1), Pi.add_apply]
      map_smul' := by
        intro c f
        apply Lp.ext
        have hall := ae_iff_all.mp (Lp.coeFn_smul c f)
        have hrhs := ae_iff_all.mp (Lp.coeFn_smul c (toL1 (fun x => f (x + 1))))
        rw [ae_iff_all]
        intro x
        simp only [RingHom.id_apply, toL1_apply, hrhs x, Pi.smul_apply, smul_eq_mul, hall (x + 1)] }
  have hP_apply : ∀ (f : Lp ℝ 1 μ3) (x : Fin 3), (P f) x = f (x + 1) :=
    fun f x => toL1_apply (fun y => f (y + 1)) x
  have hP_nonneg : ∀ f : Lp ℝ 1 μ3, 0 ≤ f → 0 ≤ P f := by
    intro f hf
    rw [← Lp.coeFn_le] at hf ⊢
    have h0f := ae_le_iff_all.mp hf
    have hzero : ∀ x : Fin 3, (0 : Lp ℝ 1 μ3) x = 0 :=
      ae_iff_all.mp (Lp.coeFn_zero ℝ 1 μ3)
    rw [ae_le_iff_all]
    intro x
    rw [hzero, hP_apply]
    have := h0f (x + 1)
    rwa [hzero] at this
  have h01_fin : (0 : Fin 3) + 1 = 1 := rfl
  have h11_fin : (1 : Fin 3) + 1 = 2 := rfl
  have h21_fin : (2 : Fin 3) + 1 = 0 := rfl
  have hP_norm_all : ∀ f : Lp ℝ 1 μ3, ‖P f‖ = ‖f‖ := by
    intro f
    rw [norm_L1_fin3, norm_L1_fin3, hP_apply, hP_apply, hP_apply, h01_fin, h11_fin, h21_fin]
    ring
  let e0 : Fin 3 → ℝ := fun i => if i = 0 then 1 else 0
  let e1 : Fin 3 → ℝ := fun i => if i = 1 then 1 else 0
  have h20_ne : (2 : Fin 3) ≠ 0 := by decide
  have h10_ne : (1 : Fin 3) ≠ 0 := by decide
  have h21_ne : (2 : Fin 3) ≠ 1 := by decide
  have h01_ne : (0 : Fin 3) ≠ 1 := by decide
  have hP_ergodic : ∀ h : Lp ℝ ⊤ μ3,
      (∀ f : Lp ℝ 1 μ3, ∫ x, P f x * h x ∂μ3 = ∫ x, f x * h x ∂μ3) →
      ∃ c : ℝ, h =ᵐ[μ3] fun _ => c := by
    intro h hadj
    have h20 : h 2 = h 0 := by
      have heq := hadj (toL1 e0)
      rw [integral_count_fin3, integral_count_fin3] at heq
      simp only [hP_apply, toL1_apply, h01_fin, h11_fin, h21_fin, e0, h20_ne, h10_ne, ↓reduceIte,
        one_mul, zero_mul, add_zero, zero_add] at heq
      exact heq
    have h01 : h 0 = h 1 := by
      have heq := hadj (toL1 e1)
      rw [integral_count_fin3, integral_count_fin3] at heq
      simp only [hP_apply, toL1_apply, h01_fin, h11_fin, h21_fin, e1, h21_ne, h01_ne, ↓reduceIte,
        one_mul, zero_mul, add_zero, zero_add] at heq
      exact heq
    refine ⟨h 0, ae_iff_all.mpr fun x => ?_⟩
    fin_cases x
    · rfl
    · exact h01.symm
    · exact h20
  let g : Lp ℝ 1 μ3 := toL1 (fun _ => (1 / 3 : ℝ))
  have hg_nonneg : 0 ≤ g := by
    rw [← Lp.coeFn_le, ae_le_iff_all]
    have hzero : ∀ x : Fin 3, (0 : Lp ℝ 1 μ3) x = 0 :=
      ae_iff_all.mp (Lp.coeFn_zero ℝ 1 μ3)
    intro x
    rw [hzero, toL1_apply]
    norm_num
  have hg_norm : ‖g‖ = 1 := by
    rw [norm_L1_fin3, toL1_apply, toL1_apply, toL1_apply]
    norm_num
  have hg_inv : P g = g := by
    apply Lp.ext
    rw [ae_iff_all]
    intro x
    rw [hP_apply, toL1_apply, toL1_apply]
  let f0 : Lp ℝ 1 μ3 := toL1 e0
  have hf0_nonneg : 0 ≤ f0 := by
    rw [← Lp.coeFn_le, ae_le_iff_all]
    have hzero : ∀ x : Fin 3, (0 : Lp ℝ 1 μ3) x = 0 :=
      ae_iff_all.mp (Lp.coeFn_zero ℝ 1 μ3)
    intro x
    rw [hzero, toL1_apply]
    fin_cases x <;> simp [e0]
  have hf0_norm : ‖f0‖ = 1 := by
    rw [norm_L1_fin3, toL1_apply, toL1_apply, toL1_apply]
    simp [e0]
  have htend := hmain (Fin 3) μ3 P hP_nonneg (fun f _ => hP_norm_all f) hP_ergodic
      g hg_nonneg hg_norm hg_inv f0 hf0_nonneg hf0_norm
  have hconst : ∀ n : ℕ, ‖(P ^ n) f0 - g‖ = 4 / 3 := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, Module.End.one_apply]
      have hsub := ae_iff_all.mp (Lp.coeFn_sub f0 g)
      rw [norm_L1_fin3, hsub 0, hsub 1, hsub 2]
      simp only [Pi.sub_apply, f0, g, toL1_apply, e0, h20_ne, ↓reduceIte]
      norm_num
    | succ n ih =>
      have hpow : (P ^ (n + 1)) f0 = P ((P ^ n) f0) := by
        rw [pow_succ', Module.End.mul_apply]
      rw [hpow]
      nth_rw 1 [← hg_inv]
      rw [← map_sub, hP_norm_all, ih]
  have h43 : (4 / 3 : ℝ) = 0 := by
    have htend' : Tendsto (fun _ : ℕ => (4 / 3 : ℝ)) atTop (𝓝 0) :=
      htend.congr (fun n => hconst n)
    exact tendsto_nhds_unique (tendsto_const_nhds (x := (4 / 3 : ℝ))) htend'
  norm_num at h43

end OMA.P_mo_211871

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211871.main) := OMA.P_mo_211871.neg_main