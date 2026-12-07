import OMAStatements.S_mo_203472

/-!
# Proof of MathOverflow 203472

We prove that for every unbounded Delzant polygon `P ⊆ ℝ²` with `d` facets, the real part of
Guillemin's canonical Kahler metric on the non-compact toric Kahler manifold `X_P = Z_P / N_P`
is a complete Riemannian metric.

Using unimodularity at a vertex of `P`, we prove that the Delzant subtorus `N_P ⊆ (S¹)^d` is
compact and the moment-map level set `Z_P ⊆ ℂ^d` is closed. Using a `C¹` reparametrization bump
with vanishing endpoint derivatives, we establish exact length-preserving concatenation of `C¹`
curves, global `C¹` path-connectedness of `Z_P`, and uniform local `C¹` interpolation in `Z_P` via
`x(t) = (1 - s(t)²) x* + s(t)² x`. Unitary `N_P`-invariance implies `|‖z‖ - ‖w‖| ≤ d_g([z], [w])`,
confining lifts of any `d_g`-Cauchy sequence to a compact ball intersection `Z_P ∩ B̄(0, R)`, from
which a convergent subsequence converges in `d_g`.
-/

namespace MO203472Proof

open OMA.S_mo_203472 Filter Set
open scoped Topology

/-! ### 1. Unitary group structure and compactness of the Delzant subtorus `N_P` -/

private noncomputable def expPhase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

private lemma norm_expPhase (t : ℝ) : ‖expPhase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

private lemma expPhase_zero : expPhase 0 = 1 := by
  simp [expPhase]

private lemma expPhase_add (s t : ℝ) : expPhase (s + t) = expPhase s * expPhase t := by
  rw [expPhase, expPhase, expPhase, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma expPhase_neg (t : ℝ) : expPhase (-t) * expPhase t = 1 := by
  rw [← expPhase_add, neg_add_cancel, expPhase_zero]

private lemma expPhase_add_int (t : ℝ) (m : ℤ) : expPhase (t + (m : ℝ)) = expPhase t := by
  rw [expPhase_add]
  have hm : expPhase (m : ℝ) = 1 := by
    unfold expPhase
    have heq : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [heq, Complex.exp_int_mul_two_pi_mul_I]
  rw [hm, mul_one]

private lemma subtorus_one {d : ℕ} (ν : Fin d → Fin 2 → ℤ) :
    (fun _ : Fin d => (1 : ℂ)) ∈ delzantSubtorus ν :=
  ⟨0, by simp, by simp, fun _ => by simp⟩

private lemma subtorus_mul {d : ℕ} {ν : Fin d → Fin 2 → ℤ} {u v : Fin d → ℂ}
    (hu : u ∈ delzantSubtorus ν) (hv : v ∈ delzantSubtorus ν) :
    (fun i => u i * v i) ∈ delzantSubtorus ν := by
  rcases hu with ⟨α, hα0, hα1, hαu⟩
  rcases hv with ⟨β, hβ0, hβ1, hβv⟩
  refine ⟨fun i => α i + β i, ?_, ?_, fun i => ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib, hα0, hβ0, add_zero]
  · simp only [add_mul, Finset.sum_add_distrib, hα1, hβ1, add_zero]
  · dsimp only; rw [hαu i, hβv i]; exact (expPhase_add (α i) (β i)).symm

private lemma subtorus_inv {d : ℕ} {ν : Fin d → Fin 2 → ℤ} {u : Fin d → ℂ}
    (hu : u ∈ delzantSubtorus ν) :
    ∃ v ∈ delzantSubtorus ν, ∀ i : Fin d, v i * u i = 1 := by
  rcases hu with ⟨α, hα0, hα1, hαu⟩
  refine ⟨fun i => expPhase (-α i), ⟨fun i => -α i, ?_, ?_, fun _ => rfl⟩, fun i => ?_⟩
  · simp only [neg_mul, Finset.sum_neg_distrib, hα0, neg_zero]
  · simp only [neg_mul, Finset.sum_neg_distrib, hα1, neg_zero]
  · rw [hαu i]; exact expPhase_neg (α i)

private lemma subtorus_unit {d : ℕ} {ν : Fin d → Fin 2 → ℤ} {u : Fin d → ℂ}
    (hu : u ∈ delzantSubtorus ν) (i : Fin d) : ‖u i‖ = 1 := by
  rcases hu with ⟨α, -, -, hαu⟩
  rw [hαu i]; exact norm_expPhase (α i)

private lemma norm_torusAction {d : ℕ} {ν : Fin d → Fin 2 → ℤ} {u : Fin d → ℂ}
    (hu : u ∈ delzantSubtorus ν) (z : EuclideanSpace ℂ (Fin d)) :
    ‖torusAction u z‖ = ‖z‖ := by
  have hsq : ‖torusAction u z‖ ^ 2 = ‖z‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, torusAction, norm_mul, subtorus_unit hu, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma dist_torusAction {d : ℕ} {ν : Fin d → Fin 2 → ℤ} {u : Fin d → ℂ}
    (hu : u ∈ delzantSubtorus ν) (z w : EuclideanSpace ℂ (Fin d)) :
    ‖torusAction u z - torusAction u w‖ = ‖z - w‖ := by
  have heq : torusAction u z - torusAction u w = torusAction u (z - w) := by
    ext i; simp [torusAction, mul_sub]
  rw [heq, norm_torusAction hu]

private lemma torusAction_one {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) :
    torusAction (fun _ => (1 : ℂ)) z = z := by
  ext i; simp [torusAction]

private lemma torusAction_mul {d : ℕ} (u v : Fin d → ℂ) (z : EuclideanSpace ℂ (Fin d)) :
    torusAction u (torusAction v z) = torusAction (fun i => u i * v i) z := by
  ext i; simp [torusAction, mul_assoc]

private lemma torusAction_mem_levelSet {d : ℕ} {ν : Fin d → Fin 2 → ℤ} {lam : Fin d → ℝ}
    {u : Fin d → ℂ} (hu : u ∈ delzantSubtorus ν) {z : EuclideanSpace ℂ (Fin d)}
    (hz : z ∈ delzantLevelSet ν lam) : torusAction u z ∈ delzantLevelSet ν lam := by
  rcases hz with ⟨x, hx⟩
  refine ⟨x, fun i => ?_⟩
  simp [torusAction, subtorus_unit hu, hx i]

private lemma delzantOrbitRel_equiv {d : ℕ} (ν : Fin d → Fin 2 → ℤ) (lam : Fin d → ℝ) :
    Equivalence (delzantOrbitRel ν lam) := by
  refine ⟨fun z => ⟨_, subtorus_one ν, torusAction_one z.1⟩, ?_, ?_⟩
  · rintro z w ⟨u, hu, huw⟩
    obtain ⟨v, hv, hvu⟩ := subtorus_inv hu
    refine ⟨v, hv, ?_⟩
    rw [← huw, torusAction_mul]
    ext i; simp [torusAction, hvu i]
  · rintro a b c ⟨u, hu, hub⟩ ⟨v, hv, hvc⟩
    refine ⟨_, subtorus_mul hv hu, ?_⟩
    rw [← torusAction_mul, hub, hvc]

private lemma quot_eq_iff {d : ℕ} {ν : Fin d → Fin 2 → ℤ} {lam : Fin d → ℝ}
    (z w : delzantLevelSet ν lam) :
    Quot.mk (delzantOrbitRel ν lam) z = Quot.mk (delzantOrbitRel ν lam) w ↔
      delzantOrbitRel ν lam z w :=
  (delzantOrbitRel_equiv ν lam).quot_mk_eq_iff (x := z) (y := w)

/-- Compactness of the Delzant subtorus `N_P` using unimodularity `|det(ν_{i₀}, ν_{j₀})| = 1`
at any vertex of `P`. -/
private lemma isCompact_delzantSubtorus {d : ℕ} {ν : Fin d → Fin 2 → ℤ}
    (i₀ j₀ : Fin d) (hij : i₀ ≠ j₀)
    (hdet : |ν i₀ 0 * ν j₀ 1 - ν i₀ 1 * ν j₀ 0| = 1) :
    IsCompact (delzantSubtorus ν) := by
  set D : ℤ := ν i₀ 0 * ν j₀ 1 - ν i₀ 1 * ν j₀ 0
  have hD_unit : D = 1 ∨ D = -1 := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hdet
  have hD_real_abs : |(D : ℝ)| = 1 := by exact_mod_cast hdet
  have hD_ne : (D : ℝ) ≠ 0 := by intro h; rw [h, abs_zero] at hD_real_abs; norm_num at hD_real_abs
  let B : ℝ := 1 + ∑ k : Fin d, (|(ν k 0 : ℝ)| + |(ν k 1 : ℝ)|) *
    (|(ν i₀ 0 : ℝ)| + |(ν i₀ 1 : ℝ)| + |(ν j₀ 0 : ℝ)| + |(ν j₀ 1 : ℝ)|)
  let K : Set (Fin d → ℝ) :=
    {β | (∀ k : Fin d, |β k| ≤ B) ∧
      (∑ k : Fin d, β k * (ν k 0 : ℝ)) = 0 ∧
      (∑ k : Fin d, β k * (ν k 1 : ℝ)) = 0}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {β : Fin d → ℝ | ∀ k : Fin d, |β k| ≤ B} := by
      have : {β : Fin d → ℝ | ∀ k : Fin d, |β k| ≤ B} = ⋂ k : Fin d, {β | |β k| ≤ B} := by
        ext β; simp
      rw [this]
      exact isClosed_iInter fun k =>
        isClosed_le (continuous_abs.comp (continuous_apply k)) continuous_const
    refine h1.inter
      ((isClosed_eq (continuous_finsetSum _ fun k _ =>
          (continuous_apply k).mul continuous_const) continuous_const).inter
       (isClosed_eq (continuous_finsetSum _ fun k _ =>
          (continuous_apply k).mul continuous_const) continuous_const))
  have hK_compact : IsCompact K := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin d => Set.Icc (-B) B) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    refine hbox.of_isClosed_subset hK_closed fun β hβ k _ => abs_le.mp (hβ.1 k)
  let Φ : (Fin d → ℝ) → (Fin d → ℂ) := fun β k => expPhase (β k)
  have hΦ_cont : Continuous Φ := continuous_pi fun k => by
    unfold Φ expPhase
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp ((continuous_const.mul (continuous_apply k)))).mul
        continuous_const)
  suffices heq : delzantSubtorus ν = Φ '' K by
    rw [heq]; exact hK_compact.image hΦ_cont
  ext u; constructor
  · rintro ⟨α, hα0, hα1, hαu⟩
    -- Shift `α k` by `-⌊α k⌋` for `k ∉ {i₀, j₀}`, and solve uniquely for `m_{i₀}, m_{j₀} ∈ ℤ`.
    let S0 : ℤ := ∑ k ∈ Finset.univ.filter (fun k => k ≠ i₀ ∧ k ≠ j₀), (-⌊α k⌋) * ν k 0
    let S1 : ℤ := ∑ k ∈ Finset.univ.filter (fun k => k ≠ i₀ ∧ k ≠ j₀), (-⌊α k⌋) * ν k 1
    let mi : ℤ := -D * (S0 * ν j₀ 1 - S1 * ν j₀ 0)
    let mj : ℤ := -D * (ν i₀ 0 * S1 - ν i₀ 1 * S0)
    have hD2 : D * D = 1 := by rcases hD_unit with h | h <;> rw [h] <;> rfl
    have hm0 : mi * ν i₀ 0 + mj * ν j₀ 0 + S0 = 0 := by
      have : mi * ν i₀ 0 + mj * ν j₀ 0 = -(D * D) * S0 := by
        simp only [mi, mj, D]; ring
      rw [this, hD2]; ring
    have hm1 : mi * ν i₀ 1 + mj * ν j₀ 1 + S1 = 0 := by
      have : mi * ν i₀ 1 + mj * ν j₀ 1 = -(D * D) * S1 := by
        simp only [mi, mj, D]; ring
      rw [this, hD2]; ring
    let m : Fin d → ℤ := fun k => if k = i₀ then mi else if k = j₀ then mj else -⌊α k⌋
    let β : Fin d → ℝ := fun k => α k + (m k : ℝ)
    let rest := Finset.univ.filter (fun k : Fin d => k ≠ i₀ ∧ k ≠ j₀)
    have hsum_split : ∀ f : Fin d → ℝ,
        ∑ k : Fin d, f k = f i₀ + f j₀ + ∑ k ∈ rest, f k := fun f => by
      have h1 : Finset.univ = insert i₀ (insert j₀ rest) := by
        ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, rest, true_and,
          true_iff]
        tauto
      have hi : i₀ ∉ insert j₀ rest := by simp [rest, hij]
      have hj : j₀ ∉ rest := by simp [rest]
      rw [h1, Finset.sum_insert hi, Finset.sum_insert hj, add_assoc]
    have hmsum0 : ∑ k : Fin d, (m k : ℝ) * (ν k 0 : ℝ) = 0 := by
      rw [hsum_split]
      have hmi : m i₀ = mi := by simp [m]
      have hmj : m j₀ = mj := by simp [m, hij.symm]
      have hr : ∑ k ∈ rest, (m k : ℝ) * (ν k 0 : ℝ) = (S0 : ℝ) := by
        simp only [S0, Int.cast_sum, Int.cast_mul, rest]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp [m, hk.1, hk.2]
      rw [hmi, hmj, hr]; exact_mod_cast hm0
    have hmsum1 : ∑ k : Fin d, (m k : ℝ) * (ν k 1 : ℝ) = 0 := by
      rw [hsum_split]
      have hmi : m i₀ = mi := by simp [m]
      have hmj : m j₀ = mj := by simp [m, hij.symm]
      have hr : ∑ k ∈ rest, (m k : ℝ) * (ν k 1 : ℝ) = (S1 : ℝ) := by
        simp only [S1, Int.cast_sum, Int.cast_mul, rest]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp [m, hk.1, hk.2]
      rw [hmi, hmj, hr]; exact_mod_cast hm1
    have hβ0 : ∑ k : Fin d, β k * (ν k 0 : ℝ) = 0 := by
      simp only [β, add_mul, Finset.sum_add_distrib, hα0, hmsum0, add_zero]
    have hβ1 : ∑ k : Fin d, β k * (ν k 1 : ℝ) = 0 := by
      simp only [β, add_mul, Finset.sum_add_distrib, hα1, hmsum1, add_zero]
    have hrest_bd : ∀ k ∈ rest, |β k| ≤ 1 := fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, rest] at hk
      simp only [β, m, hk.1, hk.2, ↓reduceIte, Int.cast_neg]
      rw [abs_of_nonneg (by linarith [Int.floor_le (α k)])]
      linarith [Int.lt_floor_add_one (α k)]
    let R0 : ℝ := ∑ k ∈ rest, β k * (ν k 0 : ℝ)
    let R1 : ℝ := ∑ k ∈ rest, β k * (ν k 1 : ℝ)
    have heq0 : β i₀ * (ν i₀ 0 : ℝ) + β j₀ * (ν j₀ 0 : ℝ) = -R0 := by
      have := hβ0; rw [hsum_split] at this; linarith
    have heq1 : β i₀ * (ν i₀ 1 : ℝ) + β j₀ * (ν j₀ 1 : ℝ) = -R1 := by
      have := hβ1; rw [hsum_split] at this; linarith
    have hC : 0 ≤ |(ν i₀ 0 : ℝ)| + |(ν i₀ 1 : ℝ)| + |(ν j₀ 0 : ℝ)| + |(ν j₀ 1 : ℝ)| := by
      positivity
    have hsum_nonneg : 0 ≤ ∑ k : Fin d, (|(ν k 0 : ℝ)| + |(ν k 1 : ℝ)|) *
        (|(ν i₀ 0 : ℝ)| + |(ν i₀ 1 : ℝ)| + |(ν j₀ 0 : ℝ)| + |(ν j₀ 1 : ℝ)|) :=
      Finset.sum_nonneg fun k _ => by positivity
    have hR_le : ∀ w0 w1 : ℝ, |w0| ≤ |(ν i₀ 0 : ℝ)| + |(ν i₀ 1 : ℝ)| +
          |(ν j₀ 0 : ℝ)| + |(ν j₀ 1 : ℝ)| →
        |w1| ≤ |(ν i₀ 0 : ℝ)| + |(ν i₀ 1 : ℝ)| + |(ν j₀ 0 : ℝ)| + |(ν j₀ 1 : ℝ)| →
        |R0 * w1 - R1 * w0| ≤ B := fun w0 w1 hw0 hw1 => by
      have hsub : |R0 * w1 - R1 * w0| ≤ |R0| * |w1| + |R1| * |w0| := by
        calc |R0 * w1 - R1 * w0| ≤ |R0 * w1| + |R1 * w0| := abs_sub _ _
          _ = |R0| * |w1| + |R1| * |w0| := by rw [abs_mul, abs_mul]
      have hR0 : |R0| ≤ ∑ k ∈ rest, |(ν k 0 : ℝ)| := by
        calc |R0| ≤ ∑ k ∈ rest, |β k * (ν k 0 : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ rest, |(ν k 0 : ℝ)| := Finset.sum_le_sum fun k hk => by
              rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hrest_bd k hk)
      have hR1 : |R1| ≤ ∑ k ∈ rest, |(ν k 1 : ℝ)| := by
        calc |R1| ≤ ∑ k ∈ rest, |β k * (ν k 1 : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ rest, |(ν k 1 : ℝ)| := Finset.sum_le_sum fun k hk => by
              rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hrest_bd k hk)
      set C := |(ν i₀ 0 : ℝ)| + |(ν i₀ 1 : ℝ)| + |(ν j₀ 0 : ℝ)| + |(ν j₀ 1 : ℝ)|
      have hstep : |R0| * |w1| + |R1| * |w0| ≤
          ∑ k ∈ rest, (|(ν k 0 : ℝ)| + |(ν k 1 : ℝ)|) * C := by
        calc |R0| * |w1| + |R1| * |w0|
            ≤ (∑ k ∈ rest, |(ν k 0 : ℝ)|) * C + (∑ k ∈ rest, |(ν k 1 : ℝ)|) * C :=
              add_le_add (mul_le_mul hR0 hw1 (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
                (mul_le_mul hR1 hw0 (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
          _ = ∑ k ∈ rest, (|(ν k 0 : ℝ)| + |(ν k 1 : ℝ)|) * C := by
              simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      have hfull : ∑ k ∈ rest, (|(ν k 0 : ℝ)| + |(ν k 1 : ℝ)|) * C ≤
          ∑ k : Fin d, (|(ν k 0 : ℝ)| + |(ν k 1 : ℝ)|) * C :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      linarith
    have hβ_bd : ∀ k : Fin d, |β k| ≤ B := fun k => by
      by_cases hki : k = i₀
      · rw [hki]
        have hcr : β i₀ * (D : ℝ) = -(R0 * (ν j₀ 1 : ℝ) - R1 * (ν j₀ 0 : ℝ)) := by
          have hDc : (D : ℝ) = (ν i₀ 0 : ℝ) * (ν j₀ 1 : ℝ) - (ν i₀ 1 : ℝ) * (ν j₀ 0 : ℝ) := by
            simp [D]
          rw [hDc]; linear_combination (ν j₀ 1 : ℝ) * heq0 - (ν j₀ 0 : ℝ) * heq1
        have habs : |β i₀| = |R0 * (ν j₀ 1 : ℝ) - R1 * (ν j₀ 0 : ℝ)| := by
          have := congrArg abs hcr
          rwa [abs_mul, hD_real_abs, mul_one, abs_neg] at this
        rw [habs]
        exact hR_le (ν j₀ 0 : ℝ) (ν j₀ 1 : ℝ)
          (by linarith [abs_nonneg (ν i₀ 0 : ℝ), abs_nonneg (ν i₀ 1 : ℝ), abs_nonneg (ν j₀ 1 : ℝ)])
          (by linarith [abs_nonneg (ν i₀ 0 : ℝ), abs_nonneg (ν i₀ 1 : ℝ), abs_nonneg (ν j₀ 0 : ℝ)])
      · by_cases hkj : k = j₀
        · rw [hkj]
          have hcr : β j₀ * (D : ℝ) = R0 * (ν i₀ 1 : ℝ) - R1 * (ν i₀ 0 : ℝ) := by
            have hDc : (D : ℝ) = (ν i₀ 0 : ℝ) * (ν j₀ 1 : ℝ) - (ν i₀ 1 : ℝ) * (ν j₀ 0 : ℝ) := by
              simp [D]
            rw [hDc]; linear_combination (ν i₀ 0 : ℝ) * heq1 - (ν i₀ 1 : ℝ) * heq0
          have habs : |β j₀| = |R0 * (ν i₀ 1 : ℝ) - R1 * (ν i₀ 0 : ℝ)| := by
            have := congrArg abs hcr
            rwa [abs_mul, hD_real_abs, mul_one] at this
          rw [habs]
          exact hR_le (ν i₀ 0 : ℝ) (ν i₀ 1 : ℝ)
            (by linarith [abs_nonneg (ν i₀ 1 : ℝ), abs_nonneg (ν j₀ 0 : ℝ), abs_nonneg (ν j₀ 1 : ℝ)])
            (by linarith [abs_nonneg (ν i₀ 0 : ℝ), abs_nonneg (ν j₀ 0 : ℝ), abs_nonneg (ν j₀ 1 : ℝ)])
        · have hk : k ∈ rest := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki, hkj⟩
          linarith [hrest_bd k hk]
    refine ⟨β, ⟨hβ_bd, hβ0, hβ1⟩, funext fun k => ?_⟩
    change expPhase (α k + (m k : ℝ)) = u k
    rw [expPhase_add_int, hαu k]; rfl
  · rintro ⟨β, ⟨-, hβ0, hβ1⟩, rfl⟩
    exact ⟨β, hβ0, hβ1, fun _ => rfl⟩

/-- Closedness of the Delzant level set `Z_P ⊆ ℂ^d`, using Cramér reconstruction of `x ∈ ℝ²`
from `(‖z i₀‖²/2 + λ_{i₀}, ‖z j₀‖²/2 + λ_{j₀})` at a vertex `{i₀, j₀}`. -/
private lemma isClosed_delzantLevelSet {d : ℕ} {ν : Fin d → Fin 2 → ℤ} (lam : Fin d → ℝ)
    (i₀ j₀ : Fin d) (hdet : |ν i₀ 0 * ν j₀ 1 - ν i₀ 1 * ν j₀ 0| = 1) :
    IsClosed (delzantLevelSet ν lam) := by
  set D : ℝ := (ν i₀ 0 : ℝ) * (ν j₀ 1 : ℝ) - (ν i₀ 1 : ℝ) * (ν j₀ 0 : ℝ)
  have hD_abs : |D| = 1 := by
    have h1 : ((|ν i₀ 0 * ν j₀ 1 - ν i₀ 1 * ν j₀ 0| : ℤ) : ℝ) = 1 := by exact_mod_cast hdet
    simpa only [D, Int.cast_abs, Int.cast_sub, Int.cast_mul] using h1
  have hD_ne : D ≠ 0 := fun h => by rw [h, abs_zero] at hD_abs; norm_num at hD_abs
  let recX : EuclideanSpace ℂ (Fin d) → Fin 2 → ℝ := fun z a =>
    let b0 := ‖z.ofLp i₀‖ ^ 2 / 2 + lam i₀
    let b1 := ‖z.ofLp j₀‖ ^ 2 / 2 + lam j₀
    if a = 0 then (b0 * (ν j₀ 1 : ℝ) - b1 * (ν i₀ 1 : ℝ)) / D
    else ((ν i₀ 0 : ℝ) * b1 - (ν j₀ 0 : ℝ) * b0) / D
  have hrec_cont : Continuous recX := by
    have hcoord : ∀ k : Fin d, Continuous (fun z : EuclideanSpace ℂ (Fin d) =>
        ‖z.ofLp k‖ ^ 2 / 2 + lam k) := fun k =>
      (((continuous_norm.comp (EuclideanSpace.proj k).continuous).pow 2).div_const 2).add
        continuous_const
    refine continuous_pi fun a => ?_
    by_cases ha : a = 0
    · simp only [recX, ha, ↓reduceIte]
      exact (((hcoord i₀).mul continuous_const).sub ((hcoord j₀).mul continuous_const)).div_const D
    · simp only [recX, ha, ↓reduceIte]
      exact (((continuous_const.mul (hcoord j₀)).sub (continuous_const.mul (hcoord i₀)))).div_const D
  have heq : delzantLevelSet ν lam =
      {z | ∀ i : Fin d, ‖z.ofLp i‖ ^ 2 / 2 = edgeAffine ν lam i (recX z)} := by
    ext z; constructor
    · rintro ⟨x, hx⟩ i
      suffices hx_eq : recX z = x by rw [hx_eq]; exact hx i
      have hb0 : ‖z.ofLp i₀‖ ^ 2 / 2 + lam i₀ = (ν i₀ 0 : ℝ) * x 0 + (ν i₀ 1 : ℝ) * x 1 := by
        have := hx i₀; unfold edgeAffine at this; linarith
      have hb1 : ‖z.ofLp j₀‖ ^ 2 / 2 + lam j₀ = (ν j₀ 0 : ℝ) * x 0 + (ν j₀ 1 : ℝ) * x 1 := by
        have := hx j₀; unfold edgeAffine at this; linarith
      funext a; fin_cases a
      · change ((‖z.ofLp i₀‖ ^ 2 / 2 + lam i₀) * (ν j₀ 1 : ℝ) -
            (‖z.ofLp j₀‖ ^ 2 / 2 + lam j₀) * (ν i₀ 1 : ℝ)) / D = x 0
        rw [hb0, hb1, div_eq_iff hD_ne]; simp only [D]; ring
      · change ((ν i₀ 0 : ℝ) * (‖z.ofLp j₀‖ ^ 2 / 2 + lam j₀) -
            (ν j₀ 0 : ℝ) * (‖z.ofLp i₀‖ ^ 2 / 2 + lam i₀)) / D = x 1
        rw [hb0, hb1, div_eq_iff hD_ne]; simp only [D]; ring
    · intro hz; exact ⟨recX z, hz⟩
  have heq2 : delzantLevelSet ν lam =
      ⋂ i : Fin d, {z | ‖z.ofLp i‖ ^ 2 / 2 = edgeAffine ν lam i (recX z)} := by
    rw [heq]; ext z; simp
  rw [heq2]
  refine isClosed_iInter fun i => isClosed_eq ?_ ?_
  · exact ((continuous_norm.comp (EuclideanSpace.proj i).continuous).pow 2).div_const 2
  · unfold edgeAffine
    exact (((continuous_const.mul ((continuous_apply 0).comp hrec_cont)).add
      (continuous_const.mul ((continuous_apply 1).comp hrec_cont))).sub continuous_const)

/-! ### 2. `C¹` curve operations: bump reparametrization, reversal, concatenation, lower bound -/

private noncomputable def bump (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 1 else 3 * s ^ 2 - 2 * s ^ 3

private noncomputable def bumpDeriv (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 0 else 6 * s * (1 - s)

private lemma bump_zero : bump 0 = 0 := by simp [bump]
private lemma bump_one : bump 1 = 1 := by norm_num [bump]

private lemma bump_mem_Icc (s : ℝ) : bump s ∈ Icc (0 : ℝ) 1 := by
  unfold bump
  split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h1 h2
    refine ⟨by nlinarith [sq_nonneg s], by nlinarith [sq_nonneg (s - 1)]⟩

private lemma bumpDeriv_nonneg (s : ℝ) : 0 ≤ bumpDeriv s := by
  unfold bumpDeriv
  split_ifs with h1 h2
  · exact le_rfl
  · exact le_rfl
  · push Not at h1 h2; nlinarith

private lemma bumpDeriv_le (s : ℝ) : bumpDeriv s ≤ 2 := by
  unfold bumpDeriv
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · nlinarith [sq_nonneg (2 * s - 1)]

private lemma hasDerivAt_bump (s : ℝ) : HasDerivAt bump (bumpDeriv s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : bump =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hs] with t ht; simp [bump, ht.le]
    have hd : bumpDeriv s = 0 := by simp [bumpDeriv, hs.le]
    rw [hd]; exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · have hd : bumpDeriv 0 = 0 := by simp [bumpDeriv]
    rw [hd, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (fun t => ?_)
      (show Tendsto (fun t : ℝ => 3 * |t| + 2 * |t| ^ 2) (𝓝[≠] 0) (𝓝 0) by
        have h0 : Tendsto (fun t : ℝ => 3 * |t| + 2 * |t| ^ 2) (𝓝 0) (𝓝 (3 * |0| + 2 * |0| ^ 2)) :=
          ((continuous_const.mul continuous_abs).add
            (continuous_const.mul (continuous_abs.pow 2))).continuousAt.tendsto
        simpa using h0.mono_left nhdsWithin_le_nhds)
    simp only [zero_add, bump_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs]
    unfold bump
    split_ifs with h1 h2
    · simp; positivity
    · have ht1 : 1 ≤ |t| := le_trans h2 (le_abs_self t)
      rw [abs_mul, abs_inv, abs_one, mul_one]
      have : |t|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
      nlinarith [sq_nonneg |t|]
    · push Not at h1 h2
      have hfac : t⁻¹ * (3 * t ^ 2 - 2 * t ^ 3) = 3 * t - 2 * t ^ 2 := by rw [inv_mul_eq_iff_eq_mul₀ h1.ne']; ring
      rw [hfac]
      calc |3 * t - 2 * t ^ 2| ≤ |3 * t| + |2 * t ^ 2| := abs_sub _ _
        _ = 3 * |t| + 2 * |t| ^ 2 := by
            simp [abs_mul, abs_pow]
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · have hev : bump =ᶠ[𝓝 s] fun t => 3 * t ^ 2 - 2 * t ^ 3 := by
        filter_upwards [lt_mem_nhds hs, gt_mem_nhds hs1] with t ht0 ht1
        simp [bump, not_le.mpr ht0, not_le.mpr ht1]
      have hd : bumpDeriv s = 6 * s * (1 - s) := by
        simp [bumpDeriv, not_le.mpr hs, not_le.mpr hs1]
      rw [hd]
      have hp : HasDerivAt (fun t : ℝ => 3 * t ^ 2 - 2 * t ^ 3) (6 * s * (1 - s)) s := by
        have h1 := ((hasDerivAt_pow 2 s).const_mul 3).sub ((hasDerivAt_pow 3 s).const_mul 2)
        have he : 6 * s * (1 - s) = 3 * ((2 : ℕ) * s ^ (2 - 1)) - 2 * ((3 : ℕ) * s ^ (3 - 1)) := by norm_num; ring
        rwa [he]
      exact hp.congr_of_eventuallyEq hev
    · have hd : bumpDeriv 1 = 0 := by simp [bumpDeriv]
      rw [hd, hasDerivAt_iff_tendsto_slope_zero]
      refine squeeze_zero_norm (fun t => ?_)
        (show Tendsto (fun t : ℝ => 3 * |t| + 2 * |t| ^ 2) (𝓝[≠] 0) (𝓝 0) by
          have h0 : Tendsto (fun t : ℝ => 3 * |t| + 2 * |t| ^ 2) (𝓝 0)
              (𝓝 (3 * |0| + 2 * |0| ^ 2)) :=
            ((continuous_const.mul continuous_abs).add
              (continuous_const.mul (continuous_abs.pow 2))).continuousAt.tendsto
          simpa using h0.mono_left nhdsWithin_le_nhds)
      simp only [bump_one, smul_eq_mul, Real.norm_eq_abs]
      unfold bump
      split_ifs with h1 h2
      · have htm : 1 ≤ |t| := by rw [abs_of_nonpos (by linarith)]; linarith
        rw [show (0 : ℝ) - 1 = -1 by norm_num, mul_neg, mul_one, abs_neg, abs_inv]
        have : |t|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ htm
        nlinarith [sq_nonneg |t|]
      · simp; positivity
      · by_cases ht0 : t = 0
        · subst ht0; simp
        · have hfac : t⁻¹ * (3 * (1 + t) ^ 2 - 2 * (1 + t) ^ 3 - 1) = -3 * t - 2 * t ^ 2 := by
            rw [inv_mul_eq_iff_eq_mul₀ ht0]; ring
          rw [hfac]
          calc |-3 * t - 2 * t ^ 2| ≤ |-3 * t| + |2 * t ^ 2| := abs_sub _ _
            _ = 3 * |t| + 2 * |t| ^ 2 := by simp [abs_mul, abs_pow]
    · have hev : bump =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
        filter_upwards [lt_mem_nhds hs1] with t ht
        simp [bump, not_le.mpr (lt_trans zero_lt_one ht), ht.le]
      have hd : bumpDeriv s = 0 := by
        simp [bumpDeriv, not_le.mpr (lt_trans zero_lt_one hs1), hs1.le]
      rw [hd]; exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev

private lemma cont_bumpDeriv : Continuous bumpDeriv := by
  have heq : bumpDeriv = fun s => max 0 (min (6 * s * (1 - s))
      (if s ≤ 0 then 0 else if 1 ≤ s then 0 else 6 * s * (1 - s))) := by
    funext s; unfold bumpDeriv
    split_ifs with h1 h2
    · simp
    · simp
    · push Not at h1 h2
      simp [max_eq_right (show (0 : ℝ) ≤ 6 * s * (1 - s) by nlinarith)]
  have heq2 : bumpDeriv = fun s => max 0 (6 * s * (1 - s)) := by
    funext s; unfold bumpDeriv
    split_ifs with h1 h2
    · symm; exact max_eq_left (by nlinarith)
    · symm; exact max_eq_left (by nlinarith)
    · push Not at h1 h2; symm; exact max_eq_right (by nlinarith)
  rw [heq2]
  exact continuous_const.max ((continuous_const.mul continuous_id).mul
    (continuous_const.sub continuous_id))

private lemma contDiff_bump : ContDiff ℝ 1 bump :=
  contDiff_one_iff_deriv.mpr ⟨fun s => (hasDerivAt_bump s).differentiableAt, by
    simpa [funext fun s => (hasDerivAt_bump s).deriv] using cont_bumpDeriv⟩

/-- Lower bound: the length of every `C¹` curve `γ : [0, 1] → ℂ^d` is at least `‖γ 1 - γ 0‖`. -/
private lemma norm_sub_le_curve_length {d : ℕ} {γ : ℝ → EuclideanSpace ℂ (Fin d)}
    (hγ : ContDiff ℝ 1 γ) :
    ‖γ 1 - γ 0‖ ≤ ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ := by
  have hcont_d : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hftc : ∫ t in (0 : ℝ)..1, deriv γ t = γ 1 - γ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hγ.differentiable one_ne_zero t).hasDerivAt)
      (hcont_d.intervalIntegrable 0 1)
  rw [← hftc]
  exact intervalIntegral.norm_integral_le_integral_norm zero_le_one

private lemma curve_length_nonneg {d : ℕ} (γ : ℝ → EuclideanSpace ℂ (Fin d)) :
    0 ≤ ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _

private lemma bddBelow_lengths {d : ℕ} (ν : Fin d → Fin 2 → ℤ) (lam : Fin d → ℝ)
    (p q : ToricKahlerManifold ν lam) :
    BddBelow (guilleminCurveLengths ν lam p q) :=
  ⟨0, by rintro _ ⟨γ, -, -, -, -, -, -, rfl⟩; exact curve_length_nonneg γ⟩

/-- `C¹` concatenation of two `C¹` curves `γ₁, γ₂` in `Z_P` with `γ₁ 1 = γ₂ 0`, preserving the
exact sum of lengths. -/
private lemma concat_curves {d : ℕ} {S : Set (EuclideanSpace ℂ (Fin d))}
    {γ₁ γ₂ : ℝ → EuclideanSpace ℂ (Fin d)}
    (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hS₁ : ∀ t ∈ Icc (0 : ℝ) 1, γ₁ t ∈ S) (hS₂ : ∀ t ∈ Icc (0 : ℝ) 1, γ₂ t ∈ S)
    (hjoin : γ₁ 1 = γ₂ 0) :
    ∃ γ : ℝ → EuclideanSpace ℂ (Fin d), ContDiff ℝ 1 γ ∧
      γ 0 = γ₁ 0 ∧ γ 1 = γ₂ 1 ∧ (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S) ∧
      (∫ t in (0 : ℝ)..1, ‖deriv γ t‖) =
        (∫ t in (0 : ℝ)..1, ‖deriv γ₁ t‖) + (∫ t in (0 : ℝ)..1, ‖deriv γ₂ t‖) := by
  let c₁ : ℝ → EuclideanSpace ℂ (Fin d) := fun t => γ₁ (bump (2 * t))
  let c₂ : ℝ → EuclideanSpace ℂ (Fin d) := fun t => γ₂ (bump (2 * t - 1))
  let γ : ℝ → EuclideanSpace ℂ (Fin d) := fun t => if t ≤ 1 / 2 then c₁ t else c₂ t
  have hc₁_deriv : ∀ t : ℝ, HasDerivAt c₁ ((2 * bumpDeriv (2 * t)) • deriv γ₁ (bump (2 * t))) t :=
    fun t => by
      have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hb : HasDerivAt (fun s => bump (2 * s)) (bumpDeriv (2 * t) * 2) t :=
        (hasDerivAt_bump (2 * t)).comp t hlin
      have hg : HasDerivAt γ₁ (deriv γ₁ (bump (2 * t))) (bump (2 * t)) :=
        (hγ₁.differentiable one_ne_zero _).hasDerivAt
      have hc := hg.scomp t hb; rwa [mul_comm (bumpDeriv (2 * t)) 2] at hc
  have hc₂_deriv : ∀ t : ℝ,
      HasDerivAt c₂ ((2 * bumpDeriv (2 * t - 1)) • deriv γ₂ (bump (2 * t - 1))) t := fun t => by
    have hlin : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t := by
      simpa only [mul_one, id_eq] using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 : ℝ)
    have hb : HasDerivAt (fun s => bump (2 * s - 1)) (bumpDeriv (2 * t - 1) * 2) t :=
      HasDerivAt.comp (h₂ := bump) (h := fun s : ℝ => 2 * s - 1) t
        (hasDerivAt_bump (2 * t - 1)) hlin
    have hg : HasDerivAt γ₂ (deriv γ₂ (bump (2 * t - 1))) (bump (2 * t - 1)) :=
      (hγ₂.differentiable one_ne_zero _).hasDerivAt
    have hc := hg.scomp t hb; rwa [mul_comm (bumpDeriv (2 * t - 1)) 2] at hc
  have hγ_eq_c₁ : ∀ t : ℝ, t ≤ 1 / 2 → γ t = c₁ t := fun t ht => if_pos ht
  have hγ_eq_c₂ : ∀ t : ℝ, 1 / 2 ≤ t → γ t = c₂ t := fun t ht => by
    by_cases he : t = 1 / 2
    · subst he
      simp only [γ, le_refl, ↓reduceIte, c₁, c₂]
      norm_num [bump_one, bump_zero, hjoin]
    · exact if_neg (not_le.mpr (lt_of_le_of_ne ht (Ne.symm he)))
  let dγ : ℝ → EuclideanSpace ℂ (Fin d) := fun t =>
    if t ≤ 1 / 2 then (2 * bumpDeriv (2 * t)) • deriv γ₁ (bump (2 * t))
    else (2 * bumpDeriv (2 * t - 1)) • deriv γ₂ (bump (2 * t - 1))
  have hγ_hd : ∀ t : ℝ, HasDerivAt γ (dγ t) t := fun t => by
    rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
    · have hev : γ =ᶠ[𝓝 t] c₁ := by
        filter_upwards [gt_mem_nhds ht] with s hs; exact if_pos hs.le
      simp only [dγ, ht.le, ↓reduceIte]
      exact (hc₁_deriv t).congr_of_eventuallyEq hev
    · have hd0 : dγ (1 / 2) = 0 := by norm_num [dγ, bumpDeriv]
      rw [hd0]
      have hL : HasDerivWithinAt γ 0 (Iic (1 / 2)) (1 / 2) := by
        have h1 : HasDerivWithinAt c₁ 0 (Iic (1 / 2)) (1 / 2) := by
          have h := (hc₁_deriv (1 / 2)).hasDerivWithinAt (s := Iic (1 / 2))
          have hb0 : bumpDeriv (2 * (1 / 2 : ℝ)) = 0 := by norm_num [bumpDeriv]
          rwa [hb0, mul_zero, zero_smul] at h
        exact h1.congr hγ_eq_c₁ (hγ_eq_c₁ _ le_rfl)
      have hR : HasDerivWithinAt γ 0 (Ici (1 / 2)) (1 / 2) := by
        have h2 : HasDerivWithinAt c₂ 0 (Ici (1 / 2)) (1 / 2) := by
          have h := (hc₂_deriv (1 / 2)).hasDerivWithinAt (s := Ici (1 / 2))
          have hb0 : bumpDeriv (2 * (1 / 2 : ℝ) - 1) = 0 := by norm_num [bumpDeriv]
          rwa [hb0, mul_zero, zero_smul] at h
        exact h2.congr hγ_eq_c₂ (hγ_eq_c₂ _ le_rfl)
      have hsplit : ({(1 / 2 : ℝ)}ᶜ : Set ℝ) = (Iic (1 / 2) \ {1 / 2}) ∪ (Ici (1 / 2) \ {1 / 2}) := by
        ext s; simp only [mem_compl_iff, mem_singleton_iff, mem_union, Set.mem_sdiff, mem_Iic, mem_Ici]
        exact ⟨fun h => (le_total s (1 / 2)).imp (fun hle => ⟨hle, h⟩) (fun hge => ⟨hge, h⟩),
               fun h => h.elim And.right And.right⟩
      rw [hasDerivAt_iff_tendsto_slope, hsplit, nhdsWithin_union, tendsto_sup]
      exact ⟨hasDerivWithinAt_iff_tendsto_slope.mp hL, hasDerivWithinAt_iff_tendsto_slope.mp hR⟩
    · have hev : γ =ᶠ[𝓝 t] c₂ := by
        filter_upwards [lt_mem_nhds ht] with s hs; exact if_neg (not_le.mpr hs)
      simp only [dγ, not_le.mpr ht, ↓reduceIte]
      exact (hc₂_deriv t).congr_of_eventuallyEq hev
  have hdγ_cont : Continuous dγ := by
    refine Continuous.if_le ?_ ?_ continuous_id continuous_const (fun t ht => ?_)
    · exact (continuous_const.mul (cont_bumpDeriv.comp (continuous_const.mul continuous_id))).smul
        ((hγ₁.continuous_deriv le_rfl).comp (contDiff_bump.continuous.comp
          (continuous_const.mul continuous_id)))
    · exact (continuous_const.mul (cont_bumpDeriv.comp
        ((continuous_const.mul continuous_id).sub continuous_const))).smul
        ((hγ₂.continuous_deriv le_rfl).comp (contDiff_bump.continuous.comp
          ((continuous_const.mul continuous_id).sub continuous_const)))
    · subst ht; norm_num [bumpDeriv]
  have hγ_cd : ContDiff ℝ 1 γ := contDiff_one_iff_deriv.mpr
    ⟨fun t => (hγ_hd t).differentiableAt, by
      simpa [funext fun t => (hγ_hd t).deriv] using hdγ_cont⟩
  refine ⟨γ, hγ_cd, by norm_num [γ, c₁, bump_zero], by norm_num [γ, c₂, bump_one], ?_, ?_⟩
  · intro t _
    unfold γ; split_ifs
    · exact hS₁ _ (bump_mem_Icc _)
    · exact hS₂ _ (bump_mem_Icc _)
  · have hder_eq : ∀ t : ℝ, ‖deriv γ t‖ = ‖dγ t‖ := fun t => by rw [(hγ_hd t).deriv]
    have hint : Continuous fun t => ‖deriv γ t‖ := continuous_norm.comp (hγ_cd.continuous_deriv le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint.intervalIntegrable 0 (1 / 2)) (hint.intervalIntegrable (1 / 2) 1)]
    congr 1
    · have hcongr : ∫ t in (0 : ℝ)..(1 / 2), ‖deriv γ t‖ =
          ∫ t in (0 : ℝ)..(1 / 2),
            ‖deriv γ₁ (bump (2 * t))‖ * (bumpDeriv (2 * t) * 2) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
        rw [hder_eq]; simp only [dγ, ht.2, ↓reduceIte, norm_smul, Real.norm_eq_abs]
        rw [abs_of_nonneg (mul_nonneg zero_le_two (bumpDeriv_nonneg _))]; ring
      rw [hcongr]
      have hsub := intervalIntegral.integral_comp_mul_deriv
        (f := fun s : ℝ => bump (2 * s)) (f' := fun s : ℝ => bumpDeriv (2 * s) * 2)
        (g := fun u : ℝ => ‖deriv γ₁ u‖) (a := 0) (b := 1 / 2)
        (fun s _ => HasDerivAt.comp (h₂ := bump) (h := fun r : ℝ => 2 * r) s
          (hasDerivAt_bump (2 * s)) (by simpa only [mul_one, id_eq] using (hasDerivAt_id s).const_mul (2 : ℝ)))
        ((cont_bumpDeriv.comp (continuous_const.mul continuous_id)).mul continuous_const).continuousOn
        (continuous_norm.comp (hγ₁.continuous_deriv le_rfl))
      have hb0 : bump (2 * (0 : ℝ)) = 0 := by norm_num [bump_zero]
      have hb1 : bump (2 * (1 / 2 : ℝ)) = 1 := by norm_num [bump_one]
      simpa only [Function.comp_apply, hb0, hb1] using hsub
    · have hcongr : ∫ t in (1 / 2 : ℝ)..1, ‖deriv γ t‖ =
          ∫ t in (1 / 2 : ℝ)..1,
            ‖deriv γ₂ (bump (2 * t - 1))‖ * (bumpDeriv (2 * t - 1) * 2) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
        rw [hder_eq]
        by_cases he : t = 1 / 2
        · subst he; norm_num [dγ, bumpDeriv]
        · have hgt : ¬ t ≤ 1 / 2 := not_le.mpr (lt_of_le_of_ne ht.1 (Ne.symm he))
          simp only [dγ, hgt, ↓reduceIte, norm_smul, Real.norm_eq_abs]
          rw [abs_of_nonneg (mul_nonneg zero_le_two (bumpDeriv_nonneg _))]; ring
      rw [hcongr]
      have hsub := intervalIntegral.integral_comp_mul_deriv
        (f := fun s : ℝ => bump (2 * s - 1)) (f' := fun s : ℝ => bumpDeriv (2 * s - 1) * 2)
        (g := fun u : ℝ => ‖deriv γ₂ u‖) (a := 1 / 2) (b := 1)
        (fun s _ => HasDerivAt.comp (h₂ := bump) (h := fun r : ℝ => 2 * r - 1) s
          (hasDerivAt_bump (2 * s - 1))
          (by simpa only [mul_one, id_eq] using ((hasDerivAt_id s).const_mul (2 : ℝ)).sub_const (1 : ℝ)))
        ((cont_bumpDeriv.comp ((continuous_const.mul continuous_id).sub continuous_const)).mul
          continuous_const).continuousOn
        (continuous_norm.comp (hγ₂.continuous_deriv le_rfl))
      have hb0 : bump (2 * (1 / 2 : ℝ) - 1) = 0 := by norm_num [bump_zero]
      have hb1 : bump (2 * (1 : ℝ) - 1) = 1 := by norm_num [bump_one]
      simpa only [Function.comp_apply, hb0, hb1] using hsub

/-- Reversing a `C¹` curve `γ` preserves its length. -/
private lemma reverse_curve {d : ℕ} {S : Set (EuclideanSpace ℂ (Fin d))}
    {γ : ℝ → EuclideanSpace ℂ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S) :
    let γr : ℝ → EuclideanSpace ℂ (Fin d) := fun t => γ (1 - t)
    ContDiff ℝ 1 γr ∧ γr 0 = γ 1 ∧ γr 1 = γ 0 ∧ (∀ t ∈ Icc (0 : ℝ) 1, γr t ∈ S) ∧
      (∫ t in (0 : ℝ)..1, ‖deriv γr t‖) = ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ := by
  intro γr
  refine ⟨hγ.comp (contDiff_const.sub contDiff_id), by simp [γr], by simp [γr],
    fun t ht => hS (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
  have hder : ∀ t : ℝ, ‖deriv γr t‖ = ‖deriv γ (1 - t)‖ := fun t => by
    have h1m : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hd : HasDerivAt γr ((-1 : ℝ) • deriv γ (1 - t)) t :=
      ((hγ.differentiable one_ne_zero (1 - t)).hasDerivAt).scomp t h1m
    rw [hd.deriv, norm_smul]; simp
  simp_rw [hder]
  simpa using intervalIntegral.integral_comp_sub_left (fun u => ‖deriv γ u‖) (1 : ℝ) (a := 0) (b := 1)

/-! ### 3. Global path-connectedness and local small-length curves in `Z_P` -/

private lemma affine_convex_comb {d : ℕ} (ν : Fin d → Fin 2 → ℤ) (lam : Fin d → ℝ)
    (i : Fin d) (x y : Fin 2 → ℝ) (s : ℝ) :
    edgeAffine ν lam i (fun a => (1 - s) * x a + s * y a) =
      (1 - s) * edgeAffine ν lam i x + s * edgeAffine ν lam i y := by
  unfold edgeAffine; ring

/-- Global `C¹` curve in `Z_P` joining any `z ∈ Z_P` to an interior point `z⁰ ∈ Z_P` with positive
real coordinates `z⁰_i = √(2 ℓ_i(x⁰))`. -/
private lemma exists_curve_to_base {d : ℕ} {ν : Fin d → Fin 2 → ℤ} {lam : Fin d → ℝ}
    {x₀ : Fin 2 → ℝ} (hx₀ : ∀ i : Fin d, 0 < edgeAffine ν lam i x₀)
    (z : EuclideanSpace ℂ (Fin d)) (hz : z ∈ delzantLevelSet ν lam) :
    let z₀ : EuclideanSpace ℂ (Fin d) :=
      WithLp.toLp 2 (fun i => ((Real.sqrt (2 * edgeAffine ν lam i x₀) : ℝ) : ℂ))
    z₀ ∈ delzantLevelSet ν lam ∧
      ∃ γ : ℝ → EuclideanSpace ℂ (Fin d), ContDiff ℝ 1 γ ∧
        γ 0 = z ∧ γ 1 = z₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ delzantLevelSet ν lam := by
  intro z₀
  have hz₀ : z₀ ∈ delzantLevelSet ν lam := ⟨x₀, fun i => by
    have hnn : 0 ≤ 2 * edgeAffine ν lam i x₀ := by linarith [hx₀ i]
    change ‖((Real.sqrt (2 * edgeAffine ν lam i x₀) : ℝ) : ℂ)‖ ^ 2 / 2 = _
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hnn]
    ring⟩
  rcases hz with ⟨x, hx⟩
  let coord : Fin d → ℝ → ℂ := fun i t =>
    let s := bump t
    if z.ofLp i = 0 then
      (((s * Real.sqrt (2 * edgeAffine ν lam i x₀)) : ℝ) : ℂ)
    else
      let rad := Real.sqrt ((1 - s ^ 2) * ‖z.ofLp i‖ ^ 2 + s ^ 2 * (2 * edgeAffine ν lam i x₀))
      ((rad : ℝ) : ℂ) * Complex.exp ((((1 - s) * Complex.arg (z.ofLp i) : ℝ) : ℂ) * Complex.I)
  let γ : ℝ → EuclideanSpace ℂ (Fin d) := fun t => WithLp.toLp 2 (fun i => coord i t)
  have hcoord_cd : ∀ i : Fin d, ContDiff ℝ 1 (coord i) := fun i => by
    by_cases hzi : z.ofLp i = 0
    · have heq : coord i = fun t =>
          (((bump t * Real.sqrt (2 * edgeAffine ν lam i x₀)) : ℝ) : ℂ) :=
        funext fun t => by simp [coord, hzi]
      rw [heq]
      exact Complex.ofRealCLM.contDiff.comp (contDiff_bump.mul contDiff_const)
    · have heq : coord i = fun t =>
          ((Real.sqrt ((1 - bump t ^ 2) * ‖z.ofLp i‖ ^ 2 +
              bump t ^ 2 * (2 * edgeAffine ν lam i x₀)) : ℝ) : ℂ) *
            Complex.exp ((((1 - bump t) * Complex.arg (z.ofLp i) : ℝ) : ℂ) * Complex.I) :=
        funext fun t => by simp [coord, hzi]
      rw [heq]
      have hpos : ∀ t : ℝ, (1 - bump t ^ 2) * ‖z.ofLp i‖ ^ 2 +
          bump t ^ 2 * (2 * edgeAffine ν lam i x₀) ≠ 0 := fun t => by
        have hb := bump_mem_Icc t
        have hs2_le : bump t ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
        have h1 : 0 < ‖z.ofLp i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hzi)
        have h2 : 0 < 2 * edgeAffine ν lam i x₀ := by linarith [hx₀ i]
        by_cases hs0 : bump t = 0
        · simp [hs0, h1.ne']
        · have hs2_pos : 0 < bump t ^ 2 := sq_pos_of_ne_zero hs0
          have hpos_sum : 0 < (1 - bump t ^ 2) * ‖z.ofLp i‖ ^ 2 +
              bump t ^ 2 * (2 * edgeAffine ν lam i x₀) :=
            add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h1.le) (mul_pos hs2_pos h2)
          exact hpos_sum.ne'
      have hrad : ContDiff ℝ 1 (fun t => Real.sqrt ((1 - bump t ^ 2) * ‖z.ofLp i‖ ^ 2 +
          bump t ^ 2 * (2 * edgeAffine ν lam i x₀))) :=
        ((contDiff_const.sub (contDiff_bump.pow 2)).mul contDiff_const |>.add
          ((contDiff_bump.pow 2).mul contDiff_const)).sqrt hpos
      have hexp : ContDiff ℝ 1 (fun t =>
          Complex.exp ((((1 - bump t) * Complex.arg (z.ofLp i) : ℝ) : ℂ) * Complex.I)) :=
        Complex.contDiff_exp.comp
          ((Complex.ofRealCLM.contDiff.comp
            ((contDiff_const.sub contDiff_bump).mul contDiff_const)).mul contDiff_const)
      exact (Complex.ofRealCLM.contDiff.comp hrad).mul hexp
  have hγ_cd : ContDiff ℝ 1 γ :=
    (EuclideanSpace.equiv (Fin d) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
      |>.contDiff.comp (contDiff_pi.mpr hcoord_cd)
  refine ⟨hz₀, γ, hγ_cd, ?_, ?_, ?_⟩
  · ext i
    change coord i 0 = z.ofLp i
    by_cases hzi : z.ofLp i = 0
    · simp [coord, hzi, bump_zero]
    · simp only [coord, hzi, ↓reduceIte, bump_zero]
      rw [show (1 - (0 : ℝ) ^ 2) * ‖z.ofLp i‖ ^ 2 + 0 ^ 2 * (2 * edgeAffine ν lam i x₀) =
            ‖z.ofLp i‖ ^ 2 by ring,
          Real.sqrt_sq (norm_nonneg _), show (1 - (0 : ℝ)) = 1 by ring, one_mul]
      exact Complex.norm_mul_exp_arg_mul_I (z.ofLp i)
  · ext i
    change coord i 1 = z₀.ofLp i
    by_cases hzi : z.ofLp i = 0
    · simp only [coord, hzi, ↓reduceIte, bump_one, one_mul]; rfl
    · simp only [coord, hzi, ↓reduceIte, bump_one, one_pow, sub_self, zero_mul, one_mul, zero_add,
        Complex.ofReal_zero, Complex.exp_zero, mul_one]; rfl
  · intro t _
    let s := bump t
    refine ⟨fun a => (1 - s ^ 2) * x a + s ^ 2 * x₀ a, fun i => ?_⟩
    rw [affine_convex_comb]
    change ‖coord i t‖ ^ 2 / 2 = _
    by_cases hzi : z.ofLp i = 0
    · have hxi : edgeAffine ν lam i x = 0 := by have := hx i; simp [hzi] at this; linarith
      have hnn : 0 ≤ 2 * edgeAffine ν lam i x₀ := by linarith [hx₀ i]
      simp only [coord, hzi, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs, Real.sq_sqrt hnn, hxi]
      ring
    · have hb := bump_mem_Icc t
      have hnn : 0 ≤ (1 - s ^ 2) * ‖z.ofLp i‖ ^ 2 + s ^ 2 * (2 * edgeAffine ν lam i x₀) := by
        have : s ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
        nlinarith [sq_nonneg ‖z.ofLp i‖, hx₀ i]
      have hnc : ‖coord i t‖ = Real.sqrt ((1 - s ^ 2) * ‖z.ofLp i‖ ^ 2 +
          s ^ 2 * (2 * edgeAffine ν lam i x₀)) := by
        simp only [coord, hzi, ↓reduceIte, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        rfl
      rw [hnc, Real.sq_sqrt hnn, show ‖z.ofLp i‖ ^ 2 = 2 * edgeAffine ν lam i x by linarith [hx i]]
      ring

/-- Coordinatewise derivative bound for a `C¹` curve in `EuclideanSpace ℂ (Fin d)`. -/
private lemma euclid_curve_length_le {d : ℕ} (coord : Fin d → ℝ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ∀ i : Fin d, ContDiff ℝ 1 (coord i))
    (hbd : ∀ (i : Fin d) (t : ℝ), ‖deriv (coord i) t‖ ≤ M) :
    let γ : ℝ → EuclideanSpace ℂ (Fin d) := fun t => WithLp.toLp 2 (fun i => coord i t)
    ContDiff ℝ 1 γ ∧ (∫ t in (0 : ℝ)..1, ‖deriv γ t‖) ≤ (d : ℝ) * M := by
  intro γ
  let toEuc : (Fin d → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
    (WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).symm.toLinearMap.restrictScalars ℝ
      |>.toContinuousLinearMap
  have hγ_cd : ContDiff ℝ 1 γ := toEuc.contDiff.comp (contDiff_pi.mpr hcd)
  refine ⟨hγ_cd, ?_⟩
  have hnorm_le : ∀ t : ℝ, ‖deriv γ t‖ ≤ (d : ℝ) * M := fun t => by
    have hd_pi : HasDerivAt (fun s i => coord i s) (fun i => deriv (coord i) t) t :=
      hasDerivAt_pi.mpr fun i => ((hcd i).differentiable one_ne_zero t).hasDerivAt
    have hd_γ : HasDerivAt γ (toEuc (fun i => deriv (coord i) t)) t :=
      toEuc.hasFDerivAt.comp_hasDerivAt t hd_pi
    rw [hd_γ.deriv]
    calc ‖toEuc (fun i => deriv (coord i) t)‖
        ≤ ∑ i : Fin d, ‖deriv (coord i) t‖ := by
            refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
            rw [EuclideanSpace.norm_sq_eq]
            exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
      _ ≤ ∑ _i : Fin d, M := Finset.sum_le_sum fun i _ => hbd i t
      _ = (d : ℝ) * M := by simp
  calc (∫ t in (0 : ℝ)..1, ‖deriv γ t‖)
      ≤ ∫ _t in (0 : ℝ)..1, (d : ℝ) * M :=
        intervalIntegral.integral_mono_on zero_le_one
          ((continuous_norm.comp (hγ_cd.continuous_deriv le_rfl)).intervalIntegrable 0 1)
          intervalIntegrable_const (fun t _ => hnorm_le t)
    _ = (d : ℝ) * M := by simp

/-- For two unit complex numbers `w₁, w₂` with `‖w₂ - w₁‖ ≤ 1`, writing `θ = arg(w₂ * w₁⁻¹)` gives
`w₁ * exp(i θ) = w₂` and `|θ| ≤ 2 * ‖w₂ - w₁‖`. -/
private lemma unit_phase_bound {w₁ w₂ : ℂ} (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1)
    (hdist : ‖w₂ - w₁‖ ≤ 1) :
    let θ := Complex.arg (w₂ * w₁⁻¹)
    w₁ * Complex.exp (((θ : ℝ) : ℂ) * Complex.I) = w₂ ∧ |θ| ≤ 2 * ‖w₂ - w₁‖ := by
  intro θ
  have hw₁_ne : w₁ ≠ 0 := fun h => by simp [h] at hw₁
  set q : ℂ := w₂ * w₁⁻¹
  have hq_norm : ‖q‖ = 1 := by simp [q, hw₁, hw₂]
  have hq_exp : Complex.exp (((θ : ℝ) : ℂ) * Complex.I) = q := by
    have := Complex.norm_mul_exp_arg_mul_I q
    simpa [θ, hq_norm] using this
  have hprod : w₁ * Complex.exp (((θ : ℝ) : ℂ) * Complex.I) = w₂ := by
    rw [hq_exp]; simp only [q]; rw [mul_comm w₂, ← mul_assoc, mul_inv_cancel₀ hw₁_ne, one_mul]
  have hq_dist : ‖q - 1‖ = ‖w₂ - w₁‖ := by
    have : q - 1 = (w₂ - w₁) * w₁⁻¹ := by simp [q, sub_mul, mul_inv_cancel₀ hw₁_ne]
    rw [this, norm_mul, norm_inv, hw₁, inv_one, mul_one]
  have hq_sq : (q.re - 1) ^ 2 + q.im ^ 2 ≤ 1 := by
    have h1 : ‖q - 1‖ ^ 2 ≤ 1 := by rw [hq_dist]; nlinarith [norm_nonneg (w₂ - w₁)]
    have h2 : ‖q - 1‖ ^ 2 = (q.re - 1) ^ 2 + q.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    linarith
  have hq_unit : q.re ^ 2 + q.im ^ 2 = 1 := by
    have h2 : ‖q‖ ^ 2 = q.re ^ 2 + q.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    rw [hq_norm] at h2; linarith
  have hcos : 1 / 2 ≤ Real.cos θ := by
    have hre : q.re = Real.cos θ := by
      have := congrArg Complex.re hq_exp.symm
      simpa [Complex.exp_ofReal_mul_I_re] using this
    linarith
  have hsin_eq : |Real.sin θ| = |q.im| := by
    have him : q.im = Real.sin θ := by
      have := congrArg Complex.im hq_exp.symm
      simpa [Complex.exp_ofReal_mul_I_im] using this
    rw [him]
  have hθ_pi2 : |θ| ≤ Real.pi / 2 := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have hle : -Real.pi < θ := Complex.neg_pi_lt_arg q
      have hc : Real.cos θ < 0 := by
        rw [← Real.cos_neg]
        exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
      linarith
    · by_contra hgt; push Not at hgt
      have hle : θ ≤ Real.pi := Complex.arg_le_pi q
      have hc : Real.cos θ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hgt.le (by linarith [Real.pi_pos])
      linarith
  have hsin_lb : |θ| ≤ 2 * |Real.sin θ| := by
    have hsabs : |Real.sin θ| = Real.sin |θ| := by
      rcases le_total 0 θ with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0
          (by linarith [(abs_le.mp hθ_pi2).2, Real.pi_pos]))]
      · have hsn : 0 ≤ Real.sin (-θ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [(abs_le.mp hθ_pi2).1, Real.pi_pos])
        have hsn2 : Real.sin θ ≤ 0 := by have := Real.sin_neg θ; linarith
        rw [abs_of_nonpos h0, abs_of_nonpos hsn2, Real.sin_neg]
    rw [hsabs]
    have hmul : 2 / Real.pi * |θ| ≤ Real.sin |θ| := Real.mul_le_sin (abs_nonneg θ) hθ_pi2
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    have hhalf : |θ| / 2 ≤ 2 / Real.pi * |θ| := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) Real.pi_pos]
      nlinarith [abs_nonneg θ]
    linarith
  have him_le : |q.im| ≤ ‖w₂ - w₁‖ := by
    rw [← hq_dist]; simpa using Complex.abs_im_le_norm (q - 1)
  exact ⟨hprod, by linarith [hsin_eq]⟩

/-- Local path-metric continuity in `Z_P`: for every `z* ∈ Z_P` and `ε > 0`, every sufficiently
close `z ∈ Z_P` can be joined to `z*` by a `C¹` curve in `Z_P` of length `< ε`. -/
private lemma local_short_curve {d : ℕ} {ν : Fin d → Fin 2 → ℤ} {lam : Fin d → ℝ}
    (zs : EuclideanSpace ℂ (Fin d)) (hzs : zs ∈ delzantLevelSet ν lam)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ delzantLevelSet ν lam, ‖z - zs‖ < δ →
      ∃ γ : ℝ → EuclideanSpace ℂ (Fin d), ContDiff ℝ 1 γ ∧
        γ 0 = zs ∧ γ 1 = z ∧ (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ delzantLevelSet ν lam) ∧
        (∫ t in (0 : ℝ)..1, ‖deriv γ t‖) < ε := by
  rcases hzs with ⟨xs, hxs⟩
  -- Minimum positive coordinate norm among nonzero coordinates of `zs`.
  let nz : Finset (Fin d) := Finset.univ.filter (fun i => zs.ofLp i ≠ 0)
  let rmin : ℝ := if h : nz.Nonempty then nz.inf' h (fun i => ‖zs.ofLp i‖) else 1
  have hrmin_pos : 0 < rmin := by
    unfold rmin
    split_ifs with h
    · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' h (fun i => ‖zs.ofLp i‖)
      rw [heq]; exact norm_pos_iff.mpr (Finset.mem_filter.mp hi).2
    · exact zero_lt_one
  have hrmin_le : ∀ i : Fin d, zs.ofLp i ≠ 0 → rmin ≤ ‖zs.ofLp i‖ := fun i hi => by
    have hmem : i ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    unfold rmin; rw [dif_pos ⟨i, hmem⟩]
    exact Finset.inf'_le (fun j => ‖zs.ofLp j‖) hmem
  let δ : ℝ := min (rmin / 4) (ε / (40 * ((d : ℝ) + 1)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun z hz hdist => ?_⟩
  rcases hz with ⟨x, hx⟩
  have hcoord_lt : ∀ i : Fin d, ‖z.ofLp i - zs.ofLp i‖ < δ := fun i =>
    lt_of_le_of_lt (PiLp.norm_apply_le (z - zs) i) hdist
  let θ : Fin d → ℝ := fun i =>
    if zs.ofLp i = 0 then 0
    else Complex.arg ((z.ofLp i / ((‖z.ofLp i‖ : ℝ) : ℂ)) *
      (zs.ofLp i / ((‖zs.ofLp i‖ : ℝ) : ℂ))⁻¹)
  let rad : Fin d → ℝ → ℝ := fun i t =>
    Real.sqrt ((1 - bump t ^ 2) * ‖zs.ofLp i‖ ^ 2 + bump t ^ 2 * ‖z.ofLp i‖ ^ 2)
  let coord : Fin d → ℝ → ℂ := fun i t =>
    if zs.ofLp i = 0 then ((bump t : ℝ) : ℂ) * z.ofLp i
    else ((rad i t : ℝ) : ℂ) * (zs.ofLp i / ((‖zs.ofLp i‖ : ℝ) : ℂ)) *
      Complex.exp (((bump t * θ i : ℝ) : ℂ) * Complex.I)
  let γ : ℝ → EuclideanSpace ℂ (Fin d) := fun t => WithLp.toLp 2 (fun i => coord i t)
  have hnz_facts : ∀ i : Fin d, zs.ofLp i ≠ 0 →
      let rs := ‖zs.ofLp i‖
      let rz := ‖z.ofLp i‖
      let ws := zs.ofLp i / ((rs : ℝ) : ℂ)
      let wz := z.ofLp i / ((rz : ℝ) : ℂ)
      0 < rs ∧ rs / 2 ≤ rz ∧ rz ≤ 2 * rs ∧
      ‖ws‖ = 1 ∧ ‖wz‖ = 1 ∧
      ws * Complex.exp (((θ i : ℝ) : ℂ) * Complex.I) = wz ∧
      |θ i| ≤ 4 * δ / rs ∧
      (∀ t : ℝ, rs / 2 ≤ rad i t ∧ rad i t ≤ 2 * rs) ∧
      ContDiff ℝ 1 (coord i) ∧
      (∀ t : ℝ, ‖deriv (coord i) t‖ ≤ 36 * δ) := by
    intro i hzi rs rz ws wz
    have hrs_pos : 0 < rs := norm_pos_iff.mpr hzi
    have hdiff : ‖z.ofLp i - zs.ofLp i‖ < δ := hcoord_lt i
    have hδ_rs : δ ≤ rs / 4 := le_trans (min_le_left _ _) (by linarith [hrmin_le i hzi])
    have habs_r : |rz - rs| ≤ δ := le_trans (abs_norm_sub_norm_le _ _) hdiff.le
    have hrz_lb : rs / 2 ≤ rz := by linarith [(abs_le.mp habs_r).1]
    have hrz_ub : rz ≤ 2 * rs := by linarith [(abs_le.mp habs_r).2]
    have hrz_pos : 0 < rz := by linarith
    have hws_n : ‖ws‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrs_pos.le]; exact div_self hrs_pos.ne'
    have hwz_n : ‖wz‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrz_pos.le]; exact div_self hrz_pos.ne'
    have hw_dist : ‖wz - ws‖ ≤ 2 * δ / rs := by
      have hdir : wz - ws = (z.ofLp i - zs.ofLp i) / ((rs : ℝ) : ℂ) +
          (((rs - rz) / rs : ℝ) : ℂ) * wz := by
        have h1c : ((rs : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrs_pos.ne'
        apply mul_right_cancel₀ h1c
        rw [add_mul, div_mul_cancel₀ _ h1c, sub_mul,
          show ws * ((rs : ℝ) : ℂ) = zs.ofLp i from div_mul_cancel₀ _ h1c,
          show (((rs - rz) / rs : ℝ) : ℂ) * wz * ((rs : ℝ) : ℂ) =
            (((rs - rz) : ℝ) : ℂ) * wz from by
            push_cast; rw [mul_right_comm, div_mul_cancel₀ _ h1c]]
        have h2c : ((rz : ℝ) : ℂ) * wz = z.ofLp i :=
          mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hrz_pos.ne')
        push_cast; linear_combination h2c
      have hn : ‖wz - ws‖ ≤ ‖z.ofLp i - zs.ofLp i‖ / rs + |rs - rz| / rs := by
        rw [hdir]
        refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
        · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrs_pos.le]
        · rw [norm_mul, hwz_n, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
            abs_of_pos hrs_pos]
      rw [abs_sub_comm, ← add_div] at hn
      exact le_trans hn ((div_le_div_iff_of_pos_right hrs_pos).mpr (by linarith))
    have hw_le1 : ‖wz - ws‖ ≤ 1 :=
      le_trans hw_dist ((div_le_one hrs_pos).mpr (by linarith))
    obtain ⟨hphase, hθ_bd⟩ := unit_phase_bound hws_n hwz_n hw_le1
    have hθ_eq : θ i = Complex.arg (wz * ws⁻¹) := by simp only [θ, hzi, ↓reduceIte]; rfl
    rw [← hθ_eq] at hphase hθ_bd
    have hθ_le : |θ i| ≤ 4 * δ / rs :=
      calc |θ i| ≤ 2 * ‖wz - ws‖ := hθ_bd
        _ ≤ 2 * (2 * δ / rs) := mul_le_mul_of_nonneg_left hw_dist zero_le_two
        _ = 4 * δ / rs := by ring
    let inside : ℝ → ℝ := fun t => (1 - bump t ^ 2) * rs ^ 2 + bump t ^ 2 * rz ^ 2
    have hin_bounds : ∀ t : ℝ, (rs / 2) ^ 2 ≤ inside t ∧ inside t ≤ (2 * rs) ^ 2 := fun t => by
      have hb := bump_mem_Icc t
      have hs0 : 0 ≤ bump t ^ 2 := sq_nonneg _
      have hs1 : 0 ≤ 1 - bump t ^ 2 := by nlinarith [hb.1, hb.2]
      have h1 : (rs / 2) ^ 2 ≤ rs ^ 2 := by nlinarith
      have h2 : (rs / 2) ^ 2 ≤ rz ^ 2 := by nlinarith
      have h3 : rs ^ 2 ≤ (2 * rs) ^ 2 := by nlinarith
      have h4 : rz ^ 2 ≤ (2 * rs) ^ 2 := by nlinarith
      exact ⟨by dsimp [inside]; nlinarith, by dsimp [inside]; nlinarith⟩
    have hrad_bd : ∀ t : ℝ, rs / 2 ≤ rad i t ∧ rad i t ≤ 2 * rs := fun t =>
      ⟨by rw [← Real.sqrt_sq (by linarith : 0 ≤ rs / 2)]
          exact Real.sqrt_le_sqrt (hin_bounds t).1,
       by rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * rs)]
          exact Real.sqrt_le_sqrt (hin_bounds t).2⟩
    have hin_hd : ∀ t : ℝ,
        HasDerivAt inside (2 * bump t * bumpDeriv t * (rz ^ 2 - rs ^ 2)) t := fun t => by
      have hb2 : HasDerivAt (fun s => bump s ^ 2) (2 * bump t * bumpDeriv t) t := by
        have hp := (hasDerivAt_bump t).pow 2
        have he : 2 * bump t * bumpDeriv t = (2 : ℕ) * bump t ^ (2 - 1) * bumpDeriv t := by
          norm_num
        rwa [he]
      have h1 := (hb2.const_sub (1 : ℝ)).mul_const (rs ^ 2)
      have h2 := hb2.mul_const (rz ^ 2)
      have h12 := h1.add h2
      have hval : -(2 * bump t * bumpDeriv t) * rs ^ 2 + 2 * bump t * bumpDeriv t * rz ^ 2 =
          2 * bump t * bumpDeriv t * (rz ^ 2 - rs ^ 2) := by ring
      rwa [hval] at h12
    have hrad_hd : ∀ t : ℝ, HasDerivAt (rad i)
        ((2 * bump t * bumpDeriv t * (rz ^ 2 - rs ^ 2)) / (2 * rad i t)) t := fun t =>
      (hin_hd t).sqrt (by linarith [(hin_bounds t).1, sq_pos_of_pos (half_pos hrs_pos)])
    have hcoord_hd : ∀ t : ℝ, HasDerivAt (coord i)
        ((((2 * bump t * bumpDeriv t * (rz ^ 2 - rs ^ 2)) / (2 * rad i t) : ℝ) : ℂ) * ws *
            Complex.exp (((bump t * θ i : ℝ) : ℂ) * Complex.I) +
          ((rad i t : ℝ) : ℂ) * ws *
            (Complex.exp (((bump t * θ i : ℝ) : ℂ) * Complex.I) *
              (((bumpDeriv t * θ i : ℝ) : ℂ) * Complex.I))) t := fun t => by
      have heq : coord i = fun s => ((rad i s : ℝ) : ℂ) * ws *
          Complex.exp (((bump s * θ i : ℝ) : ℂ) * Complex.I) :=
        funext fun s => by simp [coord, hzi, ws, rs]
      rw [heq]
      have hf : HasDerivAt (fun s => ((rad i s : ℝ) : ℂ) * ws)
          ((((2 * bump t * bumpDeriv t * (rz ^ 2 - rs ^ 2)) / (2 * rad i t) : ℝ) : ℂ) * ws) t :=
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hrad_hd t)).mul_const ws)
      have harg_hd : HasDerivAt (fun s => (((bump s * θ i : ℝ) : ℂ) * Complex.I))
          (((bumpDeriv t * θ i : ℝ) : ℂ) * Complex.I) t :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_bump t).mul_const (θ i))).mul_const Complex.I
      have hg := (Complex.hasDerivAt_exp _).comp t harg_hd
      exact hf.mul hg
    have hcoord_cd : ContDiff ℝ 1 (coord i) := by
      have heq : coord i = fun s => ((rad i s : ℝ) : ℂ) * ws *
          Complex.exp (((bump s * θ i : ℝ) : ℂ) * Complex.I) :=
        funext fun s => by simp [coord, hzi, ws, rs]
      rw [heq]
      have hrc : ContDiff ℝ 1 (rad i) :=
        (((contDiff_const.sub (contDiff_bump.pow 2)).mul contDiff_const).add
          ((contDiff_bump.pow 2).mul contDiff_const)).sqrt
          (fun t => (lt_of_lt_of_le (sq_pos_of_pos (half_pos hrs_pos)) (hin_bounds t).1).ne')
      have hec : ContDiff ℝ 1 (fun s => Complex.exp (((bump s * θ i : ℝ) : ℂ) * Complex.I)) :=
        Complex.contDiff_exp.comp
          ((Complex.ofRealCLM.contDiff.comp (contDiff_bump.mul contDiff_const)).mul contDiff_const)
      exact ((Complex.ofRealCLM.contDiff.comp hrc).mul contDiff_const).mul hec
    have hder_bd : ∀ t : ℝ, ‖deriv (coord i) t‖ ≤ 36 * δ := fun t => by
      rw [(hcoord_hd t).deriv]
      refine le_trans (norm_add_le _ _) ?_
      have hb := bump_mem_Icc t
      have hbd0 := bumpDeriv_nonneg t
      have hbd2 := bumpDeriv_le t
      have hr_lb := (hrad_bd t).1
      have hr_ub := (hrad_bd t).2
      have hr_pos : 0 < rad i t := by linarith
      have hterm1 : ‖(((2 * bump t * bumpDeriv t * (rz ^ 2 - rs ^ 2)) / (2 * rad i t) : ℝ) : ℂ) *
          ws * Complex.exp (((bump t * θ i : ℝ) : ℂ) * Complex.I)‖ ≤ 12 * δ := by
        simp only [norm_mul, hws_n, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_div]
        rw [abs_of_pos (by linarith : 0 < 2 * rad i t), abs_mul, abs_mul, abs_mul,
          abs_of_pos (zero_lt_two' ℝ), abs_of_nonneg hb.1, abs_of_nonneg hbd0]
        have hsq_diff : |rz ^ 2 - rs ^ 2| ≤ 3 * rs * δ := by
          rw [show rz ^ 2 - rs ^ 2 = (rz - rs) * (rz + rs) by ring, abs_mul,
            abs_of_pos (by linarith : 0 < rz + rs)]
          calc |rz - rs| * (rz + rs) ≤ δ * (3 * rs) :=
                mul_le_mul habs_r (by linarith) (by positivity) hδ_pos.le
            _ = 3 * rs * δ := by ring
        rw [div_le_iff₀ (by linarith : 0 < 2 * rad i t)]
        have hprod : 2 * bump t * bumpDeriv t ≤ 4 := by nlinarith [hb.1, hb.2]
        calc 2 * bump t * bumpDeriv t * |rz ^ 2 - rs ^ 2|
            ≤ 4 * (3 * rs * δ) := mul_le_mul hprod hsq_diff (abs_nonneg _) (by norm_num)
          _ = 12 * δ * (2 * (rs / 2)) := by ring
          _ ≤ 12 * δ * (2 * rad i t) := by nlinarith [hδ_pos]
      have hterm2 : ‖((rad i t : ℝ) : ℂ) * ws *
          (Complex.exp (((bump t * θ i : ℝ) : ℂ) * Complex.I) *
            (((bumpDeriv t * θ i : ℝ) : ℂ) * Complex.I))‖ ≤ 16 * δ := by
        simp only [norm_mul, hws_n, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one,
          one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
          abs_of_nonneg hbd0]
        calc rad i t * (bumpDeriv t * |θ i|)
            ≤ (2 * rs) * (2 * (4 * δ / rs)) :=
              mul_le_mul hr_ub (mul_le_mul hbd2 hθ_le (abs_nonneg _) zero_le_two)
                (by positivity) (by positivity)
          _ = 16 * δ := by
              calc (2 * rs) * (2 * (4 * δ / rs)) = 16 * δ * (rs / rs) := by ring
                _ = 16 * δ := by rw [div_self hrs_pos.ne', mul_one]
      linarith
    exact ⟨hrs_pos, hrz_lb, hrz_ub, hws_n, hwz_n, hphase, hθ_le, hrad_bd, hcoord_cd, hder_bd⟩
  have hcoord_cd : ∀ i : Fin d, ContDiff ℝ 1 (coord i) := fun i => by
    by_cases hzi : zs.ofLp i = 0
    · have heq : coord i = fun t => ((bump t : ℝ) : ℂ) * z.ofLp i :=
        funext fun t => by simp [coord, hzi]
      rw [heq]
      exact (Complex.ofRealCLM.contDiff.comp contDiff_bump).mul contDiff_const
    · exact (hnz_facts i hzi).2.2.2.2.2.2.2.2.1
  have hcoord_der_bd : ∀ i : Fin d, ∀ t : ℝ, ‖deriv (coord i) t‖ ≤ 36 * δ := fun i t => by
    by_cases hzi : zs.ofLp i = 0
    · have heq : coord i = fun s => ((bump s : ℝ) : ℂ) * z.ofLp i :=
        funext fun s => by simp [coord, hzi]
      have hd : HasDerivAt (coord i) (((bumpDeriv t : ℝ) : ℂ) * z.ofLp i) t := by
        rw [heq]
        exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_bump t)).mul_const _
      rw [hd.deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (bumpDeriv_nonneg t)]
      have hzn : ‖z.ofLp i‖ ≤ δ := by simpa [hzi] using (hcoord_lt i).le
      calc bumpDeriv t * ‖z.ofLp i‖ ≤ 2 * δ :=
            mul_le_mul (bumpDeriv_le t) hzn (norm_nonneg _) zero_le_two
        _ ≤ 36 * δ := by linarith [hδ_pos]
    · exact (hnz_facts i hzi).2.2.2.2.2.2.2.2.2 t
  obtain ⟨hγ_cd, hint_le⟩ :=
    euclid_curve_length_le coord (36 * δ) (by positivity) hcoord_cd hcoord_der_bd
  refine ⟨γ, hγ_cd, ?_, ?_, ?_, ?_⟩
  · ext i; change coord i 0 = zs.ofLp i
    by_cases hzi : zs.ofLp i = 0
    · simp [coord, hzi, bump_zero]
    · have hrs_pos : 0 < ‖zs.ofLp i‖ := norm_pos_iff.mpr hzi
      simp only [coord, rad, hzi, ↓reduceIte, bump_zero]
      norm_num [Real.sqrt_sq hrs_pos.le]
      exact mul_div_cancel₀ _ (by exact_mod_cast hrs_pos.ne')
  · ext i; change coord i 1 = z.ofLp i
    by_cases hzi : zs.ofLp i = 0
    · simp [coord, hzi, bump_one]
    · obtain ⟨_, hrz_lb, _, _, _, hphase, _⟩ := hnz_facts i hzi
      have hrs_pos : 0 < ‖zs.ofLp i‖ := norm_pos_iff.mpr hzi
      have hrz_pos : 0 < ‖z.ofLp i‖ := by linarith
      simp only [coord, rad, hzi, ↓reduceIte, bump_one]
      norm_num [Real.sqrt_sq hrz_pos.le]
      rw [mul_assoc, hphase]
      exact mul_div_cancel₀ _ (by exact_mod_cast hrz_pos.ne')
  · intro t _
    let s := bump t
    refine ⟨fun a => (1 - s ^ 2) * xs a + s ^ 2 * x a, fun i => ?_⟩
    rw [affine_convex_comb]
    change ‖coord i t‖ ^ 2 / 2 = _
    by_cases hzi : zs.ofLp i = 0
    · have hxsi : edgeAffine ν lam i xs = 0 := by have := hxs i; simp [hzi] at this; linarith
      simp only [coord, hzi, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs, hxsi]
      rw [show ‖z.ofLp i‖ ^ 2 = 2 * edgeAffine ν lam i x by linarith [hx i]]
      dsimp only [s]; ring
    · obtain ⟨_, _, _, hws_n, _⟩ := hnz_facts i hzi
      have hb := bump_mem_Icc t
      have hnn : 0 ≤ (1 - s ^ 2) * ‖zs.ofLp i‖ ^ 2 + s ^ 2 * ‖z.ofLp i‖ ^ 2 := by
        have : s ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
        nlinarith [sq_nonneg ‖zs.ofLp i‖, sq_nonneg ‖z.ofLp i‖]
      have hnc : ‖coord i t‖ = rad i t := by
        simp only [coord, hzi, ↓reduceIte, norm_mul, hws_n,
          Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
        exact Real.norm_of_nonneg (Real.sqrt_nonneg _)
      rw [hnc]; dsimp only [rad]; rw [Real.sq_sqrt hnn,
        show ‖zs.ofLp i‖ ^ 2 = 2 * edgeAffine ν lam i xs by linarith [hxs i],
        show ‖z.ofLp i‖ ^ 2 = 2 * edgeAffine ν lam i x by linarith [hx i]]
      dsimp only [s]; ring
  · have hδ_ε : δ ≤ ε / (40 * ((d : ℝ) + 1)) := min_le_right _ _
    have hbound : (d : ℝ) * (36 * δ) < ε := by
      have h1 : δ * (40 * ((d : ℝ) + 1)) ≤ ε :=
        (le_div_iff₀ (by positivity)).mp hδ_ε
      nlinarith [Nat.cast_nonneg (α := ℝ) d, hδ_pos]
    exact lt_of_le_of_lt hint_le hbound

/-! ### 4. Main theorem: `guilleminDist` is a complete metric on `ToricKahlerManifold ν lam` -/

theorem solution_main : type_of% @OMA.S_mo_203472.main := by
  intro d ν lam ⟨_, ⟨x₀, hx₀⟩, _, _, ⟨xv, i₀, j₀, hxv, hij, hxvi, hxvj⟩, _, hunimod⟩
  have hdet : |ν i₀ 0 * ν j₀ 1 - ν i₀ 1 * ν j₀ 0| = 1 := hunimod xv hxv i₀ j₀ hij hxvi hxvj
  have hN_compact : IsCompact (delzantSubtorus ν) := isCompact_delzantSubtorus i₀ j₀ hij hdet
  have hZ_closed : IsClosed (delzantLevelSet ν lam) := isClosed_delzantLevelSet lam i₀ j₀ hdet
  let mkQ : delzantLevelSet ν lam → ToricKahlerManifold ν lam := Quot.mk (delzantOrbitRel ν lam)
  -- Nonemptiness of admissible curve lengths for every pair `p, q`.
  have hnonempty : ∀ p q : ToricKahlerManifold ν lam,
      (guilleminCurveLengths ν lam p q).Nonempty := by
    intro p q
    obtain ⟨zp, rfl⟩ := Quot.exists_rep p
    obtain ⟨zq, rfl⟩ := Quot.exists_rep q
    obtain ⟨_, γ₁, hγ₁, h10, h11, hS₁⟩ := exists_curve_to_base hx₀ zp.1 zp.2
    obtain ⟨_, γ₂, hγ₂, h20, h21, hS₂⟩ := exists_curve_to_base hx₀ zq.1 zq.2
    obtain ⟨hγ₂r, hr0, hr1, hS₂r, _⟩ := reverse_curve hγ₂ hS₂
    have hj : γ₁ 1 = (fun t => γ₂ (1 - t)) 0 := h11.trans (h21.symm.trans hr0.symm)
    obtain ⟨γ, hγ, h0, h1, hS, _⟩ := concat_curves hγ₁ hγ₂r hS₁ hS₂r hj
    have h0eq : γ 0 = zp.1 := h0.trans h10
    have h1eq : γ 1 = zq.1 := h1.trans (hr1.trans h20)
    have hγ0 : γ 0 ∈ delzantLevelSet ν lam := h0eq.symm ▸ zp.2
    have hγ1 : γ 1 ∈ delzantLevelSet ν lam := h1eq.symm ▸ zq.2
    refine ⟨∫ t in (0 : ℝ)..1, ‖deriv γ t‖, γ, hγ0, hγ1, hγ, hS, ?_, ?_, rfl⟩
    · exact congrArg mkQ (Subtype.ext h0eq)
    · exact congrArg mkQ (Subtype.ext h1eq)
  -- Clean orbit lower bound: every admissible length `L` between `[z]` and `[w]` satisfies
  -- `∃ v ∈ N_P, ‖z - v • w‖ ≤ L`, hence `inf_{v ∈ N_P} ‖z - v • w‖ ≤ guilleminDist [z] [w]`.
  have hcurve_orbit_lb : ∀ (z w : delzantLevelSet ν lam)
      {L : ℝ}, L ∈ guilleminCurveLengths ν lam (mkQ z) (mkQ w) →
      ∃ v ∈ delzantSubtorus ν, ‖z.1 - torusAction v w.1‖ ≤ L := by
    rintro z w _ ⟨γ, h0, h1, hγ, -, hp, hq, rfl⟩
    obtain ⟨u₀, hu₀, hu₀_eq⟩ := (quot_eq_iff ⟨γ 0, h0⟩ z).mp hp
    obtain ⟨u₁, hu₁, hu₁_eq⟩ := (quot_eq_iff w ⟨γ 1, h1⟩).mp hq.symm
    refine ⟨fun i => u₀ i * u₁ i, subtorus_mul hu₀ hu₁, ?_⟩
    have hnorm : ‖z.1 - torusAction (fun i => u₀ i * u₁ i) w.1‖ = ‖γ 1 - γ 0‖ := by
      rw [← torusAction_mul, hu₁_eq, ← hu₀_eq, dist_torusAction hu₀, norm_sub_rev]
    rw [hnorm]
    exact norm_sub_le_curve_length hγ
  have hnorm_diff_lb : ∀ z w : delzantLevelSet ν lam,
      |‖z.1‖ - ‖w.1‖| ≤ guilleminDist ν lam (mkQ z) (mkQ w) := by
    intro z w
    refine le_csInf (hnonempty (mkQ z) (mkQ w)) fun L hL => ?_
    obtain ⟨v, hv, hle⟩ := hcurve_orbit_lb z w hL
    have htri : |‖z.1‖ - ‖torusAction v w.1‖| ≤ ‖z.1 - torusAction v w.1‖ :=
      abs_norm_sub_norm_le _ _
    rw [norm_torusAction hv] at htri
    exact le_trans htri hle
  -- Metric axioms.
  have hdist_nonneg : ∀ p q, 0 ≤ guilleminDist ν lam p q := fun p q =>
    le_csInf (hnonempty p q) (by rintro _ ⟨γ, -, -, -, -, -, -, rfl⟩; exact curve_length_nonneg γ)
  have hdist_self : ∀ p, guilleminDist ν lam p p = 0 := by
    intro p
    obtain ⟨zp, rfl⟩ := Quot.exists_rep p
    refine le_antisymm (csInf_le (bddBelow_lengths ν lam _ _) ?_) (hdist_nonneg _ _)
    refine ⟨fun _ => zp.1, zp.2, zp.2, contDiff_const, fun _ _ => zp.2, rfl, rfl, ?_⟩
    simp
  have hdist_eq_zero : ∀ p q, guilleminDist ν lam p q = 0 → p = q := by
    intro p q h0
    obtain ⟨z, rfl⟩ := Quot.exists_rep p
    obtain ⟨w, rfl⟩ := Quot.exists_rep q
    -- Attain `min_{v ∈ N_P} ‖z - v • w‖` by compactness of `N_P`.
    have hcont : Continuous (fun v : Fin d → ℂ => ‖z.1 - torusAction v w.1‖) := by
      refine continuous_norm.comp (continuous_const.sub ?_)
      let toE : (Fin d → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
        (EuclideanSpace.equiv (Fin d) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
      exact toE.continuous.comp (continuous_pi fun i => (continuous_apply i).mul continuous_const)
    obtain ⟨v₀, hv₀, hmin⟩ :=
      hN_compact.exists_isMinOn ⟨_, subtorus_one ν⟩ hcont.continuousOn
    have hle0 : ‖z.1 - torusAction v₀ w.1‖ ≤ guilleminDist ν lam (mkQ z) (mkQ w) := by
      refine le_csInf (hnonempty _ _) fun L hL => ?_
      obtain ⟨v, hv, hvL⟩ := hcurve_orbit_lb z w hL
      exact le_trans (hmin hv) hvL
    rw [h0] at hle0
    have heq : torusAction v₀ w.1 = z.1 :=
      (sub_eq_zero.mp (norm_le_zero_iff.mp hle0)).symm
    exact ((quot_eq_iff w z).mpr ⟨v₀, hv₀, heq⟩).symm
  have hdist_symm : ∀ p q, guilleminDist ν lam p q = guilleminDist ν lam q p := by
    suffices hsym : ∀ p q, guilleminCurveLengths ν lam p q ⊆ guilleminCurveLengths ν lam q p by
      intro p q; exact congrArg sInf (Subset.antisymm (hsym p q) (hsym q p))
    rintro p q _ ⟨γ, h0, h1, hγ, hS, hp, hq, rfl⟩
    obtain ⟨hγr, hr0, hr1, hSr, hlen⟩ := reverse_curve hγ hS
    exact ⟨fun t => γ (1 - t), hr0.symm ▸ h1, hr1.symm ▸ h0, hγr, hSr,
      (congrArg mkQ (Subtype.ext hr0)).trans hq,
      (congrArg mkQ (Subtype.ext hr1)).trans hp, hlen.symm⟩
  have hdist_tri : ∀ p q r,
      guilleminDist ν lam p r ≤ guilleminDist ν lam p q + guilleminDist ν lam q r := by
    intro p q r
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨L₁, hL₁, hlt₁⟩ :=
      exists_lt_of_csInf_lt (hnonempty p q) (lt_add_of_pos_right _ (half_pos hε))
    obtain ⟨L₂, hL₂, hlt₂⟩ :=
      exists_lt_of_csInf_lt (hnonempty q r) (lt_add_of_pos_right _ (half_pos hε))
    rcases hL₁ with ⟨γ₁, h10, h11, hc₁, hS₁, hp₁, hq₁, rfl⟩
    rcases hL₂ with ⟨γ₂, h20, h21, hc₂, hS₂, hq₂, hr₂, rfl⟩
    obtain ⟨u, hu, hujoin⟩ := (quot_eq_iff ⟨γ₂ 0, h20⟩ ⟨γ₁ 1, h11⟩).mp (hq₂.trans hq₁.symm)
    -- Apply unitary isometry `torusAction u` to `γ₂` so its start matches `γ₁ 1` with same length.
    let actU : EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
      { toFun := torusAction u
        map_add' := fun a b => by ext i; simp [torusAction, mul_add]
        map_smul' := fun (c : ℝ) a => by
          ext i; simp [torusAction, Complex.real_smul]; ring
        cont := by
          let toE : (Fin d → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
            (EuclideanSpace.equiv (Fin d) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
          exact toE.continuous.comp (continuous_pi fun i =>
            continuous_const.mul (EuclideanSpace.proj i).continuous) }
    let γ₂' : ℝ → EuclideanSpace ℂ (Fin d) := actU ∘ γ₂
    have hc₂' : ContDiff ℝ 1 γ₂' := actU.contDiff.comp hc₂
    have hS₂' : ∀ t ∈ Icc (0 : ℝ) 1, γ₂' t ∈ delzantLevelSet ν lam := fun t ht =>
      torusAction_mem_levelSet hu (hS₂ t ht)
    have hlen₂' : (∫ t in (0 : ℝ)..1, ‖deriv γ₂' t‖) = ∫ t in (0 : ℝ)..1, ‖deriv γ₂ t‖ := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hd : HasDerivAt γ₂' (torusAction u (deriv γ₂ t)) t :=
        actU.hasFDerivAt.comp_hasDerivAt t ((hc₂.differentiable one_ne_zero t).hasDerivAt)
      rw [hd.deriv, norm_torusAction hu]
    obtain ⟨γ, hγ, hg0, hg1, hS, hlen⟩ :=
      concat_curves hc₁ hc₂' hS₁ hS₂' hujoin.symm
    have hmem : (∫ t in (0 : ℝ)..1, ‖deriv γ t‖) ∈ guilleminCurveLengths ν lam p r := by
      have hγ0 : γ 0 ∈ delzantLevelSet ν lam := hg0 ▸ h10
      have hγ1 : γ 1 ∈ delzantLevelSet ν lam := hg1 ▸ torusAction_mem_levelSet hu h21
      refine ⟨γ, hγ0, hγ1, hγ, hS, (congrArg mkQ (Subtype.ext hg0)).trans hp₁, ?_, rfl⟩
      have hrel : delzantOrbitRel ν lam ⟨γ₂ 1, h21⟩ ⟨γ 1, hγ1⟩ := ⟨u, hu, hg1.symm⟩
      exact ((quot_eq_iff _ _).mpr hrel).symm.trans hr₂
    have hle := csInf_le (bddBelow_lengths ν lam p r) hmem
    rw [hlen, hlen₂'] at hle
    change guilleminDist ν lam p r ≤ _ at hle
    change _ < guilleminDist ν lam p q + ε / 2 at hlt₁
    change _ < guilleminDist ν lam q r + ε / 2 at hlt₂
    linarith
  -- Completeness: every Cauchy sequence converges!
  have hcomplete : ∀ seq : ℕ → ToricKahlerManifold ν lam,
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
        guilleminDist ν lam (seq m) (seq n) < ε) →
      ∃ p : ToricKahlerManifold ν lam, ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → guilleminDist ν lam (seq n) p < ε := by
    intro seq hcauchy
    choose z hz using fun n => Quot.exists_rep (seq n)
    -- `‖(z n).1‖` is bounded using `|‖z_n‖ - ‖z_N‖| ≤ d_g(seq n, seq N)`.
    obtain ⟨N₀, hN₀⟩ := hcauchy 1 zero_lt_one
    let Mf : ℝ := (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₀)⟩
      (fun k => ‖(z k).1‖)
    let R : ℝ := Mf + 1
    have hz_bd : ∀ n : ℕ, ‖(z n).1‖ ≤ R := fun n => by
      by_cases hn : n < N₀ + 1
      · have hle : ‖(z n).1‖ ≤ Mf :=
          Finset.le_sup' (fun k => ‖(z k).1‖) (Finset.mem_range.mpr hn)
        linarith
      · have hge : N₀ ≤ n := by omega
        have h1 : |‖(z n).1‖ - ‖(z N₀).1‖| < 1 := by
          refine lt_of_le_of_lt (hnorm_diff_lb (z n) (z N₀)) ?_
          change guilleminDist ν lam (Quot.mk _ (z n)) (Quot.mk _ (z N₀)) < 1; rw [hz n, hz N₀]; exact hN₀ n N₀ hge le_rfl
        have h2 : ‖(z N₀).1‖ ≤ Mf :=
          Finset.le_sup' (fun k => ‖(z k).1‖) (Finset.mem_range.mpr (Nat.lt_succ_self N₀))
        linarith [(abs_lt.mp h1).2]
    have hK : IsCompact (delzantLevelSet ν lam ∩ Metric.closedBall 0 R) :=
      (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin d)) R).inter_left hZ_closed
    obtain ⟨zs, ⟨hzsZ, -⟩, φ, hφ_mono, hφ_tend⟩ :=
      hK.tendsto_subseq fun n => ⟨(z n).2, by simpa using hz_bd n⟩
    let p : ToricKahlerManifold ν lam := mkQ ⟨zs, hzsZ⟩
    refine ⟨p, fun ε hε => ?_⟩
    obtain ⟨N₁, hN₁⟩ := hcauchy (ε / 2) (half_pos hε)
    obtain ⟨δ, hδ, hloc⟩ := local_short_curve zs hzsZ (half_pos hε)
    rw [Metric.tendsto_atTop] at hφ_tend
    obtain ⟨K₀, hK₀⟩ := hφ_tend δ hδ
    let k := max N₁ K₀
    have hφk_ge : N₁ ≤ φ k := le_trans (le_max_left _ _) (hφ_mono.id_le k)
    have hdist_sub : ‖(z (φ k)).1 - zs‖ < δ := by
      simpa [dist_eq_norm] using hK₀ k (le_max_right _ _)
    obtain ⟨γ, hγ, hg0, hg1, hS, hlen⟩ := hloc (z (φ k)).1 (z (φ k)).2 hdist_sub
    have hd_sub : guilleminDist ν lam (seq (φ k)) p < ε / 2 := by
      rw [hdist_symm, ← hz (φ k)]
      refine lt_of_le_of_lt (csInf_le (bddBelow_lengths ν lam _ _) ?_) hlen
      exact ⟨γ, hg0 ▸ hzsZ, hg1 ▸ (z (φ k)).2, hγ, hS,
        congrArg mkQ (Subtype.ext hg0), congrArg mkQ (Subtype.ext hg1), rfl⟩
    refine ⟨N₁, fun n hn => ?_⟩
    calc guilleminDist ν lam (seq n) p
        ≤ guilleminDist ν lam (seq n) (seq (φ k)) + guilleminDist ν lam (seq (φ k)) p :=
          hdist_tri _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hN₁ n (φ k) hn hφk_ge) hd_sub
      _ = ε := add_halves ε
  exact ⟨hnonempty, hdist_nonneg, hdist_self, hdist_eq_zero, hdist_symm, hdist_tri, hcomplete⟩

end MO203472Proof

theorem OMA.solution : type_of% @OMA.S_mo_203472.main :=
  MO203472Proof.solution_main
