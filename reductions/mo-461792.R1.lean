import OMAStatements.S_mo_461792

namespace OMA.R_mo_461792_R1

open OMA.S_mo_461792 Filter
open scoped BigOperators TensorProduct Topology

private theorem positiveCoefficients {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (v : ℕ → Z) (a : ℕ → ℝ) (C : ℝ) (s : Finset ℕ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (x : Z)
    (hx : ∀ t ⊆ s, ‖x + ∑ i ∈ t, v i‖ ≤ C) :
    ‖x + ∑ i ∈ s, a i • v i‖ ≤ C := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simpa using hx ∅ (Finset.Subset.refl ∅)
  | @insert i s hi ih =>
    let w := ∑ k ∈ s, a k • v k
    have h₀ : ‖x + w‖ ≤ C := ih x fun t ht => hx t (ht.trans (Finset.subset_insert i s))
    have h₁ : ‖(x + v i) + w‖ ≤ C := by
      apply ih
      intro t ht
      have hit : i ∉ t := fun h => hi (ht h)
      simpa [Finset.sum_insert hit, add_assoc] using hx (insert i t) (Finset.insert_subset_insert i ht)
    have heq : x + (a i • v i + w) =
        (1 - a i) • (x + w) + a i • ((x + v i) + w) := by
      have hcombine : (1 - a i) • (x + w) + a i • (x + w) = x + w := by
        rw [← add_smul, sub_add_cancel, one_smul]
      calc
        _ = ((1 - a i) • (x + w) + a i • (x + w)) + a i • v i := by
          rw [hcombine]
          abel
        _ = _ := by
          rw [show (x + v i) + w = (x + w) + v i by abel,
            smul_add (a i) (x + w) (v i), add_assoc]
    rw [Finset.sum_insert hi, heq]
    calc
      _ ≤ ‖(1 - a i) • (x + w)‖ + ‖a i • ((x + v i) + w)‖ := norm_add_le _ _
      _ = (1 - a i) * ‖x + w‖ + a i * ‖(x + v i) + w‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (ha i).2),
          Real.norm_of_nonneg (ha i).1]
      _ ≤ (1 - a i) * C + a i * C := add_le_add
        (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr (ha i).2))
        (mul_le_mul_of_nonneg_left h₁ (ha i).1)
      _ = C := by ring

private theorem boundCoefficients {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (v : ℕ → Z) {C : ℝ} (hv : ∀ s : Finset ℕ, ‖∑ i ∈ s, v i‖ ≤ C)
    (s : Finset ℕ) (a : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ r) : ‖∑ i ∈ s, a i • v i‖ ≤ (2 * C) * r := by
  classical
  by_cases hzero : r = 0
  · subst r
    have hz (i : ℕ) (hi : i ∈ s) : a i = 0 := norm_le_zero_iff.mp (ha i hi)
    have hsum : (∑ i ∈ s, a i • v i) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_smul]
    simp [hsum]
  have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm hzero)
  let b (i : ℕ) : ℝ := if i ∈ s then a i / r else 0
  have hb (i : ℕ) : |b i| ≤ 1 := by
    by_cases hi : i ∈ s
    · rw [show b i = a i / r from if_pos hi, abs_div, abs_of_pos hr']
      exact (div_le_one hr').2 (ha i hi)
    · simp [b, hi]
  let p (i : ℕ) := max (b i) 0
  let q (i : ℕ) := max (-b i) 0
  have hp (i : ℕ) : 0 ≤ p i ∧ p i ≤ 1 :=
    ⟨le_max_right _ _, max_le (le_trans (le_abs_self _) (hb i)) zero_le_one⟩
  have hq (i : ℕ) : 0 ≤ q i ∧ q i ≤ 1 :=
    ⟨le_max_right _ _, max_le (le_trans (neg_le_abs _) (hb i)) zero_le_one⟩
  have hP : ‖∑ i ∈ s, p i • v i‖ ≤ C := by
    simpa using positiveCoefficients v p C s hp 0 (fun t _ => by simpa using hv t)
  have hQ : ‖∑ i ∈ s, q i • v i‖ ≤ C := by
    simpa using positiveCoefficients v q C s hq 0 (fun t _ => by simpa using hv t)
  have hpq (i : ℕ) : p i - q i = b i := by
    rcases le_total 0 (b i) with h | h
    · simp [p, q, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [p, q, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have hs : (∑ i ∈ s, a i • v i) =
      r • ((∑ i ∈ s, p i • v i) - ∑ i ∈ s, q i • v i) := by
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← sub_smul, hpq, smul_smul]
    rw [show b i = a i / r from if_pos hi,
      show r * (a i / r) = a i by field_simp]
  rw [hs, norm_smul, Real.norm_of_nonneg hr]
  calc
    _ ≤ r * (‖∑ i ∈ s, p i • v i‖ + ‖∑ i ∈ s, q i • v i‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) hr
    _ ≤ r * (C + C) := mul_le_mul_of_nonneg_left (add_le_add hP hQ) hr
    _ = (2 * C) * r := by ring

private theorem embeddingFromFiniteEstimates {Z : Type} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] (v : ℕ → Z) {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hu : ∀ s : Finset ℕ, ‖∑ i ∈ s, v i‖ ≤ C)
    (hl : ∀ (s : Finset ℕ) (a : ℕ → ℝ) (i : ℕ), i ∈ s → c * ‖a i‖ ≤ ‖∑ k ∈ s, a k • v k‖) :
    ContainsCZero Z := by
  classical
  let X := ZeroAtInftyContinuousMap ℕ ℝ
  have hsum (x : X) : Summable (fun i => x i • v i) := by
    refine summable_iff_vanishing_norm.2 fun ε hε => ?_
    have hz : Tendsto x atTop (𝓝 0) := by
      simpa only [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using zero_at_infty x
    have hsmall : 0 < ε / (4 * C) := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hz _ hsmall)
    refine ⟨Finset.range N, fun s hs => ?_⟩
    have ht (i : ℕ) (hi : i ∈ s) : ‖x i‖ ≤ ε / (4 * C) := by
      have hni : i ∉ Finset.range N := (Finset.disjoint_left.mp hs) hi
      have hni' : N ≤ i := Nat.le_of_not_gt fun hiN => hni (Finset.mem_range.mpr hiN)
      exact le_of_lt (by simpa only [dist_zero_right] using hN i hni')
    refine (boundCoefficients v hu s x hsmall.le ht).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 4 * C)]
    nlinarith
  let T : X →ₗ[ℝ] Z :=
    { toFun := fun x => ∑' i, x i • v i
      map_add' := fun x y => by
        change (∑' i, (x i + y i) • v i) = (∑' i, x i • v i) + ∑' i, y i • v i
        simpa only [add_smul] using (hsum x).tsum_add (hsum y)
      map_smul' := fun r x => by
        change (∑' i, (r * x i) • v i) = r • ∑' i, x i • v i
        simpa only [mul_smul] using (hsum x).tsum_const_smul r }
  have hpoint (x : X) (i : ℕ) : ‖x i‖ ≤ ‖x‖ := by
    exact BoundedContinuousFunction.norm_coe_le_norm x.toBCF i
  have hupper (x : X) : ‖T x‖ ≤ (2 * C) * ‖x‖ := by
    exact le_of_tendsto_of_tendsto' (hsum x).hasSum.norm tendsto_const_nhds
      fun s => boundCoefficients v hu s x (norm_nonneg _) (fun i _ => hpoint x i)
  refine ⟨T.mkContinuous (2 * C) hupper, c, hc, fun x => ?_⟩
  change c * ‖x‖ ≤ ‖T x‖
  apply (le_div_iff₀' hc).mp
  apply (BoundedContinuousFunction.norm_le (div_nonneg (norm_nonneg _) hc.le)).2
  intro i
  apply (le_div_iff₀' hc).mpr
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (hsum x).hasSum.norm
  filter_upwards [eventually_ge_atTop ({i} : Finset ℕ)] with s hs
  exact hl s x i (hs (Finset.mem_singleton_self i))

/-- The tensor construction only needs a seminormalized sequence whose finite
subset sums are bounded in the algebraic projective seminorm. -/
def H1 : Prop :=
  ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y),
    IsReflexive Y ∧ ∃ (v : ℕ → (⨂[ℝ] _ : Fin 2, Y)) (δ C : ℝ),
      0 < δ ∧ 0 < C ∧ (∀ i, δ ≤ ‖v i‖) ∧
      ∀ s : Finset ℕ, ‖∑ i ∈ s, v i‖ ≤ C

/-- The subsequence estimate from the Bessaga–Pełczyński selection principle.
Only finite linear combinations are involved in the conclusion. -/
def H2 : Prop :=
  ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (v : ℕ → Z) (δ C : ℝ), 0 < δ → 0 < C → (∀ i, δ ≤ ‖v i‖) →
    (∀ s : Finset ℕ, ‖∑ i ∈ s, v i‖ ≤ C) →
    ∃ (j : ℕ ↪ ℕ) (c : ℝ), 0 < c ∧
      ∀ (s : Finset ℕ) (a : ℕ → ℝ) (i : ℕ), i ∈ s →
        c * ‖a i‖ ≤ ‖∑ k ∈ s, a k • v (j k)‖

theorem main : H1 → H2 → type_of% @OMA.S_mo_461792.main := by
  classical
  intro hconstruction hselection
  rcases hconstruction with ⟨Y, hgroup, hspace, hcomplete, hreflexive, v, δ, C, hδ, hC, hnorm, hsum⟩
  let Z := ProjTensorSquare Y
  let w (i : ℕ) : Z := (v i : Z)
  have hw (s : Finset ℕ) : ‖∑ i ∈ s, w i‖ ≤ C := by
    let F : (⨂[ℝ] _ : Fin 2, Y) →L[ℝ] Z := UniformSpace.Completion.toComplL
    change ‖∑ i ∈ s, F (v i)‖ ≤ C
    rw [← map_sum]
    exact (UniformSpace.Completion.norm_coe _).le.trans (hsum s)
  obtain ⟨j, c, hc, hl⟩ := hselection Z w δ C hδ hC
    (fun i => (hnorm i).trans (UniformSpace.Completion.norm_coe _).symm.le) hw
  refine ⟨Y, hgroup, hspace, hcomplete, hreflexive, ?_⟩
  apply embeddingFromFiniteEstimates (fun i => w (j i)) hC hc _ hl
  intro s
  simpa only [Finset.sum_map] using hw (s.map j)

end OMA.R_mo_461792_R1
