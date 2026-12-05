import OMAStatements.S_mo_459313

-- Problem: Random walk with same directions and different step sizes
-- Upstream: formal-conjectures statements/mo-459313.lean:0 (declaration OMA.S_mo_459313.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)

open MeasureTheory
open scoped ENNReal

private def shiftVec (n : ℕ) (a : OMA.S_mo_459313.Phase) : Fin (n + 1) → OMA.S_mo_459313.Phase :=
  fun i => if i = 0 then a else 0

private lemma continuous_endpoint {n : ℕ} (σ : ℝ) :
    Continuous (OMA.S_mo_459313.endpoint (n := n) σ) := by
  unfold OMA.S_mo_459313.endpoint OMA.S_mo_459313.direction
  fun_prop

private lemma isOpen_nearBoth {n : ℕ} (σ ε : ℝ) :
    IsOpen (OMA.S_mo_459313.nearBoth (n := n) σ ε) := by
  unfold OMA.S_mo_459313.nearBoth
  exact (isOpen_lt (continuous_endpoint σ).norm continuous_const).inter
    (isOpen_lt (continuous_endpoint (1 - σ)).norm continuous_const)

private lemma direction_add (x y : OMA.S_mo_459313.Phase) :
    OMA.S_mo_459313.direction (x + y) =
      OMA.S_mo_459313.direction x * OMA.S_mo_459313.direction y := by
  unfold OMA.S_mo_459313.direction
  rw [AddCircle.toCircle_add]
  rfl

private lemma norm_direction (x : OMA.S_mo_459313.Phase) :
    ‖OMA.S_mo_459313.direction x‖ = 1 :=
  Circle.norm_coe (AddCircle.toCircle x)

private lemma endpoint_shift_sub {n : ℕ} (σ : ℝ)
    (x : Fin (n + 1) → OMA.S_mo_459313.Phase) (a b : OMA.S_mo_459313.Phase) :
    OMA.S_mo_459313.endpoint σ (x + shiftVec n a) -
        OMA.S_mo_459313.endpoint σ (x + shiftVec n b) =
      OMA.S_mo_459313.direction (x 0) *
        (OMA.S_mo_459313.direction a - OMA.S_mo_459313.direction b) := by
  unfold OMA.S_mo_459313.endpoint
  rw [← Finset.sum_sub_distrib, Fin.sum_univ_succ]
  have htail :
      ∑ i : Fin n,
          ((((i.succ.val + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) •
              OMA.S_mo_459313.direction ((x + shiftVec n a) i.succ) -
            (((i.succ.val + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) •
              OMA.S_mo_459313.direction ((x + shiftVec n b) i.succ)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [shiftVec, Fin.succ_ne_zero]
  rw [htail, add_zero]
  simp only [Fin.val_zero, zero_add, Nat.cast_one, Real.one_rpow, one_smul, Pi.add_apply,
    shiftVec, ↓reduceIte]
  rw [direction_add, direction_add, mul_sub]

private lemma measure_preimage_shift (n : ℕ) (a : OMA.S_mo_459313.Phase)
    (s : Set (Fin (n + 1) → OMA.S_mo_459313.Phase)) :
    OMA.S_mo_459313.phases (n + 1) ((fun x => x + shiftVec n a) ⁻¹' s) =
      OMA.S_mo_459313.phases (n + 1) s := by
  have : Measure.IsAddRightInvariant (OMA.S_mo_459313.phases (n + 1)) := by
    unfold OMA.S_mo_459313.phases
    infer_instance
  exact measure_preimage_add_right (OMA.S_mo_459313.phases (n + 1)) (shiftVec n a) s

private lemma part1 (n : ℕ) (σ ε : ℝ) (S : Finset OMA.S_mo_459313.Phase)
    (hS : (↑S : Set OMA.S_mo_459313.Phase).Pairwise
      (fun a b => 2 * ε ≤ ‖OMA.S_mo_459313.direction a - OMA.S_mo_459313.direction b‖)) :
    (S.card : ℝ≥0∞) * OMA.S_mo_459313.phases (n + 1) (OMA.S_mo_459313.nearBoth σ ε) ≤ 1 := by
  let A : OMA.S_mo_459313.Phase → Set (Fin (n + 1) → OMA.S_mo_459313.Phase) :=
    fun a => (fun x => x + shiftVec n a) ⁻¹' OMA.S_mo_459313.nearBoth σ ε
  have hdisj : (↑S : Set OMA.S_mo_459313.Phase).PairwiseDisjoint A := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_left]
    intro x hxa hxb
    have hsep : 2 * ε ≤ ‖OMA.S_mo_459313.direction a - OMA.S_mo_459313.direction b‖ :=
      hS ha hb hab
    have hsub := endpoint_shift_sub σ x a b
    have hnorm : ‖OMA.S_mo_459313.endpoint σ (x + shiftVec n a) -
        OMA.S_mo_459313.endpoint σ (x + shiftVec n b)‖ =
        ‖OMA.S_mo_459313.direction a - OMA.S_mo_459313.direction b‖ := by
      rw [hsub, norm_mul, norm_direction, one_mul]
    have htri : ‖OMA.S_mo_459313.endpoint σ (x + shiftVec n a) -
        OMA.S_mo_459313.endpoint σ (x + shiftVec n b)‖ ≤
        ‖OMA.S_mo_459313.endpoint σ (x + shiftVec n a)‖ +
          ‖OMA.S_mo_459313.endpoint σ (x + shiftVec n b)‖ := norm_sub_le _ _
    have ha_lt : ‖OMA.S_mo_459313.endpoint σ (x + shiftVec n a)‖ < ε := hxa.1
    have hb_lt : ‖OMA.S_mo_459313.endpoint σ (x + shiftVec n b)‖ < ε := hxb.1
    linarith
  have hmeas : ∀ a ∈ S, MeasurableSet (A a) := fun a _ =>
    ((continuous_id.add continuous_const).isOpen_preimage _ (isOpen_nearBoth σ ε)).measurableSet
  have hsum :
      (∑ a ∈ S, OMA.S_mo_459313.phases (n + 1) (A a)) =
        OMA.S_mo_459313.phases (n + 1) (⋃ a ∈ S, A a) :=
    (measure_biUnion_finset hdisj hmeas).symm
  have heach :
      (∑ a ∈ S, OMA.S_mo_459313.phases (n + 1) (A a)) =
        (S.card : ℝ≥0∞) * OMA.S_mo_459313.phases (n + 1) (OMA.S_mo_459313.nearBoth σ ε) := by
    have hcongr :
        (∑ a ∈ S, OMA.S_mo_459313.phases (n + 1) (A a)) =
          ∑ _a ∈ S, OMA.S_mo_459313.phases (n + 1) (OMA.S_mo_459313.nearBoth σ ε) :=
      Finset.sum_congr rfl fun a _ => measure_preimage_shift n a _
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have : IsProbabilityMeasure (OMA.S_mo_459313.phases (n + 1)) := by
    unfold OMA.S_mo_459313.phases
    infer_instance
  calc (S.card : ℝ≥0∞) * OMA.S_mo_459313.phases (n + 1) (OMA.S_mo_459313.nearBoth σ ε)
      = OMA.S_mo_459313.phases (n + 1) (⋃ a ∈ S, A a) := heach.symm.trans hsum
    _ ≤ OMA.S_mo_459313.phases (n + 1) Set.univ := measure_mono (Set.subset_univ _)
    _ = 1 := measure_univ

private lemma direction_zero : OMA.S_mo_459313.direction 0 = 1 := by
  unfold OMA.S_mo_459313.direction
  simp

private lemma direction_half :
    OMA.S_mo_459313.direction (((1 / 2 : ℝ) : OMA.S_mo_459313.Phase)) = -1 := by
  unfold OMA.S_mo_459313.direction
  rw [AddCircle.toCircle_apply_mk]
  have h : (2 * Real.pi / 1 * (1 / 2 : ℝ)) = Real.pi := by ring
  rw [h, Circle.coe_exp, Complex.exp_pi_mul_I]

theorem OMA.solution : type_of% @OMA.S_mo_459313.main := by
  refine ⟨part1, ?_⟩
  intro n σ ε hε
  let a : OMA.S_mo_459313.Phase := 0
  let b : OMA.S_mo_459313.Phase := ((1 / 2 : ℝ) : OMA.S_mo_459313.Phase)
  have hdist_ab : ‖OMA.S_mo_459313.direction a - OMA.S_mo_459313.direction b‖ = 2 := by
    dsimp only [a, b]
    rw [direction_zero, direction_half]
    norm_num
  have hne : a ≠ b := by
    intro h
    rw [h, sub_self, norm_zero] at hdist_ab
    norm_num at hdist_ab
  let S : Finset OMA.S_mo_459313.Phase := {a, b}
  have hS : (↑S : Set OMA.S_mo_459313.Phase).Pairwise
      (fun x y => 2 * ε ≤ ‖OMA.S_mo_459313.direction x - OMA.S_mo_459313.direction y‖) := by
    intro x hx y hy hxy
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · linarith
    · rw [norm_sub_rev]; linarith
    · exact absurd rfl hxy
  have hcard : S.card = 2 := Finset.card_pair hne
  have hmul := part1 n σ ε S hS
  rw [hcard] at hmul
  have hmul' : OMA.S_mo_459313.phases (n + 1) (OMA.S_mo_459313.nearBoth σ ε) * 2 ≤ 1 := by
    simpa [mul_comm] using hmul
  exact (ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).mpr hmul'
