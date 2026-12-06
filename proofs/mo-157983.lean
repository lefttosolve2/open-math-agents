import OMAStatements.S_mo_157983

open Set Filter OMA.S_mo_157983
open scoped lp Topology ENNReal

namespace OMA.P_mo_157983

noncomputable section

private def negative : Sign := Multiplicative.ofAdd (1 : ZMod 2)

private def scalar (z : Sign) : ℝ := if z = 1 then 1 else -1

private lemma negative_ne_one : negative ≠ (1 : Sign) := by decide

private lemma negative_sq : negative * negative = (1 : Sign) := by decide

private lemma sign_cases (z : Sign) : z = 1 ∨ z = negative := by
  fin_cases z <;> decide

@[simp] private lemma scalar_one : scalar 1 = 1 := by simp [scalar]

@[simp] private lemma scalar_negative : scalar negative = -1 := by
  simp [scalar, negative_ne_one]

private lemma scalar_mul (x y : Sign) : scalar (x * y) = scalar x * scalar y := by
  rcases sign_cases x with rfl | rfl <;> rcases sign_cases y with rfl | rfl <;>
    simp [negative_sq]

private lemma norm_scalar (z : Sign) : ‖scalar z‖ = 1 := by
  rcases sign_cases z with rfl | rfl <;> simp

private def signed (g : G) (v : V) : V :=
  ⟨fun i => scalar (g i) * v i, (lp.memℓp v).mono' (fun i => by
    change ‖scalar (g i) * v i‖ ≤ ‖v i‖
    rw [norm_mul, norm_scalar, one_mul])⟩

@[simp] private lemma signed_apply (g : G) (v : V) (i : ℕ) :
    signed g v i = scalar (g i) * v i := rfl

private def action : Representation ℝ G V where
  toFun g :=
    { toFun := signed g
      map_add' := fun x y => by
        apply lp.ext
        funext i
        simp [mul_add]
      map_smul' := fun a x => by
        apply lp.ext
        funext i
        change scalar (g i) * (a * x i) = a * (scalar (g i) * x i)
        ring }
  map_one' := by
    ext v i
    change scalar 1 * v i = v i
    simp
  map_mul' g h := by
    ext v i
    change scalar (g i * h i) * v i = scalar (g i) * (scalar (h i) * v i)
    rw [scalar_mul, mul_assoc]

@[simp] private lemma action_apply (g : G) (v : V) (i : ℕ) :
    action g v i = scalar (g i) * v i := rfl

private lemma action_isometry (g : G) : Isometry (action g) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro v
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal),
    lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp only [action_apply, norm_mul, norm_scalar, one_mul]

private def D : Subrepresentation action where
  toSubmodule :=
    { carrier := {v : V | ∃ s : Finset ℕ, ∀ i ∉ s, v i = 0}
      zero_mem' := ⟨∅, by simp⟩
      add_mem' := by
        rintro v w ⟨s, hs⟩ ⟨t, ht⟩
        refine ⟨s ∪ t, fun i hi => ?_⟩
        have h : i ∉ s ∧ i ∉ t := by simpa using hi
        change v i + w i = 0
        rw [hs i h.1, ht i h.2, add_zero]
      smul_mem' := by
        rintro a v ⟨s, hs⟩
        refine ⟨s, fun i hi => ?_⟩
        change a * v i = 0
        rw [hs i hi, mul_zero] }
  apply_mem_toSubmodule := by
    rintro g v ⟨s, hs⟩
    refine ⟨s, fun i hi => ?_⟩
    simp [hs i hi]

private lemma memD (v : V) :
    v ∈ D ↔ ∃ s : Finset ℕ, ∀ i ∉ s, v i = 0 := Iff.rfl

private lemma axis_mem (i : ℕ) (a : ℝ) : lp.single 1 i a ∈ D := by
  refine (memD _).mpr ⟨{i}, fun j hj => lp.single_apply_ne _ _ _ ?_⟩
  simpa using hj

private lemma denseD : Dense (D : Set V) := by
  intro v
  refine mem_closure_of_tendsto (lp.hasSum_single (by simp : (1 : ℝ≥0∞) ≠ ⊤) v) ?_
  exact Eventually.of_forall fun s => D.toSubmodule.sum_mem (fun i _ => axis_mem i (v i))

private def flip (i : ℕ) : G := fun j => if j = i then negative else 1

@[simp] private lemma flip_same (i : ℕ) : flip i i = negative := by simp [flip]

@[simp] private lemma flip_other {i j : ℕ} (h : j ≠ i) : flip i j = 1 := by
  simp [flip, h]

private lemma open_contains_flips {S : Set G} (hS : IsOpen S) (h1 : (1 : G) ∈ S) :
    ∃ s : Finset ℕ, ∀ i ∉ s, flip i ∈ S := by
  obtain ⟨s, U, hU, hsub⟩ := isOpen_pi_iff.mp hS 1 h1
  refine ⟨s, fun i hi => hsub ?_⟩
  intro j hj
  have hn : j ≠ i := fun h => hi (h ▸ hj)
  simpa [hn] using (hU j hj).2

private lemma fixed_flip_coordinate {v : V} {i : ℕ} (h : action (flip i) v = v) : v i = 0 := by
  have h' := congrArg (fun w : V => w i) h
  simp only [action_apply, flip_same, scalar_negative] at h'
  linarith

private lemma open_stabilizer {v : V} (hv : v ∈ D) :
    IsOpen {g : G | action g v = v} := by
  obtain ⟨s, hs⟩ := (memD v).mp hv
  have hset : {g : G | action g v = v} =
      (s : Set ℕ).pi (fun i => {z : Sign | scalar z * v i = v i}) := by
    ext g
    constructor
    · intro h i _
      exact congrArg (fun w : V => w i) h
    · intro h
      apply lp.ext
      funext i
      by_cases hi : i ∈ s
      · exact h i hi
      · simp [hs i hi]
  rw [hset]
  exact isOpen_set_pi s.finite_toSet (fun _ _ => isOpen_discrete _)

private lemma fixed_support {H : Subgroup G} (hH : IsOpen (H : Set G)) :
    ∃ s : Finset ℕ, ∀ v : V, (∀ g ∈ H, action g v = v) → ∀ i ∉ s, v i = 0 := by
  obtain ⟨s, hs⟩ := open_contains_flips hH H.one_mem
  exact ⟨s, fun _ hv i hi => fixed_flip_coordinate (hv _ (hs i hi))⟩

private def infiniteVector : V :=
  ⟨fun i => (1 / 2 : ℝ) ^ i, memℓp_gen (by
    simpa [norm_pow] using
      (summable_geometric_of_abs_lt_one (r := (1 / 2 : ℝ)) (by norm_num)))⟩

private lemma infiniteVector_ne_zero (i : ℕ) : infiniteVector i ≠ 0 := by
  change (1 / 2 : ℝ) ^ i ≠ 0
  positivity

private lemma exists_outside (s : Finset ℕ) : ∃ i : ℕ, i ∉ s := by
  refine ⟨s.sup id + 1, fun h => ?_⟩
  have hle : s.sup id + 1 ≤ s.sup id := Finset.le_sup (f := id) h
  omega

private lemma infiniteVector_not_mem : infiniteVector ∉ D := by
  intro h
  obtain ⟨s, hs⟩ := (memD _).mp h
  obtain ⟨i, hi⟩ := exists_outside s
  exact infiniteVector_ne_zero i (hs i hi)

private lemma stabilizer_infiniteVector :
    ¬ IsOpen {g : G | action g infiniteVector = infiniteVector} := by
  intro h
  have h1 : (1 : G) ∈ {g : G | action g infiniteVector = infiniteVector} := by simp
  obtain ⟨s, hs⟩ := open_contains_flips h h1
  obtain ⟨i, hi⟩ := exists_outside s
  exact infiniteVector_ne_zero i (fixed_flip_coordinate (hs i hi))

private lemma no_complement : ¬ Representation.IsSemisimpleRepresentation action := by
  intro h
  obtain ⟨W, hW⟩ := h.exists_isCompl D
  have hzero (v : V) (hv : v ∈ W) : v = 0 := by
    apply lp.ext
    funext i
    have hdW : v - action (flip i) v ∈ W.toSubmodule :=
      W.toSubmodule.sub_mem hv (W.apply_mem_toSubmodule _ hv)
    have hdD : v - action (flip i) v ∈ D := by
      refine (memD _).mpr ⟨{i}, fun j hj => ?_⟩
      have hne : j ≠ i := by simpa using hj
      change v j - action (flip i) v j = 0
      simp [hne]
    have hd : v - action (flip i) v ∈ (D ⊓ W).toSubmodule := ⟨hdD, hdW⟩
    rw [hW.inf_eq_bot] at hd
    have hz : v - action (flip i) v = 0 := by
      change v - action (flip i) v ∈ (⊥ : Submodule ℝ V) at hd
      simpa using hd
    have hc := congrArg (fun x : V => x i) hz
    change v i - action (flip i) v i = 0 at hc
    simp only [action_apply, flip_same, scalar_negative] at hc
    change v i = 0
    linarith
  have hWbot : W = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    rw [hzero v hv]
    exact Submodule.zero_mem _
  rw [hWbot] at hW
  have hD : D = ⊤ := eq_top_of_isCompl_bot hW
  exact infiniteVector_not_mem (by rw [hD]; trivial)

private lemma decompose (v : V) (hv : v ∈ D) :
    ∃ s : Finset ℕ, v = ∑ i ∈ s, lp.single 1 i (v i) := by
  obtain ⟨s, hs⟩ := (memD v).mp hv
  refine ⟨s, lp.ext (funext fun j => ?_)⟩
  rw [lp.coeFn_sum]
  simp only [Finset.sum_apply, lp.coeFn_single, Finset.sum_pi_single]
  by_cases hj : j ∈ s
  · simp [hj]
  · simp [hj, hs j hj]

private lemma axis_action (g : G) (i : ℕ) (b : ℝ) :
    action g (lp.single 1 i b) = lp.single 1 i (scalar (g i) * b) := by
  apply lp.ext
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

private lemma axis_independent (s : Finset ℕ) (a : ℕ → ℝ)
    (h : (∑ i ∈ s, lp.single 1 i (a i) : V) = 0) (j : ℕ) (hj : j ∈ s) :
    a j = 0 := by
  have h' := congrArg (fun v : V => v j) h
  change ((⇑(∑ i ∈ s, lp.single 1 i (a i) : V)) j) = 0 at h'
  rw [lp.coeFn_sum] at h'
  simpa only [Finset.sum_apply, lp.coeFn_single, Finset.sum_pi_single, if_pos hj] using h'

end

end OMA.P_mo_157983

open OMA.P_mo_157983 in
theorem OMA.solution : type_of% @OMA.S_mo_157983.main := by
  exact ⟨inferInstance, inferInstance, inferInstance, action, D, action_isometry, denseD,
    fun _ => open_stabilizer, fun _ => fixed_support, no_complement,
    ⟨infiniteVector, stabilizer_infiniteVector⟩, decompose, axis_mem,
    fun g i => ⟨scalar (g i), axis_action g i⟩, axis_independent⟩
