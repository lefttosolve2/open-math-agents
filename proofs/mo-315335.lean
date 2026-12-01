import OMAStatements.S_mo_315335
import Mathlib

-- Problem: Connectness of $K$ and the existence of non-trivial $M$-summands on $C_0(K)$
-- Upstream: formal-conjectures statements/mo-315335.lean:0 (declaration OMA.S_mo_315335.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Disproof: M-projections of C_0(K) are multiplications by indicators of clopen sets;
-- a connected K has no nontrivial clopen set.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315335.main) := by
  rintro ⟨K, _, _, _, _, E, ⟨_, F, hc, hnorm⟩, hbot, htop⟩
  set P := E.projection F hc with hP
  set Q := F.projection E hc.symm with hQ
  have hPQ : ∀ f, P f + Q f = f := fun f => Submodule.projection_add_projection_eq_self hc f
  have hPQx : ∀ f y, P f y + Q f y = f y := fun f y => by
    rw [← ZeroAtInftyContinuousMap.add_apply, hPQ]
  have hPm : ∀ f, P f ∈ E := fun f => Submodule.projection_apply_mem hc f
  have hQm : ∀ f, Q f ∈ F := fun f => Submodule.projection_apply_mem hc.symm f
  -- evaluation bound
  have hev : ∀ (f : (ZeroAtInftyContinuousMap K ℝ)) y, |f y| ≤ ‖f‖ := fun f y => by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, ← Real.norm_eq_abs]
    exact (f.toBCF).norm_coe_le_norm y
  have hnle : ∀ (f : (ZeroAtInftyContinuousMap K ℝ)) (C : ℝ), 0 ≤ C → (∀ y, |f y| ≤ C) → ‖f‖ ≤ C := fun f C hC h => by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact (BoundedContinuousFunction.norm_le hC).2 (fun y => by
      rw [Real.norm_eq_abs]; exact h y)
  have hPn : ∀ f, ‖P f‖ ≤ ‖f‖ := fun f => by
    have := hnorm _ (hPm f) _ (hQm f); rw [hPQ] at this; rw [this]; exact le_max_left _ _
  have hQn : ∀ f, ‖Q f‖ ≤ ‖f‖ := fun f => by
    have := hnorm _ (hPm f) _ (hQm f); rw [hPQ] at this; rw [this]; exact le_max_right _ _
  have hsum : ∀ e ∈ E, ∀ w ∈ F, ∀ y, e y + w y ≤ max ‖e‖ ‖w‖ := fun e he w hw y => by
    rw [← hnorm e he w hw, ← ZeroAtInftyContinuousMap.add_apply]
    exact (le_abs_self _).trans (hev _ y)
  -- Urysohn bump
  have hbump : ∀ (x : K) (V : Set K), IsOpen V → x ∈ V → ∃ g : (ZeroAtInftyContinuousMap K ℝ), g x = 1 ∧
      (∀ y, 0 ≤ g y ∧ g y ≤ 1) ∧ ∀ y, g y ≠ 0 → y ∈ V := by
    intro x V hV hx
    obtain ⟨g, hg1, hg0, hgc, hgI⟩ := exists_continuous_one_zero_of_isCompact
      (isCompact_singleton (x := x)) hV.isClosed_compl
      (Set.disjoint_singleton_left.2 (fun h => h hx))
    refine ⟨⟨g, hgc.is_zero_at_infty⟩, hg1 rfl, fun y => hgI y, fun y hy => ?_⟩
    by_contra h
    exact hy (hg0 h)
  -- Lemma B0
  have hB0 : ∀ (x : K) (h g : (ZeroAtInftyContinuousMap K ℝ)), g x = 1 → (∀ y, 0 ≤ g y ∧ g y ≤ 1) →
      (∀ y, g y ≠ 0 → h y = 0) → Q h x = 0 := by
    intro x h g hgx hg01 hgh
    set c : ℝ := (‖h‖ + 1)⁻¹ with hc
    have hcpos : 0 < c := inv_pos.2 (by positivity)
    set h' : (ZeroAtInftyContinuousMap K ℝ) := c • h with hh'
    have hh'y : ∀ y, h' y = c * h y := fun y => rfl
    have hh'1 : ∀ y, |h' y| ≤ 1 := fun y => by
      rw [hh'y, abs_mul, abs_of_pos hcpos]
      have := hev h y
      rw [hc, inv_mul_le_iff₀ (by positivity)]
      linarith
    have hgh' : ∀ y, g y ≠ 0 → h' y = 0 := fun y hy => by rw [hh'y, hgh y hy, mul_zero]
    have hp : ‖g + h'‖ ≤ 1 := hnle _ 1 zero_le_one (fun y => by
      rw [ZeroAtInftyContinuousMap.add_apply]
      by_cases hy : g y = 0
      · rw [hy, zero_add]; exact hh'1 y
      · rw [hgh' y hy, add_zero, abs_of_nonneg (hg01 y).1]; exact (hg01 y).2)
    have hm : ‖g - h'‖ ≤ 1 := hnle _ 1 zero_le_one (fun y => by
      rw [ZeroAtInftyContinuousMap.sub_apply]
      by_cases hy : g y = 0
      · rw [hy, zero_sub, abs_neg]; exact hh'1 y
      · rw [hgh' y hy, sub_zero, abs_of_nonneg (hg01 y).1]; exact (hg01 y).2)
    have hx0 : h' x = 0 := hgh' x (by rw [hgx]; exact one_ne_zero)
    have s1 := hsum _ (hPm (g + h')) _ (hQm (g - h')) x
    have s2 := hsum _ (hPm (g - h')) _ (hQm (g + h')) x
    have m1 : max ‖P (g + h')‖ ‖Q (g - h')‖ ≤ 1 := max_le ((hPn _).trans hp) ((hQn _).trans hm)
    have m2 : max ‖P (g - h')‖ ‖Q (g + h')‖ ≤ 1 := max_le ((hPn _).trans hm) ((hQn _).trans hp)
    have e1 := hPQx (g + h') x
    have e2 := hPQx (g - h') x
    rw [ZeroAtInftyContinuousMap.add_apply, hgx, hx0] at e1
    rw [ZeroAtInftyContinuousMap.sub_apply, hgx, hx0] at e2
    have hQa : Q (g + h') x = Q g x + Q h' x := by
      rw [map_add, ZeroAtInftyContinuousMap.add_apply]
    have hQs : Q (g - h') x = Q g x - Q h' x := by
      rw [map_sub, ZeroAtInftyContinuousMap.sub_apply]
    have hQh' : Q h' x = 0 := by linarith
    have : Q h' x = c * Q h x := by
      rw [hh', map_smul, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]
    rw [this] at hQh'
    exact (mul_eq_zero.1 hQh').resolve_left hcpos.ne'
  -- Lemma B
  have hB : ∀ (x : K) (f : (ZeroAtInftyContinuousMap K ℝ)), f x = 0 → Q f x = 0 := by
    intro x f hfx
    refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    rw [zero_add]
    let φ : ℝ → ℝ := fun t => t - max (-ε) (min ε t)
    have hφc : Continuous φ := by fun_prop
    have hφ0 : φ 0 = 0 := by simp [φ, hε.le]
    let f2 : (ZeroAtInftyContinuousMap K ℝ) := ⟨⟨fun y => φ (f y), hφc.comp f.continuous⟩, by
      have := (hφc.tendsto 0).comp f.zero_at_infty'
      rw [hφ0] at this; exact this⟩
    have hf2 : ∀ y, f2 y = φ (f y) := fun y => rfl
    have hf1 : ‖f - f2‖ ≤ ε := hnle _ ε hε.le (fun y => by
      rw [ZeroAtInftyContinuousMap.sub_apply, hf2]
      simp only [φ, sub_sub_cancel, abs_le]
      constructor
      · exact le_max_left _ _
      · exact max_le (by linarith) (min_le_left _ _))
    have hQ2 : Q f2 x = 0 := by
      obtain ⟨g, hgx, hg01, hgV⟩ := hbump x {y | |f y| < ε}
        (isOpen_lt (continuous_abs.comp f.continuous) continuous_const)
        (by simp [hfx, hε])
      refine hB0 x f2 g hgx hg01 (fun y hy => ?_)
      have hy' : |f y| < ε := hgV y hy
      rw [hf2]
      simp only [φ]
      rw [abs_lt] at hy'
      rw [min_eq_right hy'.2.le, max_eq_right hy'.1.le, sub_self]
    have : Q f x = Q (f - f2) x + Q f2 x := by
      rw [← ZeroAtInftyContinuousMap.add_apply, ← map_add, sub_add_cancel]
    rw [this, hQ2, add_zero]
    exact (hev _ x).trans ((hQn _).trans hf1)
  have hBP : ∀ (x : K) (f : (ZeroAtInftyContinuousMap K ℝ)), f x = 0 → P f x = 0 := by
    intro x f hfx
    have := hPQx f x
    rw [hB x f hfx, hfx] at this
    linarith
  -- Lemma A
  have hA : ∀ x : K, (∀ e ∈ E, e x = 0) ∨ (∀ w ∈ F, w x = 0) := by
    intro x
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨e, he, hex⟩, ⟨w, hw, hwx⟩⟩ := hcon
    obtain ⟨g, hgx, -, -⟩ := hbump x Set.univ isOpen_univ trivial
    have h1 := hBP x (w - w x • g) (by
      rw [ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.smul_apply, hgx,
        smul_eq_mul, mul_one, sub_self])
    have h2 := hB x (e - e x • g) (by
      rw [ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.smul_apply, hgx,
        smul_eq_mul, mul_one, sub_self])
    rw [map_sub, map_smul, Submodule.projection_apply_of_mem_right hc hw,
      ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.smul_apply] at h1
    rw [map_sub, map_smul, Submodule.projection_apply_of_mem_right hc.symm he,
      ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.smul_apply] at h2
    simp only [ZeroAtInftyContinuousMap.zero_apply, smul_eq_mul, zero_sub, neg_eq_zero] at h1 h2
    have ha := (mul_eq_zero.1 h1).resolve_left hwx
    have hb := (mul_eq_zero.1 h2).resolve_left hex
    have := hPQx g x
    rw [ha, hb, hgx] at this
    norm_num at this
  -- clopen argument
  set S : Set K := {y | ∀ w ∈ F, w y = 0} with hS
  set T : Set K := {y | ∀ e ∈ E, e y = 0} with hT
  have hST : ∀ y, y ∈ S → y ∈ T → False := by
    intro y hyS hyT
    obtain ⟨g, hgx, -, -⟩ := hbump y Set.univ isOpen_univ trivial
    have := hPQx g y
    rw [hyT _ (hPm g), hyS _ (hQm g), hgx] at this
    norm_num at this
  have hTc : IsClosed T := by
    have : T = ⋂ e ∈ E, {y | (e : (ZeroAtInftyContinuousMap K ℝ)) y = 0} := by ext y; simp [hT]
    rw [this]
    exact isClosed_biInter (fun e _ => isClosed_eq e.continuous continuous_const)
  have hSc : IsClosed S := by
    have : S = ⋂ w ∈ F, {y | (w : (ZeroAtInftyContinuousMap K ℝ)) y = 0} := by ext y; simp [hS]
    rw [this]
    exact isClosed_biInter (fun e _ => isClosed_eq e.continuous continuous_const)
  have hSeq : S = Tᶜ := by
    ext y
    constructor
    · intro hy hyT; exact hST y hy hyT
    · intro hy; exact (hA y).resolve_left hy
  have hcl : IsClopen S := ⟨hSc, by rw [hSeq]; exact hTc.isOpen_compl⟩
  rcases isClopen_iff.1 hcl with h | h
  · -- S = ∅, so T = univ, E = ⊥
    apply hbot
    rw [Submodule.eq_bot_iff]
    intro e he
    ext y
    have : y ∈ T := by
      by_contra hy
      have : y ∈ S := by rw [hSeq]; exact hy
      rw [h] at this; exact this
    exact this e he
  · -- S = univ, F = ⊥, E = ⊤
    apply htop
    have hF : F = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw
      ext y
      have : y ∈ S := by rw [h]; trivial
      exact this w hw
    rw [hF] at hc
    simpa using hc.sup_eq_top
