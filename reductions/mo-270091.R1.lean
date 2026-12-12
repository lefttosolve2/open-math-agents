import OMAStatements.S_mo_270091

namespace OMA.R_mo_270091_R1

open OMA.S_mo_270091

private theorem eigenfunctional_zpow {V : Type} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] (T : V ≃L[ℂ] V) (f : V →L[ℂ] ℂ) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ x, f (T x) = c * f x) (n : ℤ) (x : V) :
    f ((T ^ n) x) = c ^ n * f x := by
  have hinv (y : V) : f (T.symm y) = c⁻¹ * f y := by
    calc
      f (T.symm y) = c⁻¹ * (c * f (T.symm y)) := by simp [hc]
      _ = c⁻¹ * f y := by rw [← h, T.apply_symm_apply]
  let u : ℂˣ := Units.mk0 c hc
  let P : (V ≃L[ℂ] V) × ℂˣ → Prop := fun p =>
    f (p.1 x) = (p.2 : ℂ) * f x
  have hp : P ((T, u) ^ n) := by
    apply zpow_induction_left (g := (T, u)) (P := P)
    · change f x = 1 * f x
      simp
    · intro a ha
      change f (T (a.1 x)) = (c * (a.2 : ℂ)) * f x
      rw [h, show f (a.1 x) = (a.2 : ℂ) * f x from ha, mul_assoc]
    · intro a ha
      change f (T.symm (a.1 x)) = (c⁻¹ * (a.2 : ℂ)) * f x
      rw [hinv, show f (a.1 x) = (a.2 : ℂ) * f x from ha, mul_assoc]
  change f ((((T, u) ^ n).1) x) = (↑(((T, u) ^ n).2) : ℂ) * f x at hp
  simpa [u, Units.val_zpow_eq_zpow_val] using hp

/-- A cyclic automorphism with a continuous expanding eigenfunctional has discrete powers. -/
private theorem cyclic_discrete {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (T : V ≃L[ℂ] V) (f : V →L[ℂ] ℂ) (hf : f ≠ 0) {c : ℂ} (hc : 1 < ‖c‖)
    (h : ∀ x, f (T x) = c * f x) :
    @DiscreteTopology (Subgroup.zpowers T) (strongTopology (Subgroup.zpowers T)) := by
  classical
  let A := Subgroup.zpowers T
  let _ : TopologicalSpace A := strongTopology A
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! hall
    exact hf (ContinuousLinearMap.ext fun y => hall y)
  have hc0 : c ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hc
    exact (by norm_num : ¬ (1 : ℝ) < 0) hc
  let e : A → ℝ := fun a => ‖f ((a : V ≃L[ℂ] V) x)‖
  have he : Continuous e :=
    (f.continuous.comp ((continuous_apply x).comp continuous_induced_dom)).norm
  have eval_pow (a : A) (n : ℤ) (hn : T ^ n = (a : V ≃L[ℂ] V)) :
      e a = ‖c‖ ^ n * ‖f x‖ := by
    change ‖f ((a : V ≃L[ℂ] V) x)‖ = _
    rw [← hn, eigenfunctional_zpow T f hc0 h n x, norm_mul, norm_zpow]
  have strict : StrictMono (fun n : ℤ => ‖c‖ ^ n * ‖f x‖) :=
    fun _ _ hnm => mul_lt_mul_of_pos_right (zpow_lt_zpow_right₀ hc hnm) (norm_pos_iff.mpr hx)
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro b
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp b.property
  let I := Set.Ioo (‖c‖ ^ (k - 1) * ‖f x‖) (‖c‖ ^ (k + 1) * ‖f x‖)
  have hset : e ⁻¹' I = {b} := by
    ext a
    change e a ∈ I ↔ a = b
    constructor
    · intro ha
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp a.property
      have ha' : ‖c‖ ^ (k - 1) * ‖f x‖ < ‖c‖ ^ n * ‖f x‖ ∧
          ‖c‖ ^ n * ‖f x‖ < ‖c‖ ^ (k + 1) * ‖f x‖ := by
        simpa only [I, Set.mem_Ioo, eval_pow a n hn] using ha
      have hleft : k - 1 < n := strict.lt_iff_lt.mp ha'.1
      have hright : n < k + 1 := strict.lt_iff_lt.mp ha'.2
      have hnk : n = k := by omega
      rw [hnk] at hn
      exact Subtype.ext (hn.symm.trans hk)
    · intro hab
      subst a
      change ‖c‖ ^ (k - 1) * ‖f x‖ < e b ∧ e b < ‖c‖ ^ (k + 1) * ‖f x‖
      rw [eval_pow b k hk]
      exact ⟨strict (show k - 1 < k by omega), strict (show k < k + 1 by omega)⟩
  rw [← hset]
  exact isOpen_Ioo.preimage he

/-- Construct a cyclic automorphism with a nonzero continuous eigenfunctional when the dual is nontrivial. -/
def H1 : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] [TopologicalSpace.SeparableSpace V],
    ¬ FiniteDimensional ℂ V → (∃ f : V →L[ℂ] ℂ, f ≠ 0) →
    ∃ (T : V ≃L[ℂ] V) (f : V →L[ℂ] ℂ) (c : ℂ) (v : V),
      f ≠ 0 ∧ c ≠ 0 ∧ (∀ x, f (T x) = c * f x) ∧
      Dense (Submodule.span ℂ (Set.range (fun n : ℤ => (T ^ n) v)) : Set V)

/-- The construction for spaces with trivial continuous dual. -/
def H2 : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] [TopologicalSpace.SeparableSpace V],
    ¬ FiniteDimensional ℂ V → (∀ f : V →L[ℂ] ℂ, f = 0) →
    ∃ A : Subgroup (V ≃L[ℂ] V),
      (∀ S T : A, S * T = T * S) ∧ @DiscreteTopology A (strongTopology A) ∧
      ∃ v : V, Dense (Submodule.span ℂ (Set.range fun T : A => (T : V ≃L[ℂ] V) v) : Set V)

theorem main : H1 → H2 → type_of% @OMA.S_mo_270091.main := by
  classical
  intro hcyclic htrivial V _ _ _ _ _ _ _ hinfinite
  by_cases hdual : ∃ f : V →L[ℂ] ℂ, f ≠ 0
  · obtain ⟨T, f, c, v, hf, hc, heigen, hdense⟩ := hcyclic V hinfinite hdual
    let u : ℂˣ := Units.mk0 (2 / c) (div_ne_zero (by norm_num) hc)
    let scale : ℂˣ →* (V ≃L[ℂ] V) := ContinuousLinearEquiv.smulLeft
    let S := scale u * T
    have hscale (z : ℂˣ) (x : V) : scale z x = (z : ℂ) • x := rfl
    have hcomm : Commute (scale u) T := by
      show scale u * T = T * scale u
      ext x
      change scale u (T x) = T (scale u x)
      rw [hscale, hscale, map_smul]
    have heigenS (x : V) : f (S x) = 2 * f x := by
      change f (scale u (T x)) = _
      rw [hscale, map_smul, heigen, smul_eq_mul]
      change (2 / c) * (c * f x) = _
      rw [← mul_assoc, div_mul_cancel₀ _ hc]
    have hdenseS : Dense (Submodule.span ℂ (Set.range fun n : ℤ => (S ^ n) v) : Set V) := by
      apply hdense.mono
      apply Submodule.span_le.mpr
      rintro _ ⟨n, rfl⟩
      have hp : (S ^ n) v = (↑(u ^ n) : ℂ) • (T ^ n) v := by
        change ((scale u * T) ^ n) v = _
        rw [hcomm.mul_zpow, ← scale.map_zpow]
        exact hscale (u ^ n) ((T ^ n) v)
      have hv := (Submodule.span ℂ (Set.range fun k : ℤ => (S ^ k) v)).smul_mem
        (↑((u ^ n)⁻¹) : ℂ) (Submodule.subset_span ⟨n, rfl⟩)
      change (↑((u ^ n)⁻¹) : ℂ) • (S ^ n) v ∈ _ at hv
      rwa [hp, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at hv
    have hexpand : 1 < ‖(2 : ℂ)‖ := by
      norm_num [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
    refine ⟨Subgroup.zpowers S, ?_, cyclic_discrete S f hf hexpand heigenS, v, ?_⟩
    · intro a b
      apply Subtype.ext
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp a.property
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp b.property
      change (a : V ≃L[ℂ] V) * (b : V ≃L[ℂ] V) =
        (b : V ≃L[ℂ] V) * (a : V ≃L[ℂ] V)
      rw [← hm, ← hn, ← zpow_add, ← zpow_add, add_comm m n]
    · apply hdenseS.mono
      exact Submodule.span_mono (Set.range_subset_iff.mpr fun n =>
        ⟨⟨S ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩⟩, rfl⟩)
  · exact htrivial V hinfinite (by simpa only [not_exists, not_ne_iff] using hdual)

end OMA.R_mo_270091_R1
