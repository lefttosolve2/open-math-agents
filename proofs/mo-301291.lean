import OMAStatements.S_mo_301291

-- Problem: extending a biholomorphism of dense open subsets (MathOverflow 301291); refuted.
-- Counterexample with n = a = b = 3: X = Y = ℂ^3 (ideal ⊥), diffeomorphic to ℝ^6 by a real
-- linear isomorphism. On U = V = {z | z 0 ≠ 0} the involution h z = (1 / z 0, z 1, z 2) is a
-- biholomorphism, but no continuous H on ℂ^3 agrees with h on U: H (t, 0, 0) 0 = 1 / t is
-- unbounded as t → 0.

namespace OMA.P301291

open OMA.S_mo_301291

noncomputable def hmap (z : Fin 3 → ℂ) : Fin 3 → ℂ := fun i => if i = 0 then (z 0)⁻¹ else z i

def U : Set (Fin 3 → ℂ) := {z | z 0 ≠ 0}

theorem hmap_contDiff (k : ℕ) : ContDiffOn ℂ k hmap U := by
  rw [contDiffOn_pi]
  intro i
  by_cases hi : i = 0
  · subst hi
    simp only [hmap, if_true]
    exact ContDiffOn.inv ((contDiff_apply ℂ ℂ (0 : Fin 3)).contDiffOn) fun z hz => hz
  · simp only [hmap, hi, if_false]
    exact (contDiff_apply ℂ ℂ i).contDiffOn

theorem hmap_maps : Set.MapsTo hmap U U := by
  intro z hz
  simp only [U, Set.mem_ofPred_eq, hmap, if_true] at hz ⊢
  exact inv_ne_zero hz

theorem hmap_inv : Set.LeftInvOn hmap hmap U := by
  intro z hz
  funext i
  by_cases hi : i = 0
  · subst hi; simp [hmap]
  · simp [hmap, hi]

theorem real_equiv : Nonempty ((Fin 3 → ℂ) ≃L[ℝ] (Fin (2 * 3) → ℝ)) := by
  refine ⟨ContinuousLinearEquiv.ofFinrankEq ?_⟩
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex]

theorem memX (z : Fin 3 → ℂ) :
    z ∈ {z : Fin 3 → ℂ | ∀ p ∈ (⊥ : Ideal (MvPolynomial (Fin 3) ℂ)), MvPolynomial.eval z p = 0} := by
  intro p hp
  rw [Ideal.mem_bot] at hp
  simp [hp]

theorem U_open : IsOpen U := isOpen_ne_fun (continuous_apply 0) continuous_const

theorem U_dense (z : Fin 3 → ℂ) : z ∈ closure U := by
  by_cases hz : z 0 = 0
  · have e : Function.update z 0 (0 : ℂ) = z := by rw [← hz]; exact Function.update_eq_self 0 z
    refine mem_closure_of_tendsto (f := fun t : ℂ => Function.update z 0 t) (b := nhdsWithin 0 {0}ᶜ)
      ?_ ?_
    · have hc : Continuous (fun t : ℂ => Function.update z 0 t) :=
        continuous_const.update 0 continuous_id
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa [e] using this
    · exact eventually_nhdsWithin_of_forall fun t ht => by
        simpa [U] using ht
  · exact subset_closure hz

noncomputable def zt (t : ℂ) : Fin 3 → ℂ := fun i => if i = 0 then t else 0

theorem no_cont (H : (Fin 3 → ℂ) → (Fin 3 → ℂ)) (hc : Continuous H)
    (heq : Set.EqOn H hmap U) : False := by
  set φ : ℂ → ℂ := fun t => H (zt t) 0
  have hzt : Continuous zt := continuous_pi fun i => by
    by_cases hi : i = 0
    · simp only [zt, hi, if_true]; exact continuous_id
    · simp only [zt, hi, if_false]; exact continuous_const
  have hφ : Continuous φ := (continuous_apply 0).comp (hc.comp hzt)
  have hval : ∀ t : ℂ, t ≠ 0 → φ t = t⁻¹ := by
    intro t ht
    have hU : zt t ∈ U := by simp [U, zt, ht]
    simp only [φ, heq hU, hmap, zt, if_true]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (hφ.continuousAt (x := 0)) 1 one_pos
  set r : ℝ := min (δ / 2) (1 / (‖φ 0‖ + 2))
  have hr : 0 < r := lt_min (by linarith) (by positivity)
  have hrδ : r < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr2 : r ≤ 1 / (‖φ 0‖ + 2) := min_le_right _ _
  have ht0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hd := hball (x := (r : ℂ)) (by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]; exact hrδ)
  rw [hval _ ht0, dist_eq_norm] at hd
  have hinv : ‖((r : ℂ))⁻¹‖ = r⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hbig : ‖φ 0‖ + 2 ≤ r⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hr]
    simpa using hr2
  have := norm_sub_norm_le ((r : ℂ)⁻¹) (φ 0)
  rw [hinv] at this
  linarith

end OMA.P301291

open OMA.P301291 OMA.S_mo_301291 in
theorem OMA.solution : type_of% @OMA.S_mo_301291.main := by
  intro hmain
  obtain ⟨e⟩ := real_equiv
  have hsm : Algebra.Smooth ℂ (MvPolynomial (Fin 3) ℂ ⧸ (⊥ : Ideal (MvPolynomial (Fin 3) ℂ))) :=
    haveI : Algebra.Smooth ℂ (MvPolynomial (Fin 3) ℂ) := ⟨inferInstance, inferInstance⟩
    Algebra.Smooth.of_equiv (AlgEquiv.quotientBot ℂ _).symm
  have h1 := hmain 3 3 3 ⊥ ⊥ le_rfl Ideal.isPrime_bot Ideal.isPrime_bot hsm hsm
  simp only [] at h1
  have hd : diffeoOn ℝ {z : Fin 3 → ℂ |
      ∀ p ∈ (⊥ : Ideal (MvPolynomial (Fin 3) ℂ)), MvPolynomial.eval z p = 0} Set.univ e :=
    ⟨e.symm, Set.mapsTo_univ _ _, fun y _ => memX _, fun z _ => e.symm_apply_apply z,
      fun y _ => e.apply_symm_apply y, fun _ => e.contDiff.contDiffOn,
      fun _ => e.symm.contDiff.contDiffOn⟩
  obtain ⟨H, hH, heq⟩ := h1 ⟨e, hd⟩ ⟨e, hd⟩ U U hmap (fun z _ => memX z) (fun z _ => memX z)
    (continuous_subtype_val.isOpen_preimage _ U_open)
    (continuous_subtype_val.isOpen_preimage _ U_open)
    (fun z _ => U_dense z) (fun z _ => U_dense z)
    ⟨hmap, hmap_maps, hmap_maps, hmap_inv, hmap_inv, fun k => hmap_contDiff k,
      fun k => hmap_contDiff k⟩
  obtain ⟨_, _, _, _, _, hcd, _⟩ := hH
  have hXu : {z : Fin 3 → ℂ |
      ∀ p ∈ (⊥ : Ideal (MvPolynomial (Fin 3) ℂ)), MvPolynomial.eval z p = 0} = Set.univ :=
    Set.eq_univ_of_forall memX
  have hcont := (hcd 0).continuousOn
  rw [hXu] at hcont
  exact no_cont H (continuousOn_univ.1 hcont) heq
