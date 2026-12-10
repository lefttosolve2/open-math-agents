import OMAStatements.S_mo_347732


open scoped ContDiff Topology
open Filter

namespace OMA.MO347732

abbrev L1 (𝕜 : Type) [RCLike 𝕜] : Type := lp (fun _ : ℕ => 𝕜) 1

noncomputable def e (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : L1 𝕜 := lp.single 1 n (1 : 𝕜)

noncomputable def U : Ultrafilter ℕ := Filter.hyperfilter ℕ

noncomputable abbrev A (𝕜 : Type) [RCLike 𝕜] := OMA.S_mo_347732.smoothFunctions 𝕜 (L1 𝕜)

variable {𝕜 : Type} [RCLike 𝕜]

theorem norm_e (n : ℕ) : ‖e 𝕜 n‖ = 1 := by
  rw [e, lp.norm_single zero_lt_one, norm_one]

theorem q6 {u : ℕ → 𝕜} {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C) :
    Tendsto u (U : Filter ℕ) (𝓝 (limUnder (U : Filter ℕ) u)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : 𝕜) C).ultrafilter_le_nhds (U.map u) (by
    rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
    exact Filter.univ_mem' (fun n => by simpa using hu n))
  exact ⟨x, by rwa [Ultrafilter.coe_map] at hx⟩

noncomputable def q8 (L : L1 𝕜 →L[𝕜] 𝕜) : 𝕜 :=
  limUnder (U : Filter ℕ) (fun n => L (e 𝕜 n))

theorem q2 (L : L1 𝕜 →L[𝕜] 𝕜) (n : ℕ) : ‖L (e 𝕜 n)‖ ≤ ‖L‖ := by
  simpa [norm_e] using L.le_opNorm (e 𝕜 n)

theorem q1 (L : L1 𝕜 →L[𝕜] 𝕜) :
    Tendsto (fun n => L (e 𝕜 n)) (U : Filter ℕ) (𝓝 (q8 L)) :=
  q6 (q2 L)

theorem q4 {L : L1 𝕜 →L[𝕜] 𝕜} {a : 𝕜}
    (h : Tendsto (fun n => L (e 𝕜 n)) (U : Filter ℕ) (𝓝 a)) : q8 L = a :=
  tendsto_nhds_unique (q1 L) h

noncomputable def phi : (L1 𝕜 →L[𝕜] 𝕜) →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := q8
      map_add' := fun L₁ L₂ => q4 ((q1 L₁).add (q1 L₂))
      map_smul' := fun c L => q4 ((q1 L).const_smul c) }
    1 (fun L => by
      rw [one_mul]
      exact le_of_tendsto' ((continuous_norm.tendsto _).comp (q1 L))
        (q2 L))

theorem q7 (L : L1 𝕜 →L[𝕜] 𝕜) : phi L = q8 L := rfl

theorem qb (k : ℕ) : phi (lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) 1 k) = 0 := by
  rw [q7]
  apply q4
  apply tendsto_const_nhds.congr'
  have hk : ∀ᶠ n in (U : Filter ℕ), n ≠ k :=
    Filter.hyperfilter_le_cofinite (Filter.eventually_cofinite_ne k)
  filter_upwards [hk] with n hn
  change (0 : 𝕜) = (e 𝕜 n : ℕ → 𝕜) k
  rw [e, lp.coeFn_single, Pi.single_apply, if_neg (Ne.symm hn)]

theorem qa : phi (lp.tsumCLM 𝕜 ℕ 𝕜) = 1 := by
  rw [q7]
  apply q4
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  rw [lp.tsumCLM_apply, e, lp.coeFn_single, tsum_pi_single]

theorem mem_A {f : L1 𝕜 → 𝕜} (hf : ContDiff 𝕜 ∞ f) : f ∈ A 𝕜 := hf

theorem q3 (f : A 𝕜) : ContDiff 𝕜 ∞ (f : L1 𝕜 → 𝕜) := f.2

theorem q0 (f : A 𝕜) (x : L1 𝕜) :
    DifferentiableAt 𝕜 (f : L1 𝕜 → 𝕜) x :=
  (contDiff_infty_iff_fderiv.1 (q3 f)).1 x

theorem q5 (f : A 𝕜) :
    ContDiff 𝕜 ∞ (fun x => phi (fderiv 𝕜 (f : L1 𝕜 → 𝕜) x)) :=
  (phi (𝕜 := 𝕜)).contDiff.comp (contDiff_infty_iff_fderiv.1 (q3 f)).2

noncomputable def Dlin : A 𝕜 →ₗ[𝕜] A 𝕜 where
  toFun f := ⟨fun x => phi (fderiv 𝕜 (f : L1 𝕜 → 𝕜) x), mem_A (q5 f)⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    change phi (fderiv 𝕜 ((f : L1 𝕜 → 𝕜) + (g : L1 𝕜 → 𝕜)) x) =
      phi (fderiv 𝕜 (f : L1 𝕜 → 𝕜) x) + phi (fderiv 𝕜 (g : L1 𝕜 → 𝕜) x)
    rw [fderiv_add (q0 f x) (q0 g x), map_add]
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change phi (fderiv 𝕜 (c • (f : L1 𝕜 → 𝕜)) x) = c * phi (fderiv 𝕜 (f : L1 𝕜 → 𝕜) x)
    rw [fderiv_const_smul (q0 f x), map_smul, smul_eq_mul]

noncomputable def D : Derivation 𝕜 (A 𝕜) (A 𝕜) :=
  Derivation.mk' Dlin (fun f g => by
    apply Subtype.ext
    funext x
    change phi (fderiv 𝕜 ((f : L1 𝕜 → 𝕜) * (g : L1 𝕜 → 𝕜)) x) =
      (f : L1 𝕜 → 𝕜) x * phi (fderiv 𝕜 (g : L1 𝕜 → 𝕜) x) +
        (g : L1 𝕜 → 𝕜) x * phi (fderiv 𝕜 (f : L1 𝕜 → 𝕜) x)
    rw [fderiv_mul (q0 f x) (q0 g x), map_add,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul])

theorem q9 : ¬ OMA.S_mo_347732.ArisesFromVectorField (D (𝕜 := 𝕜)) := by
  rintro ⟨H, -, hH⟩
  have key : ∀ L : L1 𝕜 →L[𝕜] 𝕜, phi L = L (H 0) := by
    intro L
    have h := hH ⟨L, mem_A L.contDiff⟩ 0
    change phi (fderiv 𝕜 (L : L1 𝕜 → 𝕜) 0) = fderiv 𝕜 (L : L1 𝕜 → 𝕜) 0 (H 0) at h
    rwa [ContinuousLinearMap.fderiv] at h
  have hv : H 0 = 0 := by
    apply lp.ext
    funext k
    have h := key (lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) 1 k)
    rw [qb] at h
    exact h.symm
  have h := key (lp.tsumCLM 𝕜 ℕ 𝕜)
  rw [qa, hv, map_zero] at h
  exact one_ne_zero h

theorem exists_for (𝕜 : Type) [RCLike 𝕜] : OMA.S_mo_347732.ExistsNonVectorFieldDerivation 𝕜 :=
  ⟨L1 𝕜, inferInstance, inferInstance, inferInstance, D, q9⟩

end OMA.MO347732

theorem OMA.solution : type_of% @OMA.S_mo_347732.main :=
  ⟨OMA.MO347732.exists_for ℝ, OMA.MO347732.exists_for ℂ⟩
