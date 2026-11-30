import OMAStatements.S_mo_235276

-- Problem: Multidimensional integrals that diverge by oscillation
-- Upstream: formal-conjectures statements/mo-235276.lean:0 (declaration OMA.S_mo_235276.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Let `A` be the compactly supported integrable functions and `B` the span of the periodic
mean-zero functions. For `p ≠ 0` let `Δ_p f = f(· + p) - f`. The operators `Δ_p` commute, and
`Δ_p` kills a function with period `p`, so every `h ∈ B` is killed by a finite product of `Δ_p`'s
with nonzero `p` (one period from each summand). Each `Δ_p` maps compactly supported functions
to compactly supported ones, and is injective on them: if `h(x + p) = h(x)` for all `x` then
`h(x) = h(x + n p)` vanishes for `n` large. Hence `A ∩ B = 0`, so the integral on `A` and the
zero functional on `B` glue (`LinearPMap.sup`) to a linear functional on `A ⊔ B`.
-/

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_235276.main := by
  intro d hd
  -- difference operators
  let Δ : (Fin d → ℝ) → Module.End ℝ ((Fin d → ℝ) → ℝ) := fun p =>
    { toFun := fun f x => f (x + p) - f x
      map_add' := fun f g => by funext x; simp only [Pi.add_apply]; ring
      map_smul' := fun c f => by funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have Δapply : ∀ p f x, Δ p f x = f (x + p) - f x := fun _ _ _ => rfl
  have Δcomm : ∀ p q, Commute (Δ p) (Δ q) := by
    intro p q
    apply LinearMap.ext; intro f; funext x
    show Δ p (Δ q f) x = Δ q (Δ p f) x
    simp only [Δapply, add_right_comm x p q]
    ring
  let D : List (Fin d → ℝ) → Module.End ℝ ((Fin d → ℝ) → ℝ) := fun ps => (ps.map Δ).prod
  have Dcomm : ∀ ps qs, Commute (D ps) (D qs) := by
    intro ps qs
    apply Commute.list_prod_left
    intro a ha
    apply Commute.list_prod_right
    intro b hb
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hb
    exact Δcomm p q
  -- compact support is preserved by `Δ`
  have Δcpt : ∀ p (f : (Fin d → ℝ) → ℝ), HasCompactSupport f → HasCompactSupport (Δ p f) := by
    intro p f hf
    have h1 : HasCompactSupport (f ∘ (Homeomorph.addRight p)) := hf.comp_homeomorph _
    exact h1.sub hf
  have Dcpt : ∀ ps (f : (Fin d → ℝ) → ℝ), HasCompactSupport f → HasCompactSupport (D ps f) := by
    intro ps
    induction ps with
    | nil => intro f hf; simpa [D] using hf
    | cons p ps ih =>
      intro f hf
      show HasCompactSupport (((Δ p) * D ps) f)
      exact Δcpt p _ (ih f hf)
  -- `Δ_p` is injective on compactly supported functions
  have inj1 : ∀ p : Fin d → ℝ, p ≠ 0 → ∀ g : (Fin d → ℝ) → ℝ, HasCompactSupport g →
      Δ p g = 0 → g = 0 := by
    intro p hp g hg hΔ
    have hper : ∀ x, g (x + p) = g x := fun x => by
      have := congrFun hΔ x; rw [Δapply] at this; simpa [sub_eq_zero] using this
    have hn : ∀ (n : ℕ) x, g (x + n • p) = g x := by
      intro n; induction n with
      | zero => intro x; simp
      | succ k ih => intro x; rw [succ_nsmul, ← add_assoc, hper, ih]
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)).1
      hg.isCompact.isBounded
    funext x
    by_contra hx
    have hpn : 0 < ‖p‖ := norm_pos_iff.2 hp
    obtain ⟨n, hn'⟩ := exists_nat_gt ((R + ‖x‖) / ‖p‖)
    have hmem : x + n • p ∈ tsupport g := subset_tsupport _ (by rw [Function.mem_support, hn]; exact hx)
    have hb := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    have h1 : ‖n • p‖ ≤ ‖x + n • p‖ + ‖x‖ := by
      calc ‖n • p‖ = ‖(x + n • p) - x‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖x + n • p‖ + ‖x‖ := norm_sub_le _ _
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at h1
    rw [Nat.cast_smul_eq_nsmul] at h1
    have h2 : R + ‖x‖ < n * ‖p‖ := by rwa [div_lt_iff₀ hpn] at hn'
    linarith
  have injD : ∀ ps : List (Fin d → ℝ), (∀ p ∈ ps, p ≠ 0) → ∀ h : (Fin d → ℝ) → ℝ,
      HasCompactSupport h → D ps h = 0 → h = 0 := by
    intro ps
    induction ps with
    | nil => intro _ h _ hD; simpa [D] using hD
    | cons p ps ih =>
      intro hps h hh hD
      have hD' : Δ p (D ps h) = 0 := hD
      have := inj1 p (hps p (List.mem_cons_self ..)) _ (Dcpt ps h hh) hD'
      exact ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) h hh this
  -- the submodules
  let A : Submodule ℝ ((Fin d → ℝ) → ℝ) :=
    { carrier := {f | HasCompactSupport f ∧ Integrable f}
      add_mem' := fun ha hb => ⟨ha.1.add hb.1, ha.2.add hb.2⟩
      zero_mem' := ⟨HasCompactSupport.zero, integrable_zero _ _ _⟩
      smul_mem' := fun c f hf => ⟨hf.1.smul_left, by exact hf.2.smul c⟩ }
  let B : Submodule ℝ ((Fin d → ℝ) → ℝ) :=
    Submodule.span ℝ {f | OMA.S_mo_235276.PeriodicMeanZero f}
  have kill : ∀ h ∈ B, ∃ ps : List (Fin d → ℝ), (∀ p ∈ ps, p ≠ 0) ∧ D ps h = 0 := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨b, hper, -, -⟩ := hf
      refine ⟨[b ⟨0, hd⟩], by simpa using b.ne_zero _, ?_⟩
      show (Δ (b ⟨0, hd⟩) * 1) f = 0
      rw [mul_one]
      funext x
      rw [Δapply, hper ⟨0, hd⟩ x, sub_self]; rfl
    | zero => exact ⟨[], by simp, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨ps, hps, hpx⟩ := hx
      obtain ⟨qs, hqs, hqy⟩ := hy
      refine ⟨ps ++ qs, fun p hp => ?_, ?_⟩
      · rcases List.mem_append.1 hp with h | h
        · exact hps p h
        · exact hqs p h
      · have hDa : D (ps ++ qs) = D ps * D qs := by simp [D, List.map_append, List.prod_append]
        rw [hDa, map_add]
        show D ps (D qs x) + D ps (D qs y) = 0
        rw [hqy, map_zero, add_zero]
        have := congrArg (fun T : Module.End ℝ _ => T x) (Dcomm ps qs).eq
        simp only [Module.End.mul_apply] at this
        rw [this, hpx, map_zero]
    | smul c x _ hx =>
      obtain ⟨ps, hps, hpx⟩ := hx
      exact ⟨ps, hps, by rw [map_smul, hpx, smul_zero]⟩
  -- the two partial functionals
  let L : A →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, (f : (Fin d → ℝ) → ℝ) x
      map_add' := fun f g => integral_add f.2.2 g.2.2
      map_smul' := fun c f => integral_smul c _ }
  let fA : (((Fin d → ℝ) → ℝ)) →ₗ.[ℝ] ℝ := { domain := A, toFun := L }
  let fB : (((Fin d → ℝ) → ℝ)) →ₗ.[ℝ] ℝ := { domain := B, toFun := 0 }
  have H : ∀ (x : fA.domain) (y : fB.domain), (x : (Fin d → ℝ) → ℝ) = y → fA x = fB y := by
    intro x y hxy
    have hxB : (x : (Fin d → ℝ) → ℝ) ∈ B := hxy ▸ y.2
    obtain ⟨ps, hps, hD⟩ := kill _ hxB
    have hx0 : (x : (Fin d → ℝ) → ℝ) = 0 := injD ps hps _ x.2.1 hD
    show ∫ z, (x : (Fin d → ℝ) → ℝ) z = (0 : B →ₗ[ℝ] ℝ) y
    rw [hx0, LinearMap.zero_apply]
    simp
  refine ⟨(fA.sup fB H).domain, (fA.sup fB H).toFun, ?_, ?_⟩
  · intro f hc hi
    have hfA : f ∈ A := ⟨hc, hi⟩
    refine ⟨Submodule.mem_sup_left hfA, ?_⟩
    have key := LinearPMap.sup_apply H ⟨f, hfA⟩ 0 ⟨f, Submodule.mem_sup_left hfA⟩ (by simp)
    refine key.trans ?_
    show (∫ x, f x) + (0 : B →ₗ[ℝ] ℝ) 0 = ∫ x, f x
    simp
  · intro f hf
    have hfB : f ∈ B := Submodule.subset_span hf
    refine ⟨Submodule.mem_sup_right hfB, ?_⟩
    have key := LinearPMap.sup_apply H 0 ⟨f, hfB⟩ ⟨f, Submodule.mem_sup_right hfB⟩ (by simp)
    refine key.trans ?_
    show L 0 + (0 : B →ₗ[ℝ] ℝ) ⟨f, hfB⟩ = 0
    simp
