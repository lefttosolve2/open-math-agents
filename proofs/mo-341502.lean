import OMAStatements.S_mo_341502

-- Problem: Size of the orbit of a dense set
-- Upstream: formal-conjectures statements/mo-341502.lean:0 (declaration OMA.S_mo_341502.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Disproof. On `X = ℝ` with Lebesgue measure (no atoms, positive on open sets) take the injective,
continuous, non-affine map `φ(x) = x³ + x` and the set `A` of Liouville numbers, a dense `G_δ`
of measure zero. The orbit `⋃ₙ φⁿ(A)` is a countable union of images of a null set under
differentiable maps, hence null, so its complement has infinite measure, not `0`.
-/

open MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_341502.main) := by
  intro H
  let φ : ℝ → ℝ := fun x => x ^ 3 + x
  have hφd : Differentiable ℝ φ := by fun_prop
  have hφmono : StrictMono φ :=
    (Odd.strictMono_pow (by decide : Odd 3)).add strictMono_id
  have hφna : ¬ ∃ g : ℝ →ᵃ[ℝ] ℝ, ∀ x, φ x = g x := by
    rintro ⟨g, hg⟩
    have e : ∀ x : ℝ, g x = g.linear x + g 0 := fun x => by
      have := g.map_vadd 0 x
      simpa using this
    have h0 := hg 0
    have h1 := hg 1
    have h2 := hg 2
    rw [e] at h1 h2
    have hl : g.linear 2 = 2 * g.linear 1 := by
      have := g.linear.map_smul (2 : ℝ) 1
      simpa using this
    simp only [φ] at h0 h1 h2
    norm_num at h0 h1 h2
    linarith
  have hfull := H ℝ φ hφmono.injective hφd.continuous hφna {x | Liouville x} dense_liouville
    IsGδ.setOfPred_liouville volume (fun x => Real.volume_singleton)
    (fun U hU hne => hU.measure_pos volume hne)
  have hsub : OMA.S_mo_341502.orb φ {x | Liouville x} ⊆ ⋃ n : ℕ, φ^[n] '' {x | Liouville x} := by
    intro y hy
    simp only [OMA.S_mo_341502.orb, mem_iUnion, mem_range] at hy
    obtain ⟨a, ha, n, rfl⟩ := hy
    exact mem_iUnion.2 ⟨n, a, ha, rfl⟩
  have hnull : volume (OMA.S_mo_341502.orb φ {x | Liouville x}) = 0 := by
    refine measure_mono_null hsub ((measure_iUnion_null_iff).2 fun n => ?_)
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (volume : Measure ℝ)
      (hφd.iterate n).differentiableOn volume_setOfPred_liouville
  have huniv : volume (univ : Set ℝ) ≤ 0 := by
    calc volume (univ : Set ℝ) ≤ volume (OMA.S_mo_341502.orb φ {x | Liouville x}) +
          volume (OMA.S_mo_341502.orb φ {x | Liouville x})ᶜ := by
          rw [← union_compl_self (OMA.S_mo_341502.orb φ {x | Liouville x})]
          exact measure_union_le _ _
      _ = 0 := by rw [hnull, hfull, add_zero]
  rw [Real.volume_univ] at huniv
  exact absurd huniv (by simp)
