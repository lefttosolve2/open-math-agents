import OMAStatements.S_mo_180229
import Mathlib

/-!
Take `Γ = ℝ`.  Since `#(ℕ → ℝ) = 𝔠^ℵ₀ = 𝔠`, there is a bijection `E : ℝ ≃ (ℕ → ℝ)`, so every
countably infinite subset of `Γ` is the range of `E γ` for some `γ`.  For each `γ` choose a
nonprincipal ultrafilter `V γ` containing that range (when it is infinite), and put
`(T x)(γ) = lim_{V γ} x`.  This is a norm one operator vanishing on `c₀(Γ)`.  Every uncountable
`M` contains a countably infinite set `N = range (E γ)`, and the indicator of `M` is sent to a
family whose coordinate `γ` is `1`.
-/

namespace OMA.S_mo_180229.Proof

open Filter Topology OMA.S_mo_180229

variable {𝕜 : Type*} [RCLike 𝕜] {Γ : Type}

theorem exists_lim (U : Ultrafilter Γ) (x : B Γ 𝕜) :
    ∃ a : 𝕜, Tendsto (fun i => x i) (U : Filter Γ) (𝓝 a) := by
  have hK : IsCompact (Metric.closedBall (0 : 𝕜) ‖x‖) := isCompact_closedBall 0 _
  have hle : ((U.map (fun i => x i) : Ultrafilter 𝕜) : Filter 𝕜) ≤
      𝓟 (Metric.closedBall 0 ‖x‖) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    apply Filter.univ_mem'
    intro i
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact lp.norm_apply_le_norm (by simp) x i
  obtain ⟨a, _, ha⟩ := hK.ultrafilter_le_nhds _ hle
  refine ⟨a, ?_⟩
  rw [Tendsto, ← Ultrafilter.coe_map]
  exact ha

noncomputable def ulim (U : Ultrafilter Γ) (x : B Γ 𝕜) : 𝕜 :=
  limUnder (U : Filter Γ) (fun i => x i)

theorem ulim_spec (U : Ultrafilter Γ) (x : B Γ 𝕜) :
    Tendsto (fun i => x i) (U : Filter Γ) (𝓝 (ulim U x)) :=
  tendsto_nhds_limUnder (exists_lim U x)

theorem ulim_eq (U : Ultrafilter Γ) (x : B Γ 𝕜) (a : 𝕜)
    (h : Tendsto (fun i => x i) (U : Filter Γ) (𝓝 a)) : ulim U x = a :=
  tendsto_nhds_unique (ulim_spec U x) h

theorem ulim_add (U : Ultrafilter Γ) (x y : B Γ 𝕜) :
    ulim U (x + y) = ulim U x + ulim U y := by
  apply ulim_eq
  have := (ulim_spec U x).add (ulim_spec U y)
  refine this.congr ?_
  intro i
  rfl

theorem ulim_smul (U : Ultrafilter Γ) (c : 𝕜) (x : B Γ 𝕜) :
    ulim U (c • x) = c * ulim U x := by
  apply ulim_eq
  have := (ulim_spec U x).const_mul c
  refine this.congr ?_
  intro i
  rfl

theorem norm_ulim_le (U : Ultrafilter Γ) (x : B Γ 𝕜) : ‖ulim U x‖ ≤ ‖x‖ := by
  have h := ((continuous_norm.tendsto _).comp (ulim_spec U x))
  apply le_of_tendsto h
  apply Filter.Eventually.of_forall
  intro i
  exact lp.norm_apply_le_norm (by simp) x i

/-- The operator, coordinatewise an ultrafilter limit. -/
noncomputable def Tlin (V : Γ → Ultrafilter Γ) : B Γ 𝕜 →ₗ[𝕜] B Γ 𝕜 where
  toFun x := ⟨fun γ => ulim (V γ) x, memℓp_infty ⟨‖x‖, by
    rintro _ ⟨γ, rfl⟩
    exact norm_ulim_le (V γ) x⟩⟩
  map_add' x y := by
    apply lp.ext
    funext γ
    show ulim (V γ) (x + y) = ulim (V γ) x + ulim (V γ) y
    exact ulim_add _ x y
  map_smul' c x := by
    apply lp.ext
    funext γ
    show ulim (V γ) (c • x) = c * ulim (V γ) x
    exact ulim_smul _ c x

noncomputable def T (V : Γ → Ultrafilter Γ) : B Γ 𝕜 →L[𝕜] B Γ 𝕜 :=
  (Tlin V).mkContinuous 1 (fun x => by
    rw [one_mul]
    apply lp.norm_le_of_forall_le (norm_nonneg x)
    intro γ
    exact norm_ulim_le (V γ) x)

theorem T_apply (V : Γ → Ultrafilter Γ) (x : B Γ 𝕜) (γ : Γ) :
    (T (𝕜 := 𝕜) V x : B Γ 𝕜) γ = ulim (V γ) x := rfl

theorem card_eq : Cardinal.mk ℝ = Cardinal.mk (ℕ → ℝ) := by
  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_real, Cardinal.mk_nat,
    Cardinal.continuum_power_aleph0]

noncomputable def E : ℝ ≃ (ℕ → ℝ) := Classical.choice (Cardinal.eq.1 card_eq)

open Classical in
/-- The set attached to the index `γ`: the range of `E γ` if infinite, else everything. -/
noncomputable def Nset (γ : ℝ) : Set ℝ := if (Set.range (E γ)).Infinite then Set.range (E γ) else Set.univ

theorem Nset_infinite (γ : ℝ) : (Nset γ).Infinite := by
  unfold Nset
  split_ifs with h
  · exact h
  · exact Set.infinite_univ

noncomputable def V (γ : ℝ) : Ultrafilter ℝ :=
  @Ultrafilter.of _ (cofinite ⊓ 𝓟 (Nset γ)) (Nset_infinite γ).cofinite_inf_principal_neBot

theorem V_le (γ : ℝ) : ((V γ : Ultrafilter ℝ) : Filter ℝ) ≤ cofinite ⊓ 𝓟 (Nset γ) :=
  @Ultrafilter.of_le _ _ (Nset_infinite γ).cofinite_inf_principal_neBot

end OMA.S_mo_180229.Proof

open Filter OMA.S_mo_180229 OMA.S_mo_180229.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_180229.main := by
  intro 𝕜 _
  refine ⟨ℝ, inferInstance, T (𝕜 := 𝕜) V, ?_, ?_⟩
  · intro x hx
    apply lp.ext
    funext γ
    rw [T_apply]
    show ulim (V γ) x = 0
    apply ulim_eq
    exact hx.mono_left ((V_le γ).trans inf_le_left)
  · rintro ⟨M, hM, hT⟩
    have hMinf : M.Infinite := fun hfin => hM hfin.countable
    let seq : ℕ → ℝ := fun n => (hMinf.natEmbedding M n : ℝ)
    have hseq_inj : Function.Injective seq := by
      intro a b h
      exact (hMinf.natEmbedding M).injective (Subtype.ext h)
    have hseqM : Set.range seq ⊆ M := by
      rintro _ ⟨n, rfl⟩
      exact (hMinf.natEmbedding M n).2
    set γ := E.symm seq
    have hEγ : E γ = seq := by simp [γ]
    have hN : Nset γ = Set.range seq := by
      unfold Nset
      rw [hEγ, if_pos (Set.infinite_range_of_injective hseq_inj)]
    classical
    let x : B ℝ 𝕜 := ⟨fun i => if i ∈ M then 1 else 0, memℓp_infty ⟨1, by
      rintro _ ⟨i, rfl⟩
      simp only
      split_ifs <;> simp⟩⟩
    have hx0 := hT x (fun i hi => by
      show (if i ∈ M then (1 : 𝕜) else 0) = 0
      rw [if_neg hi])
    have hcoord := congrArg (fun y : B ℝ 𝕜 => y γ) hx0
    simp only at hcoord
    rw [T_apply] at hcoord
    have hlim : ulim (V γ) x = 1 := by
      apply ulim_eq
      apply tendsto_const_nhds.congr'
      have hmem : Set.range seq ∈ ((V γ : Ultrafilter ℝ) : Filter ℝ) := by
        apply V_le γ
        rw [hN]
        exact mem_inf_of_right (mem_principal_self _)
      filter_upwards [hmem] with i hi
      show (1 : 𝕜) = if i ∈ M then 1 else 0
      rw [if_pos (hseqM hi)]
    rw [hlim] at hcoord
    exact one_ne_zero hcoord
