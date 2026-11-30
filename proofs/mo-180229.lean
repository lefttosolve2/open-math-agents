import OMAStatements.S_mo_180229

open OMA.S_mo_180229 Filter

private lemma ulim_exists_and_le {𝕜 : Type*} [RCLike 𝕜] (𝒰 : Ultrafilter ℕ)
    {f : ℕ → 𝕜} {R : ℝ} (hbd : ∀ n, ‖f n‖ ≤ R) :
    Tendsto f 𝒰 (nhds (limUnder 𝒰 f)) ∧ ‖limUnder 𝒰 f‖ ≤ R := by
  have hmem : ∀ n, f n ∈ Metric.closedBall (0 : 𝕜) R := fun n => by
    simpa [Metric.mem_closedBall, dist_zero_right] using hbd n
  have hcomp : IsCompact (Metric.closedBall (0 : 𝕜) R) := isCompact_closedBall 0 R
  have hle : (𝒰.map f : Filter 𝕜) ≤ Filter.principal (Metric.closedBall (0 : 𝕜) R) := by
    rw [Filter.le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
    exact Filter.Eventually.of_forall hmem
  obtain ⟨L, hL_mem, hL_tend⟩ := hcomp.ultrafilter_le_nhds (𝒰.map f) hle
  have htend : Tendsto f 𝒰 (nhds L) := hL_tend
  have heq : limUnder 𝒰 f = L := htend.limUnder_eq
  rw [heq]
  refine ⟨htend, ?_⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hL_mem

theorem OMA.solution : type_of% @OMA.S_mo_180229.main := by
  intro 𝕜 _
  classical
  let Γ : Type := ℕ → Bool
  have hunc : Uncountable Γ := by
    rw [← not_countable_iff]
    intro hc
    obtain ⟨g, hg⟩ := exists_surjective_nat Γ
    obtain ⟨n, hn⟩ := hg (fun k => !(g k k))
    have hnn := congrFun hn n
    cases h : g n n <;> simp [h] at hnn
  let e : Γ ≃ (ℕ → Γ) :=
    (Equiv.arrowCongr Nat.pairEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry ℕ ℕ Bool)
  let 𝒰 : Ultrafilter ℕ := Classical.choose (Ultrafilter.exists_le (Filter.cofinite : Filter ℕ))
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ Filter.cofinite :=
    Classical.choose_spec (Ultrafilter.exists_le (Filter.cofinite : Filter ℕ))
  let T_fun : B Γ 𝕜 → Γ → 𝕜 := fun x γ =>
    if Function.Injective (e γ) then limUnder 𝒰 (fun n => x (e γ n)) else 0
  have hT_tend : ∀ (x : B Γ 𝕜) (γ : Γ), Function.Injective (e γ) →
      Tendsto (fun n => x (e γ n)) 𝒰 (nhds (T_fun x γ)) ∧ ‖T_fun x γ‖ ≤ ‖x‖ := by
    intro x γ hinj
    dsimp only [T_fun]
    rw [if_pos hinj]
    exact ulim_exists_and_le 𝒰 (fun n => lp.norm_apply_le_norm (by simp) x (e γ n))
  have hT_bound : ∀ (x : B Γ 𝕜) (γ : Γ), ‖T_fun x γ‖ ≤ ‖x‖ := by
    intro x γ
    by_cases hinj : Function.Injective (e γ)
    · exact (hT_tend x γ hinj).2
    · dsimp only [T_fun]
      rw [if_neg hinj, norm_zero]
      exact norm_nonneg x
  let T_lp : B Γ 𝕜 → B Γ 𝕜 := fun x =>
    ⟨T_fun x, memℓp_infty ⟨‖x‖, Set.forall_mem_range.mpr (hT_bound x)⟩⟩
  let T_lin : B Γ 𝕜 →ₗ[𝕜] B Γ 𝕜 := {
    toFun := T_lp
    map_add' := fun x y => by
      ext γ
      change T_fun (x + y) γ = T_fun x γ + T_fun y γ
      by_cases hinj : Function.Injective (e γ)
      · have hx := (hT_tend x γ hinj).1
        have hy := (hT_tend y γ hinj).1
        have hadd : Tendsto (fun n => (x + y : B Γ 𝕜) (e γ n)) 𝒰 (nhds (T_fun x γ + T_fun y γ)) := by
          simpa using hx.add hy
        dsimp only [T_fun]
        rw [if_pos hinj]
        exact hadd.limUnder_eq
      · simp [T_fun, hinj]
    map_smul' := fun c x => by
      ext γ
      change T_fun (c • x) γ = c • T_fun x γ
      by_cases hinj : Function.Injective (e γ)
      · have hx := (hT_tend x γ hinj).1
        have hsmul : Tendsto (fun n => (c • x : B Γ 𝕜) (e γ n)) 𝒰 (nhds (c • T_fun x γ)) := by
          simpa using hx.const_smul c
        dsimp only [T_fun]
        rw [if_pos hinj]
        exact hsmul.limUnder_eq
      · simp [T_fun, hinj]
  }
  let T : B Γ 𝕜 →L[𝕜] B Γ 𝕜 :=
    LinearMap.mkContinuous T_lin 1 (fun x => by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg x) (hT_bound x))
  refine ⟨Γ, hunc, T, ?_, ?_⟩
  · intro x hx
    ext γ
    change T_fun x γ = 0
    by_cases hinj : Function.Injective (e γ)
    · have htend : Tendsto (fun n => x (e γ n)) 𝒰 (nhds 0) :=
        (hx.comp hinj.tendsto_cofinite).mono_left h𝒰_le
      dsimp only [T_fun]
      rw [if_pos hinj]
      exact htend.limUnder_eq
    · simp [T_fun, hinj]
  · rintro ⟨M, hM, hvanish⟩
    have hinf : M.Infinite := fun hfin => hM hfin.countable
    let emb := hinf.natEmbedding
    let s : ℕ → Γ := fun n => (emb n).1
    have hs_inj : Function.Injective s := fun a b h => emb.injective (Subtype.ext h)
    have hs_mem : ∀ n, s n ∈ M := fun n => (emb n).2
    let x_fun : Γ → 𝕜 := fun i => if i ∈ M then 1 else 0
    have hx_bd : ∀ i : Γ, ‖x_fun i‖ ≤ 1 := by
      intro i
      dsimp only [x_fun]
      split_ifs <;> simp
    let x : B Γ 𝕜 := ⟨x_fun, memℓp_infty ⟨1, Set.forall_mem_range.mpr hx_bd⟩⟩
    have hx_supp : ∀ i ∉ M, x i = 0 := by
      intro i hi
      change x_fun i = 0
      simp [x_fun, hi]
    have hTx0 : T x = 0 := hvanish x hx_supp
    let γ : Γ := e.symm s
    have hγ_eq : e γ = s := e.apply_symm_apply s
    have hTxγ : (T x) γ = 0 := by rw [hTx0]; rfl
    have hTxγ_one : (T x) γ = 1 := by
      change T_fun x γ = 1
      dsimp only [T_fun]
      rw [hγ_eq, if_pos hs_inj]
      have hconst : (fun n : ℕ => x (s n)) = (fun _ : ℕ => (1 : 𝕜)) := by
        funext n
        change x_fun (s n) = 1
        simp [x_fun, hs_mem n]
      rw [hconst]
      exact tendsto_const_nhds.limUnder_eq
    rw [hTxγ] at hTxγ_one
    exact zero_ne_one hTxγ_one
