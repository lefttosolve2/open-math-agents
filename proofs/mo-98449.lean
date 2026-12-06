import OMAStatements.S_mo_98449

namespace OMA.Aux

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]

lemma refl_helper (F : Submodule 𝕜 V) [FiniteDimensional 𝕜 F]
    (g : Module.Dual 𝕜 (StrongDual 𝕜 F)) : ∃ e₀ : F, ∀ ψ : StrongDual 𝕜 F, g ψ = ψ e₀ := by
  let L : Module.Dual 𝕜 F ≃ₗ[𝕜] StrongDual 𝕜 F := LinearMap.toContinuousLinearMap
  let g'' : Module.Dual 𝕜 (Module.Dual 𝕜 F) := g ∘ₗ L.toLinearMap
  refine ⟨(Module.evalEquiv 𝕜 F).symm g'', fun ψ => ?_⟩
  have h := congrArg (fun G => G (ψ : Module.Dual 𝕜 F)) ((Module.evalEquiv 𝕜 F).apply_symm_apply g'')
  simp only [Module.evalEquiv_apply, Module.Dual.eval_apply] at h
  rw [show ψ ((Module.evalEquiv 𝕜 F).symm g'') = (ψ : F →ₗ[𝕜] 𝕜) ((Module.evalEquiv 𝕜 F).symm g'') from rfl, h]
  show g ψ = g (L (ψ : F →ₗ[𝕜] 𝕜))
  congr 1

lemma interp [CompleteSpace X] (F : Submodule 𝕜 V) [FiniteDimensional 𝕜 F]
    (ι : V →L[𝕜] StrongDual 𝕜 X) (hinj : ∀ v ∈ F, ι v = 0 → v = 0)
    (ψ : V →L[𝕜] 𝕜) (M : ℝ) (hM : 0 < M) (h : ∀ v ∈ F, ‖ψ v‖ ≤ M * ‖ι v‖) :
    ∃ x : X, (∀ v ∈ F, ι v x = ψ v) ∧ ‖x‖ ≤ 2 * M := by
  let R : X →L[𝕜] StrongDual 𝕜 F := (ι.comp F.subtypeL).flip
  have hR : ∀ x (v : F), R x v = ι v x := fun x v => rfl
  let φ : StrongDual 𝕜 F := ψ.comp F.subtypeL
  have hsurj : Function.Surjective R := by
    refine (LinearMap.range_eq_top (f := (R : X →ₗ[𝕜] StrongDual 𝕜 F))).mp ?_
    by_contra hne
    obtain ⟨g, hg0, hgk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    obtain ⟨e₀, he₀⟩ := refl_helper F g
    have hz : ι e₀ = 0 := by
      ext x
      have : g (R x) = 0 := hgk ⟨x, rfl⟩
      rw [he₀, hR] at this
      simpa using this
    have : e₀ = 0 := Subtype.ext (hinj _ e₀.2 hz)
    apply hg0
    ext ψ'
    simp [he₀, this]
  have hopen : IsOpen (R '' Metric.ball (0:X) (2 * M)) := R.isOpenMap hsurj _ Metric.isOpen_ball
  have hconv : Convex ℝ (R '' Metric.ball (0:X) (2 * M)) := by
    let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    refine (convex_ball (0:X) (2 * M)).is_linear_image (f := R) ⟨fun a b => map_add R a b, fun t a => ?_⟩
    ext v
    rw [smul_apply, hR, hR, RCLike.real_smul_eq_coe_smul (K := 𝕜) t a, map_smul,
      RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  by_cases hφ : φ ∈ R '' Metric.ball (0:X) (2 * M)
  · obtain ⟨x, hx, hxφ⟩ := hφ
    refine ⟨x, fun v hv => ?_, ?_⟩
    · have := congrArg (fun G => G ⟨v, hv⟩) hxφ
      simpa [hR, φ] using this
    · have := mem_ball_zero_iff.mp hx
      linarith
  exfalso
  obtain ⟨f, hf⟩ := RCLike.geometric_hahn_banach_open_point (𝕜 := 𝕜) hconv hopen hφ
  obtain ⟨e₀, he₀⟩ := refl_helper F f.toLinearMap
  have hfe : ∀ G, f G = G e₀ := fun G => he₀ G
  have key : ∀ x : X, ‖x‖ < 2 * M → RCLike.re (ι e₀ x) < RCLike.re (ψ e₀) := by
    intro x hx
    have := hf (R x) ⟨x, mem_ball_zero_iff.mpr hx, rfl⟩
    rw [hfe, hfe] at this
    simpa [hR, φ] using this
  set s0 := RCLike.re (ψ (e₀ : V)) with hs0
  have hs0pos : 0 < s0 := by
    have := key 0 (by simp; linarith)
    simpa using this
  have hs0le : s0 ≤ M * ‖ι e₀‖ := (RCLike.re_le_norm _).trans (h _ e₀.2)
  have hιpos : 0 < ‖ι e₀‖ := by
    by_contra hh
    push Not at hh
    nlinarith [norm_nonneg (ι e₀)]
  have hr : s0 / (2 * M) < ‖ι e₀‖ := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨x₁, hx₁, hlt⟩ := (ι e₀).exists_lt_apply_of_lt_opNorm hr
  set a := ι e₀ x₁ with ha
  have hapos : 0 < ‖a‖ := lt_of_le_of_lt (by positivity) hlt
  let x₂ : X := ((2 * M : ℝ) : 𝕜) • ((starRingEnd 𝕜 a) / ((‖a‖ : ℝ) : 𝕜)) • x₁
  have hx₂ : ‖x₂‖ < 2 * M := by
    simp only [x₂, norm_smul, norm_div, RCLike.norm_conj, RCLike.norm_ofReal]
    rw [abs_of_pos hapos, abs_of_pos (by positivity : (0:ℝ) < 2 * M), div_self hapos.ne', one_mul]
    nlinarith
  have hval : ι e₀ x₂ = (((2 * M) * ‖a‖ : ℝ) : 𝕜) := by
    simp only [x₂, map_smul, smul_eq_mul, ← ha]
    have hane : ((‖a‖ : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hapos.ne'
    rw [div_mul_eq_mul_div, RCLike.conj_mul]
    field_simp
    push_cast
    ring
  have := key x₂ hx₂
  rw [hval, RCLike.ofReal_re] at this
  rw [div_lt_iff₀ (by positivity)] at hlt
  nlinarith


variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

lemma iterate_surj [CompleteSpace X] (T : X →L[𝕜] Y) (Z : Submodule 𝕜 Y) (hZ : IsClosed (Z : Set Y))
    (C : ℝ) (hC : 0 ≤ C)
    (happ : ∀ u : Y, ∃ x : X, ‖x‖ ≤ C * ‖u‖ ∧ ∃ r : Y, ‖r‖ ≤ ‖u‖ / 2 ∧ u - T x - r ∈ Z) :
    ∀ u : Y, ∃ x : X, u - T x ∈ Z := by
  choose gx hgx gr hgr hgz using happ
  intro u
  let r : ℕ → Y := fun n => Nat.rec u (fun _ v => gr v) n
  have hr0 : r 0 = u := rfl
  have hrs : ∀ n, r (n + 1) = gr (r n) := fun n => rfl
  let xs : ℕ → X := fun n => gx (r n)
  have hrn : ∀ n, ‖r n‖ ≤ ‖u‖ * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simp [hr0]
    | succ n ih =>
      rw [hrs, pow_succ]
      have := hgr (r n)
      nlinarith
  have hxn : ∀ n, ‖xs n‖ ≤ C * ‖u‖ * (1 / 2) ^ n := by
    intro n
    have := hgx (r n)
    have := hrn n
    calc ‖xs n‖ ≤ C * ‖r n‖ := hgx (r n)
      _ ≤ C * (‖u‖ * (1 / 2) ^ n) := by gcongr
      _ = _ := by ring
  have hsum : Summable xs :=
    Summable.of_norm_bounded ((summable_geometric_two).mul_left (C * ‖u‖)) hxn
  have hpart : ∀ n, u - T (∑ i ∈ Finset.range n, xs i) - r n ∈ Z := by
    intro n
    induction n with
    | zero => simp [hr0]
    | succ n ih =>
      have h2 := hgz (r n)
      have : u - T (∑ i ∈ Finset.range (n + 1), xs i) - r (n + 1) =
          (u - T (∑ i ∈ Finset.range n, xs i) - r n) + (r n - T (xs n) - gr (r n)) := by
        rw [Finset.sum_range_succ, map_add, hrs]; abel
      rw [this]
      exact Z.add_mem ih h2
  refine ⟨∑' i, xs i, ?_⟩
  have ht1 : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, xs i) Filter.atTop (nhds (∑' i, xs i)) :=
    hsum.hasSum.tendsto_sum_nat
  have ht2 : Filter.Tendsto r Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) hrn ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul ‖u‖
  have ht : Filter.Tendsto (fun n => u - T (∑ i ∈ Finset.range n, xs i) - r n) Filter.atTop
      (nhds (u - T (∑' i, xs i) - 0)) :=
    (tendsto_const_nhds.sub ((T.continuous.tendsto _).comp ht1)).sub ht2
  rw [sub_zero] at ht
  exact hZ.mem_of_tendsto ht (Filter.Eventually.of_forall hpart)

lemma exists_new (W : Submodule 𝕜 (StrongDual 𝕜 Y)) (hW : ¬ FiniteDimensional 𝕜 W)
    (G : Submodule 𝕜 (Module.Dual 𝕜 Y)) [FiniteDimensional 𝕜 G] (S : Set Y) (hS : S.Finite) :
    ∃ w ∈ W, (w : Module.Dual 𝕜 Y) ∉ G ∧ ∀ q ∈ S, w q = 0 := by
  have : Finite S := hS.to_subtype
  by_contra hne
  push Not at hne
  apply hW
  let L : W →ₗ[𝕜] (S → 𝕜) :=
    { toFun := fun w q => (w : StrongDual 𝕜 Y) q
      map_add' := fun a b => by ext q; simp
      map_smul' := fun c a => by ext q; simp }
  have hker : ∀ w ∈ LinearMap.ker L, ((w : StrongDual 𝕜 Y) : Module.Dual 𝕜 Y) ∈ G := by
    intro w hw
    by_contra hG
    obtain ⟨q, hq, hq0⟩ := hne w w.2 hG
    have : L w ⟨q, hq⟩ = 0 := by rw [LinearMap.mem_ker.mp hw]; rfl
    exact hq0 this
  let f : LinearMap.ker L →ₗ[𝕜] G :=
    LinearMap.codRestrict G
      ((ContinuousLinearMap.coeLM 𝕜 : StrongDual 𝕜 Y →ₗ[𝕜] Module.Dual 𝕜 Y) ∘ₗ W.subtype ∘ₗ
        (LinearMap.ker L).subtype) (fun w => hker w w.2)
  have hf : Function.Injective f := by
    intro a b hab
    have := congrArg (fun g : G => (g : Module.Dual 𝕜 Y)) hab
    simp only [f] at this
    exact Subtype.ext (Subtype.ext (ContinuousLinearMap.coe_injective this))
  have h1 : Module.rank 𝕜 (LinearMap.ker L) < Cardinal.aleph0 :=
    lt_of_le_of_lt (LinearMap.rank_le_of_injective f hf) (Module.rank_lt_aleph0 _ _)
  have h2 : Module.rank 𝕜 (LinearMap.range L) < Cardinal.aleph0 :=
    lt_of_le_of_lt (Submodule.rank_le _) (Module.rank_lt_aleph0 _ _)
  have hsum := Cardinal.add_lt_aleph0 h2 h1
  have h3 := LinearMap.rank_range_add_rank_ker (R := 𝕜) (M := ↥W) (M₁ := ↑S → 𝕜) L
  have : Module.Free 𝕜 W := Module.Free.of_divisionRing 𝕜 W
  exact Module.rank_lt_aleph0_iff.mp (lt_of_eq_of_lt h3.symm hsum)

noncomputable def build {α : Type*} (step : (n : ℕ) → (Fin n → α) → α) (n : ℕ) : α :=
  step n (fun i => build step i)
termination_by n
decreasing_by exact i.2

lemma build_eq {α : Type*} (step : (n : ℕ) → (Fin n → α) → α) (n : ℕ) :
    build step n = step n (fun i => build step i) := by
  rw [build]

lemma chain_bound (D : Submodule 𝕜 (Module.Dual 𝕜 Y)) [Module.Finite 𝕜 D]
    (v : ℕ → Module.Dual 𝕜 Y) (hvD : ∀ n, v n ∈ D)
    (hv : ∀ n, v n ∉ Submodule.span 𝕜 (Set.range fun i : Fin n => v i)) : False := by
  let G : ℕ → Submodule 𝕜 (Module.Dual 𝕜 Y) := fun n => Submodule.span 𝕜 (Set.range fun i : Fin n => v i)
  have hGD : ∀ n, G n ≤ D := fun n => Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hvD i)
  have hrank : ∀ n, n ≤ Module.finrank 𝕜 (G n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hle : G n ≤ G (n + 1) := Submodule.span_mono (by
        rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩)
      have hmem : v n ∈ G (n + 1) := Submodule.subset_span ⟨Fin.last n, rfl⟩
      have hlt : G n < G (n + 1) := lt_of_le_of_ne hle (fun h => hv n (by rw [← h] at hmem; exact hmem))
      have : FiniteDimensional 𝕜 (G (n + 1)) :=
        FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
  have h1 := hrank (Module.finrank 𝕜 D + 1)
  have h2 := Submodule.finrank_mono (hGD (Module.finrank 𝕜 D + 1))
  omega

lemma adj_apply (T : X →L[𝕜] Y) (w : StrongDual 𝕜 Y) (x : X) :
    OMA.S_mo_98449.banachAdjoint T w x = w (T x) := rfl

lemma exists_x [CompleteSpace X] (T : X →L[𝕜] Y) (W : Submodule 𝕜 (StrongDual 𝕜 Y)) (c : ℝ) (hc : 0 < c)
    (hb : ∀ z : W, c * ‖(z : StrongDual 𝕜 Y)‖ ≤ ‖OMA.S_mo_98449.banachAdjoint T z‖)
    (n : ℕ) (ws : Fin n → StrongDual 𝕜 Y) (hws : ∀ i, ws i ∈ W) (u : Y) :
    ∃ x : X, ‖x‖ ≤ 2 / c * ‖u‖ ∧ ∀ i, ws i (T x) = ws i u := by
  by_cases hu : u = 0
  · exact ⟨0, by simp [hu], fun i => by simp [hu]⟩
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let F : Submodule 𝕜 (StrongDual 𝕜 Y) := Submodule.span 𝕜 (Set.range ws)
  have hFW : F ≤ W := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hws i)
  have : FiniteDimensional 𝕜 F := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  have hbv : ∀ v ∈ F, c * ‖v‖ ≤ ‖OMA.S_mo_98449.banachAdjoint T v‖ := fun v hv => hb ⟨v, hFW hv⟩
  obtain ⟨x, hx, hxn⟩ := interp F (OMA.S_mo_98449.banachAdjoint T)
    (fun v hv h0 => by
      have := hbv v hv
      rw [h0, norm_zero] at this
      exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg v]))
    (ContinuousLinearMap.apply 𝕜 𝕜 u) (‖u‖ / c) (by positivity)
    (fun v hv => by
      have := hbv v hv
      rw [ContinuousLinearMap.apply_apply]
      calc ‖v u‖ ≤ ‖v‖ * ‖u‖ := v.le_opNorm u
        _ ≤ ‖u‖ / c * ‖OMA.S_mo_98449.banachAdjoint T v‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc]; nlinarith [norm_nonneg u])
  refine ⟨x, by convert hxn using 1; ring, fun i => ?_⟩
  have := hx (ws i) (Submodule.subset_span ⟨i, rfl⟩)
  rwa [adj_apply, ContinuousLinearMap.apply_apply] at this

theorem main_aux [CompleteSpace X] [TopologicalSpace.SeparableSpace Y] (T : X →L[𝕜] Y)
    (hT : OMA.S_mo_98449.StrictlyCosingular T) :
    OMA.S_mo_98449.StrictlySingular (OMA.S_mo_98449.banachAdjoint T) := by
  intro W _hWc hWfin ⟨c, hc, hb⟩
  obtain ⟨y, hy⟩ := TopologicalSpace.exists_dense_seq Y
  set K : ℝ := 2 / c with hK
  have hKpos : 0 ≤ K := by positivity
  have hxs : ∀ (n : ℕ) (prev : Fin n → StrongDual 𝕜 Y × X), ∃ x : X, (∀ i, (prev i).1 ∈ W) →
      ‖x‖ ≤ K * ‖y n‖ ∧ ∀ i, (prev i).1 (T x) = (prev i).1 (y n) := by
    intro n prev
    by_cases h : ∀ i, (prev i).1 ∈ W
    · obtain ⟨x, hx⟩ := exists_x T W c hc hb n (fun i => (prev i).1) h (y n)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose xsel hxsel using hxs
  have hws : ∀ (n : ℕ) (prev : Fin n → StrongDual 𝕜 Y × X), ∃ w : StrongDual 𝕜 Y, w ∈ W ∧
      (w : Module.Dual 𝕜 Y) ∉ Submodule.span 𝕜 (Set.range fun i : Fin n => ((prev i).1 : Module.Dual 𝕜 Y)) ∧
      ∀ q ∈ insert (y n - T (xsel n prev)) (Set.range fun i : Fin n => y i - T (prev i).2), w q = 0 := by
    intro n prev
    have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range fun i : Fin n => ((prev i).1 : Module.Dual 𝕜 Y))) :=
      FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
    exact exists_new W hWfin _ _ ((Set.finite_range _).insert _)
  choose wsel hwsel using hws
  let a : ℕ → StrongDual 𝕜 Y × X := build (fun n prev => (wsel n prev, xsel n prev))
  have ha : ∀ n, a n = (wsel n (fun i => a i), xsel n (fun i => a i)) := fun n =>
    build_eq (fun n prev => (wsel n prev, xsel n prev)) n
  have hP : ∀ n, (a n).1 ∈ W ∧
      ((a n).1 : Module.Dual 𝕜 Y) ∉ Submodule.span 𝕜 (Set.range fun i : Fin n => ((a i).1 : Module.Dual 𝕜 Y)) ∧
      ‖(a n).2‖ ≤ K * ‖y n‖ ∧ (∀ i : Fin n, (a i).1 (T (a n).2) = (a i).1 (y n)) ∧
      ∀ q ∈ insert (y n - T (a n).2) (Set.range fun i : Fin n => y i - T (a i).2), (a n).1 q = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
    have hxspec := hxsel n (fun i => a i) (fun i => (IH i i.2).1)
    have hwspec := hwsel n (fun i => a i)
    rw [ha n]
    exact ⟨hwspec.1, hwspec.2.1, hxspec.1, hxspec.2, hwspec.2.2⟩
  have hZmem : ∀ k i, (a i).1 (y k - T (a k).2) = 0 := by
    intro k i
    rcases lt_trichotomy i k with h | h | h
    · rw [map_sub, (hP k).2.2.2.1 ⟨i, h⟩, sub_self]
    · subst h; exact (hP i).2.2.2.2 _ (Set.mem_insert _ _)
    · exact (hP i).2.2.2.2 _ (Set.mem_insert_of_mem _ ⟨⟨k, h⟩, rfl⟩)
  let Z : Submodule 𝕜 Y := ⨅ i, LinearMap.ker ((a i).1 : Y →ₗ[𝕜] 𝕜)
  have hZset : (Z : Set Y) = ⋂ i, {v | (a i).1 v = 0} := by
    ext v; simp [Z]
  have hZc : IsClosed (Z : Set Y) := by
    rw [hZset]; exact isClosed_iInter fun i => isClosed_eq (a i).1.continuous continuous_const
  have hmemZ : ∀ v, v ∈ Z ↔ ∀ i, (a i).1 v = 0 := by
    intro v; simp [Z, Submodule.mem_iInf]
  have hZfin : ¬ FiniteDimensional 𝕜 (Y ⧸ Z) := by
    intro hfd
    have : Module.Finite 𝕜 Z.dualAnnihilator := Module.Finite.equiv Z.dualQuotEquivDualAnnihilator
    refine chain_bound Z.dualAnnihilator (fun n => ((a n).1 : Module.Dual 𝕜 Y)) (fun n => ?_)
      (fun n => (hP n).2.1)
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    exact (hmemZ v).mp hv n
  apply hT Z hZc hZfin
  have hall := iterate_surj T Z hZc (2 * K) (by positivity) (fun u => by
    by_cases hu : u = 0
    · exact ⟨0, by simp [hu], 0, by simp [hu], by simp [hu]⟩
    have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hy u (‖u‖ / 2) (by positivity)
    refine ⟨(a k).2, ?_, u - y k, ?_, ?_⟩
    · have h1 := (hP k).2.2.1
      have h2 : ‖y k‖ ≤ ‖u‖ + ‖u‖ / 2 := by
        have := norm_sub_norm_le (y k) u
        rw [dist_eq_norm] at hk
        rw [norm_sub_rev] at hk
        linarith
      calc ‖(a k).2‖ ≤ K * ‖y k‖ := h1
        _ ≤ K * (‖u‖ + ‖u‖ / 2) := by gcongr
        _ ≤ 2 * K * ‖u‖ := by nlinarith
    · rw [← dist_eq_norm]; exact hk.le
    · have : u - T (a k).2 - (u - y k) = y k - T (a k).2 := by abel
      rw [this, hmemZ]
      exact fun i => hZmem k i)
  intro q
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective Z q
  obtain ⟨x, hx⟩ := hall u
  refine ⟨x, ?_⟩
  show Submodule.Quotient.mk (T x) = Submodule.Quotient.mk u
  rw [Submodule.Quotient.eq]
  have := Z.neg_mem hx
  rwa [neg_sub] at this

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_98449.main := by
  intro 𝕜 _ X Y _ _ _ _ _ _ _ _ _ _ T hT
  exact OMA.Aux.main_aux T hT
