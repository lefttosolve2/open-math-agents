import OMAStatements.S_mo_362935

-- Problem: Uncountable subspaces of the real line
-- Upstream: statements/mo-362935.lean (declaration OMA.S_mo_362935.main)
-- Credit: @scott-cmd11 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_362935.Proof

open MeasureTheory Set TopologicalSpace

/-! ### Step 1: Every countable subset of `ℝ` is contained in a measure-zero `G_δ` set -/

private lemma exists_gdelta_null_superset (C : Set ℝ) (hC : C.Countable) :
    ∃ U : ℕ → Set ℝ, (∀ n, IsOpen (U n)) ∧ C ⊆ ⋂ n, U n ∧ volume (⋂ n, U n) = 0 := by
  by_cases hne : C.Nonempty
  · obtain ⟨f, hf⟩ := hC.exists_eq_range hne
    let U : ℕ → Set ℝ := fun n =>
      ⋃ k : ℕ, Metric.ball (f k) ((1 / 2 : ℝ) ^ (k + n + 2))
    refine ⟨U, fun n => isOpen_iUnion fun k => Metric.isOpen_ball, ?_, ?_⟩
    · rw [hf]
      intro x hx
      rcases hx with ⟨k, rfl⟩
      rw [mem_iInter]
      intro n
      refine mem_iUnion.mpr ⟨k, Metric.mem_ball_self (by positivity)⟩
    · -- Show volume (⋂ n, U n) ≤ 2^(-n) for all n, hence = 0
      have hle : ∀ n : ℕ, volume (⋂ m, U m) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := fun n => by
        calc
          volume (⋂ m, U m) ≤ volume (U n) := measure_mono (iInter_subset U n)
          _ ≤ ∑' k : ℕ, volume (Metric.ball (f k) ((1 / 2 : ℝ) ^ (k + n + 2))) :=
                measure_iUnion_le _
          _ = ∑' k : ℕ, ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (k + n + 2)) := by
                congr 1; funext k
                rw [Real.volume_ball]
          _ = ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) *
                ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
                congr 1; funext k
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                have : 2 * (1 / 2 : ℝ) ^ (k + n + 2) = (1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ k := by
                  rw [← pow_add]
                  have : n + 1 + k = k + n + 1 := by omega
                  rw [this, pow_succ]
                  ring
                exact this
          _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) *
                ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := ENNReal.tsum_mul_left
          _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) * ENNReal.ofReal 2 := by
                congr 1
                have hsum : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k) 2 := by
                  have := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
                    (by norm_num : (1 / 2 : ℝ) < 1)
                  norm_num at this
                  exact this
                rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum.summable,
                  hsum.tsum_eq]
          _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                rw [pow_succ]
                ring
      refine le_antisymm ?_ (bot_le)
      have htend : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ n))
          Filter.atTop (nhds (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      rw [ENNReal.ofReal_zero] at htend
      exact ge_of_tendsto' htend hle
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨fun _ => ∅, fun _ => isOpen_empty, by simp, by simp [Set.iInter_const]⟩

/-! ### Step 2: Transfinite construction of an uncountable `λ`-set `S ⊆ ℝ` of size `ℵ₁` -/

/-- Well-ordered type of order type `ω₁ = (Cardinal.aleph 1).ord`. -/
private abbrev W1 : Type := ((Cardinal.aleph.{0} 1).ord).ToType

private lemma w1_Iio_countable (α : W1) : ({β : W1 | β < α}).Countable := by
  have hlt : Cardinal.mk {β : W1 | β < α} < Cardinal.aleph 1 := by
    have h2 : Ordinal.typein ((· < ·) : W1 → W1 → Prop) α < (Cardinal.aleph 1).ord :=
      lt_of_lt_of_eq (Ordinal.typein_lt_type _ α) (Ordinal.type_toType (Cardinal.aleph 1).ord)
    have h3 : (Ordinal.typein ((· < ·) : W1 → W1 → Prop) α).card < Cardinal.aleph 1 :=
      Cardinal.lt_ord.mp h2
    have h4 : (Ordinal.typein ((· < ·) : W1 → W1 → Prop) α).card =
        Cardinal.mk {β : W1 | β < α} := by
      rw [Ordinal.card_typein]
      rfl
    rwa [← h4]
  have hsucc : Order.succ Cardinal.aleph0 = Cardinal.aleph 1 := by
    rw [← Cardinal.aleph_zero, Cardinal.succ_aleph, zero_add]
  have hle : Cardinal.mk {β : W1 | β < α} ≤ Cardinal.aleph0 :=
    Order.le_of_lt_succ (lt_of_lt_of_eq hlt hsucc.symm)
  exact Cardinal.le_aleph0_iff_set_countable.mp hle

private lemma w1_Iic_countable (α : W1) : ({β : W1 | β ≤ α}).Countable := by
  have heq : ({β : W1 | β ≤ α}) = ({β : W1 | β < α}) ∪ {α} := by
    ext β; simp [le_iff_lt_or_eq, or_comm]
  rw [heq]
  exact (w1_Iio_countable α).union (Set.countable_singleton α)

private lemma w1_uncountable : ¬ (Set.univ : Set W1).Countable := by
  intro h
  have hle : Cardinal.mk W1 ≤ Cardinal.aleph0 := by
    have := Cardinal.le_aleph0_iff_set_countable.mpr h
    simpa using this
  have hmk : Cardinal.mk W1 = Cardinal.aleph 1 := by
    rw [← Ordinal.card_type ((· < ·) : W1 → W1 → Prop), Ordinal.type_toType, Cardinal.card_ord]
  rw [hmk] at hle
  have hlt : Cardinal.aleph0 < Cardinal.aleph 1 := by
    rw [← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.mpr (by norm_num)
  exact not_lt_of_ge hle hlt

/-- Every countable subset of `W1` is bounded above by some `γ : W1`. -/
private lemma w1_countable_bddAbove (A : Set W1) (hA : A.Countable) :
    ∃ γ : W1, ∀ β ∈ A, β ≤ γ := by
  let U : Set W1 := ⋃ β ∈ A, {ξ : W1 | ξ ≤ β}
  have hU : U.Countable := hA.biUnion fun β _ => w1_Iic_countable β
  have hne : (Set.univ \ U).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at h
    exact w1_uncountable (hU.mono h)
  obtain ⟨γ, _, hγU⟩ := hne
  refine ⟨γ, fun β hβ => ?_⟩
  by_contra hnot
  have hlt : γ < β := lt_of_not_ge hnot
  exact hγU (Set.mem_biUnion hβ (le_of_lt hlt))

/-- Transfinite construction of `α ↦ (x α, U α)` on `W1` where `G α = ⋂ n, U α n` is a
measure-zero `G_δ` set containing `{x β | β ≤ α}` and `x α ∉ G β` for all `β < α`. -/
private lemma exists_lambda_seq :
    ∃ (x : W1 → ℝ) (U : W1 → ℕ → Set ℝ),
      (∀ α n, IsOpen (U α n)) ∧
      (∀ α, volume (⋂ n, U α n) = 0) ∧
      (∀ α β, β ≤ α → x β ∈ ⋂ n, U α n) ∧
      (∀ α β, β < α → x α ∉ ⋂ n, U β n) := by
  classical
  -- Package (x α, U α, proof) as a subtype so WellFounded.fix can build it cleanly
  let Step (α : W1) (prev : ∀ β, β < α → {p : ℝ × (ℕ → Set ℝ) //
      (∀ n, IsOpen (p.2 n)) ∧ volume (⋂ n, p.2 n) = 0}) :
      {p : ℝ × (ℕ → Set ℝ) // (∀ n, IsOpen (p.2 n)) ∧ volume (⋂ n, p.2 n) = 0} := by
    -- Union of previous null G_δ sets has measure 0
    have hnull : volume (⋃ β : {β : W1 // β < α}, ⋂ n, (prev β.1 β.2).1.2 n) = 0 := by
      haveI : Countable {β : W1 // β < α} := (w1_Iio_countable α).to_subtype
      exact measure_iUnion_null fun β => (prev β.1 β.2).2.2
    have hex_x : ∃ r : ℝ, r ∉ ⋃ β : {β : W1 // β < α}, ⋂ n, (prev β.1 β.2).1.2 n := by
      by_contra h
      push Not at h
      have huniv : (⋃ β : {β : W1 // β < α}, ⋂ n, (prev β.1 β.2).1.2 n) = Set.univ :=
        Set.eq_univ_iff_forall.mpr h
      rw [huniv] at hnull
      have htop : volume (Set.univ : Set ℝ) = ⊤ := Real.volume_univ
      rw [htop] at hnull
      exact ENNReal.top_ne_zero hnull
    let r : ℝ := Classical.choose hex_x
    let C : Set ℝ := insert r (Set.range fun β : {β : W1 // β < α} => (prev β.1 β.2).1.1)
    have hC : C.Countable := by
      haveI : Countable {β : W1 // β < α} := (w1_Iio_countable α).to_subtype
      exact (Set.countable_range _).insert r
    have hG := exists_gdelta_null_superset C hC
    exact ⟨(r, Classical.choose hG), (Classical.choose_spec hG).1, (Classical.choose_spec hG).2.2⟩
  let F : W1 → {p : ℝ × (ℕ → Set ℝ) // (∀ n, IsOpen (p.2 n)) ∧ volume (⋂ n, p.2 n) = 0} :=
    WellFounded.fix (wellFounded_lt (α := W1)) Step
  have hF_eq : ∀ α, F α = Step α (fun β _ => F β) := fun α =>
    WellFounded.fix_eq (wellFounded_lt (α := W1)) Step α
  refine ⟨fun α => (F α).1.1, fun α => (F α).1.2, fun α => (F α).2.1, fun α => (F α).2.2, ?_, ?_⟩
  · intro α β hβα
    dsimp only
    rw [hF_eq α]
    dsimp only [Step]
    have hC : (insert (Step α (fun γ _ => F γ)).1.1
        (Set.range fun γ : {γ : W1 // γ < α} => (F γ.1).1.1)).Countable := by
      have : Countable {γ : W1 // γ < α} := (w1_Iio_countable α).to_subtype
      exact (Set.countable_range _).insert _
    apply (Classical.choose_spec (exists_gdelta_null_superset _ hC)).2.1
    rcases lt_or_eq_of_le hβα with hlt | rfl
    · right; exact ⟨⟨β, hlt⟩, rfl⟩
    · left; rw [hF_eq β]
  · intro α β hβα
    dsimp only
    rw [hF_eq α]
    dsimp only [Step]
    have hspec := Classical.choose_spec (by
      by_contra h
      push Not at h
      have huniv : (⋃ γ : {γ : W1 // γ < α}, ⋂ n, (F γ.1).1.2 n) = Set.univ :=
        Set.eq_univ_iff_forall.mpr h
      have hnull : volume (⋃ γ : {γ : W1 // γ < α}, ⋂ n, (F γ.1).1.2 n) = 0 := by
        haveI : Countable {γ : W1 // γ < α} := (w1_Iio_countable α).to_subtype
        exact measure_iUnion_null fun γ => (F γ.1).2.2
      rw [huniv, Real.volume_univ] at hnull
      exact ENNReal.top_ne_zero hnull :
      ∃ r : ℝ, r ∉ ⋃ γ : {γ : W1 // γ < α}, ⋂ n, (F γ.1).1.2 n)
    intro hmem
    exact hspec (Set.mem_iUnion.mpr ⟨⟨β, hβα⟩, hmem⟩)

/-! ### Step 3: Main theorem -/

theorem main_proof : type_of% @OMA.S_mo_362935.main := by
  intro hall
  obtain ⟨x, U, hUopen, _, hUmem, hUnot⟩ := exists_lambda_seq
  have hx_inj : Function.Injective x := by
    intro α β hEq
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · exfalso
      have h1 : x α ∈ ⋂ n, U α n := hUmem α α le_rfl
      have h2 : x β ∉ ⋂ n, U α n := hUnot β α hlt
      exact h2 (hEq ▸ h1)
    · rfl
    · exfalso
      have h1 : x β ∈ ⋂ n, U β n := hUmem β β le_rfl
      have h2 : x α ∉ ⋂ n, U β n := hUnot α β hgt
      exact h2 (hEq.symm ▸ h1)
  let S : Set ℝ := Set.range x
  have hS_unc : ¬ S.Countable := fun h =>
    w1_uncountable (by
      have := h.preimage hx_inj
      simpa [S] using this)
  -- Every countable subset D ⊆ S is G_δ in S (i.e. D = S ∩ ⋂ n, V n with V n open in ℝ)
  have hS_lambda : ∀ D : Set ℝ, D ⊆ S → D.Countable →
      ∃ V : ℕ → Set ℝ, (∀ n, IsOpen (V n)) ∧ D = S ∩ ⋂ n, V n := by
    intro D hDS hD
    let A : Set W1 := x ⁻¹' D
    have hA : A.Countable := hD.preimage hx_inj
    obtain ⟨γ, hγ⟩ := w1_countable_bddAbove A hA
    -- S ∩ ⋂ n, U γ n = {x β | β ≤ γ}, which is countable and contains D
    let Gγ : Set ℝ := ⋂ n, U γ n
    have hSGγ_eq : S ∩ Gγ = x '' {β : W1 | β ≤ γ} := by
      ext r
      constructor
      · rintro ⟨⟨β, rfl⟩, hβ⟩
        refine ⟨β, ?_, rfl⟩
        by_contra hnot
        exact hUnot β γ (lt_of_not_ge hnot) hβ
      · rintro ⟨β, hβ, rfl⟩
        exact ⟨⟨β, rfl⟩, hUmem γ β hβ⟩
    have hD_sub : D ⊆ S ∩ Gγ := by
      intro r hr
      have hrS : r ∈ S := hDS hr
      rcases hrS with ⟨β, rfl⟩
      exact ⟨⟨β, rfl⟩, hUmem γ β (hγ β hr)⟩
    have hdiff_cnt : ((S ∩ Gγ) \ D).Countable := by
      rw [hSGγ_eq]
      exact ((w1_Iic_countable γ).image x).mono Set.diff_subset
    by_cases hdiff_ne : ((S ∩ Gγ) \ D).Nonempty
    · obtain ⟨y, hy⟩ := hdiff_cnt.exists_eq_range hdiff_ne
      -- Interleave U γ n and ({y n}ᶜ) into a single sequence V : ℕ → Set ℝ
      let V : ℕ → Set ℝ := fun k =>
        if k % 2 = 0 then U γ (k / 2) else ({y (k / 2)} : Set ℝ)ᶜ
      refine ⟨V, fun k => by
        dsimp only [V]
        split_ifs
        · exact hUopen γ (k / 2)
        · exact isClosed_singleton.isOpen_compl, ?_⟩
      ext r
      constructor
      · intro hrD
        refine ⟨hDS hrD, Set.mem_iInter.mpr fun k => ?_⟩
        dsimp only [V]
        split_ifs
        · exact Set.mem_iInter.mp (hD_sub hrD).2 (k / 2)
        · intro hreq
          have hmem : y (k / 2) ∈ (S ∩ Gγ) \ D := by rw [hy]; exact ⟨k / 2, rfl⟩
          exact hmem.2 (hreq ▸ hrD)
      · rintro ⟨hrS, hrV⟩
        have hrG : r ∈ Gγ := Set.mem_iInter.mpr fun n => by
          have := Set.mem_iInter.mp hrV (2 * n)
          simp only [V, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2)] at this
          exact this
        by_contra hrD
        have hmem : r ∈ (S ∩ Gγ) \ D := ⟨⟨hrS, hrG⟩, hrD⟩
        rw [hy] at hmem
        rcases hmem with ⟨n, rfl⟩
        have := Set.mem_iInter.mp hrV (2 * n + 1)
        have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * n + 1) / 2 = n := by omega
        simp only [V, hmod, ↓reduceIte, hdiv] at this
        exact this rfl
    · rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hdiff_ne
      exact ⟨U γ, hUopen γ, Set.Subset.antisymm hD_sub hdiff_ne⟩
  -- Take s = condensation points of S in S
  let s : Set ℝ := {r ∈ S | ∀ q₁ q₂ : ℚ, (q₁ : ℝ) < r → r < (q₂ : ℝ) →
    ¬ (S ∩ Set.Ioo (q₁ : ℝ) (q₂ : ℝ)).Countable}
  have hs_sub : s ⊆ S := fun _ hr => hr.1
  have hdiff_cnt : (S \ s).Countable := by
    have hsub : S \ s ⊆
        ⋃ p : {p : ℚ × ℚ // (S ∩ Set.Ioo (p.1 : ℝ) (p.2 : ℝ)).Countable},
          (S ∩ Set.Ioo (p.1.1 : ℝ) (p.1.2 : ℝ)) := by
      intro r ⟨hrS, hrs⟩
      simp only [s, Set.mem_setOf_eq, hrS, true_and] at hrs
      push Not at hrs
      rcases hrs with ⟨q₁, q₂, h1, h2, hcnt⟩
      exact Set.mem_iUnion.mpr ⟨⟨(q₁, q₂), hcnt⟩, ⟨hrS, h1, h2⟩⟩
    exact (Set.countable_iUnion fun p => p.2).mono hsub
  have hs_unc : ¬ s.Countable := fun hs => by
    have hS : S ⊆ s ∪ (S \ s) := fun r hr => by by_cases h : r ∈ s <;> simp [hr, h]
    exact hS_unc ((hs.union hdiff_cnt).mono hS)
  have hs_perf : ∀ r : s, ¬ IsOpen ({r} : Set s) := by
    rintro ⟨r, hrS, hrcond⟩ hopen
    rw [isOpen_induced_iff] at hopen
    rcases hopen with ⟨W, hWopen, hWeq⟩
    have hrW : r ∈ W := by
      have : (⟨r, ⟨hrS, hrcond⟩⟩ : s) ∈ Subtype.val ⁻¹' W := by rw [hWeq]; rfl
      exact this
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hWopen r hrW
    obtain ⟨q₁, hq₁_lt, hq₁_gt⟩ := exists_rat_btwn (show r - ε < r by linarith)
    obtain ⟨q₂, hq₂_lt, hq₂_gt⟩ := exists_rat_btwn (show r < r + ε by linarith)
    have hIoo_sub : Set.Ioo (q₁ : ℝ) (q₂ : ℝ) ⊆ W := fun z ⟨hz1, hz2⟩ =>
      hball (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
    have hs_inter : s ∩ Set.Ioo (q₁ : ℝ) (q₂ : ℝ) ⊆ {r} := fun z ⟨hzs, hzI⟩ => by
      have hzW : z ∈ W := hIoo_sub hzI
      have : (⟨z, hzs⟩ : s) ∈ Subtype.val ⁻¹' W := hzW
      rw [hWeq] at this
      exact congrArg Subtype.val this
    have hS_inter : S ∩ Set.Ioo (q₁ : ℝ) (q₂ : ℝ) ⊆ (S \ s) ∪ {r} := fun z ⟨hzS, hzI⟩ => by
      by_cases hzs : z ∈ s
      · exact Or.inr (hs_inter ⟨hzs, hzI⟩)
      · exact Or.inl ⟨hzS, hzs⟩
    exact hrcond q₁ q₂ hq₁_gt hq₂_lt ((hdiff_cnt.union (Set.countable_singleton r)).mono hS_inter)
  -- Apply `hall` to `s` to get a perfect uncountable subset `t ⊆ s` that is not meagre in itself
  obtain ⟨t, hts, ht_perf, _, ht_not_meagre⟩ := hall s hs_perf hs_unc
  -- Obtain a countable dense subset D ⊆ t
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense t
  -- Push D into ℝ and write it as S ∩ ⋂ n, V n
  obtain ⟨V, hVopen, hDeq⟩ := hS_lambda (Subtype.val '' D)
    (fun r ⟨y, _, hy⟩ => hy ▸ hs_sub (hts y.2)) (hD_cnt.image Subtype.val)
  -- Pull back to t: D = ⋂ n, (Subtype.val ⁻¹' V n)
  have hD_iInter : D = ⋂ n : ℕ, (Subtype.val ⁻¹' V n : Set t) := by
    ext y
    constructor
    · intro hyD
      have h1 : (y : ℝ) ∈ Subtype.val '' D := ⟨y, hyD, rfl⟩
      rw [hDeq] at h1
      exact Set.mem_iInter.mpr fun n => Set.mem_iInter.mp h1.2 n
    · intro hyV
      have h1 : (y : ℝ) ∈ S ∩ ⋂ n, V n :=
        ⟨hs_sub (hts y.2), Set.mem_iInter.mpr fun n => Set.mem_iInter.mp hyV n⟩
      rw [← hDeq] at h1
      rcases h1 with ⟨z, hzD, hzy⟩
      have : z = y := Subtype.ext hzy
      rwa [← this]
  -- Show Set.univ : Set t is meagre
  have hmeagre : IsMeagre (Set.univ : Set t) := by
    rw [isMeagre_iff_countable_union_isNowhereDense]
    -- Set.univ = (⋃ y ∈ D, {y}) ∪ (⋃ n, (Subtype.val ⁻¹' V n)ᶜ)
    let F : Set (Set t) :=
      ((fun y : t => ({y} : Set t)) '' D) ∪ Set.range (fun n : ℕ => (Subtype.val ⁻¹' V n : Set t)ᶜ)
    refine ⟨F, ?_, ?_, ?_⟩
    · intro A hA
      rcases hA with ⟨y, _, rfl⟩ | ⟨n, rfl⟩
      · -- Singleton {y} is closed and has empty interior since t has no isolated points
        change interior (closure ({y} : Set t)) = ∅
        rw [isClosed_singleton.closure_eq]
        by_contra hne
        obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne
        have hzy : z = y := Set.mem_singleton_iff.mp (interior_subset hz)
        rw [hzy] at hz
        have hsub : ({y} : Set t) = interior ({y} : Set t) :=
          Set.Subset.antisymm (Set.singleton_subset_iff.mpr hz) interior_subset
        exact ht_perf y (hsub.symm ▸ isOpen_interior)
      · -- (Subtype.val ⁻¹' V n)ᶜ is closed and has empty interior since Subtype.val ⁻¹' V n is dense
        have hopenV : IsOpen (Subtype.val ⁻¹' V n : Set t) := (hVopen n).preimage continuous_subtype_val
        have hdenseV : Dense (Subtype.val ⁻¹' V n : Set t) :=
          hD_dense.mono (by rw [hD_iInter]; exact Set.iInter_subset _ n)
        change interior (closure ((Subtype.val ⁻¹' V n : Set t)ᶜ)) = ∅
        rw [hopenV.isClosed_compl.closure_eq, interior_compl, hdenseV.closure_eq, Set.compl_univ]
    · exact (hD_cnt.image _).union (Set.countable_range _)
    · intro y _
      by_cases hyD : y ∈ D
      · exact Set.mem_sUnion.mpr ⟨{y}, Or.inl ⟨y, hyD, rfl⟩, rfl⟩
      · rw [hD_iInter, Set.mem_iInter] at hyD
        push Not at hyD
        rcases hyD with ⟨n, hn⟩
        exact Set.mem_sUnion.mpr ⟨(Subtype.val ⁻¹' V n : Set t)ᶜ, Or.inr ⟨n, rfl⟩, hn⟩
  exact ht_not_meagre hmeagre

end OMA.S_mo_362935.Proof

theorem OMA.solution : type_of% @OMA.S_mo_362935.main :=
  OMA.S_mo_362935.Proof.main_proof
