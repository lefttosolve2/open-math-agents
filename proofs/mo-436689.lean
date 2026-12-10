import OMAStatements.S_mo_436689

/-!
# Proof of OMA.S_mo_436689.main

We construct a chain of weighted `ℓ^∞` Banach spaces indexed by the countable ordinals
`Idx = {α : Ordinal.{0} // α < ω₁}`. By well-founded recursion on `α : Idx` we build a coherent
finite-to-one family `g α : Idx → ℕ` such that:
1. for every `α : Idx` and `k : ℕ`, `{γ : Idx | γ ≤ α ∧ g α γ ≤ k}` is finite;
2. for every `δ ≤ α`, `{γ : Idx | γ ≤ δ ∧ g α γ ≠ g δ γ}` is finite.

With weights `w α γ = 2 ^ (g α γ)`, let `U α` consist of functions `f : Idx → ℝ` supported on
`{γ | γ ≤ α}` with `w α γ * |f γ|` bounded, equipped with the supremum norm
`‖f‖_α = sSup {w α γ * |f γ|}`. Each `(U α, ‖·‖_α)` is complete, and coherence (2) ensures that
the inclusions `U α ↪ U β` (`α ≤ β`) are topological embeddings (equivalent norms).
If equivalent norms `newNorms` made all inclusions isometric, let `W γ = (newNorms γ).value (e γ)`
on the standard coordinate vectors `e γ`. Since `Idx` is uncountable, some sublevel
`{γ | W γ ≤ N}` contains an infinite sequence `φ : ℕ ↪ Idx`, bounded above by
`α = ⨆ k, φ k < ω₁`. Equivalence at stage `α` then forces `g α (φ k)` to be uniformly bounded
for all `k`, contradicting property (1).
-/

namespace OMA.P_mo_436689

open scoped Ordinal Cardinal
open OMA.S_mo_436689

private abbrev Idx : Type 1 := {α : Ordinal.{0} // α < ω₁}

private lemma omega_one_pos : (0 : Ordinal.{0}) < ω₁ := by
  have h1 : (0 : Ordinal.{0}) < Ordinal.omega0 := Ordinal.omega0_pos
  have h2 : Ordinal.omega0 < ω₁ := by
    rw [← Ordinal.omega_zero]
    exact Ordinal.omega_strictMono zero_lt_one
  exact lt_trans h1 h2

private instance : Nonempty Idx := ⟨⟨0, omega_one_pos⟩⟩

private lemma countable_Iio_of_lt_omega_one {o : Ordinal.{0}} (ho : o < ω₁) :
    Countable (Set.Iio o) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  rw [Cardinal.mk_Iio_ordinal]
  have hlt : o.card < Cardinal.aleph 1 := by
    rwa [← Cardinal.lt_ord, Cardinal.ord_aleph]
  have hsucc : Cardinal.aleph 1 = Order.succ ℵ₀ := by
    simp
  rw [hsucc] at hlt
  have hle : o.card ≤ ℵ₀ := Order.le_of_lt_succ hlt
  simpa using Cardinal.lift_le.{1, 0}.mpr hle

private lemma uncountable_Idx : ¬ Countable Idx := by
  intro h
  have hle : Cardinal.mk Idx ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr h
  have hmk : Cardinal.mk Idx = Cardinal.aleph 1 := by
    change Cardinal.mk (Set.Iio ω₁) = Cardinal.aleph 1
    rw [Cardinal.mk_Iio_ordinal]
    simp
  rw [hmk] at hle
  have hlt : ℵ₀ < Cardinal.aleph 1 := by
    rw [← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.mpr zero_lt_one
  exact not_lt_of_ge hle hlt

private lemma exists_cofinal_seq (α : Idx) (hlim : Order.IsSuccLimit α.val) :
    ∃ β : ℕ → Idx, Monotone β ∧ (∀ n, β n < α) ∧ ∀ γ : Idx, γ < α → ∃ n, γ ≤ β n := by
  haveI : Countable (Set.Iio α.val) := countable_Iio_of_lt_omega_one α.2
  have hpos : (0 : Ordinal.{0}) < α.val := hlim.pos
  haveI : Nonempty (Set.Iio α.val) := ⟨⟨0, hpos⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Set.Iio α.val)
  let b : ℕ → Set.Iio α.val := Nat.rec (e 0) (fun n prev => max prev (e (n + 1)))
  have hb_mono : Monotone b := monotone_nat_of_le_succ fun _ => le_max_left _ _
  have hb_ge : ∀ n, e n ≤ b n := fun n => by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  let β : ℕ → Idx := fun n => ⟨(b n).val, lt_trans (b n).2 α.2⟩
  refine ⟨β, fun m n hmn => hb_mono hmn, fun n => (b n).2, ?_⟩
  intro γ hγ
  obtain ⟨n, hn⟩ := he ⟨γ.val, hγ⟩
  refine ⟨n, ?_⟩
  change γ.val ≤ (b n).val
  have h1 : (⟨γ.val, hγ⟩ : Set.Iio α.val) ≤ b n := hn ▸ hb_ge n
  exact h1

private noncomputable def cofinalSeq (α : Idx) (hlim : Order.IsSuccLimit α.val) : ℕ → Idx :=
  (exists_cofinal_seq α hlim).choose

private lemma cofinalSeq_lt (α : Idx) (hlim : Order.IsSuccLimit α.val) (n : ℕ) :
    cofinalSeq α hlim n < α :=
  (exists_cofinal_seq α hlim).choose_spec.2.1 n

private lemma cofinalSeq_cofinal (α : Idx) (hlim : Order.IsSuccLimit α.val)
    {γ : Idx} (hγ : γ < α) : ∃ n, γ ≤ cofinalSeq α hlim n :=
  (exists_cofinal_seq α hlim).choose_spec.2.2 γ hγ

private lemma lt_wf_Idx : WellFounded ((· < ·) : Idx → Idx → Prop) :=
  InvImage.wf Subtype.val Ordinal.lt_wf

private noncomputable def gStep (α : Idx) (rec : ∀ β : Idx, β < α → Idx → ℕ) : Idx → ℕ :=
  open Classical in
  if h0 : α.val = 0 then
    fun _ => 0
  else if hsucc : ∃ β : Idx, α.val = Order.succ β.val then
    let β := hsucc.choose
    have hlt : β < α := by
      change β.val < α.val
      rw [hsucc.choose_spec]
      exact Order.lt_succ β.val
    fun γ => if γ ≤ β then rec β hlt γ else 0
  else
    have hlim : Order.IsSuccLimit α.val := by
      refine ⟨?_, ?_⟩
      · intro hmin
        have hle : α.val ≤ 0 := hmin (OrderBot.bot_le α.val)
        exact h0 (le_antisymm hle (OrderBot.bot_le α.val))
      · intro b hb
        have hblt : b < ω₁ := lt_trans (hb.lt) α.2
        exact hsucc ⟨⟨b, hblt⟩, hb.succ_eq.symm⟩
    fun γ =>
      if hγ : γ < α then
        let n := Nat.find (cofinalSeq_cofinal α hlim hγ)
        max (rec (cofinalSeq α hlim n) (cofinalSeq_lt α hlim n) γ) n
      else 0

private noncomputable def g : Idx → Idx → ℕ :=
  lt_wf_Idx.fix gStep

private lemma g_eq (α : Idx) : g α = gStep α (fun β _ => g β) :=
  lt_wf_Idx.fix_eq gStep α

private lemma g_props (α : Idx) :
    (∀ k : ℕ, {γ : Idx | γ ≤ α ∧ g α γ ≤ k}.Finite) ∧
    (∀ δ : Idx, δ ≤ α → {γ : Idx | γ ≤ δ ∧ g α γ ≠ g δ γ}.Finite) := by
  classical
  refine lt_wf_Idx.induction (C := fun α =>
    (∀ k : ℕ, {γ : Idx | γ ≤ α ∧ g α γ ≤ k}.Finite) ∧
    (∀ δ : Idx, δ ≤ α → {γ : Idx | γ ≤ δ ∧ g α γ ≠ g δ γ}.Finite)) α ?_
  intro α ih
  have hfin_lt : ∀ β : Idx, β < α → ∀ k : ℕ, {γ : Idx | γ ≤ β ∧ g β γ ≤ k}.Finite :=
    fun β hβ => (ih β hβ).1
  have hcoh_lt : ∀ β₁ β₂ : Idx, β₁ < α → β₂ < α →
      {γ : Idx | γ ≤ β₁ ∧ γ ≤ β₂ ∧ g β₁ γ ≠ g β₂ γ}.Finite := by
    intro β₁ β₂ h₁ h₂
    rcases le_total β₁ β₂ with hle | hle
    · refine ((ih β₂ h₂).2 β₁ hle).subset ?_
      intro γ ⟨hγ1, _, hne⟩
      exact ⟨hγ1, hne.symm⟩
    · refine ((ih β₁ h₁).2 β₂ hle).subset ?_
      intro γ ⟨_, hγ2, hne⟩
      exact ⟨hγ2, hne⟩
  by_cases h0 : α.val = 0
  · have hsub_sing : {γ : Idx | γ ≤ α} ⊆ {α} := by
      intro γ hγ
      rw [Set.mem_singleton_iff]
      apply Subtype.ext
      have h1 : γ.val ≤ 0 := h0 ▸ hγ
      rw [h0]
      exact le_antisymm h1 (OrderBot.bot_le _)
    refine ⟨fun k => (Set.finite_singleton α).subset (fun γ h => hsub_sing h.1),
      fun δ hδ => (Set.finite_singleton α).subset (fun γ h => hsub_sing (h.1.trans hδ))⟩
  · by_cases hsucc : ∃ β : Idx, α.val = Order.succ β.val
    · set β := hsucc.choose
      have hβ_eq : α.val = Order.succ β.val := hsucc.choose_spec
      have hβ_lt : β < α := by
        change β.val < α.val; rw [hβ_eq]; exact Order.lt_succ β.val
      have hg_succ : ∀ γ : Idx, g α γ = if γ ≤ β then g β γ else 0 := by
        intro γ
        rw [g_eq α]
        unfold gStep
        simp only [h0, hsucc, ↓reduceDIte]
        rfl
      have hle_iff : ∀ γ : Idx, γ ≤ α ↔ γ ≤ β ∨ γ = α := by
        intro γ
        constructor
        · intro hle
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact Or.inr rfl
          · left
            change γ.val ≤ β.val
            have h1 : γ.val < Order.succ β.val := hβ_eq ▸ hlt
            exact Order.le_of_lt_succ h1
        · rintro (h | rfl)
          · exact le_trans h (le_of_lt hβ_lt)
          · exact le_rfl
      constructor
      · intro k
        have hsub : {γ : Idx | γ ≤ α ∧ g α γ ≤ k} ⊆
            {α} ∪ {γ : Idx | γ ≤ β ∧ g β γ ≤ k} := by
          intro γ ⟨hγα, hgk⟩
          rcases (hle_iff γ).mp hγα with hγβ | rfl
          · right
            refine ⟨hγβ, ?_⟩
            rwa [hg_succ γ, if_pos hγβ] at hgk
          · left; exact Set.mem_singleton _
        exact ((Set.finite_singleton α).union (hfin_lt β hβ_lt k)).subset hsub
      · intro δ hδα
        rcases (hle_iff δ).mp hδα with hδβ | rfl
        · have hsub : {γ : Idx | γ ≤ δ ∧ g α γ ≠ g δ γ} ⊆
              {γ : Idx | γ ≤ δ ∧ g β γ ≠ g δ γ} := by
            intro γ ⟨hγδ, hne⟩
            have hγβ : γ ≤ β := le_trans hγδ hδβ
            rw [hg_succ γ, if_pos hγβ] at hne
            exact ⟨hγδ, hne⟩
          exact ((ih β hβ_lt).2 δ hδβ).subset hsub
        · simp
    · have hlim : Order.IsSuccLimit α.val := by
        refine ⟨?_, ?_⟩
        · intro hmin
          exact h0 (le_antisymm (hmin (OrderBot.bot_le α.val)) (OrderBot.bot_le α.val))
        · intro b hb
          exact hsucc ⟨⟨b, lt_trans hb.lt α.2⟩, hb.succ_eq.symm⟩
      have hg_lim : ∀ γ : Idx, g α γ =
          if hγ : γ < α then
            let n := Nat.find (cofinalSeq_cofinal α hlim hγ)
            max (g (cofinalSeq α hlim n) γ) n
          else 0 := by
        intro γ
        rw [g_eq α]
        unfold gStep
        simp only [h0, hsucc, ↓reduceDIte]
      constructor
      · intro k
        have hsub : {γ : Idx | γ ≤ α ∧ g α γ ≤ k} ⊆
            {α} ∪ ⋃ n ∈ (Finset.range (k + 1) : Set ℕ),
              {γ : Idx | γ ≤ cofinalSeq α hlim n ∧ g (cofinalSeq α hlim n) γ ≤ k} := by
          intro γ ⟨hγα, hgk⟩
          rcases eq_or_lt_of_le hγα with rfl | hγlt
          · left; exact Set.mem_singleton _
          · right
            rw [hg_lim γ, dif_pos hγlt] at hgk
            set n := Nat.find (cofinalSeq_cofinal α hlim hγlt)
            have hn_spec : γ ≤ cofinalSeq α hlim n :=
              Nat.find_spec (cofinalSeq_cofinal α hlim hγlt)
            have hn_le : n ≤ k := le_trans (le_max_right _ _) hgk
            have hg_le : g (cofinalSeq α hlim n) γ ≤ k := le_trans (le_max_left _ _) hgk
            refine Set.mem_biUnion (show n ∈ (Finset.range (k + 1) : Set ℕ) from
              Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hn_le))) ?_
            exact ⟨hn_spec, hg_le⟩
        refine ((Set.finite_singleton α).union ?_).subset hsub
        exact (Finset.range (k + 1)).finite_toSet.biUnion fun n _ =>
          hfin_lt (cofinalSeq α hlim n) (cofinalSeq_lt α hlim n) k
      · intro δ hδα
        rcases eq_or_lt_of_le hδα with rfl | hδlt
        · simp
        · obtain ⟨N, hδN⟩ := cofinalSeq_cofinal α hlim hδlt
          have hsub : {γ : Idx | γ ≤ δ ∧ g α γ ≠ g δ γ} ⊆
              ⋃ n ∈ (Finset.range (N + 1) : Set ℕ),
                ({γ : Idx | γ ≤ cofinalSeq α hlim n ∧ g (cofinalSeq α hlim n) γ ≤ N} ∪
                 {γ : Idx | γ ≤ cofinalSeq α hlim n ∧ γ ≤ δ ∧
                    g (cofinalSeq α hlim n) γ ≠ g δ γ}) := by
            intro γ ⟨hγδ, hne⟩
            have hγlt : γ < α := lt_of_le_of_lt hγδ hδlt
            rw [hg_lim γ, dif_pos hγlt] at hne
            set n := Nat.find (cofinalSeq_cofinal α hlim hγlt)
            have hn_spec : γ ≤ cofinalSeq α hlim n :=
              Nat.find_spec (cofinalSeq_cofinal α hlim hγlt)
            have hn_le : n ≤ N := Nat.find_min' (cofinalSeq_cofinal α hlim hγlt)
              (le_trans hγδ hδN)
            refine Set.mem_biUnion (show n ∈ (Finset.range (N + 1) : Set ℕ) from
              Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hn_le))) ?_
            by_cases hmax : g (cofinalSeq α hlim n) γ ≤ n
            · left
              exact ⟨hn_spec, le_trans hmax hn_le⟩
            · right
              have hgt : n < g (cofinalSeq α hlim n) γ := lt_of_not_ge hmax
              rw [max_eq_left (le_of_lt hgt)] at hne
              exact ⟨hn_spec, hγδ, hne⟩
          refine ((Finset.range (N + 1)).finite_toSet.biUnion fun n _ => ?_).subset hsub
          exact (hfin_lt (cofinalSeq α hlim n) (cofinalSeq_lt α hlim n) N).union
            (hcoh_lt (cofinalSeq α hlim n) δ (cofinalSeq_lt α hlim n) hδlt)

private noncomputable def wt (α γ : Idx) : ℝ := (2 : ℝ) ^ (g α γ)

private lemma wt_pos (α γ : Idx) : 0 < wt α γ := by
  unfold wt; positivity

private lemma wt_ge_one (α γ : Idx) : 1 ≤ wt α γ := by
  unfold wt
  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

private lemma wt_equiv {α β : Idx} (h : α ≤ β) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ γ : Idx, γ ≤ α →
      a * wt α γ ≤ wt β γ ∧ wt β γ ≤ b * wt α γ := by
  have hfin : {γ : Idx | γ ≤ α ∧ g β γ ≠ g α γ}.Finite := (g_props β).2 α h
  let S : Finset Idx := hfin.toFinset
  let M : ℕ := S.sup (fun γ => max (g α γ) (g β γ))
  refine ⟨((2 : ℝ) ^ M)⁻¹, (2 : ℝ) ^ M, by positivity, by positivity, ?_⟩
  intro γ hγα
  by_cases heq : g β γ = g α γ
  · have hw : wt β γ = wt α γ := by unfold wt; rw [heq]
    rw [hw]
    have h2M : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
    have hinv : ((2 : ℝ) ^ M)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2M
    have hwpos : 0 ≤ wt α γ := le_of_lt (wt_pos α γ)
    exact ⟨by nlinarith, by nlinarith⟩
  · have hmem : γ ∈ S := hfin.mem_toFinset.mpr ⟨hγα, heq⟩
    have hleM : max (g α γ) (g β γ) ≤ M := Finset.le_sup (f := fun γ => max (g α γ) (g β γ)) hmem
    have hga : g α γ ≤ M := le_trans (le_max_left _ _) hleM
    have hgb : g β γ ≤ M := le_trans (le_max_right _ _) hleM
    have hwa_le : wt α γ ≤ (2 : ℝ) ^ M := by
      unfold wt; exact pow_le_pow_right₀ (by norm_num) hga
    have hwb_le : wt β γ ≤ (2 : ℝ) ^ M := by
      unfold wt; exact pow_le_pow_right₀ (by norm_num) hgb
    have hwa_ge : 1 ≤ wt α γ := wt_ge_one α γ
    have hwb_ge : 1 ≤ wt β γ := wt_ge_one β γ
    constructor
    · have h1 : ((2 : ℝ) ^ M)⁻¹ * wt α γ ≤ ((2 : ℝ) ^ M)⁻¹ * (2 : ℝ) ^ M :=
        mul_le_mul_of_nonneg_left hwa_le (by positivity)
      rw [inv_mul_cancel₀ (by positivity)] at h1
      exact le_trans h1 hwb_ge
    · have h1 : (2 : ℝ) ^ M * 1 ≤ (2 : ℝ) ^ M * wt α γ :=
        mul_le_mul_of_nonneg_left hwa_ge (by positivity)
      linarith

private def InStage (α : Idx) (f : Idx → ℝ) : Prop :=
  (∀ γ : Idx, α < γ → f γ = 0) ∧
    BddAbove (Set.range fun γ : Idx => wt α γ * |f γ|)

private lemma inStage_mono {α β : Idx} (h : α ≤ β) {f : Idx → ℝ} (hf : InStage α f) :
    InStage β f := by
  obtain ⟨hsupp, B, hB⟩ := hf
  obtain ⟨_, b, _, hb_pos, hwb⟩ := wt_equiv h
  refine ⟨fun γ hγ => hsupp γ (lt_of_le_of_lt h hγ), max (b * B) 0, ?_⟩
  rintro _ ⟨γ, rfl⟩
  by_cases hγα : γ ≤ α
  · have h1 : wt β γ ≤ b * wt α γ := (hwb γ hγα).2
    have h2 : wt α γ * |f γ| ≤ B := hB ⟨γ, rfl⟩
    have h3 : wt β γ * |f γ| ≤ b * B := by
      calc
        wt β γ * |f γ| ≤ (b * wt α γ) * |f γ| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = b * (wt α γ * |f γ|) := by ring
        _ ≤ b * B := mul_le_mul_of_nonneg_left h2 (le_of_lt hb_pos)
    exact le_trans h3 (le_max_left _ _)
  · have hgt : α < γ := lt_of_not_ge hγα
    dsimp only
    rw [hsupp γ hgt, abs_zero, mul_zero]
    exact le_max_right _ _

private lemma inStage_zero (α : Idx) : InStage α (0 : Idx → ℝ) := by
  refine ⟨fun _ _ => rfl, 0, ?_⟩
  rintro _ ⟨γ, rfl⟩
  simp

private lemma inStage_add {α : Idx} {f₁ f₂ : Idx → ℝ}
    (h₁ : InStage α f₁) (h₂ : InStage α f₂) : InStage α (f₁ + f₂) := by
  obtain ⟨hs₁, B₁, hB₁⟩ := h₁
  obtain ⟨hs₂, B₂, hB₂⟩ := h₂
  refine ⟨fun γ hγ => by simp [hs₁ γ hγ, hs₂ γ hγ], B₁ + B₂, ?_⟩
  rintro _ ⟨γ, rfl⟩
  have h1 : wt α γ * |f₁ γ| ≤ B₁ := hB₁ ⟨γ, rfl⟩
  have h2 : wt α γ * |f₂ γ| ≤ B₂ := hB₂ ⟨γ, rfl⟩
  have htri : |f₁ γ + f₂ γ| ≤ |f₁ γ| + |f₂ γ| := abs_add_le _ _
  have hw := le_of_lt (wt_pos α γ)
  calc
    wt α γ * |f₁ γ + f₂ γ| ≤ wt α γ * (|f₁ γ| + |f₂ γ|) :=
        mul_le_mul_of_nonneg_left htri hw
    _ = wt α γ * |f₁ γ| + wt α γ * |f₂ γ| := by ring
    _ ≤ B₁ + B₂ := add_le_add h1 h2

private lemma inStage_smul {α : Idx} (c : ℝ) {f : Idx → ℝ} (hf : InStage α f) :
    InStage α (c • f) := by
  obtain ⟨hs, B, hB⟩ := hf
  refine ⟨fun γ hγ => by simp [hs γ hγ], |c| * B, ?_⟩
  rintro _ ⟨γ, rfl⟩
  have h1 : wt α γ * |f γ| ≤ B := hB ⟨γ, rfl⟩
  calc
    wt α γ * |c * f γ| = |c| * (wt α γ * |f γ|) := by rw [abs_mul]; ring
    _ ≤ |c| * B := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)

private def ambientSubmodule : Submodule ℝ (Idx → ℝ) where
  carrier := {f | ∃ α : Idx, InStage α f}
  zero_mem' := ⟨⟨0, omega_one_pos⟩, inStage_zero _⟩
  add_mem' := by
    rintro f₁ f₂ ⟨α₁, h₁⟩ ⟨α₂, h₂⟩
    exact ⟨max α₁ α₂, inStage_add (inStage_mono (le_max_left _ _) h₁)
      (inStage_mono (le_max_right _ _) h₂)⟩
  smul_mem' := by
    rintro c f ⟨α, hf⟩
    exact ⟨α, inStage_smul c hf⟩

private abbrev V : Type 1 := ambientSubmodule

private def U (α : Idx) : Submodule ℝ V where
  carrier := {x : V | InStage α x.1}
  zero_mem' := inStage_zero α
  add_mem' := fun hx hy => inStage_add hx hy
  smul_mem' := fun c _ hx => inStage_smul c hx

private lemma U_mono : Monotone U := fun _ _ h _ hx => inStage_mono h hx

private lemma normVal_nonneg (α : Idx) (x : U α) :
    0 ≤ sSup (Set.range fun γ : Idx => wt α γ * |x.1.1 γ|) := by
  have hbdd : BddAbove (Set.range fun γ : Idx => wt α γ * |x.1.1 γ|) := x.2.2
  have h0 : 0 ≤ wt α α * |x.1.1 α| := mul_nonneg (le_of_lt (wt_pos α α)) (abs_nonneg _)
  exact le_trans h0 (le_csSup hbdd ⟨α, rfl⟩)

private lemma coord_le_normVal (α : Idx) (x : U α) (γ : Idx) :
    wt α γ * |x.1.1 γ| ≤ sSup (Set.range fun δ : Idx => wt α δ * |x.1.1 δ|) :=
  le_csSup x.2.2 ⟨γ, rfl⟩

private lemma normVal_le (α : Idx) (x : U α) {B : ℝ}
    (hB : ∀ γ : Idx, wt α γ * |x.1.1 γ| ≤ B) :
    sSup (Set.range fun δ : Idx => wt α δ * |x.1.1 δ|) ≤ B := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨γ, rfl⟩
  exact hB γ

private noncomputable def stageNorm (α : Idx) : StageNorm (U α) where
  value x := sSup (Set.range fun γ : Idx => wt α γ * |x.1.1 γ|)
  nonneg x := normVal_nonneg α x
  eq_zero x := by
    constructor
    · intro h0
      apply Subtype.ext
      apply Subtype.ext
      funext γ
      have hle : wt α γ * |x.1.1 γ| ≤ 0 := h0 ▸ coord_le_normVal α x γ
      have hge : 0 ≤ wt α γ * |x.1.1 γ| :=
        mul_nonneg (le_of_lt (wt_pos α γ)) (abs_nonneg _)
      have hmul0 : wt α γ * |x.1.1 γ| = 0 := le_antisymm hle hge
      rcases mul_eq_zero.mp hmul0 with hw | habs
      · exact absurd hw (ne_of_gt (wt_pos α γ))
      · exact abs_eq_zero.mp habs
    · rintro rfl
      refine le_antisymm (normVal_le α 0 fun γ => by simp) (normVal_nonneg α 0)
  add_le x y := by
    refine normVal_le α (x + y) fun γ => ?_
    have htri : |x.1.1 γ + y.1.1 γ| ≤ |x.1.1 γ| + |y.1.1 γ| := abs_add_le _ _
    have hw : 0 ≤ wt α γ := le_of_lt (wt_pos α γ)
    calc
      wt α γ * |x.1.1 γ + y.1.1 γ| ≤ wt α γ * (|x.1.1 γ| + |y.1.1 γ|) :=
          mul_le_mul_of_nonneg_left htri hw
      _ = wt α γ * |x.1.1 γ| + wt α γ * |y.1.1 γ| := by ring
      _ ≤ sSup (Set.range fun δ => wt α δ * |x.1.1 δ|) +
          sSup (Set.range fun δ => wt α δ * |y.1.1 δ|) :=
          add_le_add (coord_le_normVal α x γ) (coord_le_normVal α y γ)
  smul a x := by
    by_cases ha : a = 0
    · subst ha
      simp only [zero_smul, abs_zero, zero_mul]
      refine le_antisymm (normVal_le α 0 fun γ => by simp) (normVal_nonneg α 0)
    · have ha_pos : 0 < |a| := abs_pos.mpr ha
      refine le_antisymm ?_ ?_
      · refine normVal_le α (a • x) fun γ => ?_
        calc
          wt α γ * |a * x.1.1 γ| = |a| * (wt α γ * |x.1.1 γ|) := by rw [abs_mul]; ring
          _ ≤ |a| * sSup (Set.range fun δ => wt α δ * |x.1.1 δ|) :=
              mul_le_mul_of_nonneg_left (coord_le_normVal α x γ) (abs_nonneg a)
      · rw [← mul_le_mul_iff_right₀ (inv_pos.mpr ha_pos)]
        rw [inv_mul_cancel_left₀ (ne_of_gt ha_pos)]
        refine normVal_le α x fun γ => ?_
        have h1 : wt α γ * |a * x.1.1 γ| ≤
            sSup (Set.range fun δ => wt α δ * |a * x.1.1 δ|) :=
          coord_le_normVal α (a • x) γ
        have h2 : |a| * (wt α γ * |x.1.1 γ|) ≤
            sSup (Set.range fun δ => wt α δ * |a * x.1.1 δ|) := by
          simpa [abs_mul, mul_left_comm, mul_comm, mul_assoc] using h1
        have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt (inv_pos.mpr ha_pos))
        rwa [inv_mul_cancel_left₀ (ne_of_gt ha_pos)] at h3

private lemma stageNorm_complete (α : Idx) : (stageNorm α).complete := by
  intro u hu
  have hcauchy_coord : ∀ γ : Idx, CauchySeq (fun n : ℕ => (u n).1.1 γ) := by
    intro γ
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 : wt α γ * |(u m - u n).1.1 γ| ≤ (stageNorm α).value (u m - u n) :=
      coord_le_normVal α (u m - u n) γ
    have h2 : (stageNorm α).value (u m - u n) < ε := hN m n hm hn
    have h3 : 1 * |(u m).1.1 γ - (u n).1.1 γ| ≤ wt α γ * |(u m - u n).1.1 γ| :=
      mul_le_mul_of_nonneg_right (wt_ge_one α γ) (abs_nonneg _)
    linarith
  let xfun : Idx → ℝ := fun γ => Filter.limUnder Filter.atTop (fun n : ℕ => (u n).1.1 γ)
  have htend : ∀ γ : Idx, Filter.Tendsto (fun n : ℕ => (u n).1.1 γ) Filter.atTop (nhds (xfun γ)) :=
    fun γ => (hcauchy_coord γ).tendsto_limUnder
  have htail : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ γ : Idx,
      wt α γ * |(u m).1.1 γ - xfun γ| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm γ => ?_⟩
    have hle : ∀ n : ℕ, N ≤ n → wt α γ * |(u m).1.1 γ - (u n).1.1 γ| ≤ ε := by
      intro n hn
      exact le_of_lt (lt_of_le_of_lt (coord_le_normVal α (u m - u n) γ) (hN m n hm hn))
    have ht : Filter.Tendsto (fun n : ℕ => wt α γ * |(u m).1.1 γ - (u n).1.1 γ|)
        Filter.atTop (nhds (wt α γ * |(u m).1.1 γ - xfun γ|)) :=
      ((tendsto_const_nhds.sub (htend γ)).abs).const_mul (wt α γ)
    exact le_of_tendsto ht (Filter.eventually_atTop.mpr ⟨N, hle⟩)
  have hx_supp : ∀ γ : Idx, α < γ → xfun γ = 0 := by
    intro γ hγ
    have h0 : (fun n : ℕ => (u n).1.1 γ) = fun _ => 0 := by
      funext n; exact (u n).2.1 γ hγ
    have ht0 : Filter.Tendsto (fun n : ℕ => (u n).1.1 γ) Filter.atTop (nhds 0) := by
      rw [h0]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (htend γ) ht0
  have hx_bdd : BddAbove (Set.range fun γ : Idx => wt α γ * |xfun γ|) := by
    obtain ⟨N, hN⟩ := htail 1 zero_lt_one
    obtain ⟨B, hB⟩ := (u N).2.2
    refine ⟨B + 1, ?_⟩
    rintro _ ⟨γ, rfl⟩
    have h1 : wt α γ * |(u N).1.1 γ - xfun γ| ≤ 1 := hN N le_rfl γ
    have h2 : wt α γ * |(u N).1.1 γ| ≤ B := hB ⟨γ, rfl⟩
    have htri : |xfun γ| ≤ |(u N).1.1 γ| + |(u N).1.1 γ - xfun γ| := by
      have : xfun γ = (u N).1.1 γ - ((u N).1.1 γ - xfun γ) := by ring
      calc
        |xfun γ| = |(u N).1.1 γ - ((u N).1.1 γ - xfun γ)| := congrArg abs this
        _ ≤ |(u N).1.1 γ| + |(u N).1.1 γ - xfun γ| := abs_sub _ _
    have hw := le_of_lt (wt_pos α γ)
    calc
      wt α γ * |xfun γ| ≤ wt α γ * (|(u N).1.1 γ| + |(u N).1.1 γ - xfun γ|) :=
          mul_le_mul_of_nonneg_left htri hw
      _ = wt α γ * |(u N).1.1 γ| + wt α γ * |(u N).1.1 γ - xfun γ| := by ring
      _ ≤ B + 1 := add_le_add h2 h1
  let xV : V := ⟨xfun, ⟨α, hx_supp, hx_bdd⟩⟩
  let xU : U α := ⟨xV, hx_supp, hx_bdd⟩
  refine ⟨xU, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := htail (ε / 2) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have hle : (stageNorm α).value (u n - xU) ≤ ε / 2 :=
    normVal_le α (u n - xU) (hN n hn)
  linarith

private lemma stageNorm_equiv {α β : Idx} (h : α ≤ β) :
    equivalentOn (stageNorm α).value
      (fun x => (stageNorm β).value (Submodule.inclusion (U_mono h) x)) := by
  obtain ⟨a, b, ha, hb, hwb⟩ := wt_equiv h
  refine ⟨a, b, ha, hb, fun x => ⟨?_, ?_⟩⟩
  · rw [← mul_le_mul_iff_right₀ (inv_pos.mpr ha)]
    rw [inv_mul_cancel_left₀ (ne_of_gt ha)]
    refine normVal_le α x fun γ => ?_
    by_cases hγα : γ ≤ α
    · have h1 : a * (wt α γ * |x.1.1 γ|) ≤ wt β γ * |x.1.1 γ| := by
        have := mul_le_mul_of_nonneg_right (hwb γ hγα).1 (abs_nonneg (x.1.1 γ))
        linarith
      have h2 : wt β γ * |x.1.1 γ| ≤
          (stageNorm β).value (Submodule.inclusion (U_mono h) x) :=
        coord_le_normVal β (Submodule.inclusion (U_mono h) x) γ
      have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) (le_of_lt (inv_pos.mpr ha))
      rwa [inv_mul_cancel_left₀ (ne_of_gt ha)] at h3
    · have hgt : α < γ := lt_of_not_ge hγα
      rw [x.2.1 γ hgt, abs_zero, mul_zero]
      exact mul_nonneg (le_of_lt (inv_pos.mpr ha))
        ((stageNorm β).nonneg (Submodule.inclusion (U_mono h) x))
  · refine normVal_le β (Submodule.inclusion (U_mono h) x) fun γ => ?_
    by_cases hγα : γ ≤ α
    · have h1 : wt β γ * |x.1.1 γ| ≤ b * (wt α γ * |x.1.1 γ|) := by
        have := mul_le_mul_of_nonneg_right (hwb γ hγα).2 (abs_nonneg (x.1.1 γ))
        linarith
      have h2 : b * (wt α γ * |x.1.1 γ|) ≤ b * (stageNorm α).value x :=
        mul_le_mul_of_nonneg_left (coord_le_normVal α x γ) (le_of_lt hb)
      exact le_trans h1 h2
    · have hgt : α < γ := lt_of_not_ge hγα
      change wt β γ * |x.1.1 γ| ≤ b * (stageNorm α).value x
      rw [x.2.1 γ hgt, abs_zero, mul_zero]
      exact mul_nonneg (le_of_lt hb) ((stageNorm α).nonneg x)

private noncomputable def basisVec (γ : Idx) : U γ :=
  open Classical in
  let f : Idx → ℝ := fun δ => if δ = γ then 1 else 0
  have hf : InStage γ f := by
    refine ⟨fun δ hδ => if_neg (ne_of_gt hδ), wt γ γ, ?_⟩
    rintro _ ⟨δ, rfl⟩
    by_cases h : δ = γ
    · subst h; simp [f]
    · simp [f, h, le_of_lt (wt_pos γ γ)]
  ⟨⟨f, ⟨γ, hf⟩⟩, hf⟩

private lemma normVal_basisVec {γ α : Idx} (hγα : γ ≤ α) :
    (stageNorm α).value (Submodule.inclusion (U_mono hγα) (basisVec γ)) = wt α γ := by
  classical
  refine le_antisymm ?_ ?_
  · refine normVal_le α (Submodule.inclusion (U_mono hγα) (basisVec γ)) fun δ => ?_
    change wt α δ * |(if δ = γ then (1 : ℝ) else 0)| ≤ wt α γ
    by_cases h : δ = γ
    · subst h; simp
    · simp [h, le_of_lt (wt_pos α γ)]
  · have h := coord_le_normVal α (Submodule.inclusion (U_mono hγα) (basisVec γ)) γ
    simpa [stageNorm, basisVec] using h

private lemma no_isometric_renorming :
    ¬ ∃ newNorms : ∀ i : Idx, StageNorm (U i),
        (∀ i : Idx, equivalentOn (stageNorm i).value (newNorms i).value) ∧
        ∀ i j (hij : i ≤ j) (x : U i),
          (newNorms j).value (Submodule.inclusion (U_mono hij) x) = (newNorms i).value x := by
  rintro ⟨newNorms, hequiv, hisom⟩
  let W : Idx → ℝ := fun γ => (newNorms γ).value (basisVec γ)
  have hcover : (Set.univ : Set Idx) = ⋃ n : ℕ, {γ : Idx | W γ ≤ (n : ℝ)} := by
    ext γ
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_setOf_eq, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_ge (W γ)
    exact ⟨n, hn⟩
  have hex_inf : ∃ N : ℕ, {γ : Idx | W γ ≤ (N : ℝ)}.Infinite := by
    by_contra hall
    push_neg at hall
    have hcount_each : ∀ n : ℕ, ({γ : Idx | W γ ≤ (n : ℝ)}).Countable := fun n =>
      (hall n).countable
    have hcount_univ : (Set.univ : Set Idx).Countable := by
      rw [hcover]
      exact Set.countable_iUnion hcount_each
    exact uncountable_Idx (Set.countable_univ_iff.mp hcount_univ)
  obtain ⟨N, hN_inf⟩ := hex_inf
  haveI : Infinite {γ : Idx | W γ ≤ (N : ℝ)} := hN_inf.to_subtype
  let emb : ℕ ↪ {γ : Idx | W γ ≤ (N : ℝ)} := Infinite.natEmbedding _
  let φ : ℕ → Idx := fun k => (emb k).1
  have hφ_inj : Function.Injective φ := fun k₁ k₂ h =>
    emb.injective (Subtype.ext h)
  have hφ_W : ∀ k : ℕ, W (φ k) ≤ (N : ℝ) := fun k => (emb k).2
  have hsup_lt : (⨆ k : ℕ, (φ k).val) < ω₁ :=
    Ordinal.iSup_lt_omega_one (fun k => (φ k).2)
  let α : Idx := ⟨⨆ k : ℕ, (φ k).val, hsup_lt⟩
  have hφ_le : ∀ k : ℕ, φ k ≤ α := fun k =>
    Ordinal.le_iSup (fun j : ℕ => (φ j).val) k
  obtain ⟨a, _, ha_pos, _, ha_bound⟩ := hequiv α
  obtain ⟨K, hK⟩ := exists_nat_gt ((N : ℝ) / a)
  have h2K_gt : (N : ℝ) / a < (2 : ℝ) ^ K := by
    have hpow : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self
    exact lt_trans hK hpow
  have hg_le_K : ∀ k : ℕ, g α (φ k) ≤ K := by
    intro k
    have h1 := (ha_bound (Submodule.inclusion (U_mono (hφ_le k)) (basisVec (φ k)))).1
    rw [normVal_basisVec (hφ_le k), hisom (φ k) α (hφ_le k) (basisVec (φ k))] at h1
    have h2 : a * wt α (φ k) ≤ (N : ℝ) := le_trans h1 (hφ_W k)
    have h3 : wt α (φ k) ≤ (N : ℝ) / a := (le_div_iff₀' ha_pos).mpr h2
    have h4 : (2 : ℝ) ^ (g α (φ k)) < (2 : ℝ) ^ K := lt_of_le_of_lt h3 h2K_gt
    by_contra hgt
    push_neg at hgt
    have h5 : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (g α (φ k)) :=
      pow_le_pow_right₀ (by norm_num) (le_of_lt hgt)
    linarith
  have hrange_sub : Set.range φ ⊆ {γ : Idx | γ ≤ α ∧ g α γ ≤ K} := by
    rintro _ ⟨k, rfl⟩
    exact ⟨hφ_le k, hg_le_K k⟩
  have hfin : (Set.range φ).Finite := ((g_props α).1 K).subset hrange_sub
  exact Set.infinite_range_of_injective hφ_inj hfin

theorem solution : type_of% @OMA.S_mo_436689.main :=
  ⟨V, inferInstance, inferInstance, Idx, inferInstance, U, U_mono,
    fun x => x.2, stageNorm, stageNorm_complete, fun _ _ h => stageNorm_equiv h,
    no_isometric_renorming⟩

end OMA.P_mo_436689

theorem OMA.solution : type_of% @OMA.S_mo_436689.main := OMA.P_mo_436689.solution
