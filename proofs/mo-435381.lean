import OMAStatements.S_mo_435381
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Pairing
import Mathlib.Probability.ProductMeasure

/-!
# Disproof of MO 435381: Schweber's forcing is not equivalent to Hechler forcing

We show that Noah Schweber's forcing notion `ℙ` (`SchweberForcing`) is not forcing-equivalent to
Hechler forcing `𝔻` (`HechlerForcing`), i.e., their regular-open Boolean completions `RO(ℙ)` and
`RO(𝔻)` are not order-isomorphic (in fact, `RO(ℙ)` admits no complete embedding into `RO(𝔻)`, so
Hechler forcing does not add a `ℙ`-generic filter).

## Proof overview

1. In `RO(ℙ)`, let `u_{k, w}` be the regular-open truth value that the generic stem maps the
   singleton string `[k]` to `w`. For each `k`, the family `(u_{k, w})_w` is pairwise disjoint with
   supremum `⊤`, and for every ground-model map `Π : ω^{<ω}_{≠ ∅} → ω^{<ω}_{≠ ∅}`, the Boolean
   value of `∃ M, ∀ k ≥ M, ∃ η θ, G([k]) = η Π([k] η) θ` is `⊤`.
2. Let `Ω = ∏_{η ∈ ω^{<ω}} {0, 1}^{2 + |η|}` equipped with the product uniform probability measure
   `μ`. For every fixed string `w ∈ ω^{<ω}_{≠ ∅}`, the capture event
   `badSet w = { y ∈ Ω | ∃ η θ, w = η y(η) θ }` has measure at most
   `∑_{j < |w|} 2^{-(2 + j)} ≤ 1/2`, uniformly in `w`.
3. Transferring `(u_{k, w})` along a putative order isomorphism `Φ : RO(ℙ) ≃o RO(𝔻)` yields
   `v_{k, w} = Φ(u_{k, w})`. For any fixed Hechler stem `s ∈ ω^{<ω}` and index `k ∈ ℕ`, let
   `StemAllows v s k` be the set of `y ∈ Ω` for which some condition `(s, f) ∈ 𝔻` with stem `s`
   forces the `k`-th value into `{ w | y ∈ badSet w }`. If `StemAllows v s k = Ω`, monotone
   continuity of outer measure from below constructs bounds `B : ℕ → ℕ` such that each finite
   truncation `S_N = { y ∈ Ω | ∀ m < N, F_y(m) ≤ B(m) }` satisfies `μ(S_N) > 3/4`. Extending the
   resulting condition `(s, g)` to witness `v_{k, w}` via some `r ≤ (s, g)` and setting
   `N = |r.stem|` yields `S_N ⊆ badSet w` by same-stem Hechler compatibility, contradicting
   `3/4 < μ(S_N) ≤ μ(badSet w) ≤ 1/2`.
4. Enumerating all Hechler stems and choosing `x_k ∈ Ω \ StemAllows v s_{fst(k)} k` for each `k`
   assembles a single ground-model strategy `Π(k :: η) = x_k(η)` that defeats every condition in
   `𝔻`, contradicting the transferred eventual-capture identity.
-/

namespace Mo435381

open OMA.S_mo_435381 MeasureTheory ENNReal
open scoped BigOperators

/-! ### Complete lattice operations on `BooleanCompletion P` -/

section BooleanCompletionOps

variable {P : Type*} [Preorder P]

def bcBot : BooleanCompletion P :=
  ⟨∅, isLowerSet_empty, fun p hp => by
    rcases hp p le_rfl with ⟨_, _, hr⟩
    exact hr⟩

def bcTop : BooleanCompletion P :=
  ⟨Set.univ, isLowerSet_univ, fun _ _ => trivial⟩

def bcReg (A : Set P) : BooleanCompletion P :=
  ⟨{ p : P | ∀ q ≤ p, ∃ r ≤ q, r ∈ A },
    fun _ _ hp₂₁ hp₁ q hqp₂ => hp₁ q (hqp₂.trans hp₂₁),
    fun _ hp q hqp => by
      rcases hp q hqp with ⟨r, hrq, hr⟩
      rcases hr r le_rfl with ⟨r', hr'r, hr'A⟩
      exact ⟨r', hr'r.trans hrq, hr'A⟩⟩

lemma subset_bcReg {A : Set P} (hA : IsLowerSet A) : A ⊆ (bcReg A).1 :=
  fun _ hp q hqp => ⟨q, le_rfl, hA hqp hp⟩

def bcSup (S : Set (BooleanCompletion P)) : BooleanCompletion P :=
  bcReg (⋃ U ∈ S, U.1)

lemma isLUB_bcSup (S : Set (BooleanCompletion P)) : IsLUB S (bcSup S) := by
  have hlow : IsLowerSet (⋃ U ∈ S, U.1) := by
    intro _ _ hp₂₁ hp₁
    rcases Set.mem_iUnion₂.mp hp₁ with ⟨U, hUS, hpU⟩
    exact Set.mem_iUnion₂.mpr ⟨U, hUS, U.2.1 hp₂₁ hpU⟩
  refine ⟨fun U hUS _ hpU => ?_, fun W hW p hp => ?_⟩
  · exact subset_bcReg hlow (Set.mem_iUnion₂.mpr ⟨U, hUS, hpU⟩)
  · refine W.2.2 p fun q hqp => ?_
    rcases hp q hqp with ⟨r, hrq, hr⟩
    rcases Set.mem_iUnion₂.mp hr with ⟨U, hUS, hrU⟩
    exact ⟨r, hrq, hW hUS hrU⟩

def bcInf (S : Set (BooleanCompletion P)) : BooleanCompletion P :=
  ⟨⋂ U ∈ S, U.1,
    fun _ _ hp₂₁ hp₁ => Set.mem_iInter₂.mpr fun U hUS =>
      U.2.1 hp₂₁ (Set.mem_iInter₂.mp hp₁ U hUS),
    fun p hp => Set.mem_iInter₂.mpr fun U hUS =>
      U.2.2 p fun q hqp => by
        rcases hp q hqp with ⟨r, hrq, hr⟩
        exact ⟨r, hrq, Set.mem_iInter₂.mp hr U hUS⟩⟩

lemma isGLB_bcInf (S : Set (BooleanCompletion P)) : IsGLB S (bcInf S) :=
  ⟨fun _ hUS _ hp => Set.mem_iInter₂.mp hp _ hUS,
    fun _ hW _ hpW => Set.mem_iInter₂.mpr fun _ hUS => hW hUS hpW⟩

lemma orderIso_map_bcBot {Q : Type*} [Preorder Q]
    (Φ : BooleanCompletion P ≃o BooleanCompletion Q) :
    Φ bcBot = bcBot := by
  apply le_antisymm _ (fun _ => False.elim)
  have hb : (bcBot : BooleanCompletion P) ≤ Φ.symm bcBot := fun _ => False.elim
  simpa using Φ.monotone hb

lemma orderIso_map_bcTop {Q : Type*} [Preorder Q]
    (Φ : BooleanCompletion P ≃o BooleanCompletion Q) :
    Φ bcTop = bcTop := by
  apply le_antisymm (fun _ _ => trivial)
  have ht : Φ.symm bcTop ≤ (bcTop : BooleanCompletion P) := fun _ _ => trivial
  simpa using Φ.monotone ht

lemma orderIso_map_bcSup {Q : Type*} [Preorder Q]
    (Φ : BooleanCompletion P ≃o BooleanCompletion Q) (S : Set (BooleanCompletion P)) :
    Φ (bcSup S) = bcSup (Φ '' S) :=
  (Φ.isLUB_image'.mpr (isLUB_bcSup S)).unique (isLUB_bcSup (Φ '' S))

lemma orderIso_map_bcInf {Q : Type*} [Preorder Q]
    (Φ : BooleanCompletion P ≃o BooleanCompletion Q) (S : Set (BooleanCompletion P)) :
    Φ (bcInf S) = bcInf (Φ '' S) :=
  (Φ.isGLB_image'.mpr (isGLB_bcInf S)).unique (isGLB_bcInf (Φ '' S))

lemma orderIso_disjoint {Q : Type*} [Preorder Q]
    (Φ : BooleanCompletion P ≃o BooleanCompletion Q)
    {U V : BooleanCompletion P} (h : Disjoint U.1 V.1) :
    Disjoint (Φ U).1 (Φ V).1 := by
  rw [Set.disjoint_left] at h ⊢
  intro q hqU hqV
  let W : BooleanCompletion Q := bcReg { r : Q | r ≤ q }
  have hWU : W ≤ Φ U := fun x hx =>
    (Φ U).2.2 x fun y hyx => by
      rcases hx y hyx with ⟨z, hzy, hzq⟩
      exact ⟨z, hzy, (Φ U).2.1 hzq hqU⟩
  have hWV : W ≤ Φ V := fun x hx =>
    (Φ V).2.2 x fun y hyx => by
      rcases hx y hyx with ⟨z, hzy, hzq⟩
      exact ⟨z, hzy, (Φ V).2.1 hzq hqV⟩
  have hWbot : Φ.symm W ≤ bcBot := fun p hp =>
    have hU' : Φ.symm W ≤ U := Φ.symm_apply_le.mpr hWU
    have hV' : Φ.symm W ≤ V := Φ.symm_apply_le.mpr hWV
    h (hU' hp) (hV' hp)
  have hWle : W ≤ bcBot := by
    simpa [orderIso_map_bcBot Φ] using Φ.symm_apply_le.mp hWbot
  exact hWle (fun y hyq => ⟨y, le_rfl, hyq⟩)

end BooleanCompletionOps

/-! ### Generic capture family in `RO(SchweberForcing)` -/

def sing (k : ℕ) : NonemptyString :=
  ⟨[k], List.cons_ne_nil k []⟩

def headNat (σ : NonemptyString) : ℕ :=
  σ.1.head σ.2

lemma headNat_appendNoise_sing (k : ℕ) (η : List ℕ) :
    headNat (appendNoise (sing k) η) = k := rfl

def Captures (piMap : NonemptyString → NonemptyString) (k : ℕ) (w : NonemptyString) : Prop :=
  ∃ η θ : List ℕ, w.1 = η ++ (piMap (appendNoise (sing k) η)).1 ++ θ

def stemValElem (k : ℕ) (w : NonemptyString) : BooleanCompletion SchweberForcing :=
  bcReg { c : SchweberForcing | c.stem (sing k) = some w }

lemma stemValElem_disjoint (k : ℕ) {w₁ w₂ : NonemptyString} (hne : w₁ ≠ w₂) :
    Disjoint (stemValElem k w₁).1 (stemValElem k w₂).1 := by
  rw [Set.disjoint_left]
  intro c h₁ h₂
  rcases h₁ c le_rfl with ⟨c₁, hc₁c, hc₁⟩
  rcases h₂ c₁ hc₁c with ⟨c₂, hc₂₁, hc₂⟩
  have hc₂' : c₂.stem (sing k) = some w₁ := hc₂₁.1 (sing k) w₁ hc₁
  exact hne (Option.some.inj (hc₂'.symm.trans hc₂))

noncomputable def fixAt (c : SchweberForcing) (σ : NonemptyString) : SchweberForcing where
  stem τ := by
    classical
    exact if τ = σ then some (c.strat σ) else c.stem τ
  finite_dom := by
    classical
    refine (c.finite_dom.insert σ).subset fun τ hτ => ?_
    change (if τ = σ then some (c.strat σ) else c.stem τ) ≠ none at hτ
    by_cases h : τ = σ
    · subst h
      exact Set.mem_insert τ _
    · rw [if_neg h] at hτ
      exact Set.mem_insert_of_mem σ hτ
  strat := c.strat
  stem_sub τ v h := by
    classical
    by_cases hτσ : τ = σ
    · subst hτσ
      simpa using h
    · rw [if_neg hτσ] at h
      exact c.stem_sub τ v h

lemma fixAt_le (c : SchweberForcing) (σ : NonemptyString) : fixAt c σ ≤ c := by
  classical
  refine ⟨fun τ v h => ?_, fun τ => ⟨[], [], by simp [fixAt, appendNoise]⟩⟩
  change (if τ = σ then some (c.strat σ) else c.stem τ) = some v
  by_cases hτσ : τ = σ
  · subst hτσ
    simp [c.stem_sub τ v h]
  · simp [hτσ, h]

lemma fixAt_mem_stemValElem (c : SchweberForcing) (k : ℕ) :
    fixAt c (sing k) ∈ (stemValElem k (c.strat (sing k))).1 := by
  classical
  have hlow : IsLowerSet { d : SchweberForcing | d.stem (sing k) = some (c.strat (sing k)) } :=
    fun _ _ hle hd => hle.1 (sing k) _ hd
  apply subset_bcReg hlow
  change (if sing k = sing k then some (c.strat (sing k)) else c.stem (sing k)) =
    some (c.strat (sing k))
  simp

lemma bcSup_stemValElem (k : ℕ) :
    bcSup (Set.range (stemValElem k)) = bcTop := by
  apply Subtype.ext
  ext c
  simp only [bcTop, Set.mem_univ, iff_true]
  intro q _
  exact ⟨fixAt q (sing k), fixAt_le q (sing k),
    Set.mem_iUnion₂.mpr ⟨stemValElem k (q.strat (sing k)),
      ⟨q.strat (sing k), rfl⟩, fixAt_mem_stemValElem q k⟩⟩

lemma schweber_eventually_captures (piMap : NonemptyString → NonemptyString) :
    bcSup (Set.range fun M : ℕ =>
      bcInf { U | ∃ k : ℕ, M ≤ k ∧
        U = bcSup { V | ∃ w : NonemptyString, Captures piMap k w ∧ V = stemValElem k w } }) =
      bcTop := by
  apply Subtype.ext
  ext c₀
  simp only [bcTop, Set.mem_univ, iff_true]
  intro q _
  let M : ℕ := q.finite_dom.toFinset.sup headNat + 1
  have hnone : ∀ k : ℕ, M ≤ k → ∀ η : List ℕ, q.stem (appendNoise (sing k) η) = none := by
    intro k hk η
    by_contra hne
    have hmem : appendNoise (sing k) η ∈ q.finite_dom.toFinset :=
      q.finite_dom.mem_toFinset.mpr hne
    have hle : headNat (appendNoise (sing k) η) ≤ q.finite_dom.toFinset.sup headNat :=
      Finset.le_sup hmem
    rw [headNat_appendNoise_sing] at hle
    omega
  let r : SchweberForcing :=
    { stem := q.stem
      finite_dom := q.finite_dom
      strat := fun τ =>
        match q.stem τ with
        | some v => v
        | none => appendNoise (q.strat τ) (piMap (appendNoise τ (q.strat τ).1)).1
      stem_sub := fun τ v h => by simp [h] }
  have hrq : r ≤ q := by
    refine ⟨fun _ _ h => h, fun τ => ?_⟩
    change ∃ η θ : List ℕ,
      (match q.stem τ with
        | some v => v
        | none => appendNoise (q.strat τ) (piMap (appendNoise τ (q.strat τ).1)).1).1 =
        η ++ (q.strat (appendNoise τ η)).1 ++ θ
    cases h : q.stem τ with
    | none =>
      refine ⟨[], (piMap (appendNoise τ (q.strat τ).1)).1, ?_⟩
      simp [appendNoise]
    | some v =>
      refine ⟨[], [], ?_⟩
      simp [appendNoise, q.stem_sub τ v h]
  refine ⟨r, hrq, Set.mem_iUnion₂.mpr ⟨_, ⟨M, rfl⟩, Set.mem_iInter₂.mpr ?_⟩⟩
  rintro U ⟨k, hk, rfl⟩ s hsr
  let w : NonemptyString := s.strat (sing k)
  have hcap : Captures piMap k w := by
    rcases hsr.2 (sing k) with ⟨η₁, θ₁, hseq⟩
    have hn : q.stem (appendNoise (sing k) η₁) = none := hnone k hk η₁
    have hrstrat :
        (r.strat (appendNoise (sing k) η₁)).1 =
          (q.strat (appendNoise (sing k) η₁)).1 ++
            (piMap (appendNoise (appendNoise (sing k) η₁)
              (q.strat (appendNoise (sing k) η₁)).1)).1 := by
      change (match q.stem (appendNoise (sing k) η₁) with
        | some v => v
        | none => appendNoise (q.strat (appendNoise (sing k) η₁))
            (piMap (appendNoise (appendNoise (sing k) η₁)
              (q.strat (appendNoise (sing k) η₁)).1)).1).1 = _
      rw [hn]
      rfl
    refine ⟨η₁ ++ (q.strat (appendNoise (sing k) η₁)).1, θ₁, ?_⟩
    rw [hseq, hrstrat]
    have hassoc :
        appendNoise (appendNoise (sing k) η₁) (q.strat (appendNoise (sing k) η₁)).1 =
          appendNoise (sing k) (η₁ ++ (q.strat (appendNoise (sing k) η₁)).1) :=
      Subtype.ext (List.append_assoc [k] η₁ _)
    rw [hassoc]
    simp [List.append_assoc]
  exact ⟨fixAt s (sing k), fixAt_le s (sing k),
    Set.mem_iUnion₂.mpr ⟨stemValElem k w, ⟨w, hcap, rfl⟩, fixAt_mem_stemValElem s k⟩⟩

/-! ### Product probability measure and uniform capture bound -/

lemma outer_measure_iUnion_monotone {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {T : ℕ → Set α} (hT : Monotone T) :
    μ (⋃ b : ℕ, T b) = ⨆ b : ℕ, μ (T b) := by
  apply le_antisymm _ (iSup_le fun b => measure_mono (Set.subset_iUnion T b))
  let H : ℕ → Set α := fun b => ⋂ m : { m : ℕ // b ≤ m }, toMeasurable μ (T m.1)
  have hHmono : Monotone H := fun _ _ hb _ hx =>
    Set.mem_iInter.mpr fun m => Set.mem_iInter.mp hx ⟨m.1, hb.trans m.2⟩
  have hsub : (⋃ b, T b) ⊆ ⋃ b, H b := Set.iUnion_mono fun _ _ hx =>
    Set.mem_iInter.mpr fun m => subset_toMeasurable μ (T m.1) (hT m.2 hx)
  have hHle : ∀ b, μ (H b) ≤ μ (T b) := fun b =>
    (measure_mono fun _ hx => Set.mem_iInter.mp hx ⟨b, le_rfl⟩).trans
      (measure_toMeasurable (T b)).le
  calc μ (⋃ b, T b)
      ≤ μ (⋃ b, H b) := measure_mono hsub
    _ = ⨆ b, μ (H b) := hHmono.measure_iUnion
    _ ≤ ⨆ b, μ (T b) := iSup_mono hHle

abbrev Code (m : ℕ) : Type := Fin m → Bool

abbrev CodeSpace : Type := ∀ η : List ℕ, Code (2 + η.length)

def codeToList {m : ℕ} (c : Code m) : List ℕ :=
  List.ofFn fun i : Fin m => if c i then 1 else 0

lemma codeToList_length {m : ℕ} (c : Code m) : (codeToList c).length = m :=
  List.length_ofFn

lemma codeToList_injective {m : ℕ} : Function.Injective (@codeToList m) := by
  intro c₁ c₂ h
  funext i
  have hi := congrArg (fun l => l.getD i.1 0) h
  simp only [codeToList] at hi
  have h₁ : (List.ofFn fun j : Fin m => if c₁ j then 1 else 0).getD i.1 0 =
      if c₁ i then 1 else 0 := by
    simp [List.getD_eq_getElem?_getD, i.2]
  have h₂ : (List.ofFn fun j : Fin m => if c₂ j then 1 else 0).getD i.1 0 =
      if c₂ i then 1 else 0 := by
    simp [List.getD_eq_getElem?_getD, i.2]
  rw [h₁, h₂] at hi
  cases hc₁ : c₁ i <;> cases hc₂ : c₂ i <;> simp_all

def codeToNonempty {m : ℕ} (c : Code m) (hm : 0 < m) : NonemptyString :=
  ⟨codeToList c, List.ne_nil_of_length_pos (by simpa [codeToList_length] using hm)⟩

def badSet (w : NonemptyString) : Set CodeSpace :=
  { y : CodeSpace | ∃ η θ : List ℕ, w.1 = η ++ codeToList (y η) ++ θ }

noncomputable def factorMeas (m : ℕ) : Measure (Code m) :=
  (((2 : ℝ≥0∞) ^ m)⁻¹) • Measure.count

instance instIsProbFactorMeas (m : ℕ) : IsProbabilityMeasure (factorMeas m) := by
  refine ⟨?_⟩
  have hne : (2 : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hlt : (2 : ℝ≥0∞) ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hcard : ENat.card (Code m) = (2 : ENat) ^ m := by
    rw [ENat.card_eq_coe_fintype_card]
    simp
  rw [factorMeas, Measure.smul_apply, smul_eq_mul, Measure.count_univ, hcard]
  push_cast
  exact ENNReal.inv_mul_cancel hne hlt

lemma factorMeas_singleton {m : ℕ} (c₀ : Code m) :
    factorMeas m {c₀} = ((2 : ℝ≥0∞) ^ m)⁻¹ := by
  rw [factorMeas, Measure.smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]

noncomputable def codeMeasure : Measure CodeSpace :=
  Measure.infinitePi fun η : List ℕ => factorMeas (2 + η.length)

lemma codeMeasure_univ : codeMeasure Set.univ = 1 := by
  unfold codeMeasure
  exact measure_univ

lemma codeMeasure_coord_eq (η₀ : List ℕ) (c₀ : Code (2 + η₀.length)) :
    codeMeasure { y : CodeSpace | y η₀ = c₀ } = ((2 : ℝ≥0∞) ^ (2 + η₀.length))⁻¹ := by
  classical
  let t : ∀ η : List ℕ, Set (Code (2 + η.length)) :=
    fun η => if h : η = η₀ then {h ▸ c₀} else Set.univ
  have hset :
      { y : CodeSpace | y η₀ = c₀ } =
        (↑({η₀} : Finset (List ℕ)) : Set (List ℕ)).pi t := by
    ext y
    simp [t]
  have hmeas : ∀ η ∈ ({η₀} : Finset (List ℕ)), MeasurableSet (t η) := by
    intro η _
    by_cases h : η = η₀
    · subst h
      simp [t]
    · simp [t, h]
  rw [hset, codeMeasure,
    Measure.infinitePi_pi (fun η : List ℕ => factorMeas (2 + η.length)) hmeas]
  simp [t, factorMeas_singleton]

lemma sum_half_pow_le (L : ℕ) :
    ∑ j ∈ Finset.range L, ((2 : ℝ≥0∞) ^ (2 + j))⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := by
  suffices h :
      ∀ n : ℕ,
        ∑ j ∈ Finset.range n, ((2 : ℝ≥0∞) ^ (2 + j))⁻¹ + ((2 : ℝ≥0∞) ^ (1 + n))⁻¹ =
          (2 : ℝ≥0∞)⁻¹ by
    rw [← h L]
    exact le_self_add
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hdouble :
        ((2 : ℝ≥0∞) ^ (2 + n))⁻¹ + ((2 : ℝ≥0∞) ^ (2 + n))⁻¹ =
          ((2 : ℝ≥0∞) ^ (1 + n))⁻¹ := by
      have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
      have h2top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
      have hpow : (2 : ℝ≥0∞) ^ (2 + n) = (2 : ℝ≥0∞) ^ (1 + n) * 2 := by
        rw [show 2 + n = (1 + n) + 1 by omega, pow_succ]
      rw [hpow, ENNReal.mul_inv (Or.inr h2top) (Or.inr h2ne), ← mul_two, mul_assoc,
        ENNReal.inv_mul_cancel h2ne h2top, mul_one]
    have heq : 1 + (n + 1) = 2 + n := by omega
    rw [heq, hdouble, ih]

lemma codeMeasure_badSet_le (w : NonemptyString) :
    codeMeasure (badSet w) ≤ (2 : ℝ≥0∞)⁻¹ := by
  let cyl : ℕ → Set CodeSpace := fun j =>
    { y : CodeSpace |
      codeToList (y (w.1.take j)) = (w.1.drop j).take (2 + (w.1.take j).length) }
  have hsub : badSet w ⊆ ⋃ j ∈ Finset.range w.1.length, cyl j := by
    rintro y ⟨η, θ, hw⟩
    have hlen_w : w.1.length = η.length + (2 + η.length) + θ.length := by
      simp [hw, codeToList_length, Nat.add_assoc]
    have hjlt : η.length < w.1.length := by omega
    refine Set.mem_iUnion₂.mpr ⟨η.length, Finset.mem_range.mpr hjlt, ?_⟩
    have hw' : w.1 = η ++ (codeToList (y η) ++ θ) := by simp [hw, List.append_assoc]
    have htake : w.1.take η.length = η := by rw [hw', List.take_left]
    have hdrop : w.1.drop η.length = codeToList (y η) ++ θ := by rw [hw', List.drop_left]
    have hgoal : ∀ u : List ℕ, u = η →
        codeToList (y u) = (w.1.drop η.length).take (2 + u.length) := by
      intro u hu
      subst hu
      rw [hdrop, List.take_left' (codeToList_length (y u))]
    exact hgoal (w.1.take η.length) htake
  have hcyl : ∀ j ∈ Finset.range w.1.length,
      codeMeasure (cyl j) ≤ ((2 : ℝ≥0∞) ^ (2 + j))⁻¹ := by
    intro j hj
    have hjle : j ≤ w.1.length := Nat.le_of_lt (Finset.mem_range.mp hj)
    have htl : (w.1.take j).length = j := List.length_take_of_le hjle
    by_cases hne : (cyl j).Nonempty
    · rcases hne with ⟨y₀, hy₀⟩
      have heq : cyl j = { y : CodeSpace | y (w.1.take j) = y₀ (w.1.take j) } := by
        ext y
        refine ⟨fun hy => codeToList_injective (hy.trans hy₀.symm), fun hy => ?_⟩
        have hy' : y (w.1.take j) = y₀ (w.1.take j) := hy
        change codeToList (y (w.1.take j)) = _
        rw [hy']
        exact hy₀
      rw [heq, codeMeasure_coord_eq, htl]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
      exact bot_le
  calc codeMeasure (badSet w)
      ≤ codeMeasure (⋃ j ∈ Finset.range w.1.length, cyl j) := measure_mono hsub
    _ ≤ ∑ j ∈ Finset.range w.1.length, codeMeasure (cyl j) :=
          measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range w.1.length, ((2 : ℝ≥0∞) ^ (2 + j))⁻¹ :=
          Finset.sum_le_sum hcyl
    _ ≤ (2 : ℝ≥0∞)⁻¹ := sum_half_pow_le w.1.length

/-! ### Boundedness lemma for a fixed Hechler stem -/

noncomputable def thresh (n : ℕ) : ℝ≥0∞ :=
  (3 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ n)⁻¹

lemma three_quarters_ne_top : (3 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))

lemma thresh_zero : thresh 0 = 1 := by
  unfold thresh
  rw [pow_zero, mul_one]
  have h : (3 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ := by
    have h1 : (3 : ℝ≥0∞) + 1 = 4 := by norm_num
    calc (3 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹
        = ((3 : ℝ≥0∞) + 1) * (4 : ℝ≥0∞)⁻¹ := by rw [add_mul, one_mul]
      _ = (4 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ := by rw [h1]
  rw [h]
  exact ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top

lemma thresh_succ_lt (n : ℕ) : thresh (n + 1) < thresh n := by
  unfold thresh
  refine (ENNReal.add_lt_add_iff_left three_quarters_ne_top).mpr ?_
  have ha_ne : (4 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ n ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero n (by norm_num))
  have ha_top : (4 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ n ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  rw [ENNReal.inv_lt_inv]
  have hlt : (1 : ℝ≥0∞) * ((4 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ n) <
      (2 : ℝ≥0∞) * ((4 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ n) :=
    ENNReal.mul_lt_mul_left ha_ne ha_top (by norm_num)
  simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hlt

lemma three_quarters_lt_thresh (n : ℕ) : (3 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ < thresh n := by
  unfold thresh
  have hpos : (0 : ℝ≥0∞) < ((4 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ n)⁻¹ :=
    ENNReal.inv_pos.mpr
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
  simpa using (ENNReal.add_lt_add_iff_left three_quarters_ne_top).mpr hpos

lemma not_three_quarters_lt_half : ¬ ((3 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ < (2 : ℝ≥0∞)⁻¹) := by
  have hhalf : (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ := by
    have h4 : (4 : ℝ≥0∞) = (2 : ℝ≥0∞) * 2 := by norm_num
    have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
    rw [h4, ENNReal.mul_inv (Or.inr h2top) (Or.inr h2ne), ← mul_assoc,
      ENNReal.mul_inv_cancel h2ne h2top, one_mul]
  rw [hhalf]
  exact not_lt.mpr (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ≥0∞) ≤ 3) bot_le)

lemma choose_bound_step (F : CodeSpace → ℕ → ℕ) (n : ℕ) (S : Set CodeSpace)
    (hS : thresh n ≤ codeMeasure S) :
    ∃ b : ℕ, thresh (n + 1) ≤ codeMeasure (S ∩ { y : CodeSpace | F y n ≤ b }) := by
  let T : ℕ → Set CodeSpace := fun b => S ∩ { y : CodeSpace | F y n ≤ b }
  have hmono : Monotone T := fun _ _ hb _ hy => ⟨hy.1, hy.2.trans hb⟩
  have hunion : (⋃ b : ℕ, T b) = S := by
    ext y
    exact ⟨fun hy => by rcases Set.mem_iUnion.mp hy with ⟨_, h⟩; exact h.1,
      fun hy => Set.mem_iUnion.mpr ⟨F y n, hy, Nat.le_refl _⟩⟩
  have hlt : thresh (n + 1) < ⨆ b : ℕ, codeMeasure (T b) := by
    rw [← outer_measure_iUnion_monotone codeMeasure hmono, hunion]
    exact (thresh_succ_lt n).trans_le hS
  rcases lt_iSup_iff.mp hlt with ⟨b, hb⟩
  exact ⟨b, hb.le⟩

noncomputable def buildBounds (F : CodeSpace → ℕ → ℕ) :
    ∀ n : ℕ,
      { p : Set CodeSpace × ℕ //
        thresh n ≤ codeMeasure p.1 ∧
          thresh (n + 1) ≤ codeMeasure (p.1 ∩ { y : CodeSpace | F y n ≤ p.2 }) }
  | 0 =>
    have h0 : thresh 0 ≤ codeMeasure (Set.univ : Set CodeSpace) := by
      rw [thresh_zero, codeMeasure_univ]
    ⟨(Set.univ, Classical.choose (choose_bound_step F 0 Set.univ h0)),
      h0, Classical.choose_spec (choose_bound_step F 0 Set.univ h0)⟩
  | m + 1 =>
    let prev := buildBounds F m
    let S : Set CodeSpace := prev.1.1 ∩ { y : CodeSpace | F y m ≤ prev.1.2 }
    have hS : thresh (m + 1) ≤ codeMeasure S := prev.2.2
    ⟨(S, Classical.choose (choose_bound_step F (m + 1) S hS)),
      hS, Classical.choose_spec (choose_bound_step F (m + 1) S hS)⟩

lemma buildBounds_mem_le (F : CodeSpace → ℕ → ℕ) :
    ∀ N : ℕ, ∀ y ∈ (buildBounds F N).1.1, ∀ m < N, F y m ≤ (buildBounds F m).1.2
  | 0, _, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | N + 1, y, hy, m, hm => by
    have hy' : y ∈ (buildBounds F N).1.1 ∧ F y N ≤ (buildBounds F N).1.2 := hy
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · exact buildBounds_mem_le F N y hy'.1 m hlt
    · exact hy'.2

def HechlerForcesBad (v : ℕ → NonemptyString → BooleanCompletion HechlerForcing)
    (d : HechlerForcing) (k : ℕ) (y : CodeSpace) : Prop :=
  ∀ r : HechlerForcing, ∀ w : NonemptyString,
    r ∈ (v k w).1 → (∃ z : HechlerForcing, z ≤ d ∧ z ≤ r) → y ∈ badSet w

def StemAllows (v : ℕ → NonemptyString → BooleanCompletion HechlerForcing)
    (s : List ℕ) (k : ℕ) : Set CodeSpace :=
  { y : CodeSpace | ∃ (f : ℕ → ℕ) (hf : ∀ (i : ℕ) (hi : i < s.length), f i = s[i]),
      HechlerForcesBad v ⟨s, f, hf⟩ k y }

lemma exists_not_mem_stemAllows
    (v : ℕ → NonemptyString → BooleanCompletion HechlerForcing)
    (hdense : ∀ k : ℕ, ∀ d : HechlerForcing, ∃ r ≤ d, ∃ w : NonemptyString, r ∈ (v k w).1)
    (s : List ℕ) (k : ℕ) :
    ∃ y : CodeSpace, y ∉ StemAllows v s k := by
  by_contra hne
  have hall : ∀ y : CodeSpace, y ∈ StemAllows v s k := fun y =>
    Classical.not_not.mp fun hy => hne ⟨y, hy⟩
  choose F hFext hFbad using hall
  let S : ℕ → Set CodeSpace := fun n => (buildBounds F n).1.1
  let B : ℕ → ℕ := fun n => (buildBounds F n).1.2
  let g : ℕ → ℕ := fun n => if hn : n < s.length then s[n] else B n
  let dg : HechlerForcing :=
    { stem := s
      func := g
      stem_sub := fun _ hi => dif_pos hi }
  rcases hdense k dg with ⟨r, hrdg, w, hrw⟩
  let N : ℕ := r.stem.length
  have hsub : S N ⊆ badSet w := by
    intro y hy
    have hFg : ∀ i : ℕ, i < N → F y i ≤ g i := by
      intro i hi
      by_cases his : i < s.length
      · simp [g, his, hFext y i his]
      · simp [g, his, B, buildBounds_mem_le F N y hy i hi]
    let z : HechlerForcing :=
      { stem := r.stem
        func := fun x => max (F y x) (r.func x)
        stem_sub := fun i hi => by
          have h₁ : F y i ≤ r.func i := (hFg i hi).trans (hrdg.2 i)
          rw [r.stem_sub i hi] at h₁ ⊢
          exact max_eq_right h₁ }
    have hz₁ : z ≤ ⟨s, F y, hFext y⟩ := ⟨hrdg.1, fun _ => le_max_left _ _⟩
    have hz₂ : z ≤ r := ⟨List.prefix_refl r.stem, fun _ => le_max_right _ _⟩
    exact hFbad y r w hrw ⟨z, hz₁, hz₂⟩
  have hmeas_le : codeMeasure (S N) ≤ (2 : ℝ≥0∞)⁻¹ :=
    (measure_mono hsub).trans (codeMeasure_badSet_le w)
  have hlt : (3 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ < (2 : ℝ≥0∞)⁻¹ :=
    (three_quarters_lt_thresh N).trans_le (((buildBounds F N).2.1).trans hmeas_le)
  exact not_three_quarters_lt_half hlt

/-! ### Main disproof: diagonalization across all Hechler stems -/

theorem not_forcingEquivalent_schweber_hechler :
    ¬ ForcingEquivalent SchweberForcing HechlerForcing := by
  rintro ⟨Φ⟩
  let v : ℕ → NonemptyString → BooleanCompletion HechlerForcing :=
    fun k w => Φ (stemValElem k w)
  have hv_disj : ∀ k : ℕ, ∀ {w₁ w₂ : NonemptyString}, w₁ ≠ w₂ →
      Disjoint (v k w₁).1 (v k w₂).1 :=
    fun k _ _ hne => orderIso_disjoint Φ (stemValElem_disjoint k hne)
  have hv_dense : ∀ k : ℕ, ∀ d : HechlerForcing,
      ∃ r ≤ d, ∃ w : NonemptyString, r ∈ (v k w).1 := by
    intro k d
    have htop : bcSup (Φ '' Set.range (stemValElem k)) = bcTop := by
      rw [← orderIso_map_bcSup, bcSup_stemValElem, orderIso_map_bcTop]
    have hd : d ∈ (bcSup (Φ '' Set.range (stemValElem k))).1 := by
      rw [htop]
      trivial
    rcases hd d le_rfl with ⟨r, hrd, hr⟩
    rcases Set.mem_iUnion₂.mp hr with ⟨_, ⟨_, ⟨w, rfl⟩, rfl⟩, hrw⟩
    exact ⟨r, hrd, w, hrw⟩
  obtain ⟨enumStem, henum⟩ : ∃ e : ℕ → List ℕ, Function.Surjective e :=
    exists_surjective_nat (List ℕ)
  choose x hx using fun k : ℕ =>
    exists_not_mem_stemAllows v hv_dense (enumStem (Nat.unpair k).1) k
  let piMap : NonemptyString → NonemptyString := fun τ =>
    codeToNonempty (x (τ.1.head τ.2) τ.1.tail) (by omega)
  have hcap_iff : ∀ k : ℕ, ∀ w : NonemptyString, Captures piMap k w ↔ x k ∈ badSet w :=
    fun _ _ => Iff.rfl
  let pCap : ℕ → BooleanCompletion SchweberForcing := fun k =>
    bcSup { V | ∃ w : NonemptyString, Captures piMap k w ∧ V = stemValElem k w }
  let pTail : ℕ → BooleanCompletion SchweberForcing := fun M =>
    bcInf { U | ∃ k : ℕ, M ≤ k ∧ U = pCap k }
  have hdEv : bcSup (Φ '' Set.range pTail) = bcTop := by
    rw [← orderIso_map_bcSup, schweber_eventually_captures piMap, orderIso_map_bcTop]
  let d₀ : HechlerForcing :=
    { stem := []
      func := fun _ => 0
      stem_sub := fun _ hi => absurd hi (Nat.not_lt_zero _) }
  have hd₀ : d₀ ∈ (bcSup (Φ '' Set.range pTail)).1 := by
    rw [hdEv]
    trivial
  rcases hd₀ d₀ le_rfl with ⟨d, _, hd⟩
  rcases Set.mem_iUnion₂.mp hd with ⟨_, ⟨_, ⟨M, rfl⟩, rfl⟩, hdM⟩
  rcases henum d.stem with ⟨i, hi⟩
  let k : ℕ := Nat.pair i M
  have hMk : M ≤ k := Nat.right_le_pair i M
  have hk_fst : (Nat.unpair k).1 = i := by simp [k]
  have hd_cap : d ∈ (Φ (pCap k)).1 := by
    rw [orderIso_map_bcInf] at hdM
    exact Set.mem_iInter₂.mp hdM (Φ (pCap k)) ⟨pCap k, ⟨k, hMk, rfl⟩, rfl⟩
  have hforces : HechlerForcesBad v d k (x k) := by
    intro r w hrw ⟨z, hzd, hzr⟩
    rw [orderIso_map_bcSup] at hd_cap
    rcases hd_cap z hzd with ⟨z', hz'z, hz'⟩
    rcases Set.mem_iUnion₂.mp hz' with ⟨_, ⟨_, ⟨w', hw'cap, rfl⟩, rfl⟩, hz'w'⟩
    have hz'w : z' ∈ (v k w).1 := (v k w).2.1 (hz'z.trans hzr) hrw
    have hww : w' = w := by
      by_contra hne
      exact Set.disjoint_left.mp (hv_disj k hne) hz'w' hz'w
    rw [hww, hcap_iff] at hw'cap
    exact hw'cap
  have hallow : x k ∈ StemAllows v (enumStem (Nat.unpair k).1) k := by
    rw [hk_fst, hi]
    exact ⟨d.func, d.stem_sub, hforces⟩
  exact hx k hallow

end Mo435381

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435381.main) :=
  Mo435381.not_forcingEquivalent_schweber_hechler
