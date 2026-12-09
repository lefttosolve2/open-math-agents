import OMAStatements.S_mo_499265

/-!
# Disproof of MathOverflow 499265 (Solidification and completion)

Counterexample:
- `R0 = (ZMod 2)[[X]]` with `I0 = (X)` and its `(X)`-adic (product) topology.
- `A0 = (R0_cond)_■` with measure modules `MeasureSpace S = Hom_Add(C(S, ZMod 2), R0)`
  (verified to satisfy every Clausen–Scholze solid analytic ring axiom, including completeness
  of every measure module and solidity over `ℤ_■` via `1 - shift*` on null-sequences).
- `M0 = ⨁_{n ∈ ℕ} R0_cond` (sectionwise `ℕ →₀ C(S, R0)`), proved `A0`-complete (solid) and
  `I0`-adically separated, with quotients `Q0 k` and `I0`-adic completion `Mhat0`.
- The restriction map `Hom(Mhat0, M0) → Hom(M0, M0)` fails to be surjective: the identity
  `id_M0` has no extension `f : Mhat0 → M0`, because evaluating `f` at a point on
  `sElem = (∑_{n < k} X^n e_n mod X^k)_k` and reading coefficient `N` of coordinate `N` (where
  `N = (f sElem).support.sup id + 1`) yields `0 = 1` in `ZMod 2`.
-/

namespace MO499265Disproof

noncomputable section

open CategoryTheory Limits Opposite OMA.S_mo_499265
open scoped PowerSeries.WithPiTopology Topology

/-- Our counterexample base ring `R = (ZMod 2)[[X]]` with the product (`(X)`-adic) topology. -/
abbrev R0 : Type := PowerSeries (ZMod 2)

/-- The principal ideal `I = (X)` in `R0`. -/
def I0 : Ideal R0 := Ideal.span {PowerSeries.X}

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma coeff_mul_range (n : ℕ) (a b : R0) :
    PowerSeries.coeff n (a * b) =
      ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j a * PowerSeries.coeff (n - j) b := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => PowerSeries.coeff j a * PowerSeries.coeff k b)]

private lemma continuous_powerSeries_mk {X : Type*} [TopologicalSpace X]
    (f : X → ℕ → ZMod 2) (hf : ∀ m : ℕ, Continuous (fun x => f x m)) :
    Continuous (fun x => PowerSeries.mk (f x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  simpa only [PowerSeries.coeff_mk] using (hf d).continuousAt.tendsto

private lemma condModHom_ext {R_cond : LightCondRing} {M N : CondMod R_cond}
    {f g : CondModHom M N}
    (h : ∀ (S : LightProfinite.{0}ᵒᵖ) (x : M.ab.obj.obj S),
      f.toHom.hom.app S x = g.toHom.hom.app S x) : f = g := by
  cases f; cases g
  congr 1
  apply Sheaf.hom_ext
  ext S x
  exact h S x

/-! ### Part 1: Properties of `R0 = (ZMod 2)[[X]]` and `I0 = (X)` -/

private lemma I0_fg : I0.FG := ⟨{PowerSeries.X}, by simp [I0]⟩

private lemma mem_I0_pow_iff (k : ℕ) (f : R0) :
    f ∈ I0 ^ k ↔ ∀ n < k, PowerSeries.coeff n f = 0 := by
  rw [I0, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨g, rfl⟩ n hn
    rw [PowerSeries.coeff_X_pow_mul', if_neg (not_le_of_gt hn)]
  · intro hf
    refine ⟨PowerSeries.mk (fun m => PowerSeries.coeff (m + k) f), ?_⟩
    ext n
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hn : k ≤ n
    · rw [if_pos hn, PowerSeries.coeff_mk, Nat.sub_add_cancel hn]
    · rw [if_neg hn, hf n (lt_of_not_ge hn)]

private lemma isAdic_I0 : IsAdic I0 := by
  rw [isAdic_iff]
  constructor
  · intro k
    have hset : ((I0 ^ k : Ideal R0) : Set R0) =
        ⋂ n ∈ Finset.range k, (PowerSeries.coeff (R := ZMod 2) n) ⁻¹' {0} := by
      ext f
      simp [mem_I0_pow_iff]
    rw [hset]
    exact isOpen_biInter_finset fun n _ =>
      (isOpen_discrete ({0} : Set (ZMod 2))).preimage
        (PowerSeries.WithPiTopology.continuous_coeff _ n)
  · intro s hs
    let s' : Set ((Unit →₀ ℕ) → ZMod 2) := s
    have hs' : s' ∈ 𝓝 (0 : (Unit →₀ ℕ) → ZMod 2) := hs
    rw [nhds_pi, Filter.mem_pi'] at hs'
    rcases hs' with ⟨F, t, ht, hFt⟩
    let k : ℕ := F.sup (fun d => d ()) + 1
    refine ⟨k, fun f hf => hFt ?_⟩
    intro d hd
    have h0 : PowerSeries.coeff (d ()) f = 0 :=
      (mem_I0_pow_iff k f).mp hf (d ())
        (Nat.lt_succ_of_le (Finset.le_sup (f := fun e : Unit →₀ ℕ => e ()) hd))
    have hfd : (f : (Unit →₀ ℕ) → ZMod 2) d = 0 := by
      have hd_eq : d = Finsupp.single () (d ()) := Finsupp.ext fun u => by cases u; simp
      rw [hd_eq]
      exact h0
    rw [hfd]
    exact mem_of_mem_nhds (ht d)

private lemma isAdicComplete_I0 : IsAdicComplete I0 R0 := by
  rw [isAdicComplete_iff]
  constructor
  · rw [isHausdorff_iff]
    intro x hx
    ext n
    have hmem : x ∈ I0 ^ (n + 1) := by
      have h := hx (n + 1)
      simpa [SModEq.zero, smul_eq_mul, Ideal.mul_top] using h
    exact (mem_I0_pow_iff (n + 1) x).mp hmem n (Nat.lt_succ_self n)
  · rw [isPrecomplete_iff]
    intro f hf
    let L : R0 := PowerSeries.mk (fun n => PowerSeries.coeff n (f (n + 1)))
    refine ⟨L, fun k => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_I0_pow_iff]
    intro n hn
    rw [map_sub, PowerSeries.coeff_mk]
    have hstep : f (n + 1) - f k ∈ I0 ^ (n + 1) := by
      have h := hf (Nat.succ_le_of_lt hn)
      simpa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using h
    have h0 := (mem_I0_pow_iff (n + 1) (f (n + 1) - f k)).mp hstep n (Nat.lt_succ_self n)
    rw [map_sub, sub_eq_zero] at h0
    exact sub_eq_zero.mpr h0.symm

private instance : CompactSpace R0 := by
  change CompactSpace ((Unit →₀ ℕ) → ZMod 2)
  infer_instance

private instance : TotallyDisconnectedSpace R0 := by
  change TotallyDisconnectedSpace ((Unit →₀ ℕ) → ZMod 2)
  infer_instance

private instance : SecondCountableTopology R0 := by
  change SecondCountableTopology ((Unit →₀ ℕ) → ZMod 2)
  infer_instance

/-! ### Part 2: Condensed `R0`-modules from topological `R0`-modules -/

private abbrev asCont {S : LightProfinite.{0}ᵒᵖ}
    (r : (condensifyRing R0).obj.obj S) : C(S.unop, R0) := r

private abbrev topAddPresheaf (E : Type) [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] : LightProfinite.{0}ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj S := AddCommGrpCat.of C(S.unop, E)
  map f := AddCommGrpCat.ofHom
    { toFun := fun g => g.comp f.unop.hom.hom
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev topAddSheaf (E : Type) [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] : LightCondAdd where
  obj := topAddPresheaf E
  property := Presheaf.isSheaf_coherent_of_hasPullbacks_of_comp (topAddPresheaf E)
    (CategoryTheory.forget AddCommGrpCat.{0})
    ((TopCat.toLightCondSet (TopCat.of E)).property)

private abbrev topCondMod (E : Type) [AddCommGroup E] [Module R0 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul R0 E] :
    CondMod (condensifyRing R0) where
  ab := topAddSheaf E
  act S :=
    { toFun := fun r =>
        { toFun := fun (g : C(S.unop, E)) =>
            (⟨fun s => (asCont r) s • g s, ((asCont r).continuous.smul g.continuous)⟩ :
              C(S.unop, E))
          map_zero' := ContinuousMap.ext fun s => smul_zero ((asCont r) s)
          map_add' := fun (g h : C(S.unop, E)) =>
            ContinuousMap.ext fun s => smul_add ((asCont r) s) (g s) (h s) }
      map_one' := AddMonoidHom.ext fun (g : C(S.unop, E)) =>
        ContinuousMap.ext fun s => one_smul R0 (g s)
      map_mul' := fun r₁ r₂ => AddMonoidHom.ext fun (g : C(S.unop, E)) =>
        ContinuousMap.ext fun s => mul_smul ((asCont r₁) s) ((asCont r₂) s) (g s)
      map_zero' := AddMonoidHom.ext fun (g : C(S.unop, E)) =>
        ContinuousMap.ext fun s => zero_smul R0 (g s)
      map_add' := fun r₁ r₂ => AddMonoidHom.ext fun (g : C(S.unop, E)) =>
        ContinuousMap.ext fun s => add_smul ((asCont r₁) s) ((asCont r₂) s) (g s) }
  act_nat _ _ _ := rfl

private def topCondModMap {E F : Type} [AddCommGroup E] [Module R0 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul R0 E]
    [AddCommGroup F] [Module R0 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul R0 F] (L : E →L[R0] F) :
    CondModHom (topCondMod E) (topCondMod F) where
  toHom :=
    { hom :=
        { app := fun S => AddCommGrpCat.ofHom
            { toFun := fun (g : C(S.unop, E)) =>
                (⟨fun s => L (g s), L.continuous.comp g.continuous⟩ : C(S.unop, F))
              map_zero' := ContinuousMap.ext fun _ => map_zero L
              map_add' := fun (g h : C(S.unop, E)) =>
                ContinuousMap.ext fun s => map_add L (g s) (h s) }
          naturality := fun _ _ _ => rfl } }
  map_act S r g := ContinuousMap.ext fun s => map_smul L ((asCont r) s) ((g : C(S.unop, E)) s)

/-! ### Part 3: Countability of `C(S, ZMod 2)` and `MeasureSpace S` -/

private lemma countable_continuousMap_zmod2 (S : LightProfinite.{0}) :
    Countable C(S, ZMod 2) := by
  classical
  obtain ⟨B, hB_cnt, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis S
  have : Countable B := hB_cnt.to_subtype
  have h_exists : ∀ φ : C(S, ZMod 2), ∃ F : Finset B,
      (⋃ b ∈ F, (b.1 : Set S)) = φ ⁻¹' {(1 : ZMod 2)} := by
    intro φ
    have hopen : IsOpen (φ ⁻¹' {(1 : ZMod 2)}) :=
      (isOpen_discrete _).preimage φ.continuous
    have hclosed : IsClosed (φ ⁻¹' {(1 : ZMod 2)}) :=
      (isClosed_discrete _).preimage φ.continuous
    have hcomp : IsCompact (φ ⁻¹' {(1 : ZMod 2)}) := hclosed.isCompact
    have hcov : φ ⁻¹' {(1 : ZMod 2)} ⊆
        ⋃ b ∈ {b : B | b.1 ⊆ φ ⁻¹' {(1 : ZMod 2)}}, (b.1 : Set S) := by
      intro x hx
      obtain ⟨U, hUB, hxU, hUsub⟩ := hB_basis.mem_nhds_iff.mp (hopen.mem_nhds hx)
      exact Set.mem_iUnion₂.mpr ⟨⟨U, hUB⟩, hUsub, hxU⟩
    obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := hcomp.elim_finite_subcover_image
      (fun (b : B) _ => hB_basis.isOpen b.2) hcov
    refine ⟨hF_fin.toFinset, Set.Subset.antisymm ?_ ?_⟩
    · intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨b, hb, hxb⟩
      exact hF_sub (hF_fin.mem_toFinset.mp hb) hxb
    · intro x hx
      rcases Set.mem_iUnion₂.mp (hF_cov hx) with ⟨b, hb, hxb⟩
      exact Set.mem_iUnion₂.mpr ⟨b, hF_fin.mem_toFinset.mpr hb, hxb⟩
  choose toFinset htoFinset using h_exists
  refine Function.Injective.countable (f := toFinset) ?_
  intro φ ψ hEq
  have hpre : φ ⁻¹' {(1 : ZMod 2)} = ψ ⁻¹' {(1 : ZMod 2)} := by
    rw [← htoFinset φ, ← htoFinset ψ, hEq]
  ext s
  have h1 : φ s = 1 ↔ ψ s = 1 := by
    have := Set.ext_iff.mp hpre s
    simpa [Set.mem_preimage, Set.mem_singleton_iff] using this
  rcases zmod2_eq_zero_or_one (φ s) with hφ | hφ <;>
    rcases zmod2_eq_zero_or_one (ψ s) with hψ | hψ <;> simp_all

/-- Submodule of `R0`-valued finitely-additive measures on clopens of `S`. -/
private def measureSubmodule (S : LightProfinite.{0}) : Submodule R0 (C(S, ZMod 2) → R0) where
  carrier := { μ | ∀ φ ψ : C(S, ZMod 2), μ (φ + ψ) = μ φ + μ ψ }
  add_mem' {a b} ha hb φ ψ := by
    change a (φ + ψ) + b (φ + ψ) = (a φ + b φ) + (a ψ + b ψ)
    rw [ha, hb]; abel
  zero_mem' _ _ := by simp
  smul_mem' r {a} ha φ ψ := by
    change r * a (φ + ψ) = r * a φ + r * a ψ
    rw [ha, mul_add]

/-- Space of `R0`-valued finitely-additive measures on clopens of `S`,
realized as a closed `R0`-submodule of `C(S, ZMod 2) → R0`. -/
private abbrev MeasureSpace (S : LightProfinite.{0}) : Type := measureSubmodule S

namespace MeasureSpace

variable {S : LightProfinite.{0}}

private lemma map_add (μ : MeasureSpace S) (φ ψ : C(S, ZMod 2)) :
    μ.1 (φ + ψ) = μ.1 φ + μ.1 ψ := μ.2 φ ψ

private lemma map_zero (μ : MeasureSpace S) : μ.1 0 = 0 := by
  have h := μ.2 0 0
  rw [add_zero] at h
  exact (add_left_cancel (a := μ.1 0) (by rw [add_zero]; exact h.symm))

private lemma map_sum (μ : MeasureSpace S) {ι : Type*} (t : Finset ι) (f : ι → C(S, ZMod 2)) :
    μ.1 (∑ i ∈ t, f i) = ∑ i ∈ t, μ.1 (f i) := by
  classical
  induction t using Finset.induction with
  | empty => simp [map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, μ.2, ih, Finset.sum_insert ha]

private lemma isClosed_set (S : LightProfinite.{0}) :
    IsClosed (measureSubmodule S : Set (C(S, ZMod 2) → R0)) := by
  have h : (measureSubmodule S : Set (C(S, ZMod 2) → R0)) =
      ⋂ (φ : C(S, ZMod 2)) (ψ : C(S, ZMod 2)), { μ | μ (φ + ψ) = μ φ + μ ψ } := by
    ext μ; simp [measureSubmodule]
  rw [h]
  refine isClosed_iInter fun φ => isClosed_iInter fun ψ => ?_
  exact isClosed_eq (continuous_apply (φ + ψ)) ((continuous_apply φ).add (continuous_apply ψ))

private instance : CompactSpace (MeasureSpace S) :=
  isCompact_iff_compactSpace.mp (isClosed_set S).isCompact

private instance : T2Space (MeasureSpace S) := inferInstance

private instance : TotallyDisconnectedSpace (MeasureSpace S) := inferInstance

private instance : SecondCountableTopology (MeasureSpace S) := by
  have : Countable C(S, ZMod 2) := countable_continuousMap_zmod2 S
  exact TopologicalSpace.Subtype.secondCountableTopology
    (measureSubmodule S : Set (C(S, ZMod 2) → R0))

private instance : IsTopologicalAddGroup (MeasureSpace S) := inferInstance

private instance : ContinuousSMul R0 (MeasureSpace S) := inferInstance

/-- `MeasureSpace S` as a `LightProfinite` space. -/
private def asLightProfinite (S : LightProfinite.{0}) : LightProfinite.{0} :=
  LightProfinite.of (MeasureSpace S)

/-- Dirac measure at `s : S`. -/
private def diracPt (S : LightProfinite.{0}) (s : S) : MeasureSpace S :=
  ⟨fun φ => if φ s = 1 then (1 : R0) else 0, by
    intro φ ψ
    have h2 : (1 : R0) + 1 = 0 := by
      ext n
      rw [_root_.map_add, _root_.map_zero, PowerSeries.coeff_one]
      split_ifs
      · decide
      · exact add_zero 0
    have h2z : (1 : ZMod 2) + 1 = 0 := rfl
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    change (if φ s + ψ s = 1 then (1 : R0) else 0) =
      (if φ s = 1 then 1 else 0) + (if ψ s = 1 then 1 else 0)
    rcases zmod2_eq_zero_or_one (φ s) with hφ | hφ <;>
      rcases zmod2_eq_zero_or_one (ψ s) with hψ | hψ
    · rw [hφ, hψ, add_zero, if_neg h01, add_zero]
    · rw [hφ, hψ, zero_add, if_pos rfl, if_neg h01, zero_add]
    · rw [hφ, hψ, add_zero, if_pos rfl, if_neg h01, add_zero]
    · rw [hφ, hψ, h2z, if_neg h01, if_pos rfl, h2]⟩

private lemma continuous_diracPt (S : LightProfinite.{0}) : Continuous (diracPt S) := by
  rw [continuous_induced_rng]
  refine continuous_pi fun φ => ?_
  change Continuous (fun s : S => (diracPt S s).1 φ)
  have h_eq : (fun s : S => (diracPt S s).1 φ) =
      (fun z : ZMod 2 => if z = 1 then (1 : R0) else 0) ∘ φ := rfl
  rw [h_eq]
  exact continuous_of_discreteTopology.comp φ.continuous

/-- Pushforward of a measure along a morphism `f : S ⟶ T`. -/
private def pushforward {S T : LightProfinite.{0}} (f : S ⟶ T) :
    MeasureSpace S →L[R0] MeasureSpace T where
  toFun μ := ⟨fun ψ => μ.1 (ψ.comp f.hom.hom), fun ψ₁ ψ₂ => by
    change μ.1 (ψ₁.comp f.hom.hom + ψ₂.comp f.hom.hom) =
      μ.1 (ψ₁.comp f.hom.hom) + μ.1 (ψ₂.comp f.hom.hom)
    exact μ.2 _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    rw [continuous_induced_rng]
    exact continuous_pi fun ψ =>
      (continuous_apply (ψ.comp f.hom.hom)).comp continuous_subtype_val

/-- Density lemma: any `μ : MeasureSpace S` agrees on any finite set `F ⊆ C(S, ZMod 2)`
with a finite `R0`-linear combination of Dirac measures. -/
private lemma exists_dirac_combo_agree (S : LightProfinite.{0}) (μ : MeasureSpace S)
    (F : Finset C(S, ZMod 2)) :
    ∃ (t : Finset S) (c : S → R0),
      ∀ φ ∈ F, (∑ s ∈ t, c s • diracPt S s).1 φ = μ.1 φ := by
  classical
  let evalF : S → (F → ZMod 2) := fun s φ => φ.1 s
  have hevalF : Continuous evalF :=
    continuous_pi fun φ => φ.1.continuous
  let ind : (F → ZMod 2) → C(S, ZMod 2) := fun v =>
    ⟨fun s => if evalF s = v then 1 else 0,
      (continuous_of_discreteTopology (f := fun w : F → ZMod 2 =>
        if w = v then (1 : ZMod 2) else 0)).comp hevalF⟩
  let P : (F → ZMod 2) → Prop := fun v => ∃ s : S, evalF s = v
  let pick : ∀ v : F → ZMod 2, P v → S := fun _ hv => hv.choose
  let hpick : ∀ (v : F → ZMod 2) (hv : P v), evalF (pick v hv) = v := fun _ hv => hv.choose_spec
  let V : Finset (F → ZMod 2) := Finset.univ.filter P
  let t : Finset S := V.attach.image fun v => pick v.1 (Finset.mem_filter.mp v.2).2
  let c : S → R0 := fun s =>
    ∑ v ∈ V.attach.filter (fun v => pick v.1 (Finset.mem_filter.mp v.2).2 = s), μ.1 (ind v.1)
  refine ⟨t, c, fun φ hφ => ?_⟩
  have hsum_val : (∑ s ∈ t, c s • diracPt S s).1 φ =
      ∑ s ∈ t, c s * (diracPt S s).1 φ := by
    have hfun : ∀ (u : Finset S) (d : S → MeasureSpace S),
        (∑ s ∈ u, d s).1 φ = ∑ s ∈ u, (d s).1 φ := by
      intro u d
      induction u using Finset.induction with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg ((d a).1 φ + ·) ih
    exact hfun t (fun s => c s • diracPt S s)
  rw [hsum_val]
  have h_rearrange : ∑ s ∈ t, c s * (diracPt S s).1 φ =
      ∑ v ∈ V.attach, μ.1 (ind v.1) * (diracPt S (pick v.1 (Finset.mem_filter.mp v.2).2)).1 φ := by
    have h1 : ∀ s ∈ t, c s * (diracPt S s).1 φ =
        ∑ v ∈ V.attach.filter (fun v => pick v.1 (Finset.mem_filter.mp v.2).2 = s),
          μ.1 (ind v.1) * (diracPt S (pick v.1 (Finset.mem_filter.mp v.2).2)).1 φ := by
      intro s _
      dsimp only [c]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [(Finset.mem_filter.mp hv).2]
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_fiberwise_of_maps_to
      (fun v hv => Finset.mem_image.mpr ⟨v, hv, rfl⟩) _
  rw [h_rearrange]
  have h_eval_pick : ∀ (v : {x // x ∈ V}),
      (diracPt S (pick v.1 (Finset.mem_filter.mp v.2).2)).1 φ =
        if v.1 ⟨φ, hφ⟩ = 1 then (1 : R0) else 0 := by
    intro v
    have h1 : φ (pick v.1 (Finset.mem_filter.mp v.2).2) = v.1 ⟨φ, hφ⟩ :=
      congrFun (hpick v.1 (Finset.mem_filter.mp v.2).2) ⟨φ, hφ⟩
    change (if φ (pick v.1 (Finset.mem_filter.mp v.2).2) = 1 then (1 : R0) else 0) = _
    rw [h1]
  have h_sum_V : ∑ v ∈ V.attach,
      μ.1 (ind v.1) * (diracPt S (pick v.1 (Finset.mem_filter.mp v.2).2)).1 φ =
      ∑ v : F → ZMod 2, if v ⟨φ, hφ⟩ = 1 then μ.1 (ind v) else 0 := by
    trans (∑ v ∈ V, if v ⟨φ, hφ⟩ = 1 then μ.1 (ind v) else 0)
    · rw [← Finset.sum_attach V (fun v => if v ⟨φ, hφ⟩ = 1 then μ.1 (ind v) else 0)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [h_eval_pick v]
      split_ifs <;> simp
    · refine Finset.sum_subset (fun v _ => Finset.mem_univ v) fun v _ hvV => ?_
      have hnotP : ¬ P v := fun hp => hvV (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp⟩)
      have hind0 : ind v = 0 := by
        ext s
        have hne : evalF s ≠ v := fun heq => hnotP ⟨s, heq⟩
        simp [ind, hne]
      rw [hind0, map_zero]
      split_ifs <;> rfl
  rw [h_sum_V]
  have hφ_decomp : φ = ∑ v : F → ZMod 2, if v ⟨φ, hφ⟩ = 1 then ind v else 0 := by
    ext s
    rw [ContinuousMap.coe_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single (evalF s)]
    · dsimp only [evalF, ind]
      rcases zmod2_eq_zero_or_one (φ s) with h | h <;> simp [h]
    · intro v _ hne
      split_ifs
      · change (if evalF s = v then (1 : ZMod 2) else 0) = 0
        rw [if_neg hne.symm]
      · rfl
    · intro h; exact (h (Finset.mem_univ _)).elim
  conv_rhs => rw [hφ_decomp, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · rfl
  · exact (map_zero μ).symm

/-- Uniqueness from density: any continuous `R0`-linear map `MeasureSpace S → R0`
vanishing on all Dirac measures is identically zero. -/
private lemma eq_zero_of_dirac_eq_zero {S : LightProfinite.{0}}
    (g : MeasureSpace S → R0) (hg_cont : Continuous g)
    (hg_add : ∀ μ ν, g (μ + ν) = g μ + g ν)
    (hg_smul : ∀ (r : R0) μ, g (r • μ) = r * g μ)
    (hg_dirac : ∀ s : S, g (diracPt S s) = 0) :
    ∀ μ : MeasureSpace S, g μ = 0 := by
  have hg_zero : g 0 = 0 := by
    have := hg_add 0 0; rw [add_zero] at this
    exact add_left_cancel (a := g 0) (by rw [add_zero]; exact this.symm)
  have hg_sum : ∀ (t : Finset S) (c : S → R0), g (∑ s ∈ t, c s • diracPt S s) = 0 := by
    classical
    intro t c
    induction t using Finset.induction with
    | empty => simpa using hg_zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, hg_add, hg_smul, hg_dirac, mul_zero, zero_add, ih]
  intro μ
  ext n
  have hopen : IsOpen ((fun ν : MeasureSpace S => PowerSeries.coeff n (g ν)) ⁻¹'
      {PowerSeries.coeff n (g μ)}) :=
    (isOpen_discrete _).preimage
      ((PowerSeries.WithPiTopology.continuous_coeff (ZMod 2) n).comp hg_cont)
  have hmem : μ ∈ (fun ν => PowerSeries.coeff n (g ν)) ⁻¹' {PowerSeries.coeff n (g μ)} := rfl
  have hnhds : (fun ν => PowerSeries.coeff n (g ν)) ⁻¹' {PowerSeries.coeff n (g μ)} ∈ 𝓝 μ :=
    hopen.mem_nhds hmem
  rw [nhds_induced, Filter.mem_comap] at hnhds
  rcases hnhds with ⟨U, hU, hUsub⟩
  rw [nhds_pi, Filter.mem_pi'] at hU
  rcases hU with ⟨F, t, ht, hFt⟩
  obtain ⟨pts, c, hagree⟩ := exists_dirac_combo_agree S μ F
  let ν : MeasureSpace S := ∑ s ∈ pts, c s • diracPt S s
  have hνU : ν.1 ∈ U := hFt fun φ hφ => by
    rw [hagree φ hφ]
    exact mem_of_mem_nhds (ht φ)
  have hgn : PowerSeries.coeff n (g ν) = PowerSeries.coeff n (g μ) := hUsub hνU
  rw [← hgn, hg_sum pts c]

/-! ### Part 4: Explicit extension of continuous maps `S → R0` to `MeasureSpace S →L[R0] R0` -/

private def coeffCont {S : LightProfinite.{0}} (h : C(S, R0)) (m : ℕ) : C(S, ZMod 2) :=
  ⟨fun s => PowerSeries.coeff m (h s),
    (PowerSeries.WithPiTopology.continuous_coeff (ZMod 2) m).comp h.continuous⟩

private def extToR {S : LightProfinite.{0}} (h : C(S, R0)) : MeasureSpace S →L[R0] R0 where
  toFun μ := PowerSeries.mk fun n =>
    ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff (n - m) (μ.1 (coeffCont h m))
  map_add' μ ν := by
    ext n
    simp only [_root_.map_add, PowerSeries.coeff_mk]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact _root_.map_add (PowerSeries.coeff (R := ZMod 2) (n - m)) (μ.1 (coeffCont h m))
      (ν.1 (coeffCont h m))
  map_smul' r μ := by
    ext n
    simp only [RingHom.id_apply, smul_eq_mul, PowerSeries.coeff_mk]
    rw [coeff_mul_range]
    change ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff (n - m) (r * μ.1 (coeffCont h m)) = _
    calc
      ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff (n - m) (r * μ.1 (coeffCont h m))
          = ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - m + 1),
              PowerSeries.coeff j r * PowerSeries.coeff (n - m - j) (μ.1 (coeffCont h m)) := by
            refine Finset.sum_congr rfl fun m _ => coeff_mul_range (n - m) r (μ.1 (coeffCont h m))
      _ = ∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - j + 1),
              PowerSeries.coeff j r * PowerSeries.coeff (n - j - m) (μ.1 (coeffCont h m)) := by
            let f : ℕ × ℕ → ZMod 2 := fun p =>
              PowerSeries.coeff p.1 r * PowerSeries.coeff (n - p.1 - p.2) (μ.1 (coeffCont h p.2))
            have hL : (∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - m + 1),
                PowerSeries.coeff j r * PowerSeries.coeff (n - m - j) (μ.1 (coeffCont h m))) =
                ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
                    (fun p => p.1 + p.2 ≤ n),
                  f p := by
              rw [Finset.sum_filter, Finset.sum_product_right]
              refine Finset.sum_congr rfl fun m hm => ?_
              have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
              rw [← Finset.sum_filter]
              have hfilt : (Finset.range (n + 1)).filter (fun j => j + m ≤ n) =
                  Finset.range (n - m + 1) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
              rw [hfilt]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [f, Nat.sub_sub, add_comm]
            have hR : (∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - j + 1),
                PowerSeries.coeff j r * PowerSeries.coeff (n - j - m) (μ.1 (coeffCont h m))) =
                ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
                    (fun p => p.1 + p.2 ≤ n),
                  f p := by
              rw [Finset.sum_filter, Finset.sum_product]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [← Finset.sum_filter]
              have hfilt : (Finset.range (n + 1)).filter (fun m => j + m ≤ n) =
                  Finset.range (n - j + 1) := by
                ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
              rw [hfilt]
            rw [hL, hR]
      _ = ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j r *
            PowerSeries.coeff (n - j) (PowerSeries.mk fun k =>
              ∑ m ∈ Finset.range (k + 1), PowerSeries.coeff (k - m) (μ.1 (coeffCont h m))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [PowerSeries.coeff_mk, Finset.mul_sum]
  cont := by
    refine continuous_powerSeries_mk (fun (μ : MeasureSpace S) n =>
      ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff (n - m) (μ.1 (coeffCont h m))) fun n => ?_
    refine continuous_finsetSum _ fun m _ => ?_
    exact (PowerSeries.WithPiTopology.continuous_coeff (ZMod 2) (n - m)).comp
      ((continuous_apply (coeffCont h m)).comp continuous_subtype_val)

private lemma extToR_dirac {S : LightProfinite.{0}} (h : C(S, R0)) (s : S) :
    extToR h (diracPt S s) = h s := by
  ext n
  simp only [extToR, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    PowerSeries.coeff_mk]
  rw [Finset.sum_eq_single n]
  · simp only [Nat.sub_self, diracPt, coeffCont, ContinuousMap.coe_mk]
    rcases zmod2_eq_zero_or_one (PowerSeries.coeff n (h s)) with hns | hns <;>
      simp [hns, PowerSeries.coeff_one]
  · intro m hm hmn
    have hlt : m < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hmn
    have hpos : n - m ≠ 0 := by omega
    simp only [diracPt, coeffCont, ContinuousMap.coe_mk]
    split_ifs
    · rw [PowerSeries.coeff_one, if_neg hpos]
    · simp
  · intro hn; exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

private lemma extToR_add {S : LightProfinite.{0}} (h₁ h₂ : C(S, R0)) (μ : MeasureSpace S) :
    extToR (h₁ + h₂) μ = extToR h₁ μ + extToR h₂ μ := by
  ext n
  simp only [extToR, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    _root_.map_add, PowerSeries.coeff_mk]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hc : coeffCont (h₁ + h₂) m = coeffCont h₁ m + coeffCont h₂ m := by
    ext s; exact _root_.map_add (PowerSeries.coeff (R := ZMod 2) m) (h₁ s) (h₂ s)
  rw [hc, μ.2, _root_.map_add]

/-- Extend any `f : C(S, MeasureSpace T)` to a continuous `R0`-linear map
`MeasureSpace S →L[R0] MeasureSpace T`. -/
private def extToMeasure {S T : LightProfinite.{0}} (f : C(S, MeasureSpace T)) :
    MeasureSpace S →L[R0] MeasureSpace T where
  toFun μ :=
    ⟨fun ψ => extToR ⟨fun s => (f s).1 ψ,
        (continuous_apply ψ).comp (continuous_subtype_val.comp f.continuous)⟩ μ,
      fun ψ₁ ψ₂ => by
        let g : C(T, ZMod 2) → C(S, R0) := fun ψ =>
          ⟨fun s => (f s).1 ψ,
            (continuous_apply ψ).comp (continuous_subtype_val.comp f.continuous)⟩
        change extToR (g (ψ₁ + ψ₂)) μ = extToR (g ψ₁) μ + extToR (g ψ₂) μ
        have hsum : g (ψ₁ + ψ₂) = g ψ₁ + g ψ₂ :=
          ContinuousMap.ext fun s => (f s).2 ψ₁ ψ₂
        rw [hsum, extToR_add]⟩
  map_add' μ ν := Subtype.ext (funext fun ψ => _root_.map_add (extToR _) μ ν)
  map_smul' r μ := Subtype.ext (funext fun ψ => _root_.map_smul (extToR _) r μ)
  cont := by
    rw [continuous_induced_rng]
    exact continuous_pi fun ψ => (extToR _).continuous

private lemma extToMeasure_dirac {S T : LightProfinite.{0}} (f : C(S, MeasureSpace T)) (s : S) :
    extToMeasure f (diracPt S s) = f s := by
  apply Subtype.ext
  funext ψ
  exact extToR_dirac
    ⟨fun t => (f t).1 ψ, (continuous_apply ψ).comp (continuous_subtype_val.comp f.continuous)⟩ s

end MeasureSpace

/-! ### Part 5: Solidity of `R0` and `MeasureSpace T` over `ℤ_■` -/

private lemma exists_vanish_tail {U : LightProfinite.{0}} (f : C(OnePoint ℕ × U, ZMod 2))
    (hf : ∀ u : U, f (OnePoint.infty, u) = 0) :
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n → ∀ u : U, f (OnePoint.some n, u) = 0 := by
  have hopen : IsOpen (f ⁻¹' {(0 : ZMod 2)}) := (isOpen_discrete _).preimage f.continuous
  have hsub : ({OnePoint.infty} : Set (OnePoint ℕ)) ×ˢ (Set.univ : Set U) ⊆
      f ⁻¹' {(0 : ZMod 2)} := by
    rintro ⟨x, u⟩ ⟨hx, _⟩
    have hx' : x = OnePoint.infty := Set.mem_singleton_iff.mp hx
    subst hx'
    exact hf u
  obtain ⟨V, W, hV_open, _, hinfV, hW_univ, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hopen hsub
  have hV_nhds : V ∈ 𝓝 (OnePoint.infty : OnePoint ℕ) :=
    hV_open.mem_nhds (hinfV rfl)
  have htend : Filter.Tendsto (fun n : ℕ => (OnePoint.some n : OnePoint ℕ))
      Filter.atTop (𝓝 OnePoint.infty) :=
    (OnePoint.continuous_iff_from_nat (id : OnePoint ℕ → OnePoint ℕ)).mp continuous_id
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend hV_nhds)
  exact ⟨N, fun n hn u => hVW ⟨hN n hn, hW_univ (Set.mem_univ u)⟩⟩

private lemma oneSubShift_R0_bijective (U : LightProfinite.{0}) :
    Function.Bijective (fun f : { g : C(OnePoint ℕ × U, R0) // ∀ u, g (OnePoint.infty, u) = 0 } =>
      (⟨⟨fun p => f.1 p - f.1 (shiftMap.hom.hom p.1, p.2),
          f.1.continuous.sub (f.1.continuous.comp
            (shiftMap.hom.hom.continuous.prodMap continuous_id))⟩,
        fun u => by
          change f.1 (OnePoint.infty, u) - f.1 (OnePoint.infty, u) = 0
          exact sub_self _⟩ :
        { g : C(OnePoint ℕ × U, R0) // ∀ u, g (OnePoint.infty, u) = 0 })) := by
  constructor
  · rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hEq
    apply Subtype.ext
    apply ContinuousMap.ext
    rintro ⟨x, u⟩
    have hstep : ∀ (n : ℕ), f₁ (OnePoint.some n, u) - f₂ (OnePoint.some n, u) =
        f₁ (OnePoint.some (n + 1), u) - f₂ (OnePoint.some (n + 1), u) := by
      intro n
      have := congrArg (fun z => z.1 (OnePoint.some n, u)) hEq
      dsimp [shiftMap] at this
      exact sub_eq_sub_iff_sub_eq_sub.mp this
    have hconst : ∀ (n : ℕ), f₁ (OnePoint.some n, u) - f₂ (OnePoint.some n, u) =
        f₁ (OnePoint.some 0, u) - f₂ (OnePoint.some 0, u) := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih => rw [← hstep k, ih]
    have hcont_u : Continuous (fun y : OnePoint ℕ => f₁ (y, u) - f₂ (y, u)) :=
      (f₁.continuous.sub f₂.continuous).comp (continuous_id.prodMk continuous_const)
    have htend : Filter.Tendsto (fun n : ℕ => f₁ (OnePoint.some n, u) - f₂ (OnePoint.some n, u))
        Filter.atTop (𝓝 (f₁ (OnePoint.infty, u) - f₂ (OnePoint.infty, u))) :=
      (OnePoint.continuous_iff_from_nat _).mp hcont_u
    have htend_const : Filter.Tendsto
        (fun _ : ℕ => f₁ (OnePoint.some 0, u) - f₂ (OnePoint.some 0, u))
        Filter.atTop (𝓝 (0 : R0)) := by
      have h0 : f₁ (OnePoint.infty, u) - f₂ (OnePoint.infty, u) = 0 := by
        rw [hf₁ u, hf₂ u, sub_self]
      rw [h0] at htend
      exact htend.congr hconst
    have h0eq : f₁ (OnePoint.some 0, u) - f₂ (OnePoint.some 0, u) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds htend_const
    cases x with
    | infty => rw [hf₁ u, hf₂ u]
    | coe n => exact sub_eq_zero.mp ((hconst n).trans h0eq)
  · rintro ⟨f, hf⟩
    have htail : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ u : U,
        PowerSeries.coeff m (f (OnePoint.some n, u)) = 0 := fun m =>
      exists_vanish_tail
        ⟨fun p => PowerSeries.coeff m (f p),
          (PowerSeries.WithPiTopology.continuous_coeff (ZMod 2) m).comp f.continuous⟩
        (fun u => by simp [hf u])
    choose N hN using htail
    let gCoeff : ℕ → OnePoint ℕ × U → ZMod 2 := fun m p =>
      match p.1 with
      | OnePoint.infty => 0
      | OnePoint.some n => ∑ j ∈ Finset.Ico n (N m), PowerSeries.coeff m (f (OnePoint.some j, p.2))
    have hgCoeff_cont : ∀ m : ℕ, Continuous (gCoeff m) := by
      classical
      intro m
      rw [continuous_iff_continuousAt]
      rintro ⟨x, u⟩
      cases x with
      | coe n =>
        have hsing : IsOpen ({OnePoint.some n} : Set (OnePoint ℕ)) := by
          have h : ({OnePoint.some n} : Set (OnePoint ℕ)) = ((↑) : ℕ → OnePoint ℕ) '' {n} := by
            ext y; simp
          rw [h]
          exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_discrete {n})
        have hopen_n : IsOpen (({OnePoint.some n} : Set (OnePoint ℕ)) ×ˢ (Set.univ : Set U)) :=
          hsing.prod isOpen_univ
        have hcont_on : Continuous (fun p : OnePoint ℕ × U =>
            ∑ j ∈ Finset.Ico n (N m), PowerSeries.coeff m (f (OnePoint.some j, p.2))) :=
          continuous_finsetSum _ fun j _ =>
            ((PowerSeries.WithPiTopology.continuous_coeff (ZMod 2) m).comp f.continuous).comp
              (continuous_const.prodMk continuous_snd)
        refine hcont_on.continuousAt.congr ?_
        filter_upwards [hopen_n.mem_nhds ⟨rfl, Set.mem_univ u⟩] with p hp
        rcases hp with ⟨hpx, _⟩
        have hpx' : p.1 = OnePoint.some n := Set.mem_singleton_iff.mp hpx
        dsimp only [gCoeff]
        rw [hpx']
      | infty =>
        have hV_open : IsOpen ({y : OnePoint ℕ | ∀ k < N m, y ≠ OnePoint.some k}) := by
          have hfin : ({y : OnePoint ℕ | ∃ k < N m, y = OnePoint.some k}) =
              ((Finset.range (N m)).image (fun k => (OnePoint.some k : OnePoint ℕ)) : Set _) := by
            ext y; simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
              Finset.mem_range]; tauto
          have hcl : IsClosed ({y : OnePoint ℕ | ∃ k < N m, y = OnePoint.some k}) := by
            rw [hfin]; exact (Finset.finite_toSet _).isClosed
          have hcomp : ({y : OnePoint ℕ | ∃ k < N m, y = OnePoint.some k})ᶜ =
              {y : OnePoint ℕ | ∀ k < N m, y ≠ OnePoint.some k} := by
            ext y; simp
          rw [← hcomp]
          exact hcl.isOpen_compl
        have hopen_inf : IsOpen ({y : OnePoint ℕ | ∀ k < N m, y ≠ OnePoint.some k} ×ˢ
            (Set.univ : Set U)) := hV_open.prod isOpen_univ
        refine (continuousAt_const (y := (0 : ZMod 2))).congr ?_
        filter_upwards [hopen_inf.mem_nhds ⟨(fun k _ h => by cases h), Set.mem_univ u⟩] with p hp
        rcases p with ⟨y, v⟩
        cases y with
        | infty => rfl
        | coe n =>
          have hge : N m ≤ n := by
            by_contra hlt
            exact hp.1 n (lt_of_not_ge hlt) rfl
          simp only [gCoeff, Finset.Ico_eq_empty (not_lt.mpr hge), Finset.sum_empty]
    let g : C(OnePoint ℕ × U, R0) :=
      ⟨fun p => PowerSeries.mk (fun m => gCoeff m p),
        continuous_powerSeries_mk (fun p m => gCoeff m p) hgCoeff_cont⟩
    refine ⟨⟨g, fun u => by ext m; simp [g, gCoeff]⟩, ?_⟩
    apply Subtype.ext
    apply ContinuousMap.ext
    rintro ⟨x, u⟩
    ext m
    simp only [map_sub, ContinuousMap.coe_mk, g, PowerSeries.coeff_mk]
    cases x with
    | infty =>
      change (0 : ZMod 2) - 0 = PowerSeries.coeff m (f (OnePoint.infty, u))
      rw [sub_self, hf u, map_zero]
    | coe n =>
      change gCoeff m (OnePoint.some n, u) - gCoeff m (OnePoint.some (n + 1), u) =
        PowerSeries.coeff m (f (OnePoint.some n, u))
      by_cases hlt : n < N m
      · simp only [gCoeff]
        rw [Finset.sum_eq_sum_Ico_succ_bot hlt, add_sub_cancel_right]
      · have hge : N m ≤ n := not_lt.mp hlt
        simp only [gCoeff, Finset.Ico_eq_empty (not_lt.mpr hge),
          Finset.Ico_eq_empty (not_lt.mpr (le_trans hge (Nat.le_succ n))),
          Finset.sum_empty, sub_self, hN m n hge u]

private lemma isSolidAb_measure (T : LightProfinite.{0}) :
    IsSolidAb (topCondMod (MeasureSpace T)).ab := by
  intro U
  let e : NullSeq (topCondMod (MeasureSpace T)).ab U ≃
      { f : C(OnePoint ℕ × U, MeasureSpace T) // ∀ u, f (OnePoint.infty, u) = 0 } :=
    { toFun := fun x => ⟨x.1, fun u => congrFun (congrArg DFunLike.coe x.2) u⟩
      invFun := fun f => ⟨f.1, ContinuousMap.ext fun u => f.2 u⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcomm : ∀ x, e (oneSubShift _ U x) =
      ⟨⟨fun p => (e x).1 p - (e x).1 (shiftMap.hom.hom p.1, p.2),
        (e x).1.continuous.sub ((e x).1.continuous.comp
          (shiftMap.hom.hom.continuous.prodMap continuous_id))⟩,
       fun u => by
         change (e x).1 (OnePoint.infty, u) - (e x).1 (OnePoint.infty, u) = 0
         exact sub_self _⟩ :=
    fun _ => rfl
  let Φ : { f : C(OnePoint ℕ × U, MeasureSpace T) // ∀ u, f (OnePoint.infty, u) = 0 } →
      { f : C(OnePoint ℕ × U, MeasureSpace T) // ∀ u, f (OnePoint.infty, u) = 0 } :=
    fun f => ⟨⟨fun p => f.1 p - f.1 (shiftMap.hom.hom p.1, p.2),
        f.1.continuous.sub (f.1.continuous.comp
          (shiftMap.hom.hom.continuous.prodMap continuous_id))⟩,
      fun u => by
        change f.1 (OnePoint.infty, u) - f.1 (OnePoint.infty, u) = 0
        exact sub_self _⟩
  suffices hΦ : Function.Bijective Φ by
    have heq : oneSubShift (topCondMod (MeasureSpace T)).ab U = e.symm ∘ Φ ∘ e := by
      funext x; apply e.injective; simp [hcomm, Φ]
    rw [heq]
    exact e.symm.bijective.comp (hΦ.comp e.bijective)
  have hR := oneSubShift_R0_bijective U
  constructor
  · intro f₁ f₂ hEq
    apply Subtype.ext
    apply ContinuousMap.ext
    intro p
    apply Subtype.ext
    funext ψ
    let evalψ : { f : C(OnePoint ℕ × U, MeasureSpace T) // ∀ u, f (OnePoint.infty, u) = 0 } →
        { g : C(OnePoint ℕ × U, R0) // ∀ u, g (OnePoint.infty, u) = 0 } := fun f =>
      ⟨⟨fun q => (f.1 q).1 ψ,
          (continuous_apply ψ).comp (continuous_subtype_val.comp f.1.continuous)⟩,
        fun u => by change (f.1 (OnePoint.infty, u)).1 ψ = 0; rw [f.2 u]; rfl⟩
    let Φ_R : { g : C(OnePoint ℕ × U, R0) // ∀ u, g (OnePoint.infty, u) = 0 } →
        { g : C(OnePoint ℕ × U, R0) // ∀ u, g (OnePoint.infty, u) = 0 } := fun g =>
      ⟨⟨fun q => g.1 q - g.1 (shiftMap.hom.hom q.1, q.2),
        g.1.continuous.sub (g.1.continuous.comp
          (shiftMap.hom.hom.continuous.prodMap continuous_id))⟩,
       fun u => by
         change g.1 (OnePoint.infty, u) - g.1 (OnePoint.infty, u) = 0
         exact sub_self _⟩
    have hψEq : Φ_R (evalψ f₁) = Φ_R (evalψ f₂) := by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro q
      exact congrArg (fun z => (z.1 q).1 ψ) hEq
    exact congrArg (fun z => z.1 p) (hR.1 hψEq)
  · intro f
    have hψ : ∀ ψ : C(T, ZMod 2),
        ∃ g : { g : C(OnePoint ℕ × U, R0) // ∀ u, g (OnePoint.infty, u) = 0 },
          (∀ q, g.1 q - g.1 (shiftMap.hom.hom q.1, q.2) = (f.1 q).1 ψ) := by
      intro ψ
      obtain ⟨g, hg⟩ := hR.2
        ⟨⟨fun q => (f.1 q).1 ψ,
            (continuous_apply ψ).comp (continuous_subtype_val.comp f.1.continuous)⟩,
          fun u => by change (f.1 (OnePoint.infty, u)).1 ψ = 0; rw [f.2 u]; rfl⟩
      exact ⟨g, fun q => congrArg (fun z => z.1 q) hg⟩
    choose g hg using hψ
    have hg_add : ∀ (ψ₁ ψ₂ : C(T, ZMod 2)) (q : OnePoint ℕ × U),
        (g (ψ₁ + ψ₂)).1 q = (g ψ₁).1 q + (g ψ₂).1 q := by
      intro ψ₁ ψ₂
      let gsum : { h : C(OnePoint ℕ × U, R0) // ∀ u, h (OnePoint.infty, u) = 0 } :=
        ⟨(g ψ₁).1 + (g ψ₂).1, fun u => by
          change (g ψ₁).1 (OnePoint.infty, u) + (g ψ₂).1 (OnePoint.infty, u) = 0
          rw [(g ψ₁).2 u, (g ψ₂).2 u, add_zero]⟩
      have heq : g (ψ₁ + ψ₂) = gsum := by
        apply hR.1
        apply Subtype.ext
        apply ContinuousMap.ext
        intro q
        change (g (ψ₁ + ψ₂)).1 q - (g (ψ₁ + ψ₂)).1 (shiftMap.hom.hom q.1, q.2) =
          ((g ψ₁).1 q + (g ψ₂).1 q) -
            ((g ψ₁).1 (shiftMap.hom.hom q.1, q.2) + (g ψ₂).1 (shiftMap.hom.hom q.1, q.2))
        rw [hg (ψ₁ + ψ₂) q, (f.1 q).2 ψ₁ ψ₂, ← hg ψ₁ q, ← hg ψ₂ q]
        abel
      intro q
      exact congrArg (fun z => z.1 q) heq
    let G : C(OnePoint ℕ × U, MeasureSpace T) :=
      ⟨fun q => ⟨fun ψ => (g ψ).1 q, fun ψ₁ ψ₂ => hg_add ψ₁ ψ₂ q⟩, by
        rw [continuous_induced_rng]
        exact continuous_pi fun ψ => (g ψ).1.continuous⟩
    refine ⟨⟨G, fun u => Subtype.ext (funext fun ψ => (g ψ).2 u)⟩, ?_⟩
    apply Subtype.ext
    apply ContinuousMap.ext
    intro q
    apply Subtype.ext
    funext ψ
    exact hg ψ q

/-! ### Part 6: Constructing the solid analytic ring `A0 = (R0)_■` -/

private lemma hom_from_measure_eq_comp {S : LightProfinite.{0}} {X : CondMod (condensifyRing R0)}
    (φ : CondModHom (topCondMod (MeasureSpace S)) X)
    (U : LightProfinite.{0}) (h : C(U, MeasureSpace S)) :
    φ.toHom.hom.app ⟨U⟩ h =
      X.ab.obj.map (CompHausLike.ofHom _ h : U ⟶ MeasureSpace.asLightProfinite S).op
        (φ.toHom.hom.app ⟨MeasureSpace.asLightProfinite S⟩ (ContinuousMap.id _)) := by
  let f : U ⟶ MeasureSpace.asLightProfinite S := CompHausLike.ofHom _ h
  have hnat := φ.toHom.hom.naturality f.op
  have happ := congrArg
    (fun (m : (topCondMod (MeasureSpace S)).ab.obj.obj ⟨MeasureSpace.asLightProfinite S⟩ ⟶
        X.ab.obj.obj ⟨U⟩) => m (ContinuousMap.id _)) hnat
  exact happ

private lemma measure_complete_top (E : Type) [AddCommGroup E] [Module R0 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul R0 E]
    (ext_exists : ∀ (S : LightProfinite.{0}) (f : C(S, E)),
      ∃ L : MeasureSpace S →L[R0] E, ∀ s, L (MeasureSpace.diracPt S s) = f s)
    (ext_uniq : ∀ (S : LightProfinite.{0}) (g : MeasureSpace S → E),
      Continuous g → (∀ μ ν, g (μ + ν) = g μ + g ν) →
      (∀ (r : R0) μ, g (r • μ) = r • g μ) →
      (∀ s, g (MeasureSpace.diracPt S s) = 0) → ∀ μ, g μ = 0) :
    IsComplete (fun S => topCondMod (MeasureSpace S))
      (fun S => (⟨MeasureSpace.diracPt S, MeasureSpace.continuous_diracPt S⟩ :
        C(S, MeasureSpace S))) (topCondMod E) := by
  intro S
  constructor
  · intro φ₁ φ₂ hEq
    let MS := MeasureSpace.asLightProfinite S
    let g₁ : C(MS, E) := φ₁.toHom.hom.app ⟨MS⟩ (ContinuousMap.id _)
    let g₂ : C(MS, E) := φ₂.toHom.hom.app ⟨MS⟩ (ContinuousMap.id _)
    have hdiff_add : ∀ μ ν : MeasureSpace S, (g₁ μ - g₂ μ) + (g₁ ν - g₂ ν) =
        g₁ (μ + ν) - g₂ (μ + ν) := by
      intro μ ν
      let MS2 := LightProfinite.of (MeasureSpace S × MeasureSpace S)
      let p₁ : C(MS2, MeasureSpace S) := ContinuousMap.fst
      let p₂ : C(MS2, MeasureSpace S) := ContinuousMap.snd
      have h1 : φ₁.toHom.hom.app ⟨MS2⟩ (p₁ + p₂) =
          φ₁.toHom.hom.app ⟨MS2⟩ p₁ + φ₁.toHom.hom.app ⟨MS2⟩ p₂ :=
        map_add (φ₁.toHom.hom.app ⟨MS2⟩).hom p₁ p₂
      have h2 : φ₂.toHom.hom.app ⟨MS2⟩ (p₁ + p₂) =
          φ₂.toHom.hom.app ⟨MS2⟩ p₁ + φ₂.toHom.hom.app ⟨MS2⟩ p₂ :=
        map_add (φ₂.toHom.hom.app ⟨MS2⟩).hom p₁ p₂
      rw [hom_from_measure_eq_comp φ₁ MS2 (p₁ + p₂),
          hom_from_measure_eq_comp φ₁ MS2 p₁,
          hom_from_measure_eq_comp φ₁ MS2 p₂] at h1
      rw [hom_from_measure_eq_comp φ₂ MS2 (p₁ + p₂),
          hom_from_measure_eq_comp φ₂ MS2 p₁,
          hom_from_measure_eq_comp φ₂ MS2 p₂] at h2
      have h1' := congrFun (congrArg DFunLike.coe h1) (μ, ν)
      have h2' := congrFun (congrArg DFunLike.coe h2) (μ, ν)
      change g₁ (μ + ν) = g₁ μ + g₁ ν at h1'
      change g₂ (μ + ν) = g₂ μ + g₂ ν at h2'
      rw [h1', h2']; abel
    have hdiff_smul : ∀ (r : R0) (μ : MeasureSpace S),
        g₁ (r • μ) - g₂ (r • μ) = r • (g₁ μ - g₂ μ) := by
      intro r μ
      let RMS := LightProfinite.of (R0 × MeasureSpace S)
      let pr : C(RMS, R0) := ContinuousMap.fst
      let pm : C(RMS, MeasureSpace S) := ContinuousMap.snd
      have h1 := φ₁.map_act ⟨RMS⟩ pr pm
      have h2 := φ₂.map_act ⟨RMS⟩ pr pm
      rw [hom_from_measure_eq_comp φ₁ RMS ((topCondMod (MeasureSpace S)).act ⟨RMS⟩ pr pm),
          hom_from_measure_eq_comp φ₁ RMS pm] at h1
      rw [hom_from_measure_eq_comp φ₂ RMS ((topCondMod (MeasureSpace S)).act ⟨RMS⟩ pr pm),
          hom_from_measure_eq_comp φ₂ RMS pm] at h2
      have h1' := congrFun (congrArg DFunLike.coe h1) (r, μ)
      have h2' := congrFun (congrArg DFunLike.coe h2) (r, μ)
      change g₁ (r • μ) = r • g₁ μ at h1'
      change g₂ (r • μ) = r • g₂ μ at h2'
      rw [h1', h2', smul_sub]
    have hdiff_dirac :
        ∀ s : S, g₁ (MeasureSpace.diracPt S s) - g₂ (MeasureSpace.diracPt S s) = 0 := by
      intro s
      let dS : C(S, MeasureSpace S) := ⟨MeasureSpace.diracPt S, MeasureSpace.continuous_diracPt S⟩
      have h1 := hom_from_measure_eq_comp φ₁ S dS
      have h2 := hom_from_measure_eq_comp φ₂ S dS
      have hs := congrFun (congrArg DFunLike.coe (h1.symm.trans (hEq.trans h2))) s
      exact sub_eq_zero.mpr hs
    have hzero : ∀ μ : MeasureSpace S, g₁ μ - g₂ μ = 0 :=
      ext_uniq S (fun μ => g₁ μ - g₂ μ) (g₁.continuous.sub g₂.continuous)
        (fun μ ν => (hdiff_add μ ν).symm) hdiff_smul hdiff_dirac
    apply condModHom_ext
    intro U h
    rw [hom_from_measure_eq_comp φ₁ U.unop h, hom_from_measure_eq_comp φ₂ U.unop h]
    exact ContinuousMap.ext fun u => sub_eq_zero.mp (hzero (h u))
  · intro f
    obtain ⟨L, hL⟩ := ext_exists S f
    refine ⟨topCondModMap L, ContinuousMap.ext fun s => hL s⟩

private def A0 : SolidAnalyticRing (condensifyRing R0) where
  measure S := topCondMod (MeasureSpace S)
  measureMap f := topCondModMap (MeasureSpace.pushforward f)
  measureMap_id S := condModHom_ext fun U h =>
    ContinuousMap.ext fun u => Subtype.ext (funext fun ψ => rfl)
  measureMap_comp f g := condModHom_ext fun U h =>
    ContinuousMap.ext fun u => Subtype.ext (funext fun ψ => rfl)
  measure_empty U := ⟨fun f g => ContinuousMap.ext fun u => Subtype.ext (funext fun ψ => by
    have hψ : ψ = 0 := ContinuousMap.ext fun x => x.elim
    rw [hψ, MeasureSpace.map_zero, MeasureSpace.map_zero])⟩
  measure_coprod S₁ S₂ U := by
    let inclL : C(S₁, ZMod 2) → C(LightProfinite.of (S₁ ⊕ S₂), ZMod 2) := fun φ =>
      ⟨Sum.elim φ 0, continuous_sum_dom.mpr ⟨φ.continuous, continuous_const⟩⟩
    let inclR : C(S₂, ZMod 2) → C(LightProfinite.of (S₁ ⊕ S₂), ZMod 2) := fun φ =>
      ⟨Sum.elim 0 φ, continuous_sum_dom.mpr ⟨continuous_const, φ.continuous⟩⟩
    let splitL : MeasureSpace (LightProfinite.of (S₁ ⊕ S₂)) → MeasureSpace S₁ := fun μ =>
      ⟨fun φ => μ.1 (inclL φ), fun φ₁ φ₂ => by
        change μ.1 (inclL (φ₁ + φ₂)) = μ.1 (inclL φ₁) + μ.1 (inclL φ₂)
        have h : inclL (φ₁ + φ₂) = inclL φ₁ + inclL φ₂ := by
          ext x; cases x <;> simp [inclL]
        rw [h, μ.2]⟩
    let splitR : MeasureSpace (LightProfinite.of (S₁ ⊕ S₂)) → MeasureSpace S₂ := fun μ =>
      ⟨fun φ => μ.1 (inclR φ), fun φ₁ φ₂ => by
        change μ.1 (inclR (φ₁ + φ₂)) = μ.1 (inclR φ₁) + μ.1 (inclR φ₂)
        have h : inclR (φ₁ + φ₂) = inclR φ₁ + inclR φ₂ := by
          ext x; cases x <;> simp [inclR]
        rw [h, μ.2]⟩
    have hcontL : Continuous splitL := by
      rw [continuous_induced_rng]
      exact continuous_pi fun φ => (continuous_apply (inclL φ)).comp continuous_subtype_val
    have hcontR : Continuous splitR := by
      rw [continuous_induced_rng]
      exact continuous_pi fun φ => (continuous_apply (inclR φ)).comp continuous_subtype_val
    constructor
    · rintro ⟨f₁, f₂⟩ ⟨g₁, g₂⟩ hEq
      apply Prod.ext
      · apply ContinuousMap.ext; intro u; apply Subtype.ext; funext φ
        have h := congrArg (fun z : C(U.unop, MeasureSpace (LightProfinite.of (S₁ ⊕ S₂))) =>
          (z u).1 (inclL φ)) hEq
        have h0 : (inclL φ).comp (sumInr S₁ S₂).hom.hom = 0 := ContinuousMap.ext fun _ => rfl
        have h1 : (inclL φ).comp (sumInl S₁ S₂).hom.hom = φ := ContinuousMap.ext fun _ => rfl
        change (f₁ u).1 ((inclL φ).comp (sumInl S₁ S₂).hom.hom) +
            (f₂ u).1 ((inclL φ).comp (sumInr S₁ S₂).hom.hom) =
          (g₁ u).1 ((inclL φ).comp (sumInl S₁ S₂).hom.hom) +
            (g₂ u).1 ((inclL φ).comp (sumInr S₁ S₂).hom.hom) at h
        rw [h1, h0, MeasureSpace.map_zero, MeasureSpace.map_zero, add_zero, add_zero] at h
        exact h
      · apply ContinuousMap.ext; intro u; apply Subtype.ext; funext φ
        have h := congrArg (fun z : C(U.unop, MeasureSpace (LightProfinite.of (S₁ ⊕ S₂))) =>
          (z u).1 (inclR φ)) hEq
        have h0 : (inclR φ).comp (sumInl S₁ S₂).hom.hom = 0 := ContinuousMap.ext fun _ => rfl
        have h1 : (inclR φ).comp (sumInr S₁ S₂).hom.hom = φ := ContinuousMap.ext fun _ => rfl
        change (f₁ u).1 ((inclR φ).comp (sumInl S₁ S₂).hom.hom) +
            (f₂ u).1 ((inclR φ).comp (sumInr S₁ S₂).hom.hom) =
          (g₁ u).1 ((inclR φ).comp (sumInl S₁ S₂).hom.hom) +
            (g₂ u).1 ((inclR φ).comp (sumInr S₁ S₂).hom.hom) at h
        rw [h1, h0, MeasureSpace.map_zero, MeasureSpace.map_zero, zero_add, zero_add] at h
        exact h
    · intro f
      refine ⟨(⟨fun u => splitL (f u), hcontL.comp f.continuous⟩,
               ⟨fun u => splitR (f u), hcontR.comp f.continuous⟩), ?_⟩
      apply ContinuousMap.ext; intro u; apply Subtype.ext; funext ψ
      have hdecomp : ψ = inclL (ψ.comp (sumInl S₁ S₂).hom.hom) +
          inclR (ψ.comp (sumInr S₁ S₂).hom.hom) := by
        ext x
        cases x with
        | inl a => exact (add_zero (ψ (Sum.inl a))).symm
        | inr b => exact (zero_add (ψ (Sum.inr b))).symm
      change (f u).1 (inclL (ψ.comp (sumInl S₁ S₂).hom.hom)) +
          (f u).1 (inclR (ψ.comp (sumInr S₁ S₂).hom.hom)) = (f u).1 ψ
      rw [← (f u).2, ← hdecomp]
  dirac S := ⟨MeasureSpace.diracPt S, MeasureSpace.continuous_diracPt S⟩
  dirac_nat f := ContinuousMap.ext fun s => Subtype.ext (funext fun ψ => rfl)
  ptIso :=
    let toR : MeasureSpace (LightProfinite.of PUnit) →L[R0] R0 :=
      { toFun := fun μ => μ.1 (ContinuousMap.const _ 1)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := (continuous_apply (ContinuousMap.const _ 1)).comp continuous_subtype_val }
    let fromR : R0 →L[R0] MeasureSpace (LightProfinite.of PUnit) :=
      { toFun := fun r => r • MeasureSpace.diracPt (LightProfinite.of PUnit) PUnit.unit
        map_add' := fun r₁ r₂ => add_smul r₁ r₂ _
        map_smul' := fun r₁ r₂ => mul_smul r₁ r₂ _
        cont := continuous_id.smul continuous_const }
    { hom :=
        { toHom :=
            { hom :=
                { app := fun U => AddCommGrpCat.ofHom
                    { toFun := fun (h : C(U.unop, MeasureSpace (LightProfinite.of PUnit))) =>
                        (⟨fun u => toR (h u), toR.continuous.comp h.continuous⟩ : C(U.unop, R0))
                      map_zero' := ContinuousMap.ext fun _ => map_zero toR
                      map_add' := fun (h₁ h₂ : C(U.unop, MeasureSpace (LightProfinite.of PUnit))) =>
                        ContinuousMap.ext fun u => map_add toR (h₁ u) (h₂ u) }
                  naturality := fun _ _ _ => rfl } }
          map_act := fun U r h => ContinuousMap.ext fun u =>
            map_smul toR ((asCont r) u) ((h : C(U.unop, _)) u) }
      inv :=
        { toHom :=
            { hom :=
                { app := fun U => AddCommGrpCat.ofHom
                    { toFun := fun (h : (selfCondMod (condensifyRing R0)).ab.obj.obj U) =>
                        let h' : C(U.unop, R0) := h
                        (⟨fun u => fromR (h' u), fromR.continuous.comp h'.continuous⟩ :
                          C(U.unop, MeasureSpace (LightProfinite.of PUnit)))
                      map_zero' := ContinuousMap.ext fun _ => map_zero fromR
                      map_add' := fun h₁ h₂ => ContinuousMap.ext fun u =>
                        let h₁' : C(U.unop, R0) := h₁
                        let h₂' : C(U.unop, R0) := h₂
                        map_add fromR (h₁' u) (h₂' u) }
                  naturality := fun _ _ _ => rfl } }
          map_act := fun U r h => ContinuousMap.ext fun u =>
            let h' : C(U.unop, R0) := h
            map_smul fromR ((asCont r) u) (h' u) }
      hom_inv_id := condModHom_ext fun U h =>
        ContinuousMap.ext fun u => Subtype.ext (funext fun ψ => by
          let h' : C(U.unop, MeasureSpace (LightProfinite.of PUnit)) := h
          change (h' u).1 (ContinuousMap.const _ 1) *
            (if ψ PUnit.unit = 1 then 1 else 0) = (h' u).1 ψ
          rcases zmod2_eq_zero_or_one (ψ PUnit.unit) with hψ | hψ
          · have h0 : ψ = 0 := ContinuousMap.ext fun ⟨⟩ => hψ
            rw [h0, MeasureSpace.map_zero]; simp
          · have h1 : ψ = ContinuousMap.const _ 1 := ContinuousMap.ext fun ⟨⟩ => hψ
            rw [h1]; simp)
      inv_hom_id := condModHom_ext fun U h =>
        ContinuousMap.ext fun u => by
          let h' : C(U.unop, R0) := h
          change h' u * (if (1 : ZMod 2) = 1 then (1 : R0) else 0) = h' u
          simp }
  ptIso_dirac := ContinuousMap.ext fun ⟨⟩ => by
    change (if (1 : ZMod 2) = 1 then (1 : R0) else 0) = 1
    simp
  measure_complete T := measure_complete_top (MeasureSpace T)
    (fun S f => ⟨MeasureSpace.extToMeasure f, MeasureSpace.extToMeasure_dirac f⟩)
    (fun S g hg_cont hg_add hg_smul hg_dirac μ => by
      apply Subtype.ext; funext ψ
      exact MeasureSpace.eq_zero_of_dirac_eq_zero
        (fun ν => (g ν).1 ψ)
        ((continuous_apply ψ).comp (continuous_subtype_val.comp hg_cont))
        (fun ν₁ ν₂ => congrArg (fun z : MeasureSpace T => z.1 ψ) (hg_add ν₁ ν₂))
        (fun r ν => congrArg (fun z : MeasureSpace T => z.1 ψ) (hg_smul r ν))
        (fun s => by rw [hg_dirac s]; rfl) μ)
  measure_solid_Z := isSolidAb_measure

/-! ### Part 7: Generic sheaf lemmas for `ℕ →₀ C(S, E)` and projective limits -/

private def isLimit_of_equiv_sections {J : Type} {K : Discrete J ⥤ LightProfinite.{0}ᵒᵖ}
    {c : Cone K} {F : LightProfinite.{0}ᵒᵖ ⥤ Type 0}
    (e : F.obj c.pt ≃ ∀ j : J, F.obj (K.obj ⟨j⟩))
    (he : ∀ (x : F.obj c.pt) (j : J), e x j = F.map (c.π.app ⟨j⟩) x) :
    IsLimit (F.mapCone c) :=
  { lift := fun s => ↾fun y => e.symm (fun j => s.π.app ⟨j⟩ y)
    fac := fun s ⟨j⟩ => by
      ext y
      change F.map (c.π.app ⟨j⟩) (e.symm (fun i => s.π.app ⟨i⟩ y)) = s.π.app ⟨j⟩ y
      rw [← he, e.apply_symm_apply]
    uniq := fun s m hm => by
      ext y
      apply e.injective
      funext j
      rw [he]
      have hj := congrArg (fun (g : s.pt ⟶ F.obj (K.obj ⟨j⟩)) => g y) (hm ⟨j⟩)
      change (F.map (c.π.app ⟨j⟩)) (m y) = e (e.symm (fun i => s.π.app ⟨i⟩ y)) j
      rw [e.apply_symm_apply]
      exact hj }

private abbrev finsuppPresheaf (E : Type) [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] : LightProfinite.{0}ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj S := AddCommGrpCat.of (ℕ →₀ C(S.unop, E))
  map f := AddCommGrpCat.ofHom
    (Finsupp.mapRange.addMonoidHom
      { toFun := fun g : C(_, E) => g.comp f.unop.hom.hom
        map_zero' := rfl
        map_add' := fun _ _ => rfl })
  map_id _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ =>
    Finsupp.ext fun _ => ContinuousMap.ext fun _ => rfl)
  map_comp _ _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ =>
    Finsupp.ext fun _ => ContinuousMap.ext fun _ => rfl)

private lemma finsuppPresheaf_isSheaf (E : Type) [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] :
    Presheaf.IsSheaf (coherentTopology LightProfinite.{0}) (finsuppPresheaf E) := by
  let F := finsuppPresheaf E
  let G := (TopCat.toLightCondSet (TopCat.of E)).obj
  have hG_sheaf : Presheaf.IsSheaf (coherentTopology LightProfinite.{0}) G :=
    (TopCat.toLightCondSet (TopCat.of E)).property
  have hG_prod : PreservesFiniteProducts G :=
    (Presheaf.isSheaf_iff_preservesFiniteProducts_and_equalizerCondition G).mp hG_sheaf |>.1
  have hG_eq : regularTopology.EqualizerCondition G :=
    (Presheaf.isSheaf_iff_preservesFiniteProducts_and_equalizerCondition G).mp hG_sheaf |>.2
  have hF_prod : PreservesFiniteProducts (F ⋙ CategoryTheory.forget AddCommGrpCat.{0}) := by
    refine ⟨fun n => ⟨fun {K} => ⟨fun {c} hc => ?_⟩⟩⟩
    have hcG : IsLimit (G.mapCone c) := isLimitOfPreserves G hc
    have eG_bij : Function.Bijective (fun (x : C(c.pt.unop, E)) (j : Fin n) =>
        G.map (c.π.app ⟨j⟩) x) := by
      constructor
      · intro x₁ x₂ h
        let s : Cone (K ⋙ G) :=
          { pt := PUnit
            π := { app := fun ⟨j⟩ => ↾fun _ => G.map (c.π.app ⟨j⟩) x₁
                   naturality := fun ⟨i⟩ ⟨j⟩ hij => by
                     cases Discrete.eq_of_hom hij; ext _; simp } }
        have hm₁ : ∀ j, (↾fun _ : PUnit => x₁) ≫ (G.mapCone c).π.app j = s.π.app j :=
          fun ⟨j⟩ => rfl
        have hm₂ : ∀ j, (↾fun _ : PUnit => x₂) ≫ (G.mapCone c).π.app j = s.π.app j := by
          intro ⟨j⟩; ext _; exact (congrFun h j).symm
        exact congrArg (fun (g : PUnit ⟶ G.obj c.pt) => g PUnit.unit)
          ((hcG.uniq s _ hm₁).trans (hcG.uniq s _ hm₂).symm)
      · intro f
        let s : Cone (K ⋙ G) :=
          { pt := PUnit
            π := { app := fun ⟨j⟩ => ↾fun _ => f j
                   naturality := fun ⟨i⟩ ⟨j⟩ hij => by
                     cases Discrete.eq_of_hom hij; ext _; simp } }
        refine ⟨hcG.lift s PUnit.unit, funext fun j => ?_⟩
        exact congrArg (fun (g : PUnit ⟶ G.obj (K.obj ⟨j⟩)) => g PUnit.unit) (hcG.fac s ⟨j⟩)
    let eG : C(c.pt.unop, E) ≃ ∀ j : Fin n, C((K.obj ⟨j⟩).unop, E) := Equiv.ofBijective _ eG_bij
    have heG0 : eG (0 : C(c.pt.unop, E)) = fun j => (0 : C((K.obj ⟨j⟩).unop, E)) := by
      funext j; rfl
    have heG_symm0 : eG.symm (fun j => (0 : C((K.obj ⟨j⟩).unop, E))) = (0 : C(c.pt.unop, E)) := by
      apply eG.injective; rw [eG.apply_symm_apply, heG0]
    let eF : (ℕ →₀ C(c.pt.unop, E)) ≃ ∀ j : Fin n, (ℕ →₀ C((K.obj ⟨j⟩).unop, E)) :=
      { toFun := fun x j => (F ⋙ CategoryTheory.forget AddCommGrpCat.{0}).map (c.π.app ⟨j⟩) x
        invFun := fun y =>
          Finsupp.ofSupportFinite (fun m => eG.symm (fun j => y j m)) (by
            have hsub : Function.support (fun m => eG.symm (fun j => y j m)) ⊆
                ⋃ j : Fin n, (y j).support := by
              intro m hm
              rw [Function.mem_support] at hm
              by_contra hall
              apply hm
              have h0 : (fun j => y j m) = fun j => (0 : C((K.obj ⟨j⟩).unop, E)) := by
                funext j
                by_contra hne
                exact hall (Set.mem_iUnion.mpr ⟨j, Finsupp.mem_support_iff.mpr hne⟩)
              rw [h0, heG_symm0]
            exact (Set.finite_iUnion fun j => (y j).support.finite_toSet).subset hsub)
        left_inv := fun x => by
          apply Finsupp.ext; intro m; apply eG.injective; funext j
          change eG (eG.symm (fun i => eG (x m) i)) j = eG (x m) j
          rw [eG.apply_symm_apply]
        right_inv := fun y => by
          funext j; apply Finsupp.ext; intro m
          change eG (eG.symm (fun i => y i m)) j = y j m
          rw [eG.apply_symm_apply] }
    exact ⟨isLimit_of_equiv_sections eF (fun _ _ => rfl)⟩
  have hF_eq :
      regularTopology.EqualizerCondition (F ⋙ CategoryTheory.forget AddCommGrpCat.{0}) := by
    apply regularTopology.EqualizerCondition.mk'
    intro X B π _ c hc
    have hbijG := hG_eq.bijective_mapToEqualizer_pullback' c hc
    constructor
    · intro x₁ x₂ hEq
      let x₁' : ℕ →₀ C(B, E) := x₁
      let x₂' : ℕ →₀ C(B, E) := x₂
      change x₁' = x₂'
      apply Finsupp.ext; intro m
      have hEq_n : regularTopology.mapToEqualizer G π c.fst c.snd c.condition (x₁' m) =
          regularTopology.mapToEqualizer G π c.fst c.snd c.condition (x₂' m) := by
        apply Subtype.ext
        exact congrArg (fun (z : { t : ℕ →₀ C(X, E) | _ }) => z.1 m) hEq
      exact hbijG.1 hEq_n
    · rintro ⟨a, ha⟩
      let a' : ℕ →₀ C(X, E) := a
      have hex : ∀ m : ℕ, ∃ b : C(B, E), G.map π.op b = a' m := by
        intro m
        have han : G.map c.fst.op (a' m) = G.map c.snd.op (a' m) :=
          congrArg (fun (z : ℕ →₀ C(c.pt, E)) => z m) ha
        obtain ⟨b, hb⟩ := hbijG.2 ⟨a' m, han⟩
        exact ⟨b, congrArg Subtype.val hb⟩
      choose b hb using hex
      have hsupp : Function.support b ⊆ (a'.support : Set ℕ) := by
        intro m hm
        rw [Function.mem_support] at hm
        rw [Finset.mem_coe, Finsupp.mem_support_iff]
        intro ha0
        apply hm
        apply hbijG.1
        apply Subtype.ext
        change G.map π.op (b m) = G.map π.op (0 : C(B, E))
        rw [hb m, ha0]
        rfl
      refine ⟨Finsupp.ofSupportFinite b (a'.support.finite_toSet.subset hsupp), ?_⟩
      apply Subtype.ext
      apply Finsupp.ext; intro m
      exact hb m
  exact (LightCondensed.ofSheafForgetLightProfinite F hF_eq).property

private abbrev finsuppSheaf (E : Type) [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] : LightCondAdd where
  obj := finsuppPresheaf E
  property := finsuppPresheaf_isSheaf E

private abbrev finsuppCondMod (E : Type) [AddCommGroup E] [Module R0 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul R0 E] :
    CondMod (condensifyRing R0) where
  ab := finsuppSheaf E
  act S :=
    { toFun := fun r =>
        Finsupp.mapRange.addMonoidHom
          { toFun := fun g : C(S.unop, E) =>
              ⟨fun s => (asCont r) s • g s, (asCont r).continuous.smul g.continuous⟩
            map_zero' := ContinuousMap.ext fun s => smul_zero ((asCont r) s)
            map_add' := fun g₁ g₂ =>
              ContinuousMap.ext fun s => smul_add ((asCont r) s) (g₁ s) (g₂ s) }
      map_one' := AddMonoidHom.ext fun x => Finsupp.ext fun n =>
        ContinuousMap.ext fun s => one_smul R0 (x n s)
      map_mul' := fun r₁ r₂ => AddMonoidHom.ext fun x => Finsupp.ext fun n =>
        ContinuousMap.ext fun s => mul_smul ((asCont r₁) s) ((asCont r₂) s) (x n s)
      map_zero' := AddMonoidHom.ext fun x => Finsupp.ext fun n =>
        ContinuousMap.ext fun s => zero_smul R0 (x n s)
      map_add' := fun r₁ r₂ => AddMonoidHom.ext fun x => Finsupp.ext fun n =>
        ContinuousMap.ext fun s => add_smul ((asCont r₁) s) ((asCont r₂) s) (x n s) }
  act_nat _ _ _ := Finsupp.ext fun _ => ContinuousMap.ext fun _ => rfl

/-! ### Part 8: `M0 = ⨁_ℕ R0`, quotients `Q0 k`, completion `Mhat0`, and `A0.IsComplete M0` -/

private abbrev M0 : CondMod (condensifyRing R0) := finsuppCondMod R0

/-- Finite truncation `R0 → (Fin k → ZMod 2)` as a discrete `R0`-module. -/
private abbrev TruncMod (k : ℕ) : Type := Fin k → ZMod 2

private instance (k : ℕ) : Module R0 (TruncMod k) where
  smul r v i := ∑ j : Fin (i.1 + 1),
    PowerSeries.coeff (i.1 - j.1) r * v ⟨j.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp j.2) i.2⟩
  one_smul v := by
    funext i
    change ∑ j : Fin (i.1 + 1),
      PowerSeries.coeff (i.1 - j.1) (1 : R0) *
        v ⟨j.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp j.2) i.2⟩ =
      v i
    rw [Finset.sum_eq_single ⟨i.1, Nat.lt_succ_self i.1⟩]
    · simp [PowerSeries.coeff_one]
    · intro j _ hji
      have hpos : i.1 - j.1 ≠ 0 := by
        have hlt : j.1 < i.1 := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) (fun h => hji (Fin.ext h))
        omega
      simp [PowerSeries.coeff_one, hpos]
    · intro h; exact (h (Finset.mem_univ _)).elim
  mul_smul r₁ r₂ v := by
    funext i
    let m : ℕ := i.1
    let w : ℕ → ZMod 2 := fun j => if h : j < k then v ⟨j, h⟩ else 0
    have hsmul_eq : ∀ (r : R0) (u : TruncMod k) (t : Fin k),
        (∑ j : Fin (t.1 + 1), PowerSeries.coeff (t.1 - j.1) r *
          u ⟨j.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp j.2) t.2⟩) =
        ∑ j ∈ Finset.range (t.1 + 1), PowerSeries.coeff (t.1 - j) r *
          (if h : j < k then u ⟨j, h⟩ else 0) := by
      intro r u t
      rw [← Fin.sum_univ_eq_sum_range (fun j => PowerSeries.coeff (t.1 - j) r *
        (if h : j < k then u ⟨j, h⟩ else 0))]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hjk : j.1 < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp j.2) t.2
      simp [hjk]
    change (∑ j : Fin (m + 1), PowerSeries.coeff (m - j.1) (r₁ * r₂) *
        v ⟨j.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp j.2) i.2⟩) =
      ∑ a : Fin (m + 1), PowerSeries.coeff (m - a.1) r₁ *
        ∑ j : Fin (a.1 + 1), PowerSeries.coeff (a.1 - j.1) r₂ *
          v ⟨j.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp j.2)
            (lt_of_le_of_lt (Nat.lt_succ_iff.mp a.2) i.2)⟩
    have hL0 : (∑ j : Fin (m + 1), PowerSeries.coeff (m - j.1) (r₁ * r₂) *
        v ⟨j.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp j.2) i.2⟩) =
        ∑ j ∈ Finset.range (m + 1), PowerSeries.coeff (m - j) (r₁ * r₂) * w j :=
      hsmul_eq (r₁ * r₂) v i
    have hR0 : (∑ a : Fin (m + 1), PowerSeries.coeff (m - a.1) r₁ *
        ∑ j : Fin (a.1 + 1), PowerSeries.coeff (a.1 - j.1) r₂ *
          v ⟨j.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp j.2)
            (lt_of_le_of_lt (Nat.lt_succ_iff.mp a.2) i.2)⟩) =
        ∑ a ∈ Finset.range (m + 1), PowerSeries.coeff (m - a) r₁ *
          ∑ j ∈ Finset.range (a + 1), PowerSeries.coeff (a - j) r₂ * w j := by
      rw [← Fin.sum_univ_eq_sum_range (fun a => PowerSeries.coeff (m - a) r₁ *
        ∑ j ∈ Finset.range (a + 1), PowerSeries.coeff (a - j) r₂ * w j)]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      exact hsmul_eq r₂ v ⟨a.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp a.2) i.2⟩
    rw [hL0, hR0]
    have hL : (∑ j ∈ Finset.range (m + 1), PowerSeries.coeff (m - j) (r₁ * r₂) * w j) =
        ∑ p ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p => p.1 + p.2 ≤ m),
          PowerSeries.coeff p.1 r₁ * PowerSeries.coeff (m - p.1 - p.2) r₂ * w p.2 := by
      rw [Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [coeff_mul_range, Finset.sum_mul, ← Finset.sum_filter]
      have hfilt : (Finset.range (m + 1)).filter (fun a => a + j ≤ m) =
          Finset.range (m - j + 1) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [Nat.sub_sub, add_comm]
    have hR : (∑ a ∈ Finset.range (m + 1),
        PowerSeries.coeff (m - a) r₁ *
          ∑ j ∈ Finset.range (a + 1), PowerSeries.coeff (a - j) r₂ * w j) =
        ∑ p ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p => p.1 + p.2 ≤ m),
          PowerSeries.coeff p.1 r₁ * PowerSeries.coeff (m - p.1 - p.2) r₂ * w p.2 := by
      rw [Finset.sum_filter, Finset.sum_product]
      rw [← Finset.sum_range_reflect (fun a => PowerSeries.coeff (m - a) r₁ *
        ∑ j ∈ Finset.range (a + 1), PowerSeries.coeff (a - j) r₂ * w j) (m + 1)]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha_le : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hm1 : m + 1 - 1 - a = m - a := by omega
      have hm2 : m - (m - a) = a := by omega
      rw [hm1, hm2, Finset.mul_sum, ← Finset.sum_filter]
      have hfilt : (Finset.range (m + 1)).filter (fun j => a + j ≤ m) =
          Finset.range (m - a + 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun j _ => by ring
    exact hL.trans hR.symm
  smul_zero r := by
    funext i
    change ∑ j : Fin (i.1 + 1), PowerSeries.coeff (i.1 - j.1) r * (0 : ZMod 2) = 0
    simp
  smul_add r v₁ v₂ := by
    funext i
    change ∑ j : Fin (i.1 + 1), PowerSeries.coeff (i.1 - j.1) r *
        (v₁ ⟨j.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp j.2) i.2⟩ +
          v₂ ⟨j.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp j.2) i.2⟩) = _
    simp only [mul_add, Finset.sum_add_distrib]
    rfl
  add_smul r₁ r₂ v := by
    funext i
    change ∑ j : Fin (i.1 + 1), PowerSeries.coeff (i.1 - j.1) (r₁ + r₂) *
        v ⟨j.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp j.2) i.2⟩ = _
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    rfl
  zero_smul v := by
    funext i
    change ∑ j : Fin (i.1 + 1), PowerSeries.coeff (i.1 - j.1) (0 : R0) *
        v ⟨j.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp j.2) i.2⟩ = 0
    simp

private instance (k : ℕ) : ContinuousSMul R0 (TruncMod k) where
  continuous_smul := by
    refine continuous_pi fun i => ?_
    refine continuous_finsetSum _ fun j _ => ?_
    have hc1 : Continuous (fun p : R0 × TruncMod k => PowerSeries.coeff (i.1 - j.1) p.1) :=
      (PowerSeries.WithPiTopology.continuous_coeff (ZMod 2) (i.1 - j.1)).comp continuous_fst
    have hc2 : Continuous (fun p : R0 × TruncMod k =>
        p.2 ⟨j.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp j.2) i.2⟩) :=
      (continuous_apply _).comp continuous_snd
    exact hc1.mul hc2

private def truncMap (k : ℕ) : R0 →L[R0] TruncMod k where
  toFun r i := PowerSeries.coeff i.1 r
  map_add' r₁ r₂ := by funext i; exact map_add (PowerSeries.coeff i.1) r₁ r₂
  map_smul' r₁ r₂ := by
    funext i
    change PowerSeries.coeff i.1 (r₁ * r₂) =
      ∑ j : Fin (i.1 + 1), PowerSeries.coeff (i.1 - j.1) r₁ * PowerSeries.coeff j.1 r₂
    rw [coeff_mul_range, Fin.sum_univ_eq_sum_range
      (fun j => PowerSeries.coeff (i.1 - j) r₁ * PowerSeries.coeff j r₂)]
    rw [← Finset.sum_range_reflect
      (fun j => PowerSeries.coeff j r₁ * PowerSeries.coeff (i.1 - j) r₂) (i.1 + 1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : i.1 + 1 - 1 - j = i.1 - j := by omega
    have h2 : i.1 - (i.1 - j) = j := by omega
    rw [h1, h2]
  cont := continuous_pi fun i => PowerSeries.WithPiTopology.continuous_coeff (ZMod 2) i.1

private def secMap (k : ℕ) (v : TruncMod k) : R0 :=
  ∑ i : Fin k, PowerSeries.monomial i.1 (v i)

private lemma continuous_secMap (k : ℕ) : Continuous (secMap k) :=
  continuous_of_discreteTopology

private lemma truncMap_secMap (k : ℕ) (v : TruncMod k) : truncMap k (secMap k v) = v := by
  funext i
  change PowerSeries.coeff i.1 (∑ j : Fin k, PowerSeries.monomial j.1 (v j)) = v i
  rw [map_sum, Finset.sum_eq_single i]
  · exact PowerSeries.coeff_monomial_same i.1 (v i)
  · intro j _ hji
    rw [PowerSeries.coeff_monomial, if_neg (fun h => hji (Fin.ext h.symm))]
  · intro h; exact (h (Finset.mem_univ i)).elim

private def shiftDiv (k : ℕ) (r : R0) : R0 :=
  PowerSeries.mk fun m => PowerSeries.coeff (m + k) r

private lemma continuous_shiftDiv (k : ℕ) : Continuous (shiftDiv k) :=
  continuous_powerSeries_mk (fun r m => PowerSeries.coeff (m + k) r) fun m =>
    PowerSeries.WithPiTopology.continuous_coeff (ZMod 2) (m + k)

private lemma sub_secMap_truncMap (k : ℕ) (r : R0) :
    r - secMap k (truncMap k r) = PowerSeries.X ^ k * shiftDiv k r := by
  ext n
  rw [map_sub, PowerSeries.coeff_X_pow_mul']
  by_cases hn : k ≤ n
  · rw [if_pos hn, shiftDiv, PowerSeries.coeff_mk, Nat.sub_add_cancel hn]
    have h0 : PowerSeries.coeff n (secMap k (truncMap k r)) = 0 := by
      simp only [secMap, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [PowerSeries.coeff_monomial, if_neg (by omega)]
    rw [h0, sub_zero]
  · rw [if_neg hn]
    have hlt : n < k := lt_of_not_ge hn
    have h1 : PowerSeries.coeff n (secMap k (truncMap k r)) = PowerSeries.coeff n r := by
      have := congrFun (truncMap_secMap k (truncMap k r)) ⟨n, hlt⟩
      exact this
    rw [h1, sub_self]

private abbrev Q0 (k : ℕ) : CondMod (condensifyRing R0) :=
  finsuppCondMod (TruncMod k)

private def q0 (k : ℕ) : CondModHom M0 (Q0 k) where
  toHom :=
    { hom :=
        { app := fun S => AddCommGrpCat.ofHom
            (Finsupp.mapRange.addMonoidHom
              { toFun := fun g : C(S.unop, R0) =>
                  ⟨fun s => truncMap k (g s), (truncMap k).continuous.comp g.continuous⟩
                map_zero' := ContinuousMap.ext fun _ => map_zero (truncMap k)
                map_add' := fun g₁ g₂ => ContinuousMap.ext fun s =>
                  map_add (truncMap k) (g₁ s) (g₂ s) })
          naturality := fun _ _ _ => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ =>
            Finsupp.ext fun _ => ContinuousMap.ext fun _ => rfl) } }
  map_act _ r x := Finsupp.ext fun n => ContinuousMap.ext fun s =>
    map_smul (truncMap k) ((asCont r) s) (x n s)

private def truncProj (k : ℕ) : TruncMod (k + 1) →L[R0] TruncMod k where
  toFun v i := v i.castSucc
  map_add' _ _ := rfl
  map_smul' r v := by
    funext i
    rfl
  cont := continuous_of_discreteTopology

private def π0 (k : ℕ) : CondModHom (Q0 (k + 1)) (Q0 k) where
  toHom :=
    { hom :=
        { app := fun S => AddCommGrpCat.ofHom
            (Finsupp.mapRange.addMonoidHom
              { toFun := fun g : C(S.unop, TruncMod (k + 1)) =>
                  ⟨fun s => truncProj k (g s), (truncProj k).continuous.comp g.continuous⟩
                map_zero' := rfl
                map_add' := fun _ _ => rfl })
          naturality := fun _ _ _ => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ =>
            Finsupp.ext fun _ => ContinuousMap.ext fun _ => rfl) } }
  map_act _ r x := Finsupp.ext fun n => ContinuousMap.ext fun s =>
    map_smul (truncProj k) ((asCont r) s) (x n s)

private lemma isAdicQuotient_Q0 (k : ℕ) : IsAdicQuotient I0 k M0 (Q0 k) (q0 k) := by
  constructor
  · intro S a ha x
    apply Finsupp.ext; intro n; apply ContinuousMap.ext; intro s; funext i
    change PowerSeries.coeff i.1 (a * x n s) = 0
    rw [coeff_mul_range]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjlt : j < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) i.2
    rw [(mem_I0_pow_iff k a).mp ha j hjlt, zero_mul]
  · intro Z f hf
    let liftK : ∀ (S : LightProfinite.{0}ᵒᵖ),
        (Q0 k).ab.obj.obj S → M0.ab.obj.obj S := fun S h =>
      h.mapRange
        (fun g : C(S.unop, TruncMod k) =>
          ⟨fun s => secMap k (g s), (continuous_secMap k).comp g.continuous⟩)
        (ContinuousMap.ext fun _ => by simp [secMap])
    have hq_lift : ∀ (S : LightProfinite.{0}ᵒᵖ) (h : (Q0 k).ab.obj.obj S),
        (q0 k).toHom.hom.app S (liftK S h) = h := by
      intro S h
      exact Finsupp.ext fun n => ContinuousMap.ext fun s => truncMap_secMap k (h n s)
    have hsub_kill : ∀ (S : LightProfinite.{0}ᵒᵖ) (x : M0.ab.obj.obj S),
        f.toHom.hom.app S (x - liftK S ((q0 k).toHom.hom.app S x)) = 0 := by
      intro S x
      let sh : M0.ab.obj.obj S :=
        x.mapRange
          (fun g : C(S.unop, R0) =>
            ⟨fun s => shiftDiv k (g s), (continuous_shiftDiv k).comp g.continuous⟩)
          (ContinuousMap.ext fun _ => by ext m; simp [shiftDiv])
      have hfactor : x - liftK S ((q0 k).toHom.hom.app S x) =
          M0.act S (constSection R0 S (PowerSeries.X ^ k)) sh :=
        Finsupp.ext fun n => ContinuousMap.ext fun s => sub_secMap_truncMap k (x n s)
      rw [hfactor]
      have hXk : (PowerSeries.X ^ k : R0) ∈ I0 ^ k := by
        rw [mem_I0_pow_iff]
        intro m hm
        rw [PowerSeries.coeff_X_pow, if_neg (ne_of_lt hm)]
      exact hf S (PowerSeries.X ^ k) hXk sh
    have hlift_eq : ∀ (S : LightProfinite.{0}ᵒᵖ) (x : M0.ab.obj.obj S),
        f.toHom.hom.app S (liftK S ((q0 k).toHom.hom.app S x)) = f.toHom.hom.app S x := by
      intro S x
      have := hsub_kill S x
      rw [map_sub] at this
      exact (sub_eq_zero.mp this).symm
    let gHom : CondModHom (Q0 k) Z :=
      { toHom :=
          { hom :=
              { app := fun S => AddCommGrpCat.ofHom
                  { toFun := fun h => f.toHom.hom.app S (liftK S h)
                    map_zero' := by
                      have h0 : liftK S 0 = 0 := Finsupp.ext fun _ => ContinuousMap.ext fun _ => by
                        simp [liftK, secMap]
                      rw [h0, map_zero]
                    map_add' := fun h₁ h₂ => by
                      have hadd : liftK S (h₁ + h₂) = liftK S h₁ + liftK S h₂ :=
                        Finsupp.ext fun n => ContinuousMap.ext fun s => by
                          simp [liftK, secMap, Finset.sum_add_distrib, map_add]
                      rw [hadd, map_add] }
                naturality := fun S T u => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun h => by
                  have hlu : liftK T ((Q0 k).ab.obj.map u h) = M0.ab.obj.map u (liftK S h) :=
                    Finsupp.ext fun _ => ContinuousMap.ext fun _ => rfl
                  have hnat : f.toHom.hom.app T (M0.ab.obj.map u (liftK S h)) =
                      Z.ab.obj.map u (f.toHom.hom.app S (liftK S h)) :=
                    congrArg (fun (m : M0.ab.obj.obj S ⟶ Z.ab.obj.obj T) => m (liftK S h))
                      (f.toHom.hom.naturality u)
                  change f.toHom.hom.app T (liftK T ((Q0 k).ab.obj.map u h)) =
                    Z.ab.obj.map u (f.toHom.hom.app S (liftK S h))
                  rw [hlu]
                  exact hnat) } }
        map_act := fun S r h => by
          have hlift_act : (q0 k).toHom.hom.app S (M0.act S r (liftK S h)) =
              (Q0 k).act S r h := by
            rw [(q0 k).map_act S r (liftK S h), hq_lift S h]
          change f.toHom.hom.app S (liftK S ((Q0 k).act S r h)) =
            Z.act S r (f.toHom.hom.app S (liftK S h))
          rw [← hlift_act, hlift_eq S (M0.act S r (liftK S h)), f.map_act S r (liftK S h)] }
    refine ⟨gHom, condModHom_ext fun S x => hlift_eq S x, fun g' hg' => ?_⟩
    apply condModHom_ext
    intro S h
    have hcomp := congrArg (fun (m : CondModHom M0 Z) => m.toHom.hom.app S (liftK S h)) hg'
    change g'.toHom.hom.app S ((q0 k).toHom.hom.app S (liftK S h)) = f.toHom.hom.app S (liftK S h)
      at hcomp
    rw [hq_lift S h] at hcomp
    exact hcomp

/-- Additive subgroup of compatible sequences defining `Mhat0(S)`. -/
private def limSubgroup (S : LightProfinite.{0}ᵒᵖ) :
    AddSubgroup (∀ k : ℕ, (Q0 k).ab.obj.obj S) where
  carrier := { c | ∀ k : ℕ, (π0 k).toHom.hom.app S (c (k + 1)) = c k }
  add_mem' ha hb k := by
    change (π0 k).toHom.hom.app S (_ + _) = _ + _
    rw [map_add, ha k, hb k]
  zero_mem' k := map_zero ((π0 k).toHom.hom.app S).hom
  neg_mem' ha k := by
    change (π0 k).toHom.hom.app S (-_) = -_
    rw [map_neg, ha k]

/-- Explicit projective limit `Mhat0(S) = { c : ∀ k, Q0 k (S) // ∀ k, π0 k (c (k+1)) = c k }`. -/
private abbrev LimType (S : LightProfinite.{0}ᵒᵖ) : Type := limSubgroup S

private abbrev mhatPresheaf : LightProfinite.{0}ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj S := AddCommGrpCat.of (LimType S)
  map f := AddCommGrpCat.ofHom
    { toFun := fun a =>
        ⟨fun k => (Q0 k).ab.obj.map f (a.1 k), fun k => by
          have hnat : (π0 k).toHom.hom.app _ ((Q0 (k + 1)).ab.obj.map f (a.1 (k + 1))) =
              (Q0 k).ab.obj.map f ((π0 k).toHom.hom.app _ (a.1 (k + 1))) :=
            congrArg
              (fun (m : (Q0 (k + 1)).ab.obj.obj _ ⟶ (Q0 k).ab.obj.obj _) => m (a.1 (k + 1)))
              ((π0 k).toHom.hom.naturality f)
          exact hnat.trans (congrArg ((Q0 k).ab.obj.map f) (a.2 k))⟩
      map_zero' := Subtype.ext (funext fun _ => map_zero _)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _) }
  map_id S := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a => Subtype.ext (funext fun k =>
    congrArg (fun (m : (Q0 k).ab.obj.obj S ⟶ (Q0 k).ab.obj.obj S) => m (a.1 k))
      ((Q0 k).ab.obj.map_id S)))
  map_comp f g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a => Subtype.ext (funext fun k =>
    congrArg (fun (m : (Q0 k).ab.obj.obj _ ⟶ (Q0 k).ab.obj.obj _) => m (a.1 k))
      ((Q0 k).ab.obj.map_comp f g)))

private lemma mhatPresheaf_isSheaf :
    Presheaf.IsSheaf (coherentTopology LightProfinite.{0}) mhatPresheaf := by
  let F := mhatPresheaf
  let G : ℕ → LightProfinite.{0}ᵒᵖ ⥤ Type 0 :=
    fun k => (Q0 k).ab.obj ⋙ CategoryTheory.forget AddCommGrpCat.{0}
  have hG_sheaf : ∀ k, Presheaf.IsSheaf (coherentTopology LightProfinite.{0}) (G k) :=
    fun k => Presheaf.isSheaf_comp_of_isSheaf _ (Q0 k).ab.obj _ (Q0 k).ab.property
  have hG_prod : ∀ k, PreservesFiniteProducts (G k) := fun k =>
    (Presheaf.isSheaf_iff_preservesFiniteProducts_and_equalizerCondition (G k)).mp (hG_sheaf k) |>.1
  have hG_eq : ∀ k, regularTopology.EqualizerCondition (G k) := fun k =>
    (Presheaf.isSheaf_iff_preservesFiniteProducts_and_equalizerCondition (G k)).mp (hG_sheaf k) |>.2
  have hF_prod : PreservesFiniteProducts (F ⋙ CategoryTheory.forget AddCommGrpCat.{0}) := by
    refine ⟨fun n => ⟨fun {K} => ⟨fun {c} hc => ?_⟩⟩⟩
    have eG_bij : ∀ k, Function.Bijective (fun (x : (Q0 k).ab.obj.obj c.pt) (j : Fin n) =>
        (Q0 k).ab.obj.map (c.π.app ⟨j⟩) x) := by
      intro k
      have := hG_prod k
      have hcG : IsLimit ((G k).mapCone c) := isLimitOfPreserves (G k) hc
      constructor
      · intro x₁ x₂ h
        let s : Cone (K ⋙ G k) :=
          { pt := PUnit
            π := { app := fun ⟨j⟩ => ↾fun _ => (G k).map (c.π.app ⟨j⟩) x₁
                   naturality := fun ⟨i⟩ ⟨j⟩ hij => by
                     cases Discrete.eq_of_hom hij; ext _; simp } }
        have hm₁ : ∀ j, (↾fun _ : PUnit => x₁) ≫ ((G k).mapCone c).π.app j = s.π.app j :=
          fun ⟨j⟩ => rfl
        have hm₂ : ∀ j, (↾fun _ : PUnit => x₂) ≫ ((G k).mapCone c).π.app j = s.π.app j := by
          intro ⟨j⟩; ext _; exact (congrFun h j).symm
        exact congrArg (fun (g : PUnit ⟶ (G k).obj c.pt) => g PUnit.unit)
          ((hcG.uniq s _ hm₁).trans (hcG.uniq s _ hm₂).symm)
      · intro f
        let s : Cone (K ⋙ G k) :=
          { pt := PUnit
            π := { app := fun ⟨j⟩ => ↾fun _ => f j
                   naturality := fun ⟨i⟩ ⟨j⟩ hij => by
                     cases Discrete.eq_of_hom hij; ext _; simp } }
        refine ⟨hcG.lift s PUnit.unit, funext fun j => ?_⟩
        exact congrArg (fun (g : PUnit ⟶ (G k).obj (K.obj ⟨j⟩)) => g PUnit.unit) (hcG.fac s ⟨j⟩)
    let eG : ∀ k, (Q0 k).ab.obj.obj c.pt ≃ ∀ j : Fin n, (Q0 k).ab.obj.obj (K.obj ⟨j⟩) :=
      fun k => Equiv.ofBijective _ (eG_bij k)
    let eF : LimType c.pt ≃ ∀ j : Fin n, LimType (K.obj ⟨j⟩) :=
      { toFun := fun a j =>
          ⟨fun k => eG k (a.1 k) j, fun k => by
            have hnat : (π0 k).toHom.hom.app (K.obj ⟨j⟩)
                ((Q0 (k + 1)).ab.obj.map (c.π.app ⟨j⟩) (a.1 (k + 1))) =
                (Q0 k).ab.obj.map (c.π.app ⟨j⟩) ((π0 k).toHom.hom.app c.pt (a.1 (k + 1))) :=
              congrArg
                (fun (m : (Q0 (k + 1)).ab.obj.obj c.pt ⟶ (Q0 k).ab.obj.obj (K.obj ⟨j⟩)) =>
                  m (a.1 (k + 1)))
                ((π0 k).toHom.hom.naturality (c.π.app ⟨j⟩))
            exact hnat.trans (congrArg ((Q0 k).ab.obj.map (c.π.app ⟨j⟩)) (a.2 k))⟩
        invFun := fun b =>
          ⟨fun k => (eG k).symm (fun j => (b j).1 k), fun k => by
            apply (eG k).injective
            funext j
            have hnat : (Q0 k).ab.obj.map (c.π.app ⟨j⟩)
                ((π0 k).toHom.hom.app c.pt ((eG (k + 1)).symm (fun i => (b i).1 (k + 1)))) =
                (π0 k).toHom.hom.app (K.obj ⟨j⟩)
                  ((Q0 (k + 1)).ab.obj.map (c.π.app ⟨j⟩)
                    ((eG (k + 1)).symm (fun i => (b i).1 (k + 1)))) :=
              congrArg
                (fun (m : (Q0 (k + 1)).ab.obj.obj c.pt ⟶ (Q0 k).ab.obj.obj (K.obj ⟨j⟩)) =>
                  m ((eG (k + 1)).symm (fun i => (b i).1 (k + 1))))
                ((π0 k).toHom.hom.naturality (c.π.app ⟨j⟩)).symm
            have heval : (Q0 (k + 1)).ab.obj.map (c.π.app ⟨j⟩)
                ((eG (k + 1)).symm (fun i => (b i).1 (k + 1))) = (b j).1 (k + 1) :=
              congrFun ((eG (k + 1)).apply_symm_apply (fun i => (b i).1 (k + 1))) j
            have hR : eG k ((eG k).symm (fun i => (b i).1 k)) j = (b j).1 k :=
              congrFun ((eG k).apply_symm_apply (fun i => (b i).1 k)) j
            exact hnat.trans ((congrArg ((π0 k).toHom.hom.app (K.obj ⟨j⟩)) heval).trans
              (((b j).2 k).trans hR.symm))⟩
        left_inv := fun a => by
          apply Subtype.ext; funext k; apply (eG k).injective; funext j
          change eG k ((eG k).symm (fun i => eG k (a.1 k) i)) j = eG k (a.1 k) j
          rw [(eG k).apply_symm_apply]
        right_inv := fun b => by
          funext j; apply Subtype.ext; funext k
          change eG k ((eG k).symm (fun i => (b i).1 k)) j = (b j).1 k
          rw [(eG k).apply_symm_apply] }
    exact ⟨isLimit_of_equiv_sections eF (fun _ _ => rfl)⟩
  have hF_eq :
      regularTopology.EqualizerCondition (F ⋙ CategoryTheory.forget AddCommGrpCat.{0}) := by
    apply regularTopology.EqualizerCondition.mk'
    intro X B π _ c hc
    have hbijG : ∀ k, Function.Bijective
        (regularTopology.mapToEqualizer (G k) π c.fst c.snd c.condition) :=
      fun k => (hG_eq k).bijective_mapToEqualizer_pullback' c hc
    constructor
    · intro a₁ a₂ hEq
      let a₁' : LimType ⟨B⟩ := a₁
      let a₂' : LimType ⟨B⟩ := a₂
      change a₁' = a₂'
      apply Subtype.ext; funext k
      exact (hbijG k).1 (Subtype.ext (congrArg (fun (z : { t : LimType ⟨X⟩ | _ }) => z.1.1 k) hEq))
    · rintro ⟨a, ha⟩
      let a' : LimType ⟨X⟩ := a
      have hex : ∀ k : ℕ, ∃ b : (Q0 k).ab.obj.obj ⟨B⟩, (Q0 k).ab.obj.map π.op b = a'.1 k := by
        intro k
        have hak : (G k).map c.fst.op (a'.1 k) = (G k).map c.snd.op (a'.1 k) :=
          congrArg (fun (z : LimType ⟨c.pt⟩) => z.1 k) ha
        obtain ⟨b, hb⟩ := (hbijG k).2 ⟨a'.1 k, hak⟩
        exact ⟨b, congrArg Subtype.val hb⟩
      choose b hb using hex
      have hb_compat : ∀ k : ℕ, (π0 k).toHom.hom.app ⟨B⟩ (b (k + 1)) = b k := by
        intro k
        apply (hbijG k).1
        apply Subtype.ext
        have hnat : (Q0 k).ab.obj.map π.op ((π0 k).toHom.hom.app ⟨B⟩ (b (k + 1))) =
            (π0 k).toHom.hom.app ⟨X⟩ ((Q0 (k + 1)).ab.obj.map π.op (b (k + 1))) :=
          congrArg
            (fun (m : (Q0 (k + 1)).ab.obj.obj ⟨B⟩ ⟶ (Q0 k).ab.obj.obj ⟨X⟩) => m (b (k + 1)))
            ((π0 k).toHom.hom.naturality π.op).symm
        exact hnat.trans ((congrArg ((π0 k).toHom.hom.app ⟨X⟩) (hb (k + 1))).trans
          ((a'.2 k).trans (hb k).symm))
      refine ⟨⟨b, hb_compat⟩, Subtype.ext (Subtype.ext (funext hb))⟩
  exact (LightCondensed.ofSheafForgetLightProfinite F hF_eq).property

private abbrev mhatSheaf : LightCondAdd where
  obj := mhatPresheaf
  property := mhatPresheaf_isSheaf

private abbrev Mhat0 : CondMod (condensifyRing R0) where
  ab := mhatSheaf
  act S :=
    { toFun := fun r =>
        { toFun := fun a =>
            ⟨fun k => (Q0 k).act S r (a.1 k), fun k => by
              rw [(π0 k).map_act S r (a.1 (k + 1)), a.2 k]⟩
          map_zero' := Subtype.ext (funext fun k => map_zero ((Q0 k).act S r))
          map_add' := fun a b => Subtype.ext (funext fun k => map_add ((Q0 k).act S r) _ _) }
      map_one' := AddMonoidHom.ext fun a => Subtype.ext (funext fun k => by
        change (Q0 k).act S 1 (a.1 k) = a.1 k
        rw [map_one]; rfl)
      map_mul' := fun r₁ r₂ => AddMonoidHom.ext fun a => Subtype.ext (funext fun k => by
        change (Q0 k).act S (r₁ * r₂) (a.1 k) = (Q0 k).act S r₁ ((Q0 k).act S r₂ (a.1 k))
        rw [map_mul]; rfl)
      map_zero' := AddMonoidHom.ext fun a => Subtype.ext (funext fun k => by
        change (Q0 k).act S 0 (a.1 k) = 0
        rw [map_zero]; rfl)
      map_add' := fun r₁ r₂ => AddMonoidHom.ext fun a => Subtype.ext (funext fun k => by
        change (Q0 k).act S (r₁ + r₂) (a.1 k) =
          (Q0 k).act S r₁ (a.1 k) + (Q0 k).act S r₂ (a.1 k)
        rw [map_add]; rfl) }
  act_nat f r a := Subtype.ext (funext fun k => (Q0 k).act_nat f r (a.1 k))

private def p0 (k : ℕ) : CondModHom Mhat0 (Q0 k) where
  toHom :=
    { hom :=
        { app := fun _ => AddCommGrpCat.ofHom
            { toFun := fun a => a.1 k
              map_zero' := rfl
              map_add' := fun _ _ => rfl }
          naturality := fun _ _ _ => rfl } }
  map_act _ _ _ := rfl

private def ι0 : CondModHom M0 Mhat0 where
  toHom :=
    { hom :=
        { app := fun S => AddCommGrpCat.ofHom
            { toFun := fun x => ⟨fun k => (q0 k).toHom.hom.app S x,
                fun _ => Finsupp.ext fun _ => ContinuousMap.ext fun _ => funext fun _ => rfl⟩
              map_zero' := Subtype.ext (funext fun _ => map_zero _)
              map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _) }
          naturality := fun S T u => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
            Subtype.ext (funext fun k =>
              congrArg (fun (m : M0.ab.obj.obj S ⟶ (Q0 k).ab.obj.obj T) => m x)
                ((q0 k).toHom.hom.naturality u))) } }
  map_act S r x := Subtype.ext (funext fun k => (q0 k).map_act S r x)

private lemma isAdicCompletion_Mhat0 :
    IsAdicCompletion I0 M0 Q0 q0 π0 Mhat0 p0 ι0 := by
  refine ⟨isAdicQuotient_Q0,
    fun k => condModHom_ext fun S x => Finsupp.ext fun _ =>
      ContinuousMap.ext fun _ => funext fun _ => rfl,
    fun k => condModHom_ext fun S a => a.2 k,
    fun k => condModHom_ext fun S x => rfl, ?_⟩
  intro Z g hg
  let hHom : CondModHom Z Mhat0 :=
    { toHom :=
        { hom :=
            { app := fun S => AddCommGrpCat.ofHom
                { toFun := fun z =>
                    ⟨fun k => (g k).toHom.hom.app S z, fun k =>
                      congrArg (fun (m : CondModHom Z (Q0 k)) => m.toHom.hom.app S z) (hg k)⟩
                  map_zero' := Subtype.ext (funext fun k => map_zero _)
                  map_add' := fun z₁ z₂ => Subtype.ext (funext fun k => map_add _ _ _) }
              naturality := fun S T u => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z =>
                Subtype.ext (funext fun k =>
                  congrArg (fun (m : Z.ab.obj.obj S ⟶ (Q0 k).ab.obj.obj T) => m z)
                    ((g k).toHom.hom.naturality u))) } }
      map_act := fun S r z => Subtype.ext (funext fun k => (g k).map_act S r z) }
  refine ⟨hHom, fun k => condModHom_ext fun S z => rfl, fun h' hh' => ?_⟩
  apply condModHom_ext
  intro S z
  apply Subtype.ext; funext k
  exact congrArg (fun (m : CondModHom Z (Q0 k)) => m.toHom.hom.app S z) (hh' k)

private lemma isAdicallySeparated_M0 : IsAdicallySeparated M0 Q0 q0 := by
  intro S x hx
  apply Finsupp.ext; intro n; apply ContinuousMap.ext; intro s; ext m
  have := congrFun (congrFun (congrArg DFunLike.coe
    (congrArg (fun y : ℕ →₀ _ => y n) (hx (m + 1)))) s) ⟨m, Nat.lt_succ_self m⟩
  simpa [q0, truncMap] using this

private lemma isComplete_M0 : A0.IsComplete M0 := by
  intro S
  constructor
  · intro φ₁ φ₂ hEq
    let φ₁' : CondModHom (topCondMod (MeasureSpace S)) M0 := φ₁
    let φ₂' : CondModHom (topCondMod (MeasureSpace S)) M0 := φ₂
    let MS := MeasureSpace.asLightProfinite S
    let g₁ : ℕ →₀ C(MS, R0) := φ₁'.toHom.hom.app ⟨MS⟩ (ContinuousMap.id _)
    let g₂ : ℕ →₀ C(MS, R0) := φ₂'.toHom.hom.app ⟨MS⟩ (ContinuousMap.id _)
    have hdiff_add : ∀ (n : ℕ) (μ ν : MeasureSpace S),
        (g₁ n μ - g₂ n μ) + (g₁ n ν - g₂ n ν) = g₁ n (μ + ν) - g₂ n (μ + ν) := by
      intro n μ ν
      let MS2 := LightProfinite.of (MeasureSpace S × MeasureSpace S)
      let p₁ : C(MS2, MeasureSpace S) := ContinuousMap.fst
      let p₂ : C(MS2, MeasureSpace S) := ContinuousMap.snd
      have h1 := map_add (φ₁'.toHom.hom.app ⟨MS2⟩).hom p₁ p₂
      have h2 := map_add (φ₂'.toHom.hom.app ⟨MS2⟩).hom p₁ p₂
      rw [hom_from_measure_eq_comp φ₁' MS2 (p₁ + p₂),
          hom_from_measure_eq_comp φ₁' MS2 p₁,
          hom_from_measure_eq_comp φ₁' MS2 p₂] at h1
      rw [hom_from_measure_eq_comp φ₂' MS2 (p₁ + p₂),
          hom_from_measure_eq_comp φ₂' MS2 p₁,
          hom_from_measure_eq_comp φ₂' MS2 p₂] at h2
      have h1' := congrFun (congrArg DFunLike.coe (congrArg (fun y : ℕ →₀ _ => y n) h1)) (μ, ν)
      have h2' := congrFun (congrArg DFunLike.coe (congrArg (fun y : ℕ →₀ _ => y n) h2)) (μ, ν)
      change g₁ n (μ + ν) = g₁ n μ + g₁ n ν at h1'
      change g₂ n (μ + ν) = g₂ n μ + g₂ n ν at h2'
      rw [h1', h2']; abel
    have hdiff_smul : ∀ (n : ℕ) (r : R0) (μ : MeasureSpace S),
        g₁ n (r • μ) - g₂ n (r • μ) = r * (g₁ n μ - g₂ n μ) := by
      intro n r μ
      let RMS := LightProfinite.of (R0 × MeasureSpace S)
      let pr : C(RMS, R0) := ContinuousMap.fst
      let pm : C(RMS, MeasureSpace S) := ContinuousMap.snd
      have h1 := φ₁'.map_act ⟨RMS⟩ pr pm
      have h2 := φ₂'.map_act ⟨RMS⟩ pr pm
      rw [hom_from_measure_eq_comp φ₁' RMS ((topCondMod (MeasureSpace S)).act ⟨RMS⟩ pr pm),
          hom_from_measure_eq_comp φ₁' RMS pm] at h1
      rw [hom_from_measure_eq_comp φ₂' RMS ((topCondMod (MeasureSpace S)).act ⟨RMS⟩ pr pm),
          hom_from_measure_eq_comp φ₂' RMS pm] at h2
      have h1' := congrFun (congrArg DFunLike.coe (congrArg (fun y : ℕ →₀ _ => y n) h1)) (r, μ)
      have h2' := congrFun (congrArg DFunLike.coe (congrArg (fun y : ℕ →₀ _ => y n) h2)) (r, μ)
      change g₁ n (r • μ) = r * g₁ n μ at h1'
      change g₂ n (r • μ) = r * g₂ n μ at h2'
      rw [h1', h2', mul_sub]
    have hdiff_dirac : ∀ (n : ℕ) (s : S),
        g₁ n (MeasureSpace.diracPt S s) - g₂ n (MeasureSpace.diracPt S s) = 0 := by
      intro n s
      let dS : C(S, MeasureSpace S) := ⟨MeasureSpace.diracPt S, MeasureSpace.continuous_diracPt S⟩
      have h1 := hom_from_measure_eq_comp φ₁' S dS
      have h2 := hom_from_measure_eq_comp φ₂' S dS
      have hs := congrFun (congrArg DFunLike.coe
        (congrArg (fun y : ℕ →₀ _ => y n) (h1.symm.trans (hEq.trans h2)))) s
      exact sub_eq_zero.mpr hs
    have hzero : ∀ (n : ℕ) (μ : MeasureSpace S), g₁ n μ - g₂ n μ = 0 := fun n =>
      MeasureSpace.eq_zero_of_dirac_eq_zero (fun μ => g₁ n μ - g₂ n μ)
        ((g₁ n).continuous.sub (g₂ n).continuous)
        (fun μ ν => (hdiff_add n μ ν).symm) (hdiff_smul n) (hdiff_dirac n)
    apply condModHom_ext
    intro U h
    let h' : C(U.unop, MeasureSpace S) := h
    change φ₁'.toHom.hom.app ⟨U.unop⟩ h' = φ₂'.toHom.hom.app ⟨U.unop⟩ h'
    rw [hom_from_measure_eq_comp φ₁' U.unop h', hom_from_measure_eq_comp φ₂' U.unop h']
    exact Finsupp.ext fun n => ContinuousMap.ext fun u => sub_eq_zero.mp (hzero n (h' u))
  · intro f
    let φ : CondModHom (topCondMod (MeasureSpace S)) M0 :=
      { toHom :=
          { hom :=
              { app := fun U => AddCommGrpCat.ofHom
                  { toFun := fun (h : C(U.unop, MeasureSpace S)) =>
                      f.mapRange
                        (fun (g : C(S, R0)) =>
                          ⟨fun u => MeasureSpace.extToR g (h u),
                            (MeasureSpace.extToR g).continuous.comp h.continuous⟩)
                        (ContinuousMap.ext fun u => by
                          ext n
                          change PowerSeries.coeff n (PowerSeries.mk fun k =>
                            ∑ m ∈ Finset.range (k + 1),
                              PowerSeries.coeff (k - m)
                                ((h u).1 (MeasureSpace.coeffCont (0 : C(S, R0)) m))) = 0
                          rw [PowerSeries.coeff_mk]
                          refine Finset.sum_eq_zero fun m _ => ?_
                          have hc0 : MeasureSpace.coeffCont (0 : C(S, R0)) m = 0 :=
                            ContinuousMap.ext fun _ => by simp [MeasureSpace.coeffCont]
                          rw [hc0, MeasureSpace.map_zero, map_zero])
                    map_zero' := Finsupp.ext fun n => ContinuousMap.ext fun _ =>
                      map_zero (MeasureSpace.extToR (f n))
                    map_add' := fun h₁ h₂ => Finsupp.ext fun n => ContinuousMap.ext fun u =>
                      map_add (MeasureSpace.extToR (f n)) (h₁ u) (h₂ u) }
                naturality := fun _ _ _ => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ =>
                  Finsupp.ext fun _ => ContinuousMap.ext fun _ => rfl) } }
        map_act := fun U r h => Finsupp.ext fun n => ContinuousMap.ext fun u =>
          map_smul (MeasureSpace.extToR (f n)) ((asCont r) u) ((h : C(U.unop, MeasureSpace S)) u) }
    refine ⟨φ, Finsupp.ext fun n => ContinuousMap.ext fun s => MeasureSpace.extToR_dirac (f n) s⟩

/-! ### Part 9: Non-surjectivity of `Hom(Mhat0, M0) → Hom(M0, M0)` -/

private lemma finsupp_sum_single_apply {E : Type} [AddCommGroup E]
    (t : Finset ℕ) (c : ℕ → E) (n : ℕ) :
    (∑ j ∈ t, Finsupp.single j (c j)) n = if n ∈ t then c n else 0 := by
  rw [Finsupp.finsetSum_apply]
  by_cases hn : n ∈ t
  · rw [if_pos hn, Finset.sum_eq_single n]
    · exact Finsupp.single_eq_same
    · intro j _ hjn; exact Finsupp.single_eq_of_ne hjn.symm
    · intro h; exact (h hn).elim
  · rw [if_neg hn]
    refine Finset.sum_eq_zero fun j hj => ?_
    exact Finsupp.single_eq_of_ne (by rintro rfl; exact hn hj)

private abbrev ptOp : LightProfinite.{0}ᵒᵖ := ⟨LightProfinite.of PUnit⟩

private def sElem : LimType ptOp :=
  ⟨fun k => ∑ n ∈ Finset.range k,
      Finsupp.single n (ContinuousMap.const _ (truncMap k (PowerSeries.X ^ n))),
    fun k => Finsupp.ext fun n => ContinuousMap.ext fun ⟨⟩ => funext fun i => by
      change (truncProj k (((∑ j ∈ Finset.range (k + 1),
          Finsupp.single j (ContinuousMap.const _ (truncMap (k + 1) (PowerSeries.X ^ j)))) n)
            PUnit.unit)) i =
        (((∑ j ∈ Finset.range k,
          Finsupp.single j (ContinuousMap.const _ (truncMap k (PowerSeries.X ^ j)))) n)
            PUnit.unit) i
      rw [finsupp_sum_single_apply, finsupp_sum_single_apply]
      by_cases hnk : n < k
      · rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_lt hnk)),
            if_pos (Finset.mem_range.mpr hnk)]
        rfl
      · rw [if_neg (fun h => hnk (Finset.mem_range.mp h))]
        by_cases hnk1 : n < k + 1
        · rw [if_pos (Finset.mem_range.mpr hnk1)]
          have hneq : n = k := by omega
          rw [hneq]
          change PowerSeries.coeff i.1 (PowerSeries.X ^ k : R0) = 0
          rw [PowerSeries.coeff_X_pow, if_neg (ne_of_lt i.2)]
        · rw [if_neg (fun h => hnk1 (Finset.mem_range.mp h))]; rfl⟩

private def headM (N : ℕ) : M0.ab.obj.obj ptOp :=
  ∑ n ∈ Finset.range (N + 1), Finsupp.single n (ContinuousMap.const _ (PowerSeries.X ^ n))

private def wElem (N : ℕ) : LimType ptOp :=
  ⟨fun k => ∑ n ∈ Finset.Ico (N + 1) (N + 1 + k),
      Finsupp.single n (ContinuousMap.const _ (truncMap k (PowerSeries.X ^ (n - (N + 1))))),
    fun k => Finsupp.ext fun n => ContinuousMap.ext fun ⟨⟩ => funext fun i => by
      change (truncProj k (((∑ j ∈ Finset.Ico (N + 1) (N + 1 + (k + 1)),
          Finsupp.single j
            (ContinuousMap.const _ (truncMap (k + 1) (PowerSeries.X ^ (j - (N + 1)))))) n)
              PUnit.unit)) i =
        (((∑ j ∈ Finset.Ico (N + 1) (N + 1 + k),
          Finsupp.single j
            (ContinuousMap.const _ (truncMap k (PowerSeries.X ^ (j - (N + 1)))))) n)
              PUnit.unit) i
      rw [finsupp_sum_single_apply, finsupp_sum_single_apply]
      by_cases hmem : n ∈ Finset.Ico (N + 1) (N + 1 + k)
      · have hmem1 : n ∈ Finset.Ico (N + 1) (N + 1 + (k + 1)) := by
          simp only [Finset.mem_Ico] at hmem ⊢; omega
        rw [if_pos hmem1, if_pos hmem]; rfl
      · rw [if_neg hmem]
        by_cases hmem1 : n ∈ Finset.Ico (N + 1) (N + 1 + (k + 1))
        · rw [if_pos hmem1]
          simp only [Finset.mem_Ico] at hmem hmem1
          have hneq : n - (N + 1) = k := by omega
          rw [hneq]
          change PowerSeries.coeff i.1 (PowerSeries.X ^ k : R0) = 0
          rw [PowerSeries.coeff_X_pow, if_neg (ne_of_lt i.2)]
        · rw [if_neg hmem1]; rfl⟩

private lemma sElem_decomp_at (N k n : ℕ) (i : Fin k) :
    ((sElem.1 k n) PUnit.unit) i =
      (truncMap k ((headM N n) PUnit.unit)) i +
        ((PowerSeries.X ^ (N + 1) : R0) • ((wElem N).1 k n PUnit.unit)) i := by
  have hL : ((sElem.1 k n) PUnit.unit) i =
      if n < k then PowerSeries.coeff i.1 (PowerSeries.X ^ n : R0) else 0 := by
    change ((∑ j ∈ Finset.range k, Finsupp.single j
      (ContinuousMap.const _ (truncMap k (PowerSeries.X ^ j)))) n PUnit.unit) i = _
    rw [finsupp_sum_single_apply]
    by_cases h : n < k
    · rw [if_pos (Finset.mem_range.mpr h), if_pos h]; rfl
    · rw [if_neg (fun hm => h (Finset.mem_range.mp hm)), if_neg h]; rfl
  have hR1 : (truncMap k ((headM N n) PUnit.unit)) i =
      if n < N + 1 then PowerSeries.coeff i.1 (PowerSeries.X ^ n : R0) else 0 := by
    dsimp only [headM]
    rw [finsupp_sum_single_apply]
    by_cases h : n < N + 1
    · rw [if_pos (Finset.mem_range.mpr h), if_pos h]; rfl
    · rw [if_neg (fun hm => h (Finset.mem_range.mp hm)), if_neg h]; simp [truncMap]
  have hR2 : ((PowerSeries.X ^ (N + 1) : R0) • ((wElem N).1 k n PUnit.unit)) i =
      if N + 1 ≤ n ∧ n < N + 1 + k then
        PowerSeries.coeff i.1 (PowerSeries.X ^ (N + 1) * PowerSeries.X ^ (n - (N + 1)) : R0)
      else 0 := by
    change ((PowerSeries.X ^ (N + 1) : R0) • ((∑ j ∈ Finset.Ico (N + 1) (N + 1 + k),
      Finsupp.single j (ContinuousMap.const _ (truncMap k (PowerSeries.X ^ (j - (N + 1))))))
        n PUnit.unit)) i = _
    rw [finsupp_sum_single_apply]
    by_cases h : N + 1 ≤ n ∧ n < N + 1 + k
    · rw [if_pos (Finset.mem_Ico.mpr h), if_pos h]
      exact (congrFun (map_smul (truncMap k) (PowerSeries.X ^ (N + 1))
        (PowerSeries.X ^ (n - (N + 1)))) i).symm
    · rw [if_neg (fun hm => h (Finset.mem_Ico.mp hm)), if_neg h]
      change ((PowerSeries.X ^ (N + 1) : R0) • (0 : TruncMod k)) i = 0
      rw [smul_zero]; rfl
  rw [hL, hR1, hR2]
  by_cases h2 : n < k
  · rw [if_pos h2]
    by_cases h1 : n < N + 1
    · rw [if_pos h1, if_neg (by omega), add_zero]
    · have hge : N + 1 ≤ n := not_lt.mp h1
      have h3 : N + 1 ≤ n ∧ n < N + 1 + k := ⟨hge, by omega⟩
      rw [if_neg h1, zero_add, if_pos h3, ← pow_add, Nat.add_sub_cancel' hge]
  · rw [if_neg h2]
    by_cases h1 : n < N + 1
    · rw [if_pos h1, if_neg (by omega), add_zero, PowerSeries.coeff_X_pow,
        if_neg (by have := i.2; omega)]
    · rw [if_neg h1, zero_add]
      have hge : N + 1 ≤ n := not_lt.mp h1
      by_cases h3 : N + 1 ≤ n ∧ n < N + 1 + k
      · rw [if_pos h3, ← pow_add, Nat.add_sub_cancel' hge,
          PowerSeries.coeff_X_pow, if_neg (by have := i.2; omega)]
      · rw [if_neg h3]

private lemma sElem_decomp (N : ℕ) :
    sElem = ι0.toHom.hom.app ptOp (headM N) +
      Mhat0.act ptOp (constSection R0 ptOp (PowerSeries.X ^ (N + 1))) (wElem N) := by
  apply Subtype.ext; funext k
  apply Finsupp.ext; intro n
  apply ContinuousMap.ext; rintro ⟨⟩
  funext i
  exact sElem_decomp_at N k n i

private lemma not_surjective_restriction :
    ¬ Function.Surjective (fun f : CondModHom Mhat0 M0 => f.comp ι0) := by
  intro hsurj
  obtain ⟨f, hf⟩ := hsurj (CondModHom.id M0)
  let y : M0.ab.obj.obj ptOp := f.toHom.hom.app ptOp sElem
  let N : ℕ := y.support.sup id + 1
  have hyN : y N = 0 := by
    by_contra hne
    have hle : N ≤ y.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
    omega
  have hy_eq : y = headM N +
      M0.act ptOp (constSection R0 ptOp (PowerSeries.X ^ (N + 1)))
        (f.toHom.hom.app ptOp (wElem N)) := by
    have happly := congrArg (f.toHom.hom.app ptOp) (sElem_decomp N)
    rw [map_add, f.map_act] at happly
    have hcomp := congrArg (fun (m : CondModHom M0 M0) => m.toHom.hom.app ptOp (headM N)) hf
    change f.toHom.hom.app ptOp (ι0.toHom.hom.app ptOp (headM N)) = headM N at hcomp
    rw [hcomp] at happly
    exact happly
  have hcoeffN := congrArg (fun (z : M0.ab.obj.obj ptOp) =>
    PowerSeries.coeff N ((z N) PUnit.unit)) hy_eq
  have hLHS : PowerSeries.coeff N ((y N) PUnit.unit) = 0 := by
    rw [hyN]; rfl
  have hheadN : PowerSeries.coeff N ((headM N N) PUnit.unit) = (1 : ZMod 2) := by
    dsimp only [headM]
    rw [finsupp_sum_single_apply, if_pos (Finset.mem_range.mpr (Nat.lt_succ_self N))]
    simp [PowerSeries.coeff_X_pow]
  have htailN : PowerSeries.coeff N
      (((M0.act ptOp (constSection R0 ptOp (PowerSeries.X ^ (N + 1)))
        (f.toHom.hom.app ptOp (wElem N))) N) PUnit.unit) = 0 := by
    change PowerSeries.coeff N
      (PowerSeries.X ^ (N + 1) * ((f.toHom.hom.app ptOp (wElem N)) N) PUnit.unit) = 0
    rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  have hRHS : PowerSeries.coeff N
      (((headM N + M0.act ptOp (constSection R0 ptOp (PowerSeries.X ^ (N + 1)))
        (f.toHom.hom.app ptOp (wElem N))) N) PUnit.unit) = (1 : ZMod 2) := by
    change PowerSeries.coeff N ((headM N N) PUnit.unit +
      ((M0.act ptOp (constSection R0 ptOp (PowerSeries.X ^ (N + 1)))
        (f.toHom.hom.app ptOp (wElem N))) N) PUnit.unit) = 1
    rw [map_add, hheadN, htailN, add_zero]
  rw [hLHS, hRHS] at hcoeffN
  exact zero_ne_one hcoeffN

private lemma disproof_aux : ¬ (type_of% @OMA.S_mo_499265.main) := by
  intro hmain
  have hbij := hmain R0 I0 I0_fg isAdicComplete_I0 isAdic_I0 A0 M0 Q0 q0 π0 Mhat0 p0 ι0
    isAdicCompletion_Mhat0 isAdicallySeparated_M0 M0 isComplete_M0
  exact not_surjective_restriction hbij.2

end

end MO499265Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499265.main) :=
  MO499265Disproof.disproof_aux
