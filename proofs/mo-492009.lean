import OMAStatements.S_mo_492009
import Mathlib

open Filter
open scoped Filter Set

namespace OMA.S_mo_492009.Proof

noncomputable section

private abbrev V (n : ℕ) : ZFSet.{0} :=
  ZFSet.vonNeumann (n : Ordinal.{0})

private theorem V_succ (n : ℕ) : V (n + 1) = (V n).powerset := by
  simp only [V, Nat.cast_add, Nat.cast_one, ZFSet.vonNeumann_add_one]

private theorem finiteV (n : ℕ) : Finite (V n) := by
  induction n with
  | zero =>
      have h : V 0 = ∅ := by simp [V]
      rw [h]
      change Finite (↑(∅ : ZFSet.{0}) : Set ZFSet)
      exact Set.finite_coe_iff.2 (by simp)
  | succ n ih =>
      rw [V_succ]
      let := ih
      have : Finite (𝒫 (V n : Set ZFSet)) :=
        (Set.finite_coe_iff).2 (Set.toFinite _).powerset
      exact Finite.of_equiv _ (ZFSet.powersetEquiv (V n)).symm

private instance stageFintype (k : ℕ) : Fintype (V (k + 1)) :=
  letI := finiteV (k + 1)
  Fintype.ofFinite _

-- Use finite codes so that the stage domains live in Type.
private abbrev Stage (k : ℕ) := Fin (Fintype.card (V (k + 1)))

private def repr (k : ℕ) : Stage k ≃ V (k + 1) :=
  (Fintype.equivFin _).symm

private def encode {k : ℕ} (x : ZFSet.{0}) (hx : x ∈ V (k + 1)) : Stage k :=
  (repr k).symm ⟨x, hx⟩

private theorem repr_encode {k : ℕ} (x : ZFSet.{0}) (hx : x ∈ V (k + 1)) :
    (repr k (encode x hx)).val = x :=
  congrArg Subtype.val ((repr k).apply_symm_apply ⟨x, hx⟩)

private def stageMem {k : ℕ} (a b : Stage k) : Prop :=
  (repr k a).val ∈ (repr k b).val

private theorem mem_stage {k : ℕ} {a : Stage k} {z : ZFSet.{0}}
    (hz : z ∈ (repr k a).val) : z ∈ V (k + 1) :=
  (ZFSet.isTransitive_vonNeumann _) (repr k a).val (repr k a).property hz

private theorem level_mem (n k : ℕ) (h : n ≤ k) : V n ∈ V (k + 1) :=
  ZFSet.vonNeumann_mem_of_lt (by exact_mod_cast Nat.lt_succ_of_le h)

private def stageLevel (n k : ℕ) : Stage k :=
  if h : n ≤ k then encode (V n) (level_mem n k h)
  else encode (V 0) (level_mem 0 k (Nat.zero_le k))

private theorem repr_level {n k : ℕ} (h : n ≤ k) :
    (repr k (stageLevel n k)).val = V n := by
  rw [stageLevel, dif_pos h, repr_encode]

private theorem stageEmpty (k : ℕ) (a : Stage k) : ¬ stageMem a (stageLevel 0 k) := by
  simp [stageMem, repr_level (Nat.zero_le k), V]

private instance stageNonempty (k : ℕ) : Nonempty (Stage k) := ⟨stageLevel 0 k⟩

private theorem stageExt {k : ℕ} (a b : Stage k)
    (h : ∀ z, stageMem z a ↔ stageMem z b) : a = b := by
  apply (repr k).injective
  apply Subtype.ext
  apply ZFSet.ext
  intro z
  have transfer (hz : z ∈ V (k + 1)) :
      z ∈ (repr k a).val ↔ z ∈ (repr k b).val := by
    simpa only [stageMem, repr_encode] using h (encode z hz)
  exact ⟨fun hz => (transfer (mem_stage hz)).1 hz,
    fun hz => (transfer (mem_stage hz)).2 hz⟩

private theorem stagePower {n k : ℕ} (h : n + 1 ≤ k) (a : Stage k) :
    stageMem a (stageLevel (n + 1) k) ↔
      ∀ b, stageMem b a → stageMem b (stageLevel n k) := by
  simp only [stageMem, repr_level h, repr_level (Nat.le_of_succ_le h), V_succ,
    ZFSet.mem_powerset]
  refine ⟨fun hs b hb => hs hb, fun hs z hz => ?_⟩
  simpa only [repr_encode] using
    hs (encode z (mem_stage hz)) (by rwa [repr_encode])

private theorem stageSeparation {k : ℕ} (x : Stage k) (P : Stage k → Prop) :
    ∃ s : Stage k, ∀ y, stageMem y s ↔ stageMem y x ∧ P y := by
  let pred : ZFSet.{0} → Prop := fun z => ∃ a : Stage k, (repr k a).val = z ∧ P a
  let subset := ZFSet.sep pred (repr k x).val
  have hsub : subset ∈ V (k + 1) :=
    ZFSet.mem_vonNeumann_of_subset ZFSet.sep_subset (repr k x).property
  refine ⟨encode subset hsub, fun y => ?_⟩
  simp only [stageMem, repr_encode, subset, ZFSet.mem_sep]
  constructor
  · rintro ⟨hy, a, ha, hPa⟩
    have : a = y := (repr k).injective (Subtype.ext ha)
    exact ⟨hy, this ▸ hPa⟩
  · exact fun ⟨hy, hPy⟩ => ⟨hy, y, rfl, hPy⟩

private instance stageStructure (k : ℕ) : lang.Structure (Stage k) :=
  membershipStructure stageMem

private abbrev U := hyperfilter ℕ

private abbrev Model := (U : Filter ℕ).Product Stage

private abbrev Sequence := (k : ℕ) → Stage k

private abbrev classOf (a : Sequence) : Model :=
  @Quotient.mk' _ ((U : Filter ℕ).productSetoid Stage) a

private def modelMem (a b : Model) : Prop :=
  FirstOrder.Language.Structure.RelMap (L := lang) MemRel.mem ![a, b]

private theorem modelStructure :
    (inferInstance : lang.Structure Model) = membershipStructure modelMem := by
  apply FirstOrder.Language.Structure.ext
  · funext n f
    cases f
  · funext n r x
    cases r
    change _ = FirstOrder.Language.Structure.RelMap (L := lang) MemRel.mem ![x 0, x 1]
    congr 1
    funext i
    fin_cases i <;> rfl

private theorem classMem (a b : Sequence) :
    modelMem (classOf a) (classOf b) ↔ ∀ᶠ k in U, stageMem (a k) (b k) := by
  change FirstOrder.Language.Structure.RelMap (L := lang) MemRel.mem
    (fun i => classOf (![a, b] i)) ↔ _
  exact FirstOrder.Language.relMap_quotient_mk' _ _ _

private theorem modelAll {P : Model → Prop} :
    (∀ a, P a) ↔ ∀ a : Sequence, P (classOf a) :=
  Quotient.forall

private theorem modelExists {P : Model → Prop} :
    (∃ a, P a) ↔ ∃ a : Sequence, P (classOf a) :=
  Quotient.exists

-- A failure of coordinatewise universality gives a sequence of counterexamples.
private theorem transferAll (P : (k : ℕ) → Stage k → Prop) :
    (∀ a : Sequence, ∀ᶠ k in U, P k (a k)) ↔ ∀ᶠ k in U, ∀ a, P k a := by
  classical
  refine ⟨fun h => ?_, fun h a => h.mono fun k hk => hk (a k)⟩
  by_contra hbad
  have hc : ∀ᶠ k in U, ∃ a, ¬ P k a := by
    simpa only [not_forall] using (Ultrafilter.eventually_not.mpr hbad)
  let a : Sequence := fun k => Classical.epsilon fun x => ¬ P k x
  exact (Ultrafilter.eventually_not.mp (hc.mono fun k hk => Classical.epsilon_spec hk)) (h a)

private theorem transferExists (P : (k : ℕ) → Stage k → Prop) :
    (∃ a : Sequence, ∀ᶠ k in U, P k (a k)) ↔ ∀ᶠ k in U, ∃ a, P k a := by
  classical
  exact ⟨fun ⟨a, ha⟩ => ha.mono fun k hk => ⟨a k, hk⟩,
    fun h => ⟨fun k => Classical.epsilon (P k),
      h.mono fun _ hk => Classical.epsilon_spec hk⟩⟩

private theorem transferIff {P Q : ℕ → Prop} :
    (∀ᶠ k in U, P k ↔ Q k) ↔ ((∀ᶠ k in U, P k) ↔ ∀ᶠ k in U, Q k) := by
  simp only [iff_iff_implies_and_implies, eventually_and, Ultrafilter.eventually_imp]

private theorem formulaTransfer {α : Type} (φ : lang.Formula α) (x : α → Sequence) :
    @FirstOrder.Language.Formula.Realize _ _ (membershipStructure modelMem) _
        φ (fun i => classOf (x i)) ↔
      ∀ᶠ k in U, φ.Realize (fun i => x i k) := by
  rw [← modelStructure]
  exact FirstOrder.Language.Ultraproduct.realize_formula_cast (u := U) φ x

private theorem argsTransfer (φ : lang.Formula ℕ) (w : ℕ → Sequence) (a b : Sequence) :
    @FirstOrder.Language.Formula.Realize _ _ (membershipStructure modelMem) _
        φ (args (classOf a) (classOf b) (fun i => classOf (w i))) ↔
      ∀ᶠ k in U, φ.Realize (args (a k) (b k) (fun i => w i k)) := by
  convert formulaTransfer φ (args a b w) using 2
  · funext i
    rcases i with _ | _ | i <;> rfl
  · funext k
    congr 1
    funext i
    rcases i with _ | _ | i <;> rfl

private theorem modelExt (a b : Model)
    (h : ∀ z, modelMem z a ↔ modelMem z b) : a = b := by
  revert h
  refine Quotient.inductionOn₂ a b fun a b h => ?_
  apply Quotient.eq''.2
  apply Filter.Eventually.mono (p := fun k => ∀ z, stageMem z (a k) ↔ stageMem z (b k))
  · apply (transferAll _).1
    intro z
    apply transferIff.2
    have hz : modelMem (classOf z) (classOf a) ↔ modelMem (classOf z) (classOf b) :=
      h (classOf z)
    simpa only [classMem] using hz
  · exact fun _ hk => stageExt _ _ hk

private theorem modelEmpty : ∀ a, ¬ modelMem a (classOf (stageLevel 0)) := by
  rw [modelAll]
  intro a
  exact (Ultrafilter.eventually_not.mp (Eventually.of_forall fun k => stageEmpty k (a k))) ∘
    (classMem a (stageLevel 0)).1

private theorem modelLevel (n : ℕ) : atLevel modelMem n (classOf (stageLevel n)) := by
  induction n with
  | zero => exact modelEmpty
  | succ n ih =>
      refine ⟨classOf (stageLevel n), ih, modelAll.2 fun a => ?_⟩
      rw [classMem]
      have hAll :
          (∀ b, modelMem b (classOf a) → modelMem b (classOf (stageLevel n))) ↔
            ∀ᶠ k in U, ∀ b, stageMem b (a k) → stageMem b (stageLevel n k) := by
        rw [modelAll, ← transferAll (fun k b => stageMem b (a k) → stageMem b (stageLevel n k))]
        simp only [classMem, Ultrafilter.eventually_imp]
      rw [hAll]
      apply transferIff.1
      have htail : ∀ᶠ k in U, n + 1 ≤ k :=
        Nat.hyperfilter_le_atTop (eventually_ge_atTop (n + 1))
      exact htail.mono fun k hk => stagePower hk (a k)

private theorem represent (v : ℕ → Model) :
    ∃ w : ℕ → Sequence, v = fun i => classOf (w i) := by
  choose w hw using fun i => Quotient.exists_rep (v i)
  exact ⟨w, funext fun i => (hw i).symm⟩

private theorem modelSeparation (n : ℕ) (φ : lang.Formula ℕ) (v : ℕ → Model) :
    ∃ x s, atLevel modelMem n x ∧ ∀ y, modelMem y s ↔ modelMem y x ∧
      @FirstOrder.Language.Formula.Realize _ _ (membershipStructure modelMem) _
        φ (args y x v) := by
  obtain ⟨w, rfl⟩ := represent v
  choose s hs using fun k => stageSeparation (stageLevel n k)
    (fun y => φ.Realize (args y (stageLevel n k) (fun i => w i k)))
  refine ⟨classOf (stageLevel n), classOf s, modelLevel n, modelAll.2 fun a => ?_⟩
  rw [classMem, classMem, argsTransfer, ← eventually_and]
  exact transferIff.1 (Eventually.of_forall fun k => hs k (a k))

-- A maximal point in a finite predicate extension cannot have a strict successor.
private theorem finiteNoProgress {α : Type} [Finite α] {P : α → Prop} {R : α → α → Prop}
    (hirr : ∀ a, ¬ R a a) (htrans : ∀ a b c, R a b → R b c → R a c)
    (hstep : ∀ a, P a → ∃ b, P b ∧ R a b) (a : α) : ¬ P a := by
  let : Preorder α :=
    { le := fun x y => x = y ∨ R x y
      le_refl := fun x => Or.inl rfl
      le_trans := by
        intro x y z hxy hyz
        rcases hxy with rfl | hxy
        · exact hyz
        rcases hyz with rfl | hyz
        · exact Or.inr hxy
        exact Or.inr (htrans _ _ _ hxy hyz) }
  intro ha
  obtain ⟨x, hx, hmax⟩ := (Set.toFinite {x | P x}).exists_maximal ⟨a, ha⟩
  obtain ⟨y, hy, hxy⟩ := hstep x hx
  rcases hmax hy (Or.inr hxy) with hyx | hyx
  · exact hirr x (hyx ▸ hxy)
  · exact hirr x (htrans x y x hxy hyx)

private theorem modelInfinite (φ : lang.Formula (Fin 1)) (ψ : lang.Formula ℕ)
    (v : ℕ → Model) :
    letI := membershipStructure modelMem
    let P : Model → Prop := fun y => φ.Realize (fun _ => y)
    let R : Model → Model → Prop := fun a b => ψ.Realize (args a b v)
    (∀ a, ¬ R a a) → (∀ a b c, R a b → R b c → R a c) →
      (∀ a, P a → ∃ b, P b ∧ R a b) →
      ∃ x, ∀ y, modelMem y x ↔ P y ∧ y ≠ x := by
  obtain ⟨w, rfl⟩ := represent v
  let P (k : ℕ) (a : Stage k) := φ.Realize (fun _ => a)
  let R (k : ℕ) (a b : Stage k) := ψ.Realize (args a b (fun i => w i k))
  have unary (a : Sequence) :
      @FirstOrder.Language.Formula.Realize _ _ (membershipStructure modelMem) _
          φ (fun _ => classOf a) ↔ ∀ᶠ k in U, P k (a k) :=
    formulaTransfer φ (fun _ => a)
  have binary (a b : Sequence) :
      @FirstOrder.Language.Formula.Realize _ _ (membershipStructure modelMem) _
          ψ (args (classOf a) (classOf b) (fun i => classOf (w i))) ↔
        ∀ᶠ k in U, R k (a k) (b k) :=
    argsTransfer ψ w a b
  dsimp only
  intro hirr htrans hstep
  have ei : ∀ᶠ k in U, ∀ a, ¬ R k a a := by
    apply (transferAll _).1
    intro a
    simpa only [Ultrafilter.eventually_not, ← binary] using hirr (classOf a)
  have et : ∀ᶠ k in U, ∀ a b c, R k a b → R k b c → R k a c := by
    apply (transferAll _).1
    intro a
    apply (transferAll _).1
    intro b
    apply (transferAll _).1
    intro c
    simpa only [Ultrafilter.eventually_imp, ← binary] using
      htrans (classOf a) (classOf b) (classOf c)
  have es : ∀ᶠ k in U, ∀ a, P k a → ∃ b, P k b ∧ R k a b := by
    apply (transferAll _).1
    intro a
    rw [Ultrafilter.eventually_imp, ← transferExists (fun k b => P k b ∧ R k (a k) b)]
    simpa only [modelExists, eventually_and, ← unary, ← binary] using hstep (classOf a)
  refine ⟨classOf (stageLevel 0), modelAll.2 fun a => ?_⟩
  -- The empty set witnesses the schema because the predicate is empty in the model.
  have emptyP : ¬ ∀ᶠ k in U, P k (a k) :=
    Ultrafilter.eventually_not.mp <| (ei.and (et.and es)).mono fun k ⟨hi, ht, hs⟩ =>
      finiteNoProgress hi ht hs (a k)
  simp only [unary, emptyP, false_and, iff_false]
  exact modelEmpty (classOf a)

theorem construction : ∃ (M : Type) (E : M → M → Prop),
    Nonempty M ∧ ModelsConstruction E :=
  ⟨Model, modelMem, ⟨classOf (stageLevel 0)⟩,
    modelExt, modelSeparation, modelInfinite⟩

end

end OMA.S_mo_492009.Proof

theorem OMA.solution : type_of% @OMA.S_mo_492009.main := by
  intro h
  exact h OMA.S_mo_492009.Proof.construction
