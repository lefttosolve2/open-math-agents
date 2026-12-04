import OMAStatements.S_mo_146467
import Mathlib

/-!
# Proof of MO 146467: Quotient of a complete linearly topologized commutative ring by a closed ideal

This file proves `OMA.S_mo_146467.main`: there exist a complete Hausdorff linearly topologized
commutative ring `R : Type` and a closed ideal `J : Ideal R` such that the quotient `R ⧸ J`
(with the quotient topological ring structure and its canonical additive right uniformity) is not
complete.

## Attribution and Proof Outline

Posed on MathOverflow 146467 and formalized in upstream `statements/mo-146467.lean`.
Our self-contained ZFC construction combines three standard ingredients:
1. Build a `Type 0` model `I` of `ω₁` as the countable initial segments of a well-ordering of
   `Set ℕ`, and construct by transfinite recursion a coherent family of injections
   `e_α : Iio α → ℕ` with co-infinite ranges such that `e_β|_{Iio α}` and `e_α` agree outside a
   finite set for all `α ≤ β` (Aronszajn/Todorčević). By the pigeonhole principle on uncountable
   `I` and countable `ℤ`, no global `g : I → ℤ` agrees mod finite with every `e_α`.
2. Form the inverse system `X α = {f : Iio α → ℤ | support f finite}` with restriction maps
   `ρ_{αβ} : X β →+ X α`. The inverse limit `W = lim X α` surjects onto every `X γ`, while the
   1-cocycle `c_{αβ}(ξ) = e_α(ξ) - e_β(ξ)` is not a coboundary (`lim¹ X ≠ 0`).
3. Give `V = ∀ α : I, X α` the product of discrete topologies and form the split square-zero
   commutative ring `R = ℤ ⊕ V` (with discrete `ℤ` and product topology). Then `R` is a complete,
   Hausdorff, linearly topologized commutative ring, `J = {0} × W` is a closed ideal, and the net
   `x_γ = (0, fun α => if α ≤ γ then c_{αγ} else 0)` descends to a non-convergent Cauchy filter
   on `R ⧸ J`.
-/

namespace OMA.P_mo_146467

open Set Filter Topology
open scoped Uniformity

/-! ### Part 1: A `Type 0` model `I` of `ω₁` -/

/-- Wrapper around `Set ℕ` to avoid clashing with the subset partial order on `Set ℕ`. -/
structure U : Type where
  s : Set ℕ

instance instNonemptyU : Nonempty U := ⟨⟨∅⟩⟩

lemma U.ext {x y : U} (h : x.s = y.s) : x = y := by
  cases x; cases y; congr

noncomputable local instance instLinearOrderU : LinearOrder U := by
  classical
  exact linearOrderOfSTO WellOrderingRel

lemma wfU : WellFounded ((· < ·) : U → U → Prop) := by
  change WellFounded WellOrderingRel
  exact IsWellFounded.wf (r := WellOrderingRel)

/-- `I : Type` is the initial segment of elements of `U` with countable predecessors. -/
def I : Type := { x : U // (Set.Iio x).Countable }

noncomputable instance instLinearOrderI : LinearOrder I :=
  Subtype.instLinearOrder _

instance instWellFoundedLTI : WellFoundedLT I :=
  ⟨InvImage.wf Subtype.val wfU⟩

lemma Iio_countable (α : I) : (Set.Iio α).Countable := by
  have hsub : Subtype.val '' (Set.Iio α) ⊆ Set.Iio α.1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  exact ((α.2.mono hsub).preimage Subtype.val_injective).mono (Set.subset_preimage_image _ _)

lemma U_uncountable : ¬ (Set.univ : Set U).Countable := by
  intro h
  have : Countable U := Set.countable_univ_iff.mp h
  obtain ⟨f, hf⟩ := exists_surjective_nat U
  let diag : U := ⟨{ n : ℕ | n ∉ (f n).s }⟩
  obtain ⟨k, hk⟩ := hf diag
  have hmem : k ∈ diag.s ↔ k ∉ (f k).s := Iff.rfl
  rw [hk] at hmem
  exact iff_not_self hmem

lemma I_uncountable : ¬ (Set.univ : Set I).Countable := by
  intro hI
  let S : Set U := Set.range (Subtype.val : I → U)
  have hS : S.Countable := by
    have hEq : S = Subtype.val '' (Set.univ : Set I) := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩; exact ⟨y, trivial, rfl⟩
      · rintro ⟨y, _, rfl⟩; exact ⟨y, rfl⟩
    rw [hEq]
    exact hI.image Subtype.val
  have hne : Sᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    rw [hemp] at hS
    exact U_uncountable hS
  let x₀ : U := wfU.min Sᶜ hne
  have hx₀_not : x₀ ∉ S := wfU.min_mem Sᶜ hne
  have hsub : Set.Iio x₀ ⊆ S := by
    intro y hy
    by_contra hyS
    exact wfU.not_lt_min Sᶜ hyS hy
  have hx₀_cnt : (Set.Iio x₀).Countable := hS.mono hsub
  exact hx₀_not ⟨⟨x₀, hx₀_cnt⟩, rfl⟩

lemma exists_strict_upper_bound (S : Set I) (hS : S.Countable) :
    ∃ α : I, ∀ x ∈ S, x < α := by
  by_contra hall
  push Not at hall
  have huniv : (Set.univ : Set I) ⊆ ⋃ x ∈ S, Set.Iic x := by
    intro α _
    obtain ⟨x, hxS, hαx⟩ := hall α
    exact Set.mem_biUnion hxS hαx
  have hcnt : (⋃ x ∈ S, Set.Iic x).Countable := by
    refine hS.biUnion fun x _ => ?_
    have heq : Set.Iic x = Set.Iio x ∪ {x} := by
      ext y; simp [le_iff_lt_or_eq]
    rw [heq]
    exact (Iio_countable x).union (Set.countable_singleton x)
  exact I_uncountable (hcnt.mono huniv)

instance instNonemptyI : Nonempty I := by
  obtain ⟨α, _⟩ := exists_strict_upper_bound ∅ Set.countable_empty
  exact ⟨α⟩

lemma exists_succ (α : I) : ∃ β : I, α < β := by
  obtain ⟨β, hβ⟩ := exists_strict_upper_bound {α} (Set.countable_singleton α)
  exact ⟨β, hβ α rfl⟩

lemma exists_finset_upper (F : Finset I) : ∃ γ : I, ∀ α ∈ F, α ≤ γ := by
  obtain ⟨γ, hγ⟩ := exists_strict_upper_bound (F : Set I) F.countable_toSet
  exact ⟨γ, fun α hα => le_of_lt (hγ α hα)⟩

/-! ### Part 2: Finite-injection helper on `ℕ` -/

/-- From any infinite subset `T ⊆ ℕ` and any finite set `B`, there is an injection `B → ℕ`
landing in `T`. -/
lemma exists_inj_into_infinite {α : Type*} (B : Set α) (hB : B.Finite)
    (T : Set ℕ) (hT : T.Infinite) :
    ∃ φ : α → ℕ, Set.InjOn φ B ∧ ∀ x ∈ B, φ x ∈ T := by
  classical
  obtain ⟨S, hST, hScard⟩ := hT.exists_subset_card_eq hB.toFinset.card
  have hcard : Fintype.card { a // a ∈ hB.toFinset } = Fintype.card { a // a ∈ S } := by
    simp [hScard]
  let e := Fintype.equivOfCardEq hcard
  let φ : α → ℕ := fun x => if hx : x ∈ hB.toFinset then (e ⟨x, hx⟩).1 else 0
  refine ⟨φ, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx' : x ∈ hB.toFinset := hB.mem_toFinset.mpr hx
    have hy' : y ∈ hB.toFinset := hB.mem_toFinset.mpr hy
    simp only [φ, dif_pos hx', dif_pos hy'] at hxy
    have heq : (⟨x, hx'⟩ : { a // a ∈ hB.toFinset }) = ⟨y, hy'⟩ :=
      e.injective (Subtype.ext hxy)
    exact congrArg (fun z : { a // a ∈ hB.toFinset } => z.1) heq
  · intro x hx
    have hx' : x ∈ hB.toFinset := hB.mem_toFinset.mpr hx
    simp only [φ, dif_pos hx']
    exact hST (e ⟨x, hx'⟩).2

/-! ### Part 3: Coherent injective sequence `eData : ∀ α : I, SeqData α` -/

structure SeqData (α : I) where
  fn : Set.Iio α → ℕ
  inj : Function.Injective fn
  coinf : (Set.range fn)ᶜ.Infinite

/-- Any countable initial segment `Set.Iio α` admits a dummy `SeqData α` (used in the unreachable
non-coherent branch of `WellFoundedLT.fix`). -/
noncomputable def dummySeqData (α : I) : SeqData α := by
  haveI : Countable (Set.Iio α) := Set.countable_coe_iff.mpr (Iio_countable α)
  let f0 := (exists_injective_nat (Set.Iio α)).choose
  have hf0 : Function.Injective f0 := (exists_injective_nat (Set.Iio α)).choose_spec
  refine ⟨fun x => 2 * f0 x, ?_, ?_⟩
  · intro a b h
    dsimp only at h
    exact hf0 (by omega)
  · have hodd : Set.range (fun n : ℕ => 2 * n + 1) ⊆ (Set.range (fun x => 2 * f0 x))ᶜ := by
      rintro _ ⟨n, rfl⟩ ⟨x, hx⟩
      dsimp only at hx
      omega
    exact (Set.infinite_range_of_injective (fun a b h => by
      change 2 * a + 1 = 2 * b + 1 at h; omega)).mono hodd

def CoherentUpTo (α : I) (prev : ∀ β : I, β < α → SeqData β) : Prop :=
  ∀ β₁ (h₁ : β₁ < α) β₂ (h₂ : β₂ < α) (hle : β₁ ≤ β₂),
    { ξ : Set.Iio β₁ | (prev β₂ h₂).fn ⟨ξ.1, lt_of_lt_of_le ξ.2 hle⟩ ≠ (prev β₁ h₁).fn ξ }.Finite

/-- Successor step of the transfinite construction. -/
noncomputable def stepSucc (α β : I) (hmax : ∀ γ : I, γ < α → γ ≤ β)
    (prevβ : SeqData β) : SeqData α := by
  classical
  let m : ℕ := prevβ.coinf.nonempty.choose
  have hm : m ∉ Set.range prevβ.fn := prevβ.coinf.nonempty.choose_spec
  let fn : Set.Iio α → ℕ := fun ξ =>
    if h : ξ.1 < β then prevβ.fn ⟨ξ.1, h⟩ else m
  refine ⟨fn, ?_, ?_⟩
  · intro ξ₁ ξ₂ heq
    by_cases h₁ : ξ₁.1 < β <;> by_cases h₂ : ξ₂.1 < β
    · simp only [fn, dif_pos h₁, dif_pos h₂] at heq
      have hsub := prevβ.inj heq
      exact Subtype.ext (congrArg (fun z : Set.Iio β => z.1) hsub)
    · simp only [fn, dif_pos h₁, dif_neg h₂] at heq
      exact False.elim (hm ⟨⟨ξ₁.1, h₁⟩, heq⟩)
    · simp only [fn, dif_neg h₁, dif_pos h₂] at heq
      exact False.elim (hm ⟨⟨ξ₂.1, h₂⟩, heq.symm⟩)
    · have hle₁ : ξ₁.1 ≤ β := hmax ξ₁.1 ξ₁.2
      have hle₂ : ξ₂.1 ≤ β := hmax ξ₂.1 ξ₂.2
      have eq₁ : ξ₁.1 = β := le_antisymm hle₁ (not_lt.mp h₁)
      have eq₂ : ξ₂.1 = β := le_antisymm hle₂ (not_lt.mp h₂)
      exact Subtype.ext (eq₁.trans eq₂.symm)
  · have hsub : (Set.range prevβ.fn)ᶜ \ {m} ⊆ (Set.range fn)ᶜ := by
      intro k hk
      rintro ⟨ξ, rfl⟩
      by_cases hξ : ξ.1 < β
      · simp only [fn, dif_pos hξ] at hk
        exact hk.1 ⟨⟨ξ.1, hξ⟩, rfl⟩
      · simp only [fn, dif_neg hξ] at hk
        exact hk.2 rfl
    exact (prevβ.coinf.sdiff (Set.finite_singleton m)).mono hsub

lemma stepSucc_coh (α β : I) (hβα : β < α) (hmax : ∀ γ : I, γ < α → γ ≤ β)
    (prev : ∀ γ : I, γ < α → SeqData γ) (hcoh : CoherentUpTo α prev)
    (γ : I) (hγα : γ < α) :
    { ξ : Set.Iio γ | (stepSucc α β hmax (prev β hβα)).fn ⟨ξ.1, lt_trans ξ.2 hγα⟩ ≠
      (prev γ hγα).fn ξ }.Finite := by
  have hγβ : γ ≤ β := hmax γ hγα
  have hsub : { ξ : Set.Iio γ |
      (stepSucc α β hmax (prev β hβα)).fn ⟨ξ.1, lt_trans ξ.2 hγα⟩ ≠ (prev γ hγα).fn ξ } ⊆
      { ξ : Set.Iio γ |
        (prev β hβα).fn ⟨ξ.1, lt_of_lt_of_le ξ.2 hγβ⟩ ≠ (prev γ hγα).fn ξ } := by
    intro ξ hξ
    have hlt : ξ.1 < β := lt_of_lt_of_le ξ.2 hγβ
    change (if h : ξ.1 < β then (prev β hβα).fn ⟨ξ.1, h⟩ else _) ≠ (prev γ hγα).fn ξ at hξ
    rw [dif_pos hlt] at hξ
    exact hξ
  exact (hcoh γ hγα β hβα hγβ).subset hsub

/-- Output of a single stage `n` in the countable-limit step. -/
structure StageOut (α : I) (P : Finset ℕ) (f : Set.Iio α → ℕ) (B : Set (Set.Iio α)) where
  B_fin : B.Finite
  r : ℕ
  r_not_P : r ∉ (P : Set ℕ)
  r_not_range : r ∉ Set.range f
  φ : Set.Iio α → ℕ
  φ_inj : Set.InjOn φ B
  φ_not_P : ∀ ξ ∈ B, φ ξ ∉ (P : Set ℕ)
  φ_not_range : ∀ ξ ∈ B, φ ξ ∉ Set.range f
  φ_ne_r : ∀ ξ ∈ B, φ ξ ≠ r

/-- Given a finite forbidden set `P` and a single stage function `f` with co-infinite range,
pick a fresh reserved number `r` and an injection `φ` on a finite set `B` avoiding `P ∪ range f`. -/
noncomputable def buildStageOut {α : I} (P : Finset ℕ) (f : Set.Iio α → ℕ)
    (hcoinf : (Set.range f)ᶜ.Infinite) (B : Set (Set.Iio α)) (hB : B.Finite) :
    StageOut α P f B := by
  classical
  have hU : ((Set.range f)ᶜ \ (P : Set ℕ)).Infinite := hcoinf.sdiff P.finite_toSet
  let r : ℕ := hU.nonempty.choose
  have hr : r ∈ (Set.range f)ᶜ \ (P : Set ℕ) := hU.nonempty.choose_spec
  have hU' : (((Set.range f)ᶜ \ (P : Set ℕ)) \ {r}).Infinite := hU.sdiff (Set.finite_singleton r)
  let hφ := exists_inj_into_infinite B hB (((Set.range f)ᶜ \ (P : Set ℕ)) \ {r}) hU'
  exact
    { B_fin := hB
      r := r
      r_not_P := hr.2
      r_not_range := hr.1
      φ := hφ.choose
      φ_inj := hφ.choose_spec.1
      φ_not_P := fun ξ hξ => (hφ.choose_spec.2 ξ hξ).1.2
      φ_not_range := fun ξ hξ => (hφ.choose_spec.2 ξ hξ).1.1
      φ_ne_r := fun ξ hξ => (hφ.choose_spec.2 ξ hξ).2 }

/-- A strictly increasing cofinal sequence exists in every nonempty countable limit initial
segment `Set.Iio α`. -/
lemma exists_cofinal_seq (α : I) (hne : (Set.Iio α).Nonempty)
    (hlim : ∀ β : I, β < α → ∃ γ : I, β < γ ∧ γ < α) :
    ∃ seq : ℕ → Set.Iio α, StrictMono seq ∧ ∀ ξ : Set.Iio α, ∃ n : ℕ, ξ < seq n := by
  classical
  have : Nonempty (Set.Iio α) := hne.to_subtype
  have : Countable (Set.Iio α) := Set.countable_coe_iff.mpr (Iio_countable α)
  obtain ⟨enum, henum⟩ := exists_surjective_nat (Set.Iio α)
  let nextGt : Set.Iio α → Set.Iio α := fun x =>
    ⟨(hlim x.1 x.2).choose, (hlim x.1 x.2).choose_spec.2⟩
  have hnextGt : ∀ x : Set.Iio α, x < nextGt x := fun x => (hlim x.1 x.2).choose_spec.1
  let seq : ℕ → Set.Iio α := Nat.rec (enum 0) fun n prev => nextGt (max prev (enum (n + 1)))
  have hstep : ∀ n : ℕ, seq n < seq (n + 1) := by
    intro n
    exact lt_of_le_of_lt (le_max_left _ _) (hnextGt _)
  have hstrict : StrictMono seq := strictMono_nat_of_lt_succ hstep
  refine ⟨seq, hstrict, ?_⟩
  intro ξ
  obtain ⟨k, rfl⟩ := henum ξ
  cases k with
  | zero => exact ⟨1, hstep 0⟩
  | succ m => exact ⟨m + 1, lt_of_le_of_lt (le_max_right _ _) (hnextGt _)⟩

/-- Countable-limit step of the transfinite construction. -/
noncomputable def limitBuild (α : I) (prev : ∀ β : I, β < α → SeqData β)
    (hcoh : CoherentUpTo α prev)
    (seq : ℕ → Set.Iio α)
    (hseq_strict : StrictMono seq)
    (hseq_cof : ∀ ξ : Set.Iio α, ∃ n : ℕ, ξ < seq n) :
    { d : SeqData α // ∀ γ (hγα : γ < α),
        { ξ : Set.Iio γ | d.fn ⟨ξ.1, lt_trans ξ.2 hγα⟩ ≠ (prev γ hγα).fn ξ }.Finite } := by
  classical
  let bIdx : Set.Iio α → ℕ := fun ξ => Nat.find (hseq_cof ξ)
  have hbIdx_lt : ∀ ξ : Set.Iio α, ξ < seq (bIdx ξ) := fun ξ => Nat.find_spec (hseq_cof ξ)
  -- Helper extending `(prev (seq n).1 _).fn` to `Set.Iio α` (with value 0 outside `Iio (seq n)`).
  let fExt : ℕ → Set.Iio α → ℕ := fun n ξ =>
    if h : ξ.1 < (seq n).1 then (prev (seq n).1 (seq n).2).fn ⟨ξ.1, h⟩ else 0
  have hfExt_range : ∀ n : ℕ, Set.range (fExt n) ⊆ Set.range (prev (seq n).1 (seq n).2).fn ∪ {0} := by
    rintro n _ ⟨ξ, rfl⟩
    by_cases h : ξ.1 < (seq n).1
    · left; simp only [fExt, dif_pos h]; exact ⟨⟨ξ.1, h⟩, rfl⟩
    · right; simp only [fExt, dif_neg h]; rfl
  have hfExt_coinf : ∀ n : ℕ, (Set.range (fExt n))ᶜ.Infinite := by
    intro n
    have hsub : (Set.range (prev (seq n).1 (seq n).2).fn)ᶜ \ {0} ⊆ (Set.range (fExt n))ᶜ := by
      intro k hk hmem
      rcases hfExt_range n hmem with h1 | h2
      · exact hk.1 h1
      · exact hk.2 h2
    exact ((prev (seq n).1 (seq n).2).coinf.sdiff (Set.finite_singleton 0)).mono hsub
  -- For `k < n`, the finite set of values of `e_{seq k}` on `Iio (seq k)` where `e_{seq k} ≠ e_{seq n}`.
  have hdiff_fin : ∀ n : ℕ, ∀ k : Fin n,
      ((prev (seq k.1).1 (seq k.1).2).fn ''
        { ζ : Set.Iio (seq k.1).1 |
          (prev (seq n).1 (seq n).2).fn
            ⟨ζ.1, lt_trans ζ.2 (Subtype.mk_lt_mk.mp (hseq_strict k.2))⟩ ≠
          (prev (seq k.1).1 (seq k.1).2).fn ζ }).Finite := by
    intro n k
    have hle : (seq k.1).1 ≤ (seq n).1 := le_of_lt (Subtype.mk_lt_mk.mp (hseq_strict k.2))
    exact (hcoh (seq k.1).1 (seq k.1).2 (seq n).1 (seq n).2 hle).image _
  let diffFin : ℕ → Finset ℕ := fun n =>
    Finset.univ.biUnion fun k : Fin n => (hdiff_fin n k).toFinset
  -- Given `prevSet : Finset ℕ` at stage `n`, build `P`, `B`, `StageOut`, and next `prevSet`.
  let mkB : ℕ → Finset ℕ → Set (Set.Iio α) := fun n P =>
    { ξ : Set.Iio α | bIdx ξ = n ∧ fExt n ξ ∈ (P : Set ℕ) }
  have mkB_fin : ∀ n P, (mkB n P).Finite := by
    intro n P
    have hinj : Set.InjOn (fExt n) (mkB n P) := by
      intro ξ₁ h₁ ξ₂ h₂ heq
      have hlt₁ : ξ₁.1 < (seq n).1 := by rw [← h₁.1]; exact hbIdx_lt ξ₁
      have hlt₂ : ξ₂.1 < (seq n).1 := by rw [← h₂.1]; exact hbIdx_lt ξ₂
      simp only [fExt, dif_pos hlt₁, dif_pos hlt₂] at heq
      exact Subtype.ext (congrArg (fun z : Set.Iio (seq n).1 => z.1)
        ((prev (seq n).1 (seq n).2).inj heq))
    exact Set.Finite.of_finite_image
      (P.finite_toSet.subset (by rintro _ ⟨ξ, hξ, rfl⟩; exact hξ.2)) hinj
  let stageAt : ∀ (n : ℕ) (prevS : Finset ℕ),
      StageOut α (prevS ∪ diffFin n) (fExt n) (mkB n (prevS ∪ diffFin n)) :=
    fun n prevS =>
      buildStageOut (prevS ∪ diffFin n) (fExt n) (hfExt_coinf n)
        (mkB n (prevS ∪ diffFin n)) (mkB_fin n (prevS ∪ diffFin n))
  let prevSet : ℕ → Finset ℕ := Nat.rec ∅ fun n prevS =>
    let st := stageAt n prevS
    prevS ∪ {st.r} ∪ (st.B_fin.image st.φ).toFinset
  let Pset : ℕ → Finset ℕ := fun n => prevSet n ∪ diffFin n
  let Bset : ℕ → Set (Set.Iio α) := fun n => mkB n (Pset n)
  let stAt : ∀ n : ℕ, StageOut α (Pset n) (fExt n) (Bset n) := fun n => stageAt n (prevSet n)
  -- Monotonicity of `prevSet`.
  have hprev_succ : ∀ n : ℕ,
      prevSet (n + 1) = prevSet n ∪ {(stAt n).r} ∪ ((stAt n).B_fin.image (stAt n).φ).toFinset :=
    fun _ => rfl
  have hprev_mono : ∀ {m n : ℕ}, m ≤ n → prevSet m ⊆ prevSet n := by
    intro m n hmn
    induction hmn with
    | refl => exact Finset.Subset.refl _
    | step _ ih =>
      intro x hx
      rw [hprev_succ]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (ih hx))
  have hr_in_prev : ∀ {k n : ℕ}, k < n → (stAt k).r ∈ prevSet n := by
    intro k n hkn
    have h1 : (stAt k).r ∈ prevSet (k + 1) := by
      rw [hprev_succ]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    exact hprev_mono hkn h1
  have hφ_in_prev : ∀ {k n : ℕ} {ξ : Set.Iio α}, k < n → ξ ∈ Bset k → (stAt k).φ ξ ∈ prevSet n := by
    intro k n ξ hkn hξ
    have h1 : (stAt k).φ ξ ∈ prevSet (k + 1) := by
      rw [hprev_succ]
      refine Finset.mem_union_right _ ?_
      rw [Set.Finite.mem_toFinset]
      exact ⟨ξ, hξ, rfl⟩
    exact hprev_mono hkn h1
  -- Define the final function `fn : Set.Iio α → ℕ`.
  let fn : Set.Iio α → ℕ := fun ξ =>
    if ξ ∈ Bset (bIdx ξ) then (stAt (bIdx ξ)).φ ξ else fExt (bIdx ξ) ξ
  have hfn_pos : ∀ {n : ℕ} {ξ : Set.Iio α}, bIdx ξ = n → ξ ∈ Bset n → fn ξ = (stAt n).φ ξ := by
    intro n ξ hbn hB
    subst hbn
    exact if_pos hB
  have hfn_neg : ∀ {n : ℕ} {ξ : Set.Iio α}, bIdx ξ = n → ξ ∉ Bset n → fn ξ = fExt n ξ := by
    intro n ξ hbn hB
    subst hbn
    exact if_neg hB
  -- Key helper: for `ξ` with `bIdx ξ = m < n`, either `fn ξ ∈ Pset n` or `fn ξ = e_{seq n} ξ`.
  have hlt_case : ∀ {m n : ℕ} {ξ : Set.Iio α} (hbm : bIdx ξ = m) (hmn : m < n),
      fn ξ ∈ (Pset n : Set ℕ) ∨
        (fn ξ = (prev (seq n).1 (seq n).2).fn
          ⟨ξ.1, lt_trans (by rw [← hbm]; exact hbIdx_lt ξ) (Subtype.mk_lt_mk.mp (hseq_strict hmn))⟩) := by
    intro m n ξ hbm hmn
    have hltm : ξ.1 < (seq m).1 := by rw [← hbm]; exact hbIdx_lt ξ
    have hltn : ξ.1 < (seq n).1 := lt_trans hltm (Subtype.mk_lt_mk.mp (hseq_strict hmn))
    by_cases hB : ξ ∈ Bset m
    · left
      rw [hfn_pos hbm hB]
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (hφ_in_prev hmn hB))
    · have hfn : fn ξ = (prev (seq m).1 (seq m).2).fn ⟨ξ.1, hltm⟩ := by
        rw [hfn_neg hbm hB]; dsimp only [fExt]; rw [dif_pos hltm]
      by_cases heq : (prev (seq n).1 (seq n).2).fn ⟨ξ.1, hltn⟩ =
          (prev (seq m).1 (seq m).2).fn ⟨ξ.1, hltm⟩
      · right; rw [hfn, heq]
      · left
        rw [hfn]
        refine Finset.mem_coe.mpr (Finset.mem_union_right _ ?_)
        rw [Finset.mem_biUnion]
        refine ⟨⟨m, hmn⟩, Finset.mem_univ _, ?_⟩
        rw [Set.Finite.mem_toFinset]
        exact ⟨⟨ξ.1, hltm⟩, heq, rfl⟩
  -- Key helper: `fn η ∉ Pset n` whenever `bIdx η = n`.
  have hnot_P : ∀ {n : ℕ} {η : Set.Iio α}, bIdx η = n → fn η ∉ (Pset n : Set ℕ) := by
    intro n η hbn
    by_cases hB : η ∈ Bset n
    · rw [hfn_pos hbn hB]
      exact (stAt n).φ_not_P η hB
    · rw [hfn_neg hbn hB]
      intro hmem
      exact hB ⟨hbn, hmem⟩
  -- Claim A: `fn` is injective.
  have hfn_inj : Function.Injective fn := by
    intro ξ η heq
    rcases lt_trichotomy (bIdx ξ) (bIdx η) with hlt | hsame | hgt
    · have hξ_ne_η : ξ ≠ η := by
        intro h; rw [h] at hlt; exact lt_irrefl _ hlt
      set m := bIdx ξ
      set n := bIdx η
      have hξ_lt_n : ξ.1 < (seq n).1 :=
        lt_trans (hbIdx_lt ξ) (Subtype.mk_lt_mk.mp (hseq_strict hlt))
      have hη_lt_n : η.1 < (seq n).1 := hbIdx_lt η
      rcases hlt_case (m := m) (n := n) rfl hlt with hP | hEq
      · rw [heq] at hP
        exact False.elim (hnot_P rfl hP)
      · by_cases hBη : η ∈ Bset n
        · have hfnη : fn η = (stAt n).φ η := hfn_pos rfl hBη
          have hmem : fn η ∈ Set.range (fExt n) := by
            rw [← heq, hEq]
            exact ⟨ξ, by dsimp only [fExt]; rw [dif_pos hξ_lt_n]⟩
          rw [hfnη] at hmem
          exact False.elim ((stAt n).φ_not_range η hBη hmem)
        · have hfnη : fn η = (prev (seq n).1 (seq n).2).fn ⟨η.1, hη_lt_n⟩ := by
            rw [hfn_neg rfl hBη]; dsimp only [fExt]; rw [dif_pos hη_lt_n]
          rw [hEq, hfnη] at heq
          have hsub := (prev (seq n).1 (seq n).2).inj heq
          exact False.elim (hξ_ne_η (Subtype.ext (congrArg (fun z : Set.Iio (seq n).1 => z.1) hsub)))
    · set n := bIdx ξ
      have hbn : bIdx η = n := hsame.symm
      have hξ_lt : ξ.1 < (seq n).1 := hbIdx_lt ξ
      have hη_lt : η.1 < (seq n).1 := by rw [← hbn]; exact hbIdx_lt η
      by_cases hBξ : ξ ∈ Bset n <;> by_cases hBη : η ∈ Bset n
      · rw [hfn_pos rfl hBξ, hfn_pos hbn hBη] at heq
        exact (stAt n).φ_inj hBξ hBη heq
      · rw [hfn_pos rfl hBξ, hfn_neg hbn hBη] at heq
        exact False.elim ((stAt n).φ_not_range ξ hBξ ⟨η, heq.symm⟩)
      · rw [hfn_neg rfl hBξ, hfn_pos hbn hBη] at heq
        exact False.elim ((stAt n).φ_not_range η hBη ⟨ξ, heq⟩)
      · have h1 : fn ξ = (prev (seq n).1 (seq n).2).fn ⟨ξ.1, hξ_lt⟩ := by
          rw [hfn_neg rfl hBξ]; dsimp only [fExt]; rw [dif_pos hξ_lt]
        have h2 : fn η = (prev (seq n).1 (seq n).2).fn ⟨η.1, hη_lt⟩ := by
          rw [hfn_neg hbn hBη]; dsimp only [fExt]; rw [dif_pos hη_lt]
        rw [h1, h2] at heq
        exact Subtype.ext (congrArg (fun z : Set.Iio (seq n).1 => z.1)
          ((prev (seq n).1 (seq n).2).inj heq))
    · have hξ_ne_η : ξ ≠ η := by
        intro h; rw [h] at hgt; exact lt_irrefl _ hgt
      set m := bIdx η
      set n := bIdx ξ
      have hη_lt_n : η.1 < (seq n).1 :=
        lt_trans (hbIdx_lt η) (Subtype.mk_lt_mk.mp (hseq_strict hgt))
      have hξ_lt_n : ξ.1 < (seq n).1 := hbIdx_lt ξ
      rcases hlt_case (m := m) (n := n) rfl hgt with hP | hEq
      · rw [← heq] at hP
        exact False.elim (hnot_P rfl hP)
      · by_cases hBξ : ξ ∈ Bset n
        · have hfnξ : fn ξ = (stAt n).φ ξ := hfn_pos rfl hBξ
          have hmem : fn ξ ∈ Set.range (fExt n) := by
            rw [heq, hEq]
            exact ⟨η, by dsimp only [fExt]; rw [dif_pos hη_lt_n]⟩
          rw [hfnξ] at hmem
          exact False.elim ((stAt n).φ_not_range ξ hBξ hmem)
        · have hfnξ : fn ξ = (prev (seq n).1 (seq n).2).fn ⟨ξ.1, hξ_lt_n⟩ := by
            rw [hfn_neg rfl hBξ]; dsimp only [fExt]; rw [dif_pos hξ_lt_n]
          rw [hEq, hfnξ] at heq
          have hsub := (prev (seq n).1 (seq n).2).inj heq
          exact False.elim (hξ_ne_η (Subtype.ext (congrArg (fun z : Set.Iio (seq n).1 => z.1) hsub)))
  -- Claim B: `(Set.range fn)ᶜ` is infinite, witnessed by `k ↦ (stAt k).r`.
  have hr_inj : Function.Injective (fun k : ℕ => (stAt k).r) := by
    intro k₁ k₂ heq
    dsimp only at heq
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hmem : (stAt k₁).r ∈ (Pset k₂ : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_union_left _ (hr_in_prev hlt))
      rw [heq] at hmem
      exact False.elim ((stAt k₂).r_not_P hmem)
    · rfl
    · have hmem : (stAt k₂).r ∈ (Pset k₁ : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_union_left _ (hr_in_prev hgt))
      rw [← heq] at hmem
      exact False.elim ((stAt k₁).r_not_P hmem)
  have hr_not_range : ∀ k : ℕ, (stAt k).r ∉ Set.range fn := by
    rintro k ⟨ξ, hξ⟩
    rcases lt_trichotomy (bIdx ξ) k with hlt | hsame | hgt
    · rcases hlt_case (m := bIdx ξ) (n := k) rfl hlt with hP | hEq
      · rw [hξ] at hP
        exact (stAt k).r_not_P hP
      · have hξ_lt : ξ.1 < (seq k).1 :=
          lt_trans (hbIdx_lt ξ) (Subtype.mk_lt_mk.mp (hseq_strict hlt))
        have hmem : (stAt k).r ∈ Set.range (fExt k) :=
          ⟨ξ, by dsimp only [fExt]; rw [dif_pos hξ_lt, ← hEq, hξ]⟩
        exact (stAt k).r_not_range hmem
    · by_cases hB : ξ ∈ Bset k
      · exact (stAt k).φ_ne_r ξ hB ((hfn_pos hsame hB).symm.trans hξ)
      · exact (stAt k).r_not_range ⟨ξ, (hfn_neg hsame hB).symm.trans hξ⟩
    · have hmem : (stAt k).r ∈ (Pset (bIdx ξ) : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_union_left _ (hr_in_prev hgt))
      rw [← hξ] at hmem
      exact hnot_P rfl hmem
  have hfn_coinf : (Set.range fn)ᶜ.Infinite := by
    refine (Set.infinite_range_of_injective hr_inj).mono ?_
    rintro _ ⟨k, rfl⟩
    exact hr_not_range k
  -- Claim C: Coherence with all `γ < α`.
  refine ⟨⟨fn, hfn_inj, hfn_coinf⟩, ?_⟩
  intro γ hγα
  obtain ⟨N, hN⟩ := hseq_cof ⟨γ, hγα⟩
  have hsub : { ξ : Set.Iio γ | fn ⟨ξ.1, lt_trans ξ.2 hγα⟩ ≠ (prev γ hγα).fn ξ } ⊆
      ⋃ k ∈ Finset.range (N + 1),
        ({ ξ : Set.Iio γ | (⟨ξ.1, lt_trans ξ.2 hγα⟩ : Set.Iio α) ∈ Bset k } ∪
         { ξ : Set.Iio γ | bIdx ⟨ξ.1, lt_trans ξ.2 hγα⟩ = k ∧
           fExt k ⟨ξ.1, lt_trans ξ.2 hγα⟩ ≠ (prev γ hγα).fn ξ }) := by
    intro ξ hξ
    let ξα : Set.Iio α := ⟨ξ.1, lt_trans ξ.2 hγα⟩
    have hb_le : bIdx ξα ≤ N := by
      apply Nat.find_min'
      exact lt_trans ξ.2 hN
    refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hb_le)) ?_
    by_cases hB : ξα ∈ Bset (bIdx ξα)
    · left; exact hB
    · right
      refine ⟨rfl, ?_⟩
      change fn ξα ≠ (prev γ hγα).fn ξ at hξ
      dsimp only [fn] at hξ
      rw [if_neg hB] at hξ
      exact hξ
  refine ((Finset.finite_toSet (Finset.range (N + 1))).biUnion (fun k _ => ?_)).subset hsub
  refine Set.Finite.union ?_ ?_
  · have hinj : Function.Injective (fun ξ : Set.Iio γ => (⟨ξ.1, lt_trans ξ.2 hγα⟩ : Set.Iio α)) :=
      fun a b h => Subtype.ext (congrArg (fun z : Set.Iio α => z.1) h)
    exact (stAt k).B_fin.preimage hinj.injOn
  · rcases le_total (seq k).1 γ with hle | hle
    · have hsub2 : { ξ : Set.Iio γ | bIdx ⟨ξ.1, lt_trans ξ.2 hγα⟩ = k ∧
          fExt k ⟨ξ.1, lt_trans ξ.2 hγα⟩ ≠ (prev γ hγα).fn ξ } ⊆
          (fun ζ : Set.Iio (seq k).1 => (⟨ζ.1, lt_of_lt_of_le ζ.2 hle⟩ : Set.Iio γ)) ''
          { ζ : Set.Iio (seq k).1 |
            (prev γ hγα).fn ⟨ζ.1, lt_of_lt_of_le ζ.2 hle⟩ ≠ (prev (seq k).1 (seq k).2).fn ζ } := by
        intro ξ ⟨hbk, hne⟩
        have hlt : ξ.1 < (seq k).1 := by
          have := hbIdx_lt ⟨ξ.1, lt_trans ξ.2 hγα⟩
          rw [hbk] at this
          exact this
        refine ⟨⟨ξ.1, hlt⟩, ?_, Subtype.ext rfl⟩
        simp only [fExt, dif_pos hlt] at hne
        exact hne.symm
      exact ((hcoh (seq k).1 (seq k).2 γ hγα hle).image _).subset hsub2
    · have hsub2 : { ξ : Set.Iio γ | bIdx ⟨ξ.1, lt_trans ξ.2 hγα⟩ = k ∧
          fExt k ⟨ξ.1, lt_trans ξ.2 hγα⟩ ≠ (prev γ hγα).fn ξ } ⊆
          { ξ : Set.Iio γ |
            (prev (seq k).1 (seq k).2).fn ⟨ξ.1, lt_of_lt_of_le ξ.2 hle⟩ ≠ (prev γ hγα).fn ξ } := by
        intro ξ ⟨_, hne⟩
        have hlt : ξ.1 < (seq k).1 := lt_of_lt_of_le ξ.2 hle
        simp only [fExt, dif_pos hlt] at hne
        exact hne
      exact (hcoh γ hγα (seq k).1 (seq k).2 hle).subset hsub2

/-- Transfinite recursion step function on `I`. -/
noncomputable def stepFun (α : I) (prev : ∀ β : I, β < α → SeqData β) : SeqData α := by
  classical
  by_cases hcoh : CoherentUpTo α prev
  · by_cases hmax : ∃ β : I, β < α ∧ ∀ γ : I, γ < α → γ ≤ β
    · exact stepSucc α hmax.choose hmax.choose_spec.2
        (prev hmax.choose hmax.choose_spec.1)
    · by_cases hne : (Set.Iio α).Nonempty
      · have hlim : ∀ β : I, β < α → ∃ γ : I, β < γ ∧ γ < α := by
          intro β hβα
          by_contra hno
          push Not at hno
          exact hmax ⟨β, hβα, fun γ hγα => not_lt.mp fun hβγ => not_le_of_gt hγα (hno γ hβγ)⟩
        have hseq := exists_cofinal_seq α hne hlim
        exact (limitBuild α prev hcoh hseq.choose hseq.choose_spec.1 hseq.choose_spec.2).1
      · refine ⟨fun ξ => False.elim (hne ⟨ξ.1, ξ.2⟩), fun a => False.elim (hne ⟨a.1, a.2⟩), ?_⟩
        have hemp : Set.range (fun ξ : Set.Iio α => False.elim (C := ℕ) (hne ⟨ξ.1, ξ.2⟩)) = ∅ := by
          ext n; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
          intro ξ; exact False.elim (hne ⟨ξ.1, ξ.2⟩)
        rw [hemp, Set.compl_empty]
        exact Set.infinite_univ
  · exact dummySeqData α

lemma stepFun_coh (α : I) (prev : ∀ β : I, β < α → SeqData β) (hcoh : CoherentUpTo α prev)
    (γ : I) (hγα : γ < α) :
    { ξ : Set.Iio γ | (stepFun α prev).fn ⟨ξ.1, lt_trans ξ.2 hγα⟩ ≠ (prev γ hγα).fn ξ }.Finite := by
  classical
  unfold stepFun
  rw [dif_pos hcoh]
  by_cases hmax : ∃ β : I, β < α ∧ ∀ δ : I, δ < α → δ ≤ β
  · rw [dif_pos hmax]
    exact stepSucc_coh α hmax.choose hmax.choose_spec.1 hmax.choose_spec.2 prev hcoh γ hγα
  · rw [dif_neg hmax]
    have hne : (Set.Iio α).Nonempty := ⟨γ, hγα⟩
    rw [dif_pos hne]
    have hlim : ∀ β : I, β < α → ∃ δ : I, β < δ ∧ δ < α := by
      intro β hβα
      by_contra hno
      push Not at hno
      exact hmax ⟨β, hβα, fun δ hδα => not_lt.mp fun hβδ => not_le_of_gt hδα (hno δ hβδ)⟩
    have hseq := exists_cofinal_seq α hne hlim
    exact (limitBuild α prev hcoh hseq.choose hseq.choose_spec.1 hseq.choose_spec.2).2 γ hγα

/-- The globally constructed coherent injective family `eData : ∀ α : I, SeqData α`. -/
noncomputable def eData : ∀ α : I, SeqData α :=
  WellFoundedLT.fix stepFun

lemma eData_eq (α : I) : eData α = stepFun α (fun β _ => eData β) :=
  WellFoundedLT.fix_eq stepFun α

lemma eData_coherent :
    ∀ β : I, ∀ α : I, ∀ hle : α ≤ β,
      { ξ : Set.Iio α | (eData β).fn ⟨ξ.1, lt_of_lt_of_le ξ.2 hle⟩ ≠ (eData α).fn ξ }.Finite := by
  intro β
  refine WellFoundedLT.induction
    (motive := fun β => ∀ α : I, ∀ hle : α ≤ β,
      { ξ : Set.Iio α | (eData β).fn ⟨ξ.1, lt_of_lt_of_le ξ.2 hle⟩ ≠ (eData α).fn ξ }.Finite)
    β ?_
  intro α ih γ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · have hcoh : CoherentUpTo α (fun δ _ => eData δ) := by
      intro β₁ h₁ β₂ h₂ h₁₂
      exact ih β₂ h₂ β₁ h₁₂
    have heq := eData_eq α
    have hfin := stepFun_coh α (fun δ _ => eData δ) hcoh γ hlt
    simpa only [← heq] using hfin

/-! ### Part 4: Non-uniformizability of `eData` -/

lemma no_global_lift :
    ¬ ∃ g : I → ℤ, ∀ α : I,
      { ξ : Set.Iio α | g ξ.1 ≠ ((eData α).fn ξ : ℤ) }.Finite := by
  rintro ⟨g, hg⟩
  have hcov : (Set.univ : Set I) ⊆ ⋃ z : ℤ, g ⁻¹' {z} := by
    intro x _; exact Set.mem_iUnion.mpr ⟨g x, rfl⟩
  have hex : ∃ z : ℤ, ¬ (g ⁻¹' {z}).Countable := by
    by_contra hall
    push Not at hall
    exact I_uncountable ((Set.countable_iUnion hall).mono hcov)
  obtain ⟨z₀, hz₀_unc⟩ := hex
  have hz₀_inf : (g ⁻¹' {z₀}).Infinite := fun hfin => hz₀_unc hfin.countable
  let emb : ℕ ↪ (g ⁻¹' {z₀}) := Set.Infinite.natEmbedding (g ⁻¹' {z₀}) hz₀_inf
  let S : Set I := Set.range (fun n : ℕ => (emb n).1)
  have hS_cnt : S.Countable := Set.countable_range _
  have hS_inf : S.Infinite := by
    refine Set.infinite_range_of_injective ?_
    intro a b h
    exact emb.injective (Subtype.ext h)
  obtain ⟨α, hα⟩ := exists_strict_upper_bound S hS_cnt
  let T : Set (Set.Iio α) := { ξ : Set.Iio α | ξ.1 ∈ S }
  have hT_inf : T.Infinite := by
    have himg : Subtype.val '' T = S := by
      ext x; constructor
      · rintro ⟨ξ, hξ, rfl⟩; exact hξ
      · intro hx; exact ⟨⟨x, hα x hx⟩, hx, rfl⟩
    intro hT_fin
    exact hS_inf (himg ▸ hT_fin.image Subtype.val)
  -- At most one `ξ ∈ T` can satisfy `(eData α).fn ξ = z₀`.
  let hit : Set (Set.Iio α) := { ξ : Set.Iio α | ((eData α).fn ξ : ℤ) = z₀ }
  have hhit_sub : hit.Subsingleton := by
    intro ξ₁ h₁ ξ₂ h₂
    have hnat : (eData α).fn ξ₁ = (eData α).fn ξ₂ := Int.ofNat.inj (h₁.trans h₂.symm)
    exact (eData α).inj hnat
  have hdiff_inf : (T \ hit).Infinite := hT_inf.sdiff hhit_sub.finite
  have hdiff_sub : T \ hit ⊆ { ξ : Set.Iio α | g ξ.1 ≠ ((eData α).fn ξ : ℤ) } := by
    intro ξ ⟨hξT, hξnot⟩
    rcases hξT with ⟨n, hn⟩
    have hgξ : g ξ.1 = z₀ := by
      rw [← hn]
      exact (emb n).2
    intro heq
    exact hξnot (heq.symm.trans hgξ)
  exact hdiff_inf ((hg α).subset hdiff_sub)

/-! ### Part 5: Inverse system `X α`, 1-cocycle `cocyc`, and global lifts `W` -/

/-- `FinSuppSubgroup α` is the additive subgroup of finite-support functions `Set.Iio α → ℤ`. -/
def FinSuppSubgroup (α : I) : AddSubgroup (Set.Iio α → ℤ) where
  carrier := { f : Set.Iio α → ℤ | (Function.support f).Finite }
  zero_mem' := by simp [Function.support_zero]
  add_mem' := fun ha hb => (ha.union hb).subset (Function.support_add _ _)
  neg_mem' := fun ha => by simpa [Function.support_neg] using ha

abbrev X (α : I) : Type := FinSuppSubgroup α

/-- Restriction homomorphism `ρ_{αβ} : X β →+ X α` for `α ≤ β`. -/
def rho (α β : I) (h : α ≤ β) : X β →+ X α where
  toFun u :=
    ⟨fun ξ => u.1 ⟨ξ.1, lt_of_lt_of_le ξ.2 h⟩, by
      have hinj : Function.Injective (fun ξ : Set.Iio α => (⟨ξ.1, lt_of_lt_of_le ξ.2 h⟩ : Set.Iio β)) :=
        fun a b hab => Subtype.ext (congrArg (fun z : Set.Iio β => z.1) hab)
      exact u.2.preimage hinj.injOn⟩
  map_zero' := by ext ξ; rfl
  map_add' _ _ := by ext ξ; rfl

@[simp]
lemma rho_apply (α β : I) (h : α ≤ β) (u : X β) (ξ : Set.Iio α) :
    (rho α β h u).1 ξ = u.1 ⟨ξ.1, lt_of_lt_of_le ξ.2 h⟩ := rfl

lemma rho_comp (α β γ : I) (h₁ : α ≤ β) (h₂ : β ≤ γ) (u : X γ) :
    rho α β h₁ (rho β γ h₂ u) = rho α γ (le_trans h₁ h₂) u := by
  ext ξ; rfl

/-- The 1-cocycle `c_{αβ}(ξ) = e_α(ξ) - e_β(ξ) ∈ X α`. -/
noncomputable def cocyc (α β : I) (h : α ≤ β) : X α :=
  ⟨fun ξ => ((eData α).fn ξ : ℤ) - ((eData β).fn ⟨ξ.1, lt_of_lt_of_le ξ.2 h⟩ : ℤ), by
    have hsub : Function.support
        (fun ξ : Set.Iio α => ((eData α).fn ξ : ℤ) - ((eData β).fn ⟨ξ.1, lt_of_lt_of_le ξ.2 h⟩ : ℤ)) ⊆
        { ξ : Set.Iio α | (eData β).fn ⟨ξ.1, lt_of_lt_of_le ξ.2 h⟩ ≠ (eData α).fn ξ } := by
      intro ξ hξ heq
      apply hξ
      simp only [heq, sub_self]
    exact (eData_coherent β α h).subset hsub⟩

lemma cocyc_add (α β γ : I) (h₁ : α ≤ β) (h₂ : β ≤ γ) :
    cocyc α β h₁ + rho α β h₁ (cocyc β γ h₂) = cocyc α γ (le_trans h₁ h₂) := by
  ext ξ
  change (((eData α).fn ξ : ℤ) - ((eData β).fn ⟨ξ.1, lt_of_lt_of_le ξ.2 h₁⟩ : ℤ)) +
    (((eData β).fn ⟨ξ.1, lt_of_lt_of_le ξ.2 h₁⟩ : ℤ) -
      ((eData γ).fn ⟨ξ.1, lt_of_lt_of_le ξ.2 (le_trans h₁ h₂)⟩ : ℤ)) =
    ((eData α).fn ξ : ℤ) - ((eData γ).fn ⟨ξ.1, lt_of_lt_of_le ξ.2 (le_trans h₁ h₂)⟩ : ℤ)
  ring

lemma cocyc_not_coboundary :
    ¬ ∃ y : ∀ α : I, X α, ∀ α β (h : α ≤ β), y α - rho α β h (y β) = cocyc α β h := by
  rintro ⟨y, hy⟩
  let g : I → ℤ := fun ξ =>
    let β := (exists_succ ξ).choose
    have hlt : ξ < β := (exists_succ ξ).choose_spec
    ((eData β).fn ⟨ξ, hlt⟩ : ℤ) - (y β).1 ⟨ξ, hlt⟩
  apply no_global_lift
  refine ⟨g, fun α => ?_⟩
  have hsub : { ξ : Set.Iio α | g ξ.1 ≠ ((eData α).fn ξ : ℤ) } ⊆ Function.support (y α).1 := by
    intro ξ hξ
    let β := (exists_succ ξ.1).choose
    have hξβ : ξ.1 < β := (exists_succ ξ.1).choose_spec
    let δ := max α β
    have hαδ : α ≤ δ := le_max_left α β
    have hβδ : β ≤ δ := le_max_right α β
    have h1 := congrArg (fun u : X α => u.1 ξ) (hy α δ hαδ)
    have h2 := congrArg (fun u : X β => u.1 ⟨ξ.1, hξβ⟩) (hy β δ hβδ)
    change (y α).1 ξ - (y δ).1 ⟨ξ.1, lt_of_lt_of_le ξ.2 hαδ⟩ =
      ((eData α).fn ξ : ℤ) - ((eData δ).fn ⟨ξ.1, lt_of_lt_of_le ξ.2 hαδ⟩ : ℤ) at h1
    change (y β).1 ⟨ξ.1, hξβ⟩ - (y δ).1 ⟨ξ.1, lt_of_lt_of_le hξβ hβδ⟩ =
      ((eData β).fn ⟨ξ.1, hξβ⟩ : ℤ) - ((eData δ).fn ⟨ξ.1, lt_of_lt_of_le hξβ hβδ⟩ : ℤ) at h2
    have hg_eq : g ξ.1 = ((eData α).fn ξ : ℤ) - (y α).1 ξ := by
      change ((eData β).fn ⟨ξ.1, hξβ⟩ : ℤ) - (y β).1 ⟨ξ.1, hξβ⟩ = _
      linarith
    intro hy0
    apply hξ
    rw [hg_eq, hy0, sub_zero]
  exact (y α).2.subset hsub

/-! ### Part 6: Split square-zero ring `R = ℤ ⊕ V`, topology, completeness, and incomplete quotient -/

abbrev V : Type := ∀ α : I, X α

/-- The inverse limit `W = lim X α` inside `V`. -/
def W : AddSubgroup V where
  carrier := { v : V | ∀ α β (h : α ≤ β), rho α β h (v β) = v α }
  zero_mem' := fun α β h => map_zero (rho α β h)
  add_mem' := fun {v₁ v₂} hv₁ hv₂ α β h => by
    change rho α β h (v₁ β + v₂ β) = v₁ α + v₂ α
    rw [map_add, hv₁ α β h, hv₂ α β h]
  neg_mem' := fun {v₁} hv α β h => by
    change rho α β h (-v₁ β) = -v₁ α
    rw [map_neg, hv α β h]

/-- The projection `W → X γ` is surjective for every `γ : I` (extend by zero outside `Iio γ`). -/
lemma W_surj (γ : I) (u : X γ) : ∃ w : V, w ∈ W ∧ w γ = u := by
  classical
  let w : V := fun α =>
    ⟨fun ξ => if h : ξ.1 < γ then u.1 ⟨ξ.1, h⟩ else 0, by
      have hinj : Function.Injective (Subtype.val : Set.Iio α → I) := Subtype.val_injective
      have hfin : (Subtype.val ⁻¹' (Subtype.val '' Function.support u.1) : Set (Set.Iio α)).Finite :=
        (u.2.image Subtype.val).preimage hinj.injOn
      exact hfin.subset (fun ξ hξ => by
        by_cases h : ξ.1 < γ
        · simp only [Function.mem_support, dif_pos h] at hξ
          exact ⟨⟨ξ.1, h⟩, hξ, rfl⟩
        · simp only [Function.mem_support, dif_neg h] at hξ
          exact False.elim (hξ rfl))⟩
  refine ⟨w, ?_, ?_⟩
  · intro α β h
    ext ξ
    rfl
  · ext ξ
    change (if h : ξ.1 < γ then u.1 ⟨ξ.1, h⟩ else 0) = u.1 ξ
    rw [dif_pos (show ξ.1 < γ from ξ.2)]

/-- Split square-zero commutative ring `R = ℤ ⊕ V` with `(a, u) * (b, v) = (a * b, a • v + b • u)`. -/
structure R : Type where
  a : ℤ
  v : V

lemma R.ext {x y : R} (ha : x.a = y.a) (hv : x.v = y.v) : x = y := by
  cases x; cases y; congr

instance instAddCommGroupR : AddCommGroup R where
  add x y := ⟨x.a + y.a, x.v + y.v⟩
  add_assoc x y z := R.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero := ⟨0, 0⟩
  zero_add x := R.ext (zero_add _) (zero_add _)
  add_zero x := R.ext (add_zero _) (add_zero _)
  neg x := ⟨-x.a, -x.v⟩
  neg_add_cancel x := R.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm x y := R.ext (add_comm _ _) (add_comm _ _)
  nsmul n x := ⟨n • x.a, n • x.v⟩
  nsmul_zero x := R.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n x := R.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul n x := ⟨n • x.a, n • x.v⟩
  zsmul_zero' x := R.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := R.ext (SubNegMonoid.zsmul_succ' n x.a) (SubNegMonoid.zsmul_succ' n x.v)
  zsmul_neg' n x := R.ext (SubNegMonoid.zsmul_neg' n x.a) (SubNegMonoid.zsmul_neg' n x.v)

@[simp] lemma R_zero_a : (0 : R).a = 0 := rfl
@[simp] lemma R_zero_v : (0 : R).v = 0 := rfl
@[simp] lemma R_add_a (x y : R) : (x + y).a = x.a + y.a := rfl
@[simp] lemma R_add_v (x y : R) : (x + y).v = x.v + y.v := rfl
@[simp] lemma R_neg_a (x : R) : (-x).a = -x.a := rfl
@[simp] lemma R_neg_v (x : R) : (-x).v = -x.v := rfl
@[simp] lemma R_sub_a (x y : R) : (x - y).a = x.a - y.a := sub_eq_add_neg _ _
@[simp] lemma R_sub_v (x y : R) : (x - y).v = x.v - y.v := sub_eq_add_neg _ _

instance instCommRingR : CommRing R where
  __ := instAddCommGroupR
  one := ⟨1, 0⟩
  mul x y := ⟨x.a * y.a, x.a • y.v + y.a • x.v⟩
  mul_assoc x y z := by
    apply R.ext
    · change (x.a * y.a) * z.a = x.a * (y.a * z.a); ring
    · change (x.a * y.a) • z.v + z.a • (x.a • y.v + y.a • x.v) =
        x.a • (y.a • z.v + z.a • y.v) + (y.a * z.a) • x.v
      simp only [smul_add, mul_smul]
      rw [smul_comm z.a x.a y.v, smul_comm z.a y.a x.v]
      abel
  one_mul x := by
    apply R.ext
    · change 1 * x.a = x.a; ring
    · change (1 : ℤ) • x.v + x.a • (0 : V) = x.v; simp
  mul_one x := by
    apply R.ext
    · change x.a * 1 = x.a; ring
    · change x.a • (0 : V) + (1 : ℤ) • x.v = x.v; simp
  left_distrib x y z := by
    apply R.ext
    · change x.a * (y.a + z.a) = x.a * y.a + x.a * z.a; ring
    · change x.a • (y.v + z.v) + (y.a + z.a) • x.v =
        (x.a • y.v + y.a • x.v) + (x.a • z.v + z.a • x.v)
      simp only [smul_add, add_smul]
      abel
  right_distrib x y z := by
    apply R.ext
    · change (x.a + y.a) * z.a = x.a * z.a + y.a * z.a; ring
    · change (x.a + y.a) • z.v + z.a • (x.v + y.v) =
        (x.a • z.v + z.a • x.v) + (y.a • z.v + z.a • y.v)
      simp only [smul_add, add_smul]
      abel
  zero_mul x := by
    apply R.ext
    · change 0 * x.a = 0; ring
    · change (0 : ℤ) • x.v + x.a • (0 : V) = 0; simp
  mul_zero x := by
    apply R.ext
    · change x.a * 0 = 0; ring
    · change x.a • (0 : V) + (0 : ℤ) • x.v = 0; simp
  mul_comm x y := by
    apply R.ext
    · change x.a * y.a = y.a * x.a; ring
    · change x.a • y.v + y.a • x.v = y.a • x.v + x.a • y.v; abel

@[simp] lemma R_mul_a (x y : R) : (x * y).a = x.a * y.a := rfl
@[simp] lemma R_mul_v (x y : R) : (x * y).v = x.a • y.v + y.a • x.v := rfl

-- Discrete topology on each `X α` and on `ℤ`, product topology on `V`, induced topology on `R`.
local instance instDiscreteX (α : I) : TopologicalSpace (X α) := ⊥
local instance instDiscreteTopX (α : I) : DiscreteTopology (X α) := ⟨rfl⟩
local instance instContAddX (α : I) : ContinuousAdd (X α) := ⟨continuous_of_discreteTopology⟩
local instance instContNegX (α : I) : ContinuousNeg (X α) := ⟨continuous_of_discreteTopology⟩
local instance instTopAddGroupX (α : I) : IsTopologicalAddGroup (X α) := ⟨⟩

local instance instTopV : TopologicalSpace V := Pi.topologicalSpace
local instance instTopAddGroupV : IsTopologicalAddGroup V := ⟨⟩
local instance instT2V : T2Space V := Pi.t2Space

def toProd (x : R) : ℤ × V := (x.a, x.v)

instance instTopR : TopologicalSpace R :=
  TopologicalSpace.induced toProd inferInstance

lemma isInducing_toProd : Topology.IsInducing toProd := ⟨rfl⟩

lemma continuous_a : Continuous (fun x : R => x.a) :=
  continuous_fst.comp isInducing_toProd.continuous

lemma continuous_v : Continuous (fun x : R => x.v) :=
  continuous_snd.comp isInducing_toProd.continuous

lemma continuous_v_eval (α : I) : Continuous (fun x : R => x.v α) :=
  (continuous_apply α).comp continuous_v

instance instT2R : T2Space R := by
  have hinj : Function.Injective toProd := by
    intro x y h
    exact R.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact (Topology.IsEmbedding.mk isInducing_toProd hinj).t2Space

instance instTopRingR : IsTopologicalRing R where
  continuous_add := by
    rw [isInducing_toProd.continuous_iff]
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_a.comp continuous_fst).add (continuous_a.comp continuous_snd)
    · exact (continuous_v.comp continuous_fst).add (continuous_v.comp continuous_snd)
  continuous_neg := by
    rw [isInducing_toProd.continuous_iff]
    exact Continuous.prodMk continuous_a.neg continuous_v.neg
  continuous_mul := by
    rw [isInducing_toProd.continuous_iff]
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_a.comp continuous_fst).mul (continuous_a.comp continuous_snd)
    · have hsmul : Continuous (fun p : ℤ × V => p.1 • p.2) := by
        rw [continuous_def]
        intro s hs
        have heq : (fun p : ℤ × V => p.1 • p.2) ⁻¹' s =
            ⋃ n : ℤ, ({n} : Set ℤ) ×ˢ ((fun v : V => n • v) ⁻¹' s) := by
          ext ⟨n, v⟩; simp
        rw [heq]
        refine isOpen_iUnion fun n => ?_
        exact (isOpen_discrete {n}).prod (hs.preimage (continuous_zsmul n))
      have h1 : Continuous (fun p : R × R => p.1.a • p.2.v) :=
        hsmul.comp ((continuous_a.comp continuous_fst).prodMk (continuous_v.comp continuous_snd))
      have h2 : Continuous (fun p : R × R => p.2.a • p.1.v) :=
        hsmul.comp ((continuous_a.comp continuous_snd).prodMk (continuous_v.comp continuous_fst))
      exact h1.add h2

/-- Basic open ideal `basicIdeal F = { x : R | x.a = 0 ∧ ∀ α ∈ F, x.v α = 0 }`. -/
def basicIdeal (F : Finset I) : Ideal R where
  carrier := { x : R | x.a = 0 ∧ ∀ α ∈ F, x.v α = 0 }
  zero_mem' := ⟨rfl, fun _ _ => rfl⟩
  add_mem' := fun hx hy => ⟨by simp [hx.1, hy.1], fun α hα => by simp [hx.2 α hα, hy.2 α hα]⟩
  smul_mem' := fun y x hx => by
    refine ⟨by simp [hx.1], fun α hα => ?_⟩
    change (y.a • x.v + x.a • y.v) α = 0
    simp [hx.1, hx.2 α hα]

lemma isOpen_basicIdeal (F : Finset I) : IsOpen (basicIdeal F : Set R) := by
  have heq : (basicIdeal F : Set R) =
      (fun x : R => x.a) ⁻¹' {0} ∩ ⋂ α ∈ F, (fun x : R => x.v α) ⁻¹' {0} := by
    ext x; simp [basicIdeal]
  rw [heq]
  exact ((isOpen_discrete {0}).preimage continuous_a).inter
    (F.finite_toSet.isOpen_biInter fun α _ => (isOpen_discrete {0}).preimage (continuous_v_eval α))

lemma hasBasis_nhds_zero :
    (𝓝 (0 : R)).HasBasis (fun _ : Finset I => True) (fun F => (basicIdeal F : Set R)) := by
  refine ⟨fun s => ?_⟩
  constructor
  · intro hs
    rw [isInducing_toProd.nhds_eq_comap, mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    change t ∈ 𝓝 ((0 : ℤ), (0 : V)) at ht
    rw [nhds_prod_eq, nhds_discrete, pure_prod] at ht
    rw [mem_map] at ht
    have ht' : (fun v : V => ((0 : ℤ), v)) ⁻¹' t ∈ 𝓝 (0 : V) := ht
    rw [nhds_pi, Filter.mem_pi'] at ht'
    obtain ⟨F, U, hU, hFU⟩ := ht'
    refine ⟨F, trivial, fun x hx => hts ?_⟩
    have hxU : x.v ∈ Set.pi (F : Set I) U := by
      intro α hα
      have h0 : (0 : X α) ∈ U α := mem_of_mem_nhds (hU α)
      simpa [hx.2 α hα] using h0
    have hmem : ((0 : ℤ), x.v) ∈ t := hFU hxU
    simpa [toProd, hx.1] using hmem
  · rintro ⟨F, _, hFs⟩
    exact mem_of_superset ((isOpen_basicIdeal F).mem_nhds (zero_mem (basicIdeal F))) hFs

instance instLinearTopR : IsLinearTopology R R where
  hasBasis_submodule' := hasBasis_nhds_zero.to_hasBasis
    (fun F _ => ⟨basicIdeal F, (isOpen_basicIdeal F).mem_nhds (zero_mem _), Subset.rfl⟩)
    (fun N hN => by
      obtain ⟨F, _, hFN⟩ := hasBasis_nhds_zero.mem_iff.mp hN
      exact ⟨F, trivial, hFN⟩)

/-- Every Cauchy filter on `R` (with its additive right uniformity) converges. -/
lemma R_complete : @CompleteSpace R (IsTopologicalAddGroup.rightUniformSpace R) := by
  let _ : UniformSpace R := IsTopologicalAddGroup.rightUniformSpace R
  refine ⟨fun {ℱ} hℱ => ?_⟩
  have hne : ℱ.NeBot := hℱ.1
  have hle : ℱ ×ˢ ℱ ≤ 𝓤 R := hℱ.2
  have hent : ∀ F : Finset I, { p : R × R | p.2 - p.1 ∈ basicIdeal F } ∈ 𝓤 R := by
    intro F
    have hmem : (basicIdeal F : Set R) ∈ 𝓝 (0 : R) :=
      (isOpen_basicIdeal F).mem_nhds (zero_mem _)
    have hpre : (fun p : R × R => p.2 + (-p.1)) ⁻¹' (basicIdeal F : Set R) ∈ 𝓤 R :=
      preimage_mem_comap hmem
    convert hpre using 1
    ext p
    simp [sub_eq_add_neg]
  -- Fix the `ℤ`-coordinate `a₀`.
  have hS0 : ∃ S ∈ ℱ, ∀ x ∈ S, ∀ y ∈ S, y - x ∈ basicIdeal ∅ := by
    have h := hle (hent ∅)
    rw [Filter.mem_prod_same_iff] at h
    obtain ⟨S, hS, hSS⟩ := h
    exact ⟨S, hS, fun x hx y hy => hSS (Set.mk_mem_prod hx hy)⟩
  obtain ⟨S₀, hS₀_mem, hS₀_diff⟩ := hS0
  obtain ⟨x₀, hx₀⟩ := hne.nonempty_of_mem hS₀_mem
  let a₀ : ℤ := x₀.a
  have ha₀_mem : { x : R | x.a = a₀ } ∈ ℱ := by
    refine mem_of_superset hS₀_mem fun y hy => ?_
    have hsub := (hS₀_diff x₀ hx₀ y hy).1
    exact sub_eq_zero.mp hsub
  -- Fix each `α`-coordinate `v₀ α`.
  have hSα : ∀ α : I, ∃ vα : X α, { x : R | x.v α = vα } ∈ ℱ := by
    intro α
    have h := hle (hent {α})
    rw [Filter.mem_prod_same_iff] at h
    obtain ⟨S, hS, hSS⟩ := h
    obtain ⟨xα, hxα⟩ := hne.nonempty_of_mem hS
    refine ⟨xα.v α, mem_of_superset hS fun y hy => ?_⟩
    have hsub := (hSS (Set.mk_mem_prod hxα hy)).2 α (Finset.mem_singleton_self α)
    exact sub_eq_zero.mp hsub
  let v₀ : V := fun α => (hSα α).choose
  have hv₀_mem : ∀ α : I, { x : R | x.v α = v₀ α } ∈ ℱ := fun α => (hSα α).choose_spec
  let limR : R := ⟨a₀, v₀⟩
  refine ⟨limR, ?_⟩
  -- Show `ℱ ≤ 𝓝 limR` using the neighborhood basis `{ y | y - limR ∈ basicIdeal F }`.
  have hnhds : ∀ F : Finset I, { y : R | y - limR ∈ basicIdeal F } ∈ ℱ := by
    intro F
    have h := hle (hent F)
    rw [Filter.mem_prod_same_iff] at h
    obtain ⟨S, hS, hSS⟩ := h
    obtain ⟨z, hz⟩ := hne.nonempty_of_mem hS
    have hz_a : z.a = a₀ := by
      obtain ⟨w, hwS, hwa⟩ := hne.nonempty_of_mem (Filter.inter_mem hS ha₀_mem)
      have hsub := (hSS (Set.mk_mem_prod hz hwS)).1
      have : w.a = z.a := sub_eq_zero.mp hsub
      exact this.symm.trans hwa
    have hz_v : ∀ α ∈ F, z.v α = v₀ α := by
      intro α hα
      obtain ⟨w, hwS, hwv⟩ := hne.nonempty_of_mem (Filter.inter_mem hS (hv₀_mem α))
      have hsub := (hSS (Set.mk_mem_prod hz hwS)).2 α hα
      have : w.v α = z.v α := sub_eq_zero.mp hsub
      exact this.symm.trans hwv
    refine mem_of_superset hS fun y hy => ?_
    have hyz := hSS (Set.mk_mem_prod hz hy)
    refine ⟨?_, fun α hα => ?_⟩
    · change y.a - a₀ = 0
      rw [← hz_a]
      exact hyz.1
    · change y.v α - v₀ α = 0
      rw [← hz_v α hα]
      exact hyz.2 α hα
  intro s hs
  have h0 : (fun y : R => y + limR) ⁻¹' s ∈ 𝓝 (0 : R) := by
    have hcont : Continuous (fun y : R => y + limR) := continuous_id.add continuous_const
    exact hcont.continuousAt.preimage_mem_nhds (by simpa [zero_add] using hs)
  obtain ⟨F, _, hFs⟩ := hasBasis_nhds_zero.mem_iff.mp h0
  refine mem_of_superset (hnhds F) fun y hy => ?_
  have := hFs hy
  simpa [sub_add_cancel] using this

/-- The closed ideal `J = {0} × W ⊆ R`. -/
def J : Ideal R where
  carrier := { x : R | x.a = 0 ∧ x.v ∈ W }
  zero_mem' := ⟨rfl, W.zero_mem⟩
  add_mem' := fun hx hy => ⟨by simp [hx.1, hy.1], W.add_mem hx.2 hy.2⟩
  smul_mem' := fun y x hx => by
    refine ⟨by simp [hx.1], ?_⟩
    change y.a • x.v + x.a • y.v ∈ W
    rw [hx.1, zero_smul, add_zero]
    exact W.zsmul_mem hx.2 y.a

lemma J_isClosed : IsClosed (J : Set R) := by
  have heq : (J : Set R) =
      (fun x : R => x.a) ⁻¹' {0} ∩
      ⋂ (α : I) (β : I) (h : α ≤ β),
        { x : R | rho α β h (x.v β) = x.v α } := by
    ext x
    simp [J, W]
  rw [heq]
  refine ((isClosed_discrete {0}).preimage continuous_a).inter ?_
  refine isClosed_iInter fun α => isClosed_iInter fun β => isClosed_iInter fun h => ?_
  exact isClosed_eq ((continuous_of_discreteTopology.comp (continuous_v_eval β)))
    (continuous_v_eval α)

/-- The net `netPt γ = (0, fun α => if α ≤ γ then c_{αγ} else 0)` in `R`. -/
noncomputable def netPt (γ : I) : R :=
  ⟨0, fun α => if h : α ≤ γ then cocyc α γ h else 0⟩

/-- `R ⧸ J` is not complete with respect to its canonical additive right uniformity. -/
lemma quotient_not_complete :
    ¬ @CompleteSpace (R ⧸ J) (IsTopologicalAddGroup.rightUniformSpace (R ⧸ J)) := by
  let _ : UniformSpace (R ⧸ J) := IsTopologicalAddGroup.rightUniformSpace (R ⧸ J)
  intro hcomp
  let q : R →+* R ⧸ J := Ideal.Quotient.mk J
  let ℱ : Filter (R ⧸ J) := Filter.map (fun γ : I => q (netPt γ)) Filter.atTop
  have hℱ_ne : ℱ.NeBot := Filter.map_neBot
  -- Step 1: Show `Cauchy ℱ`.
  have hℱ_cauchy : Cauchy ℱ := by
    refine ⟨hℱ_ne, ?_⟩
    intro U hU
    change U ∈ Filter.comap (fun p : (R ⧸ J) × (R ⧸ J) => p.2 + (-p.1)) (𝓝 (0 : R ⧸ J)) at hU
    rw [Filter.mem_comap] at hU
    obtain ⟨V', hV'_nhds, hV'_sub⟩ := hU
    have hq_cont : Continuous q := continuous_quot_mk
    have hpre : q ⁻¹' V' ∈ 𝓝 (0 : R) := by
      have h0 : V' ∈ 𝓝 (q 0) := by simpa [map_zero] using hV'_nhds
      exact hq_cont.continuousAt.preimage_mem_nhds h0
    obtain ⟨F, _, hF_sub⟩ := hasBasis_nhds_zero.mem_iff.mp hpre
    obtain ⟨γ₀, hγ₀⟩ := exists_finset_upper F
    rw [Filter.mem_prod_same_iff]
    refine ⟨q ∘ netPt '' Set.Ici γ₀, Filter.image_mem_map (Filter.Ici_mem_atTop γ₀), ?_⟩
    rintro ⟨p₁, p₂⟩ ⟨⟨γ₁, hγ₁, rfl⟩, ⟨γ₂, hγ₂, rfl⟩⟩
    apply hV'_sub
    change q (netPt γ₂) + (-q (netPt γ₁)) ∈ V'
    obtain ⟨w, hwW, hwγ₀⟩ := W_surj γ₀ (cocyc γ₀ γ₂ hγ₂ - cocyc γ₀ γ₁ hγ₁)
    let wR : R := ⟨0, w⟩
    have hwR_J : wR ∈ J := ⟨rfl, hwW⟩
    have hq_eq : q (netPt γ₂) + (-q (netPt γ₁)) = q (netPt γ₂ - netPt γ₁ - wR) := by
      have hw0 : q wR = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hwR_J
      rw [map_sub, map_sub, hw0, sub_zero, sub_eq_add_neg]
    rw [hq_eq]
    apply hF_sub
    refine ⟨by simp [netPt, wR], fun α hα => ?_⟩
    have hαγ₀ : α ≤ γ₀ := hγ₀ α hα
    have hαγ₁ : α ≤ γ₁ := le_trans hαγ₀ hγ₁
    have hαγ₂ : α ≤ γ₂ := le_trans hαγ₀ hγ₂
    change (netPt γ₂).v α - (netPt γ₁).v α - w α = 0
    simp only [netPt, dif_pos hαγ₁, dif_pos hαγ₂]
    have h1 : cocyc α γ₁ hαγ₁ = cocyc α γ₀ hαγ₀ + rho α γ₀ hαγ₀ (cocyc γ₀ γ₁ hγ₁) :=
      (cocyc_add α γ₀ γ₁ hαγ₀ hγ₁).symm
    have h2 : cocyc α γ₂ hαγ₂ = cocyc α γ₀ hαγ₀ + rho α γ₀ hαγ₀ (cocyc γ₀ γ₂ hγ₂) :=
      (cocyc_add α γ₀ γ₂ hαγ₀ hγ₂).symm
    have hwα : w α = rho α γ₀ hαγ₀ (cocyc γ₀ γ₂ hγ₂ - cocyc γ₀ γ₁ hγ₁) := by
      rw [← hwγ₀, hwW α γ₀ hαγ₀]
    rw [h1, h2, hwα, map_sub]
    abel
  -- Step 2: By completeness, `ℱ` converges to some `q yR`, yielding a coboundary for `cocyc`.
  obtain ⟨p, hp⟩ := hcomp.complete hℱ_cauchy
  obtain ⟨yR, rfl⟩ := Ideal.Quotient.mk_surjective p
  apply cocyc_not_coboundary
  refine ⟨yR.v, fun α β hαβ => ?_⟩
  let F : Finset I := {α, β}
  have hopen : IsOpen (q '' (basicIdeal F : Set R)) :=
    QuotientRing.isOpenMap_coe J _ (isOpen_basicIdeal F)
  have hmem0 : (0 : R ⧸ J) ∈ q '' (basicIdeal F : Set R) :=
    ⟨0, zero_mem (basicIdeal F), map_zero q⟩
  have hnhds_p : (fun z : R ⧸ J => z - q yR) ⁻¹' (q '' (basicIdeal F : Set R)) ∈ 𝓝 (q yR) := by
    have hcont : Continuous (fun z : R ⧸ J => z - q yR) := continuous_id.sub continuous_const
    have h0 : q yR - q yR = 0 := sub_self _
    have hpreopen : IsOpen ((fun z : R ⧸ J => z - q yR) ⁻¹' (q '' (basicIdeal F : Set R))) :=
      hopen.preimage hcont
    exact hpreopen.mem_nhds (by simpa [h0] using hmem0)
  have hmem_F : (fun γ : I => q (netPt γ)) ⁻¹'
      ((fun z : R ⧸ J => z - q yR) ⁻¹' (q '' (basicIdeal F : Set R))) ∈ Filter.atTop :=
    hp hnhds_p
  rw [Filter.mem_atTop_sets] at hmem_F
  obtain ⟨γ₀, hγ₀⟩ := hmem_F
  let γ := max γ₀ β
  have hγ_ge0 : γ₀ ≤ γ := le_max_left γ₀ β
  have hβγ : β ≤ γ := le_max_right γ₀ β
  have hαγ : α ≤ γ := le_trans hαβ hβγ
  obtain ⟨u, huF, huq⟩ := hγ₀ γ hγ_ge0
  have hdiff_J : netPt γ - yR - u ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change q (netPt γ - yR - u) = 0
    rw [map_sub, map_sub, huq, sub_self]
  let w : V := (netPt γ - yR - u).v
  have hwW : w ∈ W := hdiff_J.2
  have huα : u.v α = 0 := huF.2 α (by simp [F])
  have huβ : u.v β = 0 := huF.2 β (by simp [F])
  have hwα : w α = cocyc α γ hαγ - yR.v α := by
    change (netPt γ).v α - yR.v α - u.v α = _
    simp only [netPt, dif_pos hαγ, huα, sub_zero]
  have hwβ : w β = cocyc β γ hβγ - yR.v β := by
    change (netPt γ).v β - yR.v β - u.v β = _
    simp only [netPt, dif_pos hβγ, huβ, sub_zero]
  have hcompat : rho α β hαβ (w β) = w α := hwW α β hαβ
  rw [hwα, hwβ, map_sub] at hcompat
  have hcoc : cocyc α β hαβ + rho α β hαβ (cocyc β γ hβγ) = cocyc α γ hαγ :=
    cocyc_add α β γ hαβ hβγ
  have hstep : yR.v α - rho α β hαβ (yR.v β) = cocyc α γ hαγ - rho α β hαβ (cocyc β γ hβγ) := by
    have := congrArg (fun t => t + yR.v α - rho α β hαβ (cocyc β γ hβγ)) hcompat
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
  rw [hstep, ← hcoc, add_sub_cancel_right]

end OMA.P_mo_146467

theorem OMA.solution : type_of% @OMA.S_mo_146467.main := by
  exact ⟨OMA.P_mo_146467.R,
    OMA.P_mo_146467.instCommRingR,
    OMA.P_mo_146467.instTopR,
    OMA.P_mo_146467.instTopRingR,
    OMA.P_mo_146467.instLinearTopR,
    OMA.P_mo_146467.instT2R,
    OMA.P_mo_146467.J,
    OMA.P_mo_146467.R_complete,
    OMA.P_mo_146467.J_isClosed,
    OMA.P_mo_146467.quotient_not_complete⟩
