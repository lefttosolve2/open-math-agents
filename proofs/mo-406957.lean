import OMAStatements.S_mo_406957
import Mathlib

/-!
# Disproof of MathOverflow 406957

MathOverflow 406957 asks whether a bi-sorted set/class theory extending ZF with class
extensionality, impredicative class comprehension, and the Internalization schema (for every
pair of infinite sets `x, y` and every `n`, there is a class injection `J : x ↣ y` whose
iterated images `J_k `` s` of every set `s` are sets for `1 ≤ k ≤ n`) is inconsistent.

We disprove inconsistency by explicitly constructing a model of `internalizationTheory`:
1. `ZFSet.{0}` models `zfTheory` together with powerset-closed transitive envelopes, internal
   injections from countable sets into infinite sets, iterated set images, and `k`-truncations,
   and (via Downward Löwenheim-Skolem and Mostowski collapse) countable transitive elementary
   copies `(B, x')` of every transitive `(A, x)`.
2. Iterating a simultaneous compactness + Downward Löwenheim-Skolem step along an `ω`-chain and
   taking the Tarski-Vaught direct limit yields a countable model `M ≡ ZFSet.{0}` in which every
   transitive `(A, x)` has a countable transitive elementary copy `(B, x')` in `M`, and every
   partial elementary equivalence between `A` and `B` extends by one element.
3. Countable back-and-forth gives an external isomorphism `τ : (A_M, ∈_M, x) ≃ (B_M, ∈_M, x')`.
4. The full class expansion `ClassModel M := { carrier : Set M }` satisfies all axioms of
   `internalizationTheory`: for any infinite `x, y ∈ M`, composing `τ ↾ x` with an internal set
   injection `h : x' ↣ y` produces a single class injection `J : x ↣ y` whose iterated images
   `J_k `` s` are sets for all `k ≥ 1` simultaneously via internal `k`-truncations in `A`.
-/

namespace OMA.P_mo_406957

open FirstOrder Language OMA.S_mo_406957

private def emptyEnv {M : Type*} : Empty → M := Empty.elim
private def emptyFin {M : Type*} : Fin 0 → M := Fin.elim0

private lemma realize_sentence_set {M : Type*} [setLang.Structure M] (σ : setLang.Sentence) :
    (M ⊨ σ) ↔ @BoundedFormula.Realize setLang M _ Empty 0 σ emptyEnv emptyFin := by
  change @BoundedFormula.Realize setLang M _ Empty 0 σ default default ↔ _
  have h1 : (default : Empty → M) = emptyEnv := Subsingleton.elim _ _
  have h2 : (default : Fin 0 → M) = emptyFin := Subsingleton.elim _ _
  rw [h1, h2]

private lemma realize_sentence_cls {M : Type*} [classLang.Structure M] (σ : classLang.Sentence) :
    (M ⊨ σ) ↔ @BoundedFormula.Realize classLang M _ Empty 0 σ emptyEnv emptyFin := by
  change @BoundedFormula.Realize classLang M _ Empty 0 σ default default ↔ _
  have h1 : (default : Empty → M) = emptyEnv := Subsingleton.elim _ _
  have h2 : (default : Fin 0 → M) = emptyFin := Subsingleton.elim _ _
  rw [h1, h2]

@[simp] private lemma snoc_emptyFin {α : Type*} (a : α) :
    Fin.snoc (emptyFin : Fin 0 → α) a = ![a] := by funext i; fin_cases i; rfl
@[simp] private lemma snoc_vec1 {α : Type*} (a b : α) :
    Fin.snoc ![a] b = ![a, b] := by funext i; fin_cases i <;> rfl
@[simp] private lemma snoc_vec2 {α : Type*} (a b c : α) :
    Fin.snoc ![a, b] c = ![a, b, c] := by funext i; fin_cases i <;> rfl
@[simp] private lemma snoc_vec3 {α : Type*} (a b c d : α) :
    Fin.snoc ![a, b, c] d = ![a, b, c, d] := by funext i; fin_cases i <;> rfl
@[simp] private lemma snoc_vec4 {α : Type*} (a b c d e : α) :
    Fin.snoc ![a, b, c, d] e = ![a, b, c, d, e] := by funext i; fin_cases i <;> rfl
@[simp] private lemma snoc_vec5 {α : Type*} (a b c d e f : α) :
    Fin.snoc ![a, b, c, d, e] f = ![a, b, c, d, e, f] := by funext i; fin_cases i <;> rfl

/-! ### Section 1: Realization helpers for `setLang` and `classLang` -/

private lemma snoc_comp_shiftMap {α : Type*} {n m : ℕ} (σ : Fin n → Fin m)
    (xs : Fin m → α) (a : α) :
    (Fin.snoc xs a) ∘ (shiftMap σ) = Fin.snoc (xs ∘ σ) a := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [shiftMap, Function.comp]
  · intro j
    simp [shiftMap, Function.comp]

private lemma realize_mapSetTerm {M : Type*} [setLang.Structure M] {n m : ℕ}
    (σ : Fin n → Fin m) (t : setLang.Term (Empty ⊕ Fin n)) (v : Empty → M) (xs : Fin m → M) :
    Term.realize (Sum.elim v xs) (mapSetTerm σ t) =
      Term.realize (Sum.elim v (xs ∘ σ)) t := by
  cases t with
  | var u =>
    cases u with
    | inl e => exact Empty.elim e
    | inr i => rfl
  | func f _ => exact Empty.elim f

private lemma realize_mapBdSet {M : Type*} [setLang.Structure M] {n m : ℕ}
    (σ : Fin n → Fin m) (φ : setLang.BoundedFormula Empty n) (v : Empty → M) (xs : Fin m → M) :
    (mapBdSet σ φ).Realize v xs ↔ φ.Realize v (xs ∘ σ) := by
  induction φ generalizing m with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [mapBdSet, BoundedFormula.Realize, realize_mapSetTerm]
  | rel r ts =>
    simp only [mapBdSet, BoundedFormula.Realize]
    have h : (fun i => Term.realize (Sum.elim v xs) (mapSetTerm σ (ts i))) =
        (fun i => Term.realize (Sum.elim v (xs ∘ σ)) (ts i)) := by
      funext i; exact realize_mapSetTerm σ (ts i) v xs
    rw [h]
  | imp φ ψ ih₁ ih₂ =>
    simp [mapBdSet, BoundedFormula.realize_imp, ih₁, ih₂]
  | all φ ih =>
    simp only [mapBdSet, BoundedFormula.realize_all]
    constructor <;> intro h a
    · have ha := (ih (shiftMap σ) (Fin.snoc xs a)).mp (h a)
      rwa [snoc_comp_shiftMap] at ha
    · apply (ih (shiftMap σ) (Fin.snoc xs a)).mpr
      rw [snoc_comp_shiftMap]
      exact h a

private lemma realize_mapClsTerm {M : Type*} [classLang.Structure M] {n m : ℕ}
    (σ : Fin n → Fin m) (t : classLang.Term (Empty ⊕ Fin n)) (v : Empty → M) (xs : Fin m → M) :
    Term.realize (Sum.elim v xs) (mapClsTerm σ t) =
      Term.realize (Sum.elim v (xs ∘ σ)) t := by
  cases t with
  | var u =>
    cases u with
    | inl e => exact Empty.elim e
    | inr i => rfl
  | func f _ => exact Empty.elim f

private lemma realize_mapBdCls {M : Type*} [classLang.Structure M] {n m : ℕ}
    (σ : Fin n → Fin m) (φ : classLang.BoundedFormula Empty n) (v : Empty → M) (xs : Fin m → M) :
    (mapBdCls σ φ).Realize v xs ↔ φ.Realize v (xs ∘ σ) := by
  induction φ generalizing m with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [mapBdCls, BoundedFormula.Realize, realize_mapClsTerm]
  | rel r ts =>
    simp only [mapBdCls, BoundedFormula.Realize]
    have h : (fun i => Term.realize (Sum.elim v xs) (mapClsTerm σ (ts i))) =
        (fun i => Term.realize (Sum.elim v (xs ∘ σ)) (ts i)) := by
      funext i; exact realize_mapClsTerm σ (ts i) v xs
    rw [h]
  | imp φ ψ ih₁ ih₂ =>
    simp [mapBdCls, BoundedFormula.realize_imp, ih₁, ih₂]
  | all φ ih =>
    simp only [mapBdCls, BoundedFormula.realize_all]
    constructor <;> intro h a
    · have ha := (ih (shiftMap σ) (Fin.snoc xs a)).mp (h a)
      rwa [snoc_comp_shiftMap] at ha
    · apply (ih (shiftMap σ) (Fin.snoc xs a)).mpr
      rw [snoc_comp_shiftMap]
      exact h a

private lemma realize_closeAllSet {M : Type*} [setLang.Structure M] :
    ∀ (k : ℕ) (φ : setLang.BoundedFormula Empty k),
      M ⊨ closeAllSet k φ ↔ ∀ xs : Fin k → M, φ.Realize emptyEnv xs
  | 0, φ => by
    rw [realize_sentence_set]
    constructor
    · intro h xs
      have hxs : xs = emptyFin := Subsingleton.elim _ _
      rw [hxs]; exact h
    · intro h; exact h emptyFin
  | k + 1, φ => by
    rw [closeAllSet, realize_closeAllSet k (∀' φ)]
    constructor
    · intro h xs
      have := (BoundedFormula.realize_all.mp (h (Fin.init xs))) (xs (Fin.last k))
      rwa [Fin.snoc_init_self] at this
    · intro h xs
      rw [BoundedFormula.realize_all]
      intro a
      exact h (Fin.snoc xs a)

private lemma realize_closeAllCls {M : Type*} [classLang.Structure M] :
    ∀ (k : ℕ) (φ : classLang.BoundedFormula Empty k),
      M ⊨ closeAllCls k φ ↔ ∀ xs : Fin k → M, φ.Realize emptyEnv xs
  | 0, φ => by
    rw [realize_sentence_cls]
    constructor
    · intro h xs
      have hxs : xs = emptyFin := Subsingleton.elim _ _
      rw [hxs]; exact h
    · intro h; exact h emptyFin
  | k + 1, φ => by
    rw [closeAllCls, realize_closeAllCls k (∀' φ)]
    constructor
    · intro h xs
      have := (BoundedFormula.realize_all.mp (h (Fin.init xs))) (xs (Fin.last k))
      rwa [Fin.snoc_init_self] at this
    · intro h xs
      rw [BoundedFormula.realize_all]
      intro a
      exact h (Fin.snoc xs a)

private def memOf {M : Type*} [setLang.Structure M] (a b : M) : Prop :=
  @Structure.RelMap setLang M _ 2 SetRel.mem ![a, b]

private lemma realize_sMem {M : Type*} [setLang.Structure M] {n : ℕ}
    (i j : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (sMem (sBd i) (sBd j)).Realize v xs ↔ memOf (xs i) (xs j) := by
  change @Structure.RelMap setLang M _ 2 SetRel.mem
    (fun k => Term.realize (Sum.elim v xs) (![sBd i, sBd j] k)) ↔ memOf (xs i) (xs j)
  have h : (fun k => Term.realize (Sum.elim v xs) (![sBd i, sBd j] k)) = ![xs i, xs j] := by
    funext k; fin_cases k <;> rfl
  rw [h]; rfl

private lemma realize_sEq {M : Type*} [setLang.Structure M] {n : ℕ}
    (i j : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (sBd i =' sBd j).Realize v xs ↔ xs i = xs j := by
  simp [sBd, BoundedFormula.realize_bdEqual]

/-! ### Section 2: `ZFSet.{0}` as a `setLang.Structure` and its first-order theory -/

private local instance instSetLangZFSet : setLang.Structure ZFSet.{0} where
  funMap := fun {_} f _ => Empty.elim f
  RelMap := fun {_} r xs => match r with | SetRel.mem => xs 0 ∈ xs 1

private lemma memOf_zfset (a b : ZFSet.{0}) : memOf a b ↔ a ∈ b := Iff.rfl

private def natZF : ℕ → ZFSet.{0}
  | 0 => ∅
  | n + 1 => insert (natZF n) (natZF n)

private noncomputable def omegaZF : ZFSet.{0} := ZFSet.range natZF

private lemma natZF_mem_omegaZF (n : ℕ) : natZF n ∈ omegaZF :=
  ZFSet.mem_range.mpr ⟨n, rfl⟩

private lemma mem_natZF_iff (n : ℕ) (z : ZFSet.{0}) :
    z ∈ natZF n ↔ ∃ k < n, z = natZF k := by
  induction n with
  | zero => simp [natZF, ZFSet.notMem_empty]
  | succ n ih =>
    simp only [natZF, ZFSet.mem_insert_iff, ih]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
      · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact Or.inr ⟨k, hlt, rfl⟩
      · exact Or.inl rfl

private lemma natZF_injective : Function.Injective natZF := by
  intro m n h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : natZF m ∈ natZF n := (mem_natZF_iff n (natZF m)).mpr ⟨m, hlt, rfl⟩
    rw [← h] at hmem
    exact ZFSet.mem_irrefl _ hmem
  · have hmem : natZF n ∈ natZF m := (mem_natZF_iff m (natZF n)).mpr ⟨n, hgt, rfl⟩
    rw [h] at hmem
    exact ZFSet.mem_irrefl _ hmem

private lemma zfset_models_zfTheory : ZFSet.{0} ⊨ zfTheory := by
  rw [Theory.model_iff]
  intro σ hσ
  rcases hσ with (hbasic | ⟨k, φ, rfl⟩) | ⟨k, φ, rfl⟩
  · rcases hbasic with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- zfExt
      rw [realize_sentence_set]
      simp only [zfExt, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        BoundedFormula.realize_iff, realize_sMem, realize_sEq, memOf_zfset]
      intro x y h
      exact ZFSet.ext fun z => by simpa using h z
    · -- zfEmpty
      rw [realize_sentence_set]
      simp only [zfEmpty, BoundedFormula.realize_ex, BoundedFormula.realize_all,
        BoundedFormula.realize_not, realize_sMem, memOf_zfset]
      exact ⟨∅, fun z => by simp [ZFSet.notMem_empty]⟩
    · -- zfPairing
      rw [realize_sentence_set]; simp only [zfPairing, BoundedFormula.realize_all,
        BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
        realize_sMem, realize_sEq, memOf_zfset]
      intro x y
      exact ⟨{x, y}, fun z => by simp⟩
    · -- zfUnion
      rw [realize_sentence_set]
      simp only [zfUnion, BoundedFormula.realize_all, BoundedFormula.realize_ex,
        BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_sMem, memOf_zfset]
      intro x
      exact ⟨x.sUnion, fun z => by simp [ZFSet.mem_sUnion]⟩
    · -- zfPowerSet
      rw [realize_sentence_set]; simp only [zfPowerSet, BoundedFormula.realize_all,
        BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_imp,
        realize_sMem, memOf_zfset]
      intro x
      exact ⟨x.powerset, fun z => by simp [ZFSet.mem_powerset, ZFSet.subset_def]⟩
    · -- zfInfinity
      rw [realize_sentence_set]; simp only [zfInfinity, BoundedFormula.realize_ex,
        BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_not,
        BoundedFormula.realize_imp, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
        realize_sMem, realize_sEq, memOf_zfset]
      refine ⟨omegaZF, ⟨∅, by simpa [natZF] using natZF_mem_omegaZF 0,
        fun z => by simp [ZFSet.notMem_empty]⟩, ?_⟩
      intro w hw
      have hw' : w ∈ omegaZF := by simpa using hw
      rcases ZFSet.mem_range.mp hw' with ⟨n, rfl⟩
      refine ⟨natZF (n + 1), by simpa using natZF_mem_omegaZF (n + 1), fun z => ?_⟩
      simp [natZF, ZFSet.mem_insert_iff, or_comm]
    · -- zfFoundation
      rw [realize_sentence_set]; simp only [zfFoundation, BoundedFormula.realize_all,
        BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        BoundedFormula.realize_not, realize_sMem, memOf_zfset]
      intro x ⟨w, hw⟩
      have hw' : w ∈ x := by simpa using hw
      obtain ⟨y, hyx, hmin⟩ := ZFSet.mem_wf.has_min {y : ZFSet.{0} | y ∈ x} ⟨w, hw'⟩
      refine ⟨y, by simpa using hyx, fun z h => ?_⟩
      have h1 : z ∈ y := by simpa using h.1
      have h2 : z ∈ x := by simpa using h.2
      exact hmin z h2 h1
  · -- zfSeparation
    rw [zfSeparation, realize_closeAllSet]
    intro ps
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex,
      BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_sMem, memOf_zfset,
      realize_mapBdSet]
    intro x
    refine ⟨ZFSet.sep (fun y => φ.Realize emptyEnv (Fin.snoc ps y)) x, ?_⟩
    intro y
    have hcomp : (Fin.snoc (Fin.snoc (Fin.snoc ps x)
        (ZFSet.sep (fun y => φ.Realize emptyEnv (Fin.snoc ps y)) x)) y) ∘
        (Fin.snoc (fun i : Fin k => Fin.castAdd 3 i) (Fin.last (k + 2))) = Fin.snoc ps y := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [Function.comp]
      · intro j
        simp only [Function.comp, Fin.snoc_castSucc]
        have h1 : (Fin.castAdd 3 j : Fin (k + 3)) =
            Fin.castSucc (Fin.castSucc (Fin.castSucc j)) := by ext; rfl
        rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    simp [hcomp, ZFSet.mem_sep]
  · -- zfReplacement
    rw [zfReplacement, realize_closeAllSet]
    intro ps
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_iff,
      realize_sMem, realize_sEq, memOf_zfset, realize_mapBdSet]
    intro x hfun
    have hfun' : ∀ u : ZFSet.{0}, u ∈ x →
        ∃ v : ZFSet.{0}, φ.Realize emptyEnv (Fin.snoc (Fin.snoc ps u) v) ∧
          ∀ w : ZFSet.{0}, φ.Realize emptyEnv (Fin.snoc (Fin.snoc ps u) w) → w = v := by
      intro u hu
      have h1 := hfun u (by simpa using hu)
      rcases h1 with ⟨v, hv, huniq⟩
      have hc3 : (Fin.snoc (Fin.snoc (Fin.snoc ps x) u) v) ∘
          (Fin.snoc (Fin.snoc (fun i : Fin k => Fin.castAdd 3 i)
            (Fin.castSucc (Fin.last (k + 1)))) (Fin.last (k + 2))) =
          Fin.snoc (Fin.snoc ps u) v := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Function.comp]
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · simp [Function.comp]
          · intro l
            simp only [Function.comp, Fin.snoc_castSucc]
            have hl : (Fin.castAdd 3 l : Fin (k + 3)) =
                Fin.castSucc (Fin.castSucc (Fin.castSucc l)) := by ext; rfl
            rw [hl, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      rw [hc3] at hv
      refine ⟨v, hv, fun w hw => ?_⟩
      have hc4 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) u) v) w) ∘
          (Fin.snoc (Fin.snoc (fun i : Fin k => Fin.castAdd 4 i)
            (Fin.castSucc (Fin.castSucc (Fin.last (k + 1))))) (Fin.last (k + 3))) =
          Fin.snoc (Fin.snoc ps u) w := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Function.comp]
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · simp [Function.comp]
          · intro l
            simp only [Function.comp, Fin.snoc_castSucc]
            have hl : (Fin.castAdd 4 l : Fin (k + 4)) =
                Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc l))) := by ext; rfl
            rw [hl, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      have hres := huniq w (by rwa [hc4])
      simpa using hres
    let f : {u : ZFSet.{0} // u ∈ x} → ZFSet.{0} := fun u => Classical.choose (hfun' u.1 u.2)
    refine ⟨ZFSet.range f, fun v => ?_⟩
    simp only [Fin.snoc_last, Fin.snoc_castSucc, ZFSet.mem_range]
    have hc4' : ∀ w : ZFSet.{0},
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) (ZFSet.range f)) v) w) ∘
          (Fin.snoc (Fin.snoc (fun i : Fin k => Fin.castAdd 4 i) (Fin.last (k + 3)))
            (Fin.castSucc (Fin.last (k + 2)))) =
        Fin.snoc (Fin.snoc ps w) v := by
      intro w; funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [Function.comp]
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp [Function.comp]
        · intro l
          simp only [Function.comp, Fin.snoc_castSucc]
          have hl : (Fin.castAdd 4 l : Fin (k + 4)) =
              Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc l))) := by ext; rfl
          rw [hl, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    constructor
    · rintro ⟨⟨u, hu⟩, rfl⟩
      refine ⟨u, hu, ?_⟩
      rw [hc4']
      exact (Classical.choose_spec (hfun' u hu)).1
    · rintro ⟨u, hu, hφ⟩
      rw [hc4'] at hφ
      refine ⟨⟨u, hu⟩, ?_⟩
      exact ((Classical.choose_spec (hfun' u hu)).2 v hφ).symm

/-! ### Pure `setLang` counterparts of key predicates -/

private def sIsTrans : setLang.BoundedFormula Empty 1 :=
  ∀' (sMem (sBd 1) (sBd 0) ⟹ ∀' (sMem (sBd 2) (sBd 1) ⟹ sMem (sBd 2) (sBd 0)))

private def sIsPowClosed : setLang.BoundedFormula Empty 1 :=
  ∀' (sMem (sBd 1) (sBd 0) ⟹
    ∃' (sMem (sBd 2) (sBd 0) ⊓
      ∀' (sMem (sBd 3) (sBd 2) ⇔ ∀' (sMem (sBd 4) (sBd 3) ⟹ sMem (sBd 4) (sBd 1)))))

private def sExistsClosedTrans : setLang.Sentence :=
  ∀' (∃' (mapBdSet ![1] sIsTrans ⊓ sMem (sBd 0) (sBd 1) ⊓ mapBdSet ![1] sIsPowClosed))

private def sIsEmpty : setLang.BoundedFormula Empty 1 :=
  ∀' (∼(sMem (sBd 1) (sBd 0)))

private def sIsSucc : setLang.BoundedFormula Empty 2 :=
  ∀' (sMem (sBd 2) (sBd 1) ⇔ (sMem (sBd 2) (sBd 0) ⊔ sBd 2 =' sBd 0))

private def sIsInductive : setLang.BoundedFormula Empty 1 :=
  (∃' (sMem (sBd 1) (sBd 0) ⊓ mapBdSet ![1] sIsEmpty)) ⊓
    ∀' (sMem (sBd 1) (sBd 0) ⟹ ∃' (sMem (sBd 2) (sBd 0) ⊓ mapBdSet ![1, 2] sIsSucc))

private def sIsOmega : setLang.BoundedFormula Empty 1 :=
  sIsInductive ⊓
    ∀' (mapBdSet ![1] sIsInductive ⟹ ∀' (sMem (sBd 2) (sBd 0) ⟹ sMem (sBd 2) (sBd 1)))

private def sIsPair : setLang.BoundedFormula Empty 3 :=
  ∃' ((∀' (sMem (sBd 4) (sBd 3) ⇔ sBd 4 =' sBd 1)) ⊓
    ∃' ((∀' (sMem (sBd 5) (sBd 4) ⇔ (sBd 5 =' sBd 1 ⊔ sBd 5 =' sBd 2))) ⊓
      (∀' (sMem (sBd 5) (sBd 0) ⇔ (sBd 5 =' sBd 3 ⊔ sBd 5 =' sBd 4)))))

private def sMemPair : setLang.BoundedFormula Empty 3 :=
  ∃' (sMem (sBd 3) (sBd 0) ⊓ mapBdSet ![3, 1, 2] sIsPair)

private def sIsInjection : setLang.BoundedFormula Empty 3 :=
  (∀' (sMem (sBd 3) (sBd 0) ⟹
    ∃' (sMem (sBd 4) (sBd 1) ⊓
      ∃' (sMem (sBd 5) (sBd 2) ⊓ mapBdSet ![3, 4, 5] sIsPair)))) ⊓
  (∀' (sMem (sBd 3) (sBd 1) ⟹
    ∃' (sMem (sBd 4) (sBd 2) ⊓ mapBdSet ![0, 3, 4] sMemPair ⊓
      ∀' (mapBdSet ![0, 3, 5] sMemPair ⟹ sBd 5 =' sBd 4)))) ⊓
  (∀' ∀' ∀'
    (mapBdSet ![0, 3, 5] sMemPair ⟹ mapBdSet ![0, 4, 5] sMemPair ⟹ sBd 3 =' sBd 4))

private def sIsInfinite : setLang.BoundedFormula Empty 1 :=
  ∀' (mapBdSet ![1] sIsOmega ⟹
    ∼(∃' (sMem (sBd 2) (sBd 1) ⊓ ∃' (mapBdSet ![3, 0, 2] sIsInjection))))

private def sIsCountable : setLang.BoundedFormula Empty 1 :=
  ∃' (mapBdSet ![1] sIsOmega ⊓ ∃' (mapBdSet ![2, 0, 1] sIsInjection))

private def sCountableToInfiniteInj : setLang.Sentence :=
  ∀' ∀' ∀'
    (mapBdSet ![0] sIsTrans ⟹ mapBdSet ![0] sIsCountable ⟹ sMem (sBd 1) (sBd 0) ⟹
      mapBdSet ![2] sIsInfinite ⟹ ∃' (mapBdSet ![3, 1, 2] sIsInjection))

private def sIsImageN : ℕ → setLang.BoundedFormula Empty 3
  | 0 => sMemPair
  | n + 1 =>
      ∀' (sMem (sBd 3) (sBd 2) ⇔
        ∃' (sMem (sBd 4) (sBd 1) ⊓ mapBdSet ![0, 4, 3] (sIsImageN n)))

private def sExistsImageN (k : ℕ) : setLang.Sentence :=
  ∀' ∀' ∀' (mapBdSet ![0, 1, 2] sIsInjection ⟹ ∀' (∃' (mapBdSet ![0, 3, 4] (sIsImageN (k + 1)))))

private def sIsTrunc : ℕ → setLang.BoundedFormula Empty 3
  | 0 => ∀' (sMem (sBd 3) (sBd 2) ⇔ (sMem (sBd 3) (sBd 1) ⊓ sMem (sBd 3) (sBd 0)))
  | n + 1 =>
      ∀' (sMem (sBd 3) (sBd 2) ⇔
        ∃' (sMem (sBd 4) (sBd 1) ⊓ mapBdSet ![0, 4, 3] (sIsTrunc n)))

private def sExistsTrunc (n : ℕ) : setLang.Sentence :=
  ∀' ∀' (mapBdSet ![1] sIsTrans ⟹ sMem (sBd 0) (sBd 1) ⟹ mapBdSet ![1] sIsPowClosed ⟹
    ∀' (∃' (sMem (sBd 3) (sBd 1) ⊓ mapBdSet ![0, 2, 3] (sIsTrunc n))))

/-- Relativize a `setLang` formula with `m` free vars to a set parameter `A` at index `0`. -/
private def shiftTerm1 {m : ℕ} :
    setLang.Term (Empty ⊕ Fin m) → setLang.Term (Empty ⊕ Fin (m + 1))
  | .var (Sum.inl e) => Empty.elim e
  | .var (Sum.inr i) => .var (Sum.inr i.succ)
  | .func f _ => Empty.elim f

private def sRelativizeTo : {m : ℕ} → setLang.BoundedFormula Empty m →
    setLang.BoundedFormula Empty (m + 1)
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (shiftTerm1 t₁) (shiftTerm1 t₂)
  | _, .rel r ts => .rel r (fun i => shiftTerm1 (ts i))
  | _, .imp φ ψ => (sRelativizeTo φ) ⟹ (sRelativizeTo ψ)
  | m, .all φ => ∀' (sMem (sBd (Fin.last (m + 1))) (sBd 0) ⟹ sRelativizeTo φ)

private lemma sRelativizeTo_bot {m : ℕ} :
    sRelativizeTo (⊥ : setLang.BoundedFormula Empty m) = ⊥ := rfl

private lemma sRelativizeTo_not {m : ℕ} (φ : setLang.BoundedFormula Empty m) :
    sRelativizeTo (∼φ) = ∼(sRelativizeTo φ) := rfl

private lemma sRelativizeTo_inf {m : ℕ} (φ ψ : setLang.BoundedFormula Empty m) :
    sRelativizeTo (φ ⊓ ψ) = sRelativizeTo φ ⊓ sRelativizeTo ψ := rfl

private abbrev subStruct {M : Type*} [setLang.Structure M] (A : M) :
    setLang.Structure {u : M // memOf u A} where
  funMap := fun {_} f _ => Empty.elim f
  RelMap := fun {_} r xs => match r with | SetRel.mem => memOf (xs 0).1 (xs 1).1

private lemma realize_sRelativizeTo {M : Type*} [setLang.Structure M] (A : M) :
    ∀ {m : ℕ} (φ : setLang.BoundedFormula Empty m) (xs : Fin m → {u : M // memOf u A}),
      (sRelativizeTo φ).Realize emptyEnv (Fin.cons A (fun i => (xs i).1)) ↔
        @BoundedFormula.Realize setLang {u : M // memOf u A} (subStruct A) Empty m φ
          emptyEnv xs
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, xs => by
    cases t₁ with
    | func f _ => exact Empty.elim f
    | var v₁ =>
      cases v₁ with
      | inl e => exact Empty.elim e
      | inr i₁ =>
        cases t₂ with
        | func f _ => exact Empty.elim f
        | var v₂ =>
          cases v₂ with
          | inl e => exact Empty.elim e
          | inr i₂ =>
            exact Subtype.ext_iff.symm
  | _, .rel SetRel.mem ts, xs => by
    have h0 : Term.realize (Sum.elim emptyEnv (Fin.cons A (fun i => (xs i).1)))
        (shiftTerm1 (ts 0)) =
        (@Term.realize setLang {u : M // memOf u A} (subStruct A) _
          (Sum.elim emptyEnv xs) (ts 0)).1 := by
      cases h : ts 0 with
      | func f _ => exact Empty.elim f
      | var v =>
        cases v with
        | inl e => exact Empty.elim e
        | inr i => rfl
    have h1 : Term.realize (Sum.elim emptyEnv (Fin.cons A (fun i => (xs i).1)))
        (shiftTerm1 (ts 1)) =
        (@Term.realize setLang {u : M // memOf u A} (subStruct A) _
          (Sum.elim emptyEnv xs) (ts 1)).1 := by
      cases h : ts 1 with
      | func f _ => exact Empty.elim f
      | var v =>
        cases v with
        | inl e => exact Empty.elim e
        | inr i => rfl
    simp only [sRelativizeTo, BoundedFormula.Realize, memOf]
    have hfun : (fun i : Fin 2 =>
        Term.realize (Sum.elim emptyEnv (Fin.cons A (fun j => (xs j).1)))
          (shiftTerm1 (ts i))) =
        ![(@Term.realize setLang {u : M // memOf u A} (subStruct A) _
            (Sum.elim emptyEnv xs) (ts 0)).1,
          (@Term.realize setLang {u : M // memOf u A} (subStruct A) _
            (Sum.elim emptyEnv xs) (ts 1)).1] := by
      funext i; fin_cases i
      · exact h0
      · exact h1
    rw [hfun]; rfl
  | _, .imp φ ψ, xs => by
    simp only [sRelativizeTo, BoundedFormula.realize_imp]
    rw [realize_sRelativizeTo A φ xs, realize_sRelativizeTo A ψ xs]
  | m, .all φ, xs => by
    simp only [sRelativizeTo, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_sMem]
    constructor
    · intro h a
      let ys : Fin (m + 1) → M := Fin.cons A (fun i => (xs i).1)
      have ha : memOf (@Fin.snoc (m + 1) (fun _ => M) ys a.1 (Fin.last (m + 1)))
          (@Fin.snoc (m + 1) (fun _ => M) ys a.1 0) := by
        simpa [ys] using a.2
      have h2 := h a.1 ha
      let xs' : Fin (m + 1) → {u : M // memOf u A} := Fin.snoc xs a
      have hsnoc : @Fin.snoc (m + 1) (fun _ => M) (Fin.cons A (fun i => (xs i).1)) a.1 =
          @Fin.cons (m + 1) (fun _ => M) A (fun i => (xs' i).1) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · simp [xs']
          · intro l
            have hl : l.castSucc.succ = l.succ.castSucc := rfl
            rw [hl, Fin.snoc_castSucc]
            simp [xs']
      rw [hsnoc] at h2
      exact (realize_sRelativizeTo A φ (Fin.snoc xs a)).mp h2
    · intro h a ha
      have ha' : memOf a A := by simpa using ha
      let xs' : Fin (m + 1) → {u : M // memOf u A} := Fin.snoc xs ⟨a, ha'⟩
      have h2 := (realize_sRelativizeTo A φ xs').mpr (h ⟨a, ha'⟩)
      have hsnoc : @Fin.snoc (m + 1) (fun _ => M) (Fin.cons A (fun i => (xs i).1)) a =
          @Fin.cons (m + 1) (fun _ => M) A (fun i => (xs' i).1) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · simp [xs']
          · intro l
            have hl : l.castSucc.succ = l.succ.castSucc := rfl
            rw [hl, Fin.snoc_castSucc]
            simp [xs']
      rwa [hsnoc]

/-! ### Verifying the auxiliary `setLang` sentences in `ZFSet.{0}` -/

private lemma zfset_realize_sIsTrans (A : ZFSet.{0}) :
    sIsTrans.Realize emptyEnv ![A] ↔ A.IsTransitive := by
  simp only [sIsTrans, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_sMem,
    memOf_zfset, ZFSet.isTransitive_iff_mem_trans]
  constructor
  · intro h x y hxy hyA; exact by simpa using h y (by simpa using hyA) x (by simpa using hxy)
  · intro h y hyA x hxy; simpa using h (by simpa using hxy) (by simpa using hyA)

private lemma zfset_realize_sIsPowClosed (A : ZFSet.{0}) :
    sIsPowClosed.Realize emptyEnv ![A] ↔ ∀ u ∈ A, u.powerset ∈ A := by
  simp only [sIsPowClosed, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_iff,
    realize_sMem, memOf_zfset]
  constructor
  · intro h u hu
    rcases h u (by simpa using hu) with ⟨p, hpA, hp⟩
    have hpA' : p ∈ A := by simpa using hpA
    have hpeq : p = u.powerset := ZFSet.ext fun z => by
      have hz := hp z
      simpa [ZFSet.mem_powerset, ZFSet.subset_def] using hz
    rwa [← hpeq]
  · intro h u hu
    have hu' : u ∈ A := by simpa using hu
    exact ⟨u.powerset, by simpa using h u hu', fun z => by
      simp [ZFSet.mem_powerset, ZFSet.subset_def]⟩

private noncomputable def tcStep (X : ZFSet.{0}) : ZFSet.{0} := X ∪ X.sUnion

private noncomputable def tcZF (X : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.sUnion (ZFSet.range fun n : ℕ => tcStep^[n] X)

private lemma subset_tcZF (X : ZFSet.{0}) : X ⊆ tcZF X := by
  intro u hu
  rw [tcZF, ZFSet.mem_sUnion]
  exact ⟨tcStep^[0] X, ZFSet.mem_range.mpr ⟨0, rfl⟩, hu⟩

private lemma tcZF_isTransitive (X : ZFSet.{0}) : (tcZF X).IsTransitive := by
  rw [ZFSet.isTransitive_iff_mem_trans]
  intro u v huv hv
  rw [tcZF, ZFSet.mem_sUnion] at hv ⊢
  rcases hv with ⟨T, hT, hvT⟩
  rcases ZFSet.mem_range.mp hT with ⟨n, rfl⟩
  refine ⟨tcStep^[n + 1] X, ZFSet.mem_range.mpr ⟨n + 1, rfl⟩, ?_⟩
  rw [Function.iterate_succ_apply', tcStep, ZFSet.mem_union]
  exact Or.inr (ZFSet.mem_sUnion.mpr ⟨v, hvT, huv⟩)

private lemma powerset_isTransitive {T : ZFSet.{0}} (hT : T.IsTransitive) :
    T.powerset.IsTransitive := by
  rw [ZFSet.isTransitive_iff_mem_trans] at hT ⊢
  intro u v huv hv
  rw [ZFSet.mem_powerset] at hv ⊢
  intro w hw
  exact hT hw (hv huv)

private lemma zfset_models_sExistsClosedTrans : ZFSet.{0} ⊨ sExistsClosedTrans := by
  rw [realize_sentence_set]; simp only [sExistsClosedTrans, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_sMem, memOf_zfset,
    realize_mapBdSet]
  intro x
  let Aseq : ℕ → ZFSet.{0} := fun n => ZFSet.powerset^[n] (tcZF {x})
  let A : ZFSet.{0} := ZFSet.sUnion (ZFSet.range Aseq)
  have htrans_n : ∀ n, (Aseq n).IsTransitive := by
    intro n; induction n with
    | zero => exact tcZF_isTransitive {x}
    | succ n ih =>
      simp only [Aseq, Function.iterate_succ_apply']
      exact powerset_isTransitive ih
  have hA_trans : A.IsTransitive := by
    rw [ZFSet.isTransitive_iff_mem_trans]
    intro u v huv hv
    rw [ZFSet.mem_sUnion] at hv ⊢
    rcases hv with ⟨T, hT, hvT⟩
    rcases ZFSet.mem_range.mp hT with ⟨n, rfl⟩
    exact ⟨Aseq n, ZFSet.mem_range.mpr ⟨n, rfl⟩,
      (ZFSet.isTransitive_iff_mem_trans.mp (htrans_n n)) huv hvT⟩
  have hxA : x ∈ A := by
    rw [ZFSet.mem_sUnion]
    exact ⟨Aseq 0, ZFSet.mem_range.mpr ⟨0, rfl⟩, subset_tcZF {x} (ZFSet.mem_singleton.mpr rfl)⟩
  have hA_pow : ∀ u ∈ A, u.powerset ∈ A := by
    intro u hu
    rw [ZFSet.mem_sUnion] at hu ⊢
    rcases hu with ⟨T, hT, huT⟩
    rcases ZFSet.mem_range.mp hT with ⟨n, rfl⟩
    refine ⟨Aseq (n + 2), ZFSet.mem_range.mpr ⟨n + 2, rfl⟩, ?_⟩
    simp only [Aseq, Function.iterate_succ_apply', ZFSet.mem_powerset]
    intro z hz
    rw [ZFSet.mem_powerset] at hz ⊢
    intro w hw
    exact (ZFSet.isTransitive_iff_mem_trans.mp (htrans_n n)) (hz hw) huT
  refine ⟨A, ⟨?_, by simpa using hxA⟩, ?_⟩
  · have hc : (Fin.snoc (Fin.snoc emptyFin x) A) ∘ ![1] = ![A] := by
      funext i; fin_cases i; rfl
    rw [hc, zfset_realize_sIsTrans]
    exact hA_trans
  · have hc : (Fin.snoc (Fin.snoc emptyFin x) A) ∘ ![1] = ![A] := by
      funext i; fin_cases i; rfl
    rw [hc, zfset_realize_sIsPowClosed]
    exact hA_pow

private lemma zfset_realize_sIsEmpty (e : ZFSet.{0}) :
    sIsEmpty.Realize emptyEnv ![e] ↔ e = ∅ := by
  simp only [sIsEmpty, BoundedFormula.realize_all, BoundedFormula.realize_not, realize_sMem,
    memOf_zfset]
  constructor
  · intro h; exact ZFSet.ext fun z => by simpa [ZFSet.notMem_empty] using h z
  · rintro rfl z; simp [ZFSet.notMem_empty]

private lemma zfset_realize_sIsSucc (w s : ZFSet.{0}) :
    sIsSucc.Realize emptyEnv ![w, s] ↔ s = insert w w := by
  simp only [sIsSucc, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, realize_sMem, realize_sEq, memOf_zfset]
  constructor
  · intro h
    exact ZFSet.ext fun z => by simpa [ZFSet.mem_insert_iff, or_comm] using h z
  · rintro rfl z
    simp [ZFSet.mem_insert_iff, or_comm]

private lemma zfset_realize_sIsInductive (I : ZFSet.{0}) :
    sIsInductive.Realize emptyEnv ![I] ↔ (∅ ∈ I ∧ ∀ w ∈ I, insert w w ∈ I) := by
  simp only [sIsInductive, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_sMem, memOf_zfset,
    realize_mapBdSet]
  constructor
  · rintro ⟨⟨e, heI, he0⟩, hstep⟩
    have heI' : e ∈ I := by simpa using heI
    have hc0 : (Fin.snoc ![I] e) ∘ ![1] = ![e] := by funext i; fin_cases i; rfl
    rw [hc0, zfset_realize_sIsEmpty] at he0
    subst he0
    refine ⟨heI', fun w hw => ?_⟩
    rcases hstep w (by simpa using hw) with ⟨s, hsI, hss⟩
    have hsI' : s ∈ I := by simpa using hsI
    have hc1 : (Fin.snoc (Fin.snoc ![I] w) s) ∘ ![1, 2] = ![w, s] := by
      funext i; fin_cases i <;> rfl
    rw [hc1, zfset_realize_sIsSucc] at hss
    rwa [← hss]
  · rintro ⟨h0, hstep⟩
    refine ⟨⟨∅, by simpa using h0, ?_⟩, fun w hw => ⟨insert w w,
      by simpa using hstep w (by simpa using hw), ?_⟩⟩
    · have hc0 : (Fin.snoc ![I] ∅) ∘ ![1] = ![∅] := by funext i; fin_cases i; rfl
      rw [hc0, zfset_realize_sIsEmpty]
    · have hc1 : (Fin.snoc (Fin.snoc ![I] w) (insert w w)) ∘ ![1, 2] = ![w, insert w w] := by
        funext i; fin_cases i <;> rfl
      rw [hc1, zfset_realize_sIsSucc]

private lemma zfset_realize_sIsOmega (ω : ZFSet.{0}) :
    sIsOmega.Realize emptyEnv ![ω] ↔ ω = omegaZF := by
  simp only [sIsOmega, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_sMem, memOf_zfset, realize_mapBdSet,
    zfset_realize_sIsInductive]
  have hom_ind : ∅ ∈ omegaZF ∧ ∀ w ∈ omegaZF, insert w w ∈ omegaZF := by
    refine ⟨natZF_mem_omegaZF 0, fun w hw => ?_⟩
    rcases ZFSet.mem_range.mp hw with ⟨n, rfl⟩
    exact natZF_mem_omegaZF (n + 1)
  have hom_min : ∀ I : ZFSet.{0}, (∅ ∈ I ∧ ∀ w ∈ I, insert w w ∈ I) →
      ∀ z ∈ omegaZF, z ∈ I := by
    intro I ⟨h0, hs⟩ z hz
    rcases ZFSet.mem_range.mp hz with ⟨n, rfl⟩
    clear hz
    induction n with
    | zero => exact h0
    | succ n ih => exact hs _ ih
  constructor
  · rintro ⟨hω, hmin⟩
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have h1 := hmin omegaZF
      have hc : (Fin.snoc ![ω] omegaZF) ∘ ![1] = ![omegaZF] := by funext i; fin_cases i; rfl
      rw [hc, zfset_realize_sIsInductive] at h1
      simpa using h1 hom_ind z (by simpa using hz)
    · exact hom_min ω hω z
  · rintro rfl
    refine ⟨hom_ind, fun I hI z hz => ?_⟩
    have hc : (Fin.snoc ![omegaZF] I) ∘ ![1] = ![I] := by funext i; fin_cases i; rfl
    rw [hc, zfset_realize_sIsInductive] at hI
    simpa using hom_min I hI z (by simpa using hz)

private lemma zfset_realize_sIsPair (p a b : ZFSet.{0}) :
    sIsPair.Realize emptyEnv ![p, a, b] ↔ p = a.pair b := by
  simp only [sIsPair, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
    realize_sMem, realize_sEq, memOf_zfset]
  constructor
  · rintro ⟨u, hu, v, hv, hp⟩
    have hu' : u = {a} := ZFSet.ext fun z => by simpa [ZFSet.mem_singleton] using hu z
    have hv' : v = {a, b} := ZFSet.ext fun z => by simpa [ZFSet.mem_pair] using hv z
    subst hu'; subst hv'
    exact ZFSet.ext fun z => by simpa [ZFSet.pair, ZFSet.mem_pair] using hp z
  · rintro rfl
    refine ⟨{a}, fun z => by simp [ZFSet.mem_singleton],
      {a, b}, fun z => by simp,
      fun z => by simp [ZFSet.pair]⟩

private lemma zfset_realize_sMemPair (F a b : ZFSet.{0}) :
    sMemPair.Realize emptyEnv ![F, a, b] ↔ a.pair b ∈ F := by
  simp only [sMemPair, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_sMem, memOf_zfset, realize_mapBdSet]
  constructor
  · rintro ⟨p, hpF, hpair⟩
    have hpF' : p ∈ F := by simpa using hpF
    have hc : (Fin.snoc ![F, a, b] p) ∘ ![3, 1, 2] = ![p, a, b] := by
      funext i; fin_cases i <;> rfl
    rw [hc, zfset_realize_sIsPair] at hpair
    rwa [← hpair]
  · intro h
    refine ⟨a.pair b, by simpa using h, ?_⟩
    have hc : (Fin.snoc ![F, a, b] (a.pair b)) ∘ ![3, 1, 2] = ![a.pair b, a, b] := by
      funext i; fin_cases i <;> rfl
    rw [hc, zfset_realize_sIsPair]

private lemma zfset_realize_sIsInjection (F x y : ZFSet.{0}) :
    sIsInjection.Realize emptyEnv ![F, x, y] ↔
      (∀ p ∈ F, ∃ a ∈ x, ∃ b ∈ y, p = a.pair b) ∧
      (∀ a ∈ x, ∃ b ∈ y, a.pair b ∈ F ∧ ∀ b', a.pair b' ∈ F → b' = b) ∧
      (∀ a₁ a₂ b : ZFSet.{0}, a₁.pair b ∈ F → a₂.pair b ∈ F → a₁ = a₂) := by
  simp only [sIsInjection, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_sMem, realize_sEq,
    memOf_zfset, realize_mapBdSet]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases h1 p (by simpa using hp) with ⟨a, ha, b, hb, hpair⟩
      have hc : (Fin.snoc (Fin.snoc (Fin.snoc ![F, x, y] p) a) b) ∘ ![3, 4, 5] = ![p, a, b] := by
        funext i; fin_cases i <;> rfl
      rw [hc, zfset_realize_sIsPair] at hpair
      exact ⟨a, by simpa using ha, b, by simpa using hb, hpair⟩
    · intro a ha
      rcases h2 a (by simpa using ha) with ⟨b, ⟨hb, hab⟩, huniq⟩
      have hc1 : (Fin.snoc (Fin.snoc ![F, x, y] a) b) ∘ ![0, 3, 4] = ![F, a, b] := by
        funext i; fin_cases i <;> rfl
      rw [hc1, zfset_realize_sMemPair] at hab
      refine ⟨b, by simpa using hb, hab, fun b' hab' => ?_⟩
      have hc2 : (Fin.snoc (Fin.snoc (Fin.snoc ![F, x, y] a) b) b') ∘ ![0, 3, 5] =
          ![F, a, b'] := by funext i; fin_cases i <;> rfl
      simpa using huniq b' (by rw [hc2, zfset_realize_sMemPair]; exact hab')
    · intro a₁ a₂ b h₁ h₂
      have hc1 : (Fin.snoc (Fin.snoc (Fin.snoc ![F, x, y] a₁) a₂) b) ∘ ![0, 3, 5] =
          ![F, a₁, b] := by funext i; fin_cases i <;> rfl
      have hc2 : (Fin.snoc (Fin.snoc (Fin.snoc ![F, x, y] a₁) a₂) b) ∘ ![0, 4, 5] =
          ![F, a₂, b] := by funext i; fin_cases i <;> rfl
      simpa using h3 a₁ a₂ b (by rw [hc1, zfset_realize_sMemPair]; exact h₁)
        (by rw [hc2, zfset_realize_sMemPair]; exact h₂)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro p hp
      rcases h1 p (by simpa using hp) with ⟨a, ha, b, hb, hpair⟩
      refine ⟨a, by simpa using ha, b, by simpa using hb, ?_⟩
      have hc : (Fin.snoc (Fin.snoc (Fin.snoc ![F, x, y] p) a) b) ∘ ![3, 4, 5] = ![p, a, b] := by
        funext i; fin_cases i <;> rfl
      rw [hc, zfset_realize_sIsPair]; exact hpair
    · intro a ha
      rcases h2 a (by simpa using ha) with ⟨b, hb, hab, huniq⟩
      refine ⟨b, ⟨by simpa using hb, ?_⟩, fun b' hab' => ?_⟩
      · have hc1 : (Fin.snoc (Fin.snoc ![F, x, y] a) b) ∘ ![0, 3, 4] = ![F, a, b] := by
          funext i; fin_cases i <;> rfl
        rw [hc1, zfset_realize_sMemPair]; exact hab
      · have hc2 : (Fin.snoc (Fin.snoc (Fin.snoc ![F, x, y] a) b) b') ∘ ![0, 3, 5] =
            ![F, a, b'] := by funext i; fin_cases i <;> rfl
        rw [hc2, zfset_realize_sMemPair] at hab'
        simpa using huniq b' hab'
    · intro a₁ a₂ b h₁ h₂
      have hc1 : (Fin.snoc (Fin.snoc (Fin.snoc ![F, x, y] a₁) a₂) b) ∘ ![0, 3, 5] =
          ![F, a₁, b] := by funext i; fin_cases i <;> rfl
      have hc2 : (Fin.snoc (Fin.snoc (Fin.snoc ![F, x, y] a₁) a₂) b) ∘ ![0, 4, 5] =
          ![F, a₂, b] := by funext i; fin_cases i <;> rfl
      rw [hc1, zfset_realize_sMemPair] at h₁
      rw [hc2, zfset_realize_sMemPair] at h₂
      simpa using h3 a₁ a₂ b h₁ h₂

private lemma zfset_inj_of_fn {x y : ZFSet.{0}} (g : {u : ZFSet.{0} // u ∈ x} →
    {v : ZFSet.{0} // v ∈ y}) (hg : Function.Injective g) :
    sIsInjection.Realize emptyEnv
      ![ZFSet.range (fun u : {u : ZFSet.{0} // u ∈ x} => u.1.pair (g u).1), x, y] := by
  rw [zfset_realize_sIsInjection]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rcases ZFSet.mem_range.mp hp with ⟨u, rfl⟩
    exact ⟨u.1, u.2, (g u).1, (g u).2, rfl⟩
  · intro a ha
    refine ⟨(g ⟨a, ha⟩).1, (g ⟨a, ha⟩).2, ZFSet.mem_range.mpr ⟨⟨a, ha⟩, rfl⟩, ?_⟩
    intro b' hb'
    rcases ZFSet.mem_range.mp hb' with ⟨u, hu⟩
    rcases ZFSet.pair_inj.mp hu with ⟨hu1, hu2⟩
    have hueq : u = ⟨a, ha⟩ := Subtype.ext hu1
    rw [← hu2, hueq]
  · intro a₁ a₂ b h₁ h₂
    rcases ZFSet.mem_range.mp h₁ with ⟨u₁, hu₁⟩
    rcases ZFSet.mem_range.mp h₂ with ⟨u₂, hu₂⟩
    rcases ZFSet.pair_inj.mp hu₁ with ⟨rfl, hb₁⟩
    rcases ZFSet.pair_inj.mp hu₂ with ⟨rfl, hb₂⟩
    have hge : g u₁ = g u₂ := Subtype.ext (hb₁.trans hb₂.symm)
    exact congrArg Subtype.val (hg hge)

private lemma zfset_fn_of_inj {F x y : ZFSet.{0}}
    (h : sIsInjection.Realize emptyEnv ![F, x, y]) :
    ∃ g : {u : ZFSet.{0} // u ∈ x} → {v : ZFSet.{0} // v ∈ y}, Function.Injective g := by
  rw [zfset_realize_sIsInjection] at h
  rcases h with ⟨_, htot, hinj⟩
  let g : {u : ZFSet.{0} // u ∈ x} → {v : ZFSet.{0} // v ∈ y} := fun u =>
    ⟨Classical.choose (htot u.1 u.2), (Classical.choose_spec (htot u.1 u.2)).1⟩
  refine ⟨g, fun u₁ u₂ hge => ?_⟩
  have h1 := (Classical.choose_spec (htot u₁.1 u₁.2)).2.1
  have h2 := (Classical.choose_spec (htot u₂.1 u₂.2)).2.1
  have hval : (g u₁).1 = (g u₂).1 := congrArg Subtype.val hge
  change Classical.choose (htot u₁.1 u₁.2) = Classical.choose (htot u₂.1 u₂.2) at hval
  rw [← hval] at h2
  exact Subtype.ext (hinj u₁.1 u₂.1 _ h1 h2)

private lemma zfset_countable_of_sIsCountable {B : ZFSet.{0}}
    (hB : sIsCountable.Realize emptyEnv ![B]) : Countable {u : ZFSet.{0} // u ∈ B} := by
  simp only [sIsCountable, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_mapBdSet] at hB
  rcases hB with ⟨ω, hω, F, hF⟩
  have hc1 : (Fin.snoc ![B] ω) ∘ ![1] = ![ω] := by funext i; fin_cases i; rfl
  rw [hc1, zfset_realize_sIsOmega] at hω
  subst hω
  have hc2 : (Fin.snoc (Fin.snoc ![B] omegaZF) F) ∘ ![2, 0, 1] = ![F, B, omegaZF] := by
    funext i; fin_cases i <;> rfl
  rw [hc2] at hF
  rcases zfset_fn_of_inj hF with ⟨g, hg⟩
  let toNat : {v : ZFSet.{0} // v ∈ omegaZF} → ℕ := fun v =>
    Classical.choose (ZFSet.mem_range.mp v.2)
  have htoNat : Function.Injective toNat := by
    intro v₁ v₂ h
    have h1 := Classical.choose_spec (ZFSet.mem_range.mp v₁.2)
    have h2 := Classical.choose_spec (ZFSet.mem_range.mp v₂.2)
    exact Subtype.ext (h1.symm.trans ((congrArg natZF h).trans h2))
  exact Function.Injective.countable (htoNat.comp hg)

private lemma zfset_sIsCountable_of_countable {B : ZFSet.{0}}
    (hB : Countable {u : ZFSet.{0} // u ∈ B}) : sIsCountable.Realize emptyEnv ![B] := by
  simp only [sIsCountable, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_mapBdSet]
  rcases Countable.exists_injective_nat {u : ZFSet.{0} // u ∈ B} with ⟨e, he⟩
  let g : {u : ZFSet.{0} // u ∈ B} → {v : ZFSet.{0} // v ∈ omegaZF} :=
    fun u => ⟨natZF (e u), natZF_mem_omegaZF (e u)⟩
  have hg : Function.Injective g := by
    intro u₁ u₂ h
    exact he (natZF_injective (congrArg Subtype.val h))
  refine ⟨omegaZF, ?_,
    ZFSet.range (fun u : {u : ZFSet.{0} // u ∈ B} => u.1.pair (g u).1), ?_⟩
  · have hc1 : (Fin.snoc ![B] omegaZF) ∘ ![1] = ![omegaZF] := by funext i; fin_cases i; rfl
    rw [hc1, zfset_realize_sIsOmega]
  · have hc2 : (Fin.snoc (Fin.snoc ![B] omegaZF)
        (ZFSet.range (fun u : {u : ZFSet.{0} // u ∈ B} => u.1.pair (g u).1))) ∘ ![2, 0, 1] =
        ![ZFSet.range (fun u : {u : ZFSet.{0} // u ∈ B} => u.1.pair (g u).1), B, omegaZF] := by
      funext i; fin_cases i <;> rfl
    rw [hc2]
    exact zfset_inj_of_fn g hg

private lemma zfset_infinite_of_sIsInfinite {y : ZFSet.{0}}
    (hy : sIsInfinite.Realize emptyEnv ![y]) : Infinite {v : ZFSet.{0} // v ∈ y} := by
  apply not_finite_iff_infinite.mp
  intro hfin
  have : Finite {v : ZFSet.{0} // v ∈ y} := hfin
  rcases Finite.exists_equiv_fin {v : ZFSet.{0} // v ∈ y} with ⟨n, ⟨e⟩⟩
  simp only [sIsInfinite, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_sMem, memOf_zfset, realize_mapBdSet] at hy
  have h1 := hy omegaZF (by
    have hc : (Fin.snoc ![y] omegaZF) ∘ ![1] = ![omegaZF] := by funext i; fin_cases i; rfl
    rw [hc, zfset_realize_sIsOmega])
  apply h1
  let g : {v : ZFSet.{0} // v ∈ y} → {u : ZFSet.{0} // u ∈ natZF n} :=
    fun v => ⟨natZF (e v).1, (mem_natZF_iff n _).mpr ⟨(e v).1, (e v).2, rfl⟩⟩
  have hg : Function.Injective g := by
    intro v₁ v₂ h
    apply e.injective
    exact Fin.ext (natZF_injective (congrArg Subtype.val h))
  refine ⟨natZF n, by simpa using natZF_mem_omegaZF n,
    ZFSet.range (fun v : {v : ZFSet.{0} // v ∈ y} => v.1.pair (g v).1), ?_⟩
  have hc : (Fin.snoc (Fin.snoc (Fin.snoc ![y] omegaZF) (natZF n))
      (ZFSet.range (fun v : {v : ZFSet.{0} // v ∈ y} => v.1.pair (g v).1))) ∘ ![3, 0, 2] =
      ![ZFSet.range (fun v : {v : ZFSet.{0} // v ∈ y} => v.1.pair (g v).1), y, natZF n] := by
    funext i; fin_cases i <;> rfl
  rw [hc]
  exact zfset_inj_of_fn g hg

private lemma zfset_models_sCountableToInfiniteInj : ZFSet.{0} ⊨ sCountableToInfiniteInj := by
  rw [realize_sentence_set]; simp only [sCountableToInfiniteInj, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_sMem, memOf_zfset,
    realize_mapBdSet]
  intro B x' y hBtrans hBcnt hx'B hyinf
  have hx'B' : x' ∈ B := by simpa using hx'B
  have hc0 : (Fin.snoc (Fin.snoc (Fin.snoc emptyFin B) x') y) ∘ ![0] = ![B] := by
    funext i; fin_cases i; rfl
  have hc2 : (Fin.snoc (Fin.snoc (Fin.snoc emptyFin B) x') y) ∘ ![2] = ![y] := by
    funext i; fin_cases i; rfl
  rw [hc0, zfset_realize_sIsTrans] at hBtrans
  rw [hc0] at hBcnt
  rw [hc2] at hyinf
  have : Countable {u : ZFSet.{0} // u ∈ B} := zfset_countable_of_sIsCountable hBcnt
  have : Infinite {v : ZFSet.{0} // v ∈ y} := zfset_infinite_of_sIsInfinite hyinf
  let sub : {u : ZFSet.{0} // u ∈ x'} → {u : ZFSet.{0} // u ∈ B} :=
    fun u => ⟨u.1, (ZFSet.isTransitive_iff_mem_trans.mp hBtrans) u.2 hx'B'⟩
  have hsub : Function.Injective sub := fun _ _ h =>
    Subtype.ext (congrArg (fun z : {u : ZFSet.{0} // u ∈ B} => z.1) h)
  have : Countable {u : ZFSet.{0} // u ∈ x'} := Function.Injective.countable hsub
  rcases Countable.exists_injective_nat {u : ZFSet.{0} // u ∈ x'} with ⟨e, he⟩
  let g : {u : ZFSet.{0} // u ∈ x'} → {v : ZFSet.{0} // v ∈ y} :=
    fun u => Infinite.natEmbedding {v : ZFSet.{0} // v ∈ y} (e u)
  have hg : Function.Injective g := (Infinite.natEmbedding _).injective.comp he
  refine ⟨ZFSet.range (fun u : {u : ZFSet.{0} // u ∈ x'} => u.1.pair (g u).1), ?_⟩
  have hc : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc emptyFin B) x') y)
      (ZFSet.range (fun u : {u : ZFSet.{0} // u ∈ x'} => u.1.pair (g u).1))) ∘ ![3, 1, 2] =
      ![ZFSet.range (fun u : {u : ZFSet.{0} // u ∈ x'} => u.1.pair (g u).1), x', y] := by
    funext i; fin_cases i <;> rfl
  rw [hc]
  exact zfset_inj_of_fn g hg

private lemma zfset_realize_sIsImageN_unique (k : ℕ) (h w t₁ t₂ : ZFSet.{0})
    (h1 : (sIsImageN (k + 1)).Realize emptyEnv ![h, w, t₁])
    (h2 : (sIsImageN (k + 1)).Realize emptyEnv ![h, w, t₂]) : t₁ = t₂ := by
  simp only [sIsImageN, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_sMem, memOf_zfset,
    realize_mapBdSet] at h1 h2
  apply ZFSet.ext
  intro u
  have hc1 : ∀ v, (![h, w, t₁, u, v] : Fin 5 → ZFSet.{0}) ∘ ![0, 4, 3] = ![h, v, u] := by
    intro v; funext i; fin_cases i <;> rfl
  have hc2 : ∀ v, (![h, w, t₂, u, v] : Fin 5 → ZFSet.{0}) ∘ ![0, 4, 3] = ![h, v, u] := by
    intro v; funext i; fin_cases i <;> rfl
  have hu1 : u ∈ t₁ ↔ ∃ v, v ∈ w ∧ (sIsImageN k).Realize emptyEnv ![h, v, u] := by
    simpa [hc1] using h1 u
  have hu2 : u ∈ t₂ ↔ ∃ v, v ∈ w ∧ (sIsImageN k).Realize emptyEnv ![h, v, u] := by
    simpa [hc2] using h2 u
  rw [hu1, hu2]

private lemma zfset_exists_sIsImageN (k : ℕ) (h x' y : ZFSet.{0})
    (hinj : sIsInjection.Realize emptyEnv ![h, x', y]) :
    ∀ w : ZFSet.{0}, ∃ t : ZFSet.{0}, (sIsImageN (k + 1)).Realize emptyEnv ![h, w, t] := by
  induction k with
  | zero =>
    intro w
    rw [zfset_realize_sIsInjection] at hinj
    rcases hinj with ⟨hdom, htot, _⟩
    let w0 : ZFSet.{0} := ZFSet.sep (· ∈ x') w
    let f : {v : ZFSet.{0} // v ∈ w0} → ZFSet.{0} :=
      fun v => Classical.choose (htot v.1 (ZFSet.mem_sep.mp v.2).2)
    refine ⟨ZFSet.range f, ?_⟩
    simp only [sIsImageN, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_sMem, memOf_zfset,
      realize_mapBdSet]
    intro u
    have hc : ∀ v, (![h, w, ZFSet.range f, u, v] : Fin 5 → ZFSet.{0}) ∘ ![0, 4, 3] =
        ![h, v, u] := by intro v; funext i; fin_cases i <;> rfl
    simp only [snoc_vec3, snoc_vec4, hc, zfset_realize_sMemPair]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [ZFSet.mem_range]
    constructor
    · rintro ⟨⟨v, hv⟩, rfl⟩
      exact ⟨v, (ZFSet.mem_sep.mp hv).1,
        (Classical.choose_spec (htot v (ZFSet.mem_sep.mp hv).2)).2.1⟩
    · rintro ⟨v, hvw, hvu⟩
      have hvx : v ∈ x' := by
        rcases hdom (v.pair u) hvu with ⟨a, ha, b, _, heq⟩
        rcases ZFSet.pair_inj.mp heq with ⟨rfl, _⟩
        exact ha
      have hvw0 : v ∈ w0 := ZFSet.mem_sep.mpr ⟨hvw, hvx⟩
      refine ⟨⟨v, hvw0⟩, ?_⟩
      exact ((Classical.choose_spec (htot v hvx)).2.2 u hvu).symm
  | succ k ih =>
    intro w
    let f : {v : ZFSet.{0} // v ∈ w} → ZFSet.{0} := fun v => Classical.choose (ih v.1)
    refine ⟨ZFSet.range f, ?_⟩
    rw [sIsImageN]
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_sMem, memOf_zfset,
      realize_mapBdSet]
    intro u
    have hc : ∀ v, (![h, w, ZFSet.range f, u, v] : Fin 5 → ZFSet.{0}) ∘ ![0, 4, 3] =
        ![h, v, u] := by intro v; funext i; fin_cases i <;> rfl
    simp only [snoc_vec3, snoc_vec4, hc]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [ZFSet.mem_range]
    constructor
    · rintro ⟨⟨v, hv⟩, rfl⟩
      exact ⟨v, hv, Classical.choose_spec (ih v)⟩
    · rintro ⟨v, hvw, hvu⟩
      refine ⟨⟨v, hvw⟩, zfset_realize_sIsImageN_unique k h v _ u (Classical.choose_spec (ih v)) hvu⟩

private lemma zfset_models_sExistsImageN (k : ℕ) : ZFSet.{0} ⊨ sExistsImageN k := by
  rw [realize_sentence_set]; simp only [sExistsImageN, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_mapBdSet]
  intro h x' y hinj w
  have hc0 : (Fin.snoc (Fin.snoc (Fin.snoc emptyFin h) x') y) ∘ ![0, 1, 2] = ![h, x', y] := by
    funext i; fin_cases i <;> rfl
  rw [hc0] at hinj
  rcases zfset_exists_sIsImageN k h x' y hinj w with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  have hc1 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc emptyFin h) x') y) w) t) ∘
      ![0, 3, 4] = ![h, w, t] := by funext i; fin_cases i <;> rfl
  rwa [hc1]

private lemma zfset_realize_sIsTrunc_unique (n : ℕ) (x s r₁ r₂ : ZFSet.{0})
    (h1 : (sIsTrunc n).Realize emptyEnv ![x, s, r₁])
    (h2 : (sIsTrunc n).Realize emptyEnv ![x, s, r₂]) : r₁ = r₂ := by
  cases n with
  | zero =>
    simp only [sIsTrunc, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_inf, realize_sMem, memOf_zfset] at h1 h2
    apply ZFSet.ext; intro u
    have hu1 : u ∈ r₁ ↔ u ∈ s ∧ u ∈ x := by simpa using h1 u
    have hu2 : u ∈ r₂ ↔ u ∈ s ∧ u ∈ x := by simpa using h2 u
    rw [hu1, hu2]
  | succ n =>
    simp only [sIsTrunc, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_sMem, memOf_zfset,
      realize_mapBdSet] at h1 h2
    apply ZFSet.ext; intro u
    have hc1 : ∀ v, (![x, s, r₁, u, v] : Fin 5 → ZFSet.{0}) ∘ ![0, 4, 3] = ![x, v, u] := by
      intro v; funext i; fin_cases i <;> rfl
    have hc2 : ∀ v, (![x, s, r₂, u, v] : Fin 5 → ZFSet.{0}) ∘ ![0, 4, 3] = ![x, v, u] := by
      intro v; funext i; fin_cases i <;> rfl
    have hu1 : u ∈ r₁ ↔ ∃ v, v ∈ s ∧ (sIsTrunc n).Realize emptyEnv ![x, v, u] := by
      simpa [hc1] using h1 u
    have hu2 : u ∈ r₂ ↔ ∃ v, v ∈ s ∧ (sIsTrunc n).Realize emptyEnv ![x, v, u] := by
      simpa [hc2] using h2 u
    rw [hu1, hu2]

private lemma zfset_exists_sIsTrunc (n : ℕ) (x : ZFSet.{0}) :
    ∀ s : ZFSet.{0}, ∃ r : ZFSet.{0},
      r ∈ ZFSet.powerset^[n + 1] x ∧ (sIsTrunc n).Realize emptyEnv ![x, s, r] := by
  induction n with
  | zero =>
    intro s
    refine ⟨ZFSet.sep (· ∈ x) s, ?_, ?_⟩
    · rw [Function.iterate_one, ZFSet.mem_powerset]
      intro u hu; exact (ZFSet.mem_sep.mp hu).2
    · rw [sIsTrunc]
      simp only [BoundedFormula.realize_all, BoundedFormula.realize_iff,
        BoundedFormula.realize_inf, realize_sMem, memOf_zfset]
      intro u
      simp only [snoc_vec3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ZFSet.mem_sep]
  | succ n ih =>
    intro s
    let f : {v : ZFSet.{0} // v ∈ s} → ZFSet.{0} := fun v => Classical.choose (ih v.1)
    refine ⟨ZFSet.range f, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', ZFSet.mem_powerset]
      intro u hu
      rcases ZFSet.mem_range.mp hu with ⟨v, rfl⟩
      exact (Classical.choose_spec (ih v.1)).1
    · rw [sIsTrunc]
      simp only [BoundedFormula.realize_all, BoundedFormula.realize_iff,
        BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_sMem, memOf_zfset,
        realize_mapBdSet]
      intro u
      have hc : ∀ v, (![x, s, ZFSet.range f, u, v] : Fin 5 → ZFSet.{0}) ∘ ![0, 4, 3] =
          ![x, v, u] := by intro v; funext i; fin_cases i <;> rfl
      simp only [snoc_vec3, snoc_vec4, hc]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [ZFSet.mem_range]
      constructor
      · rintro ⟨⟨v, hv⟩, rfl⟩
        exact ⟨v, hv, (Classical.choose_spec (ih v)).2⟩
      · rintro ⟨v, hvs, hvu⟩
        exact ⟨⟨v, hvs⟩,
          zfset_realize_sIsTrunc_unique n x v _ u (Classical.choose_spec (ih v)).2 hvu⟩

private lemma zfset_models_sExistsTrunc (n : ℕ) : ZFSet.{0} ⊨ sExistsTrunc n := by
  rw [realize_sentence_set]; simp only [sExistsTrunc, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_sMem, memOf_zfset, realize_mapBdSet]
  intro x A hAtrans hxA hApow s
  have hc1 : (Fin.snoc (Fin.snoc emptyFin x) A) ∘ ![1] = ![A] := by funext i; fin_cases i; rfl
  rw [hc1, zfset_realize_sIsTrans] at hAtrans
  rw [hc1, zfset_realize_sIsPowClosed] at hApow
  have hxA' : x ∈ A := by simpa using hxA
  have hpow_mem : ∀ m : ℕ, ZFSet.powerset^[m] x ∈ A := by
    intro m; induction m with
    | zero => exact hxA'
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hApow _ ih
  rcases zfset_exists_sIsTrunc n x s with ⟨r, hrpow, hr⟩
  have hrA : r ∈ A := (ZFSet.isTransitive_iff_mem_trans.mp hAtrans) hrpow (hpow_mem (n + 1))
  refine ⟨r, by simpa using hrA, ?_⟩
  have hc2 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc emptyFin x) A) s) r) ∘ ![0, 2, 3] =
      ![x, s, r] := by funext i; fin_cases i <;> rfl
  rwa [hc2]

/-! ### Mostowski Collapse & Downward Löwenheim-Skolem in `ZFSet.{0}` -/

private lemma setLang_card_le_aleph0 : setLang.card ≤ Cardinal.aleph0 := by
  have hfin : Countable (Σ n, setLang.Functions n) := by
    refine ⟨⟨fun ⟨_, f⟩ => Empty.elim f, fun ⟨_, f⟩ => Empty.elim f⟩⟩
  have hrel : Countable (Σ n, setLang.Relations n) := by
    refine ⟨⟨fun ⟨_, r⟩ => match r with | SetRel.mem => 0, ?_⟩⟩
    intro ⟨n₁, r₁⟩ ⟨n₂, r₂⟩ _
    cases r₁; cases r₂; rfl
  have : Countable (Σ n, setLang.Functions n) := hfin
  have : Countable (Σ n, setLang.Relations n) := hrel
  have hc1 : Cardinal.mk (Σ n, setLang.Functions n) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hc2 : Cardinal.mk (Σ n, setLang.Relations n) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  simpa [Language.card] using Cardinal.add_le_aleph0.mpr ⟨hc1, hc2⟩

private lemma zfset_exists_countable_elem_equiv (A x : ZFSet.{0})
    (hA : A.IsTransitive) (hx : x ∈ A) :
    ∃ B x' : ZFSet.{0}, B.IsTransitive ∧ sIsCountable.Realize emptyEnv ![B] ∧ x' ∈ B ∧
      ∀ φ : setLang.BoundedFormula Empty 1,
        (sRelativizeTo φ).Realize emptyEnv ![A, x] ↔
          (sRelativizeTo φ).Realize emptyEnv ![B, x'] := by
  let : setLang.Structure {u : ZFSet.{0} // u ∈ A} := subStruct A
  by_cases hcard : Cardinal.mk {u : ZFSet.{0} // u ∈ A} ≤ Cardinal.aleph0.{1}
  · have hcnt : Countable {u : ZFSet.{0} // u ∈ A} := Cardinal.mk_le_aleph0_iff.mp hcard
    exact ⟨A, x, hA, zfset_sIsCountable_of_countable hcnt, hx, fun _ => Iff.rfl⟩
  · have hge : Cardinal.aleph0.{1} ≤ Cardinal.mk {u : ZFSet.{0} // u ∈ A} :=
      le_of_not_ge hcard
    have h1 : Cardinal.aleph0.{0} ≤ Cardinal.aleph0.{0} := le_refl _
    have h2 : Cardinal.lift.{0, 1} (Cardinal.mk ↑({⟨x, hx⟩} : Set {u : ZFSet.{0} // u ∈ A})) ≤
        Cardinal.lift.{1, 0} Cardinal.aleph0.{0} := by
      simp
    have h3 : Cardinal.lift.{0, 0} setLang.card ≤ Cardinal.lift.{0, 0} Cardinal.aleph0.{0} := by
      simpa using setLang_card_le_aleph0
    have h4 : Cardinal.lift.{1, 0} Cardinal.aleph0.{0} ≤
        Cardinal.lift.{0, 1} (Cardinal.mk {u : ZFSet.{0} // u ∈ A}) := by
      simpa using hge
    rcases exists_elementarySubstructure_card_eq setLang
        ({⟨x, hx⟩} : Set {u : ZFSet.{0} // u ∈ A}) Cardinal.aleph0.{0} h1 h2 h3 h4 with
      ⟨H, hxH_sub, hHcard⟩
    have hxH : ⟨x, hx⟩ ∈ H := hxH_sub rfl
    have hHcnt : Countable ↥H := by
      apply Cardinal.mk_le_aleph0_iff.mp
      have hcard' : Cardinal.mk ↥H = Cardinal.aleph0.{1} := by
        simpa using hHcard
      exact le_of_eq hcard'
    have : Countable ↥H := hHcnt
    have : Small.{0} ↥H := by
      rcases Countable.exists_injective_nat ↥H with ⟨e, he⟩
      exact small_of_injective he
    -- Well-founded Mostowski collapse on H
    let R : ↥H → ↥H → Prop := InvImage (· ∈ ·) (fun h : ↥H => h.1.1)
    have hwf : WellFounded R := InvImage.wf (fun h : ↥H => h.1.1) ZFSet.mem_wf
    let collapse : ↥H → ZFSet.{0} :=
      hwf.fix fun h ih =>
        ZFSet.range (fun g : {g : ↥H // R g h} => ih g.1 g.2)
    have hcollapse_eq : ∀ h : ↥H, collapse h =
        ZFSet.range (fun g : {g : ↥H // g.1.1 ∈ h.1.1} => collapse g.1) := by
      intro h
      exact hwf.fix_eq _ h
    have hmem_collapse : ∀ (h : ↥H) (z : ZFSet.{0}),
        z ∈ collapse h ↔ ∃ g : ↥H, g.1.1 ∈ h.1.1 ∧ collapse g = z := by
      intro h z
      rw [hcollapse_eq h, ZFSet.mem_range]
      constructor
      · rintro ⟨⟨g, hg⟩, rfl⟩; exact ⟨g, hg, rfl⟩
      · rintro ⟨g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩
    -- Extensionality holds in A (since A is transitive), hence in H ≺ A
    have hA_ext : {u : ZFSet.{0} // u ∈ A} ⊨ zfExt := by
      rw [realize_sentence_set]
      simp only [zfExt, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        BoundedFormula.realize_iff, realize_sMem, realize_sEq, snoc_emptyFin, snoc_vec1, snoc_vec2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      intro u v huv
      apply Subtype.ext
      apply ZFSet.ext
      intro w
      constructor
      · intro hwu
        have hwA : w ∈ A := (ZFSet.isTransitive_iff_mem_trans.mp hA) hwu u.2
        exact (huv ⟨w, hwA⟩).mp hwu
      · intro hwv
        have hwA : w ∈ A := (ZFSet.isTransitive_iff_mem_trans.mp hA) hwv v.2
        exact (huv ⟨w, hwA⟩).mpr hwv
    have hH_ext : ∀ h₁ h₂ : ↥H, (∀ g : ↥H, g.1.1 ∈ h₁.1.1 ↔ g.1.1 ∈ h₂.1.1) → h₁ = h₂ := by
      have hH_sat : @Sentence.Realize setLang ↥H _ zfExt :=
        (H.subtype.map_sentence zfExt).mpr hA_ext
      rw [realize_sentence_set] at hH_sat
      simp only [zfExt, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        BoundedFormula.realize_iff, realize_sMem, realize_sEq, snoc_emptyFin, snoc_vec1, snoc_vec2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hH_sat
      intro h₁ h₂ h
      exact hH_sat h₁ h₂ h
    -- Injectivity of collapse by well-founded induction
    have hcollapse_inj : Function.Injective collapse := by
      intro h₁
      induction h₁ using hwf.induction with
      | h h₁ ih =>
        intro h₂ heq
        apply hH_ext
        intro g
        constructor
        · intro hg1
          have hmem : collapse g ∈ collapse h₁ := (hmem_collapse h₁ _).mpr ⟨g, hg1, rfl⟩
          rw [heq, hmem_collapse] at hmem
          rcases hmem with ⟨g', hg2, hgg'⟩
          have : g = g' := ih g hg1 hgg'.symm
          rwa [this]
        · intro hg2
          have hmem : collapse g ∈ collapse h₂ := (hmem_collapse h₂ _).mpr ⟨g, hg2, rfl⟩
          rw [← heq, hmem_collapse] at hmem
          rcases hmem with ⟨g', hg1, hgg'⟩
          have : g' = g := ih g' hg1 hgg'
          rwa [← this]
    let B : ZFSet.{0} := ZFSet.range collapse
    let x' : ZFSet.{0} := collapse ⟨⟨x, hx⟩, hxH⟩
    have hB_trans : B.IsTransitive := by
      rw [ZFSet.isTransitive_iff_mem_trans]
      intro u v huv hv
      rcases ZFSet.mem_range.mp hv with ⟨h, rfl⟩
      rcases (hmem_collapse h u).mp huv with ⟨g, _, rfl⟩
      exact ZFSet.mem_range.mpr ⟨g, rfl⟩
    have hx'B : x' ∈ B := ZFSet.mem_range.mpr ⟨⟨⟨x, hx⟩, hxH⟩, rfl⟩
    let : setLang.Structure {u : ZFSet.{0} // u ∈ B} := subStruct B
    let eHB : ↥H ≃ {u : ZFSet.{0} // u ∈ B} :=
      Equiv.ofBijective (fun h => ⟨collapse h, ZFSet.mem_range.mpr ⟨h, rfl⟩⟩)
        ⟨fun h₁ h₂ he => hcollapse_inj (congrArg Subtype.val he),
         fun ⟨u, hu⟩ => by rcases ZFSet.mem_range.mp hu with ⟨h, rfl⟩; exact ⟨h, rfl⟩⟩
    have : Countable {u : ZFSet.{0} // u ∈ B} := Equiv.countable_iff eHB |>.mp hHcnt
    let isoHB : @Language.Equiv setLang ↥H {u : ZFSet.{0} // u ∈ B} _ (subStruct B) :=
      { toEquiv := eHB
        map_fun' := fun {_} f _ => Empty.elim f
        map_rel' := fun {_} r xs => by
          cases r with
          | mem =>
            change collapse (xs 0) ∈ collapse (xs 1) ↔ (xs 0).1.1 ∈ (xs 1).1.1
            rw [hmem_collapse]
            constructor
            · rintro ⟨g, hg, hge⟩
              rwa [← hcollapse_inj hge]
            · intro h; exact ⟨xs 0, h, rfl⟩ }
    refine ⟨B, x', hB_trans, zfset_sIsCountable_of_countable inferInstance, hx'B, fun φ => ?_⟩
    have hA_eq : (sRelativizeTo φ).Realize emptyEnv ![A, x] ↔
        @BoundedFormula.Realize setLang {u : ZFSet.{0} // u ∈ A} (subStruct A) Empty 1 φ
          emptyEnv ![⟨x, hx⟩] := by
      have hcons : ![A, x] =
          Fin.cons A (fun i => ((![⟨x, hx⟩] : Fin 1 → {u : ZFSet.{0} // u ∈ A}) i).1) := by
        funext i; fin_cases i <;> rfl
      rw [hcons]
      exact realize_sRelativizeTo A φ ![⟨x, hx⟩]
    have hB_eq : (sRelativizeTo φ).Realize emptyEnv ![B, x'] ↔
        @BoundedFormula.Realize setLang {u : ZFSet.{0} // u ∈ B} (subStruct B) Empty 1 φ
          emptyEnv ![⟨x', hx'B⟩] := by
      have hcons : ![B, x'] =
          Fin.cons B (fun i => ((![⟨x', hx'B⟩] : Fin 1 → {u : ZFSet.{0} // u ∈ B}) i).1) := by
        funext i; fin_cases i <;> rfl
      rw [hcons]
      exact realize_sRelativizeTo B φ ![⟨x', hx'B⟩]
    rw [hA_eq, hB_eq]
    have hHA : @BoundedFormula.Realize setLang ↥H _ Empty 1 φ emptyEnv ![⟨⟨x, hx⟩, hxH⟩] ↔
        @BoundedFormula.Realize setLang {u : ZFSet.{0} // u ∈ A} (subStruct A) Empty 1 φ
          emptyEnv ![⟨x, hx⟩] := by
      have hmap := H.subtype.map_boundedFormula φ emptyEnv ![⟨⟨x, hx⟩, hxH⟩]
      have hc1 : (H.subtype ∘ (emptyEnv : Empty → ↥H)) = emptyEnv := Subsingleton.elim _ _
      have hc2 : (H.subtype ∘ ![⟨⟨x, hx⟩, hxH⟩]) = ![⟨x, hx⟩] := by
        funext i; fin_cases i; rfl
      rw [hc1, hc2] at hmap
      exact hmap.symm
    have hHB : @BoundedFormula.Realize setLang ↥H _ Empty 1 φ emptyEnv ![⟨⟨x, hx⟩, hxH⟩] ↔
        @BoundedFormula.Realize setLang {u : ZFSet.{0} // u ∈ B} (subStruct B) Empty 1 φ
          emptyEnv ![⟨x', hx'B⟩] := by
      let fHB : ↥H ↪ₑ[setLang] {u : ZFSet.{0} // u ∈ B} := isoHB.toElementaryEmbedding
      have hmap := fHB.map_boundedFormula φ emptyEnv ![⟨⟨x, hx⟩, hxH⟩]
      have hc1 : (⇑fHB ∘ (emptyEnv : Empty → ↥H)) = emptyEnv := Subsingleton.elim _ _
      have hc2 : (⇑fHB ∘ ![⟨⟨x, hx⟩, hxH⟩]) = ![⟨x', hx'B⟩] := by
        funext i; fin_cases i; rfl
      rw [hc1, hc2] at hmap
      exact hmap.symm
    exact hHA.symm.trans hHB

/-! ### Section 3: Countable Elementary Chain and Simultaneous Type Realization -/

private def paramTerm {α : Type} {n k : ℕ} (c : Fin n → α) :
    setLang.Term (Empty ⊕ Fin (n + k)) → setLang.Term (α ⊕ Fin k)
  | .var (Sum.inl e) => Empty.elim e
  | .var (Sum.inr i) => .var (Fin.addCases (fun j => Sum.inl (c j)) (fun j => Sum.inr j) i)
  | .func f _ => Empty.elim f

private def paramBd {α : Type} {n k : ℕ} (c : Fin n → α) :
    setLang.BoundedFormula Empty (n + k) → setLang.BoundedFormula α k
  | .falsum => .falsum
  | .equal t₁ t₂ => .equal (paramTerm c t₁) (paramTerm c t₂)
  | .rel r ts => .rel r (fun i => paramTerm c (ts i))
  | .imp φ ψ => (paramBd c φ) ⟹ (paramBd c ψ)
  | .all φ => ∀' (paramBd (k := k + 1) c φ)

private def paramFormula {α : Type} {n : ℕ} (c : Fin n → α)
    (φ : setLang.BoundedFormula Empty n) : setLang.Formula α :=
  paramBd (k := 0) c φ

private lemma realize_paramTerm {M : Type*} [setLang.Structure M] {α : Type} {n k : ℕ}
    (c : Fin n → α) (v : α → M) (t : setLang.Term (Empty ⊕ Fin (n + k))) (xs : Fin k → M) :
    Term.realize (Sum.elim v xs) (paramTerm c t) =
      Term.realize (Sum.elim emptyEnv (Fin.append (v ∘ c) xs)) t := by
  cases t with
  | func f _ => exact Empty.elim f
  | var u =>
    cases u with
    | inl e => exact Empty.elim e
    | inr i =>
      refine Fin.addCases ?_ ?_ i
      · intro j; simp [paramTerm, Fin.append_left]
      · intro j; simp [paramTerm, Fin.append_right]

private lemma append_snoc {M : Type*} {n k : ℕ} (u : Fin n → M) (xs : Fin k → M) (a : M) :
    Fin.snoc (Fin.append u xs) a = Fin.append u (Fin.snoc xs a) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · have hl : (Fin.last (n + k) : Fin (n + (k + 1))) = Fin.natAdd n (Fin.last k) := by
      ext; simp
    rw [Fin.snoc_last]
    change a = Fin.append u (Fin.snoc xs a) (Fin.last (n + k))
    rw [hl, Fin.append_right, Fin.snoc_last]
  · intro j
    rw [Fin.snoc_castSucc]
    refine Fin.addCases ?_ ?_ j
    · intro l
      have h1 : (Fin.castAdd k l).castSucc = Fin.castAdd (k + 1) l := by ext; simp
      rw [h1, Fin.append_left, Fin.append_left]
    · intro l
      have h1 : (Fin.natAdd n l).castSucc = Fin.natAdd n l.castSucc := by ext; simp
      rw [h1, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

private lemma realize_paramBd {M : Type*} [setLang.Structure M] {α : Type} {n : ℕ}
    (c : Fin n → α) (v : α → M) :
    ∀ {k : ℕ} (φ : setLang.BoundedFormula Empty (n + k)) (xs : Fin k → M),
      (paramBd c φ).Realize v xs ↔ φ.Realize emptyEnv (Fin.append (v ∘ c) xs)
  | _, .falsum, _ => by simp [paramBd, BoundedFormula.Realize]
  | _, .equal t₁ t₂, xs => by
    simp only [paramBd, BoundedFormula.Realize, realize_paramTerm]
  | _, .rel r ts, xs => by
    simp only [paramBd, BoundedFormula.Realize]
    have h : (fun i => Term.realize (Sum.elim v xs) (paramTerm c (ts i))) =
        (fun i => Term.realize (Sum.elim emptyEnv (Fin.append (v ∘ c) xs)) (ts i)) := by
      funext i; exact realize_paramTerm c v (ts i) xs
    rw [h]
  | _, .imp φ ψ, xs => by
    simp only [paramBd, BoundedFormula.realize_imp,
      realize_paramBd c v φ xs, realize_paramBd c v ψ xs]
  | _, .all φ, xs => by
    simp only [paramBd, BoundedFormula.realize_all]
    constructor <;> intro h a
    · have ha := (realize_paramBd c v φ (Fin.snoc xs a)).mp (h a)
      rwa [← append_snoc] at ha
    · apply (realize_paramBd c v φ (Fin.snoc xs a)).mpr
      rw [← append_snoc]
      exact h a

private lemma realize_paramFormula {M : Type*} [setLang.Structure M] {α : Type} {n : ℕ}
    (c : Fin n → α) (v : α → M) (φ : setLang.BoundedFormula Empty n) :
    (paramFormula c φ).Realize v ↔ φ.Realize emptyEnv (v ∘ c) := by
  change (paramBd (k := 0) c φ).Realize v default ↔ _
  rw [realize_paramBd]
  have h : Fin.append (v ∘ c) (default : Fin 0 → M) = v ∘ c := by
    funext i
    have hi : i = Fin.castAdd 0 i := by ext; rfl
    conv_lhs => rw [hi]
    exact Fin.append_left (v ∘ c) _ i
  rw [h]

private def paramSent {α : Type} {n : ℕ} (c : Fin n → α)
    (φ : setLang.BoundedFormula Empty n) : setLang[[α]].Sentence :=
  Formula.equivSentence (paramFormula c φ)

private lemma realize_paramSent {M : Type*} [setLang.Structure M] {α : Type}
    [setLang[[α]].Structure M] [(setLang.lhomWithConstants α).IsExpansionOn M]
    {n : ℕ} (c : Fin n → α) (φ : setLang.BoundedFormula Empty n) :
    (M ⊨ paramSent c φ) ↔ φ.Realize emptyEnv (fun i => (↑(setLang.con (c i)) : M)) := by
  rw [paramSent, Formula.realize_equivSentence, realize_paramFormula]
  rfl

private abbrev constStruct {α : Type} {N : Type} (v : α → N) :
    (constantsOn α).Structure N where
  funMap := fun {n} f _ => match n, f with | 0, c => v c
  RelMap := fun {_} r _ => Empty.elim r

private abbrev withConstStruct {α : Type} {N : Type} [setLang.Structure N] (v : α → N) :
    setLang[[α]].Structure N :=
  letI : (constantsOn α).Structure N := constStruct v
  inferInstance

private lemma realize_paramSent_constStruct {α : Type} {N : Type} [setLang.Structure N]
    (v : α → N) {n : ℕ} (c : Fin n → α) (φ : setLang.BoundedFormula Empty n) :
    (@Sentence.Realize setLang[[α]] N (withConstStruct v) (paramSent c φ)) ↔
      φ.Realize emptyEnv (v ∘ c) := by
  let : (constantsOn α).Structure N := constStruct v
  have : (setLang.lhomWithConstants α).IsExpansionOn N := withConstants_expansion setLang α
  exact realize_paramSent c φ

private def conjList {m : ℕ} : List (setLang.BoundedFormula Empty m) →
    setLang.BoundedFormula Empty m
  | [] => ∼⊥
  | φ :: rest => φ ⊓ conjList rest

private lemma realize_conjList {M : Type*} [setLang.Structure M] {m : ℕ}
    (L : List (setLang.BoundedFormula Empty m)) (xs : Fin m → M) :
    (conjList L).Realize emptyEnv xs ↔ ∀ φ ∈ L, φ.Realize emptyEnv xs := by
  induction L with
  | nil =>
    simp [conjList, BoundedFormula.realize_not, BoundedFormula.realize_bot]
  | cons φ rest ih =>
    simp [conjList, BoundedFormula.realize_inf, ih]

private def sigmaTaskA (L : List (setLang.BoundedFormula Empty 1)) : setLang.Sentence :=
  ∀' ∀' (mapBdSet ![0] sIsTrans ⟹ sMem (sBd 1) (sBd 0) ⟹
    ∃' ∃' (mapBdSet ![2] sIsTrans ⊓ mapBdSet ![2] sIsCountable ⊓ sMem (sBd 3) (sBd 2) ⊓
      conjList (L.map fun φ => mapBdSet ![0, 1] (sRelativizeTo φ) ⇔
        mapBdSet ![2, 3] (sRelativizeTo φ))))

private lemma zfset_models_sigmaTaskA (L : List (setLang.BoundedFormula Empty 1)) :
    ZFSet.{0} ⊨ sigmaTaskA L := by
  rw [realize_sentence_set]
  simp only [sigmaTaskA, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_sMem, memOf_zfset,
    realize_mapBdSet, realize_conjList, snoc_emptyFin, snoc_vec1, snoc_vec2, snoc_vec3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  intro A x hA hx
  have hcA : (![A, x] : Fin 2 → ZFSet.{0}) ∘ ![0] = ![A] := by funext i; fin_cases i; rfl
  rw [hcA, zfset_realize_sIsTrans] at hA
  rcases zfset_exists_countable_elem_equiv A x hA hx with ⟨B, x', hB, hBcnt, hx'B, hEq⟩
  refine ⟨B, x', ⟨⟨?_, ?_⟩, hx'B⟩, ?_⟩
  · have hcB : (![A, x, B, x'] : Fin 4 → ZFSet.{0}) ∘ ![2] = ![B] := by funext i; fin_cases i; rfl
    rw [hcB, zfset_realize_sIsTrans]; exact hB
  · have hcB : (![A, x, B, x'] : Fin 4 → ZFSet.{0}) ∘ ![2] = ![B] := by funext i; fin_cases i; rfl
    rw [hcB]; exact hBcnt
  · intro ψ hψ
    rcases List.mem_map.mp hψ with ⟨φ, _, rfl⟩
    simp only [BoundedFormula.realize_iff, realize_mapBdSet]
    have hc1 : (![A, x, B, x'] : Fin 4 → ZFSet.{0}) ∘ ![0, 1] = ![A, x] := by
      funext i; fin_cases i <;> rfl
    have hc2 : (![A, x, B, x'] : Fin 4 → ZFSet.{0}) ∘ ![2, 3] = ![B, x'] := by
      funext i; fin_cases i <;> rfl
    rw [hc1, hc2]
    exact hEq φ

private structure TaskBData (N : Type) where
  A : N
  B : N
  m : ℕ
  a : Fin m → N
  b : Fin m → N
  aNew : N

private lemma countable_taskBData (N : Type) [Countable N] : Countable (TaskBData N) := by
  let f : TaskBData N → N × N × (Σ m : ℕ, (Fin m → N) × (Fin m → N)) × N :=
    fun t => (t.A, t.B, ⟨t.m, (t.a, t.b)⟩, t.aNew)
  have hf : Function.Injective f := by
    intro t₁ t₂ h
    cases t₁; cases t₂
    simp only [f, Prod.mk.injEq, Sigma.mk.inj_iff] at h
    rcases h with ⟨rfl, rfl, ⟨rfl, hheq⟩, rfl⟩
    have hpair := eq_of_heq hheq
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    rfl
  exact Function.Injective.countable hf

private lemma withConstants_card_le_aleph0 (α : Type) [Countable α] :
    (setLang[[α]]).card ≤ Cardinal.aleph0 := by
  have h1 : setLang.card ≤ Cardinal.aleph0 := setLang_card_le_aleph0
  have h2 : (constantsOn α).card ≤ Cardinal.aleph0 := by
    have hcard_eq : (constantsOn α).card = Cardinal.mk α := by
      apply Cardinal.mk_congr
      exact
        { toFun := fun s => match s with
            | Sum.inl ⟨0, c⟩ => c
            | Sum.inr ⟨_, r⟩ => Empty.elim r
          invFun := fun c => Sum.inl ⟨0, c⟩
          left_inv := fun s => match s with
            | Sum.inl ⟨0, _⟩ => rfl
            | Sum.inr ⟨_, r⟩ => Empty.elim r
          right_inv := fun _ => rfl }
    rw [hcard_eq]
    exact Cardinal.mk_le_aleph0
  have hsum : (setLang[[α]]).card = setLang.card + (constantsOn α).card := by
    simp [Language.withConstants, Language.card_sum]
  rw [hsum]
  exact Cardinal.add_le_aleph0.mpr ⟨h1, h2⟩

private lemma infinite_of_models_zf (N : Type) [setLang.Structure N]
    (heq : ∀ σ : setLang.Sentence, (N ⊨ σ) ↔ (ZFSet.{0} ⊨ σ)) : Infinite N := by
  apply not_finite_iff_infinite.mp
  intro hfin
  have : Finite N := hfin
  rcases Finite.exists_equiv_fin N with ⟨k, ⟨e⟩⟩

  have : ZFSet.{0} ⊨ zfTheory := zfset_models_zfTheory
  have hinf : N ⊨ zfInfinity := (heq zfInfinity).mpr
    (Theory.realize_sentence_of_mem zfTheory (by left; left; simp))
  have hfound : N ⊨ zfFoundation := (heq zfFoundation).mpr
    (Theory.realize_sentence_of_mem zfTheory (by left; left; simp))
  rw [realize_sentence_set] at hinf hfound
  simp only [zfInfinity, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_not, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, BoundedFormula.realize_sup, realize_sMem, realize_sEq,
    snoc_emptyFin, snoc_vec1, snoc_vec2, snoc_vec3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hinf
  simp only [zfFoundation, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    realize_sMem, snoc_emptyFin, snoc_vec1, snoc_vec2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hfound
  have hpair : N ⊨ zfPairing := (heq zfPairing).mpr
    (Theory.realize_sentence_of_mem zfTheory (by left; left; simp))
  rw [realize_sentence_set] at hpair
  simp only [zfPairing, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_sup, realize_sMem, realize_sEq,
    snoc_emptyFin, snoc_vec1, snoc_vec2, snoc_vec3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpair
  have hirrefl : ∀ x : N, ¬ memOf x x := by
    intro x hxx
    rcases hpair x x with ⟨p, hp⟩
    have hxp : memOf x p := (hp x).mpr (Or.inl rfl)
    rcases hfound p ⟨x, hxp⟩ with ⟨y, hyp, hymin⟩
    have hyx : y = x := by rcases (hp y).mp hyp with rfl | rfl <;> rfl
    rw [hyx] at hymin
    exact hymin x ⟨hxx, hxp⟩
  rcases hinf with ⟨I, ⟨z0, hz0I, _⟩, hsucc⟩
  let seq : ℕ → {w : N // memOf w I} := Nat.rec ⟨z0, hz0I⟩ fun _ prev =>
    ⟨Classical.choose (hsucc prev.1 prev.2), (Classical.choose_spec (hsucc prev.1 prev.2)).1⟩
  have hseq_step : ∀ n (z : N), memOf z (seq (n + 1)).1 ↔ memOf z (seq n).1 ∨ z = (seq n).1 :=
    fun n z => (Classical.choose_spec (hsucc (seq n).1 (seq n).2)).2 z
  have hseq_mem : ∀ m n, m < n → memOf (seq m).1 (seq n).1 := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ n ih =>
      rw [hseq_step]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
      · exact Or.inl (ih hlt)
      · exact Or.inr rfl
  have hseq_inj : Function.Injective (fun n => (seq n).1) := by
    intro m n hmn
    by_contra hne
    dsimp only at hmn
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := hseq_mem m n hlt
      rw [hmn] at hm
      exact hirrefl _ hm
    · have hm := hseq_mem n m hgt
      rw [← hmn] at hm
      exact hirrefl _ hm
  have : Finite ℕ := Finite.of_injective _ hseq_inj
  exact not_finite ℕ

private lemma extend_step (N : Type) [setLang.Structure N] [Nonempty N] [Countable N]
    (heq : ∀ σ : setLang.Sentence, (N ⊨ σ) ↔ (ZFSet.{0} ⊨ σ)) :
    ∃ (N' : Type) (_ : setLang.Structure N') (_ : Nonempty N') (_ : Countable N') (e : N → N'),
      (∀ (m : ℕ) (φ : setLang.BoundedFormula Empty m) (xs : Fin m → N),
        φ.Realize emptyEnv (e ∘ xs) ↔ φ.Realize emptyEnv xs) ∧
      (∀ A x : N, sIsTrans.Realize emptyEnv ![A] → memOf x A →
        ∃ B x' : N', sIsTrans.Realize emptyEnv ![B] ∧ sIsCountable.Realize emptyEnv ![B] ∧
          memOf x' B ∧ ∀ φ : setLang.BoundedFormula Empty 1,
            (sRelativizeTo φ).Realize emptyEnv ![e A, e x] ↔
              (sRelativizeTo φ).Realize emptyEnv ![B, x']) ∧
      (∀ (A B : N) (m : ℕ) (a b : Fin m → N) (aNew : N),
        (∀ φ : setLang.BoundedFormula Empty m,
          (sRelativizeTo φ).Realize emptyEnv (Fin.cons A a) ↔
            (sRelativizeTo φ).Realize emptyEnv (Fin.cons B b)) →
        memOf aNew A →
        ∃ bNew : N', memOf bNew (e B) ∧
          ∀ ψ : setLang.BoundedFormula Empty (m + 1),
            (sRelativizeTo ψ).Realize emptyEnv (Fin.cons (e A) (Fin.snoc (e ∘ a) (e aNew))) ↔
              (sRelativizeTo ψ).Realize emptyEnv (Fin.cons (e B) (Fin.snoc (e ∘ b) bNew))) := by
  let TaskA := { p : N × N // sIsTrans.Realize emptyEnv ![p.1] ∧ memOf p.2 p.1 }
  let TaskB := { t : TaskBData N //
    (∀ φ : setLang.BoundedFormula Empty t.m,
      (sRelativizeTo φ).Realize emptyEnv (Fin.cons t.A t.a) ↔
        (sRelativizeTo φ).Realize emptyEnv (Fin.cons t.B t.b)) ∧ memOf t.aNew t.A }
  let CIdx := N ⊕ (TaskA × Fin 2) ⊕ TaskB
  have : Countable (TaskBData N) := countable_taskBData N
  have : Countable TaskA := inferInstance
  have : Countable TaskB := inferInstance
  have hCIdx_cnt : Countable CIdx := inferInstance
  let cN : N → CIdx := Sum.inl
  let cAB : TaskA → CIdx := fun t => Sum.inr (Sum.inl (t, 0))
  let cAx : TaskA → CIdx := fun t => Sum.inr (Sum.inl (t, 1))
  let cBb : TaskB → CIdx := fun t => Sum.inr (Sum.inr t)
  let sA_trans : TaskA → setLang[[CIdx]].Sentence :=
    fun t => paramSent ![cAB t] sIsTrans
  let sA_cnt : TaskA → setLang[[CIdx]].Sentence :=
    fun t => paramSent ![cAB t] sIsCountable
  let sA_mem : TaskA → setLang[[CIdx]].Sentence :=
    fun t => paramSent ![cAx t, cAB t] (sMem (sBd 0) (sBd 1))
  let sA_eq : TaskA → setLang.BoundedFormula Empty 1 → setLang[[CIdx]].Sentence :=
    fun t φ => paramSent ![cN t.1.1, cN t.1.2, cAB t, cAx t]
      (mapBdSet ![0, 1] (sRelativizeTo φ) ⇔ mapBdSet ![2, 3] (sRelativizeTo φ))
  let sB_mem : TaskB → setLang[[CIdx]].Sentence :=
    fun t => paramSent ![cBb t, cN t.1.B] (sMem (sBd 0) (sBd 1))
  let sB_eq : (t : TaskB) → setLang.BoundedFormula Empty (t.1.m + 1) → setLang[[CIdx]].Sentence :=
    fun t ψ =>
      let args : Fin ((t.1.m + 2) + (t.1.m + 2)) → CIdx :=
        Fin.append (Fin.cons (cN t.1.A) (Fin.snoc (fun i => cN (t.1.a i)) (cN t.1.aNew)))
          (Fin.cons (cN t.1.B) (Fin.snoc (fun i => cN (t.1.b i)) (cBb t)))
      let σL : Fin (t.1.m + 2) → Fin ((t.1.m + 2) + (t.1.m + 2)) := Fin.castAdd (t.1.m + 2)
      let σR : Fin (t.1.m + 2) → Fin ((t.1.m + 2) + (t.1.m + 2)) := Fin.natAdd (t.1.m + 2)
      paramSent args (mapBdSet σL (sRelativizeTo ψ) ⇔ mapBdSet σR (sRelativizeTo ψ))
  let diagN : setLang[[CIdx]].Theory :=
    { σ | ∃ (m : ℕ) (φ : setLang.BoundedFormula Empty m) (xs : Fin m → N),
        φ.Realize emptyEnv xs ∧ σ = paramSent (fun i => cN (xs i)) φ }
  let thA : setLang[[CIdx]].Theory :=
    { σ | ∃ t : TaskA, σ = sA_trans t ∨ σ = sA_cnt t ∨ σ = sA_mem t ∨
        ∃ φ : setLang.BoundedFormula Empty 1, σ = sA_eq t φ }
  let thB : setLang[[CIdx]].Theory :=
    { σ | ∃ t : TaskB, σ = sB_mem t ∨
        ∃ ψ : setLang.BoundedFormula Empty (t.1.m + 1), σ = sB_eq t ψ }
  let Text : setLang[[CIdx]].Theory := diagN ∪ thA ∪ thB
  -- Finite satisfiability of Text in N
  have hfin : Text.IsFinitelySatisfiable := by
    classical
    intro S hS
    have hA_wit : ∀ t : TaskA, ∃ wB wx' : N,
        sIsTrans.Realize emptyEnv ![wB] ∧ sIsCountable.Realize emptyEnv ![wB] ∧ memOf wx' wB ∧
        ∀ σ ∈ S, (∃ φ : setLang.BoundedFormula Empty 1, σ = sA_eq t φ) →
          ∃ φ : setLang.BoundedFormula Empty 1, σ = sA_eq t φ ∧
            ((sRelativizeTo φ).Realize emptyEnv ![t.1.1, t.1.2] ↔
              (sRelativizeTo φ).Realize emptyEnv ![wB, wx']) := by
      intro t
      let L : List (setLang.BoundedFormula Empty 1) :=
        S.toList.filterMap fun σ =>
          if h : ∃ φ : setLang.BoundedFormula Empty 1, σ = sA_eq t φ then
            some (Classical.choose h)
          else none
      have hN_sig : N ⊨ sigmaTaskA L := (heq (sigmaTaskA L)).mpr (zfset_models_sigmaTaskA L)
      rw [realize_sentence_set] at hN_sig
      simp only [sigmaTaskA, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_sMem,
        realize_mapBdSet, realize_conjList, snoc_emptyFin, snoc_vec1, snoc_vec2, snoc_vec3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hN_sig
      have hcA : (![t.1.1, t.1.2] : Fin 2 → N) ∘ ![0] = ![t.1.1] := by funext i; fin_cases i; rfl
      rcases hN_sig t.1.1 t.1.2 (by rw [hcA]; exact t.2.1) t.2.2 with
        ⟨wB, wx', ⟨⟨hwBt, hwBc⟩, hwx'⟩, hL⟩
      have hcB : (![t.1.1, t.1.2, wB, wx'] : Fin 4 → N) ∘ ![2] = ![wB] := by
        funext i; fin_cases i; rfl
      rw [hcB] at hwBt hwBc
      refine ⟨wB, wx', hwBt, hwBc, hwx', ?_⟩
      intro σ hσS hEx
      let φ' := Classical.choose hEx
      have hφ'eq : σ = sA_eq t φ' := Classical.choose_spec hEx
      have hφ'mem : φ' ∈ L := by
        rw [List.mem_filterMap]
        refine ⟨σ, Finset.mem_toList.mpr hσS, ?_⟩
        simp [hEx, φ']
      have hψ := hL _ (List.mem_map.mpr ⟨φ', hφ'mem, rfl⟩)
      simp only [BoundedFormula.realize_iff, realize_mapBdSet] at hψ
      have hc1 : (![t.1.1, t.1.2, wB, wx'] : Fin 4 → N) ∘ ![0, 1] = ![t.1.1, t.1.2] := by
        funext i; fin_cases i <;> rfl
      have hc2 : (![t.1.1, t.1.2, wB, wx'] : Fin 4 → N) ∘ ![2, 3] = ![wB, wx'] := by
        funext i; fin_cases i <;> rfl
      rw [hc1, hc2] at hψ
      exact ⟨φ', hφ'eq, hψ⟩
    have hB_wit : ∀ t : TaskB, ∃ wb : N, memOf wb t.1.B ∧
        ∀ σ ∈ S, (∃ ψ : setLang.BoundedFormula Empty (t.1.m + 1), σ = sB_eq t ψ) →
          ∃ ψ : setLang.BoundedFormula Empty (t.1.m + 1), σ = sB_eq t ψ ∧
            ((sRelativizeTo ψ).Realize emptyEnv (Fin.cons t.1.A (Fin.snoc t.1.a t.1.aNew)) ↔
              (sRelativizeTo ψ).Realize emptyEnv (Fin.cons t.1.B (Fin.snoc t.1.b wb))) := by
      intro t
      let L : List (setLang.BoundedFormula Empty (t.1.m + 1)) :=
        S.toList.filterMap fun σ =>
          if h : ∃ ψ : setLang.BoundedFormula Empty (t.1.m + 1), σ = sB_eq t ψ then
            some (Classical.choose h)
          else none
      let signed : List (setLang.BoundedFormula Empty (t.1.m + 1)) :=
        L.map fun ψ =>
          if (sRelativizeTo ψ).Realize emptyEnv (Fin.cons t.1.A (Fin.snoc t.1.a t.1.aNew)) then
            ψ
          else ∼ψ
      -- Check that `a` and `b` lie in `A` and `B`? Wait: `t.2.1` holds for ANY `φ`!
      -- Even simpler: prove `∃' (conjList signed)` directly using `sRelativizeTo` on `∀' (∼ ...)`!
      let θ : setLang.BoundedFormula Empty t.1.m := ∃' (conjList signed)
      have hA_sat : (sRelativizeTo θ).Realize emptyEnv (Fin.cons t.1.A t.1.a) := by
        simp only [θ, sRelativizeTo, BoundedFormula.realize_imp, BoundedFormula.Realize,
          realize_sMem]
        intro hall
        let ysA : Fin (t.1.m + 1) → N := Fin.cons t.1.A t.1.a
        have ha_mem : memOf (@Fin.snoc (t.1.m + 1) (fun _ => N) ysA t.1.aNew (Fin.last (t.1.m + 1)))
            (@Fin.snoc (t.1.m + 1) (fun _ => N) ysA t.1.aNew 0) := by
          simpa [ysA] using t.2.2
        apply hall t.1.aNew ha_mem
        have hsnoc : @Fin.snoc (t.1.m + 1) (fun _ => N) ysA t.1.aNew =
            Fin.cons t.1.A (Fin.snoc t.1.a t.1.aNew) := by
          funext i
          refine Fin.cases (by simp [ysA]) (fun j => Fin.lastCases (by simp [ysA]) (fun l => by
            have hl : l.castSucc.succ = l.succ.castSucc := rfl
            rw [hl, Fin.snoc_castSucc]; simp [ysA]) j) i
        change (sRelativizeTo (conjList signed)).Realize emptyEnv
          (@Fin.snoc (t.1.m + 1) (fun _ => N) ysA t.1.aNew)
        rw [hsnoc]
        have hconj_rel : ∀ (M_ : Type) [setLang.Structure M_] (A_ : M_)
            (ys : Fin (t.1.m + 1) → M_) (Ls : List (setLang.BoundedFormula Empty (t.1.m + 1))),
            (sRelativizeTo (conjList Ls)).Realize emptyEnv (Fin.cons A_ ys) ↔
              ∀ χ ∈ Ls, (sRelativizeTo χ).Realize emptyEnv (Fin.cons A_ ys) := by
          intro M_ _ A_ ys Ls
          induction Ls with
          | nil =>
            simp [conjList, sRelativizeTo_not, sRelativizeTo_bot, BoundedFormula.realize_not,
              BoundedFormula.realize_bot]
          | cons χ rest ih =>
            simp [conjList, sRelativizeTo_inf, BoundedFormula.realize_inf, ih]
        rw [hconj_rel]
        intro χ hχ
        rcases List.mem_map.mp hχ with ⟨ψ, _, rfl⟩
        by_cases hψ : (sRelativizeTo ψ).Realize emptyEnv (Fin.cons t.1.A (Fin.snoc t.1.a t.1.aNew))
        · simp [hψ]
        · simp [hψ, sRelativizeTo_not, BoundedFormula.realize_not]
      have hB_sat : (sRelativizeTo θ).Realize emptyEnv (Fin.cons t.1.B t.1.b) :=
        (t.2.1 θ).mp hA_sat
      simp only [θ, sRelativizeTo, BoundedFormula.realize_imp, BoundedFormula.Realize,
        realize_sMem] at hB_sat
      let ysB : Fin (t.1.m + 1) → N := Fin.cons t.1.B t.1.b
      have hB_ex : ∃ wb : N,
          memOf (@Fin.snoc (t.1.m + 1) (fun _ => N) ysB wb (Fin.last (t.1.m + 1)))
            (@Fin.snoc (t.1.m + 1) (fun _ => N) ysB wb 0) ∧
          (sRelativizeTo (conjList signed)).Realize emptyEnv
            (@Fin.snoc (t.1.m + 1) (fun _ => N) ysB wb) := by
        by_contra hno
        apply hB_sat
        intro wb hwb hsat
        exact hno ⟨wb, hwb, hsat⟩
      rcases hB_ex with ⟨wb, hwb_mem, hwb_sat⟩
      have hwbB : memOf wb t.1.B := by simpa [ysB] using hwb_mem
      have hsnocB : @Fin.snoc (t.1.m + 1) (fun _ => N) ysB wb =
          Fin.cons t.1.B (Fin.snoc t.1.b wb) := by
        funext i
        refine Fin.cases (by simp [ysB]) (fun j => Fin.lastCases (by simp [ysB]) (fun l => by
          have hl : l.castSucc.succ = l.succ.castSucc := rfl
          rw [hl, Fin.snoc_castSucc]; simp [ysB]) j) i
      rw [hsnocB] at hwb_sat
      have hconj_rel : ∀ (Ls : List (setLang.BoundedFormula Empty (t.1.m + 1))),
          (sRelativizeTo (conjList Ls)).Realize emptyEnv (Fin.cons t.1.B (Fin.snoc t.1.b wb)) ↔
            ∀ χ ∈ Ls, (sRelativizeTo χ).Realize emptyEnv (Fin.cons t.1.B (Fin.snoc t.1.b wb)) := by
        intro Ls
        induction Ls with
        | nil =>
          simp [conjList, sRelativizeTo_not, sRelativizeTo_bot, BoundedFormula.realize_not,
            BoundedFormula.realize_bot]
        | cons χ rest ih =>
          simp [conjList, sRelativizeTo_inf, BoundedFormula.realize_inf, ih]
      rw [hconj_rel] at hwb_sat
      refine ⟨wb, hwbB, ?_⟩
      intro σ hσS hEx
      let ψ' := Classical.choose hEx
      have hψ'eq : σ = sB_eq t ψ' := Classical.choose_spec hEx
      have hψ'mem : ψ' ∈ L := by
        rw [List.mem_filterMap]
        refine ⟨σ, Finset.mem_toList.mpr hσS, ?_⟩
        simp [hEx, ψ']
      have hsat' := hwb_sat _ (List.mem_map.mpr ⟨ψ', hψ'mem, rfl⟩)
      refine ⟨ψ', hψ'eq, ?_⟩
      by_cases hψ : (sRelativizeTo ψ').Realize emptyEnv (Fin.cons t.1.A (Fin.snoc t.1.a t.1.aNew))
      · simp only [hψ, ↓reduceIte] at hsat'
        exact ⟨fun _ => hsat', fun _ => hψ⟩
      · simp only [hψ, ↓reduceIte, sRelativizeTo_not, BoundedFormula.realize_not] at hsat'
        exact ⟨fun h => absurd h hψ, fun h => absurd h hsat'⟩
    -- Build constant interpretation val : CIdx → N
    let val : CIdx → N := fun c =>
      match c with
      | Sum.inl a => a
      | Sum.inr (Sum.inl (t, i)) =>
        if i = 0 then Classical.choose (hA_wit t)
        else Classical.choose (Classical.choose_spec (hA_wit t))
      | Sum.inr (Sum.inr t) => Classical.choose (hB_wit t)
    let st : setLang[[CIdx]].Structure N := withConstStruct val
    have hmodS : @Theory.Model setLang[[CIdx]] N st (S : setLang[[CIdx]].Theory) := by
      rw [Theory.model_iff]
      intro σ hσS
      have hσT : σ ∈ Text := hS hσS
      rcases hσT with (hdiag | hA) | hB
      · rcases hdiag with ⟨m, φ, xs, hφ, rfl⟩
        rw [realize_paramSent_constStruct]
        have hc : (val ∘ fun i => cN (xs i)) = xs := rfl
        rw [hc]
        exact hφ
      · rcases hA with ⟨t, rfl | rfl | rfl | ⟨φ, rfl⟩⟩
        · rw [realize_paramSent_constStruct]
          have hc : val ∘ ![cAB t] = ![Classical.choose (hA_wit t)] := by
            funext i; fin_cases i; rfl
          rw [hc]
          exact (Classical.choose_spec (Classical.choose_spec (hA_wit t))).1
        · rw [realize_paramSent_constStruct]
          have hc : val ∘ ![cAB t] = ![Classical.choose (hA_wit t)] := by
            funext i; fin_cases i; rfl
          rw [hc]
          exact (Classical.choose_spec (Classical.choose_spec (hA_wit t))).2.1
        · rw [realize_paramSent_constStruct, realize_sMem]
          exact (Classical.choose_spec (Classical.choose_spec (hA_wit t))).2.2.1
        · rcases (Classical.choose_spec (Classical.choose_spec (hA_wit t))).2.2.2
              (sA_eq t φ) hσS ⟨φ, rfl⟩ with ⟨φ', hφ'eq, hiff⟩
          rw [hφ'eq, realize_paramSent_constStruct]
          simp only [BoundedFormula.realize_iff, realize_mapBdSet]
          have hc1 : (val ∘ ![cN t.1.1, cN t.1.2, cAB t, cAx t]) ∘ ![0, 1] = ![t.1.1, t.1.2] := by
            funext i; fin_cases i <;> rfl
          have hc2 : (val ∘ ![cN t.1.1, cN t.1.2, cAB t, cAx t]) ∘ ![2, 3] =
              ![Classical.choose (hA_wit t),
                Classical.choose (Classical.choose_spec (hA_wit t))] := by
            funext i; fin_cases i <;> rfl
          rw [hc1, hc2]
          exact hiff
      · rcases hB with ⟨t, rfl | ⟨ψ, rfl⟩⟩
        · rw [realize_paramSent_constStruct, realize_sMem]
          exact (Classical.choose_spec (hB_wit t)).1
        · rcases (Classical.choose_spec (hB_wit t)).2 (sB_eq t ψ) hσS ⟨ψ, rfl⟩ with
            ⟨ψ', hψ'eq, hiff⟩
          rw [hψ'eq, realize_paramSent_constStruct]
          simp only [BoundedFormula.realize_iff, realize_mapBdSet]
          have hcL : (val ∘ Fin.append
              (Fin.cons (cN t.1.A) (Fin.snoc (fun i => cN (t.1.a i)) (cN t.1.aNew)))
              (Fin.cons (cN t.1.B) (Fin.snoc (fun i => cN (t.1.b i)) (cBb t)))) ∘
              Fin.castAdd (t.1.m + 2) = Fin.cons t.1.A (Fin.snoc t.1.a t.1.aNew) := by
            funext i
            simp only [Function.comp, Fin.append_left]
            refine Fin.cases (by simp [val, cN])
              (fun j => Fin.lastCases (by simp [val, cN]) (fun l => by simp [val, cN]) j) i
          have hcR : (val ∘ Fin.append
              (Fin.cons (cN t.1.A) (Fin.snoc (fun i => cN (t.1.a i)) (cN t.1.aNew)))
              (Fin.cons (cN t.1.B) (Fin.snoc (fun i => cN (t.1.b i)) (cBb t)))) ∘
              Fin.natAdd (t.1.m + 2) =
              Fin.cons t.1.B (Fin.snoc t.1.b (Classical.choose (hB_wit t))) := by
            funext i
            simp only [Function.comp, Fin.append_right]
            refine Fin.cases (by simp [val, cN]) (fun j => Fin.lastCases (by simp [val, cBb])
              (fun l => by simp [val, cN]) j) i
          rw [hcL, hcR]
          exact hiff
    exact ⟨@Theory.ModelType.of setLang[[CIdx]]
      (S : setLang[[CIdx]].Theory) N st hmodS inferInstance⟩
  -- Apply Compactness + Downward Löwenheim-Skolem
  have hsat : Text.IsSatisfiable := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr hfin
  rcases hsat with ⟨K⟩
  have hK_mod : (K : Type) ⊨ Text := inferInstance
  -- Show K is infinite because N injects into K via cN
  have hN_inf : Infinite N := infinite_of_models_zf N heq
  let eK : N → K := fun a => ↑(setLang.con (cN a))
  have heK_inj : Function.Injective eK := by
    intro a b hab
    by_contra hne
    have hneq_sent : paramSent ![cN a, cN b] (∼(sBd 0 =' sBd 1)) ∈ Text := by
      left; left
      refine ⟨2, ∼(sBd 0 =' sBd 1), ![a, b], ?_, ?_⟩
      · exact hne
      · congr 1; funext i; fin_cases i <;> rfl
    let stK_set : setLang.Structure K := (setLang.lhomWithConstants CIdx).reduct K
    have : (setLang.lhomWithConstants CIdx).IsExpansionOn K :=
      LHom.isExpansionOn_reduct (setLang.lhomWithConstants CIdx) K
    have hsat_neq : K ⊨ paramSent ![cN a, cN b] (∼(sBd 0 =' sBd 1)) :=
      Theory.realize_sentence_of_mem Text hneq_sent
    rw [@realize_paramSent K stK_set CIdx _ this 2 ![cN a, cN b] ] at hsat_neq
    simp only [BoundedFormula.realize_not, realize_sEq] at hsat_neq
    exact hsat_neq hab
  have hK_inf : Infinite K := Infinite.of_injective eK heK_inj
  have hK_ge : Cardinal.aleph0.{0} ≤ Cardinal.mk K := Cardinal.aleph0_le_mk_iff.mpr hK_inf
  have h1 : Cardinal.aleph0.{0} ≤ Cardinal.aleph0.{0} := le_refl _
  have h2 : Cardinal.lift.{0, 0} (Cardinal.mk ↑(∅ : Set K)) ≤
      Cardinal.lift.{0, 0} Cardinal.aleph0.{0} := by simp
  have h3 : Cardinal.lift.{0, 0} (setLang[[CIdx]]).card ≤
      Cardinal.lift.{0, 0} Cardinal.aleph0.{0} := by
    simpa using withConstants_card_le_aleph0 CIdx
  have h4 : Cardinal.lift.{0, 0} Cardinal.aleph0.{0} ≤ Cardinal.lift.{0, 0} (Cardinal.mk K) := by
    simp [hK_ge]
  rcases exists_elementarySubstructure_card_eq setLang[[CIdx]] (∅ : Set K) Cardinal.aleph0.{0}
      h1 h2 h3 h4 with ⟨K', _, hK'card⟩
  have hK'cnt : Countable ↥K' :=
    Cardinal.mk_le_aleph0_iff.mp (le_of_eq (by simpa using hK'card))
  have hK'_mod : (↥K' : Type) ⊨ Text := by
    rw [Theory.model_iff]
    intro σ hσ
    exact (K'.subtype.map_sentence σ).mpr (Theory.realize_sentence_of_mem Text hσ)
  let stK' : setLang.Structure ↥K' := (setLang.lhomWithConstants CIdx).reduct ↥K'
  have hExpK' : (setLang.lhomWithConstants CIdx).IsExpansionOn ↥K' :=
    LHom.isExpansionOn_reduct (setLang.lhomWithConstants CIdx) ↥K'
  let e : N → ↥K' := fun a => ↑(setLang.con (cN a))
  have hK'_ne : Nonempty ↥K' := ⟨e (Classical.arbitrary N)⟩
  refine ⟨↥K', stK', hK'_ne, hK'cnt, e, ?_, ?_, ?_⟩
  · -- Elementary embedding
    intro m φ xs
    constructor
    · intro h
      by_contra hnot
      have hmem : paramSent (fun i => cN (xs i)) (∼φ) ∈ Text := by
        left; left; exact ⟨m, ∼φ, xs, BoundedFormula.realize_not.mpr hnot, rfl⟩
      have hsat' : (↥K' : Type) ⊨ paramSent (fun i => cN (xs i)) (∼φ) :=
        Theory.realize_sentence_of_mem Text hmem
      rw [@realize_paramSent ↥K' stK' CIdx _ hExpK' m _ (∼φ), BoundedFormula.realize_not] at hsat'
      exact hsat' h
    · intro h
      have hmem : paramSent (fun i => cN (xs i)) φ ∈ Text := by
        left; left; exact ⟨m, φ, xs, h, rfl⟩
      have hsat' : (↥K' : Type) ⊨ paramSent (fun i => cN (xs i)) φ :=
        Theory.realize_sentence_of_mem Text hmem
      rw [@realize_paramSent ↥K' stK' CIdx _ hExpK' m _ φ] at hsat'
      exact hsat'
  · -- TaskA realized
    intro A x hA hx
    let t : TaskA := ⟨(A, x), hA, hx⟩
    let B : ↥K' := ↑(setLang.con (cAB t))
    let x' : ↥K' := ↑(setLang.con (cAx t))
    refine ⟨B, x', ?_, ?_, ?_, ?_⟩
    · have hm : sA_trans t ∈ Text := by left; right; exact ⟨t, Or.inl rfl⟩
      have hs : (↥K' : Type) ⊨ sA_trans t := Theory.realize_sentence_of_mem Text hm
      rw [@realize_paramSent ↥K' stK' CIdx _ hExpK' 1 ![cAB t] sIsTrans] at hs
      have hc : (fun i : Fin 1 => (↑(setLang.con (![cAB t] i)) : ↥K')) = ![B] := by
        funext i; fin_cases i; rfl
      rwa [hc] at hs
    · have hm : sA_cnt t ∈ Text := by left; right; exact ⟨t, Or.inr (Or.inl rfl)⟩
      have hs : (↥K' : Type) ⊨ sA_cnt t := Theory.realize_sentence_of_mem Text hm
      rw [@realize_paramSent ↥K' stK' CIdx _ hExpK' 1 ![cAB t] sIsCountable] at hs
      have hc : (fun i : Fin 1 => (↑(setLang.con (![cAB t] i)) : ↥K')) = ![B] := by
        funext i; fin_cases i; rfl
      rwa [hc] at hs
    · have hm : sA_mem t ∈ Text := by left; right; exact ⟨t, Or.inr (Or.inr (Or.inl rfl))⟩
      have hs : (↥K' : Type) ⊨ sA_mem t := Theory.realize_sentence_of_mem Text hm
      rw [@realize_paramSent ↥K' stK' CIdx _ hExpK' 2 ![cAx t, cAB t], realize_sMem] at hs
      exact hs
    · intro φ
      have hm : sA_eq t φ ∈ Text := by
        left; right; exact ⟨t, Or.inr (Or.inr (Or.inr ⟨φ, rfl⟩))⟩
      have hs : (↥K' : Type) ⊨ sA_eq t φ := Theory.realize_sentence_of_mem Text hm
      rw [@realize_paramSent ↥K' stK' CIdx _ hExpK' 4] at hs
      simp only [BoundedFormula.realize_iff, realize_mapBdSet] at hs
      have hc1 : (fun i : Fin 4 => (↑(setLang.con (![cN A, cN x, cAB t, cAx t] i)) : ↥K')) ∘
          ![0, 1] = ![e A, e x] := by funext i; fin_cases i <;> rfl
      have hc2 : (fun i : Fin 4 => (↑(setLang.con (![cN A, cN x, cAB t, cAx t] i)) : ↥K')) ∘
          ![2, 3] = ![B, x'] := by funext i; fin_cases i <;> rfl
      rw [hc1, hc2] at hs
      exact hs
  · -- TaskB realized
    intro A B m a b aNew hAB haNew
    let t : TaskB := ⟨⟨A, B, m, a, b, aNew⟩, hAB, haNew⟩
    let bNew : ↥K' := ↑(setLang.con (cBb t))
    refine ⟨bNew, ?_, ?_⟩
    · have hm : sB_mem t ∈ Text := by right; exact ⟨t, Or.inl rfl⟩
      have hs : (↥K' : Type) ⊨ sB_mem t := Theory.realize_sentence_of_mem Text hm
      rw [@realize_paramSent ↥K' stK' CIdx _ hExpK' 2 ![cBb t, cN B], realize_sMem] at hs
      exact hs
    · intro ψ
      have hm : sB_eq t ψ ∈ Text := by right; exact ⟨t, Or.inr ⟨ψ, rfl⟩⟩
      have hs : (↥K' : Type) ⊨ sB_eq t ψ := Theory.realize_sentence_of_mem Text hm
      rw [@realize_paramSent ↥K' stK' CIdx _ hExpK' ((m + 2) + (m + 2))] at hs
      simp only [BoundedFormula.realize_iff, realize_mapBdSet] at hs
      have hcL : (fun i : Fin ((m + 2) + (m + 2)) => (↑(setLang.con (Fin.append
            (Fin.cons (cN A) (Fin.snoc (fun i => cN (a i)) (cN aNew)))
            (Fin.cons (cN B) (Fin.snoc (fun i => cN (b i)) (cBb t))) i)) : ↥K')) ∘
          Fin.castAdd (m + 2) = Fin.cons (e A) (Fin.snoc (e ∘ a) (e aNew)) := by
        funext i
        simp only [Function.comp, Fin.append_left]
        refine Fin.cases (by rfl) (fun j => Fin.lastCases (by simp [e])
          (fun l => by simp [e]) j) i
      have hcR : (fun i : Fin ((m + 2) + (m + 2)) => (↑(setLang.con (Fin.append
            (Fin.cons (cN A) (Fin.snoc (fun i => cN (a i)) (cN aNew)))
            (Fin.cons (cN B) (Fin.snoc (fun i => cN (b i)) (cBb t))) i)) : ↥K')) ∘
          Fin.natAdd (m + 2) = Fin.cons (e B) (Fin.snoc (e ∘ b) bNew) := by
        funext i
        simp only [Function.comp, Fin.append_right]
        refine Fin.cases (by rfl) (fun j => Fin.lastCases (by simp [bNew])
          (fun l => by simp [e]) j) i
      rw [hcL, hcR] at hs
      exact hs

/-! ### Building the ω-chain limit model `LimitM` -/

private structure ChainStage where
  carrier : Type
  instStruct : setLang.Structure carrier
  instNE : Nonempty carrier
  instCnt : Countable carrier
  elemEquiv : ∀ σ : setLang.Sentence, (@Sentence.Realize setLang carrier instStruct σ) ↔
    (ZFSet.{0} ⊨ σ)

private lemma exists_base_stage : Nonempty ChainStage := by
  have hinf : Infinite ZFSet.{0} := Infinite.of_injective natZF natZF_injective
  have hge : Cardinal.aleph0.{1} ≤ Cardinal.mk ZFSet.{0} := Cardinal.aleph0_le_mk_iff.mpr hinf
  have h1 : Cardinal.aleph0.{0} ≤ Cardinal.aleph0.{0} := le_refl _
  have h2 : Cardinal.lift.{0, 1} (Cardinal.mk ↑(∅ : Set ZFSet.{0})) ≤
      Cardinal.lift.{1, 0} Cardinal.aleph0.{0} := by simp
  have h3 : Cardinal.lift.{0, 0} setLang.card ≤ Cardinal.lift.{0, 0} Cardinal.aleph0.{0} := by
    simpa using setLang_card_le_aleph0
  have h4 : Cardinal.lift.{1, 0} Cardinal.aleph0.{0} ≤
      Cardinal.lift.{0, 1} (Cardinal.mk ZFSet.{0}) := by simp [hge]
  rcases exists_elementarySubstructure_card_eq setLang (∅ : Set ZFSet.{0}) Cardinal.aleph0.{0}
      h1 h2 h3 h4 with ⟨H0, _, hH0card⟩
  have hcard_eq : Cardinal.mk ↥H0 = Cardinal.lift.{1, 0} (Cardinal.mk ℕ) := by
    have : Cardinal.lift.{0, 1} (Cardinal.mk ↥H0) = Cardinal.lift.{1, 0} Cardinal.aleph0.{0} :=
      hH0card
    simpa using this
  rcases Cardinal.eq.mp hcard_eq with ⟨e0⟩
  let e : ℕ ≃ ↥H0 := (Equiv.ulift.symm.trans e0.symm)
  let st0 : setLang.Structure ℕ :=
    { funMap := fun {_} f _ => Empty.elim f
      RelMap := fun {_} r xs => Structure.RelMap r (fun i => e (xs i)) }
  let iso : @Language.Equiv setLang ℕ ↥H0 st0 _ :=
    { toEquiv := e
      map_fun' := fun {_} f _ => Empty.elim f
      map_rel' := fun {_} _ _ => Iff.rfl }
  refine ⟨⟨ℕ, st0, ⟨0⟩, inferInstance, fun σ => ?_⟩⟩
  let : setLang.Structure ℕ := st0
  have h1' : (ℕ ⊨ σ) ↔ (↥H0 ⊨ σ) := iso.toElementaryEmbedding.map_sentence σ
  have h2' : (↥H0 ⊨ σ) ↔ (ZFSet.{0} ⊨ σ) := H0.subtype.map_sentence σ
  exact h1'.trans h2'

private lemma build_saturated_model :
    ∃ (M : Type) (_ : setLang.Structure M) (_ : Nonempty M) (_ : Countable M),
      (∀ σ : setLang.Sentence, (M ⊨ σ) ↔ (ZFSet.{0} ⊨ σ)) ∧
      (∀ A x : M, sIsTrans.Realize emptyEnv ![A] → memOf x A →
        ∃ B x' : M, sIsTrans.Realize emptyEnv ![B] ∧ sIsCountable.Realize emptyEnv ![B] ∧
          memOf x' B ∧ ∀ φ : setLang.BoundedFormula Empty 1,
            (sRelativizeTo φ).Realize emptyEnv ![A, x] ↔
              (sRelativizeTo φ).Realize emptyEnv ![B, x']) ∧
      (∀ (A B : M) (m : ℕ) (a b : Fin m → M) (aNew : M),
        (∀ φ : setLang.BoundedFormula Empty m,
          (sRelativizeTo φ).Realize emptyEnv (Fin.cons A a) ↔
            (sRelativizeTo φ).Realize emptyEnv (Fin.cons B b)) →
        memOf aNew A →
        ∃ bNew : M, memOf bNew B ∧
          ∀ ψ : setLang.BoundedFormula Empty (m + 1),
            (sRelativizeTo ψ).Realize emptyEnv (Fin.cons A (Fin.snoc a aNew)) ↔
              (sRelativizeTo ψ).Realize emptyEnv (Fin.cons B (Fin.snoc b bNew))) := by
  -- Define chain and step embeddings together via Nat.rec
  let nextStage : (S : ChainStage) → Σ S' : ChainStage,
      { e : S.carrier → S'.carrier //
        (∀ (m : ℕ) (φ : setLang.BoundedFormula Empty m) (xs : Fin m → S.carrier),
          @BoundedFormula.Realize setLang S'.carrier S'.instStruct Empty m φ emptyEnv (e ∘ xs) ↔
            @BoundedFormula.Realize setLang S.carrier S.instStruct Empty m φ emptyEnv xs) ∧
        (∀ A x : S.carrier,
          @BoundedFormula.Realize setLang S.carrier S.instStruct Empty 1 sIsTrans emptyEnv ![A] →
          @memOf S.carrier S.instStruct x A →
          ∃ B x' : S'.carrier,
            @BoundedFormula.Realize setLang S'.carrier S'.instStruct
              Empty 1 sIsTrans emptyEnv ![B] ∧
            @BoundedFormula.Realize setLang S'.carrier S'.instStruct
              Empty 1 sIsCountable emptyEnv ![B] ∧
            @memOf S'.carrier S'.instStruct x' B ∧
            ∀ φ : setLang.BoundedFormula Empty 1,
              @BoundedFormula.Realize setLang S'.carrier S'.instStruct Empty 2 (sRelativizeTo φ)
                emptyEnv ![e A, e x] ↔
              @BoundedFormula.Realize setLang S'.carrier S'.instStruct Empty 2 (sRelativizeTo φ)
                emptyEnv ![B, x']) ∧
        (∀ (A B : S.carrier) (m : ℕ) (a b : Fin m → S.carrier) (aNew : S.carrier),
          (∀ φ : setLang.BoundedFormula Empty m,
            @BoundedFormula.Realize setLang S.carrier S.instStruct Empty (m + 1) (sRelativizeTo φ)
              emptyEnv (Fin.cons A a) ↔
            @BoundedFormula.Realize setLang S.carrier S.instStruct Empty (m + 1) (sRelativizeTo φ)
              emptyEnv (Fin.cons B b)) →
          @memOf S.carrier S.instStruct aNew A →
          ∃ bNew : S'.carrier, @memOf S'.carrier S'.instStruct bNew (e B) ∧
            ∀ ψ : setLang.BoundedFormula Empty (m + 1),
              @BoundedFormula.Realize setLang S'.carrier S'.instStruct Empty (m + 2)
                (sRelativizeTo ψ) emptyEnv (Fin.cons (e A) (Fin.snoc (e ∘ a) (e aNew))) ↔
              @BoundedFormula.Realize setLang S'.carrier S'.instStruct Empty (m + 2)
                (sRelativizeTo ψ) emptyEnv (Fin.cons (e B) (Fin.snoc (e ∘ b) bNew))) } :=
    fun S => by
    let h := @extend_step S.carrier S.instStruct S.instNE S.instCnt S.elemEquiv
    let N' := Classical.choose h
    let h1 := Classical.choose_spec h
    let st' := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let ne' := Classical.choose h2
    let h3 := Classical.choose_spec h2
    let cnt' := Classical.choose h3
    let h4 := Classical.choose_spec h3
    let e := Classical.choose h4
    let h5 := Classical.choose_spec h4
    have heq' : ∀ σ : setLang.Sentence, (@Sentence.Realize setLang N' st' σ) ↔ (ZFSet.{0} ⊨ σ) := by
      intro σ
      rw [@realize_sentence_set N' st' σ]
      have hcomp : (e ∘ (emptyFin : Fin 0 → S.carrier)) = emptyFin := Subsingleton.elim _ _
      rw [← hcomp, h5.1 0 σ emptyFin, ← @realize_sentence_set S.carrier S.instStruct σ]
      exact S.elemEquiv σ
    exact ⟨⟨N', st', ne', cnt', heq'⟩, ⟨e, h5⟩⟩
  let stg : ℕ → ChainStage :=
    Nat.rec (Classical.choice exists_base_stage) fun _ S => (nextStage S).1
  let stepE : (k : ℕ) → (stg k).carrier → (stg (k + 1)).carrier := fun k => (nextStage (stg k)).2.1
  have hstepE : ∀ k, (nextStage (stg k)).2.2.1 = (nextStage (stg k)).2.2.1 := fun _ => rfl
  let mapE {i j : ℕ} (h : i ≤ j) : (stg i).carrier → (stg j).carrier :=
    Nat.leRec (motive := fun j _ => (stg i).carrier → (stg j).carrier) id
      (fun {k} _ ih x => stepE k (ih x)) h
  have hmap_refl : ∀ (i : ℕ) (x : (stg i).carrier), mapE (le_refl i) x = x := by
    intro i x; simp [mapE]
  have hmap_step : ∀ {i k : ℕ} (h : i ≤ k) (x : (stg i).carrier),
      mapE (Nat.le_succ_of_le h) x = stepE k (mapE h x) := by
    intro i k h x
    exact congrFun (Nat.leRec_succ (motive := fun j _ => (stg i).carrier → (stg j).carrier)
      id (fun {l} _ ih y => stepE l (ih y)) h) x
  have hmap_succ : ∀ (k : ℕ) (x : (stg k).carrier), mapE (Nat.le_succ k) x = stepE k x := by
    intro k x; rw [hmap_step (le_refl k), hmap_refl]
  have hmap_elem : ∀ {i j : ℕ} (h : i ≤ j) (m : ℕ) (φ : setLang.BoundedFormula Empty m)
      (xs : Fin m → (stg i).carrier),
      @BoundedFormula.Realize setLang (stg j).carrier (stg j).instStruct Empty m φ
        emptyEnv (mapE h ∘ xs) ↔
      @BoundedFormula.Realize setLang (stg i).carrier (stg i).instStruct Empty m φ emptyEnv xs := by
    intro i j h m φ xs
    induction h with
    | refl =>
      have hc : (mapE (le_refl i) ∘ xs) = xs := by funext l; exact hmap_refl i (xs l)
      rw [hc]
    | @step k hk ih =>
      have hc : (mapE (Nat.le_succ_of_le hk) ∘ xs) = stepE k ∘ (mapE hk ∘ xs) := by
        funext l; exact hmap_step hk (xs l)
      rw [hc]
      exact ((nextStage (stg k)).2.2.1 m φ (mapE hk ∘ xs)).trans ih
  have hmap_comp : ∀ {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (x : (stg i).carrier),
      mapE hjk (mapE hij x) = mapE (hij.trans hjk) x := by
    intro i j k hij hjk x
    induction hjk with
    | refl => exact hmap_refl j (mapE hij x)
    | @step l hjl ih =>
      rw [hmap_step hjl, ih, ← hmap_step (hij.trans hjl)]
  have hmap_inj : ∀ {i j : ℕ} (h : i ≤ j), Function.Injective (mapE h) := by
    intro i j h x y hxy
    let : setLang.Structure (stg i).carrier := (stg i).instStruct
    let : setLang.Structure (stg j).carrier := (stg j).instStruct
    have h1 := hmap_elem h 2 (sBd 0 =' sBd 1) ![x, y]
    have hc : (mapE h ∘ ![x, y]) = ![mapE h x, mapE h y] := by funext l; fin_cases l <;> rfl
    rw [hc, realize_sEq, realize_sEq] at h1
    exact h1.mp hxy
  -- Direct limit quotient
  let rel : (Σ k : ℕ, (stg k).carrier) → (Σ k : ℕ, (stg k).carrier) → Prop :=
    fun p q => ∃ (m : ℕ) (hp : p.1 ≤ m) (hq : q.1 ≤ m), mapE hp p.2 = mapE hq q.2
  have hrel_equiv : Equivalence rel := by
    refine ⟨fun p => ⟨p.1, le_refl _, le_refl _, rfl⟩,
      fun ⟨m, hp, hq, h⟩ => ⟨m, hq, hp, h.symm⟩, ?_⟩
    rintro p q r ⟨m1, hp1, hq1, h1⟩ ⟨m2, hq2, hr2, h2⟩
    let m := max m1 m2
    refine ⟨m, hp1.trans (le_max_left _ _), hr2.trans (le_max_right _ _), ?_⟩
    calc mapE (hp1.trans (le_max_left _ _)) p.2
        = mapE (le_max_left m1 m2) (mapE hp1 p.2) := (hmap_comp hp1 (le_max_left _ _) p.2).symm
      _ = mapE (le_max_left m1 m2) (mapE hq1 q.2) := by rw [h1]
      _ = mapE (hq1.trans (le_max_left _ _)) q.2 := hmap_comp hq1 (le_max_left _ _) q.2
      _ = mapE (hq2.trans (le_max_right _ _)) q.2 := rfl
      _ = mapE (le_max_right m1 m2) (mapE hq2 q.2) := (hmap_comp hq2 (le_max_right _ _) q.2).symm
      _ = mapE (le_max_right m1 m2) (mapE hr2 r.2) := by rw [h2]
      _ = mapE (hr2.trans (le_max_right _ _)) r.2 := hmap_comp hr2 (le_max_right _ _) r.2
  let setoid : Setoid (Σ k : ℕ, (stg k).carrier) := ⟨rel, hrel_equiv⟩
  let LimM := Quotient setoid
  let incl (k : ℕ) (x : (stg k).carrier) : LimM := Quotient.mk setoid ⟨k, x⟩
  have hincl_eq : ∀ {i j : ℕ} (h : i ≤ j) (x : (stg i).carrier),
      incl j (mapE h x) = incl i x := by
    intro i j h x
    apply Quotient.sound
    exact ⟨j, le_refl j, h, hmap_refl j _⟩
  have hincl_inj : ∀ k : ℕ, Function.Injective (incl k) := by
    intro k x y hxy
    rcases Quotient.exact hxy with ⟨m, h1, h2, hm⟩
    exact hmap_inj h1 hm
  have hmem_wd : ∀ (p₁ p₂ q₁ q₂ : Σ k : ℕ, (stg k).carrier),
      rel p₁ p₂ → rel q₁ q₂ →
      (@memOf (stg (max p₁.1 q₁.1)).carrier (stg (max p₁.1 q₁.1)).instStruct
        (mapE (le_max_left _ _) p₁.2) (mapE (le_max_right _ _) q₁.2) ↔
       @memOf (stg (max p₂.1 q₂.1)).carrier (stg (max p₂.1 q₂.1)).instStruct
        (mapE (le_max_left _ _) p₂.2) (mapE (le_max_right _ _) q₂.2)) := by
    rintro p₁ p₂ q₁ q₂ ⟨m1, hp1, hp2, hpeq⟩ ⟨m2, hq1, hq2, hqeq⟩
    let M0 := max (max p₁.1 q₁.1) (max (max p₂.1 q₂.1) (max m1 m2))
    have hL : max p₁.1 q₁.1 ≤ M0 := le_max_left _ _
    have hR : max p₂.1 q₂.1 ≤ M0 := (le_max_left _ _).trans (le_max_right _ _)
    have hm1 : m1 ≤ M0 := (le_max_left m1 m2).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hm2 : m2 ≤ M0 := (le_max_right m1 m2).trans ((le_max_right _ _).trans (le_max_right _ _))
    let : setLang.Structure (stg M0).carrier := (stg M0).instStruct
    let : setLang.Structure (stg (max p₁.1 q₁.1)).carrier := (stg (max p₁.1 q₁.1)).instStruct
    let : setLang.Structure (stg (max p₂.1 q₂.1)).carrier := (stg (max p₂.1 q₂.1)).instStruct
    have h1 := hmap_elem hL 2 (sMem (sBd 0) (sBd 1))
      ![mapE (le_max_left _ _) p₁.2, mapE (le_max_right _ _) q₁.2]
    have h2 := hmap_elem hR 2 (sMem (sBd 0) (sBd 1))
      ![mapE (le_max_left _ _) p₂.2, mapE (le_max_right _ _) q₂.2]
    have hc1 : (mapE hL ∘ ![mapE (le_max_left _ _) p₁.2, mapE (le_max_right _ _) q₁.2]) =
        ![mapE ((le_max_left _ _).trans hL) p₁.2, mapE ((le_max_right _ _).trans hL) q₁.2] := by
      funext i; fin_cases i <;> simp [hmap_comp]
    have hc2 : (mapE hR ∘ ![mapE (le_max_left _ _) p₂.2, mapE (le_max_right _ _) q₂.2]) =
        ![mapE ((le_max_left _ _).trans hR) p₂.2, mapE ((le_max_right _ _).trans hR) q₂.2] := by
      funext i; fin_cases i <;> simp [hmap_comp]
    rw [hc1, realize_sMem, realize_sMem] at h1
    rw [hc2, realize_sMem, realize_sMem] at h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    have hpM : mapE ((le_max_left _ _).trans hL) p₁.2 = mapE ((le_max_left _ _).trans hR) p₂.2 := by
      calc mapE ((le_max_left _ _).trans hL) p₁.2
          = mapE (hp1.trans hm1) p₁.2 := rfl
        _ = mapE hm1 (mapE hp1 p₁.2) := (hmap_comp hp1 hm1 p₁.2).symm
        _ = mapE hm1 (mapE hp2 p₂.2) := by rw [hpeq]
        _ = mapE (hp2.trans hm1) p₂.2 := hmap_comp hp2 hm1 p₂.2
        _ = mapE ((le_max_left _ _).trans hR) p₂.2 := rfl
    have hqM : mapE ((le_max_right _ _).trans hL) q₁.2 =
        mapE ((le_max_right _ _).trans hR) q₂.2 := by
      calc mapE ((le_max_right _ _).trans hL) q₁.2
          = mapE (hq1.trans hm2) q₁.2 := rfl
        _ = mapE hm2 (mapE hq1 q₁.2) := (hmap_comp hq1 hm2 q₁.2).symm
        _ = mapE hm2 (mapE hq2 q₂.2) := by rw [hqeq]
        _ = mapE (hq2.trans hm2) q₂.2 := hmap_comp hq2 hm2 q₂.2
        _ = mapE ((le_max_right _ _).trans hR) q₂.2 := rfl
    rw [← h1, ← h2, hpM, hqM]
  let limMem : LimM → LimM → Prop :=
    Quotient.lift₂ (fun p q =>
      @memOf (stg (max p.1 q.1)).carrier (stg (max p.1 q.1)).instStruct
        (mapE (le_max_left _ _) p.2) (mapE (le_max_right _ _) q.2))
      (fun p₁ q₁ p₂ q₂ hp hq => propext (hmem_wd p₁ p₂ q₁ q₂ hp hq))
  let stLim : setLang.Structure LimM :=
    { funMap := fun {_} f _ => Empty.elim f
      RelMap := fun {_} r xs => match r with | SetRel.mem => limMem (xs 0) (xs 1) }
  -- Tarski-Vaught: incl k is elementary for every k
  have hTV : ∀ {m : ℕ} (φ : setLang.BoundedFormula Empty m) (k : ℕ)
      (xs : Fin m → (stg k).carrier),
      @BoundedFormula.Realize setLang LimM stLim Empty m φ emptyEnv (incl k ∘ xs) ↔
      @BoundedFormula.Realize setLang (stg k).carrier (stg k).instStruct Empty m φ emptyEnv xs := by
    intro m φ
    induction φ with
    | falsum => intro _ _; rfl
    | equal t₁ t₂ =>
      intro k xs
      cases t₁ with
      | func f _ => exact Empty.elim f
      | var v₁ =>
        cases v₁ with
        | inl e => exact Empty.elim e
        | inr i₁ =>
          cases t₂ with
          | func f _ => exact Empty.elim f
          | var v₂ =>
            cases v₂ with
            | inl e => exact Empty.elim e
            | inr i₂ =>
              change incl k (xs i₁) = incl k (xs i₂) ↔ xs i₁ = xs i₂
              exact (hincl_inj k).eq_iff
    | rel r ts =>
      intro k xs
      cases r with
      | mem =>
        cases h0 : ts 0 with
        | func f _ => exact Empty.elim f
        | var v0 =>
          cases v0 with
          | inl e => exact Empty.elim e
          | inr i0 =>
            cases h1 : ts 1 with
            | func f _ => exact Empty.elim f
            | var v1 =>
              cases v1 with
              | inl e => exact Empty.elim e
              | inr i1 =>
                let : setLang.Structure LimM := stLim
                let : setLang.Structure (stg k).carrier := (stg k).instStruct
                have htsL :
                    (fun j : Fin 2 => Term.realize (Sum.elim emptyEnv (incl k ∘ xs)) (ts j)) =
                    ![incl k (xs i0), incl k (xs i1)] := by
                  funext j; fin_cases j <;> simp [h0, h1]
                have htsR : (fun j : Fin 2 => Term.realize (Sum.elim emptyEnv xs) (ts j)) =
                    ![xs i0, xs i1] := by
                  funext j; fin_cases j <;> simp [h0, h1]
                simp only [BoundedFormula.Realize, htsL, htsR]
                change limMem (incl k (xs i0)) (incl k (xs i1)) ↔ memOf (xs i0) (xs i1)
                change @memOf (stg (max k k)).carrier (stg (max k k)).instStruct
                  (mapE (le_max_left k k) (xs i0)) (mapE (le_max_right k k) (xs i1)) ↔
                  @memOf (stg k).carrier (stg k).instStruct (xs i0) (xs i1)
                let : setLang.Structure (stg (max k k)).carrier := (stg (max k k)).instStruct
                have hkk := hmap_elem (le_max_left k k) 2 (sMem (sBd 0) (sBd 1)) ![xs i0, xs i1]
                have hc : (mapE (le_max_left k k) ∘ ![xs i0, xs i1]) =
                    ![mapE (le_max_left k k) (xs i0), mapE (le_max_right k k) (xs i1)] := by
                  funext j; fin_cases j <;> rfl
                rw [hc, realize_sMem, realize_sMem] at hkk
                exact hkk
    | imp φ ψ ih₁ ih₂ =>
      intro k xs
      simp only [BoundedFormula.realize_imp, ih₁ k xs, ih₂ k xs]
    | all φ ih =>
      intro k xs
      simp only [BoundedFormula.realize_all]
      constructor
      · intro h a
        have ha := h (incl k a)
        have hsnoc : Fin.snoc (incl k ∘ xs) (incl k a) = incl k ∘ Fin.snoc xs a := by
          funext i; refine Fin.lastCases (by simp) (fun j => by simp) i
        rw [hsnoc] at ha
        exact (ih k (Fin.snoc xs a)).mp ha
      · intro h q
        rcases Quotient.exists_rep q with ⟨⟨l, a⟩, rfl⟩
        let m0 := max k l
        have hkm : k ≤ m0 := le_max_left k l
        have hlm : l ≤ m0 := le_max_right k l
        have hq : Quotient.mk setoid ⟨l, a⟩ = incl m0 (mapE hlm a) := (hincl_eq hlm a).symm
        have hxs : incl k ∘ xs = incl m0 ∘ (mapE hkm ∘ xs) := by
          funext i; exact (hincl_eq hkm (xs i)).symm
        rw [hq, hxs]
        have hsnoc : Fin.snoc (incl m0 ∘ (mapE hkm ∘ xs)) (incl m0 (mapE hlm a)) =
            incl m0 ∘ Fin.snoc (mapE hkm ∘ xs) (mapE hlm a) := by
          funext i; refine Fin.lastCases (by simp) (fun j => by simp) i
        rw [hsnoc, ih m0]
        let : setLang.Structure (stg k).carrier := (stg k).instStruct
        let : setLang.Structure (stg m0).carrier := (stg m0).instStruct
        have hall : @BoundedFormula.Realize setLang (stg m0).carrier (stg m0).instStruct Empty _
            (∀' φ) emptyEnv (mapE hkm ∘ xs) :=
          (hmap_elem hkm _ (∀' φ) xs).mpr (BoundedFormula.realize_all.mpr h)
        exact BoundedFormula.realize_all.mp hall (mapE hlm a)
  -- Finite tuple lift to a common stage
  have hfin_stage : ∀ {m : ℕ} (ys : Fin m → LimM),
      ∃ (k : ℕ) (xs : Fin m → (stg k).carrier), ys = incl k ∘ xs := by
    intro m ys
    let reps : Fin m → Σ k : ℕ, (stg k).carrier :=
      fun i => Classical.choose (Quotient.exists_rep (ys i))
    let k : ℕ := Finset.univ.sup fun i : Fin m => (reps i).1
    refine ⟨k, fun i => mapE (Finset.le_sup (f := fun j : Fin m => (reps j).1) (Finset.mem_univ i))
      (reps i).2, ?_⟩
    funext i
    simp only [Function.comp]
    rw [hincl_eq (Finset.le_sup (f := fun j : Fin m => (reps j).1) (Finset.mem_univ i))]
    exact (Classical.choose_spec (Quotient.exists_rep (ys i))).symm
  have hLimNE : Nonempty LimM := ⟨incl 0 (Classical.choice (stg 0).instNE)⟩
  have hLimCnt : Countable LimM := by
    have : ∀ k, Countable (stg k).carrier := fun k => (stg k).instCnt
    have : Countable (Σ k : ℕ, (stg k).carrier) := inferInstance
    exact Function.Surjective.countable Quotient.exists_rep
  refine ⟨LimM, stLim, hLimNE, hLimCnt, ?_, ?_, ?_⟩
  · -- Elementary equivalence with ZFSet.{0}
    intro σ
    rw [@realize_sentence_set LimM stLim σ]
    have hc : (incl 0 ∘ (emptyFin : Fin 0 → (stg 0).carrier)) = emptyFin := Subsingleton.elim _ _
    rw [← hc, hTV σ 0 emptyFin, ← @realize_sentence_set (stg 0).carrier (stg 0).instStruct σ]
    exact (stg 0).elemEquiv σ
  · -- Saturation Property 1 (TaskA)
    intro A x hA hx
    rcases hfin_stage ![A, x] with ⟨k, xs, hxs⟩
    have hA_eq : A = incl k (xs 0) := congrFun hxs 0
    have hx_eq : x = incl k (xs 1) := congrFun hxs 1
    rw [hA_eq] at hA hx
    rw [hx_eq] at hx
    have hAk : @BoundedFormula.Realize setLang (stg k).carrier (stg k).instStruct Empty 1 sIsTrans
        emptyEnv ![xs 0] := by
      have hc : (incl k ∘ ![xs 0]) = ![incl k (xs 0)] := by funext i; fin_cases i; rfl
      rw [← hc] at hA
      exact (hTV sIsTrans k ![xs 0]).mp hA
    have hxk : @memOf (stg k).carrier (stg k).instStruct (xs 1) (xs 0) := by
      let : setLang.Structure LimM := stLim
      let : setLang.Structure (stg k).carrier := (stg k).instStruct
      have h1 := hTV (sMem (sBd 0) (sBd 1)) k ![xs 1, xs 0]
      have hc : (incl k ∘ ![xs 1, xs 0]) = ![incl k (xs 1), incl k (xs 0)] := by
        funext i; fin_cases i <;> rfl
      rw [hc, realize_sMem, realize_sMem] at h1
      exact h1.mp hx
    rcases (nextStage (stg k)).2.2.2.1 (xs 0) (xs 1) hAk hxk with ⟨B, x', hB, hBcnt, hx'B, hEq⟩
    refine ⟨incl (k + 1) B, incl (k + 1) x', ?_, ?_, ?_, ?_⟩
    · have hc : (incl (k + 1) ∘ ![B]) = ![incl (k + 1) B] := by funext i; fin_cases i; rfl
      rw [← hc, hTV sIsTrans (k + 1) ![B] ]; exact hB
    · have hc : (incl (k + 1) ∘ ![B]) = ![incl (k + 1) B] := by funext i; fin_cases i; rfl
      rw [← hc, hTV sIsCountable (k + 1) ![B] ]; exact hBcnt
    · let : setLang.Structure LimM := stLim
      let : setLang.Structure (stg (k + 1)).carrier := (stg (k + 1)).instStruct
      have h1 := hTV (sMem (sBd 0) (sBd 1)) (k + 1) ![x', B]
      have hc : (incl (k + 1) ∘ ![x', B]) = ![incl (k + 1) x', incl (k + 1) B] := by
        funext i; fin_cases i <;> rfl
      rw [hc, realize_sMem, realize_sMem] at h1
      exact h1.mpr hx'B
    · intro φ
      have hstepA : incl k (xs 0) = incl (k + 1) (stepE k (xs 0)) := by
        rw [← hmap_succ]; exact (hincl_eq (Nat.le_succ k) (xs 0)).symm
      have hstepx : incl k (xs 1) = incl (k + 1) (stepE k (xs 1)) := by
        rw [← hmap_succ]; exact (hincl_eq (Nat.le_succ k) (xs 1)).symm
      rw [hA_eq, hx_eq, hstepA, hstepx]
      have hc1 : (incl (k + 1) ∘ ![stepE k (xs 0), stepE k (xs 1)]) =
          ![incl (k + 1) (stepE k (xs 0)), incl (k + 1) (stepE k (xs 1))] := by
        funext i; fin_cases i <;> rfl
      have hc2 : (incl (k + 1) ∘ ![B, x']) = ![incl (k + 1) B, incl (k + 1) x'] := by
        funext i; fin_cases i <;> rfl
      rw [← hc1, ← hc2, hTV (sRelativizeTo φ) (k + 1), hTV (sRelativizeTo φ) (k + 1)]
      exact hEq φ
  · -- Saturation Property 2 (TaskB)
    intro A B m a b aNew hAB haNew
    let allPts : Fin ((m + 2) + (m + 1)) → LimM :=
      Fin.append (Fin.cons A (Fin.snoc a aNew)) (Fin.cons B b)
    rcases hfin_stage allPts with ⟨k, xs, hxs⟩
    let Ak : (stg k).carrier := xs (Fin.castAdd (m + 1) 0)
    let Bk : (stg k).carrier := xs (Fin.natAdd (m + 2) 0)
    let ak : Fin m → (stg k).carrier := fun i => xs (Fin.castAdd (m + 1) i.castSucc.succ)
    let bk : Fin m → (stg k).carrier := fun i => xs (Fin.natAdd (m + 2) i.succ)
    let aNewk : (stg k).carrier := xs (Fin.castAdd (m + 1) (Fin.last m).succ)
    have hA_eq : A = incl k Ak := by
      simpa [allPts, Ak, Fin.append_left] using congrFun hxs (Fin.castAdd (m + 1) 0)
    have hB_eq : B = incl k Bk := by
      simpa [allPts, Bk, Fin.append_right] using congrFun hxs (Fin.natAdd (m + 2) 0)
    have ha_eq : a = incl k ∘ ak := by
      funext i
      simpa [allPts, ak, Fin.append_left] using congrFun hxs (Fin.castAdd (m + 1) i.castSucc.succ)
    have hb_eq : b = incl k ∘ bk := by
      funext i
      simpa [allPts, bk, Fin.append_right] using congrFun hxs (Fin.natAdd (m + 2) i.succ)
    have haNew_eq : aNew = incl k aNewk := by
      simpa [allPts, aNewk, Fin.append_left] using
        congrFun hxs (Fin.castAdd (m + 1) (Fin.last m).succ)
    have hABk : ∀ φ : setLang.BoundedFormula Empty m,
        @BoundedFormula.Realize setLang (stg k).carrier (stg k).instStruct Empty (m + 1)
          (sRelativizeTo φ) emptyEnv (Fin.cons Ak ak) ↔
        @BoundedFormula.Realize setLang (stg k).carrier (stg k).instStruct Empty (m + 1)
          (sRelativizeTo φ) emptyEnv (Fin.cons Bk bk) := by
      intro φ
      have h1 := hTV (sRelativizeTo φ) k (Fin.cons Ak ak)
      have h2 := hTV (sRelativizeTo φ) k (Fin.cons Bk bk)
      have hcA : incl k ∘ Fin.cons Ak ak = Fin.cons A a := by
        funext i; refine Fin.cases (by simp [hA_eq]) (fun j => by simp [ha_eq]) i
      have hcB : incl k ∘ Fin.cons Bk bk = Fin.cons B b := by
        funext i; refine Fin.cases (by simp [hB_eq]) (fun j => by simp [hb_eq]) i
      rw [hcA] at h1; rw [hcB] at h2
      exact h1.symm.trans ((hAB φ).trans h2)
    have haNewk : @memOf (stg k).carrier (stg k).instStruct aNewk Ak := by
      let : setLang.Structure LimM := stLim
      let : setLang.Structure (stg k).carrier := (stg k).instStruct
      have h1 := hTV (sMem (sBd 0) (sBd 1)) k ![aNewk, Ak]
      have hc : (incl k ∘ ![aNewk, Ak]) = ![aNew, A] := by
        funext i; fin_cases i <;> simp [haNew_eq, hA_eq]
      rw [hc, realize_sMem, realize_sMem] at h1
      exact h1.mp haNew
    rcases (nextStage (stg k)).2.2.2.2 Ak Bk m ak bk aNewk hABk haNewk with ⟨bNewk, hbNewk, hEq⟩
    refine ⟨incl (k + 1) bNewk, ?_, ?_⟩
    · have hBstep : B = incl (k + 1) (stepE k Bk) := by
        rw [hB_eq, ← hmap_succ]
        exact (hincl_eq (Nat.le_succ k) Bk).symm
      rw [hBstep]
      let : setLang.Structure LimM := stLim
      let : setLang.Structure (stg (k + 1)).carrier := (stg (k + 1)).instStruct
      have h1 := hTV (sMem (sBd 0) (sBd 1)) (k + 1) ![bNewk, stepE k Bk]
      have hc : (incl (k + 1) ∘ ![bNewk, stepE k Bk]) =
          ![incl (k + 1) bNewk, incl (k + 1) (stepE k Bk)] := by funext i; fin_cases i <;> rfl
      rw [hc, realize_sMem, realize_sMem] at h1
      exact h1.mpr hbNewk
    · intro ψ
      have hcL : incl (k + 1) ∘ Fin.cons (stepE k Ak) (Fin.snoc (stepE k ∘ ak) (stepE k aNewk)) =
          Fin.cons A (Fin.snoc a aNew) := by
        funext i
        refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun l => ?_) j) i
        · simp [hA_eq, ← hmap_succ, hincl_eq]
        · simp [haNew_eq, ← hmap_succ, hincl_eq]
        · simp [ha_eq, ← hmap_succ, hincl_eq]
      have hcR : incl (k + 1) ∘ Fin.cons (stepE k Bk) (Fin.snoc (stepE k ∘ bk) bNewk) =
          Fin.cons B (Fin.snoc b (incl (k + 1) bNewk)) := by
        funext i
        refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun l => ?_) j) i
        · simp [hB_eq, ← hmap_succ, hincl_eq]
        · simp
        · simp [hb_eq, ← hmap_succ, hincl_eq]
      rw [← hcL, ← hcR, hTV (sRelativizeTo ψ) (k + 1), hTV (sRelativizeTo ψ) (k + 1)]
      exact hEq ψ

/-! ### Section 4: Back-and-Forth Isomorphism on Countable Saturated `M` -/

private lemma back_and_forth {M : Type} [setLang.Structure M] [Countable M]
    (hsatB : ∀ (A B : M) (m : ℕ) (a b : Fin m → M) (aNew : M),
      (∀ φ : setLang.BoundedFormula Empty m,
        (sRelativizeTo φ).Realize emptyEnv (Fin.cons A a) ↔
          (sRelativizeTo φ).Realize emptyEnv (Fin.cons B b)) →
      memOf aNew A →
      ∃ bNew : M, memOf bNew B ∧
        ∀ ψ : setLang.BoundedFormula Empty (m + 1),
          (sRelativizeTo ψ).Realize emptyEnv (Fin.cons A (Fin.snoc a aNew)) ↔
            (sRelativizeTo ψ).Realize emptyEnv (Fin.cons B (Fin.snoc b bNew)))
    (A B x x' : M) (hx : memOf x A) (hx' : memOf x' B)
    (heq0 : ∀ φ : setLang.BoundedFormula Empty 1,
      (sRelativizeTo φ).Realize emptyEnv ![A, x] ↔ (sRelativizeTo φ).Realize emptyEnv ![B, x']) :
    ∃ τ : {u : M // memOf u A} ≃ {v : M // memOf v B},
      τ ⟨x, hx⟩ = ⟨x', hx'⟩ ∧
      ∀ u₁ u₂ : {u : M // memOf u A}, memOf u₁.1 u₂.1 ↔ memOf (τ u₁).1 (τ u₂).1 := by
  have hNE_A : Nonempty {u : M // memOf u A} := ⟨⟨x, hx⟩⟩
  have hNE_B : Nonempty {v : M // memOf v B} := ⟨⟨x', hx'⟩⟩
  rcases exists_surjective_nat {u : M // memOf u A} with ⟨enumA, hsurjA⟩
  rcases exists_surjective_nat {v : M // memOf v B} with ⟨enumB, hsurjB⟩
  let Good (k : ℕ) :=
    { p : (Fin (k + 1) → M) × (Fin (k + 1) → M) //
      (∀ i, memOf (p.1 i) A) ∧ (∀ i, memOf (p.2 i) B) ∧
      (∀ φ : setLang.BoundedFormula Empty (k + 1),
        (sRelativizeTo φ).Realize emptyEnv (Fin.cons A p.1) ↔
          (sRelativizeTo φ).Realize emptyEnv (Fin.cons B p.2)) }
  let init : Good 0 :=
    ⟨(![x], ![x']), fun i => by fin_cases i; exact hx, fun i => by fin_cases i; exact hx',
      fun φ => by
        have h1 : Fin.cons A ![x] = ![A, x] := by funext i; fin_cases i <;> rfl
        have h2 : Fin.cons B ![x'] = ![B, x'] := by funext i; fin_cases i <;> rfl
        rw [h1, h2]; exact heq0 φ⟩
  let step : (k : ℕ) → Good k → Good (k + 1) := fun k g =>
    if k % 2 = 0 then
      let aNew := (enumA (k / 2)).1
      have haNew : memOf aNew A := (enumA (k / 2)).2
      let h := hsatB A B (k + 1) g.1.1 g.1.2 aNew g.2.2.2 haNew
      let bNew := Classical.choose h
      have hb := Classical.choose_spec h
      ⟨(Fin.snoc g.1.1 aNew, Fin.snoc g.1.2 bNew),
        fun i => Fin.lastCases (by simpa using haNew) (fun j => by simpa using g.2.1 j) i,
        fun i => Fin.lastCases (by simpa using hb.1) (fun j => by simpa using g.2.2.1 j) i,
        hb.2⟩
    else
      let bNew := (enumB (k / 2)).1
      have hbNew : memOf bNew B := (enumB (k / 2)).2
      let h := hsatB B A (k + 1) g.1.2 g.1.1 bNew (fun φ => (g.2.2.2 φ).symm) hbNew
      let aNew := Classical.choose h
      have ha := Classical.choose_spec h
      ⟨(Fin.snoc g.1.1 aNew, Fin.snoc g.1.2 bNew),
        fun i => Fin.lastCases (by simpa using ha.1) (fun j => by simpa using g.2.1 j) i,
        fun i => Fin.lastCases (by simpa using hbNew) (fun j => by simpa using g.2.2.1 j) i,
        fun ψ => (ha.2 ψ).symm⟩
  let seq : (k : ℕ) → Good k := Nat.rec init step
  have hstep_castL : ∀ (k : ℕ) (i : Fin (k + 1)),
      (seq (k + 1)).1.1 i.castSucc = (seq k).1.1 i := by
    intro k i
    change (step k (seq k)).1.1 i.castSucc = _
    dsimp only [step]
    split_ifs <;> simp
  have hstep_castR : ∀ (k : ℕ) (i : Fin (k + 1)),
      (seq (k + 1)).1.2 i.castSucc = (seq k).1.2 i := by
    intro k i
    change (step k (seq k)).1.2 i.castSucc = _
    dsimp only [step]
    split_ifs <;> simp
  let aAt (k : ℕ) : M := (seq k).1.1 (Fin.last k)
  let bAt (k : ℕ) : M := (seq k).1.2 (Fin.last k)
  have haAt_mem : ∀ k, memOf (aAt k) A := fun k => (seq k).2.1 (Fin.last k)
  have hbAt_mem : ∀ k, memOf (bAt k) B := fun k => (seq k).2.2.1 (Fin.last k)
  have haAt_at : ∀ {i m : ℕ} (h : i ≤ m),
      (seq m).1.1 ⟨i, Nat.lt_succ_of_le h⟩ = aAt i := by
    intro i m h
    induction m with
    | zero =>
      have hi : i = 0 := Nat.eq_zero_of_le_zero h
      subst hi; rfl
    | succ m ih =>
      rcases Nat.le_succ_iff.mp h with hle | rfl
      · have hcast : (⟨i, Nat.lt_succ_of_le (Nat.le_succ_of_le hle)⟩ : Fin (m + 2)) =
            (⟨i, Nat.lt_succ_of_le hle⟩ : Fin (m + 1)).castSucc := rfl
        rw [hcast, hstep_castL, ih hle]
      · rfl
  have hbAt_at : ∀ {i m : ℕ} (h : i ≤ m),
      (seq m).1.2 ⟨i, Nat.lt_succ_of_le h⟩ = bAt i := by
    intro i m h
    induction m with
    | zero =>
      have hi : i = 0 := Nat.eq_zero_of_le_zero h
      subst hi; rfl
    | succ m ih =>
      rcases Nat.le_succ_iff.mp h with hle | rfl
      · have hcast : (⟨i, Nat.lt_succ_of_le (Nat.le_succ_of_le hle)⟩ : Fin (m + 2)) =
            (⟨i, Nat.lt_succ_of_le hle⟩ : Fin (m + 1)).castSucc := rfl
        rw [hcast, hstep_castR, ih hle]
      · rfl
  have haAt_surj : ∀ u : {u : M // memOf u A}, ∃ k, aAt k = u.1 := by
    intro u
    rcases hsurjA u with ⟨n, hn⟩
    refine ⟨2 * n + 1, ?_⟩
    change (step (2 * n) (seq (2 * n))).1.1 (Fin.last (2 * n + 1)) = u.1
    have hmod : (2 * n) % 2 = 0 := by omega
    have hdiv : (2 * n) / 2 = n := by omega
    simp [step, hmod, hdiv, hn]
  have hbAt_surj : ∀ v : {v : M // memOf v B}, ∃ k, bAt k = v.1 := by
    intro v
    rcases hsurjB v with ⟨n, hn⟩
    refine ⟨2 * n + 2, ?_⟩
    change (step (2 * n + 1) (seq (2 * n + 1))).1.2 (Fin.last (2 * n + 2)) = v.1
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simp [step, hdiv, hn]
  have heq_iff : ∀ i j : ℕ, aAt i = aAt j ↔ bAt i = bAt j := by
    intro i j
    let m := max i j
    let fi : Fin (m + 1) := ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩
    let fj : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩
    have h := (seq m).2.2.2 (.equal (sBd fi) (sBd fj))
    simp only [sRelativizeTo, shiftTerm1, sBd, BoundedFormula.Realize,
      Term.realize, Sum.elim_inr, Fin.cons_succ] at h
    dsimp only [fi, fj, m] at h
    rw [haAt_at (le_max_left i j), haAt_at (le_max_right i j),
        hbAt_at (le_max_left i j), hbAt_at (le_max_right i j)] at h
    exact h
  have hmem_iff : ∀ i j : ℕ, memOf (aAt i) (aAt j) ↔ memOf (bAt i) (bAt j) := by
    intro i j
    let m := max i j
    let fi : Fin (m + 1) := ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩
    let fj : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩
    have h := (seq m).2.2.2 (sMem (sBd fi) (sBd fj))
    have hA' : (sRelativizeTo (sMem (sBd fi) (sBd fj))).Realize emptyEnv
        (Fin.cons A (seq m).1.1) ↔ memOf ((seq m).1.1 fi) ((seq m).1.1 fj) := by
      let : setLang.Structure {u : M // memOf u A} := subStruct A
      have hrel := realize_sRelativizeTo A (sMem (sBd fi) (sBd fj))
        (fun l => ⟨(seq m).1.1 l, (seq m).2.1 l⟩)
      rw [realize_sMem] at hrel
      exact hrel
    have hB' : (sRelativizeTo (sMem (sBd fi) (sBd fj))).Realize emptyEnv
        (Fin.cons B (seq m).1.2) ↔ memOf ((seq m).1.2 fi) ((seq m).1.2 fj) := by
      let : setLang.Structure {u : M // memOf u B} := subStruct B
      have hrel := realize_sRelativizeTo B (sMem (sBd fi) (sBd fj))
        (fun l => ⟨(seq m).1.2 l, (seq m).2.2.1 l⟩)
      rw [realize_sMem] at hrel
      exact hrel
    rw [hA', hB', haAt_at (le_max_left i j), haAt_at (le_max_right i j),
        hbAt_at (le_max_left i j), hbAt_at (le_max_right i j)] at h
    exact h
  let f : {u : M // memOf u A} → {v : M // memOf v B} :=
    fun u => ⟨bAt (Classical.choose (haAt_surj u)), hbAt_mem _⟩
  have hf_at : ∀ k, f ⟨aAt k, haAt_mem k⟩ = ⟨bAt k, hbAt_mem k⟩ := by
    intro k
    apply Subtype.ext
    exact (heq_iff _ k).mp (Classical.choose_spec (haAt_surj ⟨aAt k, haAt_mem k⟩))
  have hf_bij : Function.Bijective f := by
    constructor
    · intro u₁ u₂ h
      have h1 := Classical.choose_spec (haAt_surj u₁)
      have h2 := Classical.choose_spec (haAt_surj u₂)
      have hb : bAt (Classical.choose (haAt_surj u₁)) = bAt (Classical.choose (haAt_surj u₂)) :=
        congrArg Subtype.val h
      exact Subtype.ext (h1.symm.trans (((heq_iff _ _).mpr hb).trans h2))
    · intro v
      rcases hbAt_surj v with ⟨k, hk⟩
      refine ⟨⟨aAt k, haAt_mem k⟩, ?_⟩
      rw [hf_at k]
      exact Subtype.ext hk
  let τ : {u : M // memOf u A} ≃ {v : M // memOf v B} := Equiv.ofBijective f hf_bij
  refine ⟨τ, ?_, ?_⟩
  · have hx0 : (⟨x, hx⟩ : {u : M // memOf u A}) = ⟨aAt 0, haAt_mem 0⟩ := rfl
    have hx'0 : (⟨x', hx'⟩ : {v : M // memOf v B}) = ⟨bAt 0, hbAt_mem 0⟩ := rfl
    rw [hx0, hx'0]
    exact hf_at 0
  · intro u₁ u₂
    rcases haAt_surj u₁ with ⟨i, hi⟩
    rcases haAt_surj u₂ with ⟨j, hj⟩
    have hu1 : u₁ = ⟨aAt i, haAt_mem i⟩ := Subtype.ext hi.symm
    have hu2 : u₂ = ⟨aAt j, haAt_mem j⟩ := Subtype.ext hj.symm
    rw [hu1, hu2]
    change memOf (aAt i) (aAt j) ↔ memOf (f ⟨aAt i, haAt_mem i⟩).1 (f ⟨aAt j, haAt_mem j⟩).1
    rw [hf_at i, hf_at j]
    exact hmem_iff i j

/-! ### Section 5: The Bi-Sorted Model `ClassModel M` Satisfies `internalizationTheory` -/

private structure ClassModel (M : Type) where
  carrier : Set M

private def embed {M : Type} [setLang.Structure M] (x : M) : ClassModel M :=
  ⟨{y : M | memOf y x}⟩

private local instance instClassModelStruct (M : Type) [setLang.Structure M] :
    classLang.Structure (ClassModel M) where
  funMap := fun {_} f _ => Empty.elim f
  RelMap := fun {_} r xs =>
    match r with
    | ClassRel.isSet => ∃ x : M, xs 0 = embed x
    | ClassRel.mem => ∃ x : M, xs 0 = embed x ∧ x ∈ (xs 1).carrier

private lemma realize_cIsSet {M : Type} [setLang.Structure M] {n : ℕ}
    (i : Fin n) (xs : Fin n → ClassModel M) :
    (cIsSet (cBd i)).Realize emptyEnv xs ↔ ∃ x : M, xs i = embed x := by
  change @Structure.RelMap classLang (ClassModel M) _ 1 ClassRel.isSet
    (fun k => Term.realize (Sum.elim emptyEnv xs) (![cBd i] k)) ↔ _
  have h : (fun k => Term.realize (Sum.elim emptyEnv xs) (![cBd i] k)) = ![xs i] := by
    funext k; fin_cases k; rfl
  rw [h]; rfl

private lemma realize_cMem {M : Type} [setLang.Structure M] {n : ℕ}
    (i j : Fin n) (xs : Fin n → ClassModel M) :
    (cMem (cBd i) (cBd j)).Realize emptyEnv xs ↔
      ∃ x : M, xs i = embed x ∧ x ∈ (xs j).carrier := by
  change @Structure.RelMap classLang (ClassModel M) _ 2 ClassRel.mem
    (fun k => Term.realize (Sum.elim emptyEnv xs) (![cBd i, cBd j] k)) ↔ _
  have h : (fun k => Term.realize (Sum.elim emptyEnv xs) (![cBd i, cBd j] k)) =
      ![xs i, xs j] := by funext k; fin_cases k <;> rfl
  rw [h]; rfl

private lemma realize_cEq {M : Type} [setLang.Structure M] {n : ℕ}
    (i j : Fin n) (xs : Fin n → ClassModel M) :
    (cBd i =' cBd j).Realize emptyEnv xs ↔ xs i = xs j := by
  simp [cBd, BoundedFormula.realize_bdEqual]

private lemma realize_allSet {M : Type} [setLang.Structure M] {n : ℕ}
    (φ : classLang.BoundedFormula Empty (n + 1)) (xs : Fin n → ClassModel M) :
    (allSet φ).Realize emptyEnv xs ↔ ∀ x : M, φ.Realize emptyEnv (Fin.snoc xs (embed x)) := by
  simp only [allSet, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_cIsSet,
    Fin.snoc_last]
  constructor
  · intro h x; exact h (embed x) ⟨x, rfl⟩
  · rintro h X ⟨x, rfl⟩; exact h x

private lemma realize_exSet {M : Type} [setLang.Structure M] {n : ℕ}
    (φ : classLang.BoundedFormula Empty (n + 1)) (xs : Fin n → ClassModel M) :
    (exSet φ).Realize emptyEnv xs ↔ ∃ x : M, φ.Realize emptyEnv (Fin.snoc xs (embed x)) := by
  simp only [exSet, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_cIsSet,
    Fin.snoc_last]
  constructor
  · rintro ⟨X, ⟨x, rfl⟩, h⟩; exact ⟨x, h⟩
  · rintro ⟨x, h⟩; exact ⟨embed x, ⟨x, rfl⟩, h⟩

private lemma embed_injective {M : Type} [setLang.Structure M] (hext : M ⊨ zfExt) :
    Function.Injective (embed : M → ClassModel M) := by
  rw [realize_sentence_set] at hext
  simp only [zfExt, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, realize_sMem, realize_sEq, snoc_emptyFin, snoc_vec1, snoc_vec2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hext
  intro x y h
  apply hext x y
  intro z
  have hz : z ∈ (embed x).carrier ↔ z ∈ (embed y).carrier := by rw [h]
  exact hz

private lemma mem_embed_iff {M : Type} [setLang.Structure M] (hext : M ⊨ zfExt)
    (x : M) (Y : ClassModel M) :
    (∃ z : M, embed x = embed z ∧ z ∈ Y.carrier) ↔ x ∈ Y.carrier := by
  constructor
  · rintro ⟨z, hxz, hzY⟩
    rwa [embed_injective hext hxz]
  · intro h; exact ⟨x, rfl, h⟩

private lemma realize_relativizeSet {M : Type} [setLang.Structure M] (hext : M ⊨ zfExt) :
    ∀ {n : ℕ} (φ : setLang.BoundedFormula Empty n) (xs : Fin n → M),
      (relativizeSet φ).Realize emptyEnv (embed ∘ xs) ↔ φ.Realize emptyEnv xs
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, xs => by
    cases t₁ with
    | func f _ => exact Empty.elim f
    | var v₁ =>
      cases v₁ with
      | inl e => exact Empty.elim e
      | inr i₁ =>
        cases t₂ with
        | func f _ => exact Empty.elim f
        | var v₂ =>
          cases v₂ with
          | inl e => exact Empty.elim e
          | inr i₂ =>
            change embed (xs i₁) = embed (xs i₂) ↔ xs i₁ = xs i₂
            exact (embed_injective hext).eq_iff
  | _, .rel SetRel.mem ts, xs => by
    cases h0 : ts 0 with
    | func f _ => exact Empty.elim f
    | var v0 =>
      cases v0 with
      | inl e => exact Empty.elim e
      | inr i0 =>
        cases h1 : ts 1 with
        | func f _ => exact Empty.elim f
        | var v1 =>
          cases v1 with
          | inl e => exact Empty.elim e
          | inr i1 =>
            rw [relativizeSet, h0, h1]
            change (cMem (cBd i0) (cBd i1)).Realize emptyEnv (embed ∘ xs) ↔
              (BoundedFormula.rel SetRel.mem ts).Realize emptyEnv xs
            rw [realize_cMem]
            simp only [Function.comp, mem_embed_iff hext]
            have hts : (fun j : Fin 2 => Term.realize (Sum.elim emptyEnv xs) (ts j)) =
                ![xs i0, xs i1] := by funext j; fin_cases j <;> simp [h0, h1]
            simp only [BoundedFormula.Realize, hts]
            rfl
  | _, .imp φ ψ, xs => by
    simp only [relativizeSet, BoundedFormula.realize_imp,
      realize_relativizeSet hext φ xs, realize_relativizeSet hext ψ xs]
  | _, .all φ, xs => by
    simp only [relativizeSet, realize_allSet, BoundedFormula.realize_all]
    constructor <;> intro h a
    · have hsnoc : Fin.snoc (embed ∘ xs) (embed a) = embed ∘ Fin.snoc xs a := by
        funext i; refine Fin.lastCases (by simp) (fun j => by simp) i
      have ha := h a; rw [hsnoc] at ha
      exact (realize_relativizeSet hext φ (Fin.snoc xs a)).mp ha
    · have hsnoc : Fin.snoc (embed ∘ xs) (embed a) = embed ∘ Fin.snoc xs a := by
        funext i; refine Fin.lastCases (by simp) (fun j => by simp) i
      rw [hsnoc]
      exact (realize_relativizeSet hext φ (Fin.snoc xs a)).mpr (h a)

/-! ### Correspondence between `classLang` predicates on `embed` and `setLang` predicates -/

private lemma cm_realize_fIsEmpty {M : Type} [setLang.Structure M] (_hext : M ⊨ zfExt) (e : M) :
    fIsEmpty.Realize emptyEnv ![embed e] ↔ sIsEmpty.Realize emptyEnv ![e] := by
  simp only [fIsEmpty, sIsEmpty, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_not, realize_cIsSet, realize_cMem, realize_sMem, snoc_vec1,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, h⟩ z hz
    exact h (embed z) ⟨z, rfl, hz⟩
  · intro h
    refine ⟨⟨e, rfl⟩, fun Z ⟨z, _, hz⟩ => h z hz⟩

private lemma cm_realize_fIsSucc {M : Type} [setLang.Structure M] (hext : M ⊨ zfExt) (w s : M) :
    fIsSucc.Realize emptyEnv ![embed w, embed s] ↔ sIsSucc.Realize emptyEnv ![w, s] := by
  simp only [fIsSucc, sIsSucc, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.realize_sup, realize_cIsSet, realize_cMem,
    realize_cEq, realize_sMem, realize_sEq, snoc_vec2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨_, h⟩ z
    have hz := h (embed z)
    rw [mem_embed_iff hext, mem_embed_iff hext, (embed_injective hext).eq_iff] at hz
    exact hz
  · intro h
    refine ⟨⟨s, rfl⟩, fun Z => ?_⟩
    constructor
    · rintro ⟨z, rfl, hzs⟩
      rcases (h z).mp hzs with hzw | rfl
      · exact Or.inl ⟨z, rfl, hzw⟩
      · exact Or.inr rfl
    · rintro (⟨z, rfl, hzw⟩ | rfl)
      · exact ⟨z, rfl, (h z).mpr (Or.inl hzw)⟩
      · exact ⟨w, rfl, (h w).mpr (Or.inr rfl)⟩

private lemma cm_realize_fIsInductive {M : Type} [setLang.Structure M] (hext : M ⊨ zfExt) (I : M) :
    fIsInductive.Realize emptyEnv ![embed I] ↔ sIsInductive.Realize emptyEnv ![I] := by
  simp only [fIsInductive, sIsInductive, BoundedFormula.realize_inf, realize_exSet, realize_allSet,
    BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_cIsSet, realize_cMem, realize_sMem, realize_mapBdCls, realize_mapBdSet,
    snoc_vec1, snoc_vec2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 : ∀ e, (![embed I, embed e] : Fin 2 → ClassModel M) ∘ ![1] = ![embed e] := by
    intro e; funext i; fin_cases i; rfl
  have h1s : ∀ e, (![I, e] : Fin 2 → M) ∘ ![1] = ![e] := by
    intro e; funext i; fin_cases i; rfl
  have h2 : ∀ w s, (![embed I, embed w, embed s] : Fin 3 → ClassModel M) ∘ ![1, 2] =
      ![embed w, embed s] := by intro w s; funext i; fin_cases i <;> rfl
  have h2s : ∀ w s, (![I, w, s] : Fin 3 → M) ∘ ![1, 2] = ![w, s] := by
    intro w s; funext i; fin_cases i <;> rfl
  simp only [h1, h1s, h2, h2s, mem_embed_iff hext, cm_realize_fIsEmpty hext,
    cm_realize_fIsSucc hext]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨⟨I, rfl⟩, h.1⟩, h.2⟩⟩

private lemma cm_realize_fIsOmega {M : Type} [setLang.Structure M] (hext : M ⊨ zfExt) (ω : M) :
    fIsOmega.Realize emptyEnv ![embed ω] ↔ sIsOmega.Realize emptyEnv ![ω] := by
  simp only [fIsOmega, sIsOmega, BoundedFormula.realize_inf, realize_allSet,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_cMem, realize_sMem,
    realize_mapBdCls, realize_mapBdSet, snoc_vec1, snoc_vec2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, cm_realize_fIsInductive hext]
  have h1 : ∀ I, (![embed ω, embed I] : Fin 2 → ClassModel M) ∘ ![1] = ![embed I] := by
    intro I; funext i; fin_cases i; rfl
  have h1s : ∀ I, (![ω, I] : Fin 2 → M) ∘ ![1] = ![I] := by
    intro I; funext i; fin_cases i; rfl
  simp only [h1, h1s, cm_realize_fIsInductive hext]
  constructor
  · rintro ⟨hω, hmin⟩
    refine ⟨hω, fun I hI z hz => ?_⟩
    have := hmin I hI (embed z) ⟨z, rfl, hz⟩
    rwa [mem_embed_iff hext] at this
  · rintro ⟨hω, hmin⟩
    refine ⟨hω, ?_⟩
    rintro I hI Z ⟨z, rfl, hz⟩
    exact ⟨z, rfl, hmin I hI z hz⟩

private lemma cm_realize_fIsPair {M : Type} [setLang.Structure M] (hext : M ⊨ zfExt)
    (p a b : M) :
    fIsPair.Realize emptyEnv ![embed p, embed a, embed b] ↔
      sIsPair.Realize emptyEnv ![p, a, b] := by
  simp only [fIsPair, sIsPair, BoundedFormula.realize_inf, realize_exSet, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
    realize_cIsSet, realize_cMem, realize_cEq, realize_sMem, realize_sEq,
    snoc_vec3, snoc_vec4, snoc_vec5,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨_, u, hu, v, hv, hp⟩
    refine ⟨u, fun z => ?_, v, fun z => ?_, fun z => ?_⟩
    · have := hu (embed z)
      rwa [mem_embed_iff hext, (embed_injective hext).eq_iff] at this
    · have := hv (embed z)
      rwa [mem_embed_iff hext, (embed_injective hext).eq_iff,
        (embed_injective hext).eq_iff] at this
    · have := hp (embed z)
      rwa [mem_embed_iff hext, (embed_injective hext).eq_iff,
        (embed_injective hext).eq_iff] at this
  · rintro ⟨u, hu, v, hv, hp⟩
    refine ⟨⟨⟨⟨p, rfl⟩, ⟨a, rfl⟩⟩, ⟨b, rfl⟩⟩, u, fun Z => ?_, v, fun Z => ?_, fun Z => ?_⟩
    · constructor
      · rintro ⟨z, rfl, hzu⟩; rw [(hu z).mp hzu]
      · rintro rfl; exact ⟨a, rfl, (hu a).mpr rfl⟩
    · constructor
      · rintro ⟨z, rfl, hzv⟩
        rcases (hv z).mp hzv with rfl | rfl <;> simp
      · rintro (rfl | rfl)
        · exact ⟨a, rfl, (hv a).mpr (Or.inl rfl)⟩
        · exact ⟨b, rfl, (hv b).mpr (Or.inr rfl)⟩
    · constructor
      · rintro ⟨z, rfl, hzp⟩
        rcases (hp z).mp hzp with rfl | rfl <;> simp
      · rintro (rfl | rfl)
        · exact ⟨u, rfl, (hp u).mpr (Or.inl rfl)⟩
        · exact ⟨v, rfl, (hp v).mpr (Or.inr rfl)⟩

private lemma cm_realize_fMemPair_class {M : Type} [setLang.Structure M] (hext : M ⊨ zfExt)
    (F : ClassModel M) (a b : M) :
    fMemPair.Realize emptyEnv ![F, embed a, embed b] ↔
      ∃ p : M, p ∈ F.carrier ∧ sIsPair.Realize emptyEnv ![p, a, b] := by
  simp only [fMemPair, realize_exSet, BoundedFormula.realize_inf, realize_cMem, realize_mapBdCls,
    snoc_vec3, Matrix.cons_val_zero, Matrix.cons_val]
  have hc : ∀ p, (![F, embed a, embed b, embed p] : Fin 4 → ClassModel M) ∘ ![3, 1, 2] =
      ![embed p, embed a, embed b] := by intro p; funext i; fin_cases i <;> rfl
  simp only [hc, mem_embed_iff hext, cm_realize_fIsPair hext]

private lemma cm_realize_fMemPair_set {M : Type} [setLang.Structure M] (hext : M ⊨ zfExt)
    (F a b : M) :
    fMemPair.Realize emptyEnv ![embed F, embed a, embed b] ↔
      sMemPair.Realize emptyEnv ![F, a, b] := by
  rw [cm_realize_fMemPair_class hext]
  simp only [sMemPair, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_sMem,
    realize_mapBdSet, snoc_vec3, Matrix.cons_val_zero, Matrix.cons_val]
  have hc : ∀ p, (![F, a, b, p] : Fin 4 → M) ∘ ![3, 1, 2] = ![p, a, b] := by
    intro p; funext i; fin_cases i <;> rfl
  simp only [hc]; rfl

private lemma cm_realize_fIsInjection_class {M : Type} [setLang.Structure M] (hext : M ⊨ zfExt)
    (F : ClassModel M) (x y : M) :
    fIsInjection.Realize emptyEnv ![F, embed x, embed y] ↔
      (∀ p ∈ F.carrier, ∃ a : M, memOf a x ∧ ∃ b : M, memOf b y ∧
        sIsPair.Realize emptyEnv ![p, a, b]) ∧
      (∀ a : M, memOf a x → ∃ b : M, memOf b y ∧
        fMemPair.Realize emptyEnv ![F, embed a, embed b] ∧
        ∀ b' : M, fMemPair.Realize emptyEnv ![F, embed a, embed b'] → b' = b) ∧
      (∀ a₁ a₂ b : M, fMemPair.Realize emptyEnv ![F, embed a₁, embed b] →
        fMemPair.Realize emptyEnv ![F, embed a₂, embed b] → a₁ = a₂) := by
  simp only [fIsInjection, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_allSet, realize_exSet, realize_cMem, realize_cEq,
    realize_mapBdCls, snoc_vec3, snoc_vec4, snoc_vec5,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hc1 : ∀ P a b, (![F, embed x, embed y, P, embed a, embed b] : Fin 6 → ClassModel M) ∘
      ![3, 4, 5] = ![P, embed a, embed b] := by intro P a b; funext i; fin_cases i <;> rfl
  have hc2 : ∀ a b, (![F, embed x, embed y, embed a, embed b] : Fin 5 → ClassModel M) ∘
      ![0, 3, 4] = ![F, embed a, embed b] := by intro a b; funext i; fin_cases i <;> rfl
  have hc3 : ∀ a b b', (![F, embed x, embed y, embed a, embed b, embed b'] : Fin 6 → ClassModel M) ∘
      ![0, 3, 5] = ![F, embed a, embed b'] := by intro a b b'; funext i; fin_cases i <;> rfl
  have hc5 : ∀ a₁ a₂ b,
      (![F, embed x, embed y, embed a₁, embed a₂, embed b] : Fin 6 → ClassModel M) ∘
      ![0, 4, 5] = ![F, embed a₂, embed b] := by intro a₁ a₂ b; funext i; fin_cases i <;> rfl
  simp only [hc1, hc2, hc3, hc5, mem_embed_iff hext]
  simp only [(embed_injective hext).eq_iff]
  constructor
  · rintro ⟨⟨hdom, htot⟩, hinj⟩
    refine ⟨fun p hp => ?_, fun a ha => ?_, hinj⟩
    · rcases hdom (embed p) ⟨p, rfl, hp⟩ with ⟨a, ha, b, hb, hpab⟩
      rw [cm_realize_fIsPair hext] at hpab
      exact ⟨a, ha, b, hb, hpab⟩
    · rcases htot a ha with ⟨b, ⟨hb, hab⟩, hu⟩
      exact ⟨b, hb, hab, hu⟩
  · rintro ⟨hdom, htot, hinj⟩
    refine ⟨⟨?_, ?_⟩, hinj⟩
    · rintro P ⟨p, rfl, hp⟩
      rcases hdom p hp with ⟨a, ha, b, hb, hpab⟩
      exact ⟨a, ha, b, hb, (cm_realize_fIsPair hext p a b).mpr hpab⟩
    · intro a ha
      rcases htot a ha with ⟨b, hb, hab, hu⟩
      exact ⟨b, ⟨hb, hab⟩, hu⟩

private lemma cm_realize_fIsInjection_set {M : Type} [setLang.Structure M] (hext : M ⊨ zfExt)
    (F x y : M) :
    fIsInjection.Realize emptyEnv ![embed F, embed x, embed y] ↔
      sIsInjection.Realize emptyEnv ![F, x, y] := by
  rw [cm_realize_fIsInjection_class hext]
  simp only [cm_realize_fMemPair_set hext, sIsInjection, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    realize_sMem, realize_sEq, realize_mapBdSet, snoc_vec3, snoc_vec4, snoc_vec5,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hc1 : ∀ p a b, (![F, x, y, p, a, b] : Fin 6 → M) ∘ ![3, 4, 5] = ![p, a, b] := by
    intro p a b; funext i; fin_cases i <;> rfl
  have hc2 : ∀ a b, (![F, x, y, a, b] : Fin 5 → M) ∘ ![0, 3, 4] = ![F, a, b] := by
    intro a b; funext i; fin_cases i <;> rfl
  have hc3 : ∀ a b b', (![F, x, y, a, b, b'] : Fin 6 → M) ∘ ![0, 3, 5] = ![F, a, b'] := by
    intro a b b'; funext i; fin_cases i <;> rfl
  have hc5 : ∀ a₁ a₂ b, (![F, x, y, a₁, a₂, b] : Fin 6 → M) ∘ ![0, 4, 5] = ![F, a₂, b] := by
    intro a₁ a₂ b; funext i; fin_cases i <;> rfl
  simp only [hc1, hc2, hc3, hc5]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, fun a ha => by rcases h2 a ha with ⟨b, hb, hab, hu⟩; exact ⟨b, ⟨hb, hab⟩, hu⟩⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun a ha => by rcases h2 a ha with ⟨b, ⟨hb, hab⟩, hu⟩; exact ⟨b, hb, hab, hu⟩, h3⟩

private lemma cm_realize_fIsInfinite {M : Type} [setLang.Structure M] (hext : M ⊨ zfExt) (x : M) :
    fIsInfinite.Realize emptyEnv ![embed x] ↔ sIsInfinite.Realize emptyEnv ![x] := by
  simp only [fIsInfinite, sIsInfinite, BoundedFormula.realize_inf, realize_allSet, realize_exSet,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    BoundedFormula.realize_ex, realize_cIsSet, realize_cMem, realize_sMem,
    realize_mapBdCls, realize_mapBdSet, snoc_vec1, snoc_vec2, snoc_vec3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hc1 : ∀ ω, (![embed x, embed ω] : Fin 2 → ClassModel M) ∘ ![1] = ![embed ω] := by
    intro ω; funext i; fin_cases i; rfl
  have hc1s : ∀ ω, (![x, ω] : Fin 2 → M) ∘ ![1] = ![ω] := by
    intro ω; funext i; fin_cases i; rfl
  have hc2 : ∀ ω α f, (![embed x, embed ω, embed α, embed f] : Fin 4 → ClassModel M) ∘ ![3, 0, 2] =
      ![embed f, embed x, embed α] := by intro ω α f; funext i; fin_cases i <;> rfl
  have hc2s : ∀ ω α f, (![x, ω, α, f] : Fin 4 → M) ∘ ![3, 0, 2] = ![f, x, α] := by
    intro ω α f; funext i; fin_cases i <;> rfl
  simp only [hc1, hc1s, hc2, hc2s, mem_embed_iff hext, cm_realize_fIsOmega hext,
    cm_realize_fIsInjection_set hext]
  exact ⟨fun h => h.2, fun h => ⟨⟨x, rfl⟩, h⟩⟩

/-! ### Pair existence & uniqueness in any model `M ≡ ZFSet.{0}` -/

private def sPairExistsAndInj : setLang.Sentence :=
  (∀' ∀' (∃' (mapBdSet ![2, 0, 1] sIsPair))) ⊓
  (∀' ∀' ∀' ∀' ∀' (mapBdSet ![0, 1, 2] sIsPair ⟹ mapBdSet ![0, 3, 4] sIsPair ⟹
    (sBd 1 =' sBd 3 ⊓ sBd 2 =' sBd 4)))

private lemma zfset_models_sPairExistsAndInj : ZFSet.{0} ⊨ sPairExistsAndInj := by
  rw [realize_sentence_set]
  simp only [sPairExistsAndInj, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, realize_mapBdSet, realize_sEq,
    snoc_emptyFin, snoc_vec1, snoc_vec2, snoc_vec3, snoc_vec4,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨fun a b => ⟨a.pair b, ?_⟩, fun p a₁ b₁ a₂ b₂ h1 h2 => ?_⟩
  · have hc : (![a, b, a.pair b] : Fin 3 → ZFSet.{0}) ∘ ![2, 0, 1] = ![a.pair b, a, b] := by
      funext i; fin_cases i <;> rfl
    rw [hc, zfset_realize_sIsPair]
  · have hc1 : (![p, a₁, b₁, a₂, b₂] : Fin 5 → ZFSet.{0}) ∘ ![0, 1, 2] = ![p, a₁, b₁] := by
      funext i; fin_cases i <;> rfl
    have hc2 : (![p, a₁, b₁, a₂, b₂] : Fin 5 → ZFSet.{0}) ∘ ![0, 3, 4] = ![p, a₂, b₂] := by
      funext i; fin_cases i <;> rfl
    rw [hc1, zfset_realize_sIsPair] at h1
    rw [hc2, zfset_realize_sIsPair] at h2
    exact ZFSet.pair_inj.mp (h1.symm.trans h2)

/-! ### Main consistency proof: `ClassModel M ⊨ internalizationTheory` -/

private theorem internalizationTheory_isSatisfiable : internalizationTheory.IsSatisfiable := by
  rcases build_saturated_model with ⟨M, stM, hMne, hMcnt, heqZF, hsatA, hsatB⟩
  let : setLang.Structure M := stM
  have : Nonempty M := hMne
  have : Countable M := hMcnt
  have : ZFSet.{0} ⊨ zfTheory := zfset_models_zfTheory
  have hM_zf : M ⊨ zfTheory := by
    rw [Theory.model_iff]
    intro σ hσ
    exact (heqZF σ).mpr (Theory.realize_sentence_of_mem zfTheory hσ)
  have hext : M ⊨ zfExt := Theory.realize_sentence_of_mem zfTheory (by left; left; simp)
  have hPair : M ⊨ sPairExistsAndInj := (heqZF _).mpr zfset_models_sPairExistsAndInj
  rw [realize_sentence_set] at hPair
  simp only [sPairExistsAndInj, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, realize_mapBdSet, realize_sEq,
    snoc_emptyFin, snoc_vec1, snoc_vec2, snoc_vec3, snoc_vec4,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hPair
  have hPairEx : ∀ a b : M, ∃ p : M, sIsPair.Realize emptyEnv ![p, a, b] := by
    intro a b
    rcases hPair.1 a b with ⟨p, hp⟩
    have hc : (![a, b, p] : Fin 3 → M) ∘ ![2, 0, 1] = ![p, a, b] := by funext i; fin_cases i <;> rfl
    rw [hc] at hp; exact ⟨p, hp⟩
  have hPairInj : ∀ p a₁ b₁ a₂ b₂ : M,
      sIsPair.Realize emptyEnv ![p, a₁, b₁] → sIsPair.Realize emptyEnv ![p, a₂, b₂] →
      a₁ = a₂ ∧ b₁ = b₂ := by
    intro p a₁ b₁ a₂ b₂ h1 h2
    have hc1 : (![p, a₁, b₁, a₂, b₂] : Fin 5 → M) ∘ ![0, 1, 2] = ![p, a₁, b₁] := by
      funext i; fin_cases i <;> rfl
    have hc2 : (![p, a₁, b₁, a₂, b₂] : Fin 5 → M) ∘ ![0, 3, 4] = ![p, a₂, b₂] := by
      funext i; fin_cases i <;> rfl
    exact hPair.2 p a₁ b₁ a₂ b₂ (by rw [hc1]; exact h1) (by rw [hc2]; exact h2)
  have hCM_mod : ClassModel M ⊨ internalizationTheory := by
    rw [Theory.model_iff]
    intro σ hσ
    rcases hσ with ((hzf | hbasic) | ⟨k, φ, rfl⟩) | ⟨n, rfl⟩
    · -- relativizeSet '' zfTheory
      rcases hzf with ⟨τ, hτ, rfl⟩
      rw [realize_sentence_cls]
      have hc : (embed ∘ (emptyFin : Fin 0 → M)) = emptyFin := Subsingleton.elim _ _
      rw [← hc, realize_relativizeSet hext τ emptyFin, ← realize_sentence_set]
      exact Theory.realize_sentence_of_mem zfTheory hτ
    · rcases hbasic with rfl | rfl | rfl
      · -- axClassExt
        rw [realize_sentence_cls]
        simp only [axClassExt, BoundedFormula.realize_all, BoundedFormula.realize_imp,
          BoundedFormula.realize_iff, realize_cMem, realize_cEq,
          snoc_emptyFin, snoc_vec1, snoc_vec2,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        intro X Y hXY
        cases X; cases Y; congr 1
        apply Set.ext; intro x
        have hx := hXY (embed x)
        rwa [mem_embed_iff hext, mem_embed_iff hext] at hx
      · -- axSetIsClass
        rw [realize_sentence_cls]
        simp only [axSetIsClass, realize_allSet, BoundedFormula.realize_ex, realize_cEq,
          snoc_emptyFin, snoc_vec1, Matrix.cons_val_zero, Matrix.cons_val_one]
        intro x; exact ⟨embed x, rfl⟩
      · -- axElemIsSet
        rw [realize_sentence_cls]
        simp only [axElemIsSet, BoundedFormula.realize_all, BoundedFormula.realize_imp,
          realize_cMem, realize_cIsSet, snoc_emptyFin, snoc_vec1,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        intro X Y ⟨x, hx, _⟩; exact ⟨x, hx⟩
    · -- axClassComp k φ
      rw [axClassComp, realize_closeAllCls]
      intro Zs
      simp only [BoundedFormula.realize_ex, realize_allSet, BoundedFormula.realize_iff,
        realize_cMem, realize_mapBdCls, Fin.snoc_last, Fin.snoc_castSucc]
      let X : ClassModel M := ⟨{ y : M | φ.Realize emptyEnv (Fin.snoc Zs (embed y)) }⟩
      refine ⟨X, fun y => ?_⟩
      rw [mem_embed_iff hext]
      have hcomp : (Fin.snoc (Fin.snoc Zs X) (embed y)) ∘
          (Fin.snoc (fun i : Fin k => Fin.castAdd 2 i) (Fin.last (k + 1))) =
          Fin.snoc Zs (embed y) := by
        funext i
        refine Fin.lastCases (by simp [Function.comp]) (fun j => ?_) i
        simp only [Function.comp, Fin.snoc_castSucc]
        have hj : (Fin.castAdd 2 j : Fin (k + 2)) = Fin.castSucc (Fin.castSucc j) := by ext; rfl
        rw [hj, Fin.snoc_castSucc, Fin.snoc_castSucc]
      rw [hcomp]; rfl
    · -- axInternalize n
      rw [realize_sentence_cls]
      simp only [axInternalize, realize_allSet, BoundedFormula.realize_imp,
        BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_mapBdCls,
        snoc_emptyFin, snoc_vec1, snoc_vec2]
      intro x y hxInf hyInf
      have hcx : (![embed x, embed y] : Fin 2 → ClassModel M) ∘ ![0] = ![embed x] := by
        funext i; fin_cases i; rfl
      have hcy : (![embed x, embed y] : Fin 2 → ClassModel M) ∘ ![1] = ![embed y] := by
        funext i; fin_cases i; rfl
      rw [hcx, cm_realize_fIsInfinite hext] at hxInf
      rw [hcy, cm_realize_fIsInfinite hext] at hyInf
      -- Step 1: get closed transitive set A containing x
      have hCT := (heqZF sExistsClosedTrans).mpr zfset_models_sExistsClosedTrans
      rw [realize_sentence_set] at hCT
      simp only [sExistsClosedTrans, BoundedFormula.realize_all, BoundedFormula.realize_ex,
        BoundedFormula.realize_inf, realize_sMem, realize_mapBdSet,
        snoc_emptyFin, snoc_vec1, Matrix.cons_val_zero, Matrix.cons_val_one] at hCT
      rcases hCT x with ⟨A, ⟨hAtrans, hxA⟩, hApow⟩
      have hcA : (![x, A] : Fin 2 → M) ∘ ![1] = ![A] := by funext i; fin_cases i; rfl
      rw [hcA] at hAtrans hApow
      have hAtrans_rel : ∀ u v : M, memOf u A → memOf v u → memOf v A := by
        simp only [sIsTrans, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_sMem,
          snoc_vec1, snoc_vec2, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hAtrans
        exact fun u v hu hv => hAtrans u hu v hv
      -- Step 2: get countable transitive B and x' ∈ B with (A, x) ≡ (B, x')
      rcases hsatA A x hAtrans hxA with ⟨B, x', hBtrans, hBcnt, hx'B, hABeq⟩
      have hBtrans_rel : ∀ u v : M, memOf u B → memOf v u → memOf v B := by
        simp only [sIsTrans, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_sMem,
          snoc_vec1, snoc_vec2, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hBtrans
        exact fun u v hu hv => hBtrans u hu v hv
      -- Step 3: back-and-forth isomorphism τ : A ≃ B with τ x = x'
      rcases back_and_forth hsatB A B x x' hxA hx'B hABeq with ⟨τ, hτx, hτmem⟩
      -- Step 4: internal set injection h : x' ↣ y in M
      have hInjEx := (heqZF sCountableToInfiniteInj).mpr zfset_models_sCountableToInfiniteInj
      rw [realize_sentence_set] at hInjEx
      simp only [sCountableToInfiniteInj, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        BoundedFormula.realize_ex, realize_sMem, realize_mapBdSet,
        snoc_emptyFin, snoc_vec1, snoc_vec2, snoc_vec3,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hInjEx
      have hcB0 : (![B, x', y] : Fin 3 → M) ∘ ![0] = ![B] := by funext i; fin_cases i; rfl
      have hcy2 : (![B, x', y] : Fin 3 → M) ∘ ![2] = ![y] := by funext i; fin_cases i; rfl
      rcases hInjEx B x' y (by rw [hcB0]; exact hBtrans) (by rw [hcB0]; exact hBcnt) hx'B
          (by rw [hcy2]; exact hyInf) with ⟨h, hhInj⟩
      have hch : (![B, x', y, h] : Fin 4 → M) ∘ ![3, 1, 2] = ![h, x', y] := by
        funext i; fin_cases i <;> rfl
      rw [hch] at hhInj
      -- Unpack hhInj
      have hhInj' : (∀ p : M, memOf p h → ∃ a' : M, memOf a' x' ∧ ∃ b : M, memOf b y ∧
            sIsPair.Realize emptyEnv ![p, a', b]) ∧
          (∀ a' : M, memOf a' x' → ∃ b : M, memOf b y ∧
            sMemPair.Realize emptyEnv ![h, a', b] ∧
            ∀ b' : M, sMemPair.Realize emptyEnv ![h, a', b'] → b' = b) ∧
          (∀ a₁' a₂' b : M, sMemPair.Realize emptyEnv ![h, a₁', b] →
            sMemPair.Realize emptyEnv ![h, a₂', b] → a₁' = a₂') := by
        have := (cm_realize_fIsInjection_set hext h x' y).mpr hhInj
        rw [cm_realize_fIsInjection_class hext] at this
        simp only [cm_realize_fMemPair_set hext] at this; exact this
      -- Step 5: define class injection J = h ∘ (τ ↾ x)
      let J : ClassModel M :=
        ⟨{ p : M | ∃ (a : M) (ha : memOf a x) (b : M),
            sIsPair.Realize emptyEnv ![p, a, b] ∧
            sMemPair.Realize emptyEnv ![h, (τ ⟨a, hAtrans_rel x a hxA ha⟩).1, b] }⟩
      have hJ_memPair : ∀ a b : M, fMemPair.Realize emptyEnv ![J, embed a, embed b] ↔
          ∃ ha : memOf a x,
            sMemPair.Realize emptyEnv ![h, (τ ⟨a, hAtrans_rel x a hxA ha⟩).1, b] := by
        intro a b
        rw [cm_realize_fMemPair_class hext]
        constructor
        · rintro ⟨p, ⟨a₁, ha₁, b₁, hp1, hh1⟩, hp2⟩
          rcases hPairInj p a₁ b₁ a b hp1 hp2 with ⟨rfl, rfl⟩
          exact ⟨ha₁, hh1⟩
        · rintro ⟨ha, hh⟩
          rcases hPairEx a b with ⟨p, hp⟩
          exact ⟨p, ⟨a, ha, b, hp, hh⟩, hp⟩
      have hJ_inj : fIsInjection.Realize emptyEnv ![J, embed x, embed y] := by
        rw [cm_realize_fIsInjection_class hext]
        refine ⟨?_, ?_, ?_⟩
        · rintro p ⟨a, ha, b, hp, hh⟩
          simp only [sMemPair, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_sMem,
            realize_mapBdSet, snoc_vec3, Matrix.cons_val_zero, Matrix.cons_val] at hh
          rcases hh with ⟨q, hqh, hqpair⟩
          have hcq : (![h, (τ ⟨a, hAtrans_rel x a hxA ha⟩).1, b, q] : Fin 4 → M) ∘ ![3, 1, 2] =
              ![q, (τ ⟨a, hAtrans_rel x a hxA ha⟩).1, b] := by funext i; fin_cases i <;> rfl
          rw [hcq] at hqpair
          rcases hhInj'.1 q hqh with ⟨a', _, b', hb'y, hq'⟩
          rcases hPairInj q _ b a' b' hqpair hq' with ⟨_, rfl⟩
          exact ⟨a, ha, b, hb'y, hp⟩
        · intro a ha
          have hτa_mem : memOf (τ ⟨a, hAtrans_rel x a hxA ha⟩).1 x' := by
            have := (hτmem ⟨a, hAtrans_rel x a hxA ha⟩ ⟨x, hxA⟩).mp ha
            rwa [hτx] at this
          rcases hhInj'.2.1 _ hτa_mem with ⟨b, hby, hhb, huniq⟩
          refine ⟨b, hby, (hJ_memPair a b).mpr ⟨ha, hhb⟩, fun b' hb' => ?_⟩
          rcases (hJ_memPair a b').mp hb' with ⟨_, hhb'⟩
          exact huniq b' hhb'
        · intro a₁ a₂ b h1 h2
          rcases (hJ_memPair a₁ b).mp h1 with ⟨ha1, hh1⟩
          rcases (hJ_memPair a₂ b).mp h2 with ⟨ha2, hh2⟩
          have hτeq : τ ⟨a₁, hAtrans_rel x a₁ hxA ha1⟩ = τ ⟨a₂, hAtrans_rel x a₂ hxA ha2⟩ :=
            Subtype.ext (hhInj'.2.2 _ _ b hh1 hh2)
          exact congrArg Subtype.val (τ.injective hτeq)
      -- Step 6: prove ∀ k ≥ 1, ∀ s, ∃ t, fIsImageN k (J, embed s, embed t)
      -- Key induction lemma on k : ℕ for level k + 1
      have hKey : ∀ (k : ℕ) (s r : M) (hrA : memOf r A) (t : M),
          (sIsTrunc k).Realize emptyEnv ![x, s, r] →
          ((sIsImageN (k + 1)).Realize emptyEnv ![h, (τ ⟨r, hrA⟩).1, t] ↔
            (fIsImageN (k + 1)).Realize emptyEnv ![J, embed s, embed t]) := by
        intro k
        induction k with
        | zero =>
          intro s r hrA t hr
          simp only [sIsTrunc, BoundedFormula.realize_all, BoundedFormula.realize_iff,
            BoundedFormula.realize_inf, realize_sMem, snoc_vec3,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hr
          rw [sIsImageN, fIsImageN]
          simp only [BoundedFormula.realize_all, BoundedFormula.realize_iff,
            BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_exSet,
            realize_sMem, realize_cIsSet, realize_cMem, realize_mapBdSet, realize_mapBdCls,
            snoc_vec3, snoc_vec4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have hcS : ∀ u w, (![h, (τ ⟨r, hrA⟩).1, t, u, w] : Fin 5 → M) ∘ ![0, 4, 3] =
              ![h, w, u] := by intro u w; funext i; fin_cases i <;> rfl
          have hcC : ∀ U v, (![J, embed s, embed t, U, embed v] : Fin 5 → ClassModel M) ∘
              ![0, 4, 3] = ![J, embed v, U] := by intro U v; funext i; fin_cases i <;> rfl
          simp only [hcS, hcC, sIsImageN, fIsImageN, mem_embed_iff hext]
          have hmem_τr : ∀ w : M, memOf w (τ ⟨r, hrA⟩).1 ↔
              ∃ v : M, memOf v s ∧ ∃ hvx : memOf v x,
                w = (τ ⟨v, hAtrans_rel x v hxA hvx⟩).1 := by
            intro w
            constructor
            · intro hw
              have hwB : memOf w B := hBtrans_rel _ w (τ ⟨r, hrA⟩).2 hw
              let v0 := τ.symm ⟨w, hwB⟩
              have hv0r : memOf v0.1 r := by
                have := (hτmem v0 ⟨r, hrA⟩).mpr (by simpa [v0] using hw)
                exact this
              rcases (hr v0.1).mp hv0r with ⟨hvs, hvx⟩
              refine ⟨v0.1, hvs, hvx, ?_⟩
              have hsub : (⟨v0.1, hAtrans_rel x v0.1 hxA hvx⟩ : {u : M // memOf u A}) = v0 := rfl
              rw [hsub]; simp [v0]
            · rintro ⟨v, hvs, hvx, rfl⟩
              exact (hτmem ⟨v, hAtrans_rel x v hxA hvx⟩ ⟨r, hrA⟩).mp ((hr v).mpr ⟨hvs, hvx⟩)
          constructor
          · intro hL U
            constructor
            · rintro ⟨u, rfl, hut⟩
              refine ⟨⟨u, rfl⟩, ?_⟩
              rcases (hL u).mp hut with ⟨w, hwr, hhwu⟩
              rcases (hmem_τr w).mp hwr with ⟨v, hvs, hvx, rfl⟩
              exact ⟨v, hvs, (hJ_memPair v u).mpr ⟨hvx, hhwu⟩⟩
            · rintro ⟨⟨u, rfl⟩, v, hvs, hJvu⟩
              rcases (hJ_memPair v u).mp hJvu with ⟨hvx, hhvu⟩
              refine ⟨u, rfl, (hL u).mpr ⟨(τ ⟨v, hAtrans_rel x v hxA hvx⟩).1,
                (hmem_τr _).mpr ⟨v, hvs, hvx, rfl⟩, hhvu⟩⟩
          · intro hR u
            have hRu := hR (embed u)
            rw [mem_embed_iff hext] at hRu
            constructor
            · intro hut
              rcases (hRu.mp hut).2 with ⟨v, hvs, hJvu⟩
              rcases (hJ_memPair v u).mp hJvu with ⟨hvx, hhvu⟩
              exact ⟨(τ ⟨v, hAtrans_rel x v hxA hvx⟩).1,
                (hmem_τr _).mpr ⟨v, hvs, hvx, rfl⟩, hhvu⟩
            · rintro ⟨w, hwr, hhwu⟩
              rcases (hmem_τr w).mp hwr with ⟨v, hvs, hvx, rfl⟩
              exact hRu.mpr ⟨⟨u, rfl⟩, v, hvs, (hJ_memPair v u).mpr ⟨hvx, hhwu⟩⟩
        | succ k ih =>
          intro s r hrA t hr
          rw [sIsTrunc] at hr
          simp only [BoundedFormula.realize_all, BoundedFormula.realize_iff,
            BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_sMem, realize_mapBdSet,
            snoc_vec3, snoc_vec4, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val] at hr
          have hcTr : ∀ u v, (![x, s, r, u, v] : Fin 5 → M) ∘ ![0, 4, 3] = ![x, v, u] := by
            intro u v; funext i; fin_cases i <;> rfl
          simp only [hcTr] at hr
          have hTruncEx := (heqZF (sExistsTrunc k)).mpr (zfset_models_sExistsTrunc k)
          rw [realize_sentence_set] at hTruncEx
          simp only [sExistsTrunc, BoundedFormula.realize_all, BoundedFormula.realize_imp,
            BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_sMem, realize_mapBdSet,
            snoc_emptyFin, snoc_vec1, snoc_vec2, snoc_vec3,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hTruncEx
          have hTr_of : ∀ v : M,
              ∃ rv : M, memOf rv A ∧ (sIsTrunc k).Realize emptyEnv ![x, v, rv] := by
            intro v
            have hc1 : (![x, A] : Fin 2 → M) ∘ ![1] = ![A] := by funext i; fin_cases i; rfl
            rcases hTruncEx x A (by rw [hc1]; exact hAtrans) hxA (by rw [hc1]; exact hApow) v with
              ⟨rv, hrvA, hrv⟩
            have hc2 : (![x, A, v, rv] : Fin 4 → M) ∘ ![0, 2, 3] = ![x, v, rv] := by
              funext i; fin_cases i <;> rfl
            rw [hc2] at hrv
            exact ⟨rv, hrvA, hrv⟩
          rw [sIsImageN, fIsImageN]
          simp only [BoundedFormula.realize_all, BoundedFormula.realize_iff,
            BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_exSet,
            realize_sMem, realize_cIsSet, realize_cMem, realize_mapBdSet, realize_mapBdCls,
            snoc_vec3, snoc_vec4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have hcS : ∀ u w, (![h, (τ ⟨r, hrA⟩).1, t, u, w] : Fin 5 → M) ∘ ![0, 4, 3] =
              ![h, w, u] := by intro u w; funext i; fin_cases i <;> rfl
          have hcC : ∀ U v, (![J, embed s, embed t, U, embed v] : Fin 5 → ClassModel M) ∘
              ![0, 4, 3] = ![J, embed v, U] := by intro U v; funext i; fin_cases i <;> rfl
          simp only [hcS, hcC, mem_embed_iff hext]
          have hmem_τr : ∀ w : M, memOf w (τ ⟨r, hrA⟩).1 ↔
              ∃ v : M, memOf v s ∧ ∃ (rv : M) (hrvA : memOf rv A),
                (sIsTrunc k).Realize emptyEnv ![x, v, rv] ∧ w = (τ ⟨rv, hrvA⟩).1 := by
            intro w
            constructor
            · intro hw
              have hwB : memOf w B := hBtrans_rel _ w (τ ⟨r, hrA⟩).2 hw
              let rv0 := τ.symm ⟨w, hwB⟩
              have hrv0r : memOf rv0.1 r := (hτmem rv0 ⟨r, hrA⟩).mpr (by simpa [rv0] using hw)
              rcases (hr rv0.1).mp hrv0r with ⟨v, hvs, hrv0⟩
              refine ⟨v, hvs, rv0.1, rv0.2, hrv0, ?_⟩
              simp [rv0]
            · rintro ⟨v, hvs, rv, hrvA, hrv, rfl⟩
              exact (hτmem ⟨rv, hrvA⟩ ⟨r, hrA⟩).mp ((hr rv).mpr ⟨v, hvs, hrv⟩)
          constructor
          · intro hL U
            constructor
            · rintro ⟨u, rfl, hut⟩
              refine ⟨⟨u, rfl⟩, ?_⟩
              rcases (hL u).mp hut with ⟨w, hwr, hhwu⟩
              rcases (hmem_τr w).mp hwr with ⟨v, hvs, rv, hrvA, hrv, rfl⟩
              exact ⟨v, hvs, (ih v rv hrvA u hrv).mp hhwu⟩
            · rintro ⟨⟨u, rfl⟩, v, hvs, hJvu⟩
              rcases hTr_of v with ⟨rv, hrvA, hrv⟩
              refine ⟨u, rfl, (hL u).mpr ⟨(τ ⟨rv, hrvA⟩).1,
                (hmem_τr _).mpr ⟨v, hvs, rv, hrvA, hrv, rfl⟩, (ih v rv hrvA u hrv).mpr hJvu⟩⟩
          · intro hR u
            have hRu := hR (embed u)
            rw [mem_embed_iff hext] at hRu
            constructor
            · intro hut
              rcases (hRu.mp hut).2 with ⟨v, hvs, hJvu⟩
              rcases hTr_of v with ⟨rv, hrvA, hrv⟩
              exact ⟨(τ ⟨rv, hrvA⟩).1, (hmem_τr _).mpr ⟨v, hvs, rv, hrvA, hrv, rfl⟩,
                (ih v rv hrvA u hrv).mpr hJvu⟩
            · rintro ⟨w, hwr, hhwu⟩
              rcases (hmem_τr w).mp hwr with ⟨v, hvs, rv, hrvA, hrv, rfl⟩
              exact hRu.mpr ⟨⟨u, rfl⟩, v, hvs, (ih v rv hrvA u hrv).mp hhwu⟩
      -- Deduce fAllSetsHaveImageN (k + 1) for every k
      have hAllK : ∀ k : ℕ, (fAllSetsHaveImageN (k + 1)).Realize emptyEnv ![J] := by
        intro k
        simp only [fAllSetsHaveImageN, realize_allSet, realize_exSet, realize_mapBdCls,
          snoc_vec1, snoc_vec2]
        intro s
        have hTr := (heqZF (sExistsTrunc k)).mpr (zfset_models_sExistsTrunc k)
        rw [realize_sentence_set] at hTr
        simp only [sExistsTrunc, BoundedFormula.realize_all, BoundedFormula.realize_imp,
          BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_sMem, realize_mapBdSet,
          snoc_emptyFin, snoc_vec1, snoc_vec2, snoc_vec3,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hTr
        have hc1 : (![x, A] : Fin 2 → M) ∘ ![1] = ![A] := by funext i; fin_cases i; rfl
        rcases hTr x A (by rw [hc1]; exact hAtrans) hxA (by rw [hc1]; exact hApow) s with
          ⟨r, hrA, hr⟩
        have hc2 : (![x, A, s, r] : Fin 4 → M) ∘ ![0, 2, 3] = ![x, s, r] := by
          funext i; fin_cases i <;> rfl
        rw [hc2] at hr
        have hIm := (heqZF (sExistsImageN k)).mpr (zfset_models_sExistsImageN k)
        rw [realize_sentence_set] at hIm
        simp only [sExistsImageN, BoundedFormula.realize_all, BoundedFormula.realize_imp,
          BoundedFormula.realize_ex, realize_mapBdSet,
          snoc_emptyFin, snoc_vec1, snoc_vec2, snoc_vec3, snoc_vec4] at hIm
        have hch0 : (![h, x', y] : Fin 3 → M) ∘ ![0, 1, 2] = ![h, x', y] := by
          funext i; fin_cases i <;> rfl
        rcases hIm h x' y (by rw [hch0]; exact hhInj) (τ ⟨r, hrA⟩).1 with ⟨t, ht⟩
        have hct : (![h, x', y, (τ ⟨r, hrA⟩).1, t] : Fin 5 → M) ∘ ![0, 3, 4] =
            ![h, (τ ⟨r, hrA⟩).1, t] := by funext i; fin_cases i <;> rfl
        rw [hct] at ht
        refine ⟨t, ?_⟩
        have hcJ : (![J, embed s, embed t] : Fin 3 → ClassModel M) ∘ ![0, 1, 2] =
            ![J, embed s, embed t] := by funext i; fin_cases i <;> rfl
        rw [hcJ]
        exact (hKey k s r hrA t hr).mp ht
      have hUpTo : ∀ m : ℕ, (fAllImagesUpTo m).Realize emptyEnv ![J] := by
        intro m; induction m with
        | zero => exact hAllK 0
        | succ m ih => exact BoundedFormula.realize_inf.mpr ⟨ih, hAllK (m + 1)⟩
      refine ⟨J, ?_, ?_⟩
      · have hc : (![embed x, embed y, J] : Fin 3 → ClassModel M) ∘ ![2, 0, 1] =
            ![J, embed x, embed y] := by funext i; fin_cases i <;> rfl
        rw [hc]; exact hJ_inj
      · have hc : (![embed x, embed y, J] : Fin 3 → ClassModel M) ∘ ![2] = ![J] := by
          funext i; fin_cases i; rfl
        rw [hc]; exact hUpTo n
  have hCM_ne : Nonempty (ClassModel M) := ⟨⟨∅⟩⟩
  exact ⟨Theory.ModelType.of internalizationTheory (ClassModel M)⟩

end OMA.P_mo_406957

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406957.main) :=
  not_not.mpr OMA.P_mo_406957.internalizationTheory_isSatisfiable
