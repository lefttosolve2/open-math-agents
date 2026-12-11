import OMAStatements.S_mo_380999
import Mathlib.Data.Rat.Denumerable
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Proof of MO 380999: Sharp Borel complexity of special unions of Polish spaces

Proves both parts of `OMA.S_mo_380999.main`:
1. The compact-union `G_δ` condition alone implies `⋃ q : ℚ, A q` is `G_{δσ}` (`Σ⁰₃`).
2. On the compact metrizable space `X = ℕ → ℕ → Bool`, we partition the canonical `Σ⁰₃`-complete
   set `S₃ = {z | ∃ j, ∀ N, ∃ n ≥ N, z j n = true}` into pairwise disjoint nonempty `G_δ` sets
   `G_σ` indexed by `σ : List ℕ` (fixing exact last-`true` positions on rows `< σ.length` and
   requiring infinitely many `true`s on row `σ.length`), with `closure (G_σ) = F_σ`.
   We construct a midpoint nested-interval tree `q : List ℕ → ℚ` inside `(0, 1)` skipping an
   enumeration of `ℚ` level-by-level so every infinite branch converges to an irrational real
   number, and transport `G_σ` along an order isomorphism `φ : ℚ ≃o Set.range q` (also a
   homeomorphism `ℚ ≃ₜ Set.range q`). We verify:
   - `K ⊆ ℚ` compact => `⋃_{q ∈ K} A_q` is `G_δ` (by well-founded tree induction);
   - `D ⊆ ℚ` discrete => `⋃_{q ∈ D} A_q` is `G_δ \ G_δ` (via a unified tree-difference lemma);
   - `P ⊆ ℚ` Polish => `⋃_{q ∈ P} A_q` is `F_{σδ}` (via a self-contained proof of Alexandrov's
     `G_δ` theorem in `ℝ` and the same tree-difference lemma);
   - for every `x ∈ X`, `{q ∈ ℚ | x ∈ closure (A_q)}` is either finite or converges along a branch
     to an irrational gap, hence has zero accumulation points in `ℚ` and at most one accumulation
     point in `ℝ` and in `OnePoint ℝ`;
   - `⋃_{q ∈ ℚ} A_q = S₃` is `G_{δσ}`-complete for continuous reductions from `ℕ → Bool`, and
     therefore is not `F_{σδ}` (by universal `G_{δσ}` Cantor diagonalization).
-/

namespace OMA.S_mo_380999

/-! ## Section 1: Basic closure properties of `G_δ`, `F_σ`, `G_{δσ}`, `F_{σδ}` -/

private lemma isGδSet_empty {X : Type*} [TopologicalSpace X] : IsGδSet (∅ : Set X) :=
  ⟨fun _ => ∅, fun _ => isOpen_empty, by ext x; simp⟩

private lemma isGδSet_univ {X : Type*} [TopologicalSpace X] : IsGδSet (Set.univ : Set X) :=
  ⟨fun _ => Set.univ, fun _ => isOpen_univ, by ext x; simp⟩

private lemma isGδSet_of_isOpen {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsOpen s) :
    IsGδSet s :=
  ⟨fun _ => s, fun _ => hs, by ext x; simp⟩

private lemma isGδSet_inter {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsGδSet s) (ht : IsGδSet t) : IsGδSet (s ∩ t) := by
  rcases hs with ⟨U, hUo, rfl⟩
  rcases ht with ⟨V, hVo, rfl⟩
  refine ⟨fun n => U n ∩ V n, fun n => (hUo n).inter (hVo n), ?_⟩
  ext x; simp only [Set.mem_inter_iff, Set.mem_iInter]
  exact ⟨fun ⟨h1, h2⟩ n => ⟨h1 n, h2 n⟩, fun h => ⟨fun n => (h n).1, fun n => (h n).2⟩⟩

private lemma isGδSet_union {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsGδSet s) (ht : IsGδSet t) : IsGδSet (s ∪ t) := by
  rcases hs with ⟨U, hUo, rfl⟩
  rcases ht with ⟨V, hVo, rfl⟩
  refine ⟨fun n => U (Nat.unpair n).1 ∪ V (Nat.unpair n).2,
    fun n => (hUo _).union (hVo _), ?_⟩
  ext x; simp only [Set.mem_union, Set.mem_iInter]
  constructor
  · rintro (h | h) n
    · exact Or.inl (h _)
    · exact Or.inr (h _)
  · intro h
    by_cases hu : ∀ i, x ∈ U i
    · exact Or.inl hu
    · right; intro j
      have : ∃ i, x ∉ U i := by
        by_contra h'
        exact hu (fun i => by by_contra hi; exact h' ⟨i, hi⟩)
      rcases this with ⟨i, hi⟩
      have hij := h (Nat.pair i j)
      rw [Nat.unpair_pair] at hij
      exact hij.resolve_left hi

private lemma isGδSet_iInter {X : Type*} [TopologicalSpace X] {G : ℕ → Set X}
    (hG : ∀ n, IsGδSet (G n)) : IsGδSet (⋂ n, G n) := by
  choose U hUo hUeq using hG
  refine ⟨fun k => U (Nat.unpair k).1 (Nat.unpair k).2, fun k => hUo _ _, ?_⟩
  ext x; simp only [Set.mem_iInter]
  constructor
  · intro h k
    have hx := h (Nat.unpair k).1
    rw [hUeq] at hx
    exact Set.mem_iInter.mp hx _
  · intro h i
    rw [hUeq]
    refine Set.mem_iInter.mpr fun j => ?_
    simpa [Nat.unpair_pair] using h (Nat.pair i j)

private lemma isGδSet_biUnion_fin {X : Type*} [TopologicalSpace X] (n : ℕ) (G : ℕ → Set X)
    (hG : ∀ i < n, IsGδSet (G i)) : IsGδSet (⋃ (i : ℕ) (_ : i < n), G i) := by
  induction n with
  | zero =>
    convert isGδSet_empty (X := X)
    ext x; simp
  | succ k ih =>
    have heq : (⋃ (i : ℕ) (_ : i < k + 1), G i) =
        (⋃ (i : ℕ) (_ : i < k), G i) ∪ G k := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union, exists_prop]
      constructor
      · rintro ⟨i, hi, hx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inl ⟨i, hlt, hx⟩
        · exact Or.inr hx
      · rintro (⟨i, hi, hx⟩ | hx)
        · exact ⟨i, Nat.lt_succ_of_lt hi, hx⟩
        · exact ⟨k, Nat.lt_succ_self k, hx⟩
    rw [heq]
    exact isGδSet_union (ih (fun i hi => hG i (Nat.lt_succ_of_lt hi))) (hG k (Nat.lt_succ_self k))

private lemma isFσSet_iff_compl_isGδSet {X : Type*} [TopologicalSpace X] {s : Set X} :
    IsFσSet s ↔ IsGδSet sᶜ := by
  constructor
  · rintro ⟨F, hFc, rfl⟩
    refine ⟨fun n => (F n)ᶜ, fun n => (hFc n).isOpen_compl, ?_⟩
    exact Set.compl_iUnion F
  · rintro ⟨U, hUo, hUeq⟩
    refine ⟨fun n => (U n)ᶜ, fun n => (hUo n).isClosed_compl, ?_⟩
    rw [← Set.compl_iInter, ← hUeq, compl_compl]

private lemma isGδSet_iff_compl_isFσSet {X : Type*} [TopologicalSpace X] {s : Set X} :
    IsGδSet s ↔ IsFσSet sᶜ := by
  rw [isFσSet_iff_compl_isGδSet, compl_compl]

private lemma isFσδSet_iff_compl_isGδσSet {X : Type*} [TopologicalSpace X] {s : Set X} :
    IsFσδSet s ↔ IsGδσSet sᶜ := by
  constructor
  · rintro ⟨H, hH, rfl⟩
    refine ⟨fun n => (H n)ᶜ, fun n => isFσSet_iff_compl_isGδSet.mp (hH n), ?_⟩
    exact Set.compl_iInter H
  · rintro ⟨G, hG, hGeq⟩
    refine ⟨fun n => (G n)ᶜ, fun n => isGδSet_iff_compl_isFσSet.mp (hG n), ?_⟩
    rw [← Set.compl_iUnion, ← hGeq, compl_compl]

private lemma isFσSet_empty {X : Type*} [TopologicalSpace X] : IsFσSet (∅ : Set X) :=
  isFσSet_iff_compl_isGδSet.mpr (by simpa using isGδSet_univ (X := X))

private lemma isFσSet_univ {X : Type*} [TopologicalSpace X] : IsFσSet (Set.univ : Set X) :=
  isFσSet_iff_compl_isGδSet.mpr (by simpa using isGδSet_empty (X := X))

private lemma isFσSet_of_isClosed {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsClosed s) :
    IsFσSet s :=
  ⟨fun _ => s, fun _ => hs, by ext x; simp⟩

private lemma isFσSet_union {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsFσSet s) (ht : IsFσSet t) : IsFσSet (s ∪ t) := by
  rw [isFσSet_iff_compl_isGδSet, Set.compl_union]
  exact isGδSet_inter (isFσSet_iff_compl_isGδSet.mp hs) (isFσSet_iff_compl_isGδSet.mp ht)

private lemma isFσSet_inter {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsFσSet s) (ht : IsFσSet t) : IsFσSet (s ∩ t) := by
  rw [isFσSet_iff_compl_isGδSet, Set.compl_inter]
  exact isGδSet_union (isFσSet_iff_compl_isGδSet.mp hs) (isFσSet_iff_compl_isGδSet.mp ht)

private lemma isFσSet_iUnion {X : Type*} [TopologicalSpace X] {F : ℕ → Set X}
    (hF : ∀ n, IsFσSet (F n)) : IsFσSet (⋃ n, F n) := by
  rw [isFσSet_iff_compl_isGδSet, Set.compl_iUnion]
  exact isGδSet_iInter fun n => isFσSet_iff_compl_isGδSet.mp (hF n)

private lemma isFσSet_biUnion_countable {X α : Type*} [TopologicalSpace X] [Countable α]
    {S : Set α} {F : α → Set X} (hF : ∀ a ∈ S, IsFσSet (F a)) :
    IsFσSet (⋃ a ∈ S, F a) := by
  classical
  rcases exists_surjective_nat (Option α) with ⟨e, he⟩
  have heq : (⋃ a ∈ S, F a) =
      ⋃ n : ℕ, match e n with | none => ∅ | some a => if a ∈ S then F a else ∅ := by
    ext x; simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨a, ha, hx⟩
      rcases he (some a) with ⟨n, hn⟩
      exact ⟨n, by simp [hn, ha, hx]⟩
    · rintro ⟨n, hx⟩
      cases h : e n with
      | none => simp [h] at hx
      | some a =>
        simp only [h] at hx
        by_cases ha : a ∈ S
        · exact ⟨a, ha, by simpa [ha] using hx⟩
        · simp [ha] at hx
  rw [heq]
  refine isFσSet_iUnion fun n => ?_
  cases h : e n with
  | none => exact isFσSet_empty
  | some a =>
    by_cases ha : a ∈ S
    · simpa [ha] using hF a ha
    · simpa [ha] using isFσSet_empty (X := X)

private lemma isFσSet_biInter_finset {X α : Type*} [TopologicalSpace X] (s : Finset α)
    (F : α → Set X) (hF : ∀ a ∈ s, IsFσSet (F a)) : IsFσSet (⋂ a ∈ s, F a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert isFσSet_univ (X := X)
    ext x; simp
  | insert a t ha ih =>
    have heq : (⋂ b ∈ insert a t, F b) = F a ∩ ⋂ b ∈ t, F b := by
      ext x; simp
    rw [heq]
    exact isFσSet_inter (hF a (Finset.mem_insert_self a t))
      (ih (fun b hb => hF b (Finset.mem_insert_of_mem hb)))

private lemma isGδσSet_of_isGδSet {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsGδSet s) :
    IsGδσSet s :=
  ⟨fun _ => s, fun _ => hs, by ext x; simp⟩

private lemma isGδσSet_empty {X : Type*} [TopologicalSpace X] : IsGδσSet (∅ : Set X) :=
  isGδσSet_of_isGδSet isGδSet_empty

private lemma isGδσSet_union {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsGδσSet s) (ht : IsGδσSet t) : IsGδσSet (s ∪ t) := by
  rcases hs with ⟨G, hG, rfl⟩
  rcases ht with ⟨H, hH, rfl⟩
  refine ⟨fun n => if n % 2 = 0 then G (n / 2) else H (n / 2), fun n => ?_, ?_⟩
  · by_cases h : n % 2 = 0
    · simpa [h] using hG (n / 2)
    · simpa [h] using hH (n / 2)
  · ext x; simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · exact ⟨2 * k, by simp [hk]⟩
      · refine ⟨2 * k + 1, ?_⟩
        have hmod : (2 * k + 1) % 2 = 1 := by omega
        have hdiv : (2 * k + 1) / 2 = k := by omega
        simp [hmod, hdiv, hk]
    · rintro ⟨n, hn⟩
      by_cases h : n % 2 = 0
      · exact Or.inl ⟨n / 2, by simpa [h] using hn⟩
      · exact Or.inr ⟨n / 2, by simpa [h] using hn⟩

private lemma isGδσSet_iUnion {X : Type*} [TopologicalSpace X] {S : ℕ → Set X}
    (hS : ∀ n, IsGδσSet (S n)) : IsGδσSet (⋃ n, S n) := by
  choose G hG hGeq using hS
  refine ⟨fun k => G (Nat.unpair k).1 (Nat.unpair k).2, fun k => hG _ _, ?_⟩
  ext x; simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hx⟩
    rw [hGeq] at hx
    rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩
    exact ⟨Nat.pair i j, by simpa [Nat.unpair_pair] using hj⟩
  · rintro ⟨k, hx⟩
    exact ⟨(Nat.unpair k).1, by rw [hGeq]; exact Set.mem_iUnion.mpr ⟨(Nat.unpair k).2, hx⟩⟩

private lemma isGδσSet_biUnion_countable {X α : Type*} [TopologicalSpace X] [Countable α]
    {S : Set α} {G : α → Set X} (hG : ∀ a ∈ S, IsGδSet (G a)) :
    IsGδσSet (⋃ a ∈ S, G a) := by
  classical
  rcases exists_surjective_nat (Option α) with ⟨e, he⟩
  refine ⟨fun n => match e n with | none => ∅ | some a => if a ∈ S then G a else ∅,
    fun n => ?_, ?_⟩
  · dsimp only
    cases h : e n with
    | none => exact isGδSet_empty
    | some a =>
      dsimp only
      by_cases ha : a ∈ S
      · rw [if_pos ha]; exact hG a ha
      · rw [if_neg ha]; exact isGδSet_empty
  · ext x; simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨a, ha, hx⟩
      rcases he (some a) with ⟨n, hn⟩
      exact ⟨n, by simp [hn, ha, hx]⟩
    · rintro ⟨n, hx⟩
      cases h : e n with
      | none => simp [h] at hx
      | some a =>
        simp only [h] at hx
        by_cases ha : a ∈ S
        · exact ⟨a, ha, by simpa [ha] using hx⟩
        · simp [ha] at hx

private lemma isFσδSet_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {s : Set Y} (hs : IsFσδSet s) : IsFσδSet (f ⁻¹' s) := by
  rcases hs with ⟨H, hH, rfl⟩
  refine ⟨fun i => f ⁻¹' H i, fun i => ?_, by ext x; simp⟩
  rcases hH i with ⟨F, hFc, hFeq⟩
  exact ⟨fun j => f ⁻¹' F j, fun j => (hFc j).preimage hf, by ext x; simp [hFeq]⟩

private lemma part1_upper_bound {X : Type*} [TopologicalSpace X] (A : ℚ → Set X)
    (hK : ∀ K : Set ℚ, IsCompact K → IsGδSet (⋃ q ∈ K, A q)) :
    IsGδσSet (⋃ q : ℚ, A q) := by
  let e : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  refine ⟨fun n => A (e n), fun n => ?_, ?_⟩
  · have h := hK {e n} isCompact_singleton
    simpa using h
  · ext x; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨q, hq⟩ => ⟨e.symm q, by simpa using hq⟩, fun ⟨n, hn⟩ => ⟨e n, hn⟩⟩

/-! ## Section 2: Partition of the canonical `Σ⁰₃`-complete set `S₃` in `ℕ → ℕ → Bool` -/

private abbrev XSpace : Type := ℕ → ℕ → Bool

private def rowCode (z : XSpace) (j m : ℕ) : Prop :=
  (∀ n, m ≤ n → z j n = false) ∧ (0 < m → z j (m - 1) = true)

private lemma rowCode_unique {z : XSpace} {j m₁ m₂ : ℕ}
    (h1 : rowCode z j m₁) (h2 : rowCode z j m₂) : m₁ = m₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have ht := h2.2 (by omega)
    have hf := h1.1 (m₂ - 1) (by omega)
    rw [ht] at hf; exact Bool.noConfusion hf
  · have ht := h1.2 (by omega)
    have hf := h2.1 (m₁ - 1) (by omega)
    rw [ht] at hf; exact Bool.noConfusion hf

private def cRow (j m : ℕ) : Set XSpace := {z | rowCode z j m}

private def infRow (j : ℕ) : Set XSpace := {z | ∀ N, ∃ n, N ≤ n ∧ z j n = true}

private lemma row_disjoint {z : XSpace} {j m : ℕ}
    (hi : z ∈ infRow j) (hc : rowCode z j m) : False := by
  rcases hi m with ⟨n, hmn, ht⟩
  have hf := hc.1 n hmn
  rw [ht] at hf; exact Bool.noConfusion hf

private lemma exists_rowCode_of_bounded {z : XSpace} {j N : ℕ}
    (hN : ∀ n, N ≤ n → z j n = false) : ∃ m, rowCode z j m := by
  induction N with
  | zero => exact ⟨0, hN, fun h => (Nat.not_lt_zero 0 h).elim⟩
  | succ k ih =>
    cases hk : z j k with
    | false =>
      refine ih fun n hkn => ?_
      rcases eq_or_lt_of_le hkn with rfl | hlt
      · exact hk
      · exact hN n hlt
    | true =>
      exact ⟨k + 1, hN, fun _ => hk⟩

private lemma row_dichotomy (z : XSpace) (j : ℕ) : z ∈ infRow j ∨ ∃ m, rowCode z j m := by
  by_cases hi : z ∈ infRow j
  · exact Or.inl hi
  · right
    have hex : ∃ N, ∀ n, N ≤ n → z j n = false := by
      by_contra hall
      apply hi; intro N
      by_contra hno
      apply hall; refine ⟨N, fun n hNn => ?_⟩
      cases hn : z j n with
      | false => rfl
      | true => exact (hno ⟨n, hNn, hn⟩).elim
    rcases hex with ⟨N, hN⟩
    exact exists_rowCode_of_bounded hN

private lemma isOpen_coord (j n : ℕ) (b : Bool) : IsOpen {z : XSpace | z j n = b} := by
  have hc : Continuous (fun z : XSpace => z j n) :=
    (continuous_apply n).comp (continuous_apply j)
  exact (isOpen_discrete {b}).preimage hc

private lemma isClosed_coord (j n : ℕ) (b : Bool) : IsClosed {z : XSpace | z j n = b} := by
  have hc : Continuous (fun z : XSpace => z j n) :=
    (continuous_apply n).comp (continuous_apply j)
  exact (isClosed_discrete {b}).preimage hc

private lemma isClosed_cRow (j m : ℕ) : IsClosed (cRow j m) := by
  have h1 : IsClosed (⋂ (n : ℕ), if m ≤ n then {z : XSpace | z j n = false} else Set.univ) :=
    isClosed_iInter fun n => by
      by_cases h : m ≤ n
      · rw [if_pos h]; exact isClosed_coord j n false
      · rw [if_neg h]; exact isClosed_univ
  have h2 : IsClosed (if 0 < m then {z : XSpace | z j (m - 1) = true} else Set.univ) := by
    by_cases h : 0 < m
    · rw [if_pos h]; exact isClosed_coord j (m - 1) true
    · rw [if_neg h]; exact isClosed_univ
  have heq : cRow j m =
      (⋂ n : ℕ, if m ≤ n then {z : XSpace | z j n = false} else Set.univ) ∩
      (if 0 < m then {z : XSpace | z j (m - 1) = true} else Set.univ) := by
    ext z; simp only [cRow, Set.mem_ofPred_eq, rowCode, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨ha, hb⟩
      refine ⟨fun n => ?_, ?_⟩
      · by_cases h : m ≤ n <;> simp [h, ha]
      · by_cases h : 0 < m <;> simp [h, hb]
    · rintro ⟨ha, hb⟩
      refine ⟨fun n hmn => ?_, fun hm => ?_⟩
      · have := ha n; simpa [hmn] using this
      · simpa [hm] using hb
  rw [heq]; exact h1.inter h2

private lemma isGδSet_cRow (j m : ℕ) : IsGδSet (cRow j m) := by
  have h1 : IsGδSet (⋂ n : ℕ, if m ≤ n then {z : XSpace | z j n = false} else Set.univ) :=
    ⟨fun n => if m ≤ n then {z : XSpace | z j n = false} else Set.univ, fun n => by
      dsimp only
      by_cases h : m ≤ n
      · rw [if_pos h]; exact isOpen_coord j n false
      · rw [if_neg h]; exact isOpen_univ, rfl⟩
  have h2 : IsGδSet (if 0 < m then {z : XSpace | z j (m - 1) = true} else Set.univ) :=
    isGδSet_of_isOpen (by
      by_cases h : 0 < m
      · rw [if_pos h]; exact isOpen_coord j (m - 1) true
      · rw [if_neg h]; exact isOpen_univ)
  have heq : cRow j m =
      (⋂ n : ℕ, if m ≤ n then {z : XSpace | z j n = false} else Set.univ) ∩
      (if 0 < m then {z : XSpace | z j (m - 1) = true} else Set.univ) := by
    ext z; simp only [cRow, Set.mem_ofPred_eq, rowCode, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨ha, hb⟩
      refine ⟨fun n => by by_cases h : m ≤ n <;> simp [h, ha],
        by by_cases h : 0 < m <;> simp [h, hb]⟩
    · rintro ⟨ha, hb⟩
      exact ⟨fun n hmn => by simpa [hmn] using ha n, fun hm => by simpa [hm] using hb⟩
  rw [heq]; exact isGδSet_inter h1 h2

private lemma isFσSet_cRow_compl (j m : ℕ) : IsFσSet (cRow j m)ᶜ :=
  isGδSet_iff_compl_isFσSet.mp (isGδSet_cRow j m)

private lemma isGδSet_infRow (j : ℕ) : IsGδSet (infRow j) := by
  refine ⟨fun N => ⋃ n : ℕ, if N ≤ n then {z : XSpace | z j n = true} else ∅,
    fun N => isOpen_iUnion fun n => by
      by_cases h : N ≤ n
      · rw [if_pos h]; exact isOpen_coord j n true
      · rw [if_neg h]; exact isOpen_empty, ?_⟩
  ext z; simp only [infRow, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
  constructor
  · intro h N; rcases h N with ⟨n, hNn, hn⟩; exact ⟨n, by simp [hNn, hn]⟩
  · intro h N; rcases h N with ⟨n, hn⟩
    by_cases hNn : N ≤ n
    · exact ⟨n, hNn, by simpa [hNn] using hn⟩
    · simp [hNn] at hn

private def FSet (σ : List ℕ) : Set XSpace :=
  {z | ∀ (j : ℕ) (hj : j < σ.length), rowCode z j (σ.get ⟨j, hj⟩)}

private def GSet (σ : List ℕ) : Set XSpace :=
  FSet σ ∩ infRow σ.length

private lemma GSet_subset_FSet (σ : List ℕ) : GSet σ ⊆ FSet σ := Set.inter_subset_left

private lemma isClosed_FSet (σ : List ℕ) : IsClosed (FSet σ) := by
  have heq : FSet σ = ⋂ j : Fin σ.length, cRow j.1 (σ.get j) := by
    ext z; simp only [FSet, cRow, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h j => h j.1 j.2, fun h j hj => h ⟨j, hj⟩⟩
  rw [heq]
  exact isClosed_iInter fun j => isClosed_cRow j.1 (σ.get j)

private lemma isGδSet_FSet (σ : List ℕ) : IsGδSet (FSet σ) := by
  have heq : FSet σ = ⋂ j : ℕ, if hj : j < σ.length then cRow j (σ.get ⟨j, hj⟩) else Set.univ := by
    ext z; simp only [FSet, cRow, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h j
      by_cases hj : j < σ.length
      · rw [dif_pos hj]; exact h j hj
      · rw [dif_neg hj]; trivial
    · intro h j hj; have := h j; rwa [dif_pos hj] at this
  rw [heq]
  exact isGδSet_iInter fun j => by
    by_cases hj : j < σ.length
    · simpa [hj] using isGδSet_cRow j (σ.get ⟨j, hj⟩)
    · simpa [hj] using isGδSet_univ (X := XSpace)

private lemma isGδSet_GSet (σ : List ℕ) : IsGδSet (GSet σ) :=
  isGδSet_inter (isGδSet_FSet σ) (isGδSet_infRow σ.length)

private lemma GSet_nonempty (σ : List ℕ) : (GSet σ).Nonempty := by
  let z : XSpace := fun j n =>
    if hj : j < σ.length then
      let m := σ.get ⟨j, hj⟩
      if 0 < m ∧ n = m - 1 then true else false
    else true
  refine ⟨z, ?_, ?_⟩
  · intro j hj
    refine ⟨fun n hmn => ?_, fun hm => ?_⟩
    · change (if hj' : j < σ.length then
        if 0 < σ.get ⟨j, hj'⟩ ∧ n = σ.get ⟨j, hj'⟩ - 1 then true else false else true) = false
      rw [dif_pos hj, if_neg]
      rintro ⟨hpos, heq⟩; omega
    · change (if hj' : j < σ.length then
        if 0 < σ.get ⟨j, hj'⟩ ∧ σ.get ⟨j, hj⟩ - 1 = σ.get ⟨j, hj'⟩ - 1 then true else false
        else true) = true
      rw [dif_pos hj, if_pos ⟨hm, rfl⟩]
  · intro N
    refine ⟨N, le_rfl, ?_⟩
    simp [z]

private lemma mem_FSet_snoc {σ : List ℕ} {m : ℕ} {z : XSpace} :
    z ∈ FSet (σ ++ [m]) ↔ z ∈ FSet σ ∧ rowCode z σ.length m := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, ?_⟩
    · have hj' : j < (σ ++ [m]).length := by simp; omega
      have := h j hj'
      rwa [show (σ ++ [m]).get ⟨j, hj'⟩ = σ.get ⟨j, hj⟩ from by simp [List.getElem_append_left hj]]
        at this
    · have hk' : σ.length < (σ ++ [m]).length := by simp
      have := h σ.length hk'
      rwa [show (σ ++ [m]).get ⟨σ.length, hk'⟩ = m from by simp] at this
  · rintro ⟨hσ, hm⟩ j hj
    have hlen : (σ ++ [m]).length = σ.length + 1 := by simp
    rcases Nat.lt_succ_iff_lt_or_eq.mp (hlen ▸ hj) with hlt | heq
    · have := hσ j hlt
      rwa [show (σ ++ [m]).get ⟨j, hj⟩ = σ.get ⟨j, hlt⟩ from by simp [List.getElem_append_left hlt]]
    · subst heq
      rwa [show (σ ++ [m]).get ⟨σ.length, hj⟩ = m from by simp]

private lemma FSet_snoc_subset {σ : List ℕ} {m : ℕ} : FSet (σ ++ [m]) ⊆ FSet σ :=
  fun _ h => (mem_FSet_snoc.mp h).1

private lemma FSet_prefix_subset {ρ τ : List ℕ} (h : ρ <+: τ) : FSet τ ⊆ FSet ρ := by
  rcases h with ⟨s, rfl⟩
  intro z hz j hj
  have hj' : j < (ρ ++ s).length := by simp; omega
  have := hz j hj'
  rwa [show (ρ ++ s).get ⟨j, hj'⟩ = ρ.get ⟨j, hj⟩ from by simp [List.getElem_append_left hj]]
    at this

private lemma FSet_partition (σ : List ℕ) (z : XSpace) :
    z ∈ FSet σ ↔ z ∈ GSet σ ∨ ∃ m, z ∈ FSet (σ ++ [m]) := by
  constructor
  · intro hz
    rcases row_dichotomy z σ.length with hi | ⟨m, hm⟩
    · exact Or.inl ⟨hz, hi⟩
    · exact Or.inr ⟨m, mem_FSet_snoc.mpr ⟨hz, hm⟩⟩
  · rintro (⟨hz, _⟩ | ⟨m, hm⟩)
    · exact hz
    · exact (mem_FSet_snoc.mp hm).1

private lemma GSet_disjoint_FSet_snoc {σ : List ℕ} {m : ℕ} :
    Disjoint (GSet σ) (FSet (σ ++ [m])) := by
  refine Set.disjoint_left.mpr fun z hg hf => ?_
  exact row_disjoint hg.2 (mem_FSet_snoc.mp hf).2

private lemma GSet_pairwise_disjoint : Pairwise (fun σ τ => Disjoint (GSet σ) (GSet τ)) := by
  intro σ τ hne
  refine Set.disjoint_left.mpr fun z hσ hτ => ?_
  rcases lt_trichotomy σ.length τ.length with hlt | heq | hgt
  · exact row_disjoint hσ.2 (hτ.1 σ.length hlt)
  · apply hne
    refine List.ext_get heq fun j h1 h2 => ?_
    exact rowCode_unique (hσ.1 j h1) (hτ.1 j h2)
  · exact row_disjoint hτ.2 (hσ.1 τ.length hgt)

private lemma prefix_of_mem_FSet_inter_GSet {ρ τ : List ℕ} {z : XSpace}
    (hρ : z ∈ FSet ρ) (hτ : z ∈ GSet τ) : ρ <+: τ := by
  have hle : ρ.length ≤ τ.length := by
    by_contra hgt
    have hlt : τ.length < ρ.length := by omega
    exact row_disjoint hτ.2 (hρ τ.length hlt)
  rw [List.prefix_iff_getElem?]
  intro j hj
  have hj' : j < τ.length := lt_of_lt_of_le hj hle
  rw [List.getElem?_eq_getElem hj']
  exact congrArg some (rowCode_unique (hτ.1 j hj') (hρ j hj))

private lemma closure_GSet (σ : List ℕ) : closure (GSet σ) = FSet σ := by
  apply Set.Subset.antisymm (closure_minimal (GSet_subset_FSet σ) (isClosed_FSet σ))
  intro z hz
  rw [mem_closure_iff]
  intro U hUo hzU
  rw [isOpen_pi_iff] at hUo
  rcases hUo z hzU with ⟨I, V, hV, hIU⟩
  let k := σ.length
  have hM : ∃ M : ℕ, ∀ w : ℕ → Bool, (∀ n < M, w n = z k n) → k ∈ I → w ∈ V k := by
    by_cases hk : k ∈ I
    · rcases hV k hk with ⟨hVko, hzk⟩
      rw [isOpen_pi_iff] at hVko
      rcases hVko (z k) hzk with ⟨J, W, hW, hJW⟩
      refine ⟨J.sup id + 1, fun w hw _ => hJW ?_⟩
      intro n hn
      have hlt : n < J.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
      rw [hw n hlt]
      exact (hW n hn).2
    · exact ⟨0, fun _ _ h => (hk h).elim⟩
  rcases hM with ⟨M, hMk⟩
  let z' : XSpace := fun j n => if j = k ∧ M ≤ n then true else z j n
  refine ⟨z', hIU ?_, ?_, ?_⟩
  · intro i hi
    by_cases hik : i = k
    · subst hik
      refine hMk (z' k) (fun n hn => ?_) hi
      have : ¬ M ≤ n := by omega
      simp [z', this]
    · have : z' i = z i := by funext n; simp [z', hik]
      rw [this]; exact (hV i hi).2
  · intro j hj
    have hjk : j ≠ k := by omega
    have : z' j = z j := by funext n; simp [z', hjk]
    have hc := hz j hj
    exact ⟨fun n hmn => by rw [this]; exact hc.1 n hmn,
      fun hm => by rw [this]; exact hc.2 hm⟩
  · intro N
    refine ⟨max N M, le_max_left _ _, ?_⟩
    simp only [z', k, le_max_right, and_true, ↓reduceIte]

private def S3 : Set XSpace := {z | ∃ j, z ∈ infRow j}

private def P3 : Set XSpace := S3ᶜ

private def pref (α : ℕ → ℕ) (k : ℕ) : List ℕ :=
  List.ofFn (fun j : Fin k => α j)

private lemma pref_length (α : ℕ → ℕ) (k : ℕ) : (pref α k).length = k := by
  simp [pref]

private lemma pref_succ (α : ℕ → ℕ) (k : ℕ) : pref α (k + 1) = pref α k ++ [α k] := by
  refine List.ext_get (by simp [pref]) fun j h1 h2 => ?_
  have hj : j < k + 1 := by simpa [pref] using h1
  simp only [pref, List.get_eq_getElem, List.getElem_ofFn]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · rw [List.getElem_append_left (by simp [hlt])]; simp
  · rw [List.getElem_append_right (by simp)]; simp

private lemma pref_prefix {α : ℕ → ℕ} {i j : ℕ} (h : i ≤ j) : pref α i <+: pref α j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact List.prefix_refl _
  | succ k ih =>
    rcases Nat.le_succ_iff.mp h with hle | rfl
    · exact (ih hle).trans (by rw [pref_succ]; exact List.prefix_append _ _)
    · exact List.prefix_refl _

private lemma iUnion_GSet_eq_S3 : (⋃ σ : List ℕ, GSet σ) = S3 := by
  ext z; constructor
  · rintro ⟨_, ⟨σ, rfl⟩, _, hi⟩
    exact ⟨σ.length, hi⟩
  · rintro ⟨j, hj⟩
    classical
    let k := Nat.find (⟨j, hj⟩ : ∃ i, z ∈ infRow i)
    have hk : z ∈ infRow k := Nat.find_spec (⟨j, hj⟩ : ∃ i, z ∈ infRow i)
    have hlt : ∀ i < k, ∃ m, rowCode z i m := fun i hi =>
      (row_dichotomy z i).resolve_left (Nat.find_min (⟨j, hj⟩ : ∃ i, z ∈ infRow i) hi)
    let σ : List ℕ := List.ofFn (fun i : Fin k =>
      Classical.choose (hlt i.1 i.2))
    refine Set.mem_iUnion.mpr ⟨σ, ?_, ?_⟩
    · intro i hi
      have hik : i < k := by simpa [σ] using hi
      simpa [σ] using Classical.choose_spec (hlt i hik)
    · simpa [σ] using hk

private lemma exists_rowCode_of_P3 {z : XSpace} (hz : z ∈ P3) (j : ℕ) :
    ∃ m, rowCode z j m :=
  (row_dichotomy z j).resolve_left fun hi => hz ⟨j, hi⟩

private noncomputable def branchOf (z : XSpace) (j : ℕ) : ℕ :=
  @dite ℕ (z ∈ P3) (Classical.propDecidable _)
    (fun hz => Classical.choose (exists_rowCode_of_P3 hz j)) (fun _ => 0)

private lemma branchOf_spec {z : XSpace} (hz : z ∈ P3) (j : ℕ) :
    rowCode z j (branchOf z j) := by
  unfold branchOf
  rw [dif_pos hz]
  exact Classical.choose_spec (exists_rowCode_of_P3 hz j)

private lemma mem_FSet_pref_of_P3 {z : XSpace} (hz : z ∈ P3) (k : ℕ) :
    z ∈ FSet (pref (branchOf z) k) := by
  intro j hj
  have hjk : j < k := by simpa [pref] using hj
  simpa [pref] using branchOf_spec hz j

private lemma eq_pref_of_mem_FSet_P3 {z : XSpace} (hz : z ∈ P3) {σ : List ℕ}
    (hσ : z ∈ FSet σ) : σ = pref (branchOf z) σ.length := by
  refine List.ext_get (by simp [pref]) fun j h1 h2 => ?_
  have hjk : j < σ.length := h1
  simpa [pref] using rowCode_unique (hσ j hjk) (branchOf_spec hz j)

private def ZTree (W : Set (List ℕ)) : Set XSpace :=
  {z ∈ P3 | ∀ k : ℕ, pref (branchOf z) k ∈ W}

private lemma isGδSet_tree_diff (W T : Set (List ℕ))
    (hW : ∀ σ m, σ ++ [m] ∈ W → σ ∈ W)
    (hTW : T ⊆ W)
    (hfin : ∀ σ ∈ T, Set.Finite {m : ℕ | σ ++ [m] ∈ W}) :
    IsGδSet ((⋃ σ ∈ W \ T, GSet σ) ∪ ZTree W) := by
  have hW_pref : ∀ {ρ τ : List ℕ}, ρ <+: τ → τ ∈ W → ρ ∈ W := by
    intro ρ τ hp hτ
    rcases hp with ⟨s, rfl⟩
    induction s using List.reverseRecOn with
    | nil => simpa using hτ
    | append_singleton t a ih =>
      rw [← List.append_assoc] at hτ
      exact ih (hW _ _ hτ)
  let U : Set XSpace := (⋃ σ ∈ W \ T, GSet σ) ∪ ZTree W
  rw [isGδSet_iff_compl_isFσSet]
  have hcompl : Uᶜ = (⋃ ρ ∈ Wᶜ, FSet ρ) ∪
      (⋃ σ ∈ T, FSet σ \ ⋃ m ∈ {m : ℕ | σ ++ [m] ∈ W}, FSet (σ ++ [m])) := by
    ext z; constructor
    · intro hz
      by_cases hp : z ∈ P3
      · left
        have hnot : ¬ ∀ k, pref (branchOf z) k ∈ W := fun hall => hz (Or.inr ⟨hp, hall⟩)
        have hex : ∃ k, pref (branchOf z) k ∉ W := by
          by_contra h'
          exact hnot fun k => by by_contra hk; exact h' ⟨k, hk⟩
        rcases hex with ⟨k, hk⟩
        exact Set.mem_biUnion hk (mem_FSet_pref_of_P3 hp k)
      · have hs : z ∈ S3 := by by_contra h'; exact hp h'
        rw [← iUnion_GSet_eq_S3] at hs
        rcases Set.mem_iUnion.mp hs with ⟨τ, hτ⟩
        by_cases hτW : τ ∈ W
        · right
          have hτT : τ ∈ T := by
            by_contra hnot
            exact hz (Or.inl (Set.mem_biUnion ⟨hτW, hnot⟩ hτ))
          refine Set.mem_biUnion hτT ⟨GSet_subset_FSet τ hτ, ?_⟩
          intro hmem
          rcases Set.mem_iUnion₂.mp hmem with ⟨m, _, hm⟩
          exact Set.disjoint_left.mp GSet_disjoint_FSet_snoc hτ hm
        · left
          exact Set.mem_biUnion hτW (GSet_subset_FSet τ hτ)
    · rintro (hleft | hright) hu
      · rcases Set.mem_iUnion₂.mp hleft with ⟨ρ, hρW, hzρ⟩
        rcases hu with hG | ⟨hp, hall⟩
        · rcases Set.mem_iUnion₂.mp hG with ⟨τ, ⟨hτW, _⟩, hzτ⟩
          exact hρW (hW_pref (prefix_of_mem_FSet_inter_GSet hzρ hzτ) hτW)
        · have heq := eq_pref_of_mem_FSet_P3 hp hzρ
          exact hρW (heq ▸ hall ρ.length)
      · rcases Set.mem_iUnion₂.mp hright with ⟨σ, hσT, hzσ, hno⟩
        rcases (FSet_partition σ z).mp hzσ with hzG | ⟨m, hzm⟩
        · rcases hu with hG | ⟨hp, _⟩
          · rcases Set.mem_iUnion₂.mp hG with ⟨τ, ⟨_, hτnT⟩, hzτ⟩
            by_cases hst : σ = τ
            · exact hτnT (hst ▸ hσT)
            · exact Set.disjoint_left.mp (GSet_pairwise_disjoint hst) hzG hzτ
          · exact hp (iUnion_GSet_eq_S3 ▸ Set.mem_iUnion.mpr ⟨σ, hzG⟩)
        · have hmnot : σ ++ [m] ∉ W := fun hmW => hno (Set.mem_biUnion hmW hzm)
          rcases hu with hG | ⟨hp, hall⟩
          · rcases Set.mem_iUnion₂.mp hG with ⟨τ, ⟨hτW, _⟩, hzτ⟩
            exact hmnot (hW_pref (prefix_of_mem_FSet_inter_GSet hzm hzτ) hτW)
          · have heq := eq_pref_of_mem_FSet_P3 hp hzm
            exact hmnot (heq ▸ hall (σ ++ [m]).length)
  rw [hcompl]
  refine isFσSet_union ?_ ?_
  · exact isFσSet_biUnion_countable fun ρ _ => isFσSet_of_isClosed (isClosed_FSet ρ)
  · refine isFσSet_biUnion_countable fun σ hσ => ?_
    have hsf := (hfin σ hσ).toFinset
    have heq : FSet σ \ (⋃ m ∈ {m : ℕ | σ ++ [m] ∈ W}, FSet (σ ++ [m])) =
        FSet σ ∩ ⋂ m ∈ (hfin σ hσ).toFinset, (cRow σ.length m)ᶜ := by
      ext z; simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop, Set.mem_inter_iff,
        Set.mem_iInter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_compl_iff, cRow]
      constructor
      · rintro ⟨hzσ, hno⟩
        exact ⟨hzσ, fun m hm hc => hno ⟨m, hm, mem_FSet_snoc.mpr ⟨hzσ, hc⟩⟩⟩
      · rintro ⟨hzσ, hall⟩
        exact ⟨hzσ, fun ⟨m, hm, hzm⟩ => hall m hm (mem_FSet_snoc.mp hzm).2⟩
    rw [heq]
    have := hTW hσ
    exact isFσSet_inter (isFσSet_of_isClosed (isClosed_FSet σ))
      (isFσSet_biInter_finset _ _ fun m _ => isFσSet_cRow_compl σ.length m)

/-! ## Section 3: Midpoint rational nested-interval tree avoiding `ℚ` on branches -/

private noncomputable def enumQ : ℕ → ℚ := (Denumerable.eqv ℚ).symm

private lemma enumQ_surj : Function.Surjective enumQ := (Denumerable.eqv ℚ).symm.surjective

private def candL (p : ℚ × ℚ) (t : ℕ) : ℚ × ℚ :=
  let mid := (p.1 + p.2) / 2
  let d := p.2 - p.1
  (mid - 2 * d / 4 ^ (t + 2), mid - d / 4 ^ (t + 2))

private def candR (p : ℚ × ℚ) (t : ℕ) : ℚ × ℚ :=
  let mid := (p.1 + p.2) / 2
  let d := p.2 - p.1
  (mid + d / 4 ^ (t + 2), mid + 2 * d / 4 ^ (t + 2))

private def inIccQ (p : ℚ × ℚ) (r : ℚ) : Prop := p.1 ≤ r ∧ r ≤ p.2

private noncomputable def skipIdx (f : ℕ → ℚ × ℚ) (r : ℚ) (k : ℕ) : ℕ :=
  @ite ℕ (∃ t ≤ k, inIccQ (f t) r) (Classical.propDecidable _) (k + 1) k

private noncomputable def stepAB (p : ℚ × ℚ) (r : ℚ) (m : ℕ) : ℚ × ℚ :=
  if m % 2 = 0 then candL p (skipIdx (candL p) r (m / 2))
  else candR p (skipIdx (candR p) r (m / 2))

private noncomputable def abRev : List ℕ → ℚ × ℚ
  | [] => (0, 1)
  | m :: τ => stepAB (abRev τ) (enumQ τ.length) m

private noncomputable def ab (σ : List ℕ) : ℚ × ℚ := abRev σ.reverse

private noncomputable def aQ (σ : List ℕ) : ℚ := (ab σ).1
private noncomputable def bQ (σ : List ℕ) : ℚ := (ab σ).2
private noncomputable def qQ (σ : List ℕ) : ℚ := (aQ σ + bQ σ) / 2

private def iR (σ : List ℕ) : Set ℝ := Set.Icc (aQ σ : ℝ) (bQ σ : ℝ)

private lemma ab_snoc (σ : List ℕ) (m : ℕ) :
    ab (σ ++ [m]) = stepAB (ab σ) (enumQ σ.length) m := by
  simp [ab, abRev]

private lemma skipIdx_ge (f : ℕ → ℚ × ℚ) (r : ℚ) (k : ℕ) : k ≤ skipIdx f r k := by
  unfold skipIdx; split_ifs <;> omega

private lemma skipIdx_strictMono (f : ℕ → ℚ × ℚ) (r : ℚ) : StrictMono (skipIdx f r) := by
  intro i j hij
  unfold skipIdx
  split_ifs with h1 h2 h2
  · omega
  · exfalso; rcases h1 with ⟨t, ht, htr⟩; exact h2 ⟨t, by omega, htr⟩
  · omega
  · omega

private lemma skipIdx_avoids {f : ℕ → ℚ × ℚ} {r : ℚ}
    (hdisj : ∀ t₁ t₂, t₁ ≠ t₂ → ¬ (inIccQ (f t₁) r ∧ inIccQ (f t₂) r)) (k : ℕ) :
    ¬ inIccQ (f (skipIdx f r k)) r := by
  unfold skipIdx
  split_ifs with h
  · rcases h with ⟨t, ht, htr⟩
    intro hk
    exact hdisj t (k + 1) (by omega) ⟨htr, hk⟩
  · intro hk
    exact h ⟨k, le_rfl, hk⟩

private lemma pow4_pos (n : ℕ) : (0 : ℚ) < 4 ^ n := by positivity

private lemma candL_props {p : ℚ × ℚ} (hp : p.1 < p.2) (t : ℕ) :
    p.1 < (candL p t).1 ∧ (candL p t).1 < (candL p t).2 ∧
    (candL p t).2 < (p.1 + p.2) / 2 := by
  have hd : 0 < p.2 - p.1 := by linarith
  have h4 : (16 : ℚ) ≤ 4 ^ (t + 2) := by
    have : (4 : ℚ) ^ 2 ≤ 4 ^ (t + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have h4p : (0 : ℚ) < 4 ^ (t + 2) := by positivity
  simp only [candL]
  refine ⟨?_, ?_, ?_⟩
  · have : 2 * (p.2 - p.1) / 4 ^ (t + 2) ≤ (p.2 - p.1) / 8 := by
      rw [div_le_div_iff₀ h4p (by norm_num : (0 : ℚ) < 8)]; nlinarith
    linarith
  · have : (p.2 - p.1) / 4 ^ (t + 2) < 2 * (p.2 - p.1) / 4 ^ (t + 2) := by
      rw [div_lt_div_iff₀ h4p h4p]; nlinarith
    linarith
  · have : 0 < (p.2 - p.1) / 4 ^ (t + 2) := div_pos hd h4p
    linarith

private lemma candL_step {p : ℚ × ℚ} (hp : p.1 < p.2) {t₁ t₂ : ℕ} (ht : t₁ < t₂) :
    (candL p t₁).2 < (candL p t₂).1 := by
  have hd : 0 < p.2 - p.1 := by linarith
  have h4 : 4 * (4 : ℚ) ^ (t₁ + 2) ≤ 4 ^ (t₂ + 2) := by
    calc 4 * (4 : ℚ) ^ (t₁ + 2) = 4 ^ (t₁ + 3) := by ring
      _ ≤ 4 ^ (t₂ + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : (0 : ℚ) < 4 ^ (t₁ + 2) := by positivity
  have h2 : (0 : ℚ) < 4 ^ (t₂ + 2) := by positivity
  simp only [candL]
  have : 2 * (p.2 - p.1) / 4 ^ (t₂ + 2) < (p.2 - p.1) / 4 ^ (t₁ + 2) := by
    rw [div_lt_div_iff₀ h2 h1]; nlinarith
  linarith

private lemma candR_props {p : ℚ × ℚ} (hp : p.1 < p.2) (t : ℕ) :
    (p.1 + p.2) / 2 < (candR p t).1 ∧ (candR p t).1 < (candR p t).2 ∧
    (candR p t).2 < p.2 := by
  have hd : 0 < p.2 - p.1 := by linarith
  have h4 : (16 : ℚ) ≤ 4 ^ (t + 2) := by
    have : (4 : ℚ) ^ 2 ≤ 4 ^ (t + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have h4p : (0 : ℚ) < 4 ^ (t + 2) := by positivity
  simp only [candR]
  refine ⟨?_, ?_, ?_⟩
  · have : 0 < (p.2 - p.1) / 4 ^ (t + 2) := div_pos hd h4p
    linarith
  · have : (p.2 - p.1) / 4 ^ (t + 2) < 2 * (p.2 - p.1) / 4 ^ (t + 2) := by
      rw [div_lt_div_iff₀ h4p h4p]; nlinarith
    linarith
  · have : 2 * (p.2 - p.1) / 4 ^ (t + 2) ≤ (p.2 - p.1) / 8 := by
      rw [div_le_div_iff₀ h4p (by norm_num : (0 : ℚ) < 8)]; nlinarith
    linarith

private lemma candR_step {p : ℚ × ℚ} (hp : p.1 < p.2) {t₁ t₂ : ℕ} (ht : t₁ < t₂) :
    (candR p t₂).2 < (candR p t₁).1 := by
  have hd : 0 < p.2 - p.1 := by linarith
  have h4 : 4 * (4 : ℚ) ^ (t₁ + 2) ≤ 4 ^ (t₂ + 2) := by
    calc 4 * (4 : ℚ) ^ (t₁ + 2) = 4 ^ (t₁ + 3) := by ring
      _ ≤ 4 ^ (t₂ + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : (0 : ℚ) < 4 ^ (t₁ + 2) := by positivity
  have h2 : (0 : ℚ) < 4 ^ (t₂ + 2) := by positivity
  simp only [candR]
  have : 2 * (p.2 - p.1) / 4 ^ (t₂ + 2) < (p.2 - p.1) / 4 ^ (t₁ + 2) := by
    rw [div_lt_div_iff₀ h2 h1]; nlinarith
  linarith

private lemma aQ_lt_bQ (σ : List ℕ) : aQ σ < bQ σ := by
  change (abRev σ.reverse).1 < (abRev σ.reverse).2
  induction σ.reverse with
  | nil => simp [abRev]
  | cons m τ ih =>
    simp only [abRev, stepAB]
    split_ifs
    · exact (candL_props ih _).2.1
    · exact (candR_props ih _).2.1

private lemma aQ_lt_qQ (σ : List ℕ) : aQ σ < qQ σ := by
  unfold qQ; linarith [aQ_lt_bQ σ]

private lemma qQ_lt_bQ (σ : List ℕ) : qQ σ < bQ σ := by
  unfold qQ; linarith [aQ_lt_bQ σ]

private lemma ab_snoc_left {σ : List ℕ} {m : ℕ} (hm : m % 2 = 0) :
    aQ σ < aQ (σ ++ [m]) ∧ bQ (σ ++ [m]) < qQ σ := by
  have h := candL_props (aQ_lt_bQ σ) (skipIdx (candL (ab σ)) (enumQ σ.length) (m / 2))
  change (ab σ).1 < (ab (σ ++ [m])).1 ∧ (ab (σ ++ [m])).2 < ((ab σ).1 + (ab σ).2) / 2
  rw [ab_snoc]; simp only [stepAB, if_pos hm]
  exact ⟨h.1, h.2.2⟩

private lemma ab_snoc_right {σ : List ℕ} {m : ℕ} (hm : m % 2 ≠ 0) :
    qQ σ < aQ (σ ++ [m]) ∧ bQ (σ ++ [m]) < bQ σ := by
  have h := candR_props (aQ_lt_bQ σ) (skipIdx (candR (ab σ)) (enumQ σ.length) (m / 2))
  change ((ab σ).1 + (ab σ).2) / 2 < (ab (σ ++ [m])).1 ∧ (ab (σ ++ [m])).2 < (ab σ).2
  rw [ab_snoc]; simp only [stepAB, if_neg hm]
  exact ⟨h.1, h.2.2⟩

private lemma ab_snoc_strict_sub (σ : List ℕ) (m : ℕ) :
    aQ σ < aQ (σ ++ [m]) ∧ bQ (σ ++ [m]) < bQ σ := by
  by_cases hm : m % 2 = 0
  · exact ⟨(ab_snoc_left hm).1, (ab_snoc_left hm).2.trans (qQ_lt_bQ σ)⟩
  · exact ⟨(aQ_lt_qQ σ).trans (ab_snoc_right hm).1, (ab_snoc_right hm).2⟩

private lemma ab_prefix_sub {ρ τ : List ℕ} (h : ρ <+: τ) :
    aQ ρ ≤ aQ τ ∧ bQ τ ≤ bQ ρ := by
  rcases h with ⟨s, rfl⟩
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton t m ih =>
    rw [← List.append_assoc]
    have hstep := ab_snoc_strict_sub (ρ ++ t) m
    exact ⟨ih.1.trans hstep.1.le, hstep.2.le.trans ih.2⟩

private lemma iR_prefix_sub {ρ τ : List ℕ} (h : ρ <+: τ) : iR τ ⊆ iR ρ := by
  intro x hx
  have hab := ab_prefix_sub h
  have h1 : (aQ ρ : ℝ) ≤ (aQ τ : ℝ) := by exact_mod_cast hab.1
  have h2 : (bQ τ : ℝ) ≤ (bQ ρ : ℝ) := by exact_mod_cast hab.2
  exact ⟨h1.trans hx.1, hx.2.trans h2⟩

private lemma ab_snoc_disjoint {σ : List ℕ} {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    bQ (σ ++ [m₁]) < aQ (σ ++ [m₂]) ∨ bQ (σ ++ [m₂]) < aQ (σ ++ [m₁]) := by
  by_cases h1 : m₁ % 2 = 0 <;> by_cases h2 : m₂ % 2 = 0
  · have hd : m₁ / 2 ≠ m₂ / 2 := by omega
    rcases lt_or_gt_of_ne hd with hlt | hgt
    · left
      unfold aQ bQ; rw [ab_snoc, ab_snoc]; simp only [stepAB, if_pos h1, if_pos h2]
      exact candL_step (aQ_lt_bQ σ) (skipIdx_strictMono _ _ hlt)
    · right
      unfold aQ bQ; rw [ab_snoc, ab_snoc]; simp only [stepAB, if_pos h1, if_pos h2]
      exact candL_step (aQ_lt_bQ σ) (skipIdx_strictMono _ _ hgt)
  · left; exact (ab_snoc_left h1).2.trans (ab_snoc_right h2).1
  · right; exact (ab_snoc_left h2).2.trans (ab_snoc_right h1).1
  · have hd : m₁ / 2 ≠ m₂ / 2 := by omega
    rcases lt_or_gt_of_ne hd with hlt | hgt
    · right
      unfold aQ bQ; rw [ab_snoc, ab_snoc]; simp only [stepAB, if_neg h1, if_neg h2]
      exact candR_step (aQ_lt_bQ σ) (skipIdx_strictMono _ _ hlt)
    · left
      unfold aQ bQ; rw [ab_snoc, ab_snoc]; simp only [stepAB, if_neg h1, if_neg h2]
      exact candR_step (aQ_lt_bQ σ) (skipIdx_strictMono _ _ hgt)

private lemma ab_snoc_avoids (σ : List ℕ) (m : ℕ) :
    ¬ inIccQ (ab (σ ++ [m])) (enumQ σ.length) := by
  rw [ab_snoc]; unfold stepAB
  split_ifs with hm
  · refine skipIdx_avoids (fun t₁ t₂ hne ⟨h1, h2⟩ => ?_) (m / 2)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [candL_step (aQ_lt_bQ σ) hlt, h1.2, h2.1]
    · linarith [candL_step (aQ_lt_bQ σ) hgt, h2.2, h1.1]
  · refine skipIdx_avoids (fun t₁ t₂ hne ⟨h1, h2⟩ => ?_) (m / 2)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [candR_step (aQ_lt_bQ σ) hlt, h2.2, h1.1]
    · linarith [candR_step (aQ_lt_bQ σ) hgt, h1.2, h2.1]

private lemma ab_diam_le (σ : List ℕ) : bQ σ - aQ σ ≤ 1 / 2 ^ σ.length := by
  have hstep : ∀ (τ : List ℕ) (m : ℕ), bQ (τ ++ [m]) - aQ (τ ++ [m]) ≤ (bQ τ - aQ τ) / 2 := by
    intro τ m
    have hd : 0 < bQ τ - aQ τ := by linarith [aQ_lt_bQ τ]
    unfold aQ bQ; rw [ab_snoc]; unfold stepAB
    split_ifs with hm
    · set t := skipIdx (candL (ab τ)) (enumQ τ.length) (m / 2)
      have h4 : (16 : ℚ) ≤ 4 ^ (t + 2) := by
        have : (4 : ℚ) ^ 2 ≤ 4 ^ (t + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have h4p : (0 : ℚ) < 4 ^ (t + 2) := by positivity
      simp only [candL]
      have : (bQ τ - aQ τ) / 4 ^ (t + 2) ≤ (bQ τ - aQ τ) / 2 := by
        rw [div_le_div_iff₀ h4p (by norm_num : (0 : ℚ) < 2)]
        nlinarith
      change ((ab τ).1 + (ab τ).2) / 2 - ((ab τ).2 - (ab τ).1) / 4 ^ (t + 2) -
        (((ab τ).1 + (ab τ).2) / 2 - 2 * ((ab τ).2 - (ab τ).1) / 4 ^ (t + 2)) ≤
        ((ab τ).2 - (ab τ).1) / 2
      have heq : ((ab τ).1 + (ab τ).2) / 2 - ((ab τ).2 - (ab τ).1) / 4 ^ (t + 2) -
        (((ab τ).1 + (ab τ).2) / 2 - 2 * ((ab τ).2 - (ab τ).1) / 4 ^ (t + 2)) =
        ((ab τ).2 - (ab τ).1) / 4 ^ (t + 2) := by ring
      rw [heq]; exact this
    · set t := skipIdx (candR (ab τ)) (enumQ τ.length) (m / 2)
      have h4 : (16 : ℚ) ≤ 4 ^ (t + 2) := by
        have : (4 : ℚ) ^ 2 ≤ 4 ^ (t + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have h4p : (0 : ℚ) < 4 ^ (t + 2) := by positivity
      change ((ab τ).1 + (ab τ).2) / 2 + 2 * ((ab τ).2 - (ab τ).1) / 4 ^ (t + 2) -
        (((ab τ).1 + (ab τ).2) / 2 + ((ab τ).2 - (ab τ).1) / 4 ^ (t + 2)) ≤
        ((ab τ).2 - (ab τ).1) / 2
      have heq : ((ab τ).1 + (ab τ).2) / 2 + 2 * ((ab τ).2 - (ab τ).1) / 4 ^ (t + 2) -
        (((ab τ).1 + (ab τ).2) / 2 + ((ab τ).2 - (ab τ).1) / 4 ^ (t + 2)) =
        ((ab τ).2 - (ab τ).1) / 4 ^ (t + 2) := by ring
      rw [heq, div_le_div_iff₀ h4p (by norm_num : (0 : ℚ) < 2)]
      have hd' : 0 < (ab τ).2 - (ab τ).1 := hd
      nlinarith
  induction σ using List.reverseRecOn with
  | nil => simp [aQ, bQ, ab, abRev]
  | append_singleton τ m ih =>
    have h1 := hstep τ m
    rw [List.length_append, List.length_singleton]
    calc bQ (τ ++ [m]) - aQ (τ ++ [m]) ≤ (bQ τ - aQ τ) / 2 := h1
      _ ≤ (1 / 2 ^ τ.length) / 2 := by linarith
      _ = 1 / 2 ^ (τ.length + 1) := by rw [pow_succ]; ring

private lemma ab_diam_le_real (σ : List ℕ) :
    (bQ σ : ℝ) - (aQ σ : ℝ) ≤ 1 / (2 : ℝ) ^ σ.length := by
  have hq : ((bQ σ - aQ σ : ℚ) : ℝ) ≤ ((1 / 2 ^ σ.length : ℚ) : ℝ) := by
    exact_mod_cast ab_diam_le σ
  push_cast at hq
  exact hq

private lemma ab_snoc_dist_qQ (σ : List ℕ) (m : ℕ) {x : ℝ} (hx : x ∈ iR (σ ++ [m])) :
    |x - (qQ σ : ℝ)| ≤ 1 / (2 : ℝ) ^ (m / 2 + 1) := by
  have hd : bQ σ - aQ σ ≤ 1 := by
    have := ab_diam_le σ
    have h1 : (1 : ℚ) / 2 ^ σ.length ≤ 1 := by
      apply div_le_one_of_le₀ _ (by positivity)
      exact one_le_pow₀ (by norm_num)
    linarith
  have hd0 : 0 < bQ σ - aQ σ := by linarith [aQ_lt_bQ σ]
  have hbd : ∀ t : ℕ, m / 2 ≤ t →
      2 * (bQ σ - aQ σ) / 4 ^ (t + 2) ≤ (1 : ℚ) / 2 ^ (m / 2 + 1) := by
    intro t hmt
    have h4 : (4 : ℚ) ^ (t + 2) ≥ 2 ^ (m / 2 + 2) := by
      have : (2 : ℚ) ^ (t + 2) ≤ 4 ^ (t + 2) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have : (2 : ℚ) ^ (m / 2 + 2) ≤ 2 ^ (t + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hp1 : (0 : ℚ) < 4 ^ (t + 2) := by positivity
    have hp2 : (0 : ℚ) < 2 ^ (m / 2 + 1) := by positivity
    rw [div_le_div_iff₀ hp1 hp2]
    have hpow : 2 * (2 : ℚ) ^ (m / 2 + 1) = 2 ^ (m / 2 + 2) := by rw [pow_succ]; ring
    nlinarith
  have hq : |x - (qQ σ : ℝ)| ≤ ((1 : ℚ) / 2 ^ (m / 2 + 1) : ℚ) := by
    rw [abs_le]
    by_cases hm : m % 2 = 0
    · set t := skipIdx (candL (ab σ)) (enumQ σ.length) (m / 2)
      have ht : m / 2 ≤ t := skipIdx_ge _ _ _
      have hleft : qQ σ - 2 * (bQ σ - aQ σ) / 4 ^ (t + 2) = aQ (σ ++ [m]) := by
        change ((ab σ).1 + (ab σ).2) / 2 - 2 * ((ab σ).2 - (ab σ).1) / 4 ^ (t + 2) =
          (ab (σ ++ [m])).1
        rw [ab_snoc]; simp [stepAB, hm, candL, t]
      have hright : bQ (σ ++ [m]) < qQ σ := (ab_snoc_left hm).2
      have h1 : (qQ σ : ℝ) - x ≤ ((1 : ℚ) / 2 ^ (m / 2 + 1) : ℚ) := by
        have hlo : (aQ (σ ++ [m]) : ℝ) ≤ x := hx.1
        have hb : (2 * (bQ σ - aQ σ) / 4 ^ (t + 2) : ℝ) ≤ ((1 : ℚ) / 2 ^ (m / 2 + 1) : ℚ) := by
          exact_mod_cast hbd t ht
        have hl : (qQ σ : ℝ) - (2 * (bQ σ - aQ σ) / 4 ^ (t + 2) : ℝ) = (aQ (σ ++ [m]) : ℝ) := by
          exact_mod_cast hleft
        linarith
      have h2 : x - (qQ σ : ℝ) ≤ ((1 : ℚ) / 2 ^ (m / 2 + 1) : ℚ) := by
        have hhi : x ≤ (bQ (σ ++ [m]) : ℝ) := hx.2
        have hr : (bQ (σ ++ [m]) : ℝ) < (qQ σ : ℝ) := by exact_mod_cast hright
        have hp : (0 : ℝ) ≤ ((1 : ℚ) / 2 ^ (m / 2 + 1) : ℚ) := by positivity
        linarith
      exact ⟨by linarith, h2⟩
    · set t := skipIdx (candR (ab σ)) (enumQ σ.length) (m / 2)
      have ht : m / 2 ≤ t := skipIdx_ge _ _ _
      have hright : qQ σ + 2 * (bQ σ - aQ σ) / 4 ^ (t + 2) = bQ (σ ++ [m]) := by
        change ((ab σ).1 + (ab σ).2) / 2 + 2 * ((ab σ).2 - (ab σ).1) / 4 ^ (t + 2) =
          (ab (σ ++ [m])).2
        rw [ab_snoc]; simp [stepAB, hm, candR, t]
      have hleft : qQ σ < aQ (σ ++ [m]) := (ab_snoc_right hm).1
      have h1 : x - (qQ σ : ℝ) ≤ ((1 : ℚ) / 2 ^ (m / 2 + 1) : ℚ) := by
        have hhi : x ≤ (bQ (σ ++ [m]) : ℝ) := hx.2
        have hb : (2 * (bQ σ - aQ σ) / 4 ^ (t + 2) : ℝ) ≤ ((1 : ℚ) / 2 ^ (m / 2 + 1) : ℚ) := by
          exact_mod_cast hbd t ht
        have hr : (qQ σ : ℝ) + (2 * (bQ σ - aQ σ) / 4 ^ (t + 2) : ℝ) = (bQ (σ ++ [m]) : ℝ) := by
          exact_mod_cast hright
        linarith
      have h2 : (qQ σ : ℝ) - x ≤ ((1 : ℚ) / 2 ^ (m / 2 + 1) : ℚ) := by
        have hlo : (aQ (σ ++ [m]) : ℝ) ≤ x := hx.1
        have hl : (qQ σ : ℝ) < (aQ (σ ++ [m]) : ℝ) := by exact_mod_cast hleft
        have hp : (0 : ℝ) ≤ ((1 : ℚ) / 2 ^ (m / 2 + 1) : ℚ) := by positivity
        linarith
      exact ⟨by linarith, h1⟩
  simpa using hq

private lemma list_split_ne {σ τ : List ℕ} (hne : σ ≠ τ) :
    (∃ m, σ ++ [m] <+: τ) ∨ (∃ m, τ ++ [m] <+: σ) ∨
    (∃ ρ m₁ m₂, m₁ ≠ m₂ ∧ ρ ++ [m₁] <+: σ ∧ ρ ++ [m₂] <+: τ) := by
  induction σ generalizing τ with
  | nil =>
    cases τ with
    | nil => exact (hne rfl).elim
    | cons m s => exact Or.inl ⟨m, ⟨s, rfl⟩⟩
  | cons a s ih =>
    cases τ with
    | nil => exact Or.inr (Or.inl ⟨a, ⟨s, rfl⟩⟩)
    | cons b t =>
      by_cases hab : a = b
      · subst hab
        rcases ih (fun h => hne (by rw [h])) with
          ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨ρ, m₁, m₂, h12, h1, h2⟩
        · exact Or.inl ⟨m, by
            rcases hm with ⟨u, hu⟩; exact ⟨u, by simpa using congrArg (a :: ·) hu⟩⟩
        · exact Or.inr (Or.inl ⟨m, by
            rcases hm with ⟨u, hu⟩; exact ⟨u, by simpa using congrArg (a :: ·) hu⟩⟩)
        · exact Or.inr (Or.inr ⟨a :: ρ, m₁, m₂, h12,
            by rcases h1 with ⟨u, hu⟩; exact ⟨u, by simpa using congrArg (a :: ·) hu⟩,
            by rcases h2 with ⟨u, hu⟩; exact ⟨u, by simpa using congrArg (a :: ·) hu⟩⟩)
      · exact Or.inr (Or.inr ⟨[], a, b, hab, ⟨s, rfl⟩, ⟨t, rfl⟩⟩)

private lemma qQ_injective : Function.Injective qQ := by
  intro σ τ heq
  by_contra hne
  rcases list_split_ne hne with ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨ρ, m₁, m₂, h12, h1, h2⟩
  · have hsub := ab_prefix_sub hm
    by_cases hpar : m % 2 = 0
    · linarith [(ab_snoc_left (σ := σ) hpar).2, hsub.2, qQ_lt_bQ τ]
    · linarith [(ab_snoc_right (σ := σ) hpar).1, hsub.1, aQ_lt_qQ τ]
  · have hsub := ab_prefix_sub hm
    by_cases hpar : m % 2 = 0
    · linarith [(ab_snoc_left (σ := τ) hpar).2, hsub.2, qQ_lt_bQ σ]
    · linarith [(ab_snoc_right (σ := τ) hpar).1, hsub.1, aQ_lt_qQ σ]
  · have hs1 := ab_prefix_sub h1
    have hs2 := ab_prefix_sub h2
    rcases ab_snoc_disjoint (σ := ρ) h12 with hlt | hgt
    · linarith [qQ_lt_bQ σ, hs1.2, hlt, hs2.1, aQ_lt_qQ τ]
    · linarith [qQ_lt_bQ τ, hs2.2, hgt, hs1.1, aQ_lt_qQ σ]

private noncomputable def rBranch (α : ℕ → ℕ) : ℝ :=
  ⨅ k : ℕ, (bQ (pref α k) : ℝ)

private lemma rBranch_mem_iR (α : ℕ → ℕ) (k : ℕ) : rBranch α ∈ iR (pref α k) := by
  have hb_bdd : BddBelow (Set.range fun j : ℕ => (bQ (pref α j) : ℝ)) := by
    refine ⟨(aQ [] : ℝ), ?_⟩
    rintro _ ⟨j, rfl⟩
    change (aQ [] : ℝ) ≤ (bQ (pref α j) : ℝ)
    exact_mod_cast (ab_prefix_sub (List.nil_prefix : [] <+: pref α j)).1.trans
      (aQ_lt_bQ (pref α j)).le
  constructor
  · apply le_ciInf; intro j
    rcases le_total k j with hkj | hjk
    · have h1 := (ab_prefix_sub (pref_prefix (α := α) hkj)).1
      exact_mod_cast h1.trans (aQ_lt_bQ (pref α j)).le
    · have h2 := (ab_prefix_sub (pref_prefix (α := α) hjk)).2
      exact_mod_cast (aQ_lt_bQ (pref α k)).le.trans h2
  · exact ciInf_le hb_bdd k

private lemma rBranch_irrational (α : ℕ → ℕ) (r : ℚ) : rBranch α ≠ (r : ℝ) := by
  intro heq
  rcases enumQ_surj r with ⟨k, rfl⟩
  have hmem := rBranch_mem_iR α (k + 1)
  rw [heq, pref_succ] at hmem
  have hq : inIccQ (ab (pref α k ++ [α k])) (enumQ (pref α k).length) := by
    rw [pref_length]
    exact ⟨by exact_mod_cast hmem.1, by exact_mod_cast hmem.2⟩
  exact ab_snoc_avoids (pref α k) (α k) hq

private lemma exists_inv_two_pow_lt {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, 1 / (2 : ℝ) ^ N < ε := by
  rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  have h2 : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
  have hp : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  rw [div_lt_iff₀ hp]
  have h1 : 1 < ε * (N : ℝ) := by rwa [div_lt_iff₀ hε, mul_comm] at hN
  nlinarith

private abbrev Q0 : Type := Set.range qQ

private lemma q0_noMin : NoMinOrder Q0 :=
  ⟨fun ⟨x, σ, hσ⟩ => ⟨⟨qQ (σ ++ [0]), σ ++ [0], rfl⟩, by
    change qQ (σ ++ [0]) < x; rw [← hσ]
    exact (qQ_lt_bQ _).trans (ab_snoc_left (by omega : 0 % 2 = 0)).2⟩⟩

private lemma q0_noMax : NoMaxOrder Q0 :=
  ⟨fun ⟨x, σ, hσ⟩ => ⟨⟨qQ (σ ++ [1]), σ ++ [1], rfl⟩, by
    change x < qQ (σ ++ [1]); rw [← hσ]
    exact (ab_snoc_right (by omega : 1 % 2 ≠ 0)).1.trans (aQ_lt_qQ _)⟩⟩

private lemma q0_dense : DenselyOrdered Q0 := by
  refine ⟨fun ⟨x, σ, hσ⟩ ⟨y, τ, hτ⟩ hxy => ?_⟩
  subst hσ; subst hτ
  have hlt : qQ σ < qQ τ := hxy
  have hne : σ ≠ τ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  rcases list_split_ne hne with ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨ρ, m₁, m₂, h12, h1, h2⟩
  · have hpar : m % 2 ≠ 0 := by
      intro hev
      have := (ab_prefix_sub hm).2
      linarith [(ab_snoc_left (σ := σ) hev).2, qQ_lt_bQ τ]
    have hpar' : (m + 2) % 2 ≠ 0 := by omega
    have hlt_step : bQ (σ ++ [m + 2]) < aQ (σ ++ [m]) := by
      unfold aQ bQ; rw [ab_snoc, ab_snoc]; simp only [stepAB, if_neg hpar, if_neg hpar']
      exact candR_step (aQ_lt_bQ σ) (skipIdx_strictMono _ _ (by omega))
    refine ⟨⟨qQ (σ ++ [m + 2]), σ ++ [m + 2], rfl⟩, ?_, ?_⟩
    · exact (ab_snoc_right (σ := σ) hpar').1.trans (aQ_lt_qQ _)
    · change qQ (σ ++ [m + 2]) < qQ τ
      linarith [qQ_lt_bQ (σ ++ [m + 2]), hlt_step, (ab_prefix_sub hm).1, aQ_lt_qQ τ]
  · have hpar : m % 2 = 0 := by
      by_contra hodd
      have := (ab_prefix_sub hm).1
      linarith [(ab_snoc_right (σ := τ) hodd).1, aQ_lt_qQ σ]
    have hpar' : (m + 2) % 2 = 0 := by omega
    have hlt_step : bQ (τ ++ [m]) < aQ (τ ++ [m + 2]) := by
      unfold aQ bQ; rw [ab_snoc, ab_snoc]; simp only [stepAB, if_pos hpar, if_pos hpar']
      exact candL_step (aQ_lt_bQ τ) (skipIdx_strictMono _ _ (by omega))
    refine ⟨⟨qQ (τ ++ [m + 2]), τ ++ [m + 2], rfl⟩, ?_, ?_⟩
    · change qQ σ < qQ (τ ++ [m + 2])
      linarith [qQ_lt_bQ σ, (ab_prefix_sub hm).2, hlt_step, aQ_lt_qQ (τ ++ [m + 2])]
    · exact (qQ_lt_bQ _).trans (ab_snoc_left (σ := τ) hpar').2
  · have hs1 := ab_prefix_sub h1
    have hs2 := ab_prefix_sub h2
    rcases ab_snoc_disjoint (σ := ρ) h12 with hord | hrev
    · refine ⟨⟨qQ (σ ++ [1]), σ ++ [1], rfl⟩, ?_, ?_⟩
      · exact (ab_snoc_right (σ := σ) (by omega : 1 % 2 ≠ 0)).1.trans (aQ_lt_qQ _)
      · change qQ (σ ++ [1]) < qQ τ
        linarith [qQ_lt_bQ (σ ++ [1]), (ab_snoc_right (σ := σ) (by omega : 1 % 2 ≠ 0)).2,
          hs1.2, hord, hs2.1, aQ_lt_qQ τ]
    · exfalso; linarith [qQ_lt_bQ τ, hs2.2, hrev, hs1.1, aQ_lt_qQ σ]

private noncomputable def phiOrd : ℚ ≃o Q0 :=
  Classical.choice (@Order.iso_of_countable_dense ℚ Q0 _ _ _ _ _ _ _ _
    q0_dense q0_noMin q0_noMax ⟨⟨qQ [], [], rfl⟩⟩)

private lemma phiOrd_continuous : Continuous (fun u : ℚ => ((phiOrd u).1 : ℝ)) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  rcases (phiOrd u).2 with ⟨σ, hσ⟩
  rcases exists_inv_two_pow_lt hε with ⟨N, hN⟩
  let xl : Q0 := ⟨qQ (σ ++ [2 * N]), σ ++ [2 * N], rfl⟩
  let xr : Q0 := ⟨qQ (σ ++ [2 * N + 1]), σ ++ [2 * N + 1], rfl⟩
  have hxl : xl < phiOrd u := by
    change qQ (σ ++ [2 * N]) < (phiOrd u).1; rw [← hσ]
    exact (qQ_lt_bQ _).trans (ab_snoc_left (by omega)).2
  have hxr : phiOrd u < xr := by
    change (phiOrd u).1 < qQ (σ ++ [2 * N + 1]); rw [← hσ]
    exact (ab_snoc_right (by omega)).1.trans (aQ_lt_qQ _)
  let ul := phiOrd.symm xl
  let ur := phiOrd.symm xr
  have hul : ul < u := by
    have := phiOrd.symm.strictMono hxl; simpa [ul] using this
  have hur : u < ur := by
    have := phiOrd.symm.strictMono hxr; simpa [ur] using this
  let δ : ℝ := min ((u : ℝ) - (ul : ℝ)) ((ur : ℝ) - (u : ℝ))
  have hulR : (ul : ℝ) < (u : ℝ) := by exact_mod_cast hul
  have hurR : (u : ℝ) < (ur : ℝ) := by exact_mod_cast hur
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  refine ⟨δ, hδ, fun v hv => ?_⟩
  rw [Rat.dist_eq, abs_lt] at hv
  have hv_lo : ul < v := by
    have h1 : ((ul : ℝ)) < (v : ℝ) := by linarith [hv.1, min_le_left ((u : ℝ) - ul) ((ur : ℝ) - u)]
    exact_mod_cast h1
  have hv_hi : v < ur := by
    have h2 : (v : ℝ) < (ur : ℝ) := by linarith [hv.2, min_le_right ((u : ℝ) - ul) ((ur : ℝ) - u)]
    exact_mod_cast h2
  have hlo : xl.1 < (phiOrd v).1 := by
    have := phiOrd.strictMono hv_lo; simpa [ul] using this
  have hhi : (phiOrd v).1 < xr.1 := by
    have := phiOrd.strictMono hv_hi; simpa [ur] using this
  have hdl : |(qQ (σ ++ [2 * N]) : ℝ) - (qQ σ : ℝ)| ≤ 1 / (2 : ℝ) ^ (N + 1) := by
    have hmem : (qQ (σ ++ [2 * N]) : ℝ) ∈ iR (σ ++ [2 * N]) :=
      ⟨by exact_mod_cast (aQ_lt_qQ (σ ++ [2 * N])).le,
       by exact_mod_cast (qQ_lt_bQ (σ ++ [2 * N])).le⟩
    have h := ab_snoc_dist_qQ σ (2 * N) hmem
    rwa [show (2 * N) / 2 = N by omega] at h
  have hdr : |(qQ (σ ++ [2 * N + 1]) : ℝ) - (qQ σ : ℝ)| ≤ 1 / (2 : ℝ) ^ (N + 1) := by
    have hmem : (qQ (σ ++ [2 * N + 1]) : ℝ) ∈ iR (σ ++ [2 * N + 1]) :=
      ⟨by exact_mod_cast (aQ_lt_qQ (σ ++ [2 * N + 1])).le,
       by exact_mod_cast (qQ_lt_bQ (σ ++ [2 * N + 1])).le⟩
    have h := ab_snoc_dist_qQ σ (2 * N + 1) hmem
    rwa [show (2 * N + 1) / 2 = N by omega] at h
  have hhalf : 1 / (2 : ℝ) ^ (N + 1) < ε := by
    calc 1 / (2 : ℝ) ^ (N + 1) ≤ 1 / (2 : ℝ) ^ N := by
          apply div_le_div_of_nonneg_left zero_le_one (by positivity)
          exact pow_le_pow_right₀ (by norm_num) (by omega)
      _ < ε := hN
  rw [Real.dist_eq, ← hσ, abs_lt]
  have hloR : (qQ (σ ++ [2 * N]) : ℝ) < ((phiOrd v).1 : ℝ) := by exact_mod_cast hlo
  have hhiR : ((phiOrd v).1 : ℝ) < (qQ (σ ++ [2 * N + 1]) : ℝ) := by exact_mod_cast hhi
  exact ⟨by linarith [(abs_le.mp hdl).1], by linarith [(abs_le.mp hdr).2]⟩

private lemma phiOrd_symm_continuous : Continuous phiOrd.symm := by
  have hemb : Topology.IsEmbedding (fun x : Q0 => (x.1 : ℝ)) :=
    Rat.isEmbedding_coe_real.comp Topology.IsEmbedding.subtypeVal
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  rcases exists_rat_btwn (show (phiOrd.symm x : ℝ) - ε < (phiOrd.symm x : ℝ) by linarith)
    with ⟨u₁, hu1a, hu1b⟩
  rcases exists_rat_btwn (show (phiOrd.symm x : ℝ) < (phiOrd.symm x : ℝ) + ε by linarith)
    with ⟨u₂, hu2a, hu2b⟩
  have h1 : phiOrd u₁ < x := by
    have : u₁ < phiOrd.symm x := by exact_mod_cast hu1b
    simpa using phiOrd.strictMono this
  have h2 : x < phiOrd u₂ := by
    have : phiOrd.symm x < u₂ := by exact_mod_cast hu2a
    simpa using phiOrd.strictMono this
  let V : Set Q0 := Set.Ioo (phiOrd u₁) (phiOrd u₂)
  have hVo : IsOpen V := isOpen_Ioo
  have hxV : x ∈ V := ⟨h1, h2⟩
  have hmem : V ∈ nhds x := hVo.mem_nhds hxV
  rw [Metric.mem_nhds_iff] at hmem
  rcases hmem with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have hyV : y ∈ V := hball hy
  have hyl : u₁ < phiOrd.symm y := by simpa using phiOrd.symm.strictMono hyV.1
  have hyr : phiOrd.symm y < u₂ := by simpa using phiOrd.symm.strictMono hyV.2
  rw [Rat.dist_eq, abs_lt]
  have hylR : (u₁ : ℝ) < (phiOrd.symm y : ℝ) := by exact_mod_cast hyl
  have hyrR : (phiOrd.symm y : ℝ) < (u₂ : ℝ) := by exact_mod_cast hyr
  exact ⟨by linarith, by linarith⟩

private noncomputable def phiHomeo : ℚ ≃ₜ Q0 where
  toEquiv := phiOrd.toEquiv
  continuous_toFun := by
    have hemb : Topology.IsEmbedding (fun x : Q0 => (x.1 : ℝ)) :=
      Rat.isEmbedding_coe_real.comp Topology.IsEmbedding.subtypeVal
    exact hemb.continuous_iff.mpr phiOrd_continuous
  continuous_invFun := phiOrd_symm_continuous

private noncomputable def sigmaOfQ (q : ℚ) : List ℕ :=
  Classical.choose (phiOrd q).2

private lemma qQ_sigmaOfQ (q : ℚ) : qQ (sigmaOfQ q) = (phiOrd q).1 :=
  Classical.choose_spec (phiOrd q).2

private lemma sigmaOfQ_bijective : Function.Bijective sigmaOfQ := by
  constructor
  · intro q₁ q₂ h
    apply phiOrd.injective
    apply Subtype.ext
    rw [← qQ_sigmaOfQ q₁, ← qQ_sigmaOfQ q₂, h]
  · intro σ
    refine ⟨phiOrd.symm ⟨qQ σ, σ, rfl⟩, ?_⟩
    apply qQ_injective
    rw [qQ_sigmaOfQ]
    simp

private noncomputable def A_ex (q : ℚ) : Set XSpace := GSet (sigmaOfQ q)

private lemma A_ex_eq_GSet_inv (σ : List ℕ) :
    A_ex (phiOrd.symm ⟨qQ σ, σ, rfl⟩) = GSet σ := by
  unfold A_ex
  congr 1
  apply qQ_injective
  rw [qQ_sigmaOfQ]
  simp

private lemma iUnion_A_ex_subset (S : Set ℚ) :
    (⋃ q ∈ S, A_ex q) = ⋃ σ ∈ {σ : List ℕ | phiOrd.symm ⟨qQ σ, σ, rfl⟩ ∈ S}, GSet σ := by
  ext z; simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, hq, hz⟩
    refine ⟨sigmaOfQ q, ?_, hz⟩
    have : (⟨qQ (sigmaOfQ q), sigmaOfQ q, rfl⟩ : Q0) = phiOrd q := Subtype.ext (qQ_sigmaOfQ q)
    simpa [this] using hq
  · rintro ⟨σ, hσ, hz⟩
    exact ⟨phiOrd.symm ⟨qQ σ, σ, rfl⟩, hσ, by rw [A_ex_eq_GSet_inv]; exact hz⟩

/-! ## Section 4: Self-contained Alexandrov theorem for Polish subspaces of `ℝ` -/

private lemma polish_isGδSet_real {P : Set ℝ} (hP : PolishSpace P) : IsGδSet P := by
  rcases hP.toIsCompletelyMetrizableSpace.complete with ⟨m, hm_top, hm_comp⟩
  let distM : P → P → ℝ := @dist P m.toDist
  let O : ℕ → Set ℝ := fun n =>
    ⋃ (U : Set ℝ) (_ : IsOpen U)
      (_ : ∀ x y : P, x.1 ∈ U → y.1 ∈ U → distM x y < 1 / (n + 1 : ℝ)), U
  have hO_open : ∀ n, IsOpen (O n) := fun n =>
    isOpen_iUnion fun U => isOpen_iUnion fun hU => isOpen_iUnion fun _ => hU
  have hP_sub_O : ∀ n, P ⊆ O n := by
    intro n r hr
    let x : P := ⟨r, hr⟩
    have hball_open : @IsOpen P m.toUniformSpace.toTopologicalSpace
        (@Metric.ball P m.toPseudoMetricSpace x (1 / (2 * (n + 1 : ℝ)))) :=
      @Metric.isOpen_ball P m.toPseudoMetricSpace x _
    rw [hm_top, isOpen_induced_iff] at hball_open
    rcases hball_open with ⟨U, hUo, hUeq⟩
    refine Set.mem_iUnion₂.mpr ⟨U, hUo, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · intro y z hy hz
      have hym : y ∈ @Metric.ball P m.toPseudoMetricSpace x (1 / (2 * (n + 1 : ℝ))) := by
        rw [← hUeq]; exact hy
      have hzm : z ∈ @Metric.ball P m.toPseudoMetricSpace x (1 / (2 * (n + 1 : ℝ))) := by
        rw [← hUeq]; exact hz
      have hdy : distM y x < 1 / (2 * (n + 1 : ℝ)) := hym
      have hdz : distM x z < 1 / (2 * (n + 1 : ℝ)) := by
        change @dist P m.toPseudoMetricSpace.toDist x z < _
        rw [@dist_comm P m.toPseudoMetricSpace x z]
        exact hzm
      have htri : distM y z ≤ distM y x + distM x z :=
        @dist_triangle P m.toPseudoMetricSpace y x z
      have hsum : 1 / (2 * (n + 1 : ℝ)) + 1 / (2 * (n + 1 : ℝ)) = 1 / (n + 1 : ℝ) := by
        have hp : (n + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hp]; ring
      linarith
    · have hself : x ∈ @Metric.ball P m.toPseudoMetricSpace x (1 / (2 * (n + 1 : ℝ))) :=
        @Metric.mem_ball_self P m.toPseudoMetricSpace x _ (by positivity)
      rw [← hUeq] at hself
      exact hself
  have hcl_sub : closure P ∩ ⋂ n, O n ⊆ P := by
    intro x ⟨hxcl, hxO⟩
    have hpick : ∀ n : ℕ, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
        (∀ y z : P, y.1 ∈ U → z.1 ∈ U → distM y z < 1 / (n + 1 : ℝ)) := by
      intro n
      have hn := Set.mem_iInter.mp hxO n
      rcases Set.mem_iUnion.mp hn with ⟨U, h1⟩
      rcases Set.mem_iUnion.mp h1 with ⟨hUo, h2⟩
      rcases Set.mem_iUnion.mp h2 with ⟨hdiam, hxU⟩
      exact ⟨U, hUo, hxU, hdiam⟩
    choose U hUo hxU hdiam using hpick
    have hexp : ∀ n : ℕ, ∃ p : P,
        p.1 ∈ Metric.ball x (1 / (n + 1 : ℝ)) ∩ ⋂ k ∈ Finset.range (n + 1), U k := by
      intro n
      have hVo : IsOpen (Metric.ball x (1 / (n + 1 : ℝ)) ∩
          ⋂ k ∈ Finset.range (n + 1), U k) :=
        Metric.isOpen_ball.inter ((Finset.range (n + 1)).finite_toSet.isOpen_biInter
          fun k _ => hUo k)
      have hxV : x ∈ Metric.ball x (1 / (n + 1 : ℝ)) ∩ ⋂ k ∈ Finset.range (n + 1), U k :=
        ⟨Metric.mem_ball_self (by positivity), Set.mem_iInter₂.mpr fun k _ => hxU k⟩
      rcases mem_closure_iff.mp hxcl _ hVo hxV with ⟨r, hrV, hrP⟩
      exact ⟨⟨r, hrP⟩, hrV⟩
    choose p hp using hexp
    have hcauchy : @CauchySeq P ℕ m.toUniformSpace _ p := by
      rw [@Metric.cauchySeq_iff P ℕ m.toPseudoMetricSpace _]
      intro ε hε
      rcases exists_nat_one_div_lt hε with ⟨N, hN⟩
      refine ⟨N, fun i hi j hj => ?_⟩
      have hiU : (p i).1 ∈ U N :=
        Set.mem_iInter₂.mp (hp i).2 N (Finset.mem_range.mpr (by omega))
      have hjU : (p j).1 ∈ U N :=
        Set.mem_iInter₂.mp (hp j).2 N (Finset.mem_range.mpr (by omega))
      exact (hdiam N (p i) (p j) hiU hjU).trans hN
    rcases @cauchySeq_tendsto_of_complete P ℕ m.toUniformSpace _ hm_comp p hcauchy with ⟨y, hy⟩
    have hy_sub : Filter.Tendsto p Filter.atTop (nhds y) := by
      rwa [hm_top] at hy
    have hy_real : Filter.Tendsto (fun n => (p n).1) Filter.atTop (nhds y.1) :=
      continuous_subtype_val.continuousAt.tendsto.comp hy_sub
    have hx_real : Filter.Tendsto (fun n => (p n).1) Filter.atTop (nhds x) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rcases exists_nat_one_div_lt hε with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      have h1 : dist (p n).1 x < 1 / (n + 1 : ℝ) := Metric.mem_ball.mp (hp n).1
      have h2 : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      exact h1.trans_le (h2.trans hN.le)
    have heq : y.1 = x := tendsto_nhds_unique hy_real hx_real
    exact heq ▸ y.2
  have hcl_gδ : IsGδSet (closure P) := by
    refine ⟨fun n => ⋃ r ∈ P, Metric.ball r (1 / (n + 1 : ℝ)),
      fun n => isOpen_biUnion fun _ _ => Metric.isOpen_ball, ?_⟩
    ext x; simp only [Set.mem_iInter, Set.mem_iUnion, exists_prop]
    constructor
    · intro hx n
      rcases Metric.mem_closure_iff.mp hx (1 / (n + 1 : ℝ)) (by positivity) with ⟨r, hr, hdist⟩
      exact ⟨r, hr, Metric.mem_ball.mpr hdist⟩
    · intro h
      rw [Metric.mem_closure_iff]
      intro ε hε
      rcases exists_nat_one_div_lt hε with ⟨N, hN⟩
      rcases h N with ⟨r, hr, hball⟩
      exact ⟨r, hr, (Metric.mem_ball.mp hball).trans hN⟩
  have hP_eq : P = closure P ∩ ⋂ n, O n :=
    Set.Subset.antisymm (fun x hx => ⟨subset_closure hx, Set.mem_iInter.mpr fun n => hP_sub_O n hx⟩)
      hcl_sub
  rw [hP_eq]
  exact isGδSet_inter hcl_gδ ⟨O, hO_open, rfl⟩

/-! ## Section 5: Verification of the four hypotheses on `A_ex` -/

private lemma hyp1_compact (K : Set ℚ) (hK : IsCompact K) : IsGδSet (⋃ q ∈ K, A_ex q) := by
  let KR : Set ℝ := (fun q : ℚ => ((phiOrd q).1 : ℝ)) '' K
  have hKR_compact : IsCompact KR := hK.image phiOrd_continuous
  have hKR_closed : IsClosed KR := hKR_compact.isClosed
  let UK : Set (List ℕ) := {σ | (iR σ ∩ KR).Nonempty}
  let TK : Set (List ℕ) := {σ | phiOrd.symm ⟨qQ σ, σ, rfl⟩ ∈ K}
  have hTK_eq : ∀ σ, σ ∈ TK ↔ (qQ σ : ℝ) ∈ KR := by
    intro σ; constructor
    · intro h
      refine ⟨phiOrd.symm ⟨qQ σ, σ, rfl⟩, h, ?_⟩
      simp
    · rintro ⟨q, hq, hqr⟩
      have hqr' : ((phiOrd q).1 : ℝ) = (qQ σ : ℝ) := hqr
      have hqq : (phiOrd q).1 = qQ σ := Rat.cast_injective hqr'
      have heq : phiOrd.symm ⟨qQ σ, σ, rfl⟩ = q := by
        apply phiOrd.injective; apply Subtype.ext; simpa using hqq.symm
      change phiOrd.symm ⟨qQ σ, σ, rfl⟩ ∈ K
      rwa [heq]
  let Rel : List ℕ → List ℕ → Prop := fun τ σ => σ ∈ UK ∧ ∃ m, τ = σ ++ [m]
  have hwf : WellFounded Rel := by
    refine WellFounded.intro fun σ0 => ?_
    by_contra hnot
    have hstep : ∀ σ, ¬ Acc Rel σ → ∃ τ, Rel τ σ ∧ ¬ Acc Rel τ := by
      intro σ hns
      by_contra hall
      apply hns; refine Acc.intro σ fun τ hτ => ?_
      by_contra hnt; exact hall ⟨τ, hτ, hnt⟩
    let recSeq : ℕ → {σ : List ℕ // ¬ Acc Rel σ} := fun n =>
      Nat.rec ⟨σ0, hnot⟩ (fun _ cur =>
        let h := hstep cur.1 cur.2
        ⟨Classical.choose h, (Classical.choose_spec h).2⟩) n
    have hrel_step : ∀ n, Rel (recSeq (n + 1)).1 (recSeq n).1 := fun n =>
      (Classical.choose_spec (hstep (recSeq n).1 (recSeq n).2)).1
    let mseq : ℕ → ℕ := fun n => Classical.choose (hrel_step n).2
    have hseq_snoc : ∀ n, (recSeq (n + 1)).1 = (recSeq n).1 ++ [mseq n] := fun n =>
      Classical.choose_spec (hrel_step n).2
    let α : ℕ → ℕ := fun j =>
      if hj : j < σ0.length then σ0.get ⟨j, hj⟩ else mseq (j - σ0.length)
    have hrec_eq : ∀ n, (recSeq n).1 = pref α (σ0.length + n) := by
      intro n; induction n with
      | zero =>
        change σ0 = pref α σ0.length
        refine List.ext_get (by simp [pref]) fun j h1 h2 => ?_
        simp [pref, α]
      | succ k ih =>
        rw [hseq_snoc k, ih, show σ0.length + (k + 1) = (σ0.length + k) + 1 by omega, pref_succ]
        congr 1; simp [α]
    have hUK_all : ∀ k, pref α k ∈ UK := by
      intro k
      rcases le_or_gt k σ0.length with hle | hgt
      · rcases (hrel_step 0).1 with ⟨x, hx1, hx2⟩
        refine ⟨x, iR_prefix_sub ?_ hx1, hx2⟩
        have : (recSeq 0).1 = pref α σ0.length := by simpa using hrec_eq 0
        rw [this]; exact pref_prefix hle
      · have h := (hrel_step (k - σ0.length)).1
        rw [hrec_eq, show σ0.length + (k - σ0.length) = k by omega] at h
        exact h
    choose xs hxs_iR hxs_KR using hUK_all
    have htend : Filter.Tendsto xs Filter.atTop (nhds (rBranch α)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rcases exists_inv_two_pow_lt hε with ⟨N, hN⟩
      refine ⟨N, fun k hk => ?_⟩
      have h1 := hxs_iR k
      have h2 := rBranch_mem_iR α k
      have hd : (bQ (pref α k) : ℝ) - (aQ (pref α k) : ℝ) ≤ 1 / (2 : ℝ) ^ k := by
        simpa [pref_length] using ab_diam_le_real (pref α k)
      have hpow : 1 / (2 : ℝ) ^ k ≤ 1 / (2 : ℝ) ^ N := by
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        exact pow_le_pow_right₀ (by norm_num) hk
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    have hr_mem : rBranch α ∈ KR :=
      hKR_closed.mem_of_tendsto htend (Filter.Eventually.of_forall hxs_KR)
    rcases hr_mem with ⟨q, _, hqr⟩
    exact rBranch_irrational α (phiOrd q).1 hqr.symm
  let subU : List ℕ → Set XSpace := fun σ => ⋃ τ ∈ {τ | τ ∈ TK ∧ σ <+: τ}, GSet τ
  have hsub_gδ : ∀ σ, IsGδSet (subU σ) := fun σ =>
    hwf.induction (C := fun s => IsGδSet (subU s)) σ fun σ ih => by
    by_cases hσU : σ ∈ UK
    · have ih_m : ∀ m : ℕ, IsGδSet (subU (σ ++ [m])) := fun m => ih (σ ++ [m]) ⟨hσU, m, rfl⟩
      by_cases hσT : σ ∈ TK
      · have heq : subU σ = FSet σ ∩ (⋃ m : ℕ, FSet (σ ++ [m]) ∩ (subU (σ ++ [m]))ᶜ)ᶜ := by
          ext z; simp only [subU, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion,
            exists_prop, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨τ, ⟨hτT, hστ⟩, hzτ⟩
            refine ⟨FSet_prefix_subset hστ (GSet_subset_FSet τ hzτ), ?_⟩
            rintro ⟨m, hzm, hno⟩
            rcases hστ with ⟨s, rfl⟩
            cases s with
            | nil =>
              simp only [List.append_nil] at hzτ
              exact Set.disjoint_left.mp GSet_disjoint_FSet_snoc hzτ hzm
            | cons a t =>
              have hma : m = a := by
                have hc1 := (mem_FSet_snoc.mp hzm).2
                have hj : σ.length < (σ ++ a :: t).length := by simp
                have hc2 := hzτ.1 σ.length hj
                rw [show (σ ++ a :: t).get ⟨σ.length, hj⟩ = a from by simp] at hc2
                exact rowCode_unique hc1 hc2
              subst hma
              exact hno ⟨σ ++ m :: t, ⟨hτT, ⟨t, by simp⟩⟩, hzτ⟩
          · rintro ⟨hzσ, hno⟩
            rcases (FSet_partition σ z).mp hzσ with hzG | ⟨m, hzm⟩
            · exact ⟨σ, ⟨hσT, List.prefix_refl σ⟩, hzG⟩
            · have : ∃ τ, (τ ∈ TK ∧ σ ++ [m] <+: τ) ∧ z ∈ GSet τ := by
                by_contra h'
                exact hno ⟨m, hzm, h'⟩
              rcases this with ⟨τ, ⟨hτT, hmt⟩, hzτ⟩
              exact ⟨τ, ⟨hτT, (List.prefix_append σ [m]).trans hmt⟩, hzτ⟩
        rw [heq]
        refine isGδSet_inter (isGδSet_FSet σ) (isFσSet_iff_compl_isGδSet.mp ?_)
        refine isFσSet_iUnion fun m => isFσSet_inter
          (isFσSet_of_isClosed (isClosed_FSet (σ ++ [m])))
          (isGδSet_iff_compl_isFσSet.mp (ih_m m))
      · have hqnot : (qQ σ : ℝ) ∉ KR := fun h => hσT ((hTK_eq σ).mpr h)
        have hopen : IsOpen KRᶜ := hKR_closed.isOpen_compl
        rcases Metric.isOpen_iff.mp hopen (qQ σ : ℝ) hqnot with ⟨ε, hε, hball⟩
        rcases exists_inv_two_pow_lt hε with ⟨N, hN⟩
        have hfin_empty : ∀ m, 2 * N ≤ m → subU (σ ++ [m]) = ∅ := by
          intro m hm
          ext z; simp only [subU, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨τ, ⟨hτT, hmt⟩, _⟩
          have hmem : (qQ τ : ℝ) ∈ iR (σ ++ [m]) :=
            iR_prefix_sub hmt ⟨by exact_mod_cast (aQ_lt_qQ τ).le, by exact_mod_cast (qQ_lt_bQ τ).le⟩
          have hdist := ab_snoc_dist_qQ σ m hmem
          have hpow : 1 / (2 : ℝ) ^ (m / 2 + 1) ≤ 1 / (2 : ℝ) ^ N := by
            apply div_le_div_of_nonneg_left zero_le_one (by positivity)
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          have hlt : dist (qQ τ : ℝ) (qQ σ : ℝ) < ε := by
            rw [Real.dist_eq]; exact hdist.trans_lt (hpow.trans_lt hN)
          exact hball hlt ((hTK_eq τ).mp hτT)
        have heq : subU σ = ⋃ (m : ℕ) (_ : m < 2 * N), subU (σ ++ [m]) := by
          ext z; simp only [subU, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨τ, ⟨hτT, hστ⟩, hzτ⟩
            rcases hστ with ⟨s, rfl⟩
            cases s with
            | nil => simp at hτT; exact (hσT hτT).elim
            | cons m t =>
              have hmlt : m < 2 * N := by
                by_contra hge
                have hemp := hfin_empty m (by omega)
                have : z ∈ subU (σ ++ [m]) :=
                  Set.mem_biUnion ⟨hτT, ⟨t, by simp⟩⟩ hzτ
                rw [hemp] at this; exact this
              exact ⟨m, hmlt, σ ++ m :: t, ⟨hτT, ⟨t, by simp⟩⟩, hzτ⟩
          · rintro ⟨m, _, τ, ⟨hτT, hmt⟩, hzτ⟩
            exact ⟨τ, ⟨hτT, (List.prefix_append σ [m]).trans hmt⟩, hzτ⟩
        rw [heq]
        exact isGδSet_biUnion_fin (2 * N) (fun m => subU (σ ++ [m])) fun m _ => ih_m m
    · have hemp : subU σ = ∅ := by
        ext z; simp only [subU, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨τ, ⟨hτT, hστ⟩, _⟩
        exact hσU ⟨(qQ τ : ℝ),
          iR_prefix_sub hστ ⟨by exact_mod_cast (aQ_lt_qQ τ).le, by exact_mod_cast (qQ_lt_bQ τ).le⟩,
          (hTK_eq τ).mp hτT⟩
      rw [hemp]; exact isGδSet_empty
  rw [iUnion_A_ex_subset]
  have : (⋃ σ ∈ TK, GSet σ) = subU [] := by
    ext z; simp [subU, TK]
  rw [this]; exact hsub_gδ []

private lemma hyp2_discrete (D : Set ℚ) (hD : DiscreteTopology D) :
    IsDiffTwoGδ (⋃ q ∈ D, A_ex q) := by
  let TD : Set (List ℕ) := {σ | phiOrd.symm ⟨qQ σ, σ, rfl⟩ ∈ D}
  let WD : Set (List ℕ) := {σ | ∃ τ ∈ TD, σ <+: τ}
  have hWD_down : ∀ σ m, σ ++ [m] ∈ WD → σ ∈ WD := fun σ m ⟨τ, hτ, hm⟩ =>
    ⟨τ, hτ, (List.prefix_append σ [m]).trans hm⟩
  have hTD_sub : TD ⊆ WD := fun σ hσ => ⟨σ, hσ, List.prefix_refl σ⟩
  have hfin : ∀ σ ∈ TD, Set.Finite {m : ℕ | σ ++ [m] ∈ WD} := by
    intro σ hσ
    let q0 : ℚ := phiOrd.symm ⟨qQ σ, σ, rfl⟩
    have hsing_open : IsOpen ({(⟨q0, hσ⟩ : D)} : Set D) := isOpen_discrete _
    rw [isOpen_induced_iff] at hsing_open
    rcases hsing_open with ⟨V, hVo, hVeq⟩
    have hq0V : q0 ∈ V := by
      have : (⟨q0, hσ⟩ : D) ∈ Subtype.val ⁻¹' V := by rw [hVeq]; rfl
      exact this
    have hV0_open : IsOpen (phiHomeo.symm ⁻¹' V) := hVo.preimage phiHomeo.symm.continuous
    have hemb : Topology.IsEmbedding (fun x : Q0 => (x.1 : ℝ)) :=
      Rat.isEmbedding_coe_real.comp Topology.IsEmbedding.subtypeVal
    rcases hemb.isOpen_iff.mp hV0_open with ⟨W, hWo, hWeq⟩
    have hxW : (qQ σ : ℝ) ∈ W := by
      have hmem : (⟨qQ σ, σ, rfl⟩ : Q0) ∈ phiHomeo.symm ⁻¹' V := hq0V
      rw [← hWeq] at hmem; exact hmem
    rcases Metric.isOpen_iff.mp hWo (qQ σ : ℝ) hxW with ⟨ε, hε, hball⟩
    rcases exists_inv_two_pow_lt hε with ⟨N, hN⟩
    refine (Set.finite_lt_nat (2 * N)).subset fun m hm => ?_
    by_contra hge
    rcases hm with ⟨τ, hτD, hmt⟩
    have hmem : (qQ τ : ℝ) ∈ iR (σ ++ [m]) :=
      iR_prefix_sub hmt ⟨by exact_mod_cast (aQ_lt_qQ τ).le, by exact_mod_cast (qQ_lt_bQ τ).le⟩
    have hdist := ab_snoc_dist_qQ σ m hmem
    have hmge : 2 * N ≤ m := by
      change ¬ m < 2 * N at hge; omega
    have hpow : 1 / (2 : ℝ) ^ (m / 2 + 1) ≤ 1 / (2 : ℝ) ^ N := by
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hτW : (qQ τ : ℝ) ∈ W :=
      hball (Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact hdist.trans_lt (hpow.trans_lt hN)))
    have hτV : phiOrd.symm ⟨qQ τ, τ, rfl⟩ ∈ V := by
      have : (⟨qQ τ, τ, rfl⟩ : Q0) ∈ (fun x : Q0 => (x.1 : ℝ)) ⁻¹' W := hτW
      rw [hWeq] at this; exact this
    have heq_sub : (⟨phiOrd.symm ⟨qQ τ, τ, rfl⟩, hτD⟩ : D) = ⟨q0, hσ⟩ := by
      have : (⟨phiOrd.symm ⟨qQ τ, τ, rfl⟩, hτD⟩ : D) ∈ Subtype.val ⁻¹' V := hτV
      rw [hVeq] at this; exact this
    have heq_q : phiOrd.symm ⟨qQ τ, τ, rfl⟩ = q0 := congrArg Subtype.val heq_sub
    have heq_σ : τ = σ := by
      apply qQ_injective
      have := congrArg (fun u => (phiOrd u).1) heq_q
      simpa [q0] using this
    have hlen := hmt.length_le
    rw [heq_σ, List.length_append, List.length_singleton] at hlen
    omega
  let U1 : Set XSpace := (⋃ σ ∈ WD \ ∅, GSet σ) ∪ ZTree WD
  let U2 : Set XSpace := (⋃ σ ∈ WD \ TD, GSet σ) ∪ ZTree WD
  refine ⟨U1, U2,
    isGδSet_tree_diff WD ∅ hWD_down (Set.empty_subset _) (fun _ h => h.elim),
    isGδSet_tree_diff WD TD hWD_down hTD_sub hfin, ?_⟩
  rw [iUnion_A_ex_subset]
  ext z; constructor
  · intro hz
    rcases Set.mem_iUnion₂.mp hz with ⟨σ, hσ, hzσ⟩
    refine ⟨Or.inl (Set.mem_biUnion ⟨hTD_sub hσ, id⟩ hzσ), ?_⟩
    rintro (hG | ⟨hp, _⟩)
    · rcases Set.mem_iUnion₂.mp hG with ⟨τ, ⟨_, hτn⟩, hzτ⟩
      by_cases hst : σ = τ
      · exact hτn (hst ▸ hσ)
      · exact Set.disjoint_left.mp (GSet_pairwise_disjoint hst) hzσ hzτ
    · exact hp (iUnion_GSet_eq_S3 ▸ Set.mem_iUnion.mpr ⟨σ, hzσ⟩)
  · rintro ⟨hu1, hu2⟩
    rcases hu1 with hG | hZ
    · rcases Set.mem_iUnion₂.mp hG with ⟨σ, ⟨hσW, _⟩, hzσ⟩
      by_cases hσT : σ ∈ TD
      · exact Set.mem_biUnion hσT hzσ
      · exact (hu2 (Or.inl (Set.mem_biUnion ⟨hσW, hσT⟩ hzσ))).elim
    · exact (hu2 (Or.inr hZ)).elim

private lemma hyp3_polish (P : Set ℚ) (hP : PolishSpace P) : IsFσδSet (⋃ q ∈ P, A_ex q) := by
  let emb : ℚ → ℝ := fun q => ((phiOrd q).1 : ℝ)
  have hemb : Topology.IsEmbedding emb :=
    (Rat.isEmbedding_coe_real.comp Topology.IsEmbedding.subtypeVal).comp phiHomeo.isEmbedding
  let PR : Set ℝ := emb '' P
  let eP : P ≃ₜ PR :=
    { toFun := fun x => ⟨emb x.1, x.1, x.2, rfl⟩
      invFun := fun y => ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
      left_inv := fun x => Subtype.ext (hemb.injective (Classical.choose_spec (⟨x.1, x.2, rfl⟩ :
        emb x.1 ∈ PR)).2)
      right_inv := fun y => Subtype.ext (Classical.choose_spec y.2).2
      continuous_toFun :=
        (hemb.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        rw [continuous_induced_rng]
        refine hemb.continuous_iff.mpr ?_
        have heq : (emb ∘ Subtype.val ∘ fun y : PR =>
            (⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩ : P)) = Subtype.val := by
          funext y; exact (Classical.choose_spec y.2).2
        rw [heq]; exact continuous_subtype_val }
  have hPR_polish : PolishSpace PR := eP.symm.isClosedEmbedding.polishSpace
  rcases polish_isGδSet_real hPR_polish with ⟨O, hOo, hOeq⟩
  let TP : Set (List ℕ) := {σ | phiOrd.symm ⟨qQ σ, σ, rfl⟩ ∈ P}
  have hTP_sub : ∀ σ ∈ TP, (qQ σ : ℝ) ∈ PR := fun σ hσ =>
    ⟨phiOrd.symm ⟨qQ σ, σ, rfl⟩, hσ, by simp [emb]⟩
  let E : ℕ → Set (List ℕ) := fun n => {σ | ¬ iR σ ⊆ O n}
  let M : ℕ → Set XSpace := fun n => (⋃ σ ∈ E n \ (E n ∩ TP), GSet σ) ∪ ZTree (E n)
  have hM_gδ : ∀ n, IsGδSet (M n) := by
    intro n
    refine isGδSet_tree_diff (E n) (E n ∩ TP) ?_ Set.inter_subset_left ?_
    · intro σ m hm hsub
      exact hm (Set.Subset.trans (iR_prefix_sub (List.prefix_append σ [m])) hsub)
    · intro σ ⟨_, hσP⟩
      have hqO : (qQ σ : ℝ) ∈ O n := by
        have := hTP_sub σ hσP; rw [hOeq] at this; exact Set.mem_iInter.mp this n
      rcases Metric.isOpen_iff.mp (hOo n) (qQ σ : ℝ) hqO with ⟨ε, hε, hball⟩
      rcases exists_inv_two_pow_lt hε with ⟨N, hN⟩
      refine (Set.finite_lt_nat (2 * N)).subset fun m hm => ?_
      by_contra hge
      apply hm; intro x hx
      have hdist := ab_snoc_dist_qQ σ m hx
      have hmge : 2 * N ≤ m := by
        change ¬ m < 2 * N at hge; omega
      have hpow : 1 / (2 : ℝ) ^ (m / 2 + 1) ≤ 1 / (2 : ℝ) ^ N := by
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      exact hball (Metric.mem_ball.mpr
        (by rw [Real.dist_eq]; exact hdist.trans_lt (hpow.trans_lt hN)))
  rw [iUnion_A_ex_subset, isFσδSet_iff_compl_isGδσSet]
  have hcompl : (⋃ σ ∈ TP, GSet σ)ᶜ = (⋃ n, M n) ∪ (⋃ σ ∈ TPᶜ, GSet σ) := by
    ext z; constructor
    · intro hz
      by_cases hp : z ∈ P3
      · left
        have hrnot : rBranch (branchOf z) ∉ PR := by
          rintro ⟨q, _, hqr⟩
          exact rBranch_irrational (branchOf z) (phiOrd q).1 hqr.symm
        rw [hOeq] at hrnot
        have hex : ∃ n, rBranch (branchOf z) ∉ O n := by
          by_contra hall
          exact hrnot (Set.mem_iInter.mpr fun n => by by_contra hn; exact hall ⟨n, hn⟩)
        rcases hex with ⟨n, hn⟩
        refine Set.mem_iUnion.mpr ⟨n, Or.inr ⟨hp, fun k hsub => ?_⟩⟩
        exact hn (hsub (rBranch_mem_iR (branchOf z) k))
      · right
        have hs : z ∈ S3 := by by_contra h'; exact hp h'
        rw [← iUnion_GSet_eq_S3] at hs
        rcases Set.mem_iUnion.mp hs with ⟨σ, hσ⟩
        refine Set.mem_biUnion (fun hσP => hz (Set.mem_biUnion hσP hσ)) hσ
    · rintro (hleft | hright) hmem
      · rcases Set.mem_iUnion₂.mp hmem with ⟨τ, hτP, hzτ⟩
        rcases Set.mem_iUnion.mp hleft with ⟨n, hG | ⟨hp, _⟩⟩
        · rcases Set.mem_iUnion₂.mp hG with ⟨σ, ⟨hσE, hσnot⟩, hzσ⟩
          by_cases hst : σ = τ
          · exact hσnot ⟨hσE, hst ▸ hτP⟩
          · exact Set.disjoint_left.mp (GSet_pairwise_disjoint hst) hzσ hzτ
        · exact hp (iUnion_GSet_eq_S3 ▸ Set.mem_iUnion.mpr ⟨τ, hzτ⟩)
      · rcases Set.mem_iUnion₂.mp hmem with ⟨τ, hτP, hzτ⟩
        rcases Set.mem_iUnion₂.mp hright with ⟨σ, hσnP, hzσ⟩
        by_cases hst : σ = τ
        · exact hσnP (hst ▸ hτP)
        · exact Set.disjoint_left.mp (GSet_pairwise_disjoint hst) hzσ hzτ
  rw [hcompl]
  exact isGδσSet_union ⟨M, hM_gδ, rfl⟩
    (isGδσSet_biUnion_countable fun σ _ => isGδSet_GSet σ)

private lemma not_accPt_of_finite {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    {s : Set Y} (hs : s.Finite) (y : Y) : ¬ AccPt y (Filter.principal s) := by
  intro hacc
  rw [accPt_iff_nhds] at hacc
  have hcl : IsClosed (s \ {y}) := (hs.subset Set.sdiff_subset).isClosed
  have hmem : (s \ {y})ᶜ ∈ nhds y := hcl.isOpen_compl.mem_nhds (by simp)
  rcases hacc _ hmem with ⟨z, ⟨hz1, hz2⟩, hne⟩
  exact hz1 ⟨hz2, hne⟩

private lemma branch_cut_lt {α : ℕ → ℕ} {u : ℚ} (h : ((phiOrd u).1 : ℝ) < rBranch α) :
    ∃ K : ℕ, ∀ k, K ≤ k → u < phiOrd.symm ⟨qQ (pref α k), pref α k, rfl⟩ := by
  have hε : 0 < rBranch α - ((phiOrd u).1 : ℝ) := by linarith
  rcases exists_inv_two_pow_lt hε with ⟨K, hK⟩
  refine ⟨K, fun k hk => ?_⟩
  have hmem := rBranch_mem_iR α k
  have hd : (bQ (pref α k) : ℝ) - (aQ (pref α k) : ℝ) ≤ 1 / (2 : ℝ) ^ k := by
    simpa [pref_length] using ab_diam_le_real (pref α k)
  have hpow : 1 / (2 : ℝ) ^ k ≤ 1 / (2 : ℝ) ^ K := by
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    exact pow_le_pow_right₀ (by norm_num) hk
  have hltR : ((phiOrd u).1 : ℝ) < (qQ (pref α k) : ℝ) := by
    have ha : (aQ (pref α k) : ℝ) < (qQ (pref α k) : ℝ) := by exact_mod_cast aQ_lt_qQ (pref α k)
    linarith [hmem.2]
  have hltQ : phiOrd u < ⟨qQ (pref α k), pref α k, rfl⟩ := by exact_mod_cast hltR
  simpa using phiOrd.symm.strictMono hltQ

private lemma branch_cut_gt {α : ℕ → ℕ} {u : ℚ} (h : rBranch α < ((phiOrd u).1 : ℝ)) :
    ∃ K : ℕ, ∀ k, K ≤ k → phiOrd.symm ⟨qQ (pref α k), pref α k, rfl⟩ < u := by
  have hε : 0 < ((phiOrd u).1 : ℝ) - rBranch α := by linarith
  rcases exists_inv_two_pow_lt hε with ⟨K, hK⟩
  refine ⟨K, fun k hk => ?_⟩
  have hmem := rBranch_mem_iR α k
  have hd : (bQ (pref α k) : ℝ) - (aQ (pref α k) : ℝ) ≤ 1 / (2 : ℝ) ^ k := by
    simpa [pref_length] using ab_diam_le_real (pref α k)
  have hpow : 1 / (2 : ℝ) ^ k ≤ 1 / (2 : ℝ) ^ K := by
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    exact pow_le_pow_right₀ (by norm_num) hk
  have hltR : (qQ (pref α k) : ℝ) < ((phiOrd u).1 : ℝ) := by
    have hb : (qQ (pref α k) : ℝ) < (bQ (pref α k) : ℝ) := by exact_mod_cast qQ_lt_bQ (pref α k)
    linarith [hmem.1]
  have hltQ : (⟨qQ (pref α k), pref α k, rfl⟩ : Q0) < phiOrd u := by exact_mod_cast hltR
  simpa using phiOrd.symm.strictMono hltQ

private lemma qx_finite_of_S3 {z : XSpace} (hz : z ∈ S3) :
    ({q : ℚ | z ∈ closure (A_ex q)}).Finite := by
  rw [← iUnion_GSet_eq_S3] at hz
  rcases Set.mem_iUnion.mp hz with ⟨τ, hτ⟩
  have hsub : {q : ℚ | z ∈ closure (A_ex q)} ⊆
      (fun k : ℕ => phiOrd.symm ⟨qQ (τ.take k), τ.take k, rfl⟩) ''
        {k : ℕ | k ≤ τ.length} := by
    intro q hq
    simp only [Set.mem_ofPred_eq, A_ex, closure_GSet] at hq
    have hp : sigmaOfQ q <+: τ := prefix_of_mem_FSet_inter_GSet hq hτ
    refine ⟨(sigmaOfQ q).length, hp.length_le, ?_⟩
    have htake : τ.take (sigmaOfQ q).length = sigmaOfQ q := by
      rcases hp with ⟨s, rfl⟩; simp
    change phiOrd.symm ⟨qQ (τ.take (sigmaOfQ q).length), τ.take (sigmaOfQ q).length, rfl⟩ = q
    rw [htake]
    apply phiOrd.injective; apply Subtype.ext; simp [qQ_sigmaOfQ]
  exact ((Set.finite_le_nat τ.length).image _).subset hsub

private lemma qx_eq_branch_of_P3 {z : XSpace} (hz : z ∈ P3) :
    {q : ℚ | z ∈ closure (A_ex q)} =
      Set.range (fun k : ℕ =>
        phiOrd.symm ⟨qQ (pref (branchOf z) k), pref (branchOf z) k, rfl⟩) := by
  ext q; constructor
  · intro hq
    simp only [Set.mem_ofPred_eq, A_ex, closure_GSet] at hq
    have heq := eq_pref_of_mem_FSet_P3 hz hq
    refine ⟨(sigmaOfQ q).length, ?_⟩
    change phiOrd.symm ⟨qQ (pref (branchOf z) (sigmaOfQ q).length),
      pref (branchOf z) (sigmaOfQ q).length, rfl⟩ = q
    rw [← heq]
    apply phiOrd.injective; apply Subtype.ext; simp [qQ_sigmaOfQ]
  · rintro ⟨k, rfl⟩
    simp only [Set.mem_ofPred_eq, A_ex_eq_GSet_inv, closure_GSet]
    exact mem_FSet_pref_of_P3 hz k

private lemma hyp4_no_accPt_rat (z : XSpace) (q : ℚ) :
    ¬ AccPt q (Filter.principal {r : ℚ | z ∈ closure (A_ex r)}) := by
  by_cases hz : z ∈ P3
  · rw [qx_eq_branch_of_P3 hz]
    intro hacc
    let seq : ℕ → ℚ := fun k =>
      phiOrd.symm ⟨qQ (pref (branchOf z) k), pref (branchOf z) k, rfl⟩
    let r := rBranch (branchOf z)
    have hne : ((phiOrd q).1 : ℝ) ≠ r := (rBranch_irrational (branchOf z) (phiOrd q).1).symm
    let ε : ℝ := |((phiOrd q).1 : ℝ) - r| / 2
    have hε : 0 < ε := by
      have hpos : 0 < |((phiOrd q).1 : ℝ) - r| := abs_pos.mpr (sub_ne_zero.mpr hne)
      dsimp only [ε]; linarith
    rcases exists_inv_two_pow_lt hε with ⟨K, hK⟩
    let V : Set ℚ := (fun u : ℚ => ((phiOrd u).1 : ℝ)) ⁻¹' Metric.ball ((phiOrd q).1 : ℝ) ε
    have hVo : IsOpen V := Metric.isOpen_ball.preimage phiOrd_continuous
    have hqV : q ∈ V := Metric.mem_ball_self hε
    have hfin : (Set.range seq ∩ V).Finite := by
      refine ((Set.finite_lt_nat K).image seq).subset ?_
      rintro _ ⟨⟨k, rfl⟩, hkV⟩
      refine ⟨k, ?_, rfl⟩
      by_contra hge
      have hmem := rBranch_mem_iR (branchOf z) k
      have hkge : K ≤ k := by
        change ¬ k < K at hge; omega
      have hd : (bQ (pref (branchOf z) k) : ℝ) - (aQ (pref (branchOf z) k) : ℝ) ≤
          1 / (2 : ℝ) ^ k := by
        simpa [pref_length] using ab_diam_le_real (pref (branchOf z) k)
      have hpow : 1 / (2 : ℝ) ^ k ≤ 1 / (2 : ℝ) ^ K := by
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        exact pow_le_pow_right₀ (by norm_num) hkge
      have hqr : |(qQ (pref (branchOf z) k) : ℝ) - r| < ε := by
        have ha : (aQ (pref (branchOf z) k) : ℝ) ≤ (qQ (pref (branchOf z) k) : ℝ) := by
          exact_mod_cast (aQ_lt_qQ _).le
        have hb : (qQ (pref (branchOf z) k) : ℝ) ≤ (bQ (pref (branchOf z) k) : ℝ) := by
          exact_mod_cast (qQ_lt_bQ _).le
        rw [abs_lt]; exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      have hqp : |(qQ (pref (branchOf z) k) : ℝ) - ((phiOrd q).1 : ℝ)| < ε := by
        have := Metric.mem_ball.mp hkV
        simpa [seq, Real.dist_eq] using this
      have htri : |((phiOrd q).1 : ℝ) - r| ≤
          |(qQ (pref (branchOf z) k) : ℝ) - ((phiOrd q).1 : ℝ)| +
          |(qQ (pref (branchOf z) k) : ℝ) - r| := by
        have h := abs_sub_le ((phiOrd q).1 : ℝ) (qQ (pref (branchOf z) k) : ℝ) r
        rw [abs_sub_comm ((phiOrd q).1 : ℝ) (qQ (pref (branchOf z) k) : ℝ)] at h
        exact h
      have h2ε : |((phiOrd q).1 : ℝ) - r| = 2 * ε := by dsimp only [ε]; ring
      linarith
    have hcl : IsClosed ((Set.range seq ∩ V) \ {q}) := (hfin.subset Set.sdiff_subset).isClosed
    have hnb : V ∩ ((Set.range seq ∩ V) \ {q})ᶜ ∈ nhds q :=
      (hVo.inter hcl.isOpen_compl).mem_nhds ⟨hqV, by simp⟩
    rcases (accPt_iff_nhds.mp hacc) _ hnb with ⟨u, ⟨⟨huV, huno⟩, huR⟩, hune⟩
    exact huno ⟨⟨huR, huV⟩, hune⟩
  · have hs : z ∈ S3 := by by_contra h'; exact hz h'
    exact not_accPt_of_finite (qx_finite_of_S3 hs) q

private lemma hyp4_real_and_onePoint (z : XSpace) :
    HasAtMostOneAccPt (((↑) : ℚ → ℝ) '' {q : ℚ | z ∈ closure (A_ex q)}) ∧
    HasAtMostOneAccPt (((↑) : ℝ → OnePoint ℝ) ''
      (((↑) : ℚ → ℝ) '' {q : ℚ | z ∈ closure (A_ex q)})) := by
  let Qz := {q : ℚ | z ∈ closure (A_ex q)}
  by_cases hz : z ∈ P3
  · have hqeq := qx_eq_branch_of_P3 hz
    let seq : ℕ → ℚ := fun k =>
      phiOrd.symm ⟨qQ (pref (branchOf z) k), pref (branchOf z) k, rfl⟩
    have hnot_two_real : ∀ x₁ x₂ : ℝ, x₁ < x₂ →
        AccPt x₁ (Filter.principal (((↑) : ℚ → ℝ) '' Qz)) →
        AccPt x₂ (Filter.principal (((↑) : ℚ → ℝ) '' Qz)) → False := by
      intro x₁ x₂ hlt h1 h2
      rcases exists_rat_btwn hlt with ⟨u, hu1, hu2⟩
      rcases lt_or_gt_of_ne (rBranch_irrational (branchOf z) (phiOrd u).1).symm with hlu | hgu
      · rcases branch_cut_lt hlu with ⟨K, hK⟩
        have hfin : ((((↑) : ℚ → ℝ) '' Qz) ∩ Set.Iio (u : ℝ)).Finite := by
          refine ((Set.finite_lt_nat K).image (fun k : ℕ => (seq k : ℝ))).subset ?_
          rintro _ ⟨⟨q, hq, rfl⟩, hqu⟩
          change q ∈ {q : ℚ | z ∈ closure (A_ex q)} at hq
          rw [hqeq] at hq; rcases hq with ⟨k, rfl⟩
          refine ⟨k, ?_, rfl⟩
          by_contra hge
          have hkge : K ≤ k := by change ¬ k < K at hge; omega
          have : u < seq k := hK k hkge
          have : (u : ℝ) < (seq k : ℝ) := by exact_mod_cast this
          linarith [Set.mem_Iio.mp hqu]
        have hcl : IsClosed (((((↑) : ℚ → ℝ) '' Qz) ∩ Set.Iio (u : ℝ)) \ {x₁}) :=
          (hfin.subset Set.sdiff_subset).isClosed
        have hmem : Set.Iio (u : ℝ) ∩ (((((↑) : ℚ → ℝ) '' Qz) ∩ Set.Iio (u : ℝ)) \ {x₁})ᶜ ∈
            nhds x₁ :=
          (isOpen_Iio.inter hcl.isOpen_compl).mem_nhds ⟨hu1, by simp⟩
        rw [accPt_iff_nhds] at h1
        rcases h1 _ hmem with ⟨y, ⟨⟨hyu, hyno⟩, hyQ⟩, hyne⟩
        exact hyno ⟨⟨hyQ, hyu⟩, hyne⟩
      · rcases branch_cut_gt hgu with ⟨K, hK⟩
        have hfin : ((((↑) : ℚ → ℝ) '' Qz) ∩ Set.Ioi (u : ℝ)).Finite := by
          refine ((Set.finite_lt_nat K).image (fun k : ℕ => (seq k : ℝ))).subset ?_
          rintro _ ⟨⟨q, hq, rfl⟩, hqu⟩
          change q ∈ {q : ℚ | z ∈ closure (A_ex q)} at hq
          rw [hqeq] at hq; rcases hq with ⟨k, rfl⟩
          refine ⟨k, ?_, rfl⟩
          by_contra hge
          have hkge : K ≤ k := by change ¬ k < K at hge; omega
          have : seq k < u := hK k hkge
          have : (seq k : ℝ) < (u : ℝ) := by exact_mod_cast this
          linarith [Set.mem_Ioi.mp hqu]
        have hcl : IsClosed (((((↑) : ℚ → ℝ) '' Qz) ∩ Set.Ioi (u : ℝ)) \ {x₂}) :=
          (hfin.subset Set.sdiff_subset).isClosed
        have hmem : Set.Ioi (u : ℝ) ∩ (((((↑) : ℚ → ℝ) '' Qz) ∩ Set.Ioi (u : ℝ)) \ {x₂})ᶜ ∈
            nhds x₂ :=
          (isOpen_Ioi.inter hcl.isOpen_compl).mem_nhds ⟨hu2, by simp⟩
        rw [accPt_iff_nhds] at h2
        rcases h2 _ hmem with ⟨y, ⟨⟨hyu, hyno⟩, hyQ⟩, hyne⟩
        exact hyno ⟨⟨hyQ, hyu⟩, hyne⟩
    have hreal : HasAtMostOneAccPt (((↑) : ℚ → ℝ) '' Qz) := by
      intro x₁ hx₁ x₂ hx₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hnot_two_real x₁ x₂ hlt hx₁ hx₂
      · exact hnot_two_real x₂ x₁ hgt hx₂ hx₁
    have hnot_real_and_infty : ∀ x : ℝ,
        AccPt (OnePoint.some x : OnePoint ℝ)
          (Filter.principal (((↑) : ℝ → OnePoint ℝ) '' (((↑) : ℚ → ℝ) '' Qz))) →
        AccPt (OnePoint.infty : OnePoint ℝ)
          (Filter.principal (((↑) : ℝ → OnePoint ℝ) '' (((↑) : ℚ → ℝ) '' Qz))) → False := by
      intro x hx hinf
      have hxr : AccPt x (Filter.principal (((↑) : ℚ → ℝ) '' Qz)) := by
        rw [accPt_iff_nhds] at hx ⊢
        intro U hU
        have hU' : ((↑) : ℝ → OnePoint ℝ) '' U ∈ nhds (x : OnePoint ℝ) :=
          OnePoint.isOpenEmbedding_coe.map_nhds_eq x ▸ Filter.image_mem_map hU
        rcases hx _ hU' with ⟨_, ⟨⟨y, hyU, rfl⟩, ⟨r, hrQ, hre⟩⟩, hne⟩
        have hyr : r = y := OnePoint.coe_injective hre
        exact ⟨y, ⟨hyU, hyr ▸ hrQ⟩, fun h => hne (by rw [h])⟩
      rcases exists_rat_btwn (show x - 1 < x by linarith) with ⟨u₁, _, hu1⟩
      rcases exists_rat_btwn (show x < x + 1 by linarith) with ⟨u₂, hu2, _⟩
      have hlt1 : ((phiOrd u₁).1 : ℝ) < rBranch (branchOf z) := by
        rcases lt_or_gt_of_ne (rBranch_irrational (branchOf z) (phiOrd u₁).1).symm with h | h
        · exact h
        · exfalso
          rcases branch_cut_gt h with ⟨K, hK⟩
          have hfin : ((((↑) : ℚ → ℝ) '' Qz) ∩ Set.Ioi (u₁ : ℝ)).Finite := by
            refine ((Set.finite_lt_nat K).image (fun k : ℕ => (seq k : ℝ))).subset ?_
            rintro _ ⟨⟨q, hq, rfl⟩, hqu⟩
            change q ∈ {q : ℚ | z ∈ closure (A_ex q)} at hq
            rw [hqeq] at hq; rcases hq with ⟨k, rfl⟩
            refine ⟨k, ?_, rfl⟩
            by_contra hge
            have hkge : K ≤ k := by change ¬ k < K at hge; omega
            have : (seq k : ℝ) < (u₁ : ℝ) := by exact_mod_cast hK k hkge
            linarith [Set.mem_Ioi.mp hqu]
          have hcl : IsClosed (((((↑) : ℚ → ℝ) '' Qz) ∩ Set.Ioi (u₁ : ℝ)) \ {x}) :=
            (hfin.subset Set.sdiff_subset).isClosed
          have hmem : Set.Ioi (u₁ : ℝ) ∩ (((((↑) : ℚ → ℝ) '' Qz) ∩ Set.Ioi (u₁ : ℝ)) \ {x})ᶜ ∈
              nhds x :=
            (isOpen_Ioi.inter hcl.isOpen_compl).mem_nhds ⟨hu1, by simp⟩
          rcases (accPt_iff_nhds.mp hxr) _ hmem with ⟨y, ⟨⟨hyu, hyno⟩, hyQ⟩, hyne⟩
          exact hyno ⟨⟨hyQ, hyu⟩, hyne⟩
      have hgt2 : rBranch (branchOf z) < ((phiOrd u₂).1 : ℝ) := by
        rcases lt_or_gt_of_ne (rBranch_irrational (branchOf z) (phiOrd u₂).1).symm with h | h
        · exfalso
          rcases branch_cut_lt h with ⟨K, hK⟩
          have hfin : ((((↑) : ℚ → ℝ) '' Qz) ∩ Set.Iio (u₂ : ℝ)).Finite := by
            refine ((Set.finite_lt_nat K).image (fun k : ℕ => (seq k : ℝ))).subset ?_
            rintro _ ⟨⟨q, hq, rfl⟩, hqu⟩
            change q ∈ {q : ℚ | z ∈ closure (A_ex q)} at hq
            rw [hqeq] at hq; rcases hq with ⟨k, rfl⟩
            refine ⟨k, ?_, rfl⟩
            by_contra hge
            have hkge : K ≤ k := by change ¬ k < K at hge; omega
            have : (u₂ : ℝ) < (seq k : ℝ) := by exact_mod_cast hK k hkge
            linarith [Set.mem_Iio.mp hqu]
          have hcl : IsClosed (((((↑) : ℚ → ℝ) '' Qz) ∩ Set.Iio (u₂ : ℝ)) \ {x}) :=
            (hfin.subset Set.sdiff_subset).isClosed
          have hmem : Set.Iio (u₂ : ℝ) ∩ (((((↑) : ℚ → ℝ) '' Qz) ∩ Set.Iio (u₂ : ℝ)) \ {x})ᶜ ∈
              nhds x :=
            (isOpen_Iio.inter hcl.isOpen_compl).mem_nhds ⟨hu2, by simp⟩
          rcases (accPt_iff_nhds.mp hxr) _ hmem with ⟨y, ⟨⟨hyu, hyno⟩, hyQ⟩, hyne⟩
          exact hyno ⟨⟨hyQ, hyu⟩, hyne⟩
        · exact h
      rcases branch_cut_lt hlt1 with ⟨K₁, hK1⟩
      rcases branch_cut_gt hgt2 with ⟨K₂, hK2⟩
      let K := max K₁ K₂
      have hbdd : ∃ R : ℝ, ∀ k : ℕ, |(seq k : ℝ)| ≤ R := by
        let S : Finset ℝ := (Finset.range K).image (fun k => |(seq k : ℝ)|)
        let R := max (max |(u₁ : ℝ)| |(u₂ : ℝ)|) (if hS : S.Nonempty then S.max' hS else 0)
        refine ⟨R, fun k => ?_⟩
        by_cases hk : k < K
        · have hm : |(seq k : ℝ)| ∈ S := Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)
          have hneS : S.Nonempty := ⟨_, hm⟩
          calc |(seq k : ℝ)| ≤ S.max' hneS := Finset.le_max' S _ hm
            _ ≤ if hS : S.Nonempty then S.max' hS else 0 := by simp [hneS]
            _ ≤ R := le_max_right _ _
        · have h1 : (u₁ : ℝ) < (seq k : ℝ) := by exact_mod_cast hK1 k (by omega)
          have h2 : (seq k : ℝ) < (u₂ : ℝ) := by exact_mod_cast hK2 k (by omega)
          have habs : |(seq k : ℝ)| ≤ max |(u₁ : ℝ)| |(u₂ : ℝ)| := by
            rw [abs_le]
            exact ⟨by linarith [neg_abs_le (u₁ : ℝ), le_max_left |(u₁ : ℝ)| |(u₂ : ℝ)|],
              by linarith [le_abs_self (u₂ : ℝ), le_max_right |(u₁ : ℝ)| |(u₂ : ℝ)|]⟩
          exact habs.trans (le_max_left _ _)
      rcases hbdd with ⟨R, hR⟩
      have hcpt : IsCompact (Set.Icc (-R) R) := isCompact_Icc
      have hopen : IsOpen (((↑) : ℝ → OnePoint ℝ) '' Set.Icc (-R) R)ᶜ :=
        (hcpt.image OnePoint.continuous_coe).isClosed.isOpen_compl
      have hinf_mem : (((↑) : ℝ → OnePoint ℝ) '' Set.Icc (-R) R)ᶜ ∈
          nhds (OnePoint.infty : OnePoint ℝ) :=
        hopen.mem_nhds (by rintro ⟨r, _, hr⟩; exact OnePoint.coe_ne_infty r hr)
      rcases (accPt_iff_nhds.mp hinf) _ hinf_mem with ⟨_, ⟨hno, ⟨r, ⟨q, hq, rfl⟩, rfl⟩⟩, _⟩
      change q ∈ {q : ℚ | z ∈ closure (A_ex q)} at hq
      rw [hqeq] at hq; rcases hq with ⟨k, rfl⟩
      exact hno ⟨(seq k : ℝ), abs_le.mp (hR k), rfl⟩
    refine ⟨hreal, fun y₁ hy₁ y₂ hy₂ => ?_⟩
    cases y₁ with
    | infty =>
      cases y₂ with
      | infty => rfl
      | coe x₂ => exact (hnot_real_and_infty x₂ hy₂ hy₁).elim
    | coe x₁ =>
      cases y₂ with
      | infty => exact (hnot_real_and_infty x₁ hy₁ hy₂).elim
      | coe x₂ =>
        congr 1
        refine hreal ?_ ?_
        · change AccPt (x₁ : OnePoint ℝ) _ at hy₁
          change AccPt x₁ _
          rw [accPt_iff_nhds] at hy₁ ⊢
          intro U hU
          have hU' : ((↑) : ℝ → OnePoint ℝ) '' U ∈ nhds (x₁ : OnePoint ℝ) :=
            OnePoint.isOpenEmbedding_coe.map_nhds_eq x₁ ▸ Filter.image_mem_map hU
          rcases hy₁ _ hU' with ⟨_, ⟨⟨y, hyU, rfl⟩, ⟨r, hrQ, hre⟩⟩, hne⟩
          exact ⟨y, ⟨hyU, (OnePoint.coe_injective hre) ▸ hrQ⟩, fun h => hne (by rw [h])⟩
        · change AccPt (x₂ : OnePoint ℝ) _ at hy₂
          change AccPt x₂ _
          rw [accPt_iff_nhds] at hy₂ ⊢
          intro U hU
          have hU' : ((↑) : ℝ → OnePoint ℝ) '' U ∈ nhds (x₂ : OnePoint ℝ) :=
            OnePoint.isOpenEmbedding_coe.map_nhds_eq x₂ ▸ Filter.image_mem_map hU
          rcases hy₂ _ hU' with ⟨_, ⟨⟨y, hyU, rfl⟩, ⟨r, hrQ, hre⟩⟩, hne⟩
          exact ⟨y, ⟨hyU, (OnePoint.coe_injective hre) ▸ hrQ⟩, fun h => hne (by rw [h])⟩
  · have hs : z ∈ S3 := by by_contra h'; exact hz h'
    have hfin := qx_finite_of_S3 hs
    exact ⟨fun y hy => (not_accPt_of_finite (hfin.image _) y hy).elim,
      fun y hy => (not_accPt_of_finite ((hfin.image _).image _) y hy).elim⟩

/-! ## Section 6: `G_{δσ}`-completeness and non-`F_{σδ}`-ness of `S₃` -/

private def cyl (s : List Bool) : Set (ℕ → Bool) :=
  {y | ∀ (i : ℕ) (hi : i < s.length), y i = s.get ⟨i, hi⟩}

private def prefB (y : ℕ → Bool) (m : ℕ) : List Bool :=
  List.ofFn (fun i : Fin m => y i)

private lemma mem_cyl_prefB (y : ℕ → Bool) (m : ℕ) : y ∈ cyl (prefB y m) := by
  intro i hi
  simp [prefB]

private lemma isOpen_cyl (s : List Bool) : IsOpen (cyl s) := by
  have heq : cyl s = ⋂ i : Fin s.length, (fun y : ℕ → Bool => y i.1) ⁻¹' {s.get i} := by
    ext y; simp only [cyl, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun h i => h i.1 i.2, fun h i hi => h ⟨i, hi⟩⟩
  rw [heq]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_discrete {s.get i}).preimage (continuous_apply i.1)

private lemma exists_prefB_cyl_subset {U : Set (ℕ → Bool)} (hU : IsOpen U)
    {y : ℕ → Bool} (hy : y ∈ U) : ∃ m : ℕ, cyl (prefB y m) ⊆ U := by
  rw [isOpen_pi_iff] at hU
  rcases hU y hy with ⟨I, V, hV, hIU⟩
  refine ⟨I.sup id + 1, fun w hw => hIU fun i hi => ?_⟩
  have hlt : i < (prefB y (I.sup id + 1)).length := by
    rw [prefB, List.length_ofFn]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hwi := hw i hlt
  simp only [prefB, List.get_eq_getElem, List.getElem_ofFn] at hwi
  rw [hwi]; exact (hV i hi).2

private lemma cyl_prefB_mono {y : ℕ → Bool} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    cyl (prefB y m₂) ⊆ cyl (prefB y m₁) := by
  intro w hw i hi
  have hi1 : i < m₁ := by simpa [prefB] using hi
  have hi2 : i < (prefB y m₂).length := by simp [prefB]; omega
  simpa [prefB] using hw i hi2

private lemma prefB_eq_of_eq_lt {y₁ y₂ : ℕ → Bool} {m : ℕ}
    (h : ∀ i < m, y₁ i = y₂ i) : prefB y₁ m = prefB y₂ m := by
  refine List.ext_get (by simp [prefB]) fun i h1 h2 => ?_
  have hi : i < m := by simpa [prefB] using h1
  simpa [prefB] using h i hi

private noncomputable def witnessCount (U : ℕ → Set (ℕ → Bool)) (y : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let k := witnessCount U y n
    @ite ℕ (cyl (prefB y (n + 1)) ⊆ U k) (Classical.propDecidable _) (k + 1) k

private lemma witnessCount_mono (U : ℕ → Set (ℕ → Bool)) (y : ℕ → Bool) (n : ℕ) :
    witnessCount U y n ≤ witnessCount U y (n + 1) := by
  simp only [witnessCount]; split_ifs <;> omega

private lemma witnessCount_mono_le (U : ℕ → Set (ℕ → Bool)) (y : ℕ → Bool) {m n : ℕ} (h : m ≤ n) :
    witnessCount U y m ≤ witnessCount U y n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; exact le_rfl
  | succ k ih =>
    rcases Nat.le_succ_iff.mp h with hle | rfl
    · exact (ih hle).trans (witnessCount_mono U y k)
    · exact le_rfl

private lemma witnessCount_depends (U : ℕ → Set (ℕ → Bool)) {y₁ y₂ : ℕ → Bool} (n : ℕ)
    (h : ∀ i < n, y₁ i = y₂ i) : witnessCount U y₁ n = witnessCount U y₂ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hk := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have hp := prefB_eq_of_eq_lt h
    dsimp only [witnessCount]; rw [hk, hp]

private lemma S3_wadge_complete (E : Set (ℕ → Bool)) (hE : IsGδσSet E) :
    ∃ f : (ℕ → Bool) → XSpace, Continuous f ∧ f ⁻¹' S3 = E := by
  rcases hE with ⟨G, hG, rfl⟩
  choose U hUo hUeq using hG
  let f : (ℕ → Bool) → XSpace := fun y a n =>
    if witnessCount (U a) y n < witnessCount (U a) y (n + 1) then true else false
  refine ⟨f, ?_, ?_⟩
  · refine continuous_pi fun a => continuous_pi fun n => ?_
    rw [continuous_discrete_rng]
    intro b
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hsub : cyl (prefB y (n + 1)) ⊆ {w | f w a n = b} := by
      intro w hw
      have heq : ∀ i < n + 1, w i = y i := fun i hi => by
        have hi' : i < (prefB y (n + 1)).length := by rw [prefB, List.length_ofFn]; exact hi
        have hwi := hw i hi'
        simp only [prefB, List.get_eq_getElem, List.getElem_ofFn] at hwi
        exact hwi
      have h1 := witnessCount_depends (U a) n fun i hi => heq i (Nat.lt_succ_of_lt hi)
      have h2 := witnessCount_depends (U a) (n + 1) heq
      have hfw : f w a n = f y a n := by simp [f, h1, h2]
      change f w a n = b
      rw [hfw]; exact hy
    exact Filter.mem_of_superset ((isOpen_cyl _).mem_nhds (mem_cyl_prefB y _)) hsub
  · ext y; simp only [Set.mem_preimage, S3, Set.mem_ofPred_eq, infRow, Set.mem_iUnion]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rw [hUeq a, Set.mem_iInter]
      intro k
      have hgrow : ∀ b : ℕ, ∃ n, b ≤ witnessCount (U a) y n := by
        intro b; induction b with
        | zero => exact ⟨0, Nat.zero_le _⟩
        | succ m ih =>
          rcases ih with ⟨n0, hn0⟩
          rcases ha n0 with ⟨n, hn, htrue⟩
          have hlt : witnessCount (U a) y n < witnessCount (U a) y (n + 1) := by
            by_contra hle; simp [f, hle] at htrue
          have := witnessCount_mono_le (U a) y hn
          exact ⟨n + 1, by omega⟩
      rcases hgrow (k + 1) with ⟨N, hN⟩
      have hhit : ∃ n, witnessCount (U a) y n = k ∧
          witnessCount (U a) y (n + 1) = k + 1 := by
        induction N with
        | zero => simp [witnessCount] at hN
        | succ m ih =>
          by_cases hm : k + 1 ≤ witnessCount (U a) y m
          · exact ih hm
          · have hstep : witnessCount (U a) y (m + 1) ≤ witnessCount (U a) y m + 1 := by
              simp only [witnessCount]; split_ifs <;> omega
            exact ⟨m, by omega, by omega⟩
      rcases hhit with ⟨n, hn1, hn2⟩
      have hsub : cyl (prefB y (n + 1)) ⊆ U a k := by
        by_contra hnot
        have : witnessCount (U a) y (n + 1) = witnessCount (U a) y n := by
          dsimp only [witnessCount]; rw [hn1, if_neg hnot]
        omega
      exact hsub (mem_cyl_prefB y (n + 1))
    · rintro ⟨a, ha⟩
      rw [hUeq a, Set.mem_iInter] at ha
      refine ⟨a, fun N => ?_⟩
      let k := witnessCount (U a) y N
      rcases exists_prefB_cyl_subset (hUo a k) (ha k) with ⟨m, hm⟩
      let M := max N m
      have hlt : k < witnessCount (U a) y (M + 1) := by
        by_cases hM : k < witnessCount (U a) y M
        · exact lt_of_lt_of_le hM (witnessCount_mono _ _ M)
        · have heq : witnessCount (U a) y M = k :=
            le_antisymm (not_lt.mp hM) (witnessCount_mono_le (U a) y (le_max_left N m))
          have hsub : cyl (prefB y (M + 1)) ⊆ U a k :=
            Set.Subset.trans (cyl_prefB_mono (by omega : m ≤ M + 1)) hm
          dsimp only [witnessCount]; rw [heq, if_pos hsub]; omega
      have hex : ∃ n, N ≤ n ∧ witnessCount (U a) y n < witnessCount (U a) y (n + 1) := by
        by_contra hno
        have hconst : ∀ t, witnessCount (U a) y (N + t) = k := by
          intro t; induction t with
          | zero => simp [k]
          | succ s ih =>
            have hle := witnessCount_mono (U a) y (N + s)
            have hnotlt : ¬ witnessCount (U a) y (N + s) <
                witnessCount (U a) y (N + s + 1) := fun h => hno ⟨N + s, by omega, h⟩
            rw [show N + (s + 1) = N + s + 1 by omega]
            omega
        have := hconst (M + 1 - N)
        rw [show N + (M + 1 - N) = M + 1 by omega] at this
        omega
      rcases hex with ⟨n, hn, hinc⟩
      exact ⟨n, hn, by simp [f, hinc]⟩

private lemma exists_gds_not_fsd : ∃ E : Set (ℕ → Bool), IsGδσSet E ∧ ¬ IsFσδSet E := by
  let listCode : List Bool → ℕ := fun s =>
    s.foldr (fun b acc => 2 * acc + cond b 2 1) 0
  have hlist_inj : Function.Injective listCode := by
    intro s₁ s₂ h
    induction s₁ generalizing s₂ with
    | nil =>
      cases s₂ with
      | nil => rfl
      | cons b t =>
        simp only [listCode, List.foldr_nil, List.foldr_cons] at h
        cases b
        · change 0 = 2 * listCode t + 1 at h; omega
        · change 0 = 2 * listCode t + 2 at h; omega
    | cons b₁ t₁ ih =>
      cases s₂ with
      | nil =>
        simp only [listCode, List.foldr_nil, List.foldr_cons] at h
        cases b₁
        · change 2 * listCode t₁ + 1 = 0 at h; omega
        · change 2 * listCode t₁ + 2 = 0 at h; omega
      | cons b₂ t₂ =>
        simp only [listCode, List.foldr_cons] at h
        cases b₁ <;> cases b₂
        · congr 1; exact ih (by change 2 * listCode t₁ + 1 = 2 * listCode t₂ + 1 at h; omega)
        · change 2 * listCode t₁ + 1 = 2 * listCode t₂ + 2 at h; omega
        · change 2 * listCode t₁ + 2 = 2 * listCode t₂ + 1 at h; omega
        · congr 1; exact ih (by change 2 * listCode t₁ + 2 = 2 * listCode t₂ + 2 at h; omega)
  let enc : ℕ × ℕ × List Bool → ℕ := fun p => Nat.pair p.1 (Nat.pair p.2.1 (listCode p.2.2))
  have henc_inj : Function.Injective enc := by
    intro ⟨a₁, b₁, s₁⟩ ⟨a₂, b₂, s₂⟩ h
    have h1 := congrArg (fun n => (Nat.unpair n).1) h
    have h2 := congrArg (fun n => (Nat.unpair n).2) h
    simp only [enc, Nat.unpair_pair] at h1 h2
    have h2a := congrArg (fun n => (Nat.unpair n).1) h2
    have h2b := congrArg (fun n => (Nat.unpair n).2) h2
    simp only [Nat.unpair_pair] at h2a h2b
    subst h1; subst h2a
    exact congrArg (fun s => (a₁, b₁, s)) (hlist_inj h2b)
  let diag : Set (ℕ → Bool) :=
    ⋃ a : ℕ, ⋂ b : ℕ, ⋃ s : List Bool,
      ((fun y : ℕ → Bool => y (enc (a, b, s))) ⁻¹' {true}) ∩ cyl s
  have hdiag_gds : IsGδσSet diag := by
    refine ⟨fun a => ⋂ b : ℕ, ⋃ s : List Bool,
      ((fun y : ℕ → Bool => y (enc (a, b, s))) ⁻¹' {true}) ∩ cyl s, fun a => ?_, rfl⟩
    refine ⟨fun b => ⋃ s : List Bool,
      ((fun y : ℕ → Bool => y (enc (a, b, s))) ⁻¹' {true}) ∩ cyl s, fun b => ?_, rfl⟩
    exact isOpen_iUnion fun s =>
      ((isOpen_discrete {true}).preimage (continuous_apply (enc (a, b, s)))).inter (isOpen_cyl s)
  refine ⟨diag, hdiag_gds, fun hfsd => ?_⟩
  have hcompl_gds : IsGδσSet diagᶜ := isFσδSet_iff_compl_isGδσSet.mp hfsd
  rcases hcompl_gds with ⟨G, hG, hGeq⟩
  choose U hUo hUeq using hG
  let c : ℕ → Bool := fun n =>
    @ite Bool (∃ a b s, enc (a, b, s) = n ∧ cyl s ⊆ U a b) (Classical.propDecidable _) true false
  have hmem_iff : ∀ y : ℕ → Bool, y ∈ diagᶜ ↔
      ∃ a : ℕ, ∀ b : ℕ, ∃ s : List Bool, c (enc (a, b, s)) = true ∧ y ∈ cyl s := by
    intro y
    rw [hGeq]
    simp only [Set.mem_iUnion]
    refine exists_congr fun a => ?_
    rw [hUeq a, Set.mem_iInter]
    refine forall_congr' fun b => ?_
    constructor
    · intro hy
      rcases exists_prefB_cyl_subset (hUo a b) hy with ⟨m, hm⟩
      refine ⟨prefB y m, ?_, mem_cyl_prefB y m⟩
      dsimp only [c]
      rw [if_pos ⟨a, b, prefB y m, rfl, hm⟩]
    · rintro ⟨s, hcs, hys⟩
      dsimp only [c] at hcs
      have hex : ∃ a' b' s', enc (a', b', s') = enc (a, b, s) ∧ cyl s' ⊆ U a' b' := by
        by_contra hnot; rw [if_neg hnot] at hcs; exact Bool.noConfusion hcs
      rcases hex with ⟨a', b', s', heq, hsub⟩
      have hp := henc_inj heq
      cases hp
      exact hsub hys
  have hself : c ∈ diag ↔ c ∈ diagᶜ := by
    rw [hmem_iff c]
    simp [diag]
  by_cases hc : c ∈ diag
  · exact (hself.mp hc) hc
  · exact hc (hself.mpr hc)

private lemma not_isFσδSet_S3 : ¬ IsFσδSet S3 := by
  intro hfsd
  rcases exists_gds_not_fsd with ⟨E, hEgds, hEnfsd⟩
  rcases S3_wadge_complete E hEgds with ⟨f, hf, hfeq⟩
  exact hEnfsd (hfeq ▸ isFσδSet_preimage hf hfsd)

/-! ## Section 7: Final assembly -/

private lemma main_proved :
    (∀ {X : Type*} [TopologicalSpace X] (A : ℚ → Set X),
      (∀ K : Set ℚ, IsCompact K → IsGδSet (⋃ q ∈ K, A q)) →
        IsGδσSet (⋃ q : ℚ, A q)) ∧
    (∃ (X : Type) (_ : TopologicalSpace X),
      CompactSpace X ∧ TopologicalSpace.MetrizableSpace X ∧
      ∃ A : ℚ → Set X,
        (∀ q : ℚ, (A q).Nonempty) ∧
        SatisfiesAllHypotheses A ∧
        (∀ x : X, ∀ q : ℚ, ¬ AccPt q (Filter.principal {r : ℚ | x ∈ closure (A r)})) ∧
        IsGδσSet (⋃ q : ℚ, A q) ∧
        ¬ IsFσδSet (⋃ q : ℚ, A q) ∧
        (∀ E : Set (ℕ → Bool), IsGδσSet E →
          ∃ f : (ℕ → Bool) → X, Continuous f ∧ f ⁻¹' (⋃ q : ℚ, A q) = E)) := by
  refine ⟨fun A hK => part1_upper_bound A hK, ?_⟩
  refine ⟨XSpace, inferInstance, inferInstance, inferInstance, A_ex, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q; exact GSet_nonempty (sigmaOfQ q)
  · refine ⟨?_, hyp1_compact, hyp2_discrete, hyp3_polish, ?_, ?_, ?_⟩
    · intro p q hpq
      exact GSet_pairwise_disjoint fun heq => hpq (sigmaOfQ_bijective.1 heq)
    · intro z q hq; exact (hyp4_no_accPt_rat z q hq).elim
    · intro z; exact (hyp4_real_and_onePoint z).1
    · intro z; exact (hyp4_real_and_onePoint z).2
  · exact hyp4_no_accPt_rat
  · exact part1_upper_bound A_ex hyp1_compact
  · have heq : (⋃ q : ℚ, A_ex q) = S3 := by
      rw [← iUnion_GSet_eq_S3]
      ext z; simp only [Set.mem_iUnion, A_ex]
      exact ⟨fun ⟨q, hq⟩ => ⟨sigmaOfQ q, hq⟩, fun ⟨σ, hσ⟩ => by
        rcases sigmaOfQ_bijective.2 σ with ⟨q, rfl⟩; exact ⟨q, hσ⟩⟩
    rw [heq]; exact not_isFσδSet_S3
  · intro E hE
    have heq : (⋃ q : ℚ, A_ex q) = S3 := by
      rw [← iUnion_GSet_eq_S3]
      ext z; simp only [Set.mem_iUnion, A_ex]
      exact ⟨fun ⟨q, hq⟩ => ⟨sigmaOfQ q, hq⟩, fun ⟨σ, hσ⟩ => by
        rcases sigmaOfQ_bijective.2 σ with ⟨q, rfl⟩; exact ⟨q, hσ⟩⟩
    rw [heq]; exact S3_wadge_complete E hE

end OMA.S_mo_380999

theorem OMA.solution : type_of% @OMA.S_mo_380999.main :=
  OMA.S_mo_380999.main_proved
