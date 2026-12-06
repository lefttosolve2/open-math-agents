import OMAStatements.S_arxiv_2208_03156

namespace OMA.P_arxiv_2208_03156

open OMA.S_arxiv_2208_03156
open FirstOrder FirstOrder.Language Filter

private noncomputable abbrev U : Ultrafilter ℕ := hyperfilter ℕ
private noncomputable abbrev N : Type := Filter.Germ (U : Filter ℕ) ℕ

private noncomputable abbrev ultStruct : arithmetic.Structure N where
  funMap
    | .zero, _ => (0 : N)
    | .one, _ => (1 : N)
    | .add, v => v 0 + v 1
    | .mul, v => v 0 * v 1
  RelMap
    | .lt, v =>
      Quotient.liftOn₂ (v 0) (v 1) (fun f g => ∀ᶠ k in (U : Filter ℕ), f k < g k)
        (fun f₁ g₁ f₂ g₂ hf hg => propext (by
          constructor
          · intro h
            filter_upwards [hf, hg, h] with k hfk hgk hlt
            rwa [← hfk, ← hgk]
          · intro h
            filter_upwards [hf, hg, h] with k hfk hgk hlt
            rwa [hfk, hgk]))

private lemma realize_term_ult {α : Type*} (t : arithmetic.Term α) (v : α → ℕ → ℕ) :
    @Term.realize arithmetic N ultStruct α (fun a => (v a : N)) t =
      ((fun k => Term.realize (L := arithmetic) (fun a => v a k) t) : N) := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    cases f with
    | zero => rfl
    | one => rfl
    | add =>
      change @Term.realize arithmetic N ultStruct α (fun a => (v a : N)) (ts 0) +
          @Term.realize arithmetic N ultStruct α (fun a => (v a : N)) (ts 1) = _
      rw [ih 0, ih 1]
      rfl
    | mul =>
      change @Term.realize arithmetic N ultStruct α (fun a => (v a : N)) (ts 0) *
          @Term.realize arithmetic N ultStruct α (fun a => (v a : N)) (ts 1) = _
      rw [ih 0, ih 1]
      rfl

private lemma los_theorem {α : Type*} :
    ∀ {m : ℕ} (φ : arithmetic.BoundedFormula α m) (v : α → ℕ → ℕ) (xs : Fin m → ℕ → ℕ),
      @BoundedFormula.Realize arithmetic N ultStruct α m φ
        (fun a => (v a : N)) (fun i => (xs i : N)) ↔
      ∀ᶠ k in (U : Filter ℕ),
        BoundedFormula.Realize (L := arithmetic) φ (fun a => v a k) (fun i => xs i k)
  | _, .falsum, _, _ => by
    change False ↔ ∀ᶠ k in (U : Filter ℕ), False
    simp only [false_iff]
    intro h
    exact U.empty_notMem h
  | _, .equal t₁ t₂, v, xs => by
    change @Term.realize arithmetic N ultStruct _ (Sum.elim (fun a => (v a : N)) (fun i => (xs i : N))) t₁ =
        @Term.realize arithmetic N ultStruct _ (Sum.elim (fun a => (v a : N)) (fun i => (xs i : N))) t₂ ↔
      ∀ᶠ k in (U : Filter ℕ),
        Term.realize (L := arithmetic) (Sum.elim (fun a => v a k) (fun i => xs i k)) t₁ =
        Term.realize (L := arithmetic) (Sum.elim (fun a => v a k) (fun i => xs i k)) t₂
    have hsum : Sum.elim (fun a => (v a : N)) (fun i => (xs i : N)) =
        fun z => ((Sum.elim v xs z : ℕ → ℕ) : N) := by
      ext z; cases z <;> rfl
    have hsum_k : ∀ k : ℕ, (fun a => Sum.elim v xs a k) =
        Sum.elim (fun a => v a k) (fun i => xs i k) := fun k => by
      ext z; cases z <;> rfl
    rw [hsum, realize_term_ult t₁, realize_term_ult t₂]
    simp_rw [hsum_k]
    exact Filter.Germ.coe_eq
  | _, .rel r ts, v, xs => by
    change ultStruct.RelMap r
        (fun i => @Term.realize arithmetic N ultStruct _
          (Sum.elim (fun a => (v a : N)) (fun i => (xs i : N))) (ts i)) ↔
      ∀ᶠ k in (U : Filter ℕ),
        FirstOrder.Language.Structure.RelMap r
          (fun i => Term.realize (L := arithmetic)
            (Sum.elim (fun a => v a k) (fun i => xs i k)) (ts i))
    have hsum : Sum.elim (fun a => (v a : N)) (fun i => (xs i : N)) =
        fun z => ((Sum.elim v xs z : ℕ → ℕ) : N) := by
      ext z; cases z <;> rfl
    have hsum_k : ∀ k : ℕ, (fun a => Sum.elim v xs a k) =
        Sum.elim (fun a => v a k) (fun i => xs i k) := fun k => by
      ext z; cases z <;> rfl
    cases r with
    | lt =>
      have h0 : @Term.realize arithmetic N ultStruct _ (Sum.elim (fun a => (v a : N)) (fun i => (xs i : N))) (ts 0) =
          ((fun k => Term.realize (L := arithmetic) (Sum.elim (fun a => v a k) (fun i => xs i k)) (ts 0)) : N) := by
        rw [hsum, realize_term_ult (ts 0)]
        simp_rw [hsum_k]
      have h1 : @Term.realize arithmetic N ultStruct _ (Sum.elim (fun a => (v a : N)) (fun i => (xs i : N))) (ts 1) =
          ((fun k => Term.realize (L := arithmetic) (Sum.elim (fun a => v a k) (fun i => xs i k)) (ts 1)) : N) := by
        rw [hsum, realize_term_ult (ts 1)]
        simp_rw [hsum_k]
      change Quotient.liftOn₂
          (@Term.realize arithmetic N ultStruct _ (Sum.elim (fun a => (v a : N)) (fun i => (xs i : N))) (ts 0))
          (@Term.realize arithmetic N ultStruct _ (Sum.elim (fun a => (v a : N)) (fun i => (xs i : N))) (ts 1))
          (fun f g => ∀ᶠ k in (U : Filter ℕ), f k < g k) _ ↔ _
      rw [h0, h1]
      rfl
  | _, .imp φ₁ φ₂, v, xs => by
    simp only [BoundedFormula.realize_imp, los_theorem φ₁, los_theorem φ₂]
    constructor
    · intro h
      by_cases h1 : ∀ᶠ k in (U : Filter ℕ),
          BoundedFormula.Realize (L := arithmetic) φ₁ (fun a => v a k) (fun i => xs i k)
      · filter_upwards [h h1] with k hk _
        exact hk
      · have hnot : ∀ᶠ k in (U : Filter ℕ),
            ¬ BoundedFormula.Realize (L := arithmetic) φ₁ (fun a => v a k) (fun i => xs i k) :=
          U.eventually_not.mpr h1
        filter_upwards [hnot] with k hk hφ₁
        exact (hk hφ₁).elim
    · intro h h1
      filter_upwards [h, h1] with k hk hφ₁
      exact hk hφ₁
  | _, .all φ, v, xs => by
    simp only [BoundedFormula.realize_all]
    constructor
    · intro hall
      by_contra hnot
      have hex : ∀ᶠ k in (U : Filter ℕ),
          ∃ a : ℕ, ¬ BoundedFormula.Realize (L := arithmetic) φ
            (fun a => v a k) (Fin.snoc (fun i => xs i k) a) := by
        have := U.eventually_not.mpr hnot
        filter_upwards [this] with k hk
        push Not at hk
        exact hk
      classical
      let f : ℕ → ℕ := fun k =>
        if h : ∃ a : ℕ, ¬ BoundedFormula.Realize (L := arithmetic) φ
            (fun a => v a k) (Fin.snoc (fun i => xs i k) a)
        then h.choose else 0
      have hsnoc : Fin.snoc (fun i => (xs i : N)) (f : N) =
          fun j => (Fin.snoc (α := fun _ => ℕ → ℕ) xs f j : N) := by
        ext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp
        · simp
      have hreal := hall (f : N)
      rw [hsnoc, los_theorem φ] at hreal
      have hfalse : ∀ᶠ k in (U : Filter ℕ), False := by
        filter_upwards [hex, hreal] with k hk hok
        have hspec : ¬ BoundedFormula.Realize (L := arithmetic) φ
            (fun a => v a k) (Fin.snoc (fun i => xs i k) (f k)) := by
          simp only [f, dif_pos hk]
          exact hk.choose_spec
        have hsnoc_k : (fun j => Fin.snoc (α := fun _ => ℕ → ℕ) xs f j k) =
            Fin.snoc (fun i => xs i k) (f k) := by
          ext j
          refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
        rw [hsnoc_k] at hok
        exact hspec hok
      exact U.empty_notMem hfalse
    · intro hev x
      induction x using Filter.Germ.inductionOn with
      | h f =>
        have hsnoc : Fin.snoc (fun i => (xs i : N)) (f : N) =
            fun j => (Fin.snoc (α := fun _ => ℕ → ℕ) xs f j : N) := by
          ext j
          refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
        rw [hsnoc, los_theorem φ]
        filter_upwards [hev] with k hk
        have hsnoc_k : (fun j => Fin.snoc (α := fun _ => ℕ → ℕ) xs f j k) =
            Fin.snoc (fun i => xs i k) (f k) := by
          ext j
          refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
        rw [hsnoc_k]
        exact hk (f k)

theorem solution : type_of% @OMA.S_arxiv_2208_03156.main := by
  let _ : arithmetic.Structure N := ultStruct
  let e : @ElementaryEmbedding arithmetic ℕ N _ ultStruct :=
    { toFun := fun n => ((fun _ : ℕ => n) : N)
      map_formula' := fun {m} φ x => by
        have hlos := los_theorem (α := Fin m) φ (fun i _ => x i) Fin.elim0
        have helim : (fun i : Fin 0 => ((Fin.elim0 i : ℕ → ℕ) : N)) = Fin.elim0 := by
          ext i; exact i.elim0
        have helim2 : ∀ k : ℕ, (fun i : Fin 0 => (Fin.elim0 i : ℕ → ℕ) k) = Fin.elim0 := by
          intro k; ext i; exact i.elim0
        simp only [Formula.Realize]
        simp only [helim, helim2] at hlos
        exact hlos.trans Filter.eventually_const }
  refine ⟨N, ultStruct, e, ?_, ?_⟩
  · -- Not surjective: the diagonal germ (fun k => k) is not in range e
    intro hsurj
    rcases hsurj ((fun k : ℕ => k) : N) with ⟨n, hn⟩
    change ((fun _ : ℕ => n) : N) = ((fun k : ℕ => k) : N) at hn
    have heq : ∀ᶠ k in (U : Filter ℕ), n = k := Filter.Germ.coe_eq.mp hn
    have hgt : ∀ᶠ k in (U : Filter ℕ), n < k :=
      le_trans hyperfilter_le_cofinite Nat.cofinite_eq_atTop.le (Filter.eventually_gt_atTop n)
    have hfalse : ∀ᶠ k in (U : Filter ℕ), False := by
      filter_upwards [heq, hgt] with k h1 h2
      omega
    exact U.empty_notMem hfalse
  · -- End extension: any z ∉ range e is above every e n
    intro z hz n
    induction z using Filter.Germ.inductionOn with
    | h f =>
      change ∀ᶠ k in (U : Filter ℕ), n < f k
      by_contra hnot
      have hle : ∀ᶠ k in (U : Filter ℕ), f k ≤ n := by
        have := U.eventually_not.mpr hnot
        filter_upwards [this] with k hk
        omega
      have hbi : ∀ (s : Finset ℕ), (⋃ m ∈ s, {k : ℕ | f k = m}) ∈ (U : Filter ℕ) →
          ∃ m ∈ s, {k : ℕ | f k = m} ∈ (U : Filter ℕ) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro h
          simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at h
          exact (U.empty_notMem h).elim
        | insert a s ha ih =>
          intro h
          have hunion : (⋃ m ∈ insert a s, {k : ℕ | f k = m}) =
              {k : ℕ | f k = a} ∪ ⋃ m ∈ s, {k : ℕ | f k = m} := by
            ext k; simp
          rw [hunion] at h
          have hu : {k : ℕ | f k = a} ∪ ⋃ m ∈ s, {k : ℕ | f k = m} ∈ U := h
          rw [Ultrafilter.union_mem_iff] at hu
          rcases hu with h1 | h2
          · exact ⟨a, Finset.mem_insert_self a s, h1⟩
          · rcases ih h2 with ⟨m, hm, hmf⟩
            exact ⟨m, Finset.mem_insert_of_mem hm, hmf⟩
      have hmem : (⋃ m ∈ Finset.range (n + 1), {k : ℕ | f k = m}) ∈ (U : Filter ℕ) := by
        filter_upwards [hle] with k hk
        simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
        exact ⟨f k, by omega, rfl⟩
      rcases hbi (Finset.range (n + 1)) hmem with ⟨m, _, hm⟩
      apply hz
      refine ⟨m, ?_⟩
      exact Filter.Germ.coe_eq.mpr (by
        filter_upwards [hm] with k hk
        exact hk.symm)

end OMA.P_arxiv_2208_03156

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_03156.main :=
  OMA.P_arxiv_2208_03156.solution
