import OMAStatements.S_arxiv_2208_03156

open FirstOrder FirstOrder.Language Filter

namespace OMA.S_arxiv_2208_03156

private noncomputable def U : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)

private abbrev UltraN : Type := Filter.Germ (U : Filter ℕ) ℕ

private lemma exists_rep (z : UltraN) : ∃ f : ℕ → ℕ, (f : UltraN) = z :=
  Filter.Germ.inductionOn z fun f => ⟨f, rfl⟩

private noncomputable def rep (z : UltraN) : ℕ → ℕ :=
  Classical.choose (exists_rep z)

private lemma coe_rep (z : UltraN) : ((rep z : ℕ → ℕ) : UltraN) = z :=
  Classical.choose_spec (exists_rep z)

private lemma rep_coe_eventually (f : ℕ → ℕ) : rep (f : UltraN) =ᶠ[(U : Filter ℕ)] f :=
  Filter.Germ.coe_eq.mp (coe_rep (f : UltraN))

private noncomputable instance ultraStruct : arithmetic.Structure UltraN where
  funMap
    | ArithmeticFunction.zero, _ => ((fun _ : ℕ => (0 : ℕ)) : UltraN)
    | ArithmeticFunction.one, _ => ((fun _ : ℕ => (1 : ℕ)) : UltraN)
    | ArithmeticFunction.add, v => ((fun k => rep (v 0) k + rep (v 1) k) : UltraN)
    | ArithmeticFunction.mul, v => ((fun k => rep (v 0) k * rep (v 1) k) : UltraN)
  RelMap
    | ArithmeticRelation.lt, v => ∀ᶠ k in (U : Filter ℕ), rep (v 0) k < rep (v 1) k

private lemma realize_term {β : Type*} (t : arithmetic.Term β) (v : β → ℕ → ℕ) :
    t.realize (fun b => ((v b : ℕ → ℕ) : UltraN)) =
      ((fun k => t.realize (fun b => v b k)) : UltraN) := by
  induction t with
  | var b => rfl
  | func f ts ih =>
    cases f with
    | zero => rfl
    | one => rfl
    | add =>
      change ((fun k =>
          rep (Term.realize (fun b => (v b : UltraN)) (ts 0)) k +
          rep (Term.realize (fun b => (v b : UltraN)) (ts 1)) k) : UltraN) =
        ((fun k =>
          Term.realize (fun b => v b k) (ts 0) +
          Term.realize (fun b => v b k) (ts 1)) : UltraN)
      rw [ih 0, ih 1, Filter.Germ.coe_eq]
      filter_upwards [rep_coe_eventually _, rep_coe_eventually _] with k h0 h1
      rw [h0, h1]
    | mul =>
      change ((fun k =>
          rep (Term.realize (fun b => (v b : UltraN)) (ts 0)) k *
          rep (Term.realize (fun b => (v b : UltraN)) (ts 1)) k) : UltraN) =
        ((fun k =>
          Term.realize (fun b => v b k) (ts 0) *
          Term.realize (fun b => v b k) (ts 1)) : UltraN)
      rw [ih 0, ih 1, Filter.Germ.coe_eq]
      filter_upwards [rep_coe_eventually _, rep_coe_eventually _] with k h0 h1
      rw [h0, h1]

private lemma los {α : Type*} :
    ∀ {n : ℕ} (φ : arithmetic.BoundedFormula α n) (v : α → ℕ → ℕ) (xs : Fin n → ℕ → ℕ),
      φ.Realize (fun a => (v a : UltraN)) (fun i => (xs i : UltraN)) ↔
        ∀ᶠ k in (U : Filter ℕ), φ.Realize (fun a => v a k) (fun i => xs i k) := by
  intro n φ
  induction φ with
  | falsum =>
    intro v xs
    simp only [BoundedFormula.Realize, Filter.eventually_false_iff_eq_bot]
    exact ⟨False.elim, fun h => U.neBot.ne h⟩
  | equal t₁ t₂ =>
    intro v xs
    simp only [BoundedFormula.Realize]
    have hsum : Sum.elim (fun a => (v a : UltraN)) (fun i => (xs i : UltraN)) =
        fun s => ((Sum.elim v xs s : ℕ → ℕ) : UltraN) := by
      funext s
      cases s <;> rfl
    rw [hsum, realize_term t₁, realize_term t₂, Filter.Germ.coe_eq]
    refine Filter.eventually_congr (Filter.Eventually.of_forall fun k => ?_)
    have hsumk : (fun s => (Sum.elim v xs s : ℕ → ℕ) k) =
        Sum.elim (fun a => v a k) (fun i => xs i k) := by
      funext s
      cases s <;> rfl
    dsimp only
    rw [hsumk]
  | rel R ts =>
    intro v xs
    cases R with
    | lt =>
      simp only [BoundedFormula.Realize]
      have hsum : Sum.elim (fun a => (v a : UltraN)) (fun i => (xs i : UltraN)) =
          fun s => ((Sum.elim v xs s : ℕ → ℕ) : UltraN) := by
        funext s
        cases s <;> rfl
      have hsumk : ∀ k, (fun s => (Sum.elim v xs s : ℕ → ℕ) k) =
          Sum.elim (fun a => v a k) (fun i => xs i k) := fun k => by
        funext s
        cases s <;> rfl
      change (∀ᶠ k in (U : Filter ℕ),
          rep (Term.realize (Sum.elim (fun a => (v a : UltraN)) (fun i => (xs i : UltraN))) (ts 0)) k <
          rep (Term.realize (Sum.elim (fun a => (v a : UltraN)) (fun i => (xs i : UltraN))) (ts 1)) k) ↔
        (∀ᶠ k in (U : Filter ℕ),
          Term.realize (Sum.elim (fun a => v a k) (fun i => xs i k)) (ts 0) <
          Term.realize (Sum.elim (fun a => v a k) (fun i => xs i k)) (ts 1))
      rw [hsum, realize_term (ts 0), realize_term (ts 1)]
      refine Filter.eventually_congr ?_
      filter_upwards [rep_coe_eventually _, rep_coe_eventually _] with k h0 h1
      rw [h0, h1, hsumk k]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro v xs
    simp only [BoundedFormula.Realize]
    rw [ih₁, ih₂]
    constructor
    · intro h
      by_cases h1 : ∀ᶠ k in (U : Filter ℕ), φ₁.Realize (fun a => v a k) (fun i => xs i k)
      · filter_upwards [h h1] with k hk _
        exact hk
      · have hn1 : ∀ᶠ k in (U : Filter ℕ), ¬ φ₁.Realize (fun a => v a k) (fun i => xs i k) :=
          Ultrafilter.eventually_not.mpr h1
        filter_upwards [hn1] with k hk h'
        exact (hk h').elim
    · intro h h1
      filter_upwards [h, h1] with k hk h1k
      exact hk h1k
  | all φ ih =>
    classical
    intro v xs
    simp only [BoundedFormula.Realize]
    constructor
    · intro hall
      by_contra hnot
      have hex : ∀ᶠ k in (U : Filter ℕ),
          ∃ x : ℕ, ¬ φ.Realize (fun a => v a k) (Fin.snoc (fun i => xs i k) x) := by
        have := Ultrafilter.eventually_not.mpr hnot
        filter_upwards [this] with k hk
        push Not at hk
        exact hk
      let f : ℕ → ℕ := fun k =>
        if h : ∃ x : ℕ, ¬ φ.Realize (fun a => v a k) (Fin.snoc (fun i => xs i k) x)
        then Classical.choose h else 0
      have hf_bad : ∀ᶠ k in (U : Filter ℕ),
          ¬ φ.Realize (fun a => v a k) (Fin.snoc (fun i => xs i k) (f k)) := by
        filter_upwards [hex] with k hk
        dsimp only [f]
        rw [dif_pos hk]
        exact Classical.choose_spec hk
      have hf_good : ∀ᶠ k in (U : Filter ℕ),
          φ.Realize (fun a => v a k) (Fin.snoc (fun i => xs i k) (f k)) := by
        have h1 := hall (f : UltraN)
        have hsnoc : Fin.snoc (fun i => (xs i : UltraN)) (f : UltraN) =
            fun i => ((Fin.snoc (α := fun _ => ℕ → ℕ) xs f i : ℕ → ℕ) : UltraN) := by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        rw [hsnoc, ih] at h1
        filter_upwards [h1] with k hk
        have hsnock : (fun i => Fin.snoc (α := fun _ => ℕ → ℕ) xs f i k) =
            Fin.snoc (fun i => xs i k) (f k) := by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        rwa [← hsnock]
      have hfalse : ∀ᶠ _k in (U : Filter ℕ), False := by
        filter_upwards [hf_good, hf_bad] with k hg hb
        exact hb hg
      exact U.neBot.ne (Filter.eventually_false_iff_eq_bot.mp hfalse)
    · intro hall z
      rcases exists_rep z with ⟨f, rfl⟩
      have hsnoc : Fin.snoc (fun i => (xs i : UltraN)) (f : UltraN) =
          fun i => ((Fin.snoc (α := fun _ => ℕ → ℕ) xs f i : ℕ → ℕ) : UltraN) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hsnoc, ih]
      filter_upwards [hall] with k hk
      have hsnock : (fun i => Fin.snoc (α := fun _ => ℕ → ℕ) xs f i k) =
          Fin.snoc (fun i => xs i k) (f k) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hsnock]
      exact hk (f k)

private lemma eventually_eq_of_le (f : ℕ → ℕ) :
    ∀ n : ℕ, (∀ᶠ k in (U : Filter ℕ), f k ≤ n) →
      ∃ m : ℕ, ∀ᶠ k in (U : Filter ℕ), f k = m := by
  intro n
  induction n with
  | zero =>
    intro h
    refine ⟨0, ?_⟩
    filter_upwards [h] with k hk
    omega
  | succ n ih =>
    intro h
    have hor : ∀ᶠ k in (U : Filter ℕ), f k ≤ n ∨ f k = n + 1 := by
      filter_upwards [h] with k hk
      omega
    rcases Ultrafilter.eventually_or.mp hor with hle | heq
    · exact ih hle
    · exact ⟨n + 1, heq⟩

end OMA.S_arxiv_2208_03156

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_03156.main := by
  let e : ℕ ↪ₑ[OMA.S_arxiv_2208_03156.arithmetic] OMA.S_arxiv_2208_03156.UltraN :=
    { toFun := fun n => ((fun _ : ℕ => n) : OMA.S_arxiv_2208_03156.UltraN)
      map_formula' := fun {n} φ x => by
        unfold Formula.Realize
        refine Iff.trans (Eq.to_iff ?_)
          ((OMA.S_arxiv_2208_03156.los φ (fun i _ => x i) Fin.elim0).trans ?_)
        · congr 1
          funext i
          exact Fin.elim0 i
        · refine (Filter.eventually_congr (Filter.Eventually.of_forall fun _k => Eq.to_iff ?_)).trans
            Filter.eventually_const
          congr 1
          funext i
          exact Fin.elim0 i }
  refine ⟨OMA.S_arxiv_2208_03156.UltraN, OMA.S_arxiv_2208_03156.ultraStruct, e, ?_, ?_⟩
  · intro hsurj
    let ω : OMA.S_arxiv_2208_03156.UltraN := ((fun k : ℕ => k) : OMA.S_arxiv_2208_03156.UltraN)
    rcases hsurj ω with ⟨n, hn⟩
    have hev : (fun _ : ℕ => n) =ᶠ[(OMA.S_arxiv_2208_03156.U : Filter ℕ)] (fun k : ℕ => k) :=
      Filter.Germ.coe_eq.mp hn
    have hgt : ∀ᶠ k in (OMA.S_arxiv_2208_03156.U : Filter ℕ), n < k :=
      Ultrafilter.of_le (atTop : Filter ℕ) (Filter.eventually_gt_atTop n)
    have hfalse : ∀ᶠ _k in (OMA.S_arxiv_2208_03156.U : Filter ℕ), False := by
      filter_upwards [hev, hgt] with k h1 h2
      omega
    exact OMA.S_arxiv_2208_03156.U.neBot.ne (Filter.eventually_false_iff_eq_bot.mp hfalse)
  · intro z hz n
    rcases OMA.S_arxiv_2208_03156.exists_rep z with ⟨f, rfl⟩
    change ∀ᶠ k in (OMA.S_arxiv_2208_03156.U : Filter ℕ),
      OMA.S_arxiv_2208_03156.rep (e n) k < OMA.S_arxiv_2208_03156.rep (f : OMA.S_arxiv_2208_03156.UltraN) k
    have hlt : ∀ᶠ k in (OMA.S_arxiv_2208_03156.U : Filter ℕ), n < f k := by
      by_contra hnot
      have hle : ∀ᶠ k in (OMA.S_arxiv_2208_03156.U : Filter ℕ), f k ≤ n := by
        have := Ultrafilter.eventually_not.mpr hnot
        filter_upwards [this] with k hk
        omega
      rcases OMA.S_arxiv_2208_03156.eventually_eq_of_le f n hle with ⟨m, hm⟩
      apply hz
      refine ⟨m, ?_⟩
      change ((fun _ : ℕ => m) : OMA.S_arxiv_2208_03156.UltraN) = (f : OMA.S_arxiv_2208_03156.UltraN)
      rw [Filter.Germ.coe_eq]
      filter_upwards [hm] with k hk
      exact hk.symm
    filter_upwards [hlt, OMA.S_arxiv_2208_03156.rep_coe_eventually (fun _ => n),
      OMA.S_arxiv_2208_03156.rep_coe_eventually f] with k h1 h2 h3
    change OMA.S_arxiv_2208_03156.rep ((fun _ : ℕ => n) : OMA.S_arxiv_2208_03156.UltraN) k <
      OMA.S_arxiv_2208_03156.rep (f : OMA.S_arxiv_2208_03156.UltraN) k
    rw [h2, h3]
    exact h1
