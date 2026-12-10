import OMAStatements.S_mo_471060

/-!
# Proof of MO 471060

For any closed second-order sentence `θ : Formula L 0 []`, consider the two-variable formula
`Φ_θ(u, v) := (u = v) ↔ θ`.

1. **Every `Φ_θ` is self-enforcing** (for both `tv = false` and `tv = true`, and over all
   variable partitions `P : Fin 2 → Bool`).
   Given nonempty `A ≤ B` with `A ◁^{FOL ∪ {Φ_θ}} B`, first deduce `A ≼^{FOL} B`.
   - If `A` is a singleton, `A ≼^{FOL} B` forces `B` to be a singleton, so `A.subtype` is an
     `L`-isomorphism `A ≃[L] B`, hence `A ⊨ θ ↔ B ⊨ θ` and `A ≼^{FOL ∪ {Φ_θ}} B`.
   - If `A` has two distinct elements `a ≠ b`, testing `Φ_θ` on the partition `(u; v)` with
     parameter `v = a` yields `A ⊨ θ ↔ B ⊨ θ` (since `u = a` witnesses `Φ_θ` if `B ⊨ θ`, and
     `u = b` witnesses `Φ_θ` if `B ⊨ ¬θ`). Thus `Φ_θ` agrees on `A` and `B` for every tuple,
     and every partition has a witness in `A` whenever it has one in `B`.
2. **`S₀` is self-enforcing**, and **`S∞` is the largest self-enforcing set**, with
   `S∞ = Set.univ` (since for every `φ`, `{φ, ¬φ}` together with negated existential closures
   over all variable subsets is a finite self-enforcing set containing `φ`).
3. **Expressive equivalence**: `LogicGen L S₀` contains `∀ u, Φ_θ(u, u)` (obtained from
   `⟨2, Φ_θ⟩ ∈ S₀` by reindexing both variables to `0` and quantifying with `allFO`), which is
   equivalent to `θ` on every nonempty `L`-structure `M`.
-/

universe u v w

namespace OMA.S_mo_471060

section Helpers

private def fNot {L : FirstOrder.Language.{v, w}} {n : ℕ} {Γ : List ℕ}
    (φ : Formula L n Γ) : Formula L n Γ :=
  .imp φ .falsum

private def fAnd {L : FirstOrder.Language.{v, w}} {n : ℕ} {Γ : List ℕ}
    (φ ψ : Formula L n Γ) : Formula L n Γ :=
  fNot (.imp φ (fNot ψ))

private def fIff {L : FirstOrder.Language.{v, w}} {n : ℕ} {Γ : List ℕ}
    (φ ψ : Formula L n Γ) : Formula L n Γ :=
  fAnd (.imp φ ψ) (.imp ψ φ)

private def fExFO {L : FirstOrder.Language.{v, w}} {n : ℕ} {Γ : List ℕ}
    (φ : Formula L (n + 1) Γ) : Formula L n Γ :=
  fNot (.allFO (fNot φ))

private lemma realize_fNot {L : FirstOrder.Language.{v, w}} {M : Type u} [L.Structure M]
    {n : ℕ} {Γ : List ℕ} (φ : Formula L n Γ) (xs : Fin n → M) (ρ : RelEnv M Γ) :
    (fNot φ).Realize xs ρ ↔ ¬ φ.Realize xs ρ := Iff.rfl

private lemma realize_fAnd {L : FirstOrder.Language.{v, w}} {M : Type u} [L.Structure M]
    {n : ℕ} {Γ : List ℕ} (φ ψ : Formula L n Γ) (xs : Fin n → M) (ρ : RelEnv M Γ) :
    (fAnd φ ψ).Realize xs ρ ↔ φ.Realize xs ρ ∧ ψ.Realize xs ρ := by
  simp only [fAnd, fNot, Formula.Realize]
  tauto

private lemma realize_fNot_nil {L : FirstOrder.Language.{v, w}} {M : Type u} [L.Structure M]
    {n : ℕ} (φ : Formula L n []) (xs : Fin n → M) :
    (fNot φ).Realize xs PUnit.unit ↔ ¬ φ.Realize xs PUnit.unit := Iff.rfl

private lemma realize_fAnd_nil {L : FirstOrder.Language.{v, w}} {M : Type u} [L.Structure M]
    {n : ℕ} (φ ψ : Formula L n []) (xs : Fin n → M) :
    (fAnd φ ψ).Realize xs PUnit.unit ↔ φ.Realize xs PUnit.unit ∧ ψ.Realize xs PUnit.unit := by
  simp only [fAnd, fNot, Formula.Realize]
  tauto

private lemma realize_fExFO_nil {L : FirstOrder.Language.{v, w}} {M : Type u} [L.Structure M]
    {n : ℕ} (φ : Formula L (n + 1) []) (xs : Fin n → M) :
    (fExFO φ).Realize xs PUnit.unit ↔ ∃ x : M, φ.Realize (Fin.snoc xs x) PUnit.unit := by
  simp only [fExFO, fNot, Formula.Realize]
  constructor
  · intro h; by_contra hn; exact h fun x hx => hn ⟨x, hx⟩
  · rintro ⟨x, hx⟩ h; exact h x hx

private lemma realize_fIff_nil {L : FirstOrder.Language.{v, w}} {M : Type u} [L.Structure M]
    {n : ℕ} (φ ψ : Formula L n []) (xs : Fin n → M) :
    (fIff φ ψ).Realize xs PUnit.unit ↔ (φ.Realize xs PUnit.unit ↔ ψ.Realize xs PUnit.unit) := by
  simp only [fIff, fAnd, fNot, Formula.Realize]
  tauto

private lemma isFO_fNot {L : FirstOrder.Language.{v, w}} {n : ℕ} {Γ : List ℕ}
    {φ : Formula L n Γ} (h : φ.IsFO) : (fNot φ).IsFO := ⟨h, trivial⟩

private lemma isFO_fAnd {L : FirstOrder.Language.{v, w}} {n : ℕ} {Γ : List ℕ}
    {φ ψ : Formula L n Γ} (hφ : φ.IsFO) (hψ : ψ.IsFO) : (fAnd φ ψ).IsFO :=
  ⟨⟨hφ, ⟨hψ, trivial⟩⟩, trivial⟩

private lemma isFO_fExFO {L : FirstOrder.Language.{v, w}} {n : ℕ} {Γ : List ℕ}
    {φ : Formula L (n + 1) Γ} (h : φ.IsFO) : (fExFO φ).IsFO := ⟨⟨h, trivial⟩, trivial⟩

private lemma term_realize_relabel {L : FirstOrder.Language.{v, w}} {M : Type u} [L.Structure M]
    {n m : ℕ} (f : Fin n → Fin m) (t : L.Term (Fin n)) (xs : Fin m → M) :
    (t.relabel f).realize xs = t.realize (xs ∘ f) := by
  induction t with
  | var i => rfl
  | func fn ts ih =>
    simp only [FirstOrder.Language.Term.relabel, FirstOrder.Language.Term.realize_func]
    congr 1
    funext j
    exact ih j

private lemma realize_relabel {L : FirstOrder.Language.{v, w}} {M : Type u} [L.Structure M]
    {n m : ℕ} {Γ : List ℕ} (f : Fin n → Fin m) (φ : Formula L n Γ)
    (xs : Fin m → M) (ρ : RelEnv M Γ) :
    (φ.relabel f).Realize xs ρ ↔ φ.Realize (xs ∘ f) ρ := by
  induction φ generalizing m with
  | falsum => rfl
  | equal t₁ t₂ => simp [Formula.relabel, Formula.Realize]
  | rel r ts => simp [Formula.relabel, Formula.Realize]
  | soRel i ts => simp [Formula.relabel, Formula.Realize]
  | imp φ ψ ih₁ ih₂ => simp [Formula.relabel, Formula.Realize, ih₁, ih₂]
  | allFO φ ih =>
    simp only [Formula.relabel, Formula.Realize]
    refine forall_congr' fun x => ?_
    rw [ih (liftVarMap f) (Fin.snoc xs x) ρ]
    have hcomp : Fin.snoc xs x ∘ liftVarMap f = Fin.snoc (xs ∘ f) x := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [liftVarMap]
      · intro j
        simp [liftVarMap]
    rw [hcomp]
  | allSO k φ ih =>
    simp only [Formula.relabel, Formula.Realize]
    exact forall_congr' fun R => ih f xs (R, ρ)

private lemma realize_relabel_nil {L : FirstOrder.Language.{v, w}} {M : Type u} [L.Structure M]
    {n m : ℕ} (f : Fin n → Fin m) (φ : Formula L n []) (xs : Fin m → M) :
    (φ.relabel f).Realize xs PUnit.unit ↔ φ.Realize (xs ∘ f) PUnit.unit :=
  realize_relabel f φ xs PUnit.unit

private lemma term_realize_equiv {L : FirstOrder.Language.{v, w}} {M N : Type u}
    [L.Structure M] [L.Structure N] (e : L.Equiv M N) {n : ℕ}
    (t : L.Term (Fin n)) (xs : Fin n → M) :
    t.realize (fun i => e (xs i)) = e (t.realize xs) := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    simp only [FirstOrder.Language.Term.realize_func]
    rw [show (fun i => (ts i).realize (fun j => e (xs j))) =
        fun i => e ((ts i).realize xs) from funext ih]
    exact (e.map_fun f _).symm

private def RelEnv.map {M N : Type u} (e : M ≃ N) :
    ∀ {Γ : List ℕ}, RelEnv M Γ → RelEnv N Γ
  | [], _ => PUnit.unit
  | _ :: _, (R, ρ) => (fun v => R (fun j => e.symm (v j)), RelEnv.map e ρ)

private lemma RelEnv.map_get {M N : Type u} (e : M ≃ N) :
    ∀ {Γ : List ℕ} (ρ : RelEnv M Γ) (i : Fin Γ.length) (v : Fin (Γ.get i) → N),
      (RelEnv.map e ρ).get i v ↔ ρ.get i (fun j => e.symm (v j))
  | _ :: _, (_, _), ⟨0, _⟩, _ => Iff.rfl
  | _ :: _, (_, ρ), ⟨i + 1, hi⟩, v => RelEnv.map_get e ρ ⟨i, Nat.lt_of_succ_lt_succ hi⟩ v

private lemma RelEnv.map_symm_map {M N : Type u} (e : M ≃ N) :
    ∀ {Γ : List ℕ} (ρ : RelEnv M Γ), RelEnv.map e.symm (RelEnv.map e ρ) = ρ
  | [], PUnit.unit => rfl
  | _ :: _, (R, ρ) => by
    simp only [RelEnv.map, Equiv.symm_symm, Equiv.symm_apply_apply]
    exact congrArg (Prod.mk R) (RelEnv.map_symm_map e ρ)

private lemma realize_equiv {L : FirstOrder.Language.{v, w}} {M N : Type u}
    [L.Structure M] [L.Structure N] (e : L.Equiv M N)
    {n : ℕ} {Γ : List ℕ} (φ : Formula L n Γ) (xs : Fin n → M) (ρ : RelEnv M Γ) :
    φ.Realize xs ρ ↔ φ.Realize (fun i => e (xs i)) (RelEnv.map e.toEquiv ρ) := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [Formula.Realize, term_realize_equiv]
    exact e.injective.eq_iff.symm
  | rel r ts =>
    simp only [Formula.Realize]
    have hfun : (fun j => (ts j).realize (fun i => e (xs i))) =
        fun j => e ((ts j).realize xs) := funext fun j => term_realize_equiv e (ts j) xs
    rw [hfun]
    exact (e.map_rel' r (fun j => (ts j).realize xs)).symm
  | soRel i ts =>
    simp only [Formula.Realize, RelEnv.map_get]
    have hfun : (fun j => e.toEquiv.symm ((ts j).realize (fun k => e (xs k)))) =
        fun j => (ts j).realize xs := by
      funext j
      rw [term_realize_equiv e (ts j) xs]
      exact e.toEquiv.symm_apply_apply _
    rw [hfun]
  | imp φ ψ ih₁ ih₂ =>
    simp only [Formula.Realize, ih₁, ih₂]
  | allFO φ ih =>
    simp only [Formula.Realize]
    constructor
    · intro h y
      have h' := (ih (Fin.snoc xs (e.symm y)) ρ).1 (h (e.symm y))
      convert h' using 1
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j
        simp
    · intro h x
      have h' := h (e x)
      refine (ih (Fin.snoc xs x) ρ).2 ?_
      convert h' using 1
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j
        simp
  | allSO k φ ih =>
    simp only [Formula.Realize]
    constructor
    · intro h R'
      let R : (Fin k → M) → Prop := fun v => R' (fun j => e (v j))
      have h' := (ih xs (R, ρ)).1 (h R)
      have heq : (fun v => R (fun j => e.toEquiv.symm (v j))) = R' := by
        funext v
        dsimp only [R]
        rw [show (fun j => e (e.toEquiv.symm (v j))) = v from
          funext fun j => e.toEquiv.apply_symm_apply _]
      simpa [RelEnv.map, heq] using h'
    · intro h R
      have h' := h (fun v => R (fun j => e.toEquiv.symm (v j)))
      exact (ih xs (R, ρ)).2 h'

private lemma realize_equiv_closed {L : FirstOrder.Language.{v, w}} {M N : Type u}
    [L.Structure M] [L.Structure N] (e : L.Equiv M N) (θ : Formula L 0 []) :
    θ.Realize (M := M) Fin.elim0 PUnit.unit ↔ θ.Realize (M := N) Fin.elim0 PUnit.unit := by
  have h := realize_equiv e θ Fin.elim0 PUnit.unit
  have h0 : (fun i : Fin 0 => e (Fin.elim0 i)) = Fin.elim0 := by
    funext i; exact Fin.elim0 i
  simpa [RelEnv.map, h0] using h

/-- Quantify out all positions `i : Fin n` with `P i = true`, keeping variables
with `P i = false` free (in their original positions). -/
private def exMasked {L : FirstOrder.Language.{v, w}} :
    ∀ {n : ℕ}, ℕ → (Fin n → Bool) → Formula L n [] → Formula L n []
  | _, 0, _, φ => φ
  | n, k + 1, P, φ =>
    let inner : Formula L n [] := exMasked k P φ
    if h : k < n then
      if P ⟨k, h⟩ then
        let f : Fin n → Fin (n + 1) :=
          fun i => if i.val = k then Fin.last n else i.castSucc
        fExFO (inner.relabel f)
      else inner
    else inner

private lemma isFO_relabel {L : FirstOrder.Language.{v, w}} {a b : ℕ} {Γ : List ℕ}
    (f : Fin a → Fin b) {ψ : Formula L a Γ} (hψ : ψ.IsFO) : (ψ.relabel f).IsFO := by
  induction ψ generalizing b with
  | falsum => trivial
  | equal _ _ => trivial
  | rel _ _ => trivial
  | soRel _ _ => exact hψ.elim
  | imp ψ₁ ψ₂ i₁ i₂ => exact ⟨i₁ f hψ.1, i₂ f hψ.2⟩
  | allFO ψ i₁ => exact i₁ (liftVarMap f) hψ
  | allSO _ _ _ => exact hψ.elim

private lemma isFO_exMasked {L : FirstOrder.Language.{v, w}} {n : ℕ} :
    ∀ (k : ℕ) (P : Fin n → Bool) {φ : Formula L n []},
      φ.IsFO → (exMasked k P φ).IsFO
  | 0, _, _, h => h
  | k + 1, P, φ, h => by
    unfold exMasked
    have ih := isFO_exMasked k P h
    split_ifs
    · exact isFO_fExFO (isFO_relabel _ ih)
    · exact ih
    · exact ih

private lemma realize_exMasked {L : FirstOrder.Language.{v, w}} {M : Type u} [L.Structure M]
    {n : ℕ} : ∀ (k : ℕ) (P : Fin n → Bool) (φ : Formula L n []) (xs : Fin n → M),
      (exMasked k P φ).Realize xs PUnit.unit ↔
        ∃ ys : Fin n → M, (∀ i : Fin n, (P i = false ∨ k ≤ i.val) → ys i = xs i) ∧
          φ.Realize ys PUnit.unit
  | 0, P, φ, xs => by
    simp only [exMasked, Nat.zero_le, or_true]
    constructor
    · intro h; exact ⟨xs, fun _ _ => rfl, h⟩
    · rintro ⟨ys, heq, h⟩
      have : ys = xs := funext fun i => heq i trivial
      rwa [← this]
  | k + 1, P, φ, xs => by
    unfold exMasked
    by_cases hk : k < n
    · simp only [hk, dite_true]
      by_cases hPk : P ⟨k, hk⟩ = true
      · simp only [hPk, if_true]
        rw [realize_fExFO_nil]
        constructor
        · rintro ⟨z, hz⟩
          rw [realize_relabel_nil] at hz
          let xs' : Fin n → M := fun i =>
            if i.val = k then z else xs i
          have hcomp : Fin.snoc xs z ∘
              (fun i : Fin n => if i.val = k then Fin.last n else i.castSucc) = xs' := by
            funext i
            by_cases hi : i.val = k <;> simp [xs', hi]
          rw [hcomp] at hz
          obtain ⟨ys, hys, hφ⟩ := (realize_exMasked k P φ xs').1 hz
          refine ⟨ys, fun i hi => ?_, hφ⟩
          have hne : i.val ≠ k := by
            rcases hi with hfalse | hge
            · intro heq
              have : i = ⟨k, hk⟩ := Fin.ext heq
              rw [this, hPk] at hfalse
              cases hfalse
            · omega
          have hcond : P i = false ∨ k ≤ i.val := by
            rcases hi with hfalse | hge
            · exact Or.inl hfalse
            · exact Or.inr (by omega)
          rw [hys i hcond]
          simp [xs', hne]
        · rintro ⟨ys, hys, hφ⟩
          refine ⟨ys ⟨k, hk⟩, ?_⟩
          rw [realize_relabel_nil]
          let xs' : Fin n → M := fun i =>
            if i.val = k then ys ⟨k, hk⟩ else xs i
          have hcomp : Fin.snoc xs (ys ⟨k, hk⟩) ∘
              (fun i : Fin n => if i.val = k then Fin.last n else i.castSucc) = xs' := by
            funext i
            by_cases hi : i.val = k <;> simp [xs', hi]
          rw [hcomp]
          refine (realize_exMasked k P φ xs').2 ⟨ys, fun i hi => ?_, hφ⟩
          by_cases hval : i.val = k
          · have : i = ⟨k, hk⟩ := Fin.ext hval
            simp [xs', this]
          · simp only [xs', hval, if_false]
            apply hys i
            rcases hi with hfalse | hge
            · exact Or.inl hfalse
            · exact Or.inr (by omega)
      · have hPfalse : P ⟨k, hk⟩ = false := by
          cases h : P ⟨k, hk⟩
          · rfl
          · exact (hPk h).elim
        simp only [hPk]
        rw [show (if false = true then _ else exMasked k P φ).Realize xs PUnit.unit ↔
            (exMasked k P φ).Realize xs PUnit.unit from Iff.rfl]
        rw [realize_exMasked k P φ xs]
        constructor
        · rintro ⟨ys, hys, hφ⟩
          exact ⟨ys, fun i hi => hys i (by
            rcases hi with hf | hge
            · exact Or.inl hf
            · exact Or.inr (by omega)), hφ⟩
        · rintro ⟨ys, hys, hφ⟩
          refine ⟨ys, fun i hi => hys i ?_, hφ⟩
          rcases hi with hf | hge
          · exact Or.inl hf
          · by_cases heq : i.val = k
            · left; have : i = ⟨k, hk⟩ := Fin.ext heq; rwa [this]
            · right; omega
    · simp only [hk, dite_false]
      rw [realize_exMasked k P φ xs]
      constructor
      · rintro ⟨ys, hys, hφ⟩
        exact ⟨ys, fun i hi => hys i (by
          rcases hi with hf | hge
          · exact Or.inl hf
          · exact Or.inr (by omega)), hφ⟩
      · rintro ⟨ys, hys, hφ⟩
        refine ⟨ys, fun i hi => hys i ?_, hφ⟩
        rcases hi with hf | hge
        · exact Or.inl hf
        · exact Or.inr (by omega)

/-- Any substructure `A ≤ B` satisfying `A ◁^{FOL} B` is elementarily embedded in `B`
(`A ≼^{FOL} B`). -/
private lemma precEq_empty_of_triangleEq {tv : Bool} {L : FirstOrder.Language.{v, w}}
    {B : Type u} [L.Structure B] [Nonempty B] (A : L.Substructure B) [Nonempty A]
    {S : Set (SOLFormula L)} (h : TriangleEq tv S A) : PrecEq ∅ A := by
  intro p hp x
  have hfo : p.2.IsFO := by
    rcases hp with hfo | hempty
    · exact hfo
    · exact hempty.elim
  have h1 := h p (Or.inl hfo) (fun _ => false) x
  constructor
  · intro hx
    by_contra hnot
    -- Use χ(w; x) := (w = w) ∧ ¬ p(x), with queried variable w at index p.1
    let ψ : Formula L (p.1 + 1) [] :=
      fAnd (.equal (.var (Fin.last p.1)) (.var (Fin.last p.1)))
        (fNot (p.2.relabel Fin.castSucc))
    have hψfo : ψ.IsFO := isFO_fAnd trivial (isFO_fNot (isFO_relabel Fin.castSucc hfo))
    let Pψ : Fin (p.1 + 1) → Bool := Fin.snoc (fun _ => false) true
    obtain ⟨b0⟩ := ‹Nonempty B›
    let aψ : Fin (p.1 + 1) → A := Fin.snoc x (Classical.arbitrary A)
    let bψ : Fin (p.1 + 1) → B := Fin.snoc (fun i => (x i : B)) b0
    have hBwit : ∃ b : Fin (p.1 + 1) → B,
        (∀ i, Pψ i = false → b i = (aψ i : B)) ∧ ψ.Realize b PUnit.unit := by
      refine ⟨bψ, ?_, ?_⟩
      · intro i hi
        refine Fin.lastCases ?_ ?_ i hi
        · intro hc; simp [Pψ] at hc
        · intro j _; simp [bψ, aψ]
      · refine (realize_fAnd_nil _ _ bψ).2 ⟨rfl, ?_⟩
        refine (realize_fNot_nil _ bψ).2 ?_
        rw [realize_relabel_nil]
        have hcomp : bψ ∘ Fin.castSucc = fun i => (x i : B) := by
          funext i; simp [bψ]
        rw [hcomp]
        exact hnot
    have hRef := (h ⟨p.1 + 1, ψ⟩ (Or.inl hψfo) Pψ aψ hBwit).2 aψ (fun _ _ => rfl)
    have hAnot : ¬ ψ.Realize aψ PUnit.unit := by
      intro hAψ
      have hAψ' := (realize_fAnd_nil _ _ aψ).1 hAψ
      have hnot' := (realize_fNot_nil _ aψ).1 hAψ'.2
      rw [realize_relabel_nil] at hnot'
      have hcomp : aψ ∘ Fin.castSucc = x := by
        funext i; simp [aψ]
      rw [hcomp] at hnot'
      exact hnot' hx
    have hBψ : ψ.Realize (fun i => (aψ i : B)) PUnit.unit := by
      refine (realize_fAnd_nil _ _ (fun i => (aψ i : B))).2 ⟨rfl, ?_⟩
      refine (realize_fNot_nil _ (fun i => (aψ i : B))).2 ?_
      rw [realize_relabel_nil]
      have hcomp : (fun i => (aψ i : B)) ∘ Fin.castSucc = fun i => (x i : B) := by
        funext i; simp [aψ]
      rw [hcomp]
      exact hnot
    exact hAnot (hRef.2 hBψ)
  · intro hxB
    exact (h1 ⟨fun i => (x i : B), fun _ _ => rfl, hxB⟩).2 x (fun _ _ => rfl) |>.2 hxB

/-- Conversely, `A ≼^{FOL} B` implies `A ◁^{FOL} B` (for both `tv = false` and `tv = true`). -/
private lemma triangleEq_empty_of_precEq {tv : Bool} {L : FirstOrder.Language.{v, w}}
    {B : Type u} [L.Structure B] [Nonempty B] (A : L.Substructure B) [Nonempty A]
    {S : Set (SOLFormula L)} (h : PrecEq S A) : TriangleEq tv ∅ A := by
  intro p hp P a hB
  have hfo : p.2.IsFO := by
    rcases hp with hfo | hempty
    · exact hfo
    · exact hempty.elim
  refine ⟨fun _ => ?_, fun x _ => h p (Or.inl hfo) x⟩
  let χ : Formula L p.1 [] := exMasked p.1 P p.2
  have hχfo : χ.IsFO := isFO_exMasked p.1 P hfo
  have hBχ : χ.Realize (fun i => (a i : B)) PUnit.unit := by
    rw [realize_exMasked]
    obtain ⟨b, hb_eq, hb_real⟩ := hB
    exact ⟨b, fun i hi => by
      rcases hi with hf | hge
      · exact hb_eq i hf
      · omega, hb_real⟩
  have hAχ : χ.Realize a PUnit.unit := (h ⟨p.1, χ⟩ (Or.inl hχfo) a).2 hBχ
  rw [realize_exMasked] at hAχ
  obtain ⟨x, hx_eq, hx_real⟩ := hAχ
  exact ⟨x, fun i hf => hx_eq i (Or.inl hf), hx_real⟩

/-- If `A ≼^{FOL} B` and `A` is a singleton, then `B` is also a singleton, so `A.subtype`
is an `L`-isomorphism `A ≃[L] B`. -/
private lemma exists_equiv_of_subsingleton {L : FirstOrder.Language.{v, w}} {B : Type u}
    [L.Structure B] [Nonempty B] (A : L.Substructure B) [Nonempty A]
    (hElem : PrecEq ∅ A) (hSub : Subsingleton A) : Nonempty (L.Equiv A B) := by
  let twoEq : Formula L 0 [] := .allFO (.allFO (.equal (.var 0) (.var 1)))
  have hA : twoEq.Realize (M := A) Fin.elim0 PUnit.unit := fun _ _ => hSub.elim _ _
  have hB : twoEq.Realize (M := B) Fin.elim0 PUnit.unit :=
    (hElem ⟨0, twoEq⟩ (Or.inl trivial) Fin.elim0).1 hA
  have hBsub : ∀ x y : B, x = y := fun x y => by
    have hxy := hB x y
    dsimp only [twoEq, Formula.Realize, FirstOrder.Language.Term.realize_var] at hxy
    let s1 : Fin 1 → B := Fin.snoc (α := fun _ => B) Fin.elim0 x
    let s2 : Fin 2 → B := Fin.snoc (α := fun _ => B) s1 y
    have h0 : s2 0 = x := by
      show Fin.snoc (α := fun _ => B) s1 y (Fin.castSucc (0 : Fin 1)) = x
      rw [Fin.snoc_castSucc]
      exact Fin.snoc_last (α := fun _ => B) x Fin.elim0
    have h1 : s2 1 = y := Fin.snoc_last (α := fun _ => B) y s1
    exact h0.symm.trans (hxy.trans h1)
  exact ⟨{
    toFun := fun a => (a : B)
    invFun := fun _ => Classical.arbitrary A
    left_inv := fun a => hSub.elim _ a
    right_inv := fun b => hBsub _ b
    map_fun' := fun _ _ => hBsub _ _
    map_rel' := fun _ _ => Iff.rfl }⟩

/-- Helper encoding a closed sentence `θ` into the 2-variable formula `Φ_θ(u, v) := (u = v ↔ θ)`. -/
private def phiOf {L : FirstOrder.Language.{v, w}} (θ : Formula L 0 []) : Formula L 2 [] :=
  fIff (.equal (.var 0) (.var 1)) (θ.relabel Fin.elim0)

private lemma realize_phiOf {L : FirstOrder.Language.{v, w}} {M : Type u} [L.Structure M]
    (θ : Formula L 0 []) (xs : Fin 2 → M) :
    (phiOf θ).Realize xs PUnit.unit ↔ (xs 0 = xs 1 ↔ θ.Realize (M := M) Fin.elim0 PUnit.unit) := by
  rw [show (phiOf θ).Realize xs PUnit.unit ↔ _ from realize_fIff_nil _ _ xs]
  rw [realize_relabel_nil]
  have h0 : xs ∘ (Fin.elim0 : Fin 0 → Fin 2) = Fin.elim0 := funext fun i => Fin.elim0 i
  rw [h0]
  rfl

/-- Every formula `Φ_θ(u, v) := (u = v ↔ θ)` is individually self-enforcing (both literal `tv=false`
and Tarski-Vaught `tv=true`, across all partitions `P : Fin 2 → Bool`). -/
private lemma isSelfEnforcing_phiOf (tv : Bool) {L : FirstOrder.Language.{v, w}}
    (θ : Formula L 0 []) : IsSelfEnforcing.{u, v, w} tv {⟨2, phiOf θ⟩} := by
  classical
  intro B _ _ A _
  constructor
  · intro hTri
    have hFO : PrecEq ∅ A := precEq_empty_of_triangleEq A hTri
    have hTheta : θ.Realize Fin.elim0 PUnit.unit (M := A) ↔
        θ.Realize Fin.elim0 PUnit.unit (M := B) := by
      by_cases hSub : Subsingleton A
      · obtain ⟨e⟩ := exists_equiv_of_subsingleton A hFO hSub
        exact realize_equiv_closed e θ
      · rw [not_subsingleton_iff_nontrivial] at hSub
        obtain ⟨a, b, hab⟩ := hSub.exists_pair_ne
        let P : Fin 2 → Bool := fun i => if i = 0 then true else false
        let ap : Fin 2 → A := fun _ => a
        by_cases hBθ : θ.Realize Fin.elim0 PUnit.unit (M := B)
        · have hBwit : ∃ y : Fin 2 → B,
              (∀ i, P i = false → y i = (ap i : B)) ∧ (phiOf θ).Realize y PUnit.unit := by
            refine ⟨fun _ => (a : B), fun _ _ => rfl, ?_⟩
            rw [realize_phiOf]
            exact ⟨fun _ => hBθ, fun _ => rfl⟩
          have hRef := (hTri ⟨2, phiOf θ⟩ (Or.inr rfl) P ap hBwit).2 ap (fun _ _ => rfl)
          have hAphi : (phiOf θ).Realize ap PUnit.unit :=
            hRef.2 ((realize_phiOf θ _).2 ⟨fun _ => hBθ, fun _ => rfl⟩)
          have hAθ : θ.Realize Fin.elim0 PUnit.unit (M := A) :=
            ((realize_phiOf θ ap).1 hAphi).1 rfl
          exact ⟨fun _ => hBθ, fun _ => hAθ⟩
        · let bp : Fin 2 → A := fun i => if i = 0 then b else a
          have hne_val : (b : B) ≠ (a : B) := fun heq => hab (Subtype.ext heq.symm)
          have hBwit : ∃ y : Fin 2 → B,
              (∀ i, P i = false → y i = (ap i : B)) ∧ (phiOf θ).Realize y PUnit.unit := by
            refine ⟨fun i => (bp i : B), ?_, ?_⟩
            · intro i hi
              fin_cases i
              · simp [P] at hi
              · simp [bp, ap]
            · rw [realize_phiOf]
              simp only [bp, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
              exact ⟨fun heq => (hne_val heq).elim, fun h => (hBθ h).elim⟩
          have hRef := (hTri ⟨2, phiOf θ⟩ (Or.inr rfl) P ap hBwit).2 bp (by
            intro i hi
            fin_cases i
            · simp [P] at hi
            · simp [bp, ap])
          have hAphi : (phiOf θ).Realize bp PUnit.unit :=
            hRef.2 ((realize_phiOf θ _).2 (by
              simp only [bp, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
              exact ⟨fun heq => (hne_val heq).elim, fun h => (hBθ h).elim⟩))
          have hAnot : ¬ θ.Realize Fin.elim0 PUnit.unit (M := A) := by
            intro hAθ
            have hba : b = a := ((realize_phiOf θ bp).1 hAphi).2 hAθ
            exact hab hba.symm
          exact ⟨fun h => (hAnot h).elim, fun h => (hBθ h).elim⟩
    intro p hp x
    rcases hp with hfo | hmem
    · exact hFO p (Or.inl hfo) x
    · rcases hmem with rfl
      rw [realize_phiOf, realize_phiOf, hTheta]
      simp only [Subtype.coe_inj]
  · intro hPrec
    have hFO : TriangleEq tv ∅ A := triangleEq_empty_of_precEq A hPrec
    intro p hp P a hB
    rcases hp with hfo | hmem
    · exact hFO p (Or.inl hfo) P a hB
    · rcases hmem with rfl
      refine ⟨fun _ => ?_, fun x _ => hPrec ⟨2, phiOf θ⟩ (Or.inr rfl) x⟩
      by_cases hSub : Subsingleton A
      · have hFOelem : PrecEq ∅ A := fun q hq => by
          rcases hq with hqfo | hqempty
          · exact hPrec q (Or.inl hqfo)
          · exact hqempty.elim
        obtain ⟨e⟩ := exists_equiv_of_subsingleton A hFOelem hSub
        obtain ⟨b, hb_eq, hb_real⟩ := hB
        refine ⟨fun i => e.symm (b i), ?_, ?_⟩
        · intro i hi
          dsimp only
          rw [hb_eq i hi]
          exact hSub.elim _ _
        · have heq := realize_equiv e (phiOf θ) (fun i => e.symm (b i)) PUnit.unit
          have hfun : (fun i => e (e.symm (b i))) = b := funext fun i => e.apply_symm_apply _
          rw [hfun] at heq
          exact heq.2 hb_real
      · rw [not_subsingleton_iff_nontrivial] at hSub
        obtain ⟨u, v, huv⟩ := hSub.exists_pair_ne
        have hTheta : θ.Realize Fin.elim0 PUnit.unit (M := A) ↔
            θ.Realize Fin.elim0 PUnit.unit (M := B) := by
          have hp0 := hPrec ⟨2, phiOf θ⟩ (Or.inr rfl) (fun _ => u)
          rw [realize_phiOf, realize_phiOf] at hp0
          simpa using hp0
        obtain ⟨b, hb_eq, hb_real⟩ := hB
        cases h0 : P 0 <;> cases h1 : P 1
        · refine ⟨a, fun _ _ => rfl, ?_⟩
          have hb_a : b = fun i => (a i : B) := by
            funext i; fin_cases i
            · exact hb_eq 0 h0
            · exact hb_eq 1 h1
          rw [hb_a] at hb_real
          exact (hPrec ⟨2, phiOf θ⟩ (Or.inr rfl) a).2 hb_real
        · by_cases hAθ : θ.Realize Fin.elim0 PUnit.unit (M := A)
          · refine ⟨fun _ => a 0, ?_, (realize_phiOf θ _).2 ⟨fun _ => hAθ, fun _ => rfl⟩⟩
            intro i hi; fin_cases i
            · rfl
            · simp [h1] at hi
          · let w : A := if a 0 = u then v else u
            have hwne : a 0 ≠ w := by
              by_cases h : a 0 = u
              · simp [w, h, huv]
              · simp [w, h]
            refine ⟨fun i => if i = 0 then a 0 else w, ?_, ?_⟩
            · intro i hi; fin_cases i
              · rfl
              · simp [h1] at hi
            · rw [realize_phiOf]
              simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
              exact ⟨fun heq => (hwne heq).elim, fun h => (hAθ h).elim⟩
        · by_cases hAθ : θ.Realize Fin.elim0 PUnit.unit (M := A)
          · refine ⟨fun _ => a 1, ?_, (realize_phiOf θ _).2 ⟨fun _ => hAθ, fun _ => rfl⟩⟩
            intro i hi; fin_cases i
            · simp [h0] at hi
            · rfl
          · let w : A := if a 1 = u then v else u
            have hwne : w ≠ a 1 := by
              by_cases h : a 1 = u
              · simp [w, h, huv.symm]
              · simp [w, h, Ne.symm h]
            refine ⟨fun i => if i = 0 then w else a 1, ?_, ?_⟩
            · intro i hi; fin_cases i
              · simp [h0] at hi
              · rfl
            · rw [realize_phiOf]
              simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
              exact ⟨fun heq => (hwne heq).elim, fun h => (hAθ h).elim⟩
        · by_cases hAθ : θ.Realize Fin.elim0 PUnit.unit (M := A)
          · refine ⟨fun _ => u, ?_, (realize_phiOf θ _).2 ⟨fun _ => hAθ, fun _ => rfl⟩⟩
            intro i hi; fin_cases i
            · simp [h0] at hi
            · simp [h1] at hi
          · refine ⟨fun i => if i = 0 then u else v, ?_, ?_⟩
            · intro i hi; fin_cases i
              · simp [h0] at hi
              · simp [h1] at hi
            · rw [realize_phiOf]
              simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
              exact ⟨fun heq => (huv heq).elim, fun h => (hAθ h).elim⟩

lemma isSelfEnforcing_S0 (tv : Bool) (L : FirstOrder.Language.{v, w}) :
    IsSelfEnforcing.{u, v, w} tv (S0.{u, v, w} tv L) := by
  intro B _ _ A _
  constructor
  · intro hTri p hp
    rcases hp with hfo | hS0
    · exact precEq_empty_of_triangleEq A hTri p (Or.inl hfo)
    · have hSubTri : TriangleEq tv {p} A := fun q hq P =>
        hTri q (by rcases hq with hqfo | rfl; exact Or.inl hqfo; exact Or.inr hS0) P
      exact (hS0 B A).1 hSubTri p (Or.inr rfl)
  · intro hPrec p hp P
    rcases hp with hfo | hS0
    · have hFO : PrecEq ∅ A := fun q hq => by
        rcases hq with hqfo | hqempty
        · exact hPrec q (Or.inl hqfo)
        · exact hqempty.elim
      exact triangleEq_empty_of_precEq A hFO p (Or.inl hfo) P
    · have hSubPrec : PrecEq {p} A := fun q hq =>
        hPrec q (by rcases hq with hqfo | rfl; exact Or.inl hqfo; exact Or.inr hS0)
      exact (hS0 B A).2 hSubPrec p (Or.inr rfl) P

lemma isSelfEnforcing_SInf (tv : Bool) (L : FirstOrder.Language.{v, w}) :
    IsSelfEnforcing.{u, v, w} tv (SInf.{u, v, w} tv L) := by
  intro B _ _ A _
  constructor
  · intro hTri p hp
    rcases hp with hfo | ⟨S, hS, hpS⟩
    · exact precEq_empty_of_triangleEq A hTri p (Or.inl hfo)
    · have hSubTri : TriangleEq tv S A := fun q hq P =>
        hTri q (by
          rcases hq with hqfo | hqS
          · exact Or.inl hqfo
          · exact Or.inr ⟨S, hS, hqS⟩) P
      exact (hS B A).1 hSubTri p (Or.inr hpS)
  · intro hPrec p hp P
    rcases hp with hfo | ⟨S, hS, hpS⟩
    · have hFO : PrecEq ∅ A := fun q hq => by
        rcases hq with hqfo | hqempty
        · exact hPrec q (Or.inl hqfo)
        · exact hqempty.elim
      exact triangleEq_empty_of_precEq A hFO p (Or.inl hfo) P
    · have hSubPrec : PrecEq S A := fun q hq =>
        hPrec q (by
          rcases hq with hqfo | hqS
          · exact Or.inl hqfo
          · exact Or.inr ⟨S, hS, hqS⟩)
      exact (hS B A).2 hSubPrec p (Or.inr hpS) P

private lemma isSelfEnforcing_univ (tv : Bool) (L : FirstOrder.Language.{v, w}) :
    IsSelfEnforcing.{u, v, w} tv (Set.univ : Set (SOLFormula L)) := by
  intro B _ _ A _
  constructor
  · intro hTri p _ x
    constructor
    · intro hx
      by_contra hnot
      let ψ : Formula L (p.1 + 1) [] :=
        fAnd (.equal (.var (Fin.last p.1)) (.var (Fin.last p.1)))
          (fNot (p.2.relabel Fin.castSucc))
      let Pψ : Fin (p.1 + 1) → Bool := Fin.snoc (fun _ => false) true
      obtain ⟨b0⟩ := ‹Nonempty B›
      let aψ : Fin (p.1 + 1) → A := Fin.snoc x (Classical.arbitrary A)
      let bψ : Fin (p.1 + 1) → B := Fin.snoc (fun i => (x i : B)) b0
      have hBwit : ∃ b : Fin (p.1 + 1) → B,
          (∀ i, Pψ i = false → b i = (aψ i : B)) ∧ ψ.Realize b PUnit.unit := by
        refine ⟨bψ, ?_, ?_⟩
        · intro i hi
          refine Fin.lastCases ?_ ?_ i hi
          · intro hc; simp [Pψ] at hc
          · intro j _; simp [bψ, aψ]
        · refine (realize_fAnd_nil _ _ bψ).2 ⟨rfl, ?_⟩
          refine (realize_fNot_nil _ bψ).2 ?_
          rw [realize_relabel_nil]
          have hcomp : bψ ∘ Fin.castSucc = fun i => (x i : B) := funext fun i => by simp [bψ]
          rw [hcomp]; exact hnot
      have hRef := (hTri ⟨p.1 + 1, ψ⟩ (Or.inr trivial) Pψ aψ hBwit).2 aψ (fun _ _ => rfl)
      have hBψ : ψ.Realize (fun i => (aψ i : B)) PUnit.unit := by
        refine (realize_fAnd_nil _ _ (fun i => (aψ i : B))).2 ⟨rfl, ?_⟩
        refine (realize_fNot_nil _ (fun i => (aψ i : B))).2 ?_
        rw [realize_relabel_nil]
        have hcomp : (fun i => (aψ i : B)) ∘ Fin.castSucc = fun i => (x i : B) :=
          funext fun i => by simp [aψ]
        rw [hcomp]; exact hnot
      have hAψ := hRef.2 hBψ
      have hAψ' := (realize_fAnd_nil _ _ aψ).1 hAψ
      have hnot' := (realize_fNot_nil _ aψ).1 hAψ'.2
      rw [realize_relabel_nil] at hnot'
      have hcomp : aψ ∘ Fin.castSucc = x := funext fun i => by simp [aψ]
      rw [hcomp] at hnot'
      exact hnot' hx
    · intro hxB
      exact (hTri p (Or.inr trivial) (fun _ => false) x
        ⟨fun i => (x i : B), fun _ _ => rfl, hxB⟩).2 x (fun _ _ => rfl) |>.2 hxB
  · intro hPrec p _ P a hB
    refine ⟨fun _ => ?_, fun x _ => hPrec p (Or.inr trivial) x⟩
    let χ : Formula L p.1 [] := exMasked p.1 P p.2
    have hBχ : χ.Realize (fun i => (a i : B)) PUnit.unit := by
      rw [realize_exMasked]
      obtain ⟨b, hb_eq, hb_real⟩ := hB
      exact ⟨b, fun i hi => by
        rcases hi with hf | hge
        · exact hb_eq i hf
        · omega, hb_real⟩
    have hAχ : χ.Realize a PUnit.unit := (hPrec ⟨p.1, χ⟩ (Or.inr trivial) a).2 hBχ
    rw [realize_exMasked] at hAχ
    obtain ⟨x, hx_eq, hx_real⟩ := hAχ
    exact ⟨x, fun i hf => hx_eq i (Or.inl hf), hx_real⟩

lemma SInf_eq_univ (tv : Bool) (L : FirstOrder.Language.{v, w}) :
    SInf.{u, v, w} tv L = Set.univ :=
  Set.eq_univ_of_forall fun _ =>
    ⟨Set.univ, isSelfEnforcing_univ.{u, v, w} tv L, trivial⟩

private lemma logicGen_mono {L : FirstOrder.Language.{v, w}} {S₁ S₂ : Set (SOLFormula L)}
    (hsub : S₁ ⊆ S₂) {p : SOLFormula L} (h : LogicGen L S₁ p) : LogicGen L S₂ p := by
  induction h with
  | fo h => exact .fo h
  | mem h => exact .mem (hsub h)
  | imp _ _ ih₁ ih₂ => exact .imp ih₁ ih₂
  | allFO _ ih => exact .allFO ih
  | relabel f _ ih => exact .relabel f ih

lemma expressivelyEquiv_S0_SInf (tv : Bool) (L : FirstOrder.Language.{v, w}) :
    ExpressivelyEquiv.{u, v, w} L
      {p | LogicGen L (S0.{u, v, w} tv L) p}
      {p | LogicGen L (SInf.{u, v, w} tv L) p} := by
  constructor
  · intro φ hφ
    refine ⟨φ, ?_, fun M _ _ => Iff.rfl⟩
    have hsub : S0.{u, v, w} tv L ⊆ SInf.{u, v, w} tv L := by
      rw [SInf_eq_univ.{u, v, w} tv L]; exact Set.subset_univ _
    exact logicGen_mono hsub hφ
  · intro θ _
    let ψ : Formula L 0 [] := .allFO ((phiOf θ).relabel (fun _ : Fin 2 => (0 : Fin 1)))
    refine ⟨ψ, ?_, ?_⟩
    · exact .allFO (.relabel (fun _ => 0) (.mem (isSelfEnforcing_phiOf.{u, v, w} tv θ)))
    · intro M _ _
      let f0 : Fin 2 → Fin 1 := fun _ => 0
      simp only [ψ, Formula.Realize]
      constructor
      · intro hθ x
        have h1 := (realize_phiOf (M := M) θ (Fin.snoc Fin.elim0 x ∘ f0)).2
          ⟨fun _ => hθ, fun _ => rfl⟩
        exact (realize_relabel (M := M) f0 (phiOf θ) (Fin.snoc Fin.elim0 x) PUnit.unit).2 h1
      · intro hM
        have h0 := (realize_relabel (M := M) f0 (phiOf θ)
          (Fin.snoc Fin.elim0 (Classical.arbitrary M)) PUnit.unit).1 (hM (Classical.arbitrary M))
        exact ((realize_phiOf (M := M) θ _).1 h0).1 rfl

end Helpers

end OMA.S_mo_471060

theorem OMA.solution : type_of% @OMA.S_mo_471060.main :=
  fun tv L =>
    ⟨OMA.S_mo_471060.isSelfEnforcing_S0 tv L,
     OMA.S_mo_471060.isSelfEnforcing_SInf tv L,
     fun S hS _ hp => ⟨S, hS, hp⟩,
     OMA.S_mo_471060.SInf_eq_univ tv L,
     OMA.S_mo_471060.expressivelyEquiv_S0_SInf tv L⟩
