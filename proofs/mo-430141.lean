import OMAStatements.S_mo_430141

/-! ## Proof of MO 430141 -/

namespace OMA.P_mo_430141

open FirstOrder FirstOrder.Language OMA.S_mo_430141

section SyntaxHelpers

/-- Extract the variable from a term in `memLang`. -/
private def memTermVar {α : Type*} : memLang.Term α → α
  | .var a => a
  | .func f _ => Empty.elim f

private lemma termVar_memToAck {α : Type*} (t : memLang.Term α) :
    termVar (memToAck.onTerm t) = memTermVar t := by
  cases t with
  | var a => rfl
  | func f _ => exact Empty.elim f

private lemma term_eq_var_ack {α : Type*} (t : ackLang.Term α) :
    t = Term.var (termVar t) := by
  cases t with
  | var a => rfl
  | func f _ => exact Empty.elim f

private lemma term_eq_var_mem {α : Type*} (t : memLang.Term α) :
    t = Term.var (memTermVar t) := by
  cases t with
  | var a => rfl
  | func f _ => exact Empty.elim f

/-- Atomic membership bounded formula in `memLang`. -/
private def memB {α : Type*} {n : ℕ} (t₁ t₂ : memLang.Term (α ⊕ Fin n)) :
    memLang.BoundedFormula α n :=
  Relations.boundedFormula₂ MemRel.mem t₁ t₂

/-- Apply a 1-ary `memLang` formula to a variable in `α ⊕ Fin n`. -/
private def app1 {α : Type*} {n : ℕ} (f : memLang.Formula (Fin 1)) (t : α ⊕ Fin n) :
    memLang.BoundedFormula α n :=
  BoundedFormula.relabel ![t] f

/-- Apply a 2-ary `memLang` formula to variables in `α ⊕ Fin n`. -/
private def app2 {α : Type*} {n : ℕ} (f : memLang.Formula (Fin 2)) (t₁ t₂ : α ⊕ Fin n) :
    memLang.BoundedFormula α n :=
  BoundedFormula.relabel ![t₁, t₂] f

/-- Apply a 3-ary `memLang` formula to variables in `α ⊕ Fin n`. -/
private def app3 {α : Type*} {n : ℕ} (f : memLang.Formula (Fin 3))
    (t₁ t₂ t₃ : α ⊕ Fin n) : memLang.BoundedFormula α n :=
  BoundedFormula.relabel ![t₁, t₂, t₃] f

/-- Apply a 1-ary `ackLang` formula to a variable in `α ⊕ Fin n`. -/
private def appA1 {α : Type*} {n : ℕ} (f : ackLang.Formula (Fin 1)) (t : α ⊕ Fin n) :
    ackLang.BoundedFormula α n :=
  BoundedFormula.relabel ![t] f

/-- Apply a 2-ary `ackLang` formula to variables in `α ⊕ Fin n`. -/
private def appA2 {α : Type*} {n : ℕ} (f : ackLang.Formula (Fin 2)) (t₁ t₂ : α ⊕ Fin n) :
    ackLang.BoundedFormula α n :=
  BoundedFormula.relabel ![t₁, t₂] f

@[simp]
private lemma realize_relabel_formula {L : FirstOrder.Language} {X : Type*} [L.Structure X]
    {α : Type*} {k n : ℕ} (f : L.Formula (Fin k)) (g : Fin k → α ⊕ Fin n)
    (v : α → X) (xs : Fin n → X) :
    (BoundedFormula.relabel g f).Realize v xs ↔ f.Realize (Sum.elim v xs ∘ g) := by
  rw [BoundedFormula.realize_relabel, Formula.Realize]
  refine iff_of_eq (congrArg₂ (BoundedFormula.Realize f) ?_ ?_)
  · funext i
    simp only [Function.comp_apply]
    cases h : g i with
    | inl a => simp
    | inr j => simp [Fin.castAdd_zero]
  · funext i
    exact Fin.elim0 i

@[simp]
private lemma realize_app1 {X : Type*} [memLang.Structure X] {α : Type*} {n : ℕ}
    (f : memLang.Formula (Fin 1)) (t : α ⊕ Fin n) (v : α → X) (xs : Fin n → X) :
    (app1 f t).Realize v xs ↔ f.Realize ![Sum.elim v xs t] := by
  rw [app1, realize_relabel_formula]
  refine iff_of_eq (congrArg f.Realize ?_)
  funext i
  fin_cases i
  rfl

@[simp]
private lemma realize_app2 {X : Type*} [memLang.Structure X] {α : Type*} {n : ℕ}
    (f : memLang.Formula (Fin 2)) (t₁ t₂ : α ⊕ Fin n) (v : α → X) (xs : Fin n → X) :
    (app2 f t₁ t₂).Realize v xs ↔ f.Realize ![Sum.elim v xs t₁, Sum.elim v xs t₂] := by
  rw [app2, realize_relabel_formula]
  refine iff_of_eq (congrArg f.Realize ?_)
  funext i
  fin_cases i <;> rfl

@[simp]
private lemma realize_app3 {X : Type*} [memLang.Structure X] {α : Type*} {n : ℕ}
    (f : memLang.Formula (Fin 3)) (t₁ t₂ t₃ : α ⊕ Fin n) (v : α → X) (xs : Fin n → X) :
    (app3 f t₁ t₂ t₃).Realize v xs ↔
      f.Realize ![Sum.elim v xs t₁, Sum.elim v xs t₂, Sum.elim v xs t₃] := by
  rw [app3, realize_relabel_formula]
  refine iff_of_eq (congrArg f.Realize ?_)
  funext i
  fin_cases i <;> rfl

@[simp]
private lemma realize_appA1 {X : Type*} [ackLang.Structure X] {α : Type*} {n : ℕ}
    (f : ackLang.Formula (Fin 1)) (t : α ⊕ Fin n) (v : α → X) (xs : Fin n → X) :
    (appA1 f t).Realize v xs ↔ f.Realize ![Sum.elim v xs t] := by
  rw [appA1, realize_relabel_formula]
  refine iff_of_eq (congrArg f.Realize ?_)
  funext i
  fin_cases i
  rfl

@[simp]
private lemma realize_appA2 {X : Type*} [ackLang.Structure X] {α : Type*} {n : ℕ}
    (f : ackLang.Formula (Fin 2)) (t₁ t₂ : α ⊕ Fin n) (v : α → X) (xs : Fin n → X) :
    (appA2 f t₁ t₂).Realize v xs ↔ f.Realize ![Sum.elim v xs t₁, Sum.elim v xs t₂] := by
  rw [appA2, realize_relabel_formula]
  refine iff_of_eq (congrArg f.Realize ?_)
  funext i
  fin_cases i <;> rfl

@[simp]
private lemma realize_equal_bf {L : FirstOrder.Language} {X : Type*} [L.Structure X]
    {α : Type*} {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) (v : α → X) (xs : Fin n → X) :
    (BoundedFormula.equal t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) := Iff.rfl

@[simp]
private lemma realize_boundVar {L : FirstOrder.Language} {X : Type*} [L.Structure X]
    {α : Type*} {n : ℕ} (v : α → X) (xs : Fin n → X) (i : Fin n) :
    Term.realize (Sum.elim v xs) (&i : L.Term (α ⊕ Fin n)) = xs i := rfl

@[simp] private lemma snoc_fin1_0 {β : Type*} (f : Fin 0 → β) (a : β) :
    (Fin.snoc f a : Fin 1 → β) (0 : Fin 1) = a := by simp [Fin.snoc]
@[simp] private lemma snoc_fin2_0 {β : Type*} (f : Fin 1 → β) (a : β) :
    (Fin.snoc f a : Fin 2 → β) (0 : Fin 2) = f 0 := by simp [Fin.snoc]
@[simp] private lemma snoc_fin2_1 {β : Type*} (f : Fin 1 → β) (a : β) :
    (Fin.snoc f a : Fin 2 → β) (1 : Fin 2) = a := by simp [Fin.snoc]
@[simp] private lemma snoc_fin3_0 {β : Type*} (f : Fin 2 → β) (a : β) :
    (Fin.snoc f a : Fin 3 → β) (0 : Fin 3) = f 0 := by simp [Fin.snoc]
@[simp] private lemma snoc_fin3_1 {β : Type*} (f : Fin 2 → β) (a : β) :
    (Fin.snoc f a : Fin 3 → β) (1 : Fin 3) = f 1 := by simp [Fin.snoc]
@[simp] private lemma snoc_fin3_2 {β : Type*} (f : Fin 2 → β) (a : β) :
    (Fin.snoc f a : Fin 3 → β) (2 : Fin 3) = a := by simp [Fin.snoc]
@[simp] private lemma snoc_fin4_0 {β : Type*} (f : Fin 3 → β) (a : β) :
    (Fin.snoc f a : Fin 4 → β) (0 : Fin 4) = f 0 := by simp [Fin.snoc]
@[simp] private lemma snoc_fin4_1 {β : Type*} (f : Fin 3 → β) (a : β) :
    (Fin.snoc f a : Fin 4 → β) (1 : Fin 4) = f 1 := by simp [Fin.snoc]
@[simp] private lemma snoc_fin4_2 {β : Type*} (f : Fin 3 → β) (a : β) :
    (Fin.snoc f a : Fin 4 → β) (2 : Fin 4) = f 2 := by simp [Fin.snoc]; rfl
@[simp] private lemma snoc_fin4_3 {β : Type*} (f : Fin 3 → β) (a : β) :
    (Fin.snoc f a : Fin 4 → β) (3 : Fin 4) = a := by simp [Fin.snoc]
@[simp] private lemma snoc_fin5_0 {β : Type*} (f : Fin 4 → β) (a : β) :
    (Fin.snoc f a : Fin 5 → β) (0 : Fin 5) = f 0 := by simp [Fin.snoc]
@[simp] private lemma snoc_fin5_1 {β : Type*} (f : Fin 4 → β) (a : β) :
    (Fin.snoc f a : Fin 5 → β) (1 : Fin 5) = f 1 := by simp [Fin.snoc]
@[simp] private lemma snoc_fin5_2 {β : Type*} (f : Fin 4 → β) (a : β) :
    (Fin.snoc f a : Fin 5 → β) (2 : Fin 5) = f 2 := by simp [Fin.snoc]; rfl
@[simp] private lemma snoc_fin5_3 {β : Type*} (f : Fin 4 → β) (a : β) :
    (Fin.snoc f a : Fin 5 → β) (3 : Fin 5) = f 3 := by simp [Fin.snoc]; rfl
@[simp] private lemma snoc_fin5_4 {β : Type*} (f : Fin 4 → β) (a : β) :
    (Fin.snoc f a : Fin 5 → β) (4 : Fin 5) = a := by simp [Fin.snoc]
@[simp] private lemma snoc_fin6_0 {β : Type*} (f : Fin 5 → β) (a : β) :
    (Fin.snoc f a : Fin 6 → β) (0 : Fin 6) = f 0 := by simp [Fin.snoc]
@[simp] private lemma snoc_fin6_1 {β : Type*} (f : Fin 5 → β) (a : β) :
    (Fin.snoc f a : Fin 6 → β) (1 : Fin 6) = f 1 := by simp [Fin.snoc]
@[simp] private lemma snoc_fin6_2 {β : Type*} (f : Fin 5 → β) (a : β) :
    (Fin.snoc f a : Fin 6 → β) (2 : Fin 6) = f 2 := by simp [Fin.snoc]; rfl
@[simp] private lemma snoc_fin6_3 {β : Type*} (f : Fin 5 → β) (a : β) :
    (Fin.snoc f a : Fin 6 → β) (3 : Fin 6) = f 3 := by simp [Fin.snoc]; rfl
@[simp] private lemma snoc_fin6_4 {β : Type*} (f : Fin 5 → β) (a : β) :
    (Fin.snoc f a : Fin 6 → β) (4 : Fin 6) = f 4 := by simp [Fin.snoc]; rfl
@[simp] private lemma snoc_fin6_5 {β : Type*} (f : Fin 5 → β) (a : β) :
    (Fin.snoc f a : Fin 6 → β) (5 : Fin 6) = a := by simp [Fin.snoc]

private lemma realize_liftAt_last {L : FirstOrder.Language} {X : Type*} [L.Structure X]
    {n : ℕ} (φ : L.BoundedFormula Empty (n + 1)) (v : Empty → X) (ps : Fin n → X) (y x : X) :
    (φ.liftAt 1 n).Realize v (Fin.snoc (Fin.snoc ps y) x) ↔
      φ.Realize v (Fin.snoc ps x) := by
  rw [BoundedFormula.realize_liftAt_one (Nat.le_succ n)]
  refine iff_of_eq (congrArg (φ.Realize v) ?_)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [Function.comp_apply]
  · simp [Function.comp_apply, j.is_lt]

private lemma onTerm_relabel {L₁ L₂ : FirstOrder.Language} (η : L₁ →ᴸ L₂)
    {γ δ : Type*} (h : γ → δ) (t : L₁.Term γ) :
    η.onTerm (t.relabel h) = (η.onTerm t).relabel h := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp [LHom.onTerm, Term.relabel, ih]

private lemma onBoundedFormula_relabel {L₁ L₂ : FirstOrder.Language} (η : L₁ →ᴸ L₂)
    {α β : Type*} {n k : ℕ} (g : α → β ⊕ Fin n) (φ : L₁.BoundedFormula α k) :
    η.onBoundedFormula (BoundedFormula.relabel g φ) =
      BoundedFormula.relabel g (η.onBoundedFormula φ) := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [BoundedFormula.relabel, LHom.onBoundedFormula, BoundedFormula.mapTermRel,
      Term.bdEqual, onTerm_relabel]
  | rel R ts =>
    simp only [BoundedFormula.relabel, LHom.onBoundedFormula, BoundedFormula.mapTermRel]
    congr 1
    funext i
    exact onTerm_relabel η _ (ts i)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [BoundedFormula.relabel_imp, LHom.onBoundedFormula, ih₁, ih₂]
  | all φ ih =>
    simp only [BoundedFormula.relabel_all, LHom.onBoundedFormula, ih]

end SyntaxHelpers

section PureMemFormulas

/-- `fIsSing(a, u)`: `∀ t, t ∈ a ↔ t = u`. -/
private def fIsSing : memLang.Formula (Fin 2) :=
  BoundedFormula.all
    (BoundedFormula.iff
      (memB (&(0 : Fin 1)) (Term.var (Sum.inl 0)))
      (BoundedFormula.equal (&(0 : Fin 1)) (Term.var (Sum.inl 1))))

/-- `fIsUPair(b, u, v)`: `∀ t, t ∈ b ↔ t = u ∨ t = v`. -/
private def fIsUPair : memLang.Formula (Fin 3) :=
  BoundedFormula.all
    (BoundedFormula.iff
      (memB (&(0 : Fin 1)) (Term.var (Sum.inl 0)))
      (BoundedFormula.equal (&(0 : Fin 1)) (Term.var (Sum.inl 1)) ⊔
        BoundedFormula.equal (&(0 : Fin 1)) (Term.var (Sum.inl 2))))

/-- `fIsKPair(p, u, v)`: `∃ a b, IsUPair(p, a, b) ∧ IsSing(a, u) ∧ IsUPair(b, u, v)`. -/
private def fIsKPair : memLang.Formula (Fin 3) :=
  BoundedFormula.ex
    (BoundedFormula.ex
      (app3 fIsUPair (Sum.inl 0) (Sum.inr (0 : Fin 2)) (Sum.inr (1 : Fin 2)) ⊓
        app2 fIsSing (Sum.inr (0 : Fin 2)) (Sum.inl 1) ⊓
        app3 fIsUPair (Sum.inr (1 : Fin 2)) (Sum.inl 1) (Sum.inl 2)))

/-- `fIsBisim(R)`: `R` is a bisimulation of Kuratowski pairs. -/
private def fIsBisim : memLang.Formula (Fin 1) :=
  BoundedFormula.all
    (BoundedFormula.imp
      (memB (&(0 : Fin 1)) (Term.var (Sum.inl 0)))
      (BoundedFormula.ex
        (BoundedFormula.ex
          (app3 fIsKPair (Sum.inr (0 : Fin 3)) (Sum.inr (1 : Fin 3)) (Sum.inr (2 : Fin 3)) ⊓
            BoundedFormula.all
              (BoundedFormula.imp
                (memB (&(3 : Fin 4)) (&(1 : Fin 4)))
                (BoundedFormula.ex
                  (memB (&(4 : Fin 5)) (&(2 : Fin 5)) ⊓
                    BoundedFormula.ex
                      (memB (&(5 : Fin 6)) (Term.var (Sum.inl 0)) ⊓
                        app3 fIsKPair (Sum.inr (5 : Fin 6))
                          (Sum.inr (3 : Fin 6)) (Sum.inr (4 : Fin 6)))))) ⊓
            BoundedFormula.all
              (BoundedFormula.imp
                (memB (&(3 : Fin 4)) (&(2 : Fin 4)))
                (BoundedFormula.ex
                  (memB (&(4 : Fin 5)) (&(1 : Fin 5)) ⊓
                    BoundedFormula.ex
                      (memB (&(5 : Fin 6)) (Term.var (Sum.inl 0)) ⊓
                        app3 fIsKPair (Sum.inr (5 : Fin 6))
                          (Sum.inr (4 : Fin 6)) (Sum.inr (3 : Fin 6))))))))))

/-- `fBisim0(u, v)`: `∃ R, IsBisim(R) ∧ ∃ p, p ∈ R ∧ IsKPair(p, u, v)`. -/
private def fBisim0 : memLang.Formula (Fin 2) :=
  BoundedFormula.ex
    (app1 fIsBisim (Sum.inr (0 : Fin 1)) ⊓
      BoundedFormula.ex
        (memB (&(1 : Fin 2)) (&(0 : Fin 2)) ⊓
          app3 fIsKPair (Sum.inr (1 : Fin 2)) (Sum.inl 0) (Sum.inl 1)))

/-- `fBisimS(u, v)`: symmetric bisimulation `Bisim0(u, v) ∨ Bisim0(v, u)`. -/
private def fBisimS : memLang.Formula (Fin 2) :=
  app2 fBisim0 (Sum.inl 0) (Sum.inl 1) ⊔ app2 fBisim0 (Sum.inl 1) (Sum.inl 0)

/-- `fApprox(u, v)`: `∀ t, BisimS(t, u) ↔ BisimS(t, v)` (pure-FOL equivalence relation). -/
private def fApprox : memLang.Formula (Fin 2) :=
  BoundedFormula.all
    (BoundedFormula.iff
      (app2 fBisimS (Sum.inr (0 : Fin 1)) (Sum.inl 0))
      (app2 fBisimS (Sum.inr (0 : Fin 1)) (Sum.inl 1)))

/-- `fWF(x)`: `¬ ∃ a, x ∈ a ∧ ∀ y ∈ a, ∃ z ∈ y, z ∈ a`. -/
private def fWF : memLang.Formula (Fin 1) :=
  BoundedFormula.not
    (BoundedFormula.ex
      (memB (Term.var (Sum.inl 0)) (&(0 : Fin 1)) ⊓
        BoundedFormula.all
          (BoundedFormula.imp
            (memB (&(1 : Fin 2)) (&(0 : Fin 2)))
            (BoundedFormula.ex
              (memB (&(2 : Fin 3)) (&(1 : Fin 3)) ⊓
                memB (&(2 : Fin 3)) (&(0 : Fin 3)))))))

/-- `fEqRel(x, y)`: extensional equivalence modulo `Approx`. -/
private def fEqRel : memLang.Formula (Fin 2) :=
  BoundedFormula.all
    (BoundedFormula.imp
      (memB (&(0 : Fin 1)) (Term.var (Sum.inl 0)))
      (BoundedFormula.ex
        (memB (&(1 : Fin 2)) (Term.var (Sum.inl 1)) ⊓
          app2 fApprox (Sum.inr (0 : Fin 2)) (Sum.inr (1 : Fin 2))))) ⊓
  BoundedFormula.all
    (BoundedFormula.imp
      (memB (&(0 : Fin 1)) (Term.var (Sum.inl 1)))
      (BoundedFormula.ex
        (memB (&(1 : Fin 2)) (Term.var (Sum.inl 0)) ⊓
          app2 fApprox (Sum.inr (1 : Fin 2)) (Sum.inr (0 : Fin 2)))))

/-- `fGood1(u)`: `WF(u) ∧ ∀ z, EqRel(u, z) ↔ Approx(u, z)`. -/
private def fGood1 : memLang.Formula (Fin 1) :=
  app1 fWF (Sum.inl 0) ⊓
    BoundedFormula.all
      (BoundedFormula.iff
        (app2 fEqRel (Sum.inl 0) (Sum.inr (0 : Fin 1)))
        (app2 fApprox (Sum.inl 0) (Sum.inr (0 : Fin 1))))

/-- `fHGood(u)`: `u` lies in a transitive object whose elements all satisfy `Good1`. -/
private def fHGood : memLang.Formula (Fin 1) :=
  BoundedFormula.ex
    (memB (Term.var (Sum.inl 0)) (&(0 : Fin 1)) ⊓
      BoundedFormula.all
        (BoundedFormula.imp
          (memB (&(1 : Fin 2)) (&(0 : Fin 2)))
          (BoundedFormula.all
            (BoundedFormula.imp
              (memB (&(2 : Fin 3)) (&(1 : Fin 3)))
              (memB (&(2 : Fin 3)) (&(0 : Fin 3)))))) ⊓
      BoundedFormula.all
        (BoundedFormula.imp
          (memB (&(1 : Fin 2)) (&(0 : Fin 2)))
          (app1 fGood1 (Sum.inr (1 : Fin 2)))))

/-- `fDomain(x)`: `∀ u ∈ x, HGood(u)`. -/
private def fDomain : memLang.Formula (Fin 1) :=
  BoundedFormula.all
    (BoundedFormula.imp
      (memB (&(0 : Fin 1)) (Term.var (Sum.inl 0)))
      (app1 fHGood (Sum.inr (0 : Fin 1))))

/-- `fMem(x, y)`: `∃ v ∈ y, EqRel(x, v)`. -/
private def fMem : memLang.Formula (Fin 2) :=
  BoundedFormula.ex
    (memB (&(0 : Fin 1)) (Term.var (Sum.inl 1)) ⊓
      app2 fEqRel (Sum.inl 0) (Sum.inr (0 : Fin 1)))

/-- Pure `{∈}`-translation matching `ackInterp.translate` on `memLang`-formulas. -/
private def translateMem {α : Type*} :
    ∀ {n : ℕ}, memLang.BoundedFormula α n → memLang.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => BoundedFormula.relabel ![memTermVar t₁, memTermVar t₂] fEqRel
  | _, .rel .mem ts => BoundedFormula.relabel ![memTermVar (ts 0), memTermVar (ts 1)] fMem
  | _, .imp φ₁ φ₂ => (translateMem φ₁).imp (translateMem φ₂)
  | n, .all φ =>
    BoundedFormula.all
      (BoundedFormula.imp
        (BoundedFormula.relabel ![Sum.inr (Fin.last n)] fDomain)
        (translateMem φ))

/-- Our explicit 1-dimensional parameter-free interpretation of `A` in `A - Ext`. -/
private def ackInterp : AckInterpretation where
  domain := memToAck.onFormula fDomain
  eqRel := memToAck.onFormula fEqRel
  isSetFormula :=
    Relations.formula₁ AckRel.isSet (Term.var (0 : Fin 1)) ⊓ memToAck.onFormula fWF
  memFormula := memToAck.onFormula fMem

private lemma translate_memToAck {α : Type*} :
    ∀ {n : ℕ} (φ : memLang.BoundedFormula α n),
      ackInterp.translate (memToAck.onBoundedFormula φ) =
        memToAck.onBoundedFormula (translateMem φ)
  | _, .falsum => rfl
  | _, .equal t₁ t₂ => by
    change BoundedFormula.relabel ![termVar (memToAck.onTerm t₁), termVar (memToAck.onTerm t₂)]
      (memToAck.onBoundedFormula fEqRel) =
      memToAck.onBoundedFormula (BoundedFormula.relabel ![memTermVar t₁, memTermVar t₂] fEqRel)
    rw [termVar_memToAck, termVar_memToAck]
    exact (onBoundedFormula_relabel memToAck _ fEqRel).symm
  | _, .rel .mem ts => by
    change BoundedFormula.relabel
      ![termVar (memToAck.onTerm (ts 0)), termVar (memToAck.onTerm (ts 1))]
      (memToAck.onBoundedFormula fMem) =
      memToAck.onBoundedFormula
        (BoundedFormula.relabel ![memTermVar (ts 0), memTermVar (ts 1)] fMem)
    rw [termVar_memToAck, termVar_memToAck]
    exact (onBoundedFormula_relabel memToAck _ fMem).symm
  | _, .imp φ₁ φ₂ => by
    simp only [LHom.onBoundedFormula, AckInterpretation.translate, translateMem,
      translate_memToAck φ₁, translate_memToAck φ₂]
  | n, .all φ => by
    simp only [LHom.onBoundedFormula, AckInterpretation.translate, translateMem,
      translate_memToAck φ]
    have hd :
        BoundedFormula.relabel (β := α) (n := n + 1) (k := 0)
          ![Sum.inr (Fin.last n)] (memToAck.onFormula fDomain) =
        memToAck.onBoundedFormula
          (BoundedFormula.relabel (β := α) (n := n + 1) (k := 0)
            ![Sum.inr (Fin.last n)] fDomain) :=
      (onBoundedFormula_relabel memToAck (α := Fin 1) (β := α) (n := n + 1) (k := 0)
        ![Sum.inr (Fin.last n)] fDomain).symm
    exact congrArg BoundedFormula.all (congrArg (fun d => BoundedFormula.imp d _) hd)

end PureMemFormulas

section ModelSemantics

variable {X : Type*} [ackLang.Structure X]

/-- Semantic membership in an `ackLang`-structure `X`. -/
private def MemX (a b : X) : Prop :=
  Structure.RelMap (L := ackLang) AckRel.mem ![a, b]

/-- Semantic sethood in an `ackLang`-structure `X`. -/
private def IsSetX (a : X) : Prop :=
  Structure.RelMap (L := ackLang) AckRel.isSet ![a]

/-- Equip `X` with the reduct `memLang.Structure`. -/
private local instance memStruct (X : Type*) [ackLang.Structure X] : memLang.Structure X :=
  memToAck.reduct X

private local instance isExpansion_memStruct (X : Type*) [ackLang.Structure X] :
    memToAck.IsExpansionOn X where
  map_onFunction f _ := Empty.elim f
  map_onRelation
    | .mem, _ => rfl

/-- Semantic `IsSing` in `X`. -/
private def SIsSing (a u : X) : Prop :=
  ∀ t : X, MemX t a ↔ t = u

/-- Semantic `IsUPair` in `X`. -/
private def SIsUPair (b u v : X) : Prop :=
  ∀ t : X, MemX t b ↔ t = u ∨ t = v

/-- Semantic `IsKPair` in `X`. -/
private def SIsKPair (p u v : X) : Prop :=
  ∃ a b : X, SIsUPair p a b ∧ SIsSing a u ∧ SIsUPair b u v

/-- Semantic `IsBisim` in `X`. -/
private def SIsBisim (R : X) : Prop :=
  ∀ p : X, MemX p R → ∃ u v : X, SIsKPair p u v ∧
    (∀ u' : X, MemX u' u → ∃ v' : X, MemX v' v ∧ ∃ q : X, MemX q R ∧ SIsKPair q u' v') ∧
    (∀ v' : X, MemX v' v → ∃ u' : X, MemX u' u ∧ ∃ q : X, MemX q R ∧ SIsKPair q u' v')

/-- Semantic `Bisim0` in `X`. -/
private def SBisim0 (u v : X) : Prop :=
  ∃ R : X, SIsBisim R ∧ ∃ p : X, MemX p R ∧ SIsKPair p u v

/-- Semantic `BisimS` in `X`. -/
private def SBisimS (u v : X) : Prop :=
  SBisim0 u v ∨ SBisim0 v u

/-- Semantic `Approx` in `X`. -/
private def SApprox (u v : X) : Prop :=
  ∀ t : X, SBisimS t u ↔ SBisimS t v

/-- Semantic `WF` in `X`. -/
private def SWF (x : X) : Prop :=
  ¬ ∃ a : X, MemX x a ∧ ∀ y : X, MemX y a → ∃ z : X, MemX z y ∧ MemX z a

/-- Semantic `EqRel` in `X`. -/
private def SEqRel (x y : X) : Prop :=
  (∀ u : X, MemX u x → ∃ v : X, MemX v y ∧ SApprox u v) ∧
  (∀ v : X, MemX v y → ∃ u : X, MemX u x ∧ SApprox u v)

/-- Semantic `Good1` in `X`. -/
private def SGood1 (u : X) : Prop :=
  SWF u ∧ ∀ z : X, SEqRel u z ↔ SApprox u z

/-- Semantic `HGood` in `X`. -/
private def SHGood (u : X) : Prop :=
  ∃ T : X, MemX u T ∧ (∀ a : X, MemX a T → ∀ b : X, MemX b a → MemX b T) ∧
    (∀ a : X, MemX a T → SGood1 a)

/-- Semantic `Domain` in `X`. -/
private def SDomain (x : X) : Prop :=
  ∀ u : X, MemX u x → SHGood u

/-- Semantic `MemI` in `X`. -/
private def SMemI (x y : X) : Prop :=
  ∃ v : X, MemX v y ∧ SEqRel x v

/-- Semantic `IsSetI` in `X`. -/
private def SIsSetI (x : X) : Prop :=
  IsSetX x ∧ SWF x

section RealizeBridge

@[simp]
private lemma realize_isSetRel {α : Type*} {n : ℕ} (t : ackLang.Term (α ⊕ Fin n))
    (v : α → X) (xs : Fin n → X) :
    (isSetRel t).Realize v xs ↔ IsSetX (t.realize (Sum.elim v xs)) := by
  change Structure.RelMap (L := ackLang) AckRel.isSet
    (fun i : Fin 1 =>
      ((![t] : Fin 1 → ackLang.Term (α ⊕ Fin n)) i).realize (Sum.elim v xs)) ↔ _
  refine iff_of_eq (congrArg (Structure.RelMap (L := ackLang) AckRel.isSet) ?_)
  funext i; fin_cases i; rfl

@[simp]
private lemma realize_memRel {α : Type*} {n : ℕ} (t₁ t₂ : ackLang.Term (α ⊕ Fin n))
    (v : α → X) (xs : Fin n → X) :
    (memRel t₁ t₂).Realize v xs ↔
      MemX (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  change Structure.RelMap (L := ackLang) AckRel.mem
    (fun i : Fin 2 =>
      ((![t₁, t₂] : Fin 2 → ackLang.Term (α ⊕ Fin n)) i).realize (Sum.elim v xs)) ↔ _
  refine iff_of_eq (congrArg (Structure.RelMap (L := ackLang) AckRel.mem) ?_)
  funext i; fin_cases i <;> rfl

@[simp]
private lemma realize_memB {α : Type*} {n : ℕ} (t₁ t₂ : memLang.Term (α ⊕ Fin n))
    (v : α → X) (xs : Fin n → X) :
    (memB t₁ t₂).Realize v xs ↔
      MemX (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  change Structure.RelMap (L := ackLang) AckRel.mem
    (fun i : Fin 2 =>
      ((![t₁, t₂] : Fin 2 → memLang.Term (α ⊕ Fin n)) i).realize (Sum.elim v xs)) ↔ _
  refine iff_of_eq (congrArg (Structure.RelMap (L := ackLang) AckRel.mem) ?_)
  funext i; fin_cases i <;> rfl

private lemma realize_fIsSing (a u : X) :
    fIsSing.Realize ![a, u] ↔ SIsSing a u := by
  rw [fIsSing, Formula.Realize]
  simp [SIsSing]

private lemma realize_fIsUPair (b u v : X) :
    fIsUPair.Realize ![b, u, v] ↔ SIsUPair b u v := by
  rw [fIsUPair, Formula.Realize]
  simp [SIsUPair]

private lemma realize_fIsKPair (p u v : X) :
    fIsKPair.Realize ![p, u, v] ↔ SIsKPair p u v := by
  rw [fIsKPair, Formula.Realize]
  simp [realize_fIsUPair, realize_fIsSing, SIsKPair, and_assoc]

private lemma realize_fIsBisim (R : X) :
    fIsBisim.Realize ![R] ↔ SIsBisim R := by
  rw [fIsBisim, Formula.Realize]
  simp [realize_fIsKPair, SIsBisim, and_assoc]

private lemma realize_fBisim0 (u v : X) :
    fBisim0.Realize ![u, v] ↔ SBisim0 u v := by
  rw [fBisim0, Formula.Realize]
  simp [realize_fIsBisim, realize_fIsKPair, SBisim0]

private lemma realize_fBisimS (u v : X) :
    fBisimS.Realize ![u, v] ↔ SBisimS u v := by
  rw [fBisimS, Formula.Realize]
  simp [realize_fBisim0, SBisimS]

private lemma realize_fApprox (u v : X) :
    fApprox.Realize ![u, v] ↔ SApprox u v := by
  rw [fApprox, Formula.Realize]
  simp [realize_fBisimS, SApprox]

private lemma realize_fWF (x : X) :
    fWF.Realize ![x] ↔ SWF x := by
  rw [fWF, Formula.Realize]
  simp [SWF]

private lemma realize_fEqRel (x y : X) :
    fEqRel.Realize ![x, y] ↔ SEqRel x y := by
  rw [fEqRel, Formula.Realize]
  simp [realize_fApprox, SEqRel]

private lemma realize_fGood1 (u : X) :
    fGood1.Realize ![u] ↔ SGood1 u := by
  rw [fGood1, Formula.Realize]
  simp [realize_fWF, realize_fEqRel, realize_fApprox, SGood1]

private lemma realize_fHGood (u : X) :
    fHGood.Realize ![u] ↔ SHGood u := by
  rw [fHGood, Formula.Realize]
  simp [realize_fGood1, SHGood, and_assoc]

private lemma realize_fDomain (x : X) :
    fDomain.Realize ![x] ↔ SDomain x := by
  rw [fDomain, Formula.Realize]
  simp [realize_fHGood, SDomain]

private lemma realize_fMem (x y : X) :
    fMem.Realize ![x, y] ↔ SMemI x y := by
  rw [fMem, Formula.Realize]
  simp [realize_fEqRel, SMemI]

private lemma realize_ackInterp_domain (x : X) :
    ackInterp.domain.Realize ![x] ↔ SDomain x := by
  rw [ackInterp, LHom.realize_onFormula, realize_fDomain]

private lemma realize_ackInterp_eqRel (x y : X) :
    ackInterp.eqRel.Realize ![x, y] ↔ SEqRel x y := by
  rw [ackInterp, LHom.realize_onFormula, realize_fEqRel]

private lemma realize_ackInterp_memFormula (x y : X) :
    ackInterp.memFormula.Realize ![x, y] ↔ SMemI x y := by
  rw [ackInterp, LHom.realize_onFormula, realize_fMem]

private lemma realize_ackInterp_isSetFormula (x : X) :
    ackInterp.isSetFormula.Realize ![x] ↔ SIsSetI x := by
  rw [ackInterp, Formula.realize_inf, LHom.realize_onFormula, realize_fWF]
  refine and_congr ?_ Iff.rfl
  change Structure.RelMap (L := ackLang) AckRel.isSet
    (fun i : Fin 1 =>
      (((![Term.var (0 : Fin 1)] : Fin 1 → ackLang.Term (Fin 1)) i).relabel Sum.inl).realize
        (Sum.elim ![x] default)) ↔ IsSetX x
  refine iff_of_eq (congrArg (Structure.RelMap (L := ackLang) AckRel.isSet) ?_)
  funext i; fin_cases i; rfl

end RealizeBridge

section AxiomUnpacking

private lemma castLE_top {L : FirstOrder.Language} {α : Type*} {m n : ℕ} (h : m ≤ n) :
    ((⊤ : L.BoundedFormula α m).castLE h) = ⊤ := rfl

private lemma castLE_inf {L : FirstOrder.Language} {α : Type*} {m n : ℕ} (h : m ≤ n)
    (φ ψ : L.BoundedFormula α m) :
    (φ ⊓ ψ).castLE h = φ.castLE h ⊓ ψ.castLE h := rfl

private lemma realize_allParamsSet_castLE :
    ∀ {m n : ℕ} (h : m ≤ n) (v : Empty → X) (ps : Fin n → X),
      ((allParamsSet m).castLE h).Realize v ps ↔
        ∀ i : Fin m, IsSetX (ps (Fin.castLE h i))
  | 0, _, h, v, ps => by
    rw [allParamsSet, castLE_top, BoundedFormula.realize_top]
    exact ⟨fun _ i => Fin.elim0 i, fun _ => trivial⟩
  | m + 1, n, h, v, ps => by
    rw [allParamsSet, castLE_inf, BoundedFormula.realize_inf, BoundedFormula.castLE_castLE,
      realize_allParamsSet_castLE (Nat.le_of_succ_le h) v ps]
    have hlast : ((isSetRel (&(Fin.last m))).castLE h).Realize v ps ↔
        IsSetX (ps (Fin.castLE h (Fin.last m))) := by
      change Structure.RelMap (L := ackLang) AckRel.isSet
        (fun i : Fin 1 =>
          (((![&(Fin.last m)] : Fin 1 → ackLang.Term (Empty ⊕ Fin (m + 1))) i).relabel
            (Sum.map id (Fin.castLE h))).realize (Sum.elim v ps)) ↔ _
      refine iff_of_eq (congrArg (Structure.RelMap (L := ackLang) AckRel.isSet) ?_)
      funext i; fin_cases i; rfl
    rw [hlast]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact Fin.lastCases h2 (fun j => h1 j) i
    · intro hall
      exact ⟨fun j => hall (Fin.castSucc j), hall (Fin.last m)⟩

private lemma realize_allParamsSet (n : ℕ) (v : Empty → X) (ps : Fin n → X) :
    (allParamsSet n).Realize v ps ↔ ∀ i : Fin n, IsSetX (ps i) := by
  have h := realize_allParamsSet_castLE (X := X) (Nat.le_refl n) v ps
  simpa only [BoundedFormula.castLE_rfl, Fin.castLE_refl] using h

variable [hM : X ⊨ ackermannWithoutExt]

private lemma completeness_mem {x y : X} (hx : IsSetX x) (hyx : MemX y x) : IsSetX y := by
  have hcomp : X ⊨ completenessAxiom :=
    Theory.realize_sentence_of_mem ackermannWithoutExt (by simp [ackermannWithoutExt])
  simp only [completenessAxiom, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    realize_isSetRel, realize_memRel, realize_boundVar] at hcomp
  have h := hcomp x y
  simp only [snoc_fin2_0, snoc_fin2_1, snoc_fin1_0] at h
  exact h ⟨hx, Or.inl hyx⟩

private lemma completeness_sub {x y : X} (hx : IsSetX x)
    (hsub : ∀ z : X, MemX z y → MemX z x) : IsSetX y := by
  have hcomp : X ⊨ completenessAxiom :=
    Theory.realize_sentence_of_mem ackermannWithoutExt (by simp [ackermannWithoutExt])
  simp only [completenessAxiom, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    realize_isSetRel, realize_memRel, realize_boundVar] at hcomp
  have h := hcomp x y
  simp only [snoc_fin3_0, snoc_fin3_1, snoc_fin3_2, snoc_fin2_0, snoc_fin2_1, snoc_fin1_0] at h
  exact h ⟨hx, Or.inr hsub⟩

private lemma class_comp_raw {n : ℕ} (φ : ackLang.BoundedFormula Empty (n + 1))
    (ps : Fin n → X) :
    ∃ y : X, ∀ x : X,
      MemX x y ↔ IsSetX x ∧ φ.Realize Empty.elim (Fin.snoc ps x) := by
  have hax : X ⊨ classCompAxiom φ :=
    Theory.realize_sentence_of_mem ackermannWithoutExt (by
      simp only [ackermannWithoutExt, Set.mem_union, Set.mem_iUnion, Set.mem_range]
      exact Or.inl (Or.inr ⟨n, φ, rfl⟩))
  simp only [classCompAxiom, Sentence.Realize, BoundedFormula.realize_alls,
    BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_memRel, realize_isSetRel, realize_boundVar] at hax
  obtain ⟨y, hy⟩ := hax ps
  refine ⟨y, fun x => ?_⟩
  have h := hy x
  rw [realize_liftAt_last] at h
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
  have hdef : (default : Empty → X) = Empty.elim := funext fun e => Empty.elim e
  rw [hdef] at h
  exact h

private lemma class_comp {n : ℕ} (φ : ackLang.Formula (Fin (n + 1))) (ps : Fin n → X) :
    ∃ y : X, ∀ x : X, MemX x y ↔ IsSetX x ∧ φ.Realize (Fin.snoc ps x) := by
  have h := class_comp_raw
    (BoundedFormula.relabel (n := n + 1) (k := 0)
      (Sum.inr : Fin (n + 1) → Empty ⊕ Fin (n + 1)) φ) ps
  simp only [Formula.realize_relabel_sumInr] at h
  exact h

private lemma ack_reflect_raw {n : ℕ} (φ : memLang.BoundedFormula Empty (n + 1))
    (ps : Fin n → X)
    (hps : ∀ i : Fin n, IsSetX (ps i))
    (hsub : ∀ x : X, φ.Realize Empty.elim (Fin.snoc ps x) → IsSetX x) :
    ∃ y : X, IsSetX y ∧
      ∀ x : X, MemX x y ↔ φ.Realize Empty.elim (Fin.snoc ps x) := by
  have hax : X ⊨ ackermannSchemaAxiom φ :=
    Theory.realize_sentence_of_mem ackermannWithoutExt (by
      simp only [ackermannWithoutExt, Set.mem_union, Set.mem_iUnion, Set.mem_range]
      exact Or.inr ⟨n, φ, rfl⟩)
  simp only [ackermannSchemaAxiom, Sentence.Realize, BoundedFormula.realize_alls,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, realize_allParamsSet,
    realize_isSetRel, realize_memRel, realize_boundVar, LHom.realize_onBoundedFormula] at hax
  have hdef : (default : Empty → X) = Empty.elim := funext fun e => Empty.elim e
  rw [hdef] at hax
  have h := hax ps ⟨hps, fun x hx => by simpa [Fin.snoc_last] using hsub x hx⟩
  obtain ⟨y, hySet, hy⟩ := h
  refine ⟨y, by simpa [Fin.snoc_last] using hySet, fun x => ?_⟩
  have hx := hy x
  rw [realize_liftAt_last, LHom.realize_onBoundedFormula] at hx
  simpa [Fin.snoc_last, Fin.snoc_castSucc] using hx

private lemma ack_reflect {n : ℕ} (φ : memLang.Formula (Fin (n + 1))) (ps : Fin n → X)
    (hps : ∀ i : Fin n, IsSetX (ps i))
    (hsub : ∀ x : X, φ.Realize (Fin.snoc ps x) → IsSetX x) :
    ∃ y : X, IsSetX y ∧ ∀ x : X, MemX x y ↔ φ.Realize (Fin.snoc ps x) := by
  have h := ack_reflect_raw
    (BoundedFormula.relabel (n := n + 1) (k := 0)
      (Sum.inr : Fin (n + 1) → Empty ⊕ Fin (n + 1)) φ) ps hps (by
      intro x hx
      exact hsub x ((Formula.realize_relabel_sumInr φ).mp hx))
  obtain ⟨y, hySet, hy⟩ := h
  exact ⟨y, hySet, fun x => (hy x).trans (Formula.realize_relabel_sumInr φ)⟩

end AxiomUnpacking

section PureFOLLemmas

variable {X : Type*} [ackLang.Structure X]

private lemma kpair_unique {p u v u' v' : X}
    (h1 : SIsKPair p u v) (h2 : SIsKPair p u' v') : u = u' ∧ v = v' := by
  obtain ⟨a, b, hp, ha, hb⟩ := h1
  obtain ⟨a', b', hp', ha', hb'⟩ := h2
  have ha_mem : a = a' ∨ a = b' := (hp' a).mp ((hp a).mpr (Or.inl rfl))
  have hb_mem : b = a' ∨ b = b' := (hp' b).mp ((hp b).mpr (Or.inr rfl))
  rcases ha_mem with haa | hab
  · have hu : u = u' := (ha' u).mp (haa ▸ (ha u).mpr rfl)
    subst hu
    rcases hb_mem with hba | hbb
    · have hv : v = u := (ha' v).mp (hba ▸ (hb v).mpr (Or.inr rfl))
      have hb'_mem : b' = a ∨ b' = b := (hp b').mp ((hp' b').mpr (Or.inr rfl))
      have hb'a' : b' = a' := hb'_mem.elim (fun h => h.trans haa) (fun h => h.trans hba)
      have hv' : v' = u := (ha' v').mp (hb'a' ▸ (hb' v').mpr (Or.inr rfl))
      exact ⟨rfl, hv.trans hv'.symm⟩
    · have hv1 : v = u ∨ v = v' := (hb' v).mp (hbb ▸ (hb v).mpr (Or.inr rfl))
      have hv2 : v' = u ∨ v' = v := (hb v').mp (hbb.symm ▸ (hb' v').mpr (Or.inr rfl))
      rcases hv1 with hvu | hvv'
      · rcases hv2 with hv'u | hv'v
        · exact ⟨rfl, hvu.trans hv'u.symm⟩
        · exact ⟨rfl, hv'v.symm⟩
      · exact ⟨rfl, hvv'⟩
  · have hu' : u' = u := (ha u').mp (hab.symm ▸ (hb' u').mpr (Or.inl rfl))
    have hv' : v' = u := (ha v').mp (hab.symm ▸ (hb' v').mpr (Or.inr rfl))
    subst hu'
    rcases hb_mem with hba | hbb
    · have hv : v = u' := (ha' v).mp (hba ▸ (hb v).mpr (Or.inr rfl))
      exact ⟨rfl, hv.trans hv'.symm⟩
    · have hv : v = u' := (ha v).mp ((hbb.trans hab.symm) ▸ (hb v).mpr (Or.inr rfl))
      exact ⟨rfl, hv.trans hv'.symm⟩

private lemma bisimS_symm {u v : X} (h : SBisimS u v) : SBisimS v u :=
  h.symm

private lemma bisimS_step {u v : X} (h : SBisimS u v) :
    (∀ u' : X, MemX u' u → ∃ v' : X, MemX v' v ∧ SBisimS u' v') ∧
    (∀ v' : X, MemX v' v → ∃ u' : X, MemX u' u ∧ SBisimS u' v') := by
  rcases h with ⟨R, hR, p, hpR, hp⟩ | ⟨R, hR, p, hpR, hp⟩
  · obtain ⟨u₁, v₁, hp₁, hfor, hback⟩ := hR p hpR
    obtain ⟨rfl, rfl⟩ := kpair_unique hp hp₁
    exact ⟨fun u' hu' => by
        obtain ⟨v', hv', q, hqR, hq⟩ := hfor u' hu'
        exact ⟨v', hv', Or.inl ⟨R, hR, q, hqR, hq⟩⟩,
      fun v' hv' => by
        obtain ⟨u', hu', q, hqR, hq⟩ := hback v' hv'
        exact ⟨u', hu', Or.inl ⟨R, hR, q, hqR, hq⟩⟩⟩
  · obtain ⟨v₁, u₁, hp₁, hfor, hback⟩ := hR p hpR
    obtain ⟨rfl, rfl⟩ := kpair_unique hp hp₁
    exact ⟨fun u' hu' => by
        obtain ⟨v', hv', q, hqR, hq⟩ := hback u' hu'
        exact ⟨v', hv', Or.inr ⟨R, hR, q, hqR, hq⟩⟩,
      fun v' hv' => by
        obtain ⟨u', hu', q, hqR, hq⟩ := hfor v' hv'
        exact ⟨u', hu', Or.inr ⟨R, hR, q, hqR, hq⟩⟩⟩

private lemma approx_refl (u : X) : SApprox u u := fun _ => Iff.rfl

private lemma approx_symm {u v : X} (h : SApprox u v) : SApprox v u := fun t => (h t).symm

private lemma approx_trans {u v w : X} (h1 : SApprox u v) (h2 : SApprox v w) : SApprox u w :=
  fun t => (h1 t).trans (h2 t)

private lemma eqRel_refl (x : X) : SEqRel x x :=
  ⟨fun u hu => ⟨u, hu, approx_refl u⟩, fun v hv => ⟨v, hv, approx_refl v⟩⟩

private lemma eqRel_symm {x y : X} (h : SEqRel x y) : SEqRel y x :=
  ⟨fun v hv => by
    obtain ⟨u, hu, huv⟩ := h.2 v hv
    exact ⟨u, hu, approx_symm huv⟩,
   fun u hu => by
    obtain ⟨v, hv, huv⟩ := h.1 u hu
    exact ⟨v, hv, approx_symm huv⟩⟩

private lemma eqRel_trans {x y z : X} (h1 : SEqRel x y) (h2 : SEqRel y z) : SEqRel x z :=
  ⟨fun u hu => by
    obtain ⟨v, hv, huv⟩ := h1.1 u hu
    obtain ⟨w, hw, hvw⟩ := h2.1 v hv
    exact ⟨w, hw, approx_trans huv hvw⟩,
   fun w hw => by
    obtain ⟨v, hv, hvw⟩ := h2.2 w hw
    obtain ⟨u, hu, huv⟩ := h1.2 v hv
    exact ⟨u, hu, approx_trans huv hvw⟩⟩

private lemma wf_of_forall_mem {x : X} (h : ∀ w : X, MemX w x → SWF w) : SWF x := by
  rintro ⟨a, hxa, ha⟩
  obtain ⟨z, hzx, hza⟩ := ha x hxa
  exact h z hzx ⟨a, hza, ha⟩

private lemma hgood_mem {u w : X} (hu : SHGood u) (hwu : MemX w u) : SHGood w := by
  obtain ⟨T, huT, hTtrans, hTgood⟩ := hu
  exact ⟨T, hTtrans u huT w hwu, hTtrans, hTgood⟩

private lemma hgood_good1 {u : X} (hu : SHGood u) : SGood1 u := by
  obtain ⟨T, huT, _, hTgood⟩ := hu
  exact hTgood u huT

private lemma domain_mem {x u : X} (hx : SDomain x) (hux : MemX u x) :
    SDomain u ∧ SGood1 u :=
  ⟨fun _ hwu => hgood_mem (hx u hux) hwu, hgood_good1 (hx u hux)⟩

private lemma memI_congr {x₁ x₂ y₁ y₂ : X} (hy₁ : SDomain y₁)
    (hx : SEqRel x₁ x₂) (hy : SEqRel y₁ y₂) (hmem : SMemI x₁ y₁) : SMemI x₂ y₂ := by
  obtain ⟨v₁, hv₁y₁, hxv₁⟩ := hmem
  obtain ⟨v₂, hv₂y₂, hv₁v₂⟩ := hy.1 v₁ hv₁y₁
  have hv₁good : SGood1 v₁ := (domain_mem hy₁ hv₁y₁).2
  have hv₁v₂eq : SEqRel v₁ v₂ := (hv₁good.2 v₂).mpr hv₁v₂
  exact ⟨v₂, hv₂y₂, eqRel_trans (eqRel_symm hx) (eqRel_trans hxv₁ hv₁v₂eq)⟩

end PureFOLLemmas

section SetTheoryInAWithoutExt

variable {X : Type*} [ackLang.Structure X] [X ⊨ ackermannWithoutExt]

private lemma empty_exists : ∃ e : X, IsSetX e ∧ ∀ x : X, ¬ MemX x e := by
  obtain ⟨e, heSet, he⟩ := ack_reflect (X := X) (n := 0) (⊥ : memLang.Formula (Fin 1)) Fin.elim0
    (fun i => Fin.elim0 i) (fun _ h => False.elim h)
  exact ⟨e, heSet, fun x => by simp [he x]⟩

private lemma sing_exists {a : X} (ha : IsSetX a) :
    ∃ s : X, IsSetX s ∧ SIsSing s a := by
  let φ : memLang.Formula (Fin 2) :=
    BoundedFormula.equal (Term.var (Sum.inl (1 : Fin 2))) (Term.var (Sum.inl (0 : Fin 2)))
  obtain ⟨s, hsSet, hs⟩ := ack_reflect (n := 1) φ ![a]
    (fun i => by fin_cases i; exact ha)
    (fun x hx => by
      simp only [φ, Formula.Realize, realize_equal_bf, Term.realize_var,
        Sum.elim_inl, snoc_fin2_1, snoc_fin2_0, Matrix.cons_val_zero] at hx
      exact hx ▸ ha)
  refine ⟨s, hsSet, fun t => ?_⟩
  simpa only [φ, Formula.Realize, realize_equal_bf, Term.realize_var,
    Sum.elim_inl, snoc_fin2_1, snoc_fin2_0, Matrix.cons_val_zero] using hs t

private lemma upair_exists {a b : X} (ha : IsSetX a) (hb : IsSetX b) :
    ∃ s : X, IsSetX s ∧ SIsUPair s a b := by
  let φ : memLang.Formula (Fin 3) :=
    BoundedFormula.equal (Term.var (Sum.inl (2 : Fin 3))) (Term.var (Sum.inl (0 : Fin 3))) ⊔
      BoundedFormula.equal (Term.var (Sum.inl (2 : Fin 3))) (Term.var (Sum.inl (1 : Fin 3)))
  obtain ⟨s, hsSet, hs⟩ := ack_reflect (n := 2) φ ![a, b]
    (fun i => by fin_cases i <;> assumption)
    (fun x hx => by
      simp only [φ, Formula.Realize, BoundedFormula.realize_sup, realize_equal_bf,
        Term.realize_var, Sum.elim_inl, snoc_fin3_0, snoc_fin3_1, snoc_fin3_2,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hx
      rcases hx with rfl | rfl <;> assumption)
  refine ⟨s, hsSet, fun t => ?_⟩
  simpa only [φ, Formula.Realize, BoundedFormula.realize_sup, realize_equal_bf,
    Term.realize_var, Sum.elim_inl, snoc_fin3_0, snoc_fin3_1, snoc_fin3_2,
    Matrix.cons_val_zero, Matrix.cons_val_one] using hs t

private lemma kpair_exists {a b : X} (ha : IsSetX a) (hb : IsSetX b) :
    ∃ p : X, IsSetX p ∧ SIsKPair p a b := by
  obtain ⟨s₁, hs₁Set, hs₁⟩ := sing_exists ha
  obtain ⟨s₂, hs₂Set, hs₂⟩ := upair_exists ha hb
  obtain ⟨p, hpSet, hp⟩ := upair_exists hs₁Set hs₂Set
  exact ⟨p, hpSet, s₁, s₂, hp, hs₁, hs₂⟩

private lemma binUnion_exists {A B : X} (hA : IsSetX A) (hB : IsSetX B) :
    ∃ W : X, IsSetX W ∧ ∀ z : X, MemX z W ↔ MemX z A ∨ MemX z B := by
  let φ : memLang.Formula (Fin 3) :=
    memB (Term.var (Sum.inl (2 : Fin 3))) (Term.var (Sum.inl (0 : Fin 3))) ⊔
      memB (Term.var (Sum.inl (2 : Fin 3))) (Term.var (Sum.inl (1 : Fin 3)))
  have hreal : ∀ z : X, φ.Realize (Fin.snoc ![A, B] z) ↔ MemX z A ∨ MemX z B := by
    intro z; dsimp only [φ]; rw [Formula.Realize]; simp
  obtain ⟨W, hWSet, hW⟩ := ack_reflect (n := 2) φ ![A, B]
    (fun i => by fin_cases i <;> assumption)
    (fun x hx => by
      rcases (hreal x).mp hx with hxA | hxB
      · exact completeness_mem hA hxA
      · exact completeness_mem hB hxB)
  exact ⟨W, hWSet, fun z => (hW z).trans (hreal z)⟩

private lemma powerset_exists {W : X} (hW : IsSetX W) :
    ∃ P : X, IsSetX P ∧ ∀ s : X, MemX s P ↔ ∀ z : X, MemX z s → MemX z W := by
  let φ : memLang.Formula (Fin 2) :=
    BoundedFormula.all
      (BoundedFormula.imp
        (memB (&(0 : Fin 1)) (Term.var (Sum.inl (1 : Fin 2))))
        (memB (&(0 : Fin 1)) (Term.var (Sum.inl (0 : Fin 2)))))
  have hreal : ∀ s : X, φ.Realize (Fin.snoc ![W] s) ↔ ∀ z : X, MemX z s → MemX z W := by
    intro s; dsimp only [φ]; rw [Formula.Realize]; simp
  obtain ⟨P, hPSet, hP⟩ := ack_reflect (n := 1) φ ![W]
    (fun i => by fin_cases i; exact hW)
    (fun s hs => completeness_sub hW ((hreal s).mp hs))
  exact ⟨P, hPSet, fun s => (hP s).trans (hreal s)⟩

private lemma kpair_isSet {T₁ T₂ a b p : X} (hT₁ : IsSetX T₁) (hT₂ : IsSetX T₂)
    (ha : MemX a T₁) (hb : MemX b T₂) (hp : SIsKPair p a b) : IsSetX p := by
  obtain ⟨W, hWSet, hW⟩ := binUnion_exists hT₁ hT₂
  obtain ⟨P₁, hP₁Set, hP₁⟩ := powerset_exists hWSet
  obtain ⟨s₁, s₂, hps, hs₁, hs₂⟩ := hp
  have hs₁_in : MemX s₁ P₁ := (hP₁ s₁).mpr fun z hz => by
    have hza : z = a := (hs₁ z).mp hz
    exact (hW z).mpr (Or.inl (hza ▸ ha))
  have hs₂_in : MemX s₂ P₁ := (hP₁ s₂).mpr fun z hz => by
    rcases (hs₂ z).mp hz with rfl | rfl
    · exact (hW z).mpr (Or.inl ha)
    · exact (hW z).mpr (Or.inr hb)
  exact completeness_sub hP₁Set fun z hz => by
    rcases (hps z).mp hz with rfl | rfl
    · exact hs₁_in
    · exact hs₂_in

private lemma allSets_class_exists : ∃ C : X, ∀ w : X, MemX w C ↔ IsSetX w := by
  obtain ⟨C, hC⟩ := class_comp (X := X) (n := 0) (⊤ : ackLang.Formula (Fin 1)) Fin.elim0
  exact ⟨C, fun w => by simp [hC w]⟩

private lemma tc_exists {x : X} (hx : IsSetX x) :
    ∃ T : X, IsSetX T ∧ MemX x T ∧ ∀ a : X, MemX a T → ∀ b : X, MemX b a → MemX b T := by
  obtain ⟨C, hC⟩ := allSets_class_exists (X := X)
  let φ : memLang.Formula (Fin 2) :=
    BoundedFormula.all
      (BoundedFormula.imp
        (memB (Term.var (Sum.inl (0 : Fin 2))) (&(0 : Fin 1)) ⊓
          BoundedFormula.all
            (BoundedFormula.imp
              (memB (&(1 : Fin 2)) (&(0 : Fin 2)))
              (BoundedFormula.all
                (BoundedFormula.imp
                  (memB (&(2 : Fin 3)) (&(1 : Fin 3)))
                  (memB (&(2 : Fin 3)) (&(0 : Fin 3)))))))
        (memB (Term.var (Sum.inl (1 : Fin 2))) (&(0 : Fin 1))))
  have hreal : ∀ z : X, φ.Realize (Fin.snoc ![x] z) ↔
      ∀ t : X, (MemX x t ∧ ∀ a : X, MemX a t → ∀ b : X, MemX b a → MemX b t) → MemX z t := by
    intro z; dsimp only [φ]; rw [Formula.Realize]; simp
  obtain ⟨T, hTSet, hT⟩ := ack_reflect (n := 1) φ ![x]
    (fun i => by fin_cases i; exact hx)
    (fun z hz => by
      have hz' := (hreal z).mp hz C ⟨(hC x).mpr hx,
        fun a ha b hb => (hC b).mpr (completeness_mem ((hC a).mp ha) hb)⟩
      exact (hC z).mp hz')
  refine ⟨T, hTSet, ?_, ?_⟩
  · exact (hT x).mpr ((hreal x).mpr fun t ht => ht.1)
  · intro a ha b hb
    refine (hT b).mpr ((hreal b).mpr fun t ht => ?_)
    exact ht.2 a ((hreal a).mp ((hT a).mp ha) t ht) b hb

private lemma bisimS_refl_of_isSet {u : X} (hu : IsSetX u) : SBisimS u u := by
  obtain ⟨T, hTSet, huT, hTtrans⟩ := tc_exists hu
  let φ : memLang.Formula (Fin 2) :=
    BoundedFormula.ex
      (memB (&(0 : Fin 1)) (Term.var (Sum.inl (0 : Fin 2))) ⊓
        app3 fIsKPair (Sum.inl (1 : Fin 2)) (Sum.inr (0 : Fin 1)) (Sum.inr (0 : Fin 1)))
  have hreal : ∀ p : X, φ.Realize (Fin.snoc ![T] p) ↔
      ∃ a : X, MemX a T ∧ SIsKPair p a a := by
    intro p; dsimp only [φ]; rw [Formula.Realize]; simp [realize_fIsKPair]
  obtain ⟨R, _, hR⟩ := ack_reflect (n := 1) φ ![T]
    (fun i => by fin_cases i; exact hTSet)
    (fun p hp => by
      obtain ⟨a, haT, hpa⟩ := (hreal p).mp hp
      exact kpair_isSet hTSet hTSet haT haT hpa)
  have hRisBisim : SIsBisim R := by
    intro p hpR
    obtain ⟨a, haT, hpa⟩ := (hreal p).mp ((hR p).mp hpR)
    refine ⟨a, a, hpa, ?_, ?_⟩
    · intro a' ha'
      have ha'T : MemX a' T := hTtrans a haT a' ha'
      obtain ⟨q, _, hq⟩ := kpair_exists (completeness_mem hTSet ha'T) (completeness_mem hTSet ha'T)
      exact ⟨a', ha', q, (hR q).mpr ((hreal q).mpr ⟨a', ha'T, hq⟩), hq⟩
    · intro a' ha'
      have ha'T : MemX a' T := hTtrans a haT a' ha'
      obtain ⟨q, _, hq⟩ := kpair_exists (completeness_mem hTSet ha'T) (completeness_mem hTSet ha'T)
      exact ⟨a', ha', q, (hR q).mpr ((hreal q).mpr ⟨a', ha'T, hq⟩), hq⟩
  obtain ⟨p, _, hp⟩ := kpair_exists hu hu
  exact Or.inl ⟨R, hRisBisim, p, (hR p).mpr ((hreal p).mpr ⟨u, huT, hp⟩), hp⟩

private lemma bisimS_trans_of_isSet {u v w : X}
    (hu : IsSetX u) (hv : IsSetX v) (hw : IsSetX w)
    (huv : SBisimS u v) (hvw : SBisimS v w) : SBisimS u w := by
  obtain ⟨Tu, hTuSet, huTu, hTuTrans⟩ := tc_exists hu
  obtain ⟨Tv, hTvSet, hvTv, hTvTrans⟩ := tc_exists hv
  obtain ⟨Tw, hTwSet, hwTw, hTwTrans⟩ := tc_exists hw
  let φ : memLang.Formula (Fin 4) :=
    BoundedFormula.ex
      (memB (&(0 : Fin 1)) (Term.var (Sum.inl (0 : Fin 4))) ⊓
        BoundedFormula.ex
          (memB (&(1 : Fin 2)) (Term.var (Sum.inl (2 : Fin 4))) ⊓
            app3 fIsKPair (Sum.inl (3 : Fin 4)) (Sum.inr (0 : Fin 2)) (Sum.inr (1 : Fin 2)) ⊓
            BoundedFormula.ex
              (memB (&(2 : Fin 3)) (Term.var (Sum.inl (1 : Fin 4))) ⊓
                app2 fBisimS (Sum.inr (0 : Fin 3)) (Sum.inr (2 : Fin 3)) ⊓
                app2 fBisimS (Sum.inr (2 : Fin 3)) (Sum.inr (1 : Fin 3)))))
  have hreal : ∀ p : X, φ.Realize (Fin.snoc ![Tu, Tv, Tw] p) ↔
      ∃ a : X, MemX a Tu ∧ ∃ c : X, MemX c Tw ∧ SIsKPair p a c ∧
        ∃ b : X, MemX b Tv ∧ SBisimS a b ∧ SBisimS b c := by
    intro p; dsimp only [φ]; rw [Formula.Realize]
    simp [realize_fIsKPair, realize_fBisimS, and_assoc]
  obtain ⟨R, _, hR⟩ := ack_reflect (n := 3) φ ![Tu, Tv, Tw]
    (fun i => by fin_cases i <;> assumption)
    (fun p hp => by
      obtain ⟨a, ha, c, hc, hpac, _⟩ := (hreal p).mp hp
      exact kpair_isSet hTuSet hTwSet ha hc hpac)
  have hRisBisim : SIsBisim R := by
    intro p hpR
    obtain ⟨a, ha, c, hc, hpac, b, hb, hab, hbc⟩ := (hreal p).mp ((hR p).mp hpR)
    refine ⟨a, c, hpac, ?_, ?_⟩
    · intro a' ha'
      obtain ⟨b', hb', hab'⟩ := (bisimS_step hab).1 a' ha'
      obtain ⟨c', hc', hbc'⟩ := (bisimS_step hbc).1 b' hb'
      have ha'T : MemX a' Tu := hTuTrans a ha a' ha'
      have hb'T : MemX b' Tv := hTvTrans b hb b' hb'
      have hc'T : MemX c' Tw := hTwTrans c hc c' hc'
      obtain ⟨q, _, hq⟩ := kpair_exists
        (completeness_mem hTuSet ha'T) (completeness_mem hTwSet hc'T)
      exact ⟨c', hc', q, (hR q).mpr ((hreal q).mpr ⟨a', ha'T, c', hc'T, hq, b', hb'T, hab', hbc'⟩),
        hq⟩
    · intro c' hc'
      obtain ⟨b', hb', hbc'⟩ := (bisimS_step hbc).2 c' hc'
      obtain ⟨a', ha', hab'⟩ := (bisimS_step hab).2 b' hb'
      have ha'T : MemX a' Tu := hTuTrans a ha a' ha'
      have hb'T : MemX b' Tv := hTvTrans b hb b' hb'
      have hc'T : MemX c' Tw := hTwTrans c hc c' hc'
      obtain ⟨q, _, hq⟩ := kpair_exists
        (completeness_mem hTuSet ha'T) (completeness_mem hTwSet hc'T)
      exact ⟨a', ha', q, (hR q).mpr ((hreal q).mpr ⟨a', ha'T, c', hc'T, hq, b', hb'T, hab', hbc'⟩),
        hq⟩
  obtain ⟨p, _, hp⟩ := kpair_exists hu hw
  exact Or.inl ⟨R, hRisBisim, p,
    (hR p).mpr ((hreal p).mpr ⟨u, huTu, w, hwTw, hp, v, hvTv, huv, hvw⟩), hp⟩

private lemma wf_mem_of_isSet {x w : X} (hx : IsSetX x) (hwf : SWF x) (hwx : MemX w x) :
    SWF w := by
  rintro ⟨a, hwa, ha⟩
  obtain ⟨T, _, hwT, hTtrans⟩ := tc_exists (completeness_mem hx hwx)
  let φ : ackLang.Formula (Fin 4) :=
    (memRel (Term.var (Sum.inl (3 : Fin 4))) (Term.var (Sum.inl (0 : Fin 4))) ⊓
      memRel (Term.var (Sum.inl (3 : Fin 4))) (Term.var (Sum.inl (1 : Fin 4)))) ⊔
      BoundedFormula.equal (Term.var (Sum.inl (3 : Fin 4))) (Term.var (Sum.inl (2 : Fin 4)))
  obtain ⟨a', ha'⟩ := class_comp (n := 3) φ ![a, T, x]
  have hreal : ∀ y : X, φ.Realize (Fin.snoc ![a, T, x] y) ↔
      (MemX y a ∧ MemX y T) ∨ y = x := by
    intro y; dsimp only [φ]; rw [Formula.Realize]; simp
  apply hwf
  refine ⟨a', (ha' x).mpr ⟨hx, (hreal x).mpr (Or.inr rfl)⟩, ?_⟩
  intro y hy
  obtain ⟨hySet, hycond⟩ := (ha' y).mp hy
  rcases (hreal y).mp hycond with ⟨hya, hyT⟩ | rfl
  · obtain ⟨z, hzy, hza⟩ := ha y hya
    exact ⟨z, hzy, (ha' z).mpr ⟨completeness_mem hySet hzy,
      (hreal z).mpr (Or.inl ⟨hza, hTtrans y hyT z hzy⟩)⟩⟩
  · exact ⟨w, hwx, (ha' w).mpr ⟨completeness_mem hx hwx, (hreal w).mpr (Or.inl ⟨hwa, hwT⟩)⟩⟩

private lemma wf_induction {n : ℕ} (φ : ackLang.Formula (Fin (n + 1))) (ps : Fin n → X)
    (hstep : ∀ u : X, IsSetX u →
      (∀ w : X, MemX w u → φ.Realize (Fin.snoc ps w)) → φ.Realize (Fin.snoc ps u)) :
    ∀ x : X, IsSetX x → SWF x → φ.Realize (Fin.snoc ps x) := by
  intro x hx hwf
  by_contra hnx
  obtain ⟨T, _, hxT, hTtrans⟩ := tc_exists hx
  let ψ : ackLang.Formula (Fin (n + 2)) :=
    memRel (Term.var (Sum.inl (Fin.last (n + 1))))
      (Term.var (Sum.inl (Fin.castSucc (Fin.last n)))) ⊓
      BoundedFormula.not
        (Formula.relabel
          (Fin.lastCases (Fin.last (n + 1)) (fun i => Fin.castSucc (Fin.castSucc i))) φ)
  have hreal : ∀ y : X, ψ.Realize (Fin.snoc (Fin.snoc ps T) y) ↔
      MemX y T ∧ ¬ φ.Realize (Fin.snoc ps y) := by
    intro y
    dsimp only [ψ]
    rw [Formula.realize_inf, Formula.realize_not, Formula.realize_relabel, Formula.Realize,
      realize_memRel]
    simp only [Term.realize_var, Sum.elim_inl, Fin.snoc_last, Fin.snoc_castSucc]
    refine and_congr Iff.rfl (not_congr (iff_of_eq (congrArg (Formula.Realize (M := X) φ) ?_)))
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Function.comp_apply]
  obtain ⟨a, ha⟩ := class_comp (n := n + 1) ψ (Fin.snoc ps T)
  apply hwf
  refine ⟨a, (ha x).mpr ⟨hx, (hreal x).mpr ⟨hxT, hnx⟩⟩, ?_⟩
  intro y hy
  obtain ⟨hySet, hycond⟩ := (ha y).mp hy
  obtain ⟨hyT, hny⟩ := (hreal y).mp hycond
  by_contra hall
  push Not at hall
  apply hny
  refine hstep y hySet fun w hwy => ?_
  by_contra hnw
  exact hall w hwy ((ha w).mpr ⟨completeness_mem hySet hwy,
    (hreal w).mpr ⟨hTtrans y hyT w hwy, hnw⟩⟩)

private lemma bisimS_preserves_isSet_wf {u v : X}
    (hu : IsSetX u) (hwf : SWF u) (huv : SBisimS u v) : IsSetX v ∧ SWF v := by
  let χ : ackLang.Formula (Fin 1) :=
    BoundedFormula.all
      (BoundedFormula.imp
        (memToAck.onBoundedFormula (app2 fBisimS (Sum.inl (0 : Fin 1)) (Sum.inr (0 : Fin 1))))
        (isSetRel (&(0 : Fin 1)) ⊓
          memToAck.onBoundedFormula (app1 fWF (Sum.inr (0 : Fin 1)))))
  have hreal : ∀ a : X, χ.Realize ![a] ↔ ∀ b : X, SBisimS a b → IsSetX b ∧ SWF b := by
    intro a; dsimp only [χ]; rw [Formula.Realize]; simp [realize_fBisimS, realize_fWF]
  have hmain : χ.Realize (Fin.snoc Fin.elim0 u) := by
    refine wf_induction (n := 0) χ Fin.elim0 ?_ u hu hwf
    intro a ha ih
    have hsnoc : ∀ t : X, Fin.snoc Fin.elim0 t = ![t] := by
      intro t; funext i; fin_cases i; rfl
    rw [hsnoc, hreal]
    intro b hab
    let θ : memLang.Formula (Fin 2) :=
      BoundedFormula.ex
        (memB (&(0 : Fin 1)) (Term.var (Sum.inl (0 : Fin 2))) ⊓
          app2 fBisimS (Sum.inr (0 : Fin 1)) (Sum.inl (1 : Fin 2)))
    have hθ : ∀ v' : X, θ.Realize (Fin.snoc ![a] v') ↔
        ∃ a' : X, MemX a' a ∧ SBisimS a' v' := by
      intro v'; dsimp only [θ]; rw [Formula.Realize]; simp [realize_fBisimS]
    obtain ⟨U, hUSet, hU⟩ := ack_reflect (n := 1) θ ![a]
      (fun i => by fin_cases i; exact ha)
      (fun v' hv' => by
        obtain ⟨a', ha'a, ha'v'⟩ := (hθ v').mp hv'
        have ih' := ih a' ha'a
        rw [hsnoc, hreal] at ih'
        exact (ih' v' ha'v').1)
    have hbsub : ∀ b' : X, MemX b' b → MemX b' U := by
      intro b' hb'
      obtain ⟨a', ha'a, ha'b'⟩ := (bisimS_step hab).2 b' hb'
      exact (hU b').mpr ((hθ b').mpr ⟨a', ha'a, ha'b'⟩)
    refine ⟨completeness_sub hUSet hbsub, wf_of_forall_mem fun b' hb' => ?_⟩
    obtain ⟨a', ha'a, ha'b'⟩ := (bisimS_step hab).2 b' hb'
    have ih' := ih a' ha'a
    rw [hsnoc, hreal] at ih'
    exact (ih' b' ha'b').2
  have hsnoc : Fin.snoc Fin.elim0 u = ![u] := by funext i; fin_cases i; rfl
  rw [hsnoc, hreal] at hmain
  exact hmain v huv

private lemma approx_iff_bisimS_of_isSet_wf {u v : X} (hu : IsSetX u) (hwf : SWF u) :
    SApprox u v ↔ SBisimS u v := by
  constructor
  · intro hap
    exact (hap u).mp (bisimS_refl_of_isSet hu)
  · intro huv t
    obtain ⟨hv, hvwf⟩ := bisimS_preserves_isSet_wf hu hwf huv
    constructor
    · intro htu
      have ht : IsSetX t := (bisimS_preserves_isSet_wf hu hwf (bisimS_symm htu)).1
      exact bisimS_trans_of_isSet ht hu hv htu huv
    · intro htv
      have ht : IsSetX t := (bisimS_preserves_isSet_wf hv hvwf (bisimS_symm htv)).1
      exact bisimS_trans_of_isSet ht hv hu htv (bisimS_symm huv)

private lemma bisimS_of_eqRel_on_isSet {u v : X} (hu : IsSetX u) (hv : IsSetX v)
    (hfor : ∀ u' : X, MemX u' u → ∃ v' : X, MemX v' v ∧ SBisimS u' v')
    (hback : ∀ v' : X, MemX v' v → ∃ u' : X, MemX u' u ∧ SBisimS u' v') :
    SBisimS u v := by
  obtain ⟨Tu, hTuSet, huTu, hTuTrans⟩ := tc_exists hu
  obtain ⟨Tv, hTvSet, hvTv, hTvTrans⟩ := tc_exists hv
  let φ : memLang.Formula (Fin 5) :=
    BoundedFormula.ex
      (memB (&(0 : Fin 1)) (Term.var (Sum.inl (0 : Fin 5))) ⊓
        BoundedFormula.ex
          (memB (&(1 : Fin 2)) (Term.var (Sum.inl (1 : Fin 5))) ⊓
            app3 fIsKPair (Sum.inl (4 : Fin 5)) (Sum.inr (0 : Fin 2)) (Sum.inr (1 : Fin 2)) ⊓
            (app2 fBisimS (Sum.inr (0 : Fin 2)) (Sum.inr (1 : Fin 2)) ⊔
              (BoundedFormula.equal (&(0 : Fin 2)) (Term.var (Sum.inl (2 : Fin 5))) ⊓
                BoundedFormula.equal (&(1 : Fin 2)) (Term.var (Sum.inl (3 : Fin 5)))))))
  have hreal : ∀ p : X, φ.Realize (Fin.snoc ![Tu, Tv, u, v] p) ↔
      ∃ a : X, MemX a Tu ∧ ∃ b : X, MemX b Tv ∧ SIsKPair p a b ∧
        (SBisimS a b ∨ (a = u ∧ b = v)) := by
    intro p; dsimp only [φ]; rw [Formula.Realize]
    simp [realize_fIsKPair, realize_fBisimS, and_assoc]
  obtain ⟨R, _, hR⟩ := ack_reflect (n := 4) φ ![Tu, Tv, u, v]
    (fun i => by fin_cases i <;> assumption)
    (fun p hp => by
      obtain ⟨a, ha, b, hb, hpab, _⟩ := (hreal p).mp hp
      exact kpair_isSet hTuSet hTvSet ha hb hpab)
  have hRisBisim : SIsBisim R := by
    intro p hpR
    obtain ⟨a, ha, b, hb, hpab, hcond⟩ := (hreal p).mp ((hR p).mp hpR)
    refine ⟨a, b, hpab, ?_, ?_⟩
    · intro a' ha'
      have ⟨b', hb', hab'⟩ : ∃ b' : X, MemX b' b ∧ SBisimS a' b' := by
        rcases hcond with hab | ⟨rfl, rfl⟩
        · exact (bisimS_step hab).1 a' ha'
        · exact hfor a' ha'
      have ha'T : MemX a' Tu := hTuTrans a ha a' ha'
      have hb'T : MemX b' Tv := hTvTrans b hb b' hb'
      obtain ⟨q, _, hq⟩ := kpair_exists
        (completeness_mem hTuSet ha'T) (completeness_mem hTvSet hb'T)
      exact ⟨b', hb', q, (hR q).mpr ((hreal q).mpr ⟨a', ha'T, b', hb'T, hq, Or.inl hab'⟩), hq⟩
    · intro b' hb'
      have ⟨a', ha', hab'⟩ : ∃ a' : X, MemX a' a ∧ SBisimS a' b' := by
        rcases hcond with hab | ⟨rfl, rfl⟩
        · exact (bisimS_step hab).2 b' hb'
        · exact hback b' hb'
      have ha'T : MemX a' Tu := hTuTrans a ha a' ha'
      have hb'T : MemX b' Tv := hTvTrans b hb b' hb'
      obtain ⟨q, _, hq⟩ := kpair_exists
        (completeness_mem hTuSet ha'T) (completeness_mem hTvSet hb'T)
      exact ⟨a', ha', q, (hR q).mpr ((hreal q).mpr ⟨a', ha'T, b', hb'T, hq, Or.inl hab'⟩), hq⟩
  obtain ⟨p, _, hp⟩ := kpair_exists hu hv
  exact Or.inl ⟨R, hRisBisim, p,
    (hR p).mpr ((hreal p).mpr ⟨u, huTu, v, hvTv, hp, Or.inr ⟨rfl, rfl⟩⟩), hp⟩

private lemma eqRel_iff_bisimS_of_isSet_wf {u z : X} (hu : IsSetX u) (hwf : SWF u) :
    SEqRel u z ↔ SBisimS u z := by
  constructor
  · intro heq
    let θ : memLang.Formula (Fin 2) :=
      BoundedFormula.ex
        (memB (&(0 : Fin 1)) (Term.var (Sum.inl (0 : Fin 2))) ⊓
          app2 fBisimS (Sum.inr (0 : Fin 1)) (Sum.inl (1 : Fin 2)))
    have hθ : ∀ v' : X, θ.Realize (Fin.snoc ![u] v') ↔
        ∃ u' : X, MemX u' u ∧ SBisimS u' v' := by
      intro v'; dsimp only [θ]; rw [Formula.Realize]; simp [realize_fBisimS]
    obtain ⟨U, hUSet, hU⟩ := ack_reflect (n := 1) θ ![u]
      (fun i => by fin_cases i; exact hu)
      (fun v' hv' => by
        obtain ⟨u', hu'u, hu'v'⟩ := (hθ v').mp hv'
        exact (bisimS_preserves_isSet_wf (completeness_mem hu hu'u)
          (wf_mem_of_isSet hu hwf hu'u) hu'v').1)
    have hzSet : IsSetX z := completeness_sub hUSet fun z' hz' => by
      obtain ⟨u', hu'u, hu'z'⟩ := heq.2 z' hz'
      have hb : SBisimS u' z' := (approx_iff_bisimS_of_isSet_wf (completeness_mem hu hu'u)
        (wf_mem_of_isSet hu hwf hu'u)).mp hu'z'
      exact (hU z').mpr ((hθ z').mpr ⟨u', hu'u, hb⟩)
    refine bisimS_of_eqRel_on_isSet hu hzSet ?_ ?_
    · intro u' hu'u
      obtain ⟨z', hz'z, hu'z'⟩ := heq.1 u' hu'u
      exact ⟨z', hz'z, (approx_iff_bisimS_of_isSet_wf (completeness_mem hu hu'u)
        (wf_mem_of_isSet hu hwf hu'u)).mp hu'z'⟩
    · intro z' hz'z
      obtain ⟨u', hu'u, hu'z'⟩ := heq.2 z' hz'z
      exact ⟨u', hu'u, (approx_iff_bisimS_of_isSet_wf (completeness_mem hu hu'u)
        (wf_mem_of_isSet hu hwf hu'u)).mp hu'z'⟩
  · intro huz
    refine ⟨fun u' hu'u => ?_, fun z' hz'z => ?_⟩
    · obtain ⟨z', hz'z, hu'z'⟩ := (bisimS_step huz).1 u' hu'u
      exact ⟨z', hz'z, (approx_iff_bisimS_of_isSet_wf (completeness_mem hu hu'u)
        (wf_mem_of_isSet hu hwf hu'u)).mpr hu'z'⟩
    · obtain ⟨u', hu'u, hu'z'⟩ := (bisimS_step huz).2 z' hz'z
      exact ⟨u', hu'u, (approx_iff_bisimS_of_isSet_wf (completeness_mem hu hu'u)
        (wf_mem_of_isSet hu hwf hu'u)).mpr hu'z'⟩

private lemma good1_of_isSet_wf {u : X} (hu : IsSetX u) (hwf : SWF u) : SGood1 u :=
  ⟨hwf, fun _ => (eqRel_iff_bisimS_of_isSet_wf hu hwf).trans
    (approx_iff_bisimS_of_isSet_wf hu hwf).symm⟩

private lemma isSetI_congr {x y : X} (hx : SIsSetI x) (hxy : SEqRel x y) : SIsSetI y :=
  bisimS_preserves_isSet_wf hx.1 hx.2 ((eqRel_iff_bisimS_of_isSet_wf hx.1 hx.2).mp hxy)

private lemma hgood_of_isSet_wf {u : X} (hu : IsSetX u) (hwf : SWF u) : SHGood u := by
  obtain ⟨T, _, huT, hTtrans⟩ := tc_exists hu
  let φ : ackLang.Formula (Fin 2) :=
    memRel (Term.var (Sum.inl (1 : Fin 2))) (Term.var (Sum.inl (0 : Fin 2))) ⊓
      memToAck.onBoundedFormula (app1 fWF (Sum.inl (1 : Fin 2)))
  have hreal : ∀ a : X, φ.Realize (Fin.snoc ![T] a) ↔ MemX a T ∧ SWF a := by
    intro a; dsimp only [φ]; rw [Formula.Realize]; simp [realize_fWF]
  obtain ⟨T', hT'⟩ := class_comp (n := 1) φ ![T]
  refine ⟨T', (hT' u).mpr ⟨hu, (hreal u).mpr ⟨huT, hwf⟩⟩, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨haSet, hacond⟩ := (hT' a).mp ha
    obtain ⟨haT, hawf⟩ := (hreal a).mp hacond
    exact (hT' b).mpr ⟨completeness_mem haSet hb,
      (hreal b).mpr ⟨hTtrans a haT b hb, wf_mem_of_isSet haSet hawf hb⟩⟩
  · intro a ha
    obtain ⟨haSet, hacond⟩ := (hT' a).mp ha
    obtain ⟨_, hawf⟩ := (hreal a).mp hacond
    exact good1_of_isSet_wf haSet hawf

private lemma domain_of_isSet_wf {x : X} (hx : IsSetX x) (hwf : SWF x) : SDomain x :=
  fun _ hux => hgood_of_isSet_wf (completeness_mem hx hux) (wf_mem_of_isSet hx hwf hux)

end SetTheoryInAWithoutExt

section QuotientModel

variable (X : Type) [ackLang.Structure X] [X ⊨ ackermannWithoutExt]

/-- The subtype of elements in the definable domain `δ`. -/
private abbrev DomSub (X : Type) [ackLang.Structure X] := {x : X // SDomain x}

/-- Equivalence relation `SEqRel` on `DomSub X`. -/
private def domSetoid : Setoid (DomSub X) where
  r x y := SEqRel x.1 y.1
  iseqv := ⟨fun x => eqRel_refl x.1, fun h => eqRel_symm h, fun h1 h2 => eqRel_trans h1 h2⟩

/-- The interpreted quotient carrier `X^I = δ(X) / E`. -/
private abbrev QuotModel (X : Type) [ackLang.Structure X] [X ⊨ ackermannWithoutExt] : Type :=
  Quotient (domSetoid X)

private lemma nonempty_quotModel_proof : Nonempty (QuotModel X) := by
  obtain ⟨e, heSet, he⟩ := empty_exists (X := X)
  have hewf : SWF e := wf_of_forall_mem fun w hw => False.elim (he w hw)
  exact ⟨Quotient.mk (domSetoid X) ⟨e, domain_of_isSet_wf heSet hewf⟩⟩

private instance nonempty_quotModel : Nonempty (QuotModel X) :=
  nonempty_quotModel_proof X

/-- The `ackLang`-structure on `QuotModel X`. -/
private instance quotStruct : ackLang.Structure (QuotModel X) where
  funMap f _ := Empty.elim f
  RelMap
    | .isSet, v =>
      Quotient.liftOn (v 0) (fun x => SIsSetI x.1) (fun _ _ hxy =>
        propext ⟨fun h => isSetI_congr h hxy, fun h => isSetI_congr h (eqRel_symm hxy)⟩)
    | .mem, v =>
      Quotient.liftOn₂ (v 0) (v 1) (fun x y => SMemI x.1 y.1) (fun _ y₁ _ y₂ hx hy =>
        propext ⟨fun h => memI_congr y₁.2 hx hy h,
          fun h => memI_congr y₂.2 (eqRel_symm hx) (eqRel_symm hy) h⟩)

/-- Fundamental theorem of interpretations: `I.translate φ` in `X` iff `φ` in `QuotModel X`. -/
private lemma realize_translate_iff {α : Type*} :
    ∀ {n : ℕ} (φ : ackLang.BoundedFormula α n)
      (v : α → DomSub X) (xs : Fin n → DomSub X),
      (ackInterp.translate φ).Realize (fun a => (v a).1) (fun i => (xs i).1) ↔
        φ.Realize (fun a => Quotient.mk (domSetoid X) (v a))
          (fun i => Quotient.mk (domSetoid X) (xs i))
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
    rw [AckInterpretation.translate, realize_relabel_formula]
    have h1 : ∀ t : ackLang.Term (α ⊕ Fin _),
        t.realize (Sum.elim (fun a => Quotient.mk (domSetoid X) (v a))
          (fun i => Quotient.mk (domSetoid X) (xs i))) =
        Quotient.mk (domSetoid X) (Sum.elim v xs (termVar t)) := by
      intro t
      cases t with
      | var ab => cases ab <;> rfl
      | func f _ => exact Empty.elim f
    have h2 : Sum.elim (fun a => (v a).1) (fun i => (xs i).1) ∘ ![termVar t₁, termVar t₂] =
        ![(Sum.elim v xs (termVar t₁)).1, (Sum.elim v xs (termVar t₂)).1] := by
      funext i
      fin_cases i
      · cases termVar t₁ <;> rfl
      · cases termVar t₂ <;> rfl
    rw [h2, realize_ackInterp_eqRel, BoundedFormula.Realize, h1 t₁, h1 t₂, Quotient.eq]
    rfl
  | _, .rel .isSet ts, v, xs => by
    rw [AckInterpretation.translate, realize_relabel_formula]
    have h1 : (ts 0).realize (Sum.elim (fun a => Quotient.mk (domSetoid X) (v a))
          (fun i => Quotient.mk (domSetoid X) (xs i))) =
        Quotient.mk (domSetoid X) (Sum.elim v xs (termVar (ts 0))) := by
      cases h : ts 0 with
      | var ab => cases ab <;> rfl
      | func f _ => exact Empty.elim f
    have h2 : Sum.elim (fun a => (v a).1) (fun i => (xs i).1) ∘ ![termVar (ts 0)] =
        ![(Sum.elim v xs (termVar (ts 0))).1] := by
      funext i
      fin_cases i
      cases termVar (ts 0) <;> rfl
    rw [h2, realize_ackInterp_isSetFormula]
    change SIsSetI _ ↔ Structure.RelMap (L := ackLang) AckRel.isSet
      (fun i : Fin 1 => (ts i).realize (Sum.elim (fun a => Quotient.mk (domSetoid X) (v a))
        (fun i => Quotient.mk (domSetoid X) (xs i))))
    have hts : (fun i : Fin 1 => (ts i).realize (Sum.elim (fun a => Quotient.mk (domSetoid X) (v a))
        (fun i => Quotient.mk (domSetoid X) (xs i)))) =
        ![Quotient.mk (domSetoid X) (Sum.elim v xs (termVar (ts 0)))] := by
      funext i; fin_cases i; exact h1
    rw [hts]
    rfl
  | _, .rel .mem ts, v, xs => by
    rw [AckInterpretation.translate, realize_relabel_formula]
    have h1 : ∀ k : Fin 2, (ts k).realize (Sum.elim (fun a => Quotient.mk (domSetoid X) (v a))
          (fun i => Quotient.mk (domSetoid X) (xs i))) =
        Quotient.mk (domSetoid X) (Sum.elim v xs (termVar (ts k))) := by
      intro k
      cases h : ts k with
      | var ab => cases ab <;> rfl
      | func f _ => exact Empty.elim f
    have h2 : Sum.elim (fun a => (v a).1) (fun i => (xs i).1) ∘ ![termVar (ts 0), termVar (ts 1)] =
        ![(Sum.elim v xs (termVar (ts 0))).1, (Sum.elim v xs (termVar (ts 1))).1] := by
      funext i
      fin_cases i
      · cases termVar (ts 0) <;> rfl
      · cases termVar (ts 1) <;> rfl
    rw [h2, realize_ackInterp_memFormula]
    change SMemI _ _ ↔ Structure.RelMap (L := ackLang) AckRel.mem
      (fun i : Fin 2 => (ts i).realize (Sum.elim (fun a => Quotient.mk (domSetoid X) (v a))
        (fun i => Quotient.mk (domSetoid X) (xs i))))
    have hts : (fun i : Fin 2 => (ts i).realize (Sum.elim (fun a => Quotient.mk (domSetoid X) (v a))
        (fun i => Quotient.mk (domSetoid X) (xs i)))) =
        ![Quotient.mk (domSetoid X) (Sum.elim v xs (termVar (ts 0))),
          Quotient.mk (domSetoid X) (Sum.elim v xs (termVar (ts 1)))] := by
      funext i; fin_cases i
      · exact h1 0
      · exact h1 1
    rw [hts]
    rfl
  | _, .imp φ₁ φ₂, v, xs => by
    simp only [AckInterpretation.translate, BoundedFormula.realize_imp]
    rw [realize_translate_iff φ₁, realize_translate_iff φ₂]
  | n, .all φ, v, xs => by
    simp only [AckInterpretation.translate, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, realize_relabel_formula]
    constructor
    · intro h q
      refine Quotient.inductionOn q fun a => ?_
      have hdom : ackInterp.domain.Realize
          (Sum.elim (fun a => (v a).1) (Fin.snoc (fun i => (xs i).1) a.1) ∘
            ![Sum.inr (Fin.last n)]) := by
        have heq : Sum.elim (fun a => (v a).1) (Fin.snoc (fun i => (xs i).1) a.1) ∘
            ![Sum.inr (Fin.last n)] = ![a.1] := by
          funext i; fin_cases i; simp [Function.comp_apply]
        rw [heq, realize_ackInterp_domain]
        exact a.2
      have hstep := h a.1 hdom
      have hsnoc1 : Fin.snoc (fun i => (xs i).1) a.1 =
          fun i => ((Fin.snoc xs a : Fin (n + 1) → DomSub X) i).1 := by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      have hsnoc2 : Fin.snoc (fun i => Quotient.mk (domSetoid X) (xs i))
          (Quotient.mk (domSetoid X) a) =
          fun i => Quotient.mk (domSetoid X) ((Fin.snoc xs a : Fin (n + 1) → DomSub X) i) := by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hsnoc1] at hstep
      rw [hsnoc2]
      exact (realize_translate_iff φ v (Fin.snoc xs a)).mp hstep
    · intro h a ha
      have hdom : SDomain a := by
        have heq : Sum.elim (fun a => (v a).1) (Fin.snoc (fun i => (xs i).1) a) ∘
            ![Sum.inr (Fin.last n)] = ![a] := by
          funext i; fin_cases i; simp [Function.comp_apply]
        rw [heq, realize_ackInterp_domain] at ha
        exact ha
      let a' : DomSub X := ⟨a, hdom⟩
      have hq := h (Quotient.mk (domSetoid X) a')
      have hsnoc1 : Fin.snoc (fun i => (xs i).1) a =
          fun i => ((Fin.snoc xs a' : Fin (n + 1) → DomSub X) i).1 := by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [a']
      have hsnoc2 : Fin.snoc (fun i => Quotient.mk (domSetoid X) (xs i))
          (Quotient.mk (domSetoid X) a') =
          fun i => Quotient.mk (domSetoid X) ((Fin.snoc xs a' : Fin (n + 1) → DomSub X) i) := by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hsnoc2] at hq
      rw [hsnoc1]
      exact (realize_translate_iff φ v (Fin.snoc xs a')).mpr hq

private lemma realize_translate_sentence_iff (σ : ackLang.Sentence) :
    X ⊨ ackInterp.translate σ ↔ QuotModel X ⊨ σ := by
  have h := realize_translate_iff X σ Empty.elim Fin.elim0
  have h1 : (fun a : Empty => (Empty.elim a : DomSub X).1) = default := by
    funext a; exact Empty.elim a
  have h2 : (fun i : Fin 0 => (Fin.elim0 i : DomSub X).1) = default := by
    funext i; exact Fin.elim0 i
  have h3 : (fun a : Empty => Quotient.mk (domSetoid X) (Empty.elim a)) = default := by
    funext a; exact Empty.elim a
  have h4 : (fun i : Fin 0 => Quotient.mk (domSetoid X) (Fin.elim0 i)) = default := by
    funext i; exact Fin.elim0 i
  simpa only [Sentence.Realize, Formula.Realize, h1, h2, h3, h4] using h

private lemma quot_models_extensionality : QuotModel X ⊨ extensionalityAxiom := by
  simp only [extensionalityAxiom, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_iff, realize_equal_bf, realize_memRel,
    realize_boundVar, snoc_fin3_0, snoc_fin3_1, snoc_fin3_2, snoc_fin2_0, snoc_fin2_1, snoc_fin1_0]
  intro qx qy h
  refine Quotient.inductionOn₂ qx qy (fun x y h => ?_) h
  rw [Quotient.eq]
  refine ⟨fun u hux => ?_, fun v hvy => ?_⟩
  · obtain ⟨hudom, hugood⟩ := domain_mem x.2 hux
    have huin : SMemI u x.1 := ⟨u, hux, eqRel_refl u⟩
    have huy : SMemI u y.1 := (h (Quotient.mk (domSetoid X) ⟨u, hudom⟩)).mp huin
    obtain ⟨v, hvy, huv⟩ := huy
    exact ⟨v, hvy, (hugood.2 v).mp huv⟩
  · obtain ⟨hvdom, hvgood⟩ := domain_mem y.2 hvy
    have hvin : SMemI v y.1 := ⟨v, hvy, eqRel_refl v⟩
    have hvx : SMemI v x.1 := (h (Quotient.mk (domSetoid X) ⟨v, hvdom⟩)).mpr hvin
    obtain ⟨u, hux, hvu⟩ := hvx
    exact ⟨u, hux, approx_symm ((hvgood.2 u).mp hvu)⟩

private lemma quot_models_completeness : QuotModel X ⊨ completenessAxiom := by
  simp only [completenessAxiom, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    realize_isSetRel, realize_memRel, realize_boundVar, snoc_fin3_0, snoc_fin3_1, snoc_fin3_2,
    snoc_fin2_0, snoc_fin2_1, snoc_fin1_0]
  intro qx qy h
  refine Quotient.inductionOn₂ qx qy (fun x y h => ?_) h
  obtain ⟨hxSetI, hcond⟩ := h
  rcases hcond with hyx | hsub
  · obtain ⟨u, hux, hyu⟩ := hyx
    have huSetI : SIsSetI u :=
      ⟨completeness_mem hxSetI.1 hux, wf_mem_of_isSet hxSetI.1 hxSetI.2 hux⟩
    exact isSetI_congr huSetI (eqRel_symm hyu)
  · let θ : memLang.Formula (Fin 2) :=
      BoundedFormula.ex
        (memB (&(0 : Fin 1)) (Term.var (Sum.inl (0 : Fin 2))) ⊓
          app2 fBisimS (Sum.inr (0 : Fin 1)) (Sum.inl (1 : Fin 2)))
    have hθ : ∀ v' : X, θ.Realize (Fin.snoc ![x.1] v') ↔
        ∃ u : X, MemX u x.1 ∧ SBisimS u v' := by
      intro v'; dsimp only [θ]; rw [Formula.Realize]; simp [realize_fBisimS]
    obtain ⟨U, hUSet, hU⟩ := ack_reflect (n := 1) θ ![x.1]
      (fun i => by fin_cases i; exact hxSetI.1)
      (fun v' hv' => by
        obtain ⟨u, hux, huv'⟩ := (hθ v').mp hv'
        exact (bisimS_preserves_isSet_wf (completeness_mem hxSetI.1 hux)
          (wf_mem_of_isSet hxSetI.1 hxSetI.2 hux) huv').1)
    have hysub : ∀ v : X, MemX v y.1 → MemX v U := by
      intro v hvy
      obtain ⟨hvdom, _⟩ := domain_mem y.2 hvy
      have hvx : SMemI v x.1 := hsub (Quotient.mk (domSetoid X) ⟨v, hvdom⟩) ⟨v, hvy, eqRel_refl v⟩
      obtain ⟨u, hux, hvu⟩ := hvx
      have huvb : SBisimS u v := (eqRel_iff_bisimS_of_isSet_wf (completeness_mem hxSetI.1 hux)
        (wf_mem_of_isSet hxSetI.1 hxSetI.2 hux)).mp (eqRel_symm hvu)
      exact (hU v).mpr ((hθ v).mpr ⟨u, hux, huvb⟩)
    exact ⟨completeness_sub hUSet hysub,
      wf_of_forall_mem fun v hvy => (domain_mem y.2 hvy).2.1⟩

private lemma quot_models_classComp {n : ℕ} (φ : ackLang.BoundedFormula Empty (n + 1)) :
    QuotModel X ⊨ classCompAxiom φ := by
  simp only [classCompAxiom, Sentence.Realize, BoundedFormula.realize_alls,
    BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_memRel, realize_isSetRel, realize_boundVar]
  have hdef : (default : Empty → QuotModel X) = Empty.elim := funext fun e => Empty.elim e
  rw [hdef]
  intro qps
  have hlift : ∃ ps : Fin n → DomSub X, ∀ i : Fin n, Quotient.mk (domSetoid X) (ps i) = qps i := by
    refine ⟨fun i => Quotient.out (qps i), fun i => Quotient.out_eq (qps i)⟩
  obtain ⟨ps, hps⟩ := hlift
  have hqps : qps = fun i => Quotient.mk (domSetoid X) (ps i) := funext fun i => (hps i).symm
  rw [hqps]
  let ψ : ackLang.BoundedFormula Empty (n + 1) :=
    memToAck.onBoundedFormula (app1 fWF (Sum.inr (Fin.last n))) ⊓ ackInterp.translate φ
  obtain ⟨c, hc⟩ := class_comp_raw ψ (fun i => (ps i).1)
  have hcreal : ∀ u : X, MemX u c ↔
      SIsSetI u ∧ (ackInterp.translate φ).Realize Empty.elim (Fin.snoc (fun i => (ps i).1) u) := by
    intro u
    rw [hc u]
    simp only [ψ, BoundedFormula.realize_inf, LHom.realize_onBoundedFormula, realize_app1,
      Sum.elim_inr, Fin.snoc_last, realize_fWF, SIsSetI, and_assoc]
  have hcdom : SDomain c := fun u huc =>
    hgood_of_isSet_wf ((hcreal u).mp huc).1.1 ((hcreal u).mp huc).1.2
  refine ⟨Quotient.mk (domSetoid X) ⟨c, hcdom⟩, fun qx => ?_⟩
  refine Quotient.inductionOn qx fun x => ?_
  rw [realize_liftAt_last]
  simp only [Fin.snoc_last, Fin.snoc_castSucc]
  change SMemI x.1 c ↔ SIsSetI x.1 ∧
    φ.Realize Empty.elim
      (Fin.snoc (fun i => Quotient.mk (domSetoid X) (ps i)) (Quotient.mk (domSetoid X) x))
  have hsnoc1 : ∀ (a : DomSub X),
      Fin.snoc (fun i => (ps i).1) a.1 =
        fun i => ((Fin.snoc ps a : Fin (n + 1) → DomSub X) i).1 := by
    intro a; funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  have hsnoc2 : ∀ (a : DomSub X),
      Fin.snoc (fun i => Quotient.mk (domSetoid X) (ps i)) (Quotient.mk (domSetoid X) a) =
      fun i => Quotient.mk (domSetoid X) ((Fin.snoc ps a : Fin (n + 1) → DomSub X) i) := by
    intro a; funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  have hE : (fun a : Empty => (Empty.elim a : DomSub X).1) = Empty.elim := by
    funext a; exact Empty.elim a
  have hE2 : (fun a : Empty => Quotient.mk (domSetoid X) (Empty.elim a)) = Empty.elim := by
    funext a; exact Empty.elim a
  constructor
  · rintro ⟨u, huc, hxu⟩
    obtain ⟨huSetI, huφ⟩ := (hcreal u).mp huc
    let u' : DomSub X := ⟨u, domain_of_isSet_wf huSetI.1 huSetI.2⟩
    have hqu : Quotient.mk (domSetoid X) x = Quotient.mk (domSetoid X) u' :=
      Quotient.sound hxu
    rw [hsnoc1 u'] at huφ
    have htr := (realize_translate_iff X φ Empty.elim (Fin.snoc ps u')).mp (by simpa [hE] using huφ)
    rw [hE2, ← hsnoc2 u', ← hqu] at htr
    exact ⟨isSetI_congr huSetI (eqRel_symm hxu), htr⟩
  · rintro ⟨hxSetI, hxφ⟩
    rw [hsnoc2 x] at hxφ
    have htr := (realize_translate_iff X φ Empty.elim (Fin.snoc ps x)).mpr
      (by simpa [hE2] using hxφ)
    rw [hE, ← hsnoc1 x] at htr
    exact ⟨x.1, (hcreal x.1).mpr ⟨hxSetI, htr⟩, eqRel_refl x.1⟩

private lemma quot_models_ackermannSchema {n : ℕ} (φ : memLang.BoundedFormula Empty (n + 1)) :
    QuotModel X ⊨ ackermannSchemaAxiom φ := by
  simp only [ackermannSchemaAxiom, Sentence.Realize, BoundedFormula.realize_alls,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, realize_allParamsSet,
    realize_isSetRel, realize_memRel, realize_boundVar]
  have hdef : (default : Empty → QuotModel X) = Empty.elim := funext fun e => Empty.elim e
  rw [hdef]
  intro qps
  have hlift : ∃ ps : Fin n → DomSub X, ∀ i : Fin n, Quotient.mk (domSetoid X) (ps i) = qps i := by
    refine ⟨fun i => Quotient.out (qps i), fun i => Quotient.out_eq (qps i)⟩
  obtain ⟨ps, hps⟩ := hlift
  have hqps : qps = fun i => Quotient.mk (domSetoid X) (ps i) := funext fun i => (hps i).symm
  rw [hqps]
  rintro ⟨hpsSet, hsub⟩
  have hpsSetX : ∀ i : Fin n, IsSetX (ps i).1 := fun i => (hpsSet i).1
  let ψ : memLang.BoundedFormula Empty (n + 1) :=
    app1 fDomain (Sum.inr (Fin.last n)) ⊓ translateMem φ
  have hsnoc1 : ∀ (a : DomSub X),
      Fin.snoc (fun i => (ps i).1) a.1 =
        fun i => ((Fin.snoc ps a : Fin (n + 1) → DomSub X) i).1 := by
    intro a; funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  have hsnoc2 : ∀ (a : DomSub X),
      Fin.snoc (fun i => Quotient.mk (domSetoid X) (ps i)) (Quotient.mk (domSetoid X) a) =
      fun i => Quotient.mk (domSetoid X) ((Fin.snoc ps a : Fin (n + 1) → DomSub X) i) := by
    intro a; funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  have hE : (fun a : Empty => (Empty.elim a : DomSub X).1) = Empty.elim := by
    funext a; exact Empty.elim a
  have hE2 : (fun a : Empty => Quotient.mk (domSetoid X) (Empty.elim a)) = Empty.elim := by
    funext a; exact Empty.elim a
  have hψ_real : ∀ u : X, ψ.Realize Empty.elim (Fin.snoc (fun i => (ps i).1) u) ↔
      SDomain u ∧
        (ackInterp.translate (memToAck.onBoundedFormula φ)).Realize Empty.elim
          (Fin.snoc (fun i => (ps i).1) u) := by
    intro u
    simp only [ψ, BoundedFormula.realize_inf, realize_app1, Sum.elim_inr, Fin.snoc_last,
      realize_fDomain, translate_memToAck, LHom.realize_onBoundedFormula]
  have hψ_sub : ∀ u : X, ψ.Realize Empty.elim (Fin.snoc (fun i => (ps i).1) u) → SIsSetI u := by
    intro u hu
    obtain ⟨hudom, huφ⟩ := (hψ_real u).mp hu
    let u' : DomSub X := ⟨u, hudom⟩
    rw [hsnoc1 u'] at huφ
    have htr := (realize_translate_iff X (memToAck.onBoundedFormula φ) Empty.elim
      (Fin.snoc ps u')).mp (by simpa [hE] using huφ)
    rw [hE2, ← hsnoc2 u'] at htr
    have h := hsub (Quotient.mk (domSetoid X) u') htr
    simp only [Fin.snoc_last] at h
    exact h
  obtain ⟨y, hySet, hy⟩ := ack_reflect_raw ψ (fun i => (ps i).1) hpsSetX
    (fun u hu => (hψ_sub u hu).1)
  have hywf : SWF y := wf_of_forall_mem fun u huy => (hψ_sub u ((hy u).mp huy)).2
  have hydom : SDomain y := domain_of_isSet_wf hySet hywf
  refine ⟨Quotient.mk (domSetoid X) ⟨y, hydom⟩, ?_, fun qx => ?_⟩
  · simp only [Fin.snoc_last]
    exact ⟨hySet, hywf⟩
  · refine Quotient.inductionOn qx fun x => ?_
    rw [realize_liftAt_last]
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    change SMemI x.1 y ↔
      (memToAck.onBoundedFormula φ).Realize Empty.elim
        (Fin.snoc (fun i => Quotient.mk (domSetoid X) (ps i)) (Quotient.mk (domSetoid X) x))
    constructor
    · rintro ⟨u, huy, hxu⟩
      obtain ⟨hudom, huφ⟩ := (hψ_real u).mp ((hy u).mp huy)
      let u' : DomSub X := ⟨u, hudom⟩
      have hqu : Quotient.mk (domSetoid X) x = Quotient.mk (domSetoid X) u' :=
        Quotient.sound hxu
      rw [hsnoc1 u'] at huφ
      have htr := (realize_translate_iff X (memToAck.onBoundedFormula φ) Empty.elim
        (Fin.snoc ps u')).mp (by simpa [hE] using huφ)
      rw [hE2, ← hsnoc2 u', ← hqu] at htr
      exact htr
    · intro hxφ
      rw [hsnoc2 x] at hxφ
      have htr := (realize_translate_iff X (memToAck.onBoundedFormula φ) Empty.elim
        (Fin.snoc ps x)).mpr (by simpa [hE2] using hxφ)
      rw [hE, ← hsnoc1 x] at htr
      exact ⟨x.1, (hy x.1).mpr ((hψ_real x.1).mpr ⟨x.2, htr⟩), eqRel_refl x.1⟩

private lemma quot_models_ackermann_proof : QuotModel X ⊨ ackermannTheory := by
  rw [Theory.model_iff]
  intro σ hσ
  simp only [ackermannTheory, ackermannWithoutExt, Set.mem_insert_iff, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_range] at hσ
  rcases hσ with rfl | ((rfl | ⟨n, φ, rfl⟩) | ⟨n, φ, rfl⟩)
  · exact quot_models_extensionality X
  · exact quot_models_completeness X
  · exact quot_models_classComp X φ
  · exact quot_models_ackermannSchema X φ

private instance quot_models_ackermann : QuotModel X ⊨ ackermannTheory :=
  quot_models_ackermann_proof X

end QuotientModel

section MainProof

private lemma ackInterp_isInterpretation :
    ackInterp.IsInterpretation ackermannWithoutExt ackermannTheory := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- domainNonemptySentence
    rw [Theory.models_sentence_iff]
    intro M
    obtain ⟨e, heSet, he⟩ := empty_exists (X := M)
    have hewf : SWF e := wf_of_forall_mem fun w hw => False.elim (he w hw)
    rw [AckInterpretation.domainNonemptySentence, Sentence.Realize, Formula.Realize]
    simp only [BoundedFormula.realize_ex, realize_relabel_formula]
    refine ⟨e, ?_⟩
    have heq : Sum.elim (default : Empty → M) (Fin.snoc default e) ∘
        ![Sum.inr (0 : Fin 1)] = ![e] := by
      funext i; fin_cases i; simp [Function.comp_apply]
    rw [heq, realize_ackInterp_domain]
    exact domain_of_isSet_wf heSet hewf
  · -- eqReflSentence
    rw [Theory.models_sentence_iff]
    intro M
    rw [AckInterpretation.eqReflSentence, Sentence.Realize, Formula.Realize]
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_relabel_formula]
    intro x _
    have heq : Sum.elim (default : Empty → M) (Fin.snoc default x) ∘
        ![Sum.inr (0 : Fin 1), Sum.inr (0 : Fin 1)] = ![x, x] := by
      funext i; fin_cases i <;> simp [Function.comp_apply]
    rw [heq, realize_ackInterp_eqRel]
    exact eqRel_refl x
  · -- eqSymmSentence
    rw [Theory.models_sentence_iff]
    intro M
    simp only [AckInterpretation.eqSymmSentence, Sentence.Realize, BoundedFormula.realize_alls,
      BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_relabel_formula]
    intro xs h
    have h1 : Sum.elim (default : Empty → M) xs ∘ ![Sum.inr (0 : Fin 2), Sum.inr (1 : Fin 2)] =
        ![xs 0, xs 1] := by funext i; fin_cases i <;> rfl
    have h2 : Sum.elim (default : Empty → M) xs ∘ ![Sum.inr (1 : Fin 2), Sum.inr (0 : Fin 2)] =
        ![xs 1, xs 0] := by funext i; fin_cases i <;> rfl
    rw [h1, realize_ackInterp_eqRel] at h
    rw [h2, realize_ackInterp_eqRel]
    exact eqRel_symm h.2
  · -- eqTransSentence
    rw [Theory.models_sentence_iff]
    intro M
    simp only [AckInterpretation.eqTransSentence, Sentence.Realize, BoundedFormula.realize_alls,
      BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_relabel_formula]
    intro xs h
    have h1 : Sum.elim (default : Empty → M) xs ∘ ![Sum.inr (0 : Fin 3), Sum.inr (1 : Fin 3)] =
        ![xs 0, xs 1] := by funext i; fin_cases i <;> rfl
    have h2 : Sum.elim (default : Empty → M) xs ∘ ![Sum.inr (1 : Fin 3), Sum.inr (2 : Fin 3)] =
        ![xs 1, xs 2] := by funext i; fin_cases i <;> rfl
    have h3 : Sum.elim (default : Empty → M) xs ∘ ![Sum.inr (0 : Fin 3), Sum.inr (2 : Fin 3)] =
        ![xs 0, xs 2] := by funext i; fin_cases i <;> rfl
    rw [h1, h2, realize_ackInterp_eqRel, realize_ackInterp_eqRel] at h
    rw [h3, realize_ackInterp_eqRel]
    exact eqRel_trans h.1.2 h.2
  · -- isSetCongrSentence
    rw [Theory.models_sentence_iff]
    intro M
    simp only [AckInterpretation.isSetCongrSentence, Sentence.Realize, BoundedFormula.realize_alls,
      BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_relabel_formula]
    intro xs h
    have h1 : Sum.elim (default : Empty → M) xs ∘ ![Sum.inr (0 : Fin 2), Sum.inr (1 : Fin 2)] =
        ![xs 0, xs 1] := by funext i; fin_cases i <;> rfl
    have h2 : Sum.elim (default : Empty → M) xs ∘ ![Sum.inr (0 : Fin 2)] = ![xs 0] := by
      funext i; fin_cases i; rfl
    have h3 : Sum.elim (default : Empty → M) xs ∘ ![Sum.inr (1 : Fin 2)] = ![xs 1] := by
      funext i; fin_cases i; rfl
    rw [h1, h2, realize_ackInterp_eqRel, realize_ackInterp_isSetFormula] at h
    rw [h3, realize_ackInterp_isSetFormula]
    exact isSetI_congr h.2 h.1.2
  · -- memCongrSentence
    rw [Theory.models_sentence_iff]
    intro M
    simp only [AckInterpretation.memCongrSentence, Sentence.Realize, BoundedFormula.realize_alls,
      BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_relabel_formula]
    intro xs h
    have hd2 : Sum.elim (default : Empty → M) xs ∘ ![Sum.inr (2 : Fin 4)] = ![xs 2] := by
      funext i; fin_cases i; rfl
    have he1 : Sum.elim (default : Empty → M) xs ∘ ![Sum.inr (0 : Fin 4), Sum.inr (1 : Fin 4)] =
        ![xs 0, xs 1] := by funext i; fin_cases i <;> rfl
    have he2 : Sum.elim (default : Empty → M) xs ∘ ![Sum.inr (2 : Fin 4), Sum.inr (3 : Fin 4)] =
        ![xs 2, xs 3] := by funext i; fin_cases i <;> rfl
    have hm1 : Sum.elim (default : Empty → M) xs ∘ ![Sum.inr (0 : Fin 4), Sum.inr (2 : Fin 4)] =
        ![xs 0, xs 2] := by funext i; fin_cases i <;> rfl
    have hm2 : Sum.elim (default : Empty → M) xs ∘ ![Sum.inr (1 : Fin 4), Sum.inr (3 : Fin 4)] =
        ![xs 1, xs 3] := by funext i; fin_cases i <;> rfl
    rw [hd2, he1, he2, hm1, realize_ackInterp_domain, realize_ackInterp_eqRel,
      realize_ackInterp_eqRel, realize_ackInterp_memFormula] at h
    rw [hm2, realize_ackInterp_memFormula]
    exact memI_congr h.1.1.1.1.2 h.1.1.2 h.1.2 h.2
  · -- theorem preservation
    intro σ hσ
    rw [Theory.models_sentence_iff] at hσ ⊢
    intro M
    exact (realize_translate_sentence_iff M.Carrier σ).mpr
      (hσ (Theory.ModelType.of ackermannTheory (QuotModel M.Carrier)))

end MainProof

end ModelSemantics

end OMA.P_mo_430141

theorem OMA.solution : type_of% @OMA.S_mo_430141.main :=
  ⟨OMA.P_mo_430141.ackInterp, OMA.P_mo_430141.ackInterp_isInterpretation⟩
