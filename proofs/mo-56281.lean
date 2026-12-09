import OMAStatements.S_mo_56281

/-!
# Proof of MO 56281: Domination in Nice Lattices is NP-Complete

We prove all four conjuncts of `OMA.S_mo_56281.main`:
1. `InNP NiceLatticeDomination` via a spanning-forest cycle-reduction witness bound and a
   deterministic polynomial-time multistack Turing machine verifier.
2. `PolyTimeReducible UnboundedSubsetSum NiceLatticeDomination` via the explicit modular
   reduction `ussToNLD` implemented by a finite-alphabet polynomial-time TM2.
3. `PolyTimeReducible ThreeSAT NiceLatticeDomination` via a base-`2^(v+2c+2)` reduction
   from 3-SAT to binary Unbounded Subset Sum composed with `ussToNLD`.
4. `InP NiceLatticeDomination → InP ThreeSAT` by composing any polynomial-time decider
   for Nice Lattice Domination with the reduction from 3-SAT.
-/

namespace MO56281Proof

open OMA.S_mo_56281 Turing StateTransition Polynomial

/-! ## Part A: `FinTM2` Execution Helpers & Polynomial-Time Composition -/

section TM2Engine

private lemma rIn_refl {σ : Type} {f : σ → Option σ} (a : σ) :
    ∃ n ≤ 0, (flip bind f)^[n] (some a) = some a :=
  ⟨0, le_rfl, rfl⟩

private lemma rIn_single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    ∃ n ≤ 1, (flip bind f)^[n] (some a) = some b :=
  ⟨1, le_rfl, h⟩

private lemma rIn_trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : ∃ n ≤ m₁, (flip bind f)^[n] (some a) = some b)
    (h₂ : ∃ n ≤ m₂, (flip bind f)^[n] (some b) = c) :
    ∃ n ≤ m₁ + m₂, (flip bind f)^[n] (some a) = c := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

private lemma rIn_mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : ∃ n ≤ m, (flip bind f)^[n] (some a) = b) (hm : m ≤ m') :
    ∃ n ≤ m', (flip bind f)^[n] (some a) = b := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

private lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

private def stmtMaxPush {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtMaxPush q + 1
  | .peek _ _ q => stmtMaxPush q
  | .pop _ _ q => stmtMaxPush q
  | .load _ q => stmtMaxPush q
  | .branch _ q₁ q₂ => max (stmtMaxPush q₁) (stmtMaxPush q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPush q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtMaxPush]
    have h := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
    · simp only [Function.update_of_ne hk] at h; omega
  | peek k' f q ih =>
    simpa [TM2.stepAux, stmtMaxPush] using ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtMaxPush]
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_tail] at h; omega
    · simp only [Function.update_of_ne hk] at h; exact h
  | load f q ih =>
    simpa [TM2.stepAux, stmtMaxPush] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtMaxPush]
    cases f v
    · simp only [cond_false]; have := ih₂ v S; omega
    · simp only [cond_true]; have := ih₁ v S; omega
  | goto f => simp [TM2.stepAux, stmtMaxPush]
  | halt => simp [TM2.stepAux, stmtMaxPush]

private def tmMaxPush (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup (fun l => stmtMaxPush (tm.m l))

private lemma step_stk_length_le (tm : FinTM2) {c c' : tm.Cfg} (h : tm.step c = some c')
    (k : tm.K) : (c'.stk k).length ≤ (c.stk k).length + tmMaxPush tm := by
  rcases c with ⟨l, var, stk⟩
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
    simp only [FinTM2.step, TM2.step] at h
    injection h with h
    subst h
    have h1 := stepAux_stk_length_le (tm.m l) var stk k
    have h2 : stmtMaxPush (tm.m l) ≤ tmMaxPush tm := by
      let _ := tm.ΛFin
      exact Finset.le_sup (f := fun l' => stmtMaxPush (tm.m l')) (Finset.mem_univ l)
    dsimp only
    omega

private lemma iter_stk_length_le (tm : FinTM2) (n : ℕ) {c c' : tm.Cfg}
    (h : (flip bind tm.step)^[n] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + n * tmMaxPush tm := by
  induction n generalizing c' with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    cases hc : (flip bind tm.step)^[n] (some c) with
    | none => rw [hc] at h; cases h
    | some mid =>
      rw [hc] at h
      change tm.step mid = some c' at h
      have h1 := ih hc
      have h2 := step_stk_length_le tm h k
      calc (c'.stk k).length
          ≤ (mid.stk k).length + tmMaxPush tm := h2
        _ ≤ (c.stk k).length + n * tmMaxPush tm + tmMaxPush tm := by omega
        _ = (c.stk k).length + (n + 1) * tmMaxPush tm := by ring

private lemma initList_stk_length_le (tm : FinTM2) (s : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm s).stk k).length ≤ s.length := by
  simp only [initList]
  split_ifs with h
  · subst h; simp
  · simp

private lemma tm_output_length_le {tm : FinTM2} {s : List (tm.Γ tm.k₀)} {out : List (tm.Γ tm.k₁)}
    {m : ℕ} (h : TM2OutputsInTime tm s (some out) m) :
    out.length ≤ s.length + m * tmMaxPush tm := by
  have hlen := iter_stk_length_le tm h.steps h.evals_in_steps tm.k₁
  have hinit := initList_stk_length_le tm s tm.k₁
  have hhalt : ((haltList tm out).stk tm.k₁).length = out.length := by
    simp [haltList]
  rw [hhalt] at hlen
  have hmul : h.steps * tmMaxPush tm ≤ m * tmMaxPush tm :=
    Nat.mul_le_mul_right _ h.steps_le_m
  omega

private def PolyTimeGen {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (f : α → β) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime ea eb f,
    ∀ k : machine.tm.K, Finite (machine.tm.Γ k)

private abbrev CompK (m1 m2 : FinTM2) := m1.K ⊕ m2.K ⊕ Unit

private abbrev compΓ {βΓ : Type} (m1 m2 : FinTM2) : CompK m1 m2 → Type
  | .inl k => m1.Γ k
  | .inr (.inl k) => m2.Γ k
  | .inr (.inr ()) => βΓ

private abbrev CompΛ (m1 m2 : FinTM2) := m1.Λ ⊕ m2.Λ ⊕ Bool

private abbrev Compσ {βΓ : Type} (m1 m2 : FinTM2) := m1.σ × m2.σ × Option βΓ

private def liftStmt1 {βΓ : Type} (m1 m2 : FinTM2) :
    TM2.Stmt m1.Γ m1.Λ m1.σ →
      TM2.Stmt (compΓ (βΓ := βΓ) m1 m2) (CompΛ m1 m2) (Compσ (βΓ := βΓ) m1 m2)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftStmt1 m1 m2 q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2.1, s.2.2)) (liftStmt1 m1 m2 q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2.1, s.2.2)) (liftStmt1 m1 m2 q)
  | .load f q => .load (fun s => (f s.1, s.2.1, s.2.2)) (liftStmt1 m1 m2 q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftStmt1 m1 m2 q₁) (liftStmt1 m1 m2 q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr (.inr false))

private def liftStmt2 {βΓ : Type} (m1 m2 : FinTM2) :
    TM2.Stmt m2.Γ m2.Λ m2.σ →
      TM2.Stmt (compΓ (βΓ := βΓ) m1 m2) (CompΛ m1 m2) (Compσ (βΓ := βΓ) m1 m2)
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.2.1) (liftStmt2 m1 m2 q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (liftStmt2 m1 m2 q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (liftStmt2 m1 m2 q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (liftStmt2 m1 m2 q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (liftStmt2 m1 m2 q₁) (liftStmt2 m1 m2 q₂)
  | .goto f => .goto (fun s => .inr (.inl (f s.2.1)))
  | .halt => .halt

private def compStk {βΓ : Type} (m1 m2 : FinTM2)
    (S1 : ∀ k, List (m1.Γ k)) (S2 : ∀ k, List (m2.Γ k)) (buf : List βΓ) :
    ∀ k : CompK m1 m2, List (compΓ (βΓ := βΓ) m1 m2 k)
  | .inl k => S1 k
  | .inr (.inl k) => S2 k
  | .inr (.inr ()) => buf

private abbrev compDecEq (m1 m2 : FinTM2) : DecidableEq (CompK m1 m2) :=
  letI := m1.kDecidableEq; letI := m2.kDecidableEq; inferInstance

private def compFinTM2 {βΓ : Type} [Fintype βΓ] [Inhabited βΓ] (m1 m2 : FinTM2)
    (e1 : m1.Γ m1.k₁ ≃ βΓ) (e2 : m2.Γ m2.k₀ ≃ βΓ) : FinTM2 where
  K := CompK m1 m2
  kDecidableEq := compDecEq m1 m2
  kFin := letI := m1.kFin; letI := m2.kFin; inferInstance
  k₀ := .inl m1.k₀
  k₁ := .inr (.inl m2.k₁)
  Γ := compΓ (βΓ := βΓ) m1 m2
  Λ := CompΛ m1 m2
  main := .inl m1.main
  ΛFin := letI := m1.ΛFin; letI := m2.ΛFin; inferInstance
  σ := Compσ (βΓ := βΓ) m1 m2
  initialState := (m1.initialState, m2.initialState, none)
  σFin := letI := m1.σFin; letI := m2.σFin; inferInstance
  Γk₀Fin := m1.Γk₀Fin
  m
    | .inl l => liftStmt1 m1 m2 (m1.m l)
    | .inr (.inl l) => liftStmt2 m1 m2 (m2.m l)
    | .inr (.inr false) =>
      .pop (.inl m1.k₁) (fun s o => (s.1, s.2.1, o.map e1))
        (.branch (fun s => s.2.2.isSome)
          (.push (.inr (.inr ())) (fun s => s.2.2.getD default)
            (.load (fun s => (s.1, s.2.1, none)) (.goto (fun _ => .inr (.inr false)))))
          (.goto (fun _ => .inr (.inr true))))
    | .inr (.inr true) =>
      .pop (.inr (.inr ())) (fun s o => (s.1, s.2.1, o))
        (.branch (fun s => s.2.2.isSome)
          (.push (.inr (.inl m2.k₀)) (fun s => e2.symm (s.2.2.getD default))
            (.load (fun s => (s.1, s.2.1, none)) (.goto (fun _ => .inr (.inr true)))))
          (.goto (fun _ => .inr (.inl m2.main))))

private lemma update_compStk_inl {βΓ : Type} (m1 m2 : FinTM2)
    (S1 : ∀ k, List (m1.Γ k)) (S2 : ∀ k, List (m2.Γ k)) (buf : List βΓ)
    (k : m1.K) (v : List (m1.Γ k)) :
    @Function.update (CompK m1 m2) (fun k' => List (compΓ (βΓ := βΓ) m1 m2 k'))
      (compDecEq m1 m2) (compStk m1 m2 S1 S2 buf) (.inl k) v =
    compStk m1 m2 (@Function.update m1.K (fun k' => List (m1.Γ k')) m1.kDecidableEq S1 k v)
      S2 buf := by
  funext x
  cases x with
  | inl k' =>
    by_cases h : k' = k
    · subst h; simp only [Function.update, compStk, ↓reduceDIte]
    · have hne : (Sum.inl k' : CompK m1 m2) ≠ Sum.inl k := fun e => h (Sum.inl.inj e)
      simp only [Function.update, compStk, dif_neg hne, dif_neg h]
  | inr y =>
    cases y with
    | inl k2 =>
      have hne : (Sum.inr (Sum.inl k2) : CompK m1 m2) ≠ Sum.inl k := Sum.inr_ne_inl
      simp only [Function.update, compStk, dif_neg hne]
    | inr u =>
      cases u
      have hne : (Sum.inr (Sum.inr ()) : CompK m1 m2) ≠ Sum.inl k := Sum.inr_ne_inl
      simp only [Function.update, compStk, dif_neg hne]

private lemma update_compStk_inr_inl {βΓ : Type} (m1 m2 : FinTM2)
    (S1 : ∀ k, List (m1.Γ k)) (S2 : ∀ k, List (m2.Γ k)) (buf : List βΓ)
    (k : m2.K) (v : List (m2.Γ k)) :
    @Function.update (CompK m1 m2) (fun k' => List (compΓ (βΓ := βΓ) m1 m2 k'))
      (compDecEq m1 m2) (compStk m1 m2 S1 S2 buf) (.inr (.inl k)) v =
    compStk m1 m2 S1
      (@Function.update m2.K (fun k' => List (m2.Γ k')) m2.kDecidableEq S2 k v) buf := by
  funext x
  cases x with
  | inl k1 =>
    have hne : (Sum.inl k1 : CompK m1 m2) ≠ Sum.inr (Sum.inl k) := Sum.inl_ne_inr
    simp only [Function.update, compStk, dif_neg hne]
  | inr y =>
    cases y with
    | inl k' =>
      by_cases h : k' = k
      · subst h; simp only [Function.update, compStk, ↓reduceDIte]
      · have hne : (Sum.inr (Sum.inl k') : CompK m1 m2) ≠ Sum.inr (Sum.inl k) :=
          fun e => h (Sum.inl.inj (Sum.inr.inj e))
        simp only [Function.update, compStk, dif_neg hne, dif_neg h]
    | inr u =>
      cases u
      have hne : (Sum.inr (Sum.inr ()) : CompK m1 m2) ≠ Sum.inr (Sum.inl k) :=
        fun e => Sum.inr_ne_inl (Sum.inr.inj e)
      simp only [Function.update, compStk, dif_neg hne]

private lemma update_compStk_buf {βΓ : Type} (m1 m2 : FinTM2)
    (S1 : ∀ k, List (m1.Γ k)) (S2 : ∀ k, List (m2.Γ k)) (buf buf' : List βΓ) :
    @Function.update (CompK m1 m2) (fun k' => List (compΓ (βΓ := βΓ) m1 m2 k'))
      (compDecEq m1 m2) (compStk m1 m2 S1 S2 buf) (.inr (.inr ())) buf' =
    compStk m1 m2 S1 S2 buf' := by
  funext x
  cases x with
  | inl k1 =>
    have hne : (Sum.inl k1 : CompK m1 m2) ≠ Sum.inr (Sum.inr ()) := Sum.inl_ne_inr
    simp only [Function.update, compStk, dif_neg hne]
  | inr y =>
    cases y with
    | inl k2 =>
      have hne : (Sum.inr (Sum.inl k2) : CompK m1 m2) ≠ Sum.inr (Sum.inr ()) :=
        fun e => Sum.inl_ne_inr (Sum.inr.inj e)
      simp only [Function.update, compStk, dif_neg hne]
    | inr u =>
      cases u
      simp only [Function.update, compStk, dif_pos rfl]

private def embedCfg1 {βΓ : Type} [Fintype βΓ] [Inhabited βΓ] (m1 m2 : FinTM2)
    (e1 : m1.Γ m1.k₁ ≃ βΓ) (e2 : m2.Γ m2.k₀ ≃ βΓ) (c : m1.Cfg) :
    (compFinTM2 m1 m2 e1 e2).Cfg where
  l := match c.l with | some l => some (.inl l) | none => some (.inr (.inr false))
  var := (c.var, m2.initialState, none)
  stk := compStk m1 m2 c.stk (fun _ => []) []

private def embedCfg2 {βΓ : Type} [Fintype βΓ] [Inhabited βΓ] (m1 m2 : FinTM2)
    (e1 : m1.Γ m1.k₁ ≃ βΓ) (e2 : m2.Γ m2.k₀ ≃ βΓ) (c : m2.Cfg) :
    (compFinTM2 m1 m2 e1 e2).Cfg where
  l := c.l.map (fun l => .inr (.inl l))
  var := (m1.initialState, c.var, none)
  stk := compStk m1 m2 (fun _ => []) c.stk []

private lemma stepAux_liftStmt1 {βΓ : Type} [Fintype βΓ] [Inhabited βΓ] (m1 m2 : FinTM2)
    (e1 : m1.Γ m1.k₁ ≃ βΓ) (e2 : m2.Γ m2.k₀ ≃ βΓ)
    (q : TM2.Stmt m1.Γ m1.Λ m1.σ) (v1 : m1.σ) (S1 : ∀ k, List (m1.Γ k)) :
    @TM2.stepAux (CompK m1 m2) (compΓ (βΓ := βΓ) m1 m2)
      (CompΛ m1 m2) (Compσ (βΓ := βΓ) m1 m2) (compDecEq m1 m2)
      (liftStmt1 m1 m2 q) (v1, m2.initialState, none) (compStk m1 m2 S1 (fun _ => []) []) =
    embedCfg1 m1 m2 e1 e2 (@TM2.stepAux m1.K m1.Γ m1.Λ m1.σ m1.kDecidableEq q v1 S1) := by
  induction q generalizing v1 S1 with
  | push k f q ih =>
    simp only [liftStmt1, TM2.stepAux]
    have hupd := update_compStk_inl (βΓ := βΓ) m1 m2 S1 (fun _ => []) [] k (f v1 :: S1 k)
    change @TM2.stepAux (CompK m1 m2) (compΓ (βΓ := βΓ) m1 m2) (CompΛ m1 m2)
      (Compσ (βΓ := βΓ) m1 m2) (compDecEq m1 m2) (liftStmt1 m1 m2 q)
      (v1, m2.initialState, none)
      (@Function.update (CompK m1 m2) (fun k' => List (compΓ (βΓ := βΓ) m1 m2 k'))
        (compDecEq m1 m2) (compStk m1 m2 S1 (fun _ => []) []) (.inl k) (f v1 :: S1 k)) = _
    rw [hupd]
    exact ih v1 _
  | peek k f q ih =>
    simp only [liftStmt1, TM2.stepAux, compStk]
    exact ih _ S1
  | pop k f q ih =>
    simp only [liftStmt1, TM2.stepAux, compStk]
    have hupd := update_compStk_inl (βΓ := βΓ) m1 m2 S1 (fun _ => []) [] k (S1 k).tail
    change @TM2.stepAux (CompK m1 m2) (compΓ (βΓ := βΓ) m1 m2) (CompΛ m1 m2)
      (Compσ (βΓ := βΓ) m1 m2) (compDecEq m1 m2) (liftStmt1 m1 m2 q)
      (f v1 (S1 k).head?, m2.initialState, none)
      (@Function.update (CompK m1 m2) (fun k' => List (compΓ (βΓ := βΓ) m1 m2 k'))
        (compDecEq m1 m2) (compStk m1 m2 S1 (fun _ => []) []) (.inl k) (S1 k).tail) = _
    rw [hupd]
    exact ih _ _
  | load f q ih =>
    simp only [liftStmt1, TM2.stepAux]
    exact ih _ S1
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt1, TM2.stepAux]
    cases f v1
    · exact ih₂ v1 S1
    · exact ih₁ v1 S1
  | goto f => rfl
  | halt => rfl

private lemma stepAux_liftStmt2 {βΓ : Type} [Fintype βΓ] [Inhabited βΓ] (m1 m2 : FinTM2)
    (e1 : m1.Γ m1.k₁ ≃ βΓ) (e2 : m2.Γ m2.k₀ ≃ βΓ)
    (q : TM2.Stmt m2.Γ m2.Λ m2.σ) (v2 : m2.σ) (S2 : ∀ k, List (m2.Γ k)) :
    @TM2.stepAux (CompK m1 m2) (compΓ (βΓ := βΓ) m1 m2)
      (CompΛ m1 m2) (Compσ (βΓ := βΓ) m1 m2) (compDecEq m1 m2)
      (liftStmt2 m1 m2 q) (m1.initialState, v2, none) (compStk m1 m2 (fun _ => []) S2 []) =
    embedCfg2 m1 m2 e1 e2 (@TM2.stepAux m2.K m2.Γ m2.Λ m2.σ m2.kDecidableEq q v2 S2) := by
  induction q generalizing v2 S2 with
  | push k f q ih =>
    simp only [liftStmt2, TM2.stepAux]
    have hupd := update_compStk_inr_inl (βΓ := βΓ) m1 m2 (fun _ => []) S2 [] k (f v2 :: S2 k)
    change @TM2.stepAux (CompK m1 m2) (compΓ (βΓ := βΓ) m1 m2) (CompΛ m1 m2)
      (Compσ (βΓ := βΓ) m1 m2) (compDecEq m1 m2) (liftStmt2 m1 m2 q)
      (m1.initialState, v2, none)
      (@Function.update (CompK m1 m2) (fun k' => List (compΓ (βΓ := βΓ) m1 m2 k'))
        (compDecEq m1 m2) (compStk m1 m2 (fun _ => []) S2 []) (.inr (.inl k)) (f v2 :: S2 k)) = _
    rw [hupd]
    exact ih v2 _
  | peek k f q ih =>
    simp only [liftStmt2, TM2.stepAux, compStk]
    exact ih _ S2
  | pop k f q ih =>
    simp only [liftStmt2, TM2.stepAux, compStk]
    have hupd := update_compStk_inr_inl (βΓ := βΓ) m1 m2 (fun _ => []) S2 [] k (S2 k).tail
    change @TM2.stepAux (CompK m1 m2) (compΓ (βΓ := βΓ) m1 m2) (CompΛ m1 m2)
      (Compσ (βΓ := βΓ) m1 m2) (compDecEq m1 m2) (liftStmt2 m1 m2 q)
      (m1.initialState, f v2 (S2 k).head?, none)
      (@Function.update (CompK m1 m2) (fun k' => List (compΓ (βΓ := βΓ) m1 m2 k'))
        (compDecEq m1 m2) (compStk m1 m2 (fun _ => []) S2 []) (.inr (.inl k)) (S2 k).tail) = _
    rw [hupd]
    exact ih _ _
  | load f q ih =>
    simp only [liftStmt2, TM2.stepAux]
    exact ih _ S2
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt2, TM2.stepAux]
    cases f v2
    · exact ih₂ v2 S2
    · exact ih₁ v2 S2
  | goto f => rfl
  | halt => rfl

private lemma sim_phase1 {βΓ : Type} [Fintype βΓ] [Inhabited βΓ] (m1 m2 : FinTM2)
    (e1 : m1.Γ m1.k₁ ≃ βΓ) (e2 : m2.Γ m2.k₀ ≃ βΓ) (n : ℕ) {c c' : m1.Cfg}
    (h : (flip bind m1.step)^[n] (some c) = some c') :
    (flip bind (compFinTM2 m1 m2 e1 e2).step)^[n] (some (embedCfg1 m1 m2 e1 e2 c)) =
      some (embedCfg1 m1 m2 e1 e2 c') := by
  induction n generalizing c' with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    cases hm : (flip bind m1.step)^[n] (some c) with
    | none => rw [hm] at h; cases h
    | some mid =>
      rw [hm] at h
      change m1.step mid = some c' at h
      rw [ih hm]
      change (compFinTM2 m1 m2 e1 e2).step (embedCfg1 m1 m2 e1 e2 mid) = _
      rcases mid with ⟨l, var, stk⟩
      cases l with
      | none => simp [FinTM2.step, TM2.step] at h
      | some l =>
        simp only [FinTM2.step, TM2.step] at h
        injection h with h
        subst h
        simp only [FinTM2.step, TM2.step, embedCfg1, compFinTM2]
        congr 1
        exact stepAux_liftStmt1 m1 m2 e1 e2 (m1.m l) var stk

private lemma sim_phase2 {βΓ : Type} [Fintype βΓ] [Inhabited βΓ] (m1 m2 : FinTM2)
    (e1 : m1.Γ m1.k₁ ≃ βΓ) (e2 : m2.Γ m2.k₀ ≃ βΓ) (n : ℕ) {c c' : m2.Cfg}
    (h : (flip bind m2.step)^[n] (some c) = some c') :
    (flip bind (compFinTM2 m1 m2 e1 e2).step)^[n] (some (embedCfg2 m1 m2 e1 e2 c)) =
      some (embedCfg2 m1 m2 e1 e2 c') := by
  induction n generalizing c' with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    cases hm : (flip bind m2.step)^[n] (some c) with
    | none => rw [hm] at h; cases h
    | some mid =>
      rw [hm] at h
      change m2.step mid = some c' at h
      rw [ih hm]
      change (compFinTM2 m1 m2 e1 e2).step (embedCfg2 m1 m2 e1 e2 mid) = _
      rcases mid with ⟨l, var, stk⟩
      cases l with
      | none => simp [FinTM2.step, TM2.step] at h
      | some l =>
        simp only [FinTM2.step, TM2.step] at h
        injection h with h
        subst h
        simp only [FinTM2.step, TM2.step, embedCfg2, Option.map_some, compFinTM2]
        congr 1
        exact stepAux_liftStmt2 m1 m2 e1 e2 (m2.m l) var stk

private lemma haltList_nil_stk (tm : FinTM2) : (haltList tm []).stk = fun _ => [] := by
  funext k
  simp only [haltList]
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma initList_nil_stk (tm : FinTM2) : (initList tm []).stk = fun _ => [] := by
  funext k
  simp only [initList]
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma transfer_loop1 {βΓ : Type} [Fintype βΓ] [Inhabited βΓ] (m1 m2 : FinTM2)
    (e1 : m1.Γ m1.k₁ ≃ βΓ) (e2 : m2.Γ m2.k₀ ≃ βΓ)
    (xs : List (m1.Γ m1.k₁)) (buf : List βΓ) :
    ∃ t ≤ xs.length + 1,
      (flip bind (compFinTM2 m1 m2 e1 e2).step)^[t]
        (some ⟨some (.inr (.inr false)), (m1.initialState, m2.initialState, none),
          compStk m1 m2 ((haltList m1 xs).stk) (fun _ => []) buf⟩) =
      some ⟨some (.inr (.inr true)), (m1.initialState, m2.initialState, none),
        compStk m1 m2 (fun _ => []) (fun _ => []) (xs.reverse.map e1 ++ buf)⟩ := by
  induction xs generalizing buf with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    rw [Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, compFinTM2, TM2.stepAux,
      compStk]
    simp only [haltList_nil_stk, List.head?_nil, Option.map_none, Option.isSome_none, cond_false,
      List.reverse_nil, List.map_nil, List.nil_append, List.tail_nil]
    congr 2
    have hupd := update_compStk_inl (βΓ := βΓ) m1 m2 (fun _ => []) (fun _ => []) buf m1.k₁ []
    rw [hupd]
    congr 1
    funext k
    by_cases hk : k = m1.k₁
    · subst hk; simp only [Function.update, ↓reduceDIte]
    · simp only [Function.update, dif_neg hk]
  | cons x xs ih =>
    have hstep :
        (compFinTM2 m1 m2 e1 e2).step
          ⟨some (.inr (.inr false)), (m1.initialState, m2.initialState, none),
            compStk m1 m2 ((haltList m1 (x :: xs)).stk) (fun _ => []) buf⟩ =
        some ⟨some (.inr (.inr false)), (m1.initialState, m2.initialState, none),
          compStk m1 m2 ((haltList m1 xs).stk) (fun _ => []) (e1 x :: buf)⟩ := by
      have hk1 : (haltList m1 (x :: xs)).stk m1.k₁ = x :: xs := by simp [haltList]
      dsimp only [FinTM2.step, TM2.step, compFinTM2, TM2.stepAux, compStk]
      simp only [hk1, List.head?_cons, Option.map_some, Option.isSome_some, cond_true,
        Option.getD_some, List.tail_cons]
      congr 2
      have hupd1 := update_compStk_inl (βΓ := βΓ) m1 m2 (haltList m1 (x :: xs)).stk
        (fun _ => []) buf m1.k₁ xs
      rw [hupd1]
      dsimp only [compStk]
      have hupd2 := update_compStk_buf (βΓ := βΓ) m1 m2
        (@Function.update m1.K (fun k' => List (m1.Γ k')) m1.kDecidableEq
          (haltList m1 (x :: xs)).stk m1.k₁ xs)
        (fun _ => []) buf (e1 x :: buf)
      rw [hupd2]
      congr 1
      funext k
      by_cases hk : k = m1.k₁
      · subst hk; simp only [Function.update, haltList, ↓reduceDIte]; rfl
      · simp only [Function.update, haltList, dif_neg hk]
    have hrec := ih (e1 x :: buf)
    have hcomb := rIn_mono (m' := (x :: xs).length + 1) (rIn_trans (rIn_single hstep) hrec)
      (by simp; omega)
    rw [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
      List.singleton_append]
    exact hcomb

private lemma transfer_loop2 {βΓ : Type} [Fintype βΓ] [Inhabited βΓ] (m1 m2 : FinTM2)
    (e1 : m1.Γ m1.k₁ ≃ βΓ) (e2 : m2.Γ m2.k₀ ≃ βΓ)
    (buf : List βΓ) (ys : List (m2.Γ m2.k₀)) :
    ∃ t ≤ buf.length + 1,
      (flip bind (compFinTM2 m1 m2 e1 e2).step)^[t]
        (some ⟨some (.inr (.inr true)), (m1.initialState, m2.initialState, none),
          compStk m1 m2 (fun _ => []) ((initList m2 ys).stk) buf⟩) =
      some (embedCfg2 m1 m2 e1 e2 (initList m2 (buf.reverse.map e2.symm ++ ys))) := by
  induction buf generalizing ys with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    rw [Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, compFinTM2, TM2.stepAux,
      compStk, embedCfg2, initList]
    simp only [List.head?_nil, Option.isSome_none, cond_false,
      List.reverse_nil, List.map_nil, List.nil_append, List.tail_nil]
    congr 2
    exact update_compStk_buf (βΓ := βΓ) m1 m2 (fun _ => []) _ [] []
  | cons b bs ih =>
    have hstep :
        (compFinTM2 m1 m2 e1 e2).step
          ⟨some (.inr (.inr true)), (m1.initialState, m2.initialState, none),
            compStk m1 m2 (fun _ => []) ((initList m2 ys).stk) (b :: bs)⟩ =
        some ⟨some (.inr (.inr true)), (m1.initialState, m2.initialState, none),
          compStk m1 m2 (fun _ => []) ((initList m2 (e2.symm b :: ys)).stk) bs⟩ := by
      have hk0 : (initList m2 ys).stk m2.k₀ = ys := by simp [initList]
      dsimp only [FinTM2.step, TM2.step, compFinTM2, TM2.stepAux, compStk]
      simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
      congr 2
      have hupd1 := update_compStk_buf (βΓ := βΓ) m1 m2 (fun _ => []) (initList m2 ys).stk
        (b :: bs) bs
      rw [hupd1]
      dsimp only [compStk]
      rw [hk0]
      have hupd2 := update_compStk_inr_inl (βΓ := βΓ) m1 m2 (fun _ => []) (initList m2 ys).stk
        bs m2.k₀ (e2.symm b :: ys)
      rw [hupd2]
      congr 1
      funext k
      by_cases hk : k = m2.k₀
      · subst hk; simp only [Function.update, initList, ↓reduceDIte]; rfl
      · simp only [Function.update, initList, dif_neg hk]
    have hrec := ih (e2.symm b :: ys)
    have hcomb := rIn_mono (m' := (b :: bs).length + 1) (rIn_trans (rIn_single hstep) hrec)
      (by simp; omega)
    rw [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
      List.singleton_append]
    exact hcomb

private lemma polyTimeGen_comp {α β γ αΓ βΓ γΓ : Type} [Fintype βΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (hf : PolyTimeGen ea eb f) (hg : PolyTimeGen eb ec g) :
    PolyTimeGen ea ec (g ∘ f) := by
  obtain ⟨M1, hF1⟩ := hf
  obtain ⟨M2, hF2⟩ := hg
  let ctm := compFinTM2 M1.tm M2.tm M1.outputAlphabet M2.inputAlphabet
  let Lpoly : Polynomial ℕ := X + C (tmMaxPush M1.tm) * M1.time
  let Tpoly : Polynomial ℕ := M1.time + C 2 * Lpoly + C 2 + M2.time.comp Lpoly
  have hex : ∀ a : α, ∃ t ≤ Tpoly.eval (ea a).length,
      (flip bind ctm.step)^[t] (some (initList ctm ((ea a).map M1.inputAlphabet.invFun))) =
      some (haltList ctm ((ec ((g ∘ f) a)).map M2.outputAlphabet.invFun)) := by
    intro a
    have h1 := M1.outputsFun a
    have h2 := M2.outputsFun (f a)
    have hlen1 : (eb (f a)).length ≤ Lpoly.eval (ea a).length := by
      have hout := tm_output_length_le h1
      simp only [List.length_map] at hout
      simp only [Lpoly, eval_add, eval_X, eval_mul, eval_C]
      linarith
    have hinit : initList ctm ((ea a).map M1.inputAlphabet.invFun) =
        embedCfg1 M1.tm M2.tm M1.outputAlphabet M2.inputAlphabet
          (initList M1.tm ((ea a).map M1.inputAlphabet.invFun)) := by
      dsimp only [initList, embedCfg1, ctm, compFinTM2]
      congr 1
      funext k
      cases k with
      | inl k1 =>
        by_cases hk : k1 = M1.tm.k₀
        · subst hk; simp only [compStk, ↓reduceDIte]
        · have hne : (Sum.inl k1 : CompK M1.tm M2.tm) ≠ Sum.inl M1.tm.k₀ :=
            fun e => hk (Sum.inl.inj e)
          simp only [compStk, dif_neg hne, dif_neg hk]
      | inr y =>
        cases y with
        | inl k2 =>
          have hne : (Sum.inr (Sum.inl k2) : CompK M1.tm M2.tm) ≠ Sum.inl M1.tm.k₀ := Sum.inr_ne_inl
          simp only [compStk, dif_neg hne]
        | inr u =>
          cases u
          have hne : (Sum.inr (Sum.inr ()) : CompK M1.tm M2.tm) ≠ Sum.inl M1.tm.k₀ := Sum.inr_ne_inl
          simp only [compStk, dif_neg hne]
    have hhalt : haltList ctm ((ec (g (f a))).map M2.outputAlphabet.invFun) =
        embedCfg2 M1.tm M2.tm M1.outputAlphabet M2.inputAlphabet
          (haltList M2.tm ((ec (g (f a))).map M2.outputAlphabet.invFun)) := by
      dsimp only [haltList, embedCfg2, ctm, compFinTM2]
      congr 1
      funext k
      cases k with
      | inl k1 =>
        have hne : (Sum.inl k1 : CompK M1.tm M2.tm) ≠ Sum.inr (Sum.inl M2.tm.k₁) := Sum.inl_ne_inr
        simp only [compStk, dif_neg hne]
      | inr y =>
        cases y with
        | inl k2 =>
          by_cases hk : k2 = M2.tm.k₁
          · subst hk; simp only [compStk, ↓reduceDIte]
          · have hne : (Sum.inr (Sum.inl k2) : CompK M1.tm M2.tm) ≠ Sum.inr (Sum.inl M2.tm.k₁) :=
              fun e => hk (Sum.inl.inj (Sum.inr.inj e))
            simp only [compStk, dif_neg hne, dif_neg hk]
        | inr u =>
          cases u
          have hne : (Sum.inr (Sum.inr ()) : CompK M1.tm M2.tm) ≠ Sum.inr (Sum.inl M2.tm.k₁) :=
            fun e => Sum.inr_ne_inl (Sum.inr.inj e)
          simp only [compStk, dif_neg hne]
    have hp1 : ∃ t ≤ M1.time.eval (ea a).length,
        (flip bind ctm.step)^[t] (some (initList ctm ((ea a).map M1.inputAlphabet.invFun))) =
        some (embedCfg1 M1.tm M2.tm M1.outputAlphabet M2.inputAlphabet
          (haltList M1.tm ((eb (f a)).map M1.outputAlphabet.invFun))) := by
      rw [hinit]
      exact ⟨h1.steps, h1.steps_le_m, sim_phase1 M1.tm M2.tm _ _ h1.steps h1.evals_in_steps⟩
    have ht1 := transfer_loop1 M1.tm M2.tm M1.outputAlphabet M2.inputAlphabet
      ((eb (f a)).map M1.outputAlphabet.invFun) []
    have hmap1 : (((eb (f a)).map M1.outputAlphabet.invFun).reverse.map M1.outputAlphabet) ++ [] =
        (eb (f a)).reverse := by
      simp [List.map_reverse, List.map_map]
    rw [hmap1] at ht1
    have ht2 := transfer_loop2 M1.tm M2.tm M1.outputAlphabet M2.inputAlphabet
      (eb (f a)).reverse []
    rw [initList_nil_stk] at ht2
    have hmap2 : ((eb (f a)).reverse.reverse.map M2.inputAlphabet.symm) ++ [] =
        (eb (f a)).map M2.inputAlphabet.invFun := by
      simp [Equiv.invFun_as_coe]
    rw [hmap2] at ht2
    have hp2 : ∃ t ≤ M2.time.eval (eb (f a)).length,
        (flip bind ctm.step)^[t]
          (some (embedCfg2 M1.tm M2.tm M1.outputAlphabet M2.inputAlphabet
            (initList M2.tm ((eb (f a)).map M2.inputAlphabet.invFun)))) =
        some (haltList ctm ((ec (g (f a))).map M2.outputAlphabet.invFun)) := by
      rw [hhalt]
      exact ⟨h2.steps, h2.steps_le_m, sim_phase2 M1.tm M2.tm _ _ h2.steps h2.evals_in_steps⟩
    have hcomb := rIn_trans (rIn_trans (rIn_trans hp1 ht1) ht2) hp2
    have hbound :
        M1.time.eval (ea a).length + (((eb (f a)).map M1.outputAlphabet.invFun).length + 1) +
          ((eb (f a)).reverse.length + 1) + M2.time.eval (eb (f a)).length ≤
        Tpoly.eval (ea a).length := by
      have hm2 : M2.time.eval (eb (f a)).length ≤ M2.time.eval (Lpoly.eval (ea a).length) :=
        eval_mono M2.time hlen1
      simp only [Tpoly, eval_add, eval_mul, eval_C, eval_comp, List.length_map,
        List.length_reverse]
      linarith
    exact rIn_mono hcomb hbound
  refine ⟨{
    tm := ctm
    inputAlphabet := M1.inputAlphabet
    outputAlphabet := M2.outputAlphabet
    time := Tpoly
    outputsFun := fun a =>
      ⟨⟨Classical.choose (hex a), (Classical.choose_spec (hex a)).2⟩,
       (Classical.choose_spec (hex a)).1⟩
  }, fun k => ?_⟩
  cases k with
  | inl k1 => exact hF1 k1
  | inr y =>
    cases y with
    | inl k2 => exact hF2 k2
    | inr u => cases u; show Finite βΓ; exact inferInstance

private lemma polyTime_comp {β : Type} {eb : β → List Bool}
    {f : List Bool → List Bool} {g : List Bool → β}
    (hf : PolyTime id id f) (hg : PolyTime id eb g) :
    PolyTime id eb (g ∘ f) :=
  polyTimeGen_comp hf hg

end TM2Engine

/-! ## Part A2: Core `PolyTimeGen` Combinators (`id`, `const`, `dup`, `fst`, `snd`, `swap`,
`selectBool`, `mapFst`, `foldl`, `fst2`, `twoBit`, `rawReverse`) -/

section CoreCombinators

private lemma rIn_le {tm : FinTM2} {c₁ c₂ : tm.Cfg} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (h : ∃ t ≤ m₁, (flip bind tm.step)^[t] (some c₁) = some c₂) :
    ∃ t ≤ m₂, (flip bind tm.step)^[t] (some c₁) = some c₂ :=
  rIn_mono h hm


private lemma mkPolyTimeGen {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (tm : FinTM2) (hfin : ∀ k : tm.K, Finite (tm.Γ k))
    (eIn : tm.Γ tm.k₀ ≃ αΓ) (eOut : tm.Γ tm.k₁ ≃ βΓ) (time : Polynomial ℕ)
    (hex : ∀ a : α, ∃ t ≤ time.eval (ea a).length,
      (flip bind tm.step)^[t] (some (initList tm ((ea a).map eIn.invFun))) =
      some (haltList tm ((eb (f a)).map eOut.invFun))) :
    PolyTimeGen ea eb f := by
  refine ⟨{
    tm := tm
    inputAlphabet := eIn
    outputAlphabet := eOut
    time := time
    outputsFun := fun a => {
      steps := Classical.choose (hex a)
      evals_in_steps := (Classical.choose_spec (hex a)).2
      steps_le_m := (Classical.choose_spec (hex a)).1
    }
  }, hfin⟩

private lemma mkPolyTimeGen_refl {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (tm : FinTM2) (hfin : ∀ k : tm.K, Finite (tm.Γ k))
    (h0 : tm.Γ tm.k₀ = αΓ) (h1 : tm.Γ tm.k₁ = βΓ) (time : Polynomial ℕ)
    (hex : ∀ a : α, ∃ t ≤ time.eval (ea a).length,
      (flip bind tm.step)^[t] (some (initList tm (h0 ▸ ea a))) =
      some (haltList tm (h1 ▸ eb (f a)))) :
    PolyTimeGen ea eb f := by
  subst h0; subst h1
  refine mkPolyTimeGen tm hfin (Equiv.refl _) (Equiv.refl _) time fun a => ?_
  have hmap : ∀ {γ : Type} (l : List γ), l.map (Equiv.refl γ).invFun = l := List.map_id
  rw [hmap, hmap]
  exact hex a

/-- Canonical encodings for pairs, lists, and options using `Option` as an unambiguous delimiter. -/
private def encPair {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) :
    α × β → List (Option (αΓ ⊕ βΓ))
  | (a, b) => (ea a).map (some ∘ Sum.inl) ++ [none] ++ (eb b).map (some ∘ Sum.inr)

private def encList {α αΓ : Type} (ea : α → List αΓ) : List α → List (Option αΓ)
  | xs => xs.flatMap (fun x => (ea x).map some ++ [none])

private def encOpt {α αΓ : Type} (ea : α → List αΓ) : Option α → List (Option αΓ)
  | none => []
  | some a => none :: (ea a).map some

private lemma encPair_length {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (a : α) (b : β) :
    (encPair ea eb (a, b)).length = (ea a).length + (eb b).length + 1 := by
  simp [encPair]; omega

private lemma encList_nil {α αΓ : Type} (ea : α → List αΓ) : encList ea [] = [] := rfl

private lemma encList_cons {α αΓ : Type} (ea : α → List αΓ) (x : α) (xs : List α) :
    encList ea (x :: xs) = (ea x).map some ++ [none] ++ encList ea xs := by
  simp [encList, List.append_assoc]

private lemma length_le_encList {α αΓ : Type} (ea : α → List αΓ) (xs : List α) :
    xs.length ≤ (encList ea xs).length := by
  induction xs with
  | nil => simp [encList]
  | cons x xs ih =>
    rw [encList_cons, List.length_append, List.length_append, List.length_map,
      List.length_singleton, List.length_cons]
    omega

private lemma mem_length_le_encList {α αΓ : Type} (ea : α → List αΓ) {x : α} {xs : List α}
    (hx : x ∈ xs) : (ea x).length + 1 ≤ (encList ea xs).length := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [encList_cons, List.length_append, List.length_append, List.length_map,
      List.length_singleton]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have := ih hmem; omega

/-- Helper: push a fixed constant list of symbols onto stack `k` in a single TM2 step. -/
private def pushConstList {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | x :: xs, q => .push k (fun _ => x) (pushConstList k xs q)

private lemma stepAux_pushConstList {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (xs : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (pushConstList k xs q) v S =
      TM2.stepAux q v (Function.update S k (xs.reverse ++ S k)) := by
  induction xs generalizing S with
  | nil =>
    simp [pushConstList, Function.update_eq_self]
  | cons x xs ih =>
    simp only [pushConstList, TM2.stepAux]
    rw [ih (Function.update S k (x :: S k))]
    simp only [Function.update_idem, Function.update_self, List.reverse_cons, List.append_assoc,
      List.singleton_append]

/-- Identity combinator. -/
private lemma polyTimeGen_id {α αΓ : Type} [Fintype αΓ] (ea : α → List αΓ) :
    PolyTimeGen ea ea id := by
  let tm : FinTM2 := {
    K := Unit, kDecidableEq := inferInstance, kFin := inferInstance
    k₀ := (), k₁ := (), Γ := fun _ => αΓ
    Λ := Unit, main := (), ΛFin := inferInstance
    σ := Unit, initialState := (), σFin := inferInstance
    Γk₀Fin := inferInstance
    m := fun _ => .halt
  }
  refine mkPolyTimeGen_refl tm (fun _ => inferInstance) rfl rfl (C 1) fun a => ?_
  refine ⟨1, by simp, ?_⟩
  rw [Function.iterate_one]
  dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tm, TM2.stepAux, initList,
    haltList]
  rfl

/-- Constant combinator. -/
private lemma polyTimeGen_const {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (c : β) :
    PolyTimeGen ea eb (fun _ => c) := by
  let tm : FinTM2 := {
    K := Bool, kDecidableEq := inferInstance, kFin := inferInstance
    k₀ := false, k₁ := true, Γ := fun b => if b then βΓ else αΓ
    Λ := Unit, main := (), ΛFin := inferInstance
    σ := Bool, initialState := false, σFin := inferInstance
    Γk₀Fin := (by dsimp; infer_instance : Fintype (if false then βΓ else αΓ))
    m := fun _ =>
      .pop false (fun _ o => o.isSome)
        (.branch id (.load (fun _ => false) (.goto fun _ => ()))
          (pushConstList true (eb c).reverse (.load (fun _ => false) .halt)))
  }
  let mkS (s0 : List αΓ) (s1 : List βΓ) : ∀ b : Bool, List (if b then βΓ else αΓ)
    | false => s0 | true => s1
  have hloop : ∀ xs : List αΓ, ∃ t ≤ xs.length + 1,
      (flip bind tm.step)^[t] (some ⟨some (), false, mkS xs []⟩) =
      some ⟨none, false, mkS [] (eb c)⟩ := by
    intro xs
    induction xs with
    | nil =>
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
      simp only [List.head?_nil, Option.isSome_none, id_eq, cond_false, List.tail_nil]
      rw [stepAux_pushConstList]
      dsimp only [TM2.stepAux]
      congr 2
      funext k
      cases k <;> simp [Function.update]
    | cons x xs ih =>
      have hstep : tm.step ⟨some (), false, mkS (x :: xs) []⟩ =
          some ⟨some (), false, mkS xs []⟩ := by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.head?_cons, Option.isSome_some, id_eq, cond_true, List.tail_cons]
        congr 2
        funext k
        cases k <;> simp [Function.update]
      exact rIn_le (by simp; omega) (rIn_trans (rIn_single hstep) ih)
  refine mkPolyTimeGen_refl tm (fun b => by cases b <;> dsimp [tm] <;> infer_instance)
    rfl rfl (X + C 1) fun a => ?_
  have hinit : initList tm (ea a) = (⟨some (), false, mkS (ea a) []⟩ : tm.Cfg) := by
    dsimp only [initList, tm]; congr 1; funext k; cases k <;> simp [mkS]
  have hhalt : haltList tm (eb c) = (⟨none, false, mkS [] (eb c)⟩ : tm.Cfg) := by
    dsimp only [haltList, tm]; congr 1; funext k; cases k <;> simp [mkS]
  rw [hinit, hhalt]
  simpa using hloop (ea a)

/-- Helper: output length polynomial for any `PolyTimeGen` function. -/
private lemma polyTimeGen_output_bound {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (hf : PolyTimeGen ea eb f) :
    ∃ Q : Polynomial ℕ, ∀ a : α, (eb (f a)).length ≤ Q.eval (ea a).length := by
  obtain ⟨M, _⟩ := hf
  refine ⟨X + C (tmMaxPush M.tm) * M.time, fun a => ?_⟩
  have hout := tm_output_length_le (M.outputsFun a)
  simp only [List.length_map] at hout
  simp only [eval_add, eval_X, eval_mul, eval_C]
  linarith

/-! ### Generic single-submachine embedding (`LiftOne`) -/

private abbrev LiftK (m : FinTM2) (EK : Type) := m.K ⊕ EK

private abbrev liftΓ (m : FinTM2) {EK : Type} (EΓ : EK → Type) : LiftK m EK → Type
  | .inl k => m.Γ k
  | .inr e => EΓ e

private abbrev LiftΛ (m : FinTM2) (EΛ : Type) := m.Λ ⊕ EΛ

private abbrev Liftσ (m : FinTM2) (Eσ : Type) := m.σ × Eσ

private abbrev liftDecEq (m : FinTM2) {EK : Type} [DecidableEq EK] : DecidableEq (LiftK m EK) :=
  letI := m.kDecidableEq; inferInstance

private def liftMkStk (m : FinTM2) {EK : Type} {EΓ : EK → Type}
    (S1 : ∀ k, List (m.Γ k)) (S2 : ∀ e, List (EΓ e)) :
    ∀ k : LiftK m EK, List (liftΓ m EΓ k)
  | .inl k => S1 k
  | .inr e => S2 e

private def liftOneStmt (m : FinTM2) {EK : Type} {EΓ : EK → Type} {EΛ Eσ : Type}
    (retL : EΛ) :
    TM2.Stmt m.Γ m.Λ m.σ → TM2.Stmt (liftΓ m EΓ) (LiftΛ m EΛ) (Liftσ m Eσ)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftOneStmt m retL q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (liftOneStmt m retL q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (liftOneStmt m retL q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftOneStmt m retL q)
  | .branch f q₁ q₂ =>
      .branch (fun s => f s.1) (liftOneStmt m retL q₁) (liftOneStmt m retL q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr retL)

private lemma update_liftMkStk_inl (m : FinTM2) {EK : Type} [DecidableEq EK] {EΓ : EK → Type}
    (S1 : ∀ k, List (m.Γ k)) (S2 : ∀ e, List (EΓ e)) (k : m.K) (v : List (m.Γ k)) :
    @Function.update (LiftK m EK) (fun k' => List (liftΓ m EΓ k')) (liftDecEq m)
      (liftMkStk m S1 S2) (.inl k) v =
    liftMkStk m (@Function.update m.K (fun k' => List (m.Γ k')) m.kDecidableEq S1 k v) S2 := by
  funext x
  cases x with
  | inl k' =>
    by_cases h : k' = k
    · subst h; simp only [Function.update, liftMkStk, ↓reduceDIte]
    · have hne : (Sum.inl k' : LiftK m EK) ≠ Sum.inl k := fun e => h (Sum.inl.inj e)
      simp only [Function.update, liftMkStk, dif_neg hne, dif_neg h]
  | inr e =>
    have hne : (Sum.inr e : LiftK m EK) ≠ Sum.inl k := Sum.inr_ne_inl
    simp only [Function.update, liftMkStk, dif_neg hne]

private lemma update_liftMkStk_inr (m : FinTM2) {EK : Type} [DecidableEq EK] {EΓ : EK → Type}
    (S1 : ∀ k, List (m.Γ k)) (S2 : ∀ e, List (EΓ e)) (e : EK) (v : List (EΓ e)) :
    @Function.update (LiftK m EK) (fun k' => List (liftΓ m EΓ k')) (liftDecEq m)
      (liftMkStk m S1 S2) (.inr e) v =
    liftMkStk m S1 (Function.update S2 e v) := by
  funext x
  cases x with
  | inl k =>
    have hne : (Sum.inl k : LiftK m EK) ≠ Sum.inr e := Sum.inl_ne_inr
    simp only [Function.update, liftMkStk, dif_neg hne]
  | inr e' =>
    by_cases h : e' = e
    · subst h; simp only [Function.update, liftMkStk, ↓reduceDIte]
    · have hne : (Sum.inr e' : LiftK m EK) ≠ Sum.inr e := fun eq => h (Sum.inr.inj eq)
      simp only [Function.update, liftMkStk, dif_neg hne, dif_neg h]

private lemma stepAux_liftOneStmt (m : FinTM2) {EK : Type} [DecidableEq EK] {EΓ : EK → Type}
    {EΛ Eσ : Type} (retL : EΛ) (q : TM2.Stmt m.Γ m.Λ m.σ)
    (v1 : m.σ) (v2 : Eσ) (S1 : ∀ k, List (m.Γ k)) (S2 : ∀ e, List (EΓ e)) :
    @TM2.stepAux (LiftK m EK) (liftΓ m EΓ) (LiftΛ m EΛ) (Liftσ m Eσ) (liftDecEq m)
      (liftOneStmt m retL q) (v1, v2) (liftMkStk m S1 S2) =
    let c := @TM2.stepAux m.K m.Γ m.Λ m.σ m.kDecidableEq q v1 S1
    { l := match c.l with | some l => some (.inl l) | none => some (.inr retL)
      var := (c.var, v2)
      stk := liftMkStk m c.stk S2 } := by
  induction q generalizing v1 S1 with
  | push k f q ih =>
    simp only [liftOneStmt, TM2.stepAux, liftMkStk]
    rw [update_liftMkStk_inl]
    exact ih v1 _
  | peek k f q ih =>
    simp only [liftOneStmt, TM2.stepAux, liftMkStk]
    exact ih (f v1 (S1 k).head?) S1
  | pop k f q ih =>
    simp only [liftOneStmt, TM2.stepAux, liftMkStk]
    rw [update_liftMkStk_inl]
    exact ih (f v1 (S1 k).head?) _
  | load f q ih =>
    simp only [liftOneStmt, TM2.stepAux]
    exact ih (f v1) S1
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftOneStmt, TM2.stepAux]
    cases f v1
    · exact ih₂ v1 S1
    · exact ih₁ v1 S1
  | goto f => simp [liftOneStmt, TM2.stepAux]
  | halt => simp [liftOneStmt, TM2.stepAux]

/-- Direct simulation lemma when `big` is built from `liftOneFinTM2`. -/
private def liftOneFinTM2 (m : FinTM2) {EK : Type} [DecidableEq EK] [Fintype EK]
    (EΓ : EK → Type) (k₀ k₁ : EK) [Fintype (EΓ k₀)]
    {EΛ Eσ : Type} [Fintype EΛ] [Fintype Eσ] (mainL retL : EΛ) (initE : Eσ)
    (em : EΛ → TM2.Stmt (liftΓ m EΓ) (LiftΛ m EΛ) (Liftσ m Eσ)) : FinTM2 where
  K := LiftK m EK
  kDecidableEq := liftDecEq m
  kFin := letI := m.kFin; inferInstance
  k₀ := .inr k₀
  k₁ := .inr k₁
  Γ := liftΓ m EΓ
  Λ := LiftΛ m EΛ
  main := .inr mainL
  ΛFin := letI := m.ΛFin; inferInstance
  σ := Liftσ m Eσ
  initialState := (m.initialState, initE)
  σFin := letI := m.σFin; inferInstance
  Γk₀Fin := inferInstance
  m
    | .inl l => liftOneStmt m retL (m.m l)
    | .inr l => em l

private lemma sim_liftOneFinTM2 (m : FinTM2) {EK : Type} [DecidableEq EK] [Fintype EK]
    {EΓ : EK → Type} {k₀ k₁ : EK} [Fintype (EΓ k₀)]
    {EΛ Eσ : Type} [Fintype EΛ] [Fintype Eσ] {mainL retL : EΛ} {initE : Eσ}
    {em : EΛ → TM2.Stmt (liftΓ m EΓ) (LiftΛ m EΛ) (Liftσ m Eσ)}
    (v2 : Eσ) (S2 : ∀ e, List (EΓ e)) (t : ℕ) {c₁ c₂ : m.Cfg}
    (h : (flip bind m.step)^[t] (some c₁) = some c₂) :
    let big := liftOneFinTM2 m EΓ k₀ k₁ mainL retL initE em
    (flip bind big.step)^[t]
      (some ⟨match c₁.l with | some l => some (.inl l) | none => some (.inr retL),
             (c₁.var, v2), liftMkStk m c₁.stk S2⟩) =
    some ⟨match c₂.l with | some l => some (.inl l) | none => some (.inr retL),
          (c₂.var, v2), liftMkStk m c₂.stk S2⟩ := by
  intro big
  induction t generalizing c₂ with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h; rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    cases hprev : (flip bind m.step)^[t] (some c₁) with
    | none =>
      rw [hprev] at h
      dsimp only [flip, Bind.bind, Option.bind] at h
      cases h
    | some cm =>
      rw [hprev] at h
      dsimp only [flip, Bind.bind, Option.bind] at h
      rw [ih hprev]
      dsimp only [flip, Bind.bind, Option.bind]
      rcases cm with ⟨l, var, stk⟩
      cases l with
      | none =>
        dsimp only [FinTM2.step, TM2.step] at h
        cases h
      | some l =>
        dsimp only [FinTM2.step, TM2.step] at h
        injection h with h; subst h
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2]
        exact congrArg some (stepAux_liftOneStmt m retL (m.m l) var v2 stk S2)

/-! ### Core Combinators: `dup`, `fst`, `snd`, `swap`, `mapFst`, `selectBool` -/

private lemma polyTimeGen_dup {α αΓ : Type} [Fintype αΓ] [Inhabited αΓ] (ea : α → List αΓ) :
    PolyTimeGen ea (encPair ea ea) (fun a => (a, a)) := by
  -- Stacks: 0=in (αΓ), 1=buf1 (αΓ), 2=buf2 (αΓ), 3=outRev (Opt(αΓ⊕αΓ)), 4=out (Opt(αΓ⊕αΓ))
  let Γ : Fin 5 → Type := fun
    | 0 => αΓ | 1 => αΓ | 2 => αΓ
    | 3 => Option (αΓ ⊕ αΓ) | 4 => Option (αΓ ⊕ αΓ)
  let σ := Option αΓ × Option (Option (αΓ ⊕ αΓ))
  -- Labels: 0=split in->buf1,buf2; 1=buf1->inRev(3) as inr; 2=push none; 3=buf2->inRev(3) as inl;
  --Wait: pushing inr first, then none, then inl onto out(4) directly avoids reversing!
  -- Check: in = xs -> pop into buf1,buf2 gives buf1 = xs.rev, buf2 = xs.rev.
  -- Pop buf2 pushing (some (.inr x)) to out(4): out = xs.map (some ∘ .inr)!
  -- Push none to out(4): out = none :: xs.map (some ∘ .inr)!
  -- Pop buf1 pushing (some (.inl x)) to out(4) so out = xs.map (some ∘ .inl) ++ none :: ...
  -- ZERO outRev stack needed!! Only 4 stacks (Fin 4) and 3 labels (Fin 3)!
  let Γ4 : Fin 4 → Type := fun
    | 0 => αΓ | 1 => αΓ | 2 => αΓ | 3 => Option (αΓ ⊕ αΓ)
  let tm : FinTM2 := {
    K := Fin 4, kDecidableEq := inferInstance, kFin := inferInstance
    k₀ := 0, k₁ := 3, Γ := Γ4
    Λ := Fin 3, main := 0, ΛFin := inferInstance
    σ := Option αΓ, initialState := none, σFin := inferInstance
    Γk₀Fin := inferInstance
    m := fun
      | 0 => .pop 0 (fun _ o => o)
          (.branch Option.isSome
            (.push 1 (fun o => o.getD default)
              (.push 2 (fun o => o.getD default)
                (.load (fun _ => none) (.goto fun _ => 0))))
            (.goto fun _ => 1))
      | 1 => .pop 2 (fun _ o => o)
          (.branch Option.isSome
            (.push 3 (fun o => some (.inr (o.getD default)))
              (.load (fun _ => none) (.goto fun _ => 1)))
            (.push 3 (fun _ => none) (.goto fun _ => 2)))
      | 2 => .pop 1 (fun _ o => o)
          (.branch Option.isSome
            (.push 3 (fun o => some (.inl (o.getD default)))
              (.load (fun _ => none) (.goto fun _ => 2)))
            .halt)
  }
  let mkS (s0 s1 s2 : List αΓ) (s3 : List (Option (αΓ ⊕ αΓ))) : ∀ k : Fin 4, List (Γ4 k)
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
  have hp0 : ∀ (xs b1 b2 : List αΓ), ∃ t ≤ xs.length + 1,
      (flip bind tm.step)^[t] (some ⟨some 0, none, mkS xs b1 b2 []⟩) =
      some ⟨some 1, none, mkS [] (xs.reverse ++ b1) (xs.reverse ++ b2) []⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro b1 b2
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
      simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil,
        List.reverse_nil, List.nil_append]
      congr 2; funext k; fin_cases k <;> simp [Function.update]
    | cons x xs ih =>
      intro b1 b2
      have hs : tm.step ⟨some 0, none, mkS (x :: xs) b1 b2 []⟩ =
          some ⟨some 0, none, mkS xs (x :: b1) (x :: b2) []⟩ := by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
          List.tail_cons]
        congr 2; funext k; fin_cases k <;> simp [Function.update]
      have hcomb := rIn_le (m₂ := (x :: xs).length + 1) (by simp; omega)
        (rIn_trans (rIn_single hs) (ih (x :: b1) (x :: b2)))
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hcomb
  have hp1 : ∀ (b1 b2 : List αΓ) (s3 : List (Option (αΓ ⊕ αΓ))), ∃ t ≤ b2.length + 1,
      (flip bind tm.step)^[t] (some ⟨some 1, none, mkS [] b1 b2 s3⟩) =
      some ⟨some 2, none, mkS [] b1 [] (none :: (b2.reverse.map (some ∘ .inr) ++ s3))⟩ := by
    intro b1 b2
    induction b2 with
    | nil =>
      intro s3
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
      simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil,
        List.reverse_nil, List.map_nil, List.nil_append]
      congr 2; funext k; fin_cases k <;> simp [Function.update]
    | cons x xs ih =>
      intro s3
      have hs : tm.step ⟨some 1, none, mkS [] b1 (x :: xs) s3⟩ =
          some ⟨some 1, none, mkS [] b1 xs (some (.inr x) :: s3)⟩ := by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
          List.tail_cons]
        congr 2; funext k; fin_cases k <;> simp [Function.update]
      have hcomb := rIn_le (m₂ := (x :: xs).length + 1) (by simp; omega)
        (rIn_trans (rIn_single hs) (ih (some (.inr x) :: s3)))
      simpa only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
        List.singleton_append, Function.comp_apply] using hcomb
  have hp2 : ∀ (b1 : List αΓ) (s3 : List (Option (αΓ ⊕ αΓ))), ∃ t ≤ b1.length + 1,
      (flip bind tm.step)^[t] (some ⟨some 2, none, mkS [] b1 [] s3⟩) =
      some ⟨none, none, mkS [] [] [] (b1.reverse.map (some ∘ .inl) ++ s3)⟩ := by
    intro b1
    induction b1 with
    | nil =>
      intro s3
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
      simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil,
        List.reverse_nil, List.map_nil, List.nil_append]
      congr 2; funext k; fin_cases k <;> simp [Function.update]
    | cons x xs ih =>
      intro s3
      have hs : tm.step ⟨some 2, none, mkS [] (x :: xs) [] s3⟩ =
          some ⟨some 2, none, mkS [] xs [] (some (.inl x) :: s3)⟩ := by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
          List.tail_cons]
        congr 2; funext k; fin_cases k <;> simp [Function.update]
      have hcomb := rIn_le (m₂ := (x :: xs).length + 1) (by simp; omega)
        (rIn_trans (rIn_single hs) (ih (some (.inl x) :: s3)))
      simpa only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
        List.singleton_append, Function.comp_apply] using hcomb
  refine mkPolyTimeGen_refl tm (fun k => by fin_cases k <;> dsimp [tm, Γ4] <;> infer_instance)
    rfl rfl (C 3 * X + C 3) fun a => ?_
  have hinit : initList tm (ea a) = ⟨some 0, none, mkS (ea a) [] [] []⟩ := by
    dsimp only [initList, tm]; congr 1; funext k; fin_cases k <;> simp [mkS]
  have hhalt : haltList tm (encPair ea ea (a, a)) =
      ⟨none, none, mkS [] [] [] (encPair ea ea (a, a))⟩ := by
    dsimp only [haltList, tm]; congr 1; funext k; fin_cases k <;> simp [mkS]
  rw [hinit, hhalt]
  have h0 := hp0 (ea a) [] []
  simp only [List.append_nil] at h0
  have h1 := hp1 (ea a).reverse (ea a).reverse []
  simp only [List.reverse_reverse, List.append_nil] at h1
  have h2 := hp2 (ea a).reverse (none :: (ea a).map (some ∘ .inr))
  simp only [List.reverse_reverse] at h2
  have hcomb := rIn_trans (rIn_trans h0 h1) h2
  have hbound : (ea a).length + 1 + ((ea a).reverse.length + 1) + ((ea a).reverse.length + 1) ≤
      (C 3 * X + C 3).eval (ea a).length := by
    simp only [List.length_reverse, eval_add, eval_mul, eval_C, eval_X]; omega
  refine rIn_le hbound ?_
  simpa only [encPair, List.append_assoc, List.singleton_append] using hcomb

private lemma polyTimeGen_fst {α β αΓ βΓ : Type} [Fintype αΓ] [Inhabited αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    PolyTimeGen (encPair ea eb) ea Prod.fst := by
  let Γ3 : Fin 3 → Type := fun
    | 0 => Option (αΓ ⊕ βΓ) | 1 => αΓ | 2 => αΓ
  let tm : FinTM2 := {
    K := Fin 3, kDecidableEq := inferInstance, kFin := inferInstance
    k₀ := 0, k₁ := 2, Γ := Γ3
    Λ := Fin 3, main := 0, ΛFin := inferInstance
    σ := Option (Option (αΓ ⊕ βΓ)), initialState := none, σFin := inferInstance
    Γk₀Fin := inferInstance
    m := fun
      | 0 => .pop 0 (fun _ o => o)
          (.branch (fun o => match o with | some (some (.inl _)) => true | _ => false)
            (.push 1 (fun o => match o with | some (some (.inl x)) => x | _ => default)
              (.load (fun _ => none) (.goto fun _ => 0)))
            (.load (fun _ => none) (.goto fun _ => 1)))
      | 1 => .pop 0 (fun _ o => o)
          (.branch Option.isSome
            (.load (fun _ => none) (.goto fun _ => 1))
            (.goto fun _ => 2))
      | 2 => .pop 1 (fun _ o => o.map (fun x => some (.inl x)))
          (.branch Option.isSome
            (.push 2 (fun o => match o with | some (some (.inl x)) => x | _ => default)
              (.load (fun _ => none) (.goto fun _ => 2)))
            .halt)
  }
  let mkS (s0 : List (Option (αΓ ⊕ βΓ))) (s1 s2 : List αΓ) : ∀ k : Fin 3, List (Γ3 k)
    | 0 => s0 | 1 => s1 | 2 => s2
  have hp0 : ∀ (xs : List αΓ) (rest : List (Option (αΓ ⊕ βΓ))) (b : List αΓ),
      ∃ t ≤ xs.length + 1,
        (flip bind tm.step)^[t]
          (some ⟨some 0, none, mkS (xs.map (some ∘ .inl) ++ none :: rest) b []⟩) =
        some ⟨some 1, none, mkS rest (xs.reverse ++ b) []⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro rest b
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
      simp only [List.map_nil, List.nil_append, List.head?_cons, cond_false, List.tail_cons,
        List.reverse_nil]
      congr 2; funext k; fin_cases k <;> simp [Function.update]
    | cons x xs ih =>
      intro rest b
      have hs : tm.step ⟨some 0, none, mkS ((x :: xs).map (some ∘ .inl) ++ none :: rest) b []⟩ =
          some ⟨some 0, none, mkS (xs.map (some ∘ .inl) ++ none :: rest) (x :: b) []⟩ := by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.map_cons, Function.comp_apply, List.cons_append, List.head?_cons,
          cond_true, List.tail_cons]
        congr 2; funext k; fin_cases k <;> simp [Function.update]
      have hcomb := rIn_le (m₂ := (x :: xs).length + 1) (by simp; omega)
        (rIn_trans (rIn_single hs) (ih rest (x :: b)))
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hcomb
  have hp1 : ∀ (rest : List (Option (αΓ ⊕ βΓ))) (b : List αΓ), ∃ t ≤ rest.length + 1,
      (flip bind tm.step)^[t] (some ⟨some 1, none, mkS rest b []⟩) =
      some ⟨some 2, none, mkS [] b []⟩ := by
    intro rest
    induction rest with
    | nil =>
      intro b
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
      simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
      congr 2; funext k; fin_cases k <;> simp [Function.update]
    | cons r rs ih =>
      intro b
      have hs : tm.step ⟨some 1, none, mkS (r :: rs) b []⟩ =
          some ⟨some 1, none, mkS rs b []⟩ := by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.head?_cons, Option.isSome_some, cond_true, List.tail_cons]
        congr 2; funext k; fin_cases k <;> simp [Function.update]
      exact rIn_le (m₂ := (r :: rs).length + 1) (by simp; omega)
        (rIn_trans (rIn_single hs) (ih b))
  have hp2 : ∀ (b s2 : List αΓ), ∃ t ≤ b.length + 1,
      (flip bind tm.step)^[t] (some ⟨some 2, none, mkS [] b s2⟩) =
      some ⟨none, none, mkS [] [] (b.reverse ++ s2)⟩ := by
    intro b
    induction b with
    | nil =>
      intro s2
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
      simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil,
        List.reverse_nil, List.nil_append]
      congr 2; funext k; fin_cases k <;> simp [Function.update]
    | cons x xs ih =>
      intro s2
      have hs : tm.step ⟨some 2, none, mkS [] (x :: xs) s2⟩ =
          some ⟨some 2, none, mkS [] xs (x :: s2)⟩ := by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true, List.tail_cons]
        congr 2; funext k; fin_cases k <;> simp [Function.update]
      have hcomb := rIn_le (m₂ := (x :: xs).length + 1) (by simp; omega)
        (rIn_trans (rIn_single hs) (ih (x :: s2)))
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hcomb
  refine mkPolyTimeGen_refl tm (fun k => by fin_cases k <;> dsimp [tm, Γ3] <;> infer_instance)
    rfl rfl (C 2 * X + C 3) fun ⟨a, b⟩ => ?_
  have hinit : initList tm (encPair ea eb (a, b)) =
      ⟨some 0, none, mkS ((ea a).map (some ∘ .inl) ++ none :: (eb b).map (some ∘ .inr)) [] []⟩ := by
    dsimp only [initList, tm, encPair]
    simp only [List.append_assoc, List.singleton_append]
    congr 1; funext k; fin_cases k <;> simp [mkS]
  have hhalt : haltList tm (ea a) = ⟨none, none, mkS [] [] (ea a)⟩ := by
    dsimp only [haltList, tm]; congr 1; funext k; fin_cases k <;> simp [mkS]
  rw [hinit, hhalt]
  have h0 := hp0 (ea a) ((eb b).map (some ∘ .inr)) []
  simp only [List.append_nil] at h0
  have h1 := hp1 ((eb b).map (some ∘ .inr)) (ea a).reverse
  have h2 := hp2 (ea a).reverse []
  simp only [List.reverse_reverse, List.append_nil] at h2
  have hcomb := rIn_trans (rIn_trans h0 h1) h2
  refine rIn_le ?_ hcomb
  simp only [encPair_length, List.length_map, List.length_reverse, eval_add, eval_mul, eval_C,
    eval_X]
  omega

private lemma polyTimeGen_snd {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ] [Inhabited βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    PolyTimeGen (encPair ea eb) eb Prod.snd := by
  let Γ3 : Fin 3 → Type := fun
    | 0 => Option (αΓ ⊕ βΓ) | 1 => βΓ | 2 => βΓ
  let tm : FinTM2 := {
    K := Fin 3, kDecidableEq := inferInstance, kFin := inferInstance
    k₀ := 0, k₁ := 2, Γ := Γ3
    Λ := Fin 3, main := 0, ΛFin := inferInstance
    σ := Option (Option (αΓ ⊕ βΓ)), initialState := none, σFin := inferInstance
    Γk₀Fin := inferInstance
    m := fun
      | 0 => .pop 0 (fun _ o => o)
          (.branch (fun o => match o with | some (some (.inl _)) => true | _ => false)
            (.load (fun _ => none) (.goto fun _ => 0))
            (.load (fun _ => none) (.goto fun _ => 1)))
      | 1 => .pop 0 (fun _ o => o)
          (.branch Option.isSome
            (.push 1 (fun o => match o with | some (some (.inr y)) => y | _ => default)
              (.load (fun _ => none) (.goto fun _ => 1)))
            (.goto fun _ => 2))
      | 2 => .pop 1 (fun _ o => o.map (fun y => some (.inr y)))
          (.branch Option.isSome
            (.push 2 (fun o => match o with | some (some (.inr y)) => y | _ => default)
              (.load (fun _ => none) (.goto fun _ => 2)))
            .halt)
  }
  let mkS (s0 : List (Option (αΓ ⊕ βΓ))) (s1 s2 : List βΓ) : ∀ k : Fin 3, List (Γ3 k)
    | 0 => s0 | 1 => s1 | 2 => s2
  have hp0 : ∀ (xs : List αΓ) (rest : List (Option (αΓ ⊕ βΓ))), ∃ t ≤ xs.length + 1,
      (flip bind tm.step)^[t]
        (some ⟨some 0, none, mkS (xs.map (some ∘ .inl) ++ none :: rest) [] []⟩) =
      some ⟨some 1, none, mkS rest [] []⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro rest
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
      simp only [List.map_nil, List.nil_append, List.head?_cons, cond_false, List.tail_cons]
      congr 2; funext k; fin_cases k <;> simp [Function.update]
    | cons x xs ih =>
      intro rest
      have hs : tm.step ⟨some 0, none, mkS ((x :: xs).map (some ∘ .inl) ++ none :: rest) [] []⟩ =
          some ⟨some 0, none, mkS (xs.map (some ∘ .inl) ++ none :: rest) [] []⟩ := by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.map_cons, Function.comp_apply, List.cons_append, List.head?_cons,
          cond_true, List.tail_cons]
        congr 2; funext k; fin_cases k <;> simp [Function.update]
      exact rIn_le (m₂ := (x :: xs).length + 1) (by simp; omega)
        (rIn_trans (rIn_single hs) (ih rest))
  have hp1 : ∀ (ys b : List βΓ), ∃ t ≤ ys.length + 1,
      (flip bind tm.step)^[t] (some ⟨some 1, none, mkS (ys.map (some ∘ .inr)) b []⟩) =
      some ⟨some 2, none, mkS [] (ys.reverse ++ b) []⟩ := by
    intro ys
    induction ys with
    | nil =>
      intro b
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
      simp only [List.map_nil, List.head?_nil, Option.isSome_none, cond_false, List.tail_nil,
        List.reverse_nil, List.nil_append]
      congr 2; funext k; fin_cases k <;> simp [Function.update]
    | cons y ys ih =>
      intro b
      have hs : tm.step ⟨some 1, none, mkS ((y :: ys).map (some ∘ .inr)) b []⟩ =
          some ⟨some 1, none, mkS (ys.map (some ∘ .inr)) (y :: b) []⟩ := by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.map_cons, Function.comp_apply, List.head?_cons, Option.isSome_some,
          cond_true, List.tail_cons]
        congr 2; funext k; fin_cases k <;> simp [Function.update]
      have hcomb := rIn_le (m₂ := (y :: ys).length + 1) (by simp; omega)
        (rIn_trans (rIn_single hs) (ih (y :: b)))
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hcomb
  have hp2 : ∀ (b s2 : List βΓ), ∃ t ≤ b.length + 1,
      (flip bind tm.step)^[t] (some ⟨some 2, none, mkS [] b s2⟩) =
      some ⟨none, none, mkS [] [] (b.reverse ++ s2)⟩ := by
    intro b
    induction b with
    | nil =>
      intro s2
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
      simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil,
        List.reverse_nil, List.nil_append]
      congr 2; funext k; fin_cases k <;> simp [Function.update]
    | cons y ys ih =>
      intro s2
      have hs : tm.step ⟨some 2, none, mkS [] (y :: ys) s2⟩ =
          some ⟨some 2, none, mkS [] ys (y :: s2)⟩ := by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true, List.tail_cons]
        congr 2; funext k; fin_cases k <;> simp [Function.update]
      have hcomb := rIn_le (m₂ := (y :: ys).length + 1) (by simp; omega)
        (rIn_trans (rIn_single hs) (ih (y :: s2)))
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hcomb
  refine mkPolyTimeGen_refl tm (fun k => by fin_cases k <;> dsimp [tm, Γ3] <;> infer_instance)
    rfl rfl (C 2 * X + C 3) fun ⟨a, b⟩ => ?_
  have hinit : initList tm (encPair ea eb (a, b)) =
      ⟨some 0, none, mkS ((ea a).map (some ∘ .inl) ++ none :: (eb b).map (some ∘ .inr)) [] []⟩ := by
    dsimp only [initList, tm, encPair]
    simp only [List.append_assoc, List.singleton_append]
    congr 1; funext k; fin_cases k <;> simp [mkS]
  have hhalt : haltList tm (eb b) = ⟨none, none, mkS [] [] (eb b)⟩ := by
    dsimp only [haltList, tm]; congr 1; funext k; fin_cases k <;> simp [mkS]
  rw [hinit, hhalt]
  have h0 := hp0 (ea a) ((eb b).map (some ∘ .inr))
  have h1 := hp1 (eb b) []
  simp only [List.append_nil] at h1
  have h2 := hp2 (eb b).reverse []
  simp only [List.reverse_reverse, List.append_nil] at h2
  refine rIn_le ?_ (rIn_trans (rIn_trans h0 h1) h2)
  simp only [encPair_length, List.length_reverse, eval_add, eval_mul, eval_C, eval_X]
  omega

private lemma polyTimeGen_swap {α β αΓ βΓ : Type} [Fintype αΓ] [Inhabited αΓ]
    [Fintype βΓ] [Inhabited βΓ] (ea : α → List αΓ) (eb : β → List βΓ) :
    PolyTimeGen (encPair ea eb) (encPair eb ea) Prod.swap := by
  -- 4 stacks: 0=in, 1=bufA (αΓ), 2=bufB (βΓ), 3=out (Option (βΓ ⊕ αΓ))
  let Γ4 : Fin 4 → Type := fun
    | 0 => Option (αΓ ⊕ βΓ) | 1 => αΓ | 2 => βΓ | 3 => Option (βΓ ⊕ αΓ)
  let tm : FinTM2 := {
    K := Fin 4, kDecidableEq := inferInstance, kFin := inferInstance
    k₀ := 0, k₁ := 3, Γ := Γ4
    Λ := Fin 4, main := 0, ΛFin := inferInstance
    σ := Option (Option (αΓ ⊕ βΓ)), initialState := none, σFin := inferInstance
    Γk₀Fin := inferInstance
    m := fun
      | 0 => .pop 0 (fun _ o => o)
          (.branch (fun o => match o with | some (some (.inl _)) => true | _ => false)
            (.push 1 (fun o => match o with | some (some (.inl x)) => x | _ => default)
              (.load (fun _ => none) (.goto fun _ => 0)))
            (.load (fun _ => none) (.goto fun _ => 1)))
      | 1 => .pop 0 (fun _ o => o)
          (.branch Option.isSome
            (.push 2 (fun o => match o with | some (some (.inr y)) => y | _ => default)
              (.load (fun _ => none) (.goto fun _ => 1)))
            (.goto fun _ => 2))
      | 2 => .pop 1 (fun _ o => o.map (fun x => some (.inl x)))
          (.branch Option.isSome
            (.push 3 (fun o => match o with | some (some (.inl x)) => some (.inr x) | _ => none)
              (.load (fun _ => none) (.goto fun _ => 2)))
            (.push 3 (fun _ => none) (.goto fun _ => 3)))
      | 3 => .pop 2 (fun _ o => o.map (fun y => some (.inr y)))
          (.branch Option.isSome
            (.push 3 (fun o => match o with | some (some (.inr y)) => some (.inl y) | _ => none)
              (.load (fun _ => none) (.goto fun _ => 3)))
            .halt)
  }
  let mkS (s0 : List (Option (αΓ ⊕ βΓ))) (s1 : List αΓ) (s2 : List βΓ)
      (s3 : List (Option (βΓ ⊕ αΓ))) : ∀ k : Fin 4, List (Γ4 k)
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
  have hp0 : ∀ (xs : List αΓ) (rest : List (Option (αΓ ⊕ βΓ))) (b1 : List αΓ),
      ∃ t ≤ xs.length + 1,
        (flip bind tm.step)^[t]
          (some ⟨some 0, none, mkS (xs.map (some ∘ .inl) ++ none :: rest) b1 [] []⟩) =
        some ⟨some 1, none, mkS rest (xs.reverse ++ b1) [] []⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro rest b1
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
      simp only [List.map_nil, List.nil_append, List.head?_cons, cond_false, List.tail_cons,
        List.reverse_nil]
      congr 2; funext k; fin_cases k <;> simp [Function.update]
    | cons x xs ih =>
      intro rest b1
      have hs : tm.step ⟨some 0, none, mkS ((x :: xs).map (some ∘ .inl) ++ none :: rest) b1 [] []⟩ =
          some ⟨some 0, none, mkS (xs.map (some ∘ .inl) ++ none :: rest) (x :: b1) [] []⟩ := by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.map_cons, Function.comp_apply, List.cons_append, List.head?_cons,
          cond_true, List.tail_cons]
        congr 2; funext k; fin_cases k <;> simp [Function.update]
      have hcomb := rIn_le (m₂ := (x :: xs).length + 1) (by simp; omega)
        (rIn_trans (rIn_single hs) (ih rest (x :: b1)))
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hcomb
  have hp1 : ∀ (ys : List βΓ) (b1 : List αΓ) (b2 : List βΓ), ∃ t ≤ ys.length + 1,
      (flip bind tm.step)^[t] (some ⟨some 1, none, mkS (ys.map (some ∘ .inr)) b1 b2 []⟩) =
      some ⟨some 2, none, mkS [] b1 (ys.reverse ++ b2) []⟩ := by
    intro ys
    induction ys with
    | nil =>
      intro b1 b2
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
      simp only [List.map_nil, List.head?_nil, Option.isSome_none, cond_false, List.tail_nil,
        List.reverse_nil, List.nil_append]
      congr 2; funext k; fin_cases k <;> simp [Function.update]
    | cons y ys ih =>
      intro b1 b2
      have hs : tm.step ⟨some 1, none, mkS ((y :: ys).map (some ∘ .inr)) b1 b2 []⟩ =
          some ⟨some 1, none, mkS (ys.map (some ∘ .inr)) b1 (y :: b2) []⟩ := by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.map_cons, Function.comp_apply, List.head?_cons, Option.isSome_some,
          cond_true, List.tail_cons]
        congr 2; funext k; fin_cases k <;> simp [Function.update]
      have hcomb := rIn_le (m₂ := (y :: ys).length + 1) (by simp; omega)
        (rIn_trans (rIn_single hs) (ih b1 (y :: b2)))
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hcomb
  have hp2 : ∀ (b1 : List αΓ) (b2 : List βΓ) (s3 : List (Option (βΓ ⊕ αΓ))), ∃ t ≤ b1.length + 1,
      (flip bind tm.step)^[t] (some ⟨some 2, none, mkS [] b1 b2 s3⟩) =
      some ⟨some 3, none, mkS [] [] b2 (none :: (b1.reverse.map (some ∘ .inr) ++ s3))⟩ := by
    intro b1
    induction b1 with
    | nil =>
      intro b2 s3
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
      simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil,
        List.reverse_nil, List.map_nil, List.nil_append]
      congr 2; funext k; fin_cases k <;> simp [Function.update]
    | cons x xs ih =>
      intro b2 s3
      have hs : tm.step ⟨some 2, none, mkS [] (x :: xs) b2 s3⟩ =
          some ⟨some 2, none, mkS [] xs b2 (some (.inr x) :: s3)⟩ := by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true, List.tail_cons]
        congr 2; funext k; fin_cases k <;> simp [Function.update]
      have hcomb := rIn_le (m₂ := (x :: xs).length + 1) (by simp; omega)
        (rIn_trans (rIn_single hs) (ih b2 (some (.inr x) :: s3)))
      simpa only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
        List.singleton_append, Function.comp_apply] using hcomb
  have hp3 : ∀ (b2 : List βΓ) (s3 : List (Option (βΓ ⊕ αΓ))), ∃ t ≤ b2.length + 1,
      (flip bind tm.step)^[t] (some ⟨some 3, none, mkS [] [] b2 s3⟩) =
      some ⟨none, none, mkS [] [] [] (b2.reverse.map (some ∘ .inl) ++ s3)⟩ := by
    intro b2
    induction b2 with
    | nil =>
      intro s3
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
      simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil,
        List.reverse_nil, List.map_nil, List.nil_append]
      congr 2; funext k; fin_cases k <;> simp [Function.update]
    | cons y ys ih =>
      intro s3
      have hs : tm.step ⟨some 3, none, mkS [] [] (y :: ys) s3⟩ =
          some ⟨some 3, none, mkS [] [] ys (some (.inl y) :: s3)⟩ := by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true, List.tail_cons]
        congr 2; funext k; fin_cases k <;> simp [Function.update]
      have hcomb := rIn_le (m₂ := (y :: ys).length + 1) (by simp; omega)
        (rIn_trans (rIn_single hs) (ih (some (.inl y) :: s3)))
      simpa only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
        List.singleton_append, Function.comp_apply] using hcomb
  refine mkPolyTimeGen_refl tm (fun k => by fin_cases k <;> dsimp [tm, Γ4] <;> infer_instance)
    rfl rfl (C 2 * X + C 4) fun ⟨a, b⟩ => ?_
  have hinit : initList tm (encPair ea eb (a, b)) =
      (⟨some 0, none, mkS ((ea a).map (some ∘ .inl) ++ none :: (eb b).map (some ∘ .inr)) [] [] []⟩ :
        tm.Cfg) := by
    dsimp only [initList, tm, encPair]
    simp only [List.append_assoc, List.singleton_append]
    congr 1; funext k; fin_cases k <;> simp [mkS]
  have hhalt : haltList tm (encPair eb ea (b, a)) =
      (⟨none, none, mkS [] [] [] (encPair eb ea (b, a))⟩ : tm.Cfg) := by
    dsimp only [haltList, tm]; congr 1; funext k; fin_cases k <;> simp [mkS]
  dsimp only [Prod.swap]
  rw [hinit, hhalt]
  have h0 := hp0 (ea a) ((eb b).map (some ∘ .inr)) []
  simp only [List.append_nil] at h0
  have h1 := hp1 (eb b) (ea a).reverse []
  simp only [List.append_nil] at h1
  have h2 := hp2 (ea a).reverse (eb b).reverse []
  simp only [List.reverse_reverse, List.append_nil] at h2
  have h3 := hp3 (eb b).reverse (none :: (ea a).map (some ∘ .inr))
  simp only [List.reverse_reverse] at h3
  have hcomb := rIn_trans (rIn_trans (rIn_trans h0 h1) h2) h3
  have hbound : (ea a).length + 1 + ((eb b).length + 1) + ((ea a).reverse.length + 1) +
      ((eb b).reverse.length + 1) ≤ (C 2 * X + C 4).eval (encPair ea eb (a, b)).length := by
    simp only [encPair_length, List.length_reverse, eval_add, eval_mul, eval_C, eval_X]; omega
  refine rIn_le hbound ?_
  rw [show encPair eb ea (b, a) =
      (eb b).map (some ∘ .inl) ++ none :: (ea a).map (some ∘ .inr) by
    simp [encPair, List.append_assoc]]
  exact hcomb

/-! ### `selectBool`, `mapFst`, and `foldl` -/

private lemma polyTimeGen_selectBool {β βΓ : Type} [Fintype βΓ] [Inhabited βΓ]
    (eb : β → List βΓ) :
    PolyTimeGen (encPair (fun b : Bool => [b]) (encPair eb eb)) eb
      (fun p => if p.1 then p.2.1 else p.2.2) := by
  let InΓ := Option (Bool ⊕ Option (βΓ ⊕ βΓ))
  let Γ3 : Fin 3 → Type := fun | 0 => InΓ | 1 => βΓ | 2 => βΓ
  let tm : FinTM2 := {
    K := Fin 3, kDecidableEq := inferInstance, kFin := inferInstance
    k₀ := 0, k₁ := 2, Γ := Γ3
    Λ := Fin 6, main := 0, ΛFin := inferInstance
    σ := Option InΓ, initialState := none, σFin := inferInstance
    Γk₀Fin := inferInstance
    m := fun
      | 0 => .pop 0 (fun _ o => o)
          (.pop 0 (fun s _ => s)
            (.branch (fun s => match s with | some (some (.inl true)) => true | _ => false)
              (.load (fun _ => none) (.goto fun _ => 1))
              (.load (fun _ => none) (.goto fun _ => 2))))
      | 1 => .pop 0 (fun _ o => o)
          (.branch (fun o => match o with | some (some (.inr (some (.inl _)))) => true | _ => false)
            (.push 1 (fun o =>
              match o with | some (some (.inr (some (.inl y)))) => y | _ => default)
              (.load (fun _ => none) (.goto fun _ => 1)))
            (.load (fun _ => none) (.goto fun _ => 3)))
      | 2 => .pop 0 (fun _ o => o)
          (.branch (fun o => match o with | some (some (.inr (some (.inl _)))) => true | _ => false)
            (.load (fun _ => none) (.goto fun _ => 2))
            (.load (fun _ => none) (.goto fun _ => 4)))
      | 3 => .pop 0 (fun _ o => o)
          (.branch Option.isSome
            (.load (fun _ => none) (.goto fun _ => 3))
            (.goto fun _ => 5))
      | 4 => .pop 0 (fun _ o => o)
          (.branch Option.isSome
            (.push 1 (fun o =>
              match o with | some (some (.inr (some (.inr y)))) => y | _ => default)
              (.load (fun _ => none) (.goto fun _ => 4)))
            (.goto fun _ => 5))
      | 5 => .pop 1 (fun _ o => o.map (fun y => some (.inr (some (.inl y)))))
          (.branch Option.isSome
            (.push 2 (fun o =>
              match o with | some (some (.inr (some (.inl y)))) => y | _ => default)
              (.load (fun _ => none) (.goto fun _ => 5)))
            .halt)
  }
  let mkS (s0 : List InΓ) (s1 s2 : List βΓ) : ∀ k : Fin 3, List (Γ3 k)
    | 0 => s0 | 1 => s1 | 2 => s2
  have hp1 : ∀ (ys : List βΓ) (rest : List InΓ) (b : List βΓ), ∃ t ≤ ys.length + 1,
      (flip bind tm.step)^[t]
        (some ⟨some 1, none,
          mkS (ys.map (some ∘ .inr ∘ some ∘ .inl) ++ some (.inr none) :: rest) b []⟩) =
      some ⟨some 3, none, mkS rest (ys.reverse ++ b) []⟩ := by
    intro ys
    induction ys with
    | nil =>
      intro rest b
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
      simp only [List.map_nil, List.nil_append, List.head?_cons, cond_false, List.tail_cons,
        List.reverse_nil]
      congr 2; funext k; fin_cases k <;> simp [Function.update]
    | cons y ys ih =>
      intro rest b
      have hs : tm.step
          ⟨some 1, none,
            mkS ((y :: ys).map (some ∘ .inr ∘ some ∘ .inl) ++ some (.inr none) :: rest) b []⟩ =
          some ⟨some 1, none,
            mkS (ys.map (some ∘ .inr ∘ some ∘ .inl) ++ some (.inr none) :: rest) (y :: b) []⟩ := by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.map_cons, Function.comp_apply, List.cons_append, List.head?_cons,
          cond_true, List.tail_cons]
        congr 2; funext k; fin_cases k <;> simp [Function.update]
      have hcomb := rIn_le (m₂ := (y :: ys).length + 1) (by simp; omega)
        (rIn_trans (rIn_single hs) (ih rest (y :: b)))
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hcomb
  have hp2 : ∀ (ys : List βΓ) (rest : List InΓ), ∃ t ≤ ys.length + 1,
      (flip bind tm.step)^[t]
        (some ⟨some 2, none,
          mkS (ys.map (some ∘ .inr ∘ some ∘ .inl) ++ some (.inr none) :: rest) [] []⟩) =
      some ⟨some 4, none, mkS rest [] []⟩ := by
    intro ys
    induction ys with
    | nil =>
      intro rest
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
      simp only [List.map_nil, List.nil_append, List.head?_cons, cond_false, List.tail_cons]
      congr 2; funext k; fin_cases k <;> simp [Function.update]
    | cons y ys ih =>
      intro rest
      have hs : tm.step
          ⟨some 2, none,
            mkS ((y :: ys).map (some ∘ .inr ∘ some ∘ .inl) ++ some (.inr none) :: rest) [] []⟩ =
          some ⟨some 2, none,
            mkS (ys.map (some ∘ .inr ∘ some ∘ .inl) ++ some (.inr none) :: rest) [] []⟩ := by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.map_cons, Function.comp_apply, List.cons_append, List.head?_cons,
          cond_true, List.tail_cons]
        congr 2; funext k; fin_cases k <;> simp [Function.update]
      exact rIn_le (m₂ := (y :: ys).length + 1) (by simp; omega)
        (rIn_trans (rIn_single hs) (ih rest))
  have hp3 : ∀ (rest : List InΓ) (b : List βΓ), ∃ t ≤ rest.length + 1,
      (flip bind tm.step)^[t] (some ⟨some 3, none, mkS rest b []⟩) =
      some ⟨some 5, none, mkS [] b []⟩ := by
    intro rest
    induction rest with
    | nil =>
      intro b
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
      simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
      congr 2; funext k; fin_cases k <;> simp [Function.update]
    | cons r rs ih =>
      intro b
      have hs : tm.step ⟨some 3, none, mkS (r :: rs) b []⟩ =
          some ⟨some 3, none, mkS rs b []⟩ := by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.head?_cons, Option.isSome_some, cond_true, List.tail_cons]
        congr 2; funext k; fin_cases k <;> simp [Function.update]
      exact rIn_le (m₂ := (r :: rs).length + 1) (by simp; omega)
        (rIn_trans (rIn_single hs) (ih b))
  have hp4 : ∀ (ys b : List βΓ), ∃ t ≤ ys.length + 1,
      (flip bind tm.step)^[t]
        (some ⟨some 4, none, mkS (ys.map (some ∘ .inr ∘ some ∘ .inr)) b []⟩) =
      some ⟨some 5, none, mkS [] (ys.reverse ++ b) []⟩ := by
    intro ys
    induction ys with
    | nil =>
      intro b
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
      simp only [List.map_nil, List.head?_nil, Option.isSome_none, cond_false, List.tail_nil,
        List.reverse_nil, List.nil_append]
      congr 2; funext k; fin_cases k <;> simp [Function.update]
    | cons y ys ih =>
      intro b
      have hs : tm.step ⟨some 4, none, mkS ((y :: ys).map (some ∘ .inr ∘ some ∘ .inr)) b []⟩ =
          some ⟨some 4, none, mkS (ys.map (some ∘ .inr ∘ some ∘ .inr)) (y :: b) []⟩ := by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.map_cons, Function.comp_apply, List.head?_cons, Option.isSome_some,
          cond_true, List.tail_cons]
        congr 2; funext k; fin_cases k <;> simp [Function.update]
      have hcomb := rIn_le (m₂ := (y :: ys).length + 1) (by simp; omega)
        (rIn_trans (rIn_single hs) (ih (y :: b)))
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hcomb
  have hp5 : ∀ (b s2 : List βΓ), ∃ t ≤ b.length + 1,
      (flip bind tm.step)^[t] (some ⟨some 5, none, mkS [] b s2⟩) =
      some ⟨none, none, mkS [] [] (b.reverse ++ s2)⟩ := by
    intro b
    induction b with
    | nil =>
      intro s2
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
      simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil,
        List.reverse_nil, List.nil_append]
      congr 2; funext k; fin_cases k <;> simp [Function.update]
    | cons y ys ih =>
      intro s2
      have hs : tm.step ⟨some 5, none, mkS [] (y :: ys) s2⟩ =
          some ⟨some 5, none, mkS [] ys (y :: s2)⟩ := by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true, List.tail_cons]
        congr 2; funext k; fin_cases k <;> simp [Function.update]
      have hcomb := rIn_le (m₂ := (y :: ys).length + 1) (by simp; omega)
        (rIn_trans (rIn_single hs) (ih (y :: s2)))
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hcomb
  refine mkPolyTimeGen_refl tm (fun k => by fin_cases k <;> dsimp [tm, Γ3] <;> infer_instance)
    rfl rfl (C 2 * X + C 5) fun ⟨flag, y1, y2⟩ => ?_
  let body : List InΓ :=
    (eb y1).map (some ∘ .inr ∘ some ∘ .inl) ++
    some (.inr none) :: (eb y2).map (some ∘ .inr ∘ some ∘ .inr)
  have henc : encPair (fun b : Bool => [b]) (encPair eb eb) (flag, (y1, y2)) =
      some (.inl flag) :: none :: body := by
    simp only [encPair, body, List.map_cons, List.map_nil, List.map_append, List.map_map,
      List.append_assoc, List.cons_append, List.nil_append, Function.comp_def]
  have hinit : initList tm (encPair (fun b : Bool => [b]) (encPair eb eb) (flag, (y1, y2))) =
      (⟨some 0, none, mkS (some (.inl flag) :: none :: body) [] []⟩ : tm.Cfg) := by
    rw [henc]
    dsimp only [initList, tm]; congr 1; funext k; fin_cases k <;> simp [mkS]
  have hhalt : haltList tm (eb (if flag then y1 else y2)) =
      (⟨none, none, mkS [] [] (eb (if flag then y1 else y2))⟩ : tm.Cfg) := by
    dsimp only [haltList, tm]; congr 1; funext k; fin_cases k <;> simp [mkS]
  dsimp only
  rw [hinit, hhalt]
  cases flag
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hs0 : tm.step ⟨some 0, none, mkS (some (.inl false) :: none :: body) [] []⟩ =
        some ⟨some 2, none, mkS body [] []⟩ := by
      dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
      simp only [List.head?_cons, List.tail_cons, cond_false, Function.update_self]
      congr 2; funext k; fin_cases k <;> simp [Function.update]
    have h2 := hp2 (eb y1) ((eb y2).map (some ∘ .inr ∘ some ∘ .inr))
    have h4 := hp4 (eb y2) []
    simp only [List.append_nil] at h4
    have h5 := hp5 (eb y2).reverse []
    simp only [List.reverse_reverse, List.append_nil] at h5
    refine rIn_le ?_ (rIn_trans (rIn_single hs0) (rIn_trans h2 (rIn_trans h4 h5)))
    simp only [encPair_length, List.length_singleton, List.length_reverse, eval_add, eval_mul,
      eval_C, eval_X]
    omega
  · simp only [↓reduceIte]
    have hs0 : tm.step ⟨some 0, none, mkS (some (.inl true) :: none :: body) [] []⟩ =
        some ⟨some 1, none, mkS body [] []⟩ := by
      dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
      simp only [List.head?_cons, List.tail_cons, cond_true, Function.update_self]
      congr 2; funext k; fin_cases k <;> simp [Function.update]
    have h1 := hp1 (eb y1) ((eb y2).map (some ∘ .inr ∘ some ∘ .inr)) []
    simp only [List.append_nil] at h1
    have h3 := hp3 ((eb y2).map (some ∘ .inr ∘ some ∘ .inr)) (eb y1).reverse
    have h5 := hp5 (eb y1).reverse []
    simp only [List.reverse_reverse, List.append_nil] at h5
    refine rIn_le ?_ (rIn_trans (rIn_single hs0) (rIn_trans h1 (rIn_trans h3 h5)))
    simp only [encPair_length, List.length_singleton, List.length_map, List.length_reverse,
      eval_add, eval_mul, eval_C, eval_X]
    omega

private lemma polyTimeGen_mapFst {α β γ αΓ βΓ γΓ : Type}
    [Fintype αΓ] [Inhabited αΓ] [Fintype βΓ] [Inhabited βΓ] [Fintype γΓ] [Inhabited γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β}
    (hf : PolyTimeGen ea eb f) :
    PolyTimeGen (encPair ea ec) (encPair eb ec) (fun p => (f p.1, p.2)) := by
  obtain ⟨M, hfinM⟩ := hf
  let EΓ : Fin 5 → Type := fun
    | 0 => Option (αΓ ⊕ γΓ) | 1 => αΓ | 2 => γΓ | 3 => βΓ | 4 => Option (βΓ ⊕ γΓ)
  let Eσ := Option (Option (αΓ ⊕ γΓ) ⊕ βΓ)
  let em : Fin 6 → TM2.Stmt (liftΓ M.tm EΓ) (LiftΛ M.tm (Fin 6)) (Liftσ M.tm Eσ) := fun
    | 0 => .pop (.inr 0) (fun s o => (s.1, o.map .inl))
        (.branch (fun s => match s.2 with | some (.inl (some (.inl _))) => true | _ => false)
          (.push (.inr 1)
            (fun s => match s.2 with | some (.inl (some (.inl x))) => x | _ => default)
            (.load (fun s => (s.1, none)) (.goto fun _ => .inr 0)))
          (.load (fun s => (s.1, none)) (.goto fun _ => .inr 1)))
    | 1 => .pop (.inr 0) (fun s o => (s.1, o.map .inl))
        (.branch (fun s => s.2.isSome)
          (.push (.inr 2)
            (fun s => match s.2 with | some (.inl (some (.inr z))) => z | _ => default)
            (.load (fun s => (s.1, none)) (.goto fun _ => .inr 1)))
          (.goto fun _ => .inr 2))
    | 2 => .pop (.inr 1) (fun s o => (s.1, o.map (fun x => .inl (some (.inl x)))))
        (.branch (fun s => s.2.isSome)
          (.push (.inl M.tm.k₀)
            (fun s => match s.2 with
              | some (.inl (some (.inl x))) => M.inputAlphabet.symm x
              | _ => M.inputAlphabet.symm default)
            (.load (fun s => (s.1, none)) (.goto fun _ => .inr 2)))
          (.goto fun _ => .inl M.tm.main))
    | 3 => .pop (.inr 2) (fun s o => (s.1, o.map (fun z => .inl (some (.inr z)))))
        (.branch (fun s => s.2.isSome)
          (.push (.inr 4)
            (fun s => match s.2 with | some (.inl (some (.inr z))) => some (.inr z) | _ => none)
            (.load (fun s => (s.1, none)) (.goto fun _ => .inr 3)))
          (.push (.inr 4) (fun _ => none) (.goto fun _ => .inr 4)))
    | 4 => .pop (.inl M.tm.k₁) (fun s o => (s.1, o.map (fun y => .inr (M.outputAlphabet y))))
        (.branch (fun s => s.2.isSome)
          (.push (.inr 3) (fun s => match s.2 with | some (.inr y) => y | _ => default)
            (.load (fun s => (s.1, none)) (.goto fun _ => .inr 4)))
          (.goto fun _ => .inr 5))
    | 5 => .pop (.inr 3) (fun s o => (s.1, o.map .inr))
        (.branch (fun s => s.2.isSome)
          (.push (.inr 4)
            (fun s => match s.2 with | some (.inr y) => some (.inl y) | _ => none)
            (.load (fun s => (s.1, none)) (.goto fun _ => .inr 5)))
          .halt)
  let big := liftOneFinTM2 M.tm EΓ 0 4 (0 : Fin 6) (3 : Fin 6) (none : Eσ) em
  let mkE (s0 : List (Option (αΓ ⊕ γΓ))) (s1 : List αΓ) (s2 : List γΓ) (s3 : List βΓ)
      (s4 : List (Option (βΓ ⊕ γΓ))) : ∀ e : Fin 5, List (EΓ e)
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4
  have hp0 : ∀ (xs : List αΓ) (rest : List (Option (αΓ ⊕ γΓ))) (b1 : List αΓ),
      ∃ t ≤ xs.length + 1,
        (flip bind big.step)^[t]
          (some ⟨some (.inr 0), (M.tm.initialState, none),
            liftMkStk M.tm (fun _ => [])
              (mkE (xs.map (some ∘ .inl) ++ none :: rest) b1 [] [] [])⟩) =
        some ⟨some (.inr 1), (M.tm.initialState, none),
          liftMkStk M.tm (fun _ => []) (mkE rest (xs.reverse ++ b1) [] [] [])⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro rest b1
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, big, liftOneFinTM2, em,
        TM2.stepAux, liftMkStk, mkE]
      simp only [List.map_nil, List.nil_append, List.head?_cons, Option.map_some, cond_false,
        List.tail_cons, List.reverse_nil]
      congr 2; rw [update_liftMkStk_inr]; congr 1; funext e; fin_cases e <;> simp [Function.update]
    | cons x xs ih =>
      intro rest b1
      have hs : big.step
          ⟨some (.inr 0), (M.tm.initialState, none),
            liftMkStk M.tm (fun _ => [])
              (mkE ((x :: xs).map (some ∘ .inl) ++ none :: rest) b1 [] [] [])⟩ =
          some ⟨some (.inr 0), (M.tm.initialState, none),
            liftMkStk M.tm (fun _ => [])
              (mkE (xs.map (some ∘ .inl) ++ none :: rest) (x :: b1) [] [] [])⟩ := by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, liftMkStk, mkE]
        simp only [List.map_cons, Function.comp_apply, List.cons_append, List.head?_cons,
          Option.map_some, cond_true, List.tail_cons]
        congr 2
        rw [update_liftMkStk_inr]; dsimp only [liftMkStk, Function.update]
        rw [update_liftMkStk_inr]; congr 1; funext e; fin_cases e <;> simp [Function.update]
      have hcomb := rIn_le (m₂ := (x :: xs).length + 1) (by simp; omega)
        (rIn_trans (rIn_single hs) (ih rest (x :: b1)))
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hcomb
  have hp1 : ∀ (zs : List γΓ) (b1 : List αΓ) (b2 : List γΓ), ∃ t ≤ zs.length + 1,
      (flip bind big.step)^[t]
        (some ⟨some (.inr 1), (M.tm.initialState, none),
          liftMkStk M.tm (fun _ => []) (mkE (zs.map (some ∘ .inr)) b1 b2 [] [])⟩) =
      some ⟨some (.inr 2), (M.tm.initialState, none),
        liftMkStk M.tm (fun _ => []) (mkE [] b1 (zs.reverse ++ b2) [] [])⟩ := by
    intro zs
    induction zs with
    | nil =>
      intro b1 b2
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, big, liftOneFinTM2, em,
        TM2.stepAux, liftMkStk, mkE]
      simp only [List.map_nil, List.head?_nil, Option.map_none, Option.isSome_none, cond_false,
        List.tail_nil, List.reverse_nil, List.nil_append]
      congr 2; rw [update_liftMkStk_inr]; congr 1; funext e; fin_cases e <;> simp [Function.update]
    | cons z zs ih =>
      intro b1 b2
      have hs : big.step
          ⟨some (.inr 1), (M.tm.initialState, none),
            liftMkStk M.tm (fun _ => []) (mkE ((z :: zs).map (some ∘ .inr)) b1 b2 [] [])⟩ =
          some ⟨some (.inr 1), (M.tm.initialState, none),
            liftMkStk M.tm (fun _ => []) (mkE (zs.map (some ∘ .inr)) b1 (z :: b2) [] [])⟩ := by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, liftMkStk, mkE]
        simp only [List.map_cons, Function.comp_apply, List.head?_cons, Option.map_some,
          Option.isSome_some, cond_true, List.tail_cons]
        congr 2
        rw [update_liftMkStk_inr]; dsimp only [liftMkStk, Function.update]
        rw [update_liftMkStk_inr]; congr 1; funext e; fin_cases e <;> simp [Function.update]
      have hcomb := rIn_le (m₂ := (z :: zs).length + 1) (by simp; omega)
        (rIn_trans (rIn_single hs) (ih b1 (z :: b2)))
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hcomb
  have hp2 : ∀ (b1 : List αΓ) (b2 : List γΓ) (ms : List (M.tm.Γ M.tm.k₀)),
      ∃ t ≤ b1.length + 1,
        (flip bind big.step)^[t]
          (some ⟨some (.inr 2), (M.tm.initialState, none),
            liftMkStk M.tm (initList M.tm ms).stk (mkE [] b1 b2 [] [])⟩) =
        some ⟨some (.inl M.tm.main), (M.tm.initialState, none),
          liftMkStk M.tm (initList M.tm (b1.reverse.map M.inputAlphabet.symm ++ ms)).stk
            (mkE [] [] b2 [] [])⟩ := by
    intro b1
    induction b1 with
    | nil =>
      intro b2 ms
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, big, liftOneFinTM2, em,
        TM2.stepAux, liftMkStk, mkE]
      simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil,
        List.reverse_nil, List.map_nil, List.nil_append]
      congr 2; rw [update_liftMkStk_inr]; congr 1; funext e; fin_cases e <;> simp [Function.update]
    | cons x xs ih =>
      intro b2 ms
      have hk0 : (initList M.tm ms).stk M.tm.k₀ = ms := by simp [initList]
      have hs : big.step
          ⟨some (.inr 2), (M.tm.initialState, none),
            liftMkStk M.tm (initList M.tm ms).stk (mkE [] (x :: xs) b2 [] [])⟩ =
          some ⟨some (.inr 2), (M.tm.initialState, none),
            liftMkStk M.tm (initList M.tm (M.inputAlphabet.symm x :: ms)).stk
              (mkE [] xs b2 [] [])⟩ := by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, liftMkStk, mkE]
        simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true, List.tail_cons]
        congr 2
        rw [update_liftMkStk_inr]; dsimp only [liftMkStk]; rw [hk0]
        rw [update_liftMkStk_inl]
        congr 1
        · funext k
          by_cases hk : k = M.tm.k₀
          · subst hk; simp only [Function.update, initList, ↓reduceDIte]; rfl
          · simp only [Function.update, initList, dif_neg hk]
        · funext e; fin_cases e <;> simp [Function.update]
      have hcomb := rIn_le (m₂ := (x :: xs).length + 1) (by simp; omega)
        (rIn_trans (rIn_single hs) (ih b2 (M.inputAlphabet.symm x :: ms)))
      simpa only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
        List.singleton_append] using hcomb
  have hp3 : ∀ (b2 : List γΓ) (ms : List (M.tm.Γ M.tm.k₁)) (s4 : List (Option (βΓ ⊕ γΓ))),
      ∃ t ≤ b2.length + 1,
        (flip bind big.step)^[t]
          (some ⟨some (.inr 3), (M.tm.initialState, none),
            liftMkStk M.tm (haltList M.tm ms).stk (mkE [] [] b2 [] s4)⟩) =
        some ⟨some (.inr 4), (M.tm.initialState, none),
          liftMkStk M.tm (haltList M.tm ms).stk
            (mkE [] [] [] [] (none :: (b2.reverse.map (some ∘ .inr) ++ s4)))⟩ := by
    intro b2
    induction b2 with
    | nil =>
      intro ms s4
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, big, liftOneFinTM2, em,
        TM2.stepAux, liftMkStk, mkE]
      simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil,
        List.reverse_nil, List.map_nil, List.nil_append]
      congr 2
      rw [update_liftMkStk_inr]; dsimp only [liftMkStk, Function.update]
      rw [update_liftMkStk_inr]; congr 1; funext e; fin_cases e <;> simp [Function.update]
    | cons z zs ih =>
      intro ms s4
      have hs : big.step
          ⟨some (.inr 3), (M.tm.initialState, none),
            liftMkStk M.tm (haltList M.tm ms).stk (mkE [] [] (z :: zs) [] s4)⟩ =
          some ⟨some (.inr 3), (M.tm.initialState, none),
            liftMkStk M.tm (haltList M.tm ms).stk (mkE [] [] zs [] (some (.inr z) :: s4))⟩ := by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, liftMkStk, mkE]
        simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true, List.tail_cons]
        congr 2
        rw [update_liftMkStk_inr]; dsimp only [liftMkStk, Function.update]
        rw [update_liftMkStk_inr]; congr 1; funext e; fin_cases e <;> simp [Function.update]
      have hcomb := rIn_le (m₂ := (z :: zs).length + 1) (by simp; omega)
        (rIn_trans (rIn_single hs) (ih ms (some (.inr z) :: s4)))
      simpa only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
        List.singleton_append, Function.comp_apply] using hcomb
  have hp4 : ∀ (ms : List (M.tm.Γ M.tm.k₁)) (b3 : List βΓ) (s4 : List (Option (βΓ ⊕ γΓ))),
      ∃ t ≤ ms.length + 1,
        (flip bind big.step)^[t]
          (some ⟨some (.inr 4), (M.tm.initialState, none),
            liftMkStk M.tm (haltList M.tm ms).stk (mkE [] [] [] b3 s4)⟩) =
        some ⟨some (.inr 5), (M.tm.initialState, none),
          liftMkStk M.tm (fun _ => [])
            (mkE [] [] [] (ms.reverse.map M.outputAlphabet ++ b3) s4)⟩ := by
    intro ms
    induction ms with
    | nil =>
      intro b3 s4
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      have hnil : (haltList M.tm []).stk = fun _ => [] := by
        funext k; simp only [haltList]; split_ifs with h
        · subst h; rfl
        · rfl
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, big, liftOneFinTM2, em,
        TM2.stepAux, liftMkStk, mkE]
      simp only [hnil, List.head?_nil, Option.map_none, Option.isSome_none, cond_false,
        List.tail_nil, List.reverse_nil, List.map_nil, List.nil_append]
      congr 2; rw [update_liftMkStk_inl]; congr 1
      funext k; by_cases hk : k = M.tm.k₁
      · subst hk; simp only [Function.update, ↓reduceDIte]
      · simp only [Function.update, dif_neg hk]
    | cons y ys ih =>
      intro b3 s4
      have hk1 : (haltList M.tm (y :: ys)).stk M.tm.k₁ = y :: ys := by simp [haltList]
      have hs : big.step
          ⟨some (.inr 4), (M.tm.initialState, none),
            liftMkStk M.tm (haltList M.tm (y :: ys)).stk (mkE [] [] [] b3 s4)⟩ =
          some ⟨some (.inr 4), (M.tm.initialState, none),
            liftMkStk M.tm (haltList M.tm ys).stk
              (mkE [] [] [] (M.outputAlphabet y :: b3) s4)⟩ := by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, liftMkStk, mkE]
        simp only [hk1, List.head?_cons, Option.map_some, Option.isSome_some, cond_true,
          List.tail_cons]
        congr 2
        rw [update_liftMkStk_inl]; dsimp only [liftMkStk]
        rw [update_liftMkStk_inr]
        congr 1
        · funext k; by_cases hk : k = M.tm.k₁
          · subst hk; simp only [Function.update, haltList, ↓reduceDIte]; rfl
          · simp only [Function.update, haltList, dif_neg hk]
        · funext e; fin_cases e <;> simp [Function.update]
      have hcomb := rIn_le (m₂ := (y :: ys).length + 1) (by simp; omega)
        (rIn_trans (rIn_single hs) (ih (M.outputAlphabet y :: b3) s4))
      simpa only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
        List.singleton_append] using hcomb
  have hp5 : ∀ (b3 : List βΓ) (s4 : List (Option (βΓ ⊕ γΓ))), ∃ t ≤ b3.length + 1,
      (flip bind big.step)^[t]
        (some ⟨some (.inr 5), (M.tm.initialState, none),
          liftMkStk M.tm (fun _ => []) (mkE [] [] [] b3 s4)⟩) =
      some ⟨none, (M.tm.initialState, none),
        liftMkStk M.tm (fun _ => []) (mkE [] [] [] [] (b3.reverse.map (some ∘ .inl) ++ s4))⟩ := by
    intro b3
    induction b3 with
    | nil =>
      intro s4
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, big, liftOneFinTM2, em,
        TM2.stepAux, liftMkStk, mkE]
      simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil,
        List.reverse_nil, List.map_nil, List.nil_append]
      congr 2; rw [update_liftMkStk_inr]; congr 1; funext e; fin_cases e <;> simp [Function.update]
    | cons y ys ih =>
      intro s4
      have hs : big.step
          ⟨some (.inr 5), (M.tm.initialState, none),
            liftMkStk M.tm (fun _ => []) (mkE [] [] [] (y :: ys) s4)⟩ =
          some ⟨some (.inr 5), (M.tm.initialState, none),
            liftMkStk M.tm (fun _ => []) (mkE [] [] [] ys (some (.inl y) :: s4))⟩ := by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, liftMkStk, mkE]
        simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true, List.tail_cons]
        congr 2
        rw [update_liftMkStk_inr]; dsimp only [liftMkStk, Function.update]
        rw [update_liftMkStk_inr]; congr 1; funext e; fin_cases e <;> simp [Function.update]
      have hcomb := rIn_le (m₂ := (y :: ys).length + 1) (by simp; omega)
        (rIn_trans (rIn_single hs) (ih (some (.inl y) :: s4)))
      simpa only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
        List.singleton_append, Function.comp_apply] using hcomb
  let Lout : Polynomial ℕ := X + C (tmMaxPush M.tm) * M.time
  let Tpoly : Polynomial ℕ := C 2 * X + M.time + C 2 * Lout + C 6
  refine mkPolyTimeGen_refl big
    (fun k => by
      cases k with
      | inl k1 => exact hfinM k1
      | inr e => fin_cases e <;> dsimp [big, liftOneFinTM2, liftΓ, EΓ] <;> infer_instance)
    rfl rfl Tpoly fun ⟨a, c⟩ => ?_
  have hinit : initList big (encPair ea ec (a, c)) =
      (⟨some (.inr 0), (M.tm.initialState, none),
        liftMkStk M.tm (fun _ => [])
          (mkE ((ea a).map (some ∘ .inl) ++ none :: (ec c).map (some ∘ .inr)) [] [] [] [])⟩ :
        big.Cfg) := by
    dsimp only [initList, big, liftOneFinTM2, encPair]
    simp only [List.append_assoc, List.singleton_append]
    congr 1; funext k
    cases k with
    | inl k1 =>
      have hne : (Sum.inl k1 : LiftK M.tm (Fin 5)) ≠ Sum.inr 0 := Sum.inl_ne_inr
      simp only [liftMkStk, dif_neg hne]
    | inr e =>
      fin_cases e <;> simp [liftMkStk, mkE]
  have hhalt : haltList big (encPair eb ec (f a, c)) =
      (⟨none, (M.tm.initialState, none),
        liftMkStk M.tm (fun _ => []) (mkE [] [] [] [] (encPair eb ec (f a, c)))⟩ : big.Cfg) := by
    dsimp only [haltList, big, liftOneFinTM2]
    congr 1; funext k
    cases k with
    | inl k1 =>
      have hne : (Sum.inl k1 : LiftK M.tm (Fin 5)) ≠ Sum.inr 4 := Sum.inl_ne_inr
      simp only [liftMkStk, dif_neg hne]
    | inr e =>
      fin_cases e <;> simp [liftMkStk, mkE]
  dsimp only
  rw [hinit, hhalt]
  have h0 := hp0 (ea a) ((ec c).map (some ∘ .inr)) []
  simp only [List.append_nil] at h0
  have h1 := hp1 (ec c) (ea a).reverse []
  simp only [List.append_nil] at h1
  have hinit_nil : (initList M.tm []).stk = fun _ => [] := by
    funext k; simp only [initList]; split_ifs with h
    · subst h; rfl
    · rfl
  have h2 := hp2 (ea a).reverse (ec c).reverse []
  simp only [hinit_nil, List.reverse_reverse, List.append_nil] at h2
  have hM := M.outputsFun a
  have hsim : ∃ t ≤ M.time.eval (ea a).length,
      (flip bind big.step)^[t]
        (some ⟨some (.inl M.tm.main), (M.tm.initialState, none),
          liftMkStk M.tm (initList M.tm ((ea a).map M.inputAlphabet.symm)).stk
            (mkE [] [] (ec c).reverse [] [])⟩) =
      some ⟨some (.inr 3), (M.tm.initialState, none),
        liftMkStk M.tm (haltList M.tm ((eb (f a)).map M.outputAlphabet.symm)).stk
          (mkE [] [] (ec c).reverse [] [])⟩ :=
    ⟨hM.steps, hM.steps_le_m,
      sim_liftOneFinTM2 M.tm (none : Eσ) (mkE [] [] (ec c).reverse [] []) hM.steps
        hM.evals_in_steps⟩
  have h3 := hp3 (ec c).reverse ((eb (f a)).map M.outputAlphabet.symm) []
  simp only [List.reverse_reverse, List.append_nil] at h3
  have h4 := hp4 ((eb (f a)).map M.outputAlphabet.symm) []
    (none :: (ec c).map (some ∘ .inr))
  have hmap_cancel : ((eb (f a)).map M.outputAlphabet.symm).reverse.map M.outputAlphabet =
      (eb (f a)).reverse := by
    rw [List.map_reverse, List.map_map]
    simp [Function.comp_def]
  simp only [hmap_cancel, List.append_nil] at h4
  have h5 := hp5 (eb (f a)).reverse (none :: (ec c).map (some ∘ .inr))
  simp only [List.reverse_reverse] at h5
  have hcomb := rIn_trans (rIn_trans (rIn_trans (rIn_trans (rIn_trans h0 h1) h2) hsim) h3)
    (rIn_trans h4 h5)
  have hle_a : (ea a).length ≤ (encPair ea ec (a, c)).length := by
    rw [encPair_length]; omega
  have htime_le : M.time.eval (ea a).length ≤ M.time.eval (encPair ea ec (a, c)).length :=
    eval_mono M.time hle_a
  have hout_le : (eb (f a)).length ≤ Lout.eval (encPair ea ec (a, c)).length := by
    have hout := tm_output_length_le hM
    simp only [List.length_map] at hout
    have hL : Lout.eval (ea a).length ≤ Lout.eval (encPair ea ec (a, c)).length :=
      eval_mono Lout hle_a
    simp only [Lout, eval_add, eval_X, eval_mul, eval_C] at hL ⊢
    linarith
  have hbound : (ea a).length + 1 + ((ec c).length + 1) + ((ea a).reverse.length + 1) +
      M.time.eval (ea a).length + ((ec c).reverse.length + 1) +
      ((((eb (f a)).map M.outputAlphabet.symm).length + 1) + ((eb (f a)).reverse.length + 1)) ≤
      Tpoly.eval (encPair ea ec (a, c)).length := by
    simp only [Tpoly, eval_add, eval_mul, eval_C, eval_X, List.length_reverse, List.length_map,
      encPair_length] at hout_le htime_le ⊢
    linarith
  refine rIn_le hbound ?_
  rw [show encPair eb ec (f a, c) =
      (eb (f a)).map (some ∘ .inl) ++ none :: (ec c).map (some ∘ .inr) by
    simp [encPair, List.append_assoc]]
  exact hcomb

/-! ### Loop helpers & Universal `polyTimeGen_foldl` combinator -/

private lemma while_list_loop {tm : FinTM2} {α β : Type}
    (cfg : List α → β → tm.Cfg) (upd : α → β → β) (target : β → tm.Cfg)
    (hstep : ∀ x xs b, tm.step (cfg (x :: xs) b) = some (cfg xs (upd x b)))
    (hnil : ∀ b, tm.step (cfg [] b) = some (target b))
    (xs : List α) (b : β) :
    ∃ t ≤ xs.length + 1,
      (flip bind tm.step)^[t] (some (cfg xs b)) =
      some (target (xs.foldl (fun acc x => upd x acc) b)) := by
  induction xs generalizing b with
  | nil => exact ⟨1, le_rfl, hnil b⟩
  | cons x xs ih =>
    exact rIn_le (by simp; omega) (rIn_trans (rIn_single (hstep x xs b)) (ih (upd x b)))

private lemma foldl_cons_map {α β : Type} (f : α → β) (xs : List α) (b : List β) :
    xs.foldl (fun acc x => f x :: acc) b = xs.reverse.map f ++ b := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, List.reverse_cons, List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append]

private lemma foldl_cons_id {α : Type} (xs b : List α) :
    xs.foldl (fun acc x => x :: acc) b = xs.reverse ++ b := by
  simp

private lemma polyTimeGen_foldl {σ τ σΓ τΓ : Type}
    [Fintype σΓ] [Inhabited σΓ] [Fintype τΓ] [Inhabited τΓ]
    {es : σ → List σΓ} {et : τ → List τΓ} {f : σ × τ → σ}
    (hf : PolyTimeGen (encPair es et) es f)
    (B : Polynomial ℕ)
    (hB : ∀ (s0 : σ) (xs pfx : List τ), pfx <+: xs →
      (es (pfx.foldl (fun s x => f (s, x)) s0)).length ≤
        B.eval ((es s0).length + (encList et xs).length)) :
    PolyTimeGen (encPair es (encList et)) es
      (fun p => p.2.foldl (fun s x => f (s, x)) p.1) := by
  obtain ⟨M, hfinM⟩ := hf
  let InΓ := Option (σΓ ⊕ Option τΓ)
  let PairΓ := Option (σΓ ⊕ τΓ)
  let EΓ : Fin 7 → Type := fun
    | 0 => InΓ | 1 => σΓ | 2 => Option τΓ | 3 => σΓ
    | 4 => Option τΓ | 5 => PairΓ | 6 => σΓ
  let Eσ := Option (InΓ ⊕ PairΓ)
  let em : Fin 12 → TM2.Stmt (liftΓ M.tm EΓ) (LiftΛ M.tm (Fin 12)) (Liftσ M.tm Eσ) := fun
    | 0 => .pop (.inr 0) (fun s o => (s.1, o.map .inl))
        (.branch (fun s => match s.2 with | some (.inl (some (.inl _))) => true | _ => false)
          (.push (.inr 3)
            (fun s => match s.2 with | some (.inl (some (.inl x))) => x | _ => default)
            (.load (fun s => (s.1, none)) (.goto fun _ => .inr 0)))
          (.load (fun s => (s.1, none)) (.goto fun _ => .inr 1)))
    | 1 => .pop (.inr 3) (fun s o => (s.1, o.map (fun x => .inr (some (.inl x)))))
        (.branch (fun s => s.2.isSome)
          (.push (.inr 1)
            (fun s => match s.2 with | some (.inr (some (.inl x))) => x | _ => default)
            (.load (fun s => (s.1, none)) (.goto fun _ => .inr 1)))
          (.goto fun _ => .inr 2))
    | 2 => .pop (.inr 0) (fun s o => (s.1, o.map .inl))
        (.branch (fun s => s.2.isSome)
          (.push (.inr 4)
            (fun s => match s.2 with | some (.inl (some (.inr r))) => r | _ => none)
            (.load (fun s => (s.1, none)) (.goto fun _ => .inr 2)))
          (.goto fun _ => .inr 3))
    | 3 => .pop (.inr 4) (fun s o => (s.1, o.map (fun r => .inl (some (.inr r)))))
        (.branch (fun s => s.2.isSome)
          (.push (.inr 2)
            (fun s => match s.2 with | some (.inl (some (.inr r))) => r | _ => none)
            (.load (fun s => (s.1, none)) (.goto fun _ => .inr 3)))
          (.goto fun _ => .inr 4))
    | 4 => .peek (.inr 2) (fun s o => (s.1, o.map (fun r => .inl (some (.inr r)))))
        (.branch (fun s => s.2.isSome)
          (.load (fun s => (s.1, none)) (.goto fun _ => .inr 5))
          (.goto fun _ => .inr 10))
    | 5 => .pop (.inr 1) (fun s o => (s.1, o.map (fun x => .inr (some (.inl x)))))
        (.branch (fun s => s.2.isSome)
          (.push (.inr 5)
            (fun s => match s.2 with | some (.inr p) => p | _ => none)
            (.load (fun s => (s.1, none)) (.goto fun _ => .inr 5)))
          (.push (.inr 5) (fun _ => none) (.goto fun _ => .inr 6)))
    | 6 => .pop (.inr 2) (fun s o => (s.1, o.map (fun r => .inl (some (.inr r)))))
        (.branch (fun s => match s.2 with | some (.inl (some (.inr (some _)))) => true | _ => false)
          (.push (.inr 5)
            (fun s => match s.2 with
              | some (.inl (some (.inr (some t)))) => some (.inr t) | _ => none)
            (.load (fun s => (s.1, none)) (.goto fun _ => .inr 6)))
          (.load (fun s => (s.1, none)) (.goto fun _ => .inr 7)))
    | 7 => .pop (.inr 5) (fun s o => (s.1, o.map .inr))
        (.branch (fun s => s.2.isSome)
          (.push (.inl M.tm.k₀)
            (fun s => match s.2 with
              | some (.inr p) => M.inputAlphabet.symm p
              | _ => M.inputAlphabet.symm none)
            (.load (fun s => (s.1, none)) (.goto fun _ => .inr 7)))
          (.goto fun _ => .inl M.tm.main))
    | 8 => .pop (.inl M.tm.k₁)
        (fun s o => (s.1, o.map (fun x => .inr (some (.inl (M.outputAlphabet x))))))
        (.branch (fun s => s.2.isSome)
          (.push (.inr 3)
            (fun s => match s.2 with | some (.inr (some (.inl x))) => x | _ => default)
            (.load (fun s => (s.1, none)) (.goto fun _ => .inr 8)))
          (.goto fun _ => .inr 9))
    | 9 => .pop (.inr 3) (fun s o => (s.1, o.map (fun x => .inr (some (.inl x)))))
        (.branch (fun s => s.2.isSome)
          (.push (.inr 1)
            (fun s => match s.2 with | some (.inr (some (.inl x))) => x | _ => default)
            (.load (fun s => (s.1, none)) (.goto fun _ => .inr 9)))
          (.goto fun _ => .inr 4))
    | 10 => .pop (.inr 1) (fun s o => (s.1, o.map (fun x => .inr (some (.inl x)))))
        (.branch (fun s => s.2.isSome)
          (.push (.inr 3)
            (fun s => match s.2 with | some (.inr (some (.inl x))) => x | _ => default)
            (.load (fun s => (s.1, none)) (.goto fun _ => .inr 10)))
          (.goto fun _ => .inr 11))
    | 11 => .pop (.inr 3) (fun s o => (s.1, o.map (fun x => .inr (some (.inl x)))))
        (.branch (fun s => s.2.isSome)
          (.push (.inr 6)
            (fun s => match s.2 with | some (.inr (some (.inl x))) => x | _ => default)
            (.load (fun s => (s.1, none)) (.goto fun _ => .inr 11)))
          .halt)
  let big := liftOneFinTM2 M.tm EΓ 0 6 (0 : Fin 12) (8 : Fin 12) (none : Eσ) em
  let mkE (s0 : List InΓ) (s1 : List σΓ) (s2 : List (Option τΓ)) (s3 : List σΓ)
      (s4 : List (Option τΓ)) (s5 : List PairΓ) (s6 : List σΓ) : ∀ e : Fin 7, List (EΓ e)
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | 5 => s5 | 6 => s6
  let mkC (l : Option (LiftΛ M.tm (Fin 12))) (S1 : ∀ k, List (M.tm.Γ k))
      (s0 : List InΓ) (s1 : List σΓ) (s2 : List (Option τΓ)) (s3 : List σΓ)
      (s4 : List (Option τΓ)) (s5 : List PairΓ) (s6 : List σΓ) : big.Cfg :=
    ⟨l, (M.tm.initialState, none), liftMkStk M.tm S1 (mkE s0 s1 s2 s3 s4 s5 s6)⟩
  let emptyM : ∀ k, List (M.tm.Γ k) := fun _ => []
  have hinit_nil : (initList M.tm []).stk = emptyM := by
    funext k; simp only [initList, emptyM]; split_ifs with h
    · subst h; rfl
    · rfl
  have hhalt_nil : (haltList M.tm []).stk = emptyM := by
    funext k; simp only [haltList, emptyM]; split_ifs with h
    · subst h; rfl
    · rfl
  have hp0 : ∀ (xs : List σΓ) (rest : List InΓ), ∃ t ≤ xs.length + 1,
      (flip bind big.step)^[t]
        (some (mkC (some (.inr 0)) emptyM
          (xs.map (some ∘ .inl) ++ none :: rest) [] [] [] [] [] [])) =
      some (mkC (some (.inr 1)) emptyM rest [] [] xs.reverse [] [] []) := fun xs rest => by
    have h := while_list_loop (tm := big)
      (fun l b => mkC (some (.inr 0)) emptyM (l.map (some ∘ .inl) ++ none :: rest) [] [] b [] [] [])
      (fun x b => x :: b)
      (fun b => mkC (some (.inr 1)) emptyM rest [] [] b [] [] [])
      (fun x l b => by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, mkC, liftMkStk, mkE]
        simp only [List.map_cons, Function.comp_apply, List.cons_append, List.head?_cons,
          Option.map_some, cond_true, List.tail_cons]
        congr 2; rw [update_liftMkStk_inr]; dsimp only [liftMkStk, Function.update]
        rw [update_liftMkStk_inr]; congr 1; funext e; fin_cases e <;> simp [Function.update])
      (fun b => by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, mkC, liftMkStk, mkE]
        simp only [List.map_nil, List.nil_append, List.head?_cons, Option.map_some, cond_false,
          List.tail_cons]
        congr 2; rw [update_liftMkStk_inr]; congr 1
        funext e; fin_cases e <;> simp [Function.update])
      xs []
    simpa only [foldl_cons_id, List.append_nil] using h
  have hp1 : ∀ (rest : List InΓ) (b : List σΓ), ∃ t ≤ b.length + 1,
      (flip bind big.step)^[t] (some (mkC (some (.inr 1)) emptyM rest [] [] b [] [] [])) =
      some (mkC (some (.inr 2)) emptyM rest b.reverse [] [] [] [] []) := fun rest b => by
    have h := while_list_loop (tm := big)
      (fun l a => mkC (some (.inr 1)) emptyM rest a [] l [] [] [])
      (fun x a => x :: a)
      (fun a => mkC (some (.inr 2)) emptyM rest a [] [] [] [] [])
      (fun x l a => by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, mkC, liftMkStk, mkE]
        simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true, List.tail_cons]
        congr 2; rw [update_liftMkStk_inr]; dsimp only [liftMkStk, Function.update]
        rw [update_liftMkStk_inr]; congr 1; funext e; fin_cases e <;> simp [Function.update])
      (fun a => by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, mkC, liftMkStk, mkE]
        simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
        congr 2; rw [update_liftMkStk_inr]; congr 1
        funext e; fin_cases e <;> simp [Function.update])
      b []
    simpa only [foldl_cons_id, List.append_nil] using h
  have hp2 : ∀ (rs : List (Option τΓ)) (a : List σΓ), ∃ t ≤ rs.length + 1,
      (flip bind big.step)^[t]
        (some (mkC (some (.inr 2)) emptyM (rs.map (some ∘ .inr)) a [] [] [] [] [])) =
      some (mkC (some (.inr 3)) emptyM [] a [] [] rs.reverse [] []) := fun rs a => by
    have h := while_list_loop (tm := big)
      (fun l b => mkC (some (.inr 2)) emptyM (l.map (some ∘ .inr)) a [] [] b [] [])
      (fun r b => r :: b)
      (fun b => mkC (some (.inr 3)) emptyM [] a [] [] b [] [])
      (fun r l b => by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, mkC, liftMkStk, mkE]
        simp only [List.map_cons, Function.comp_apply, List.head?_cons, Option.map_some,
          Option.isSome_some, cond_true, List.tail_cons]
        congr 2; rw [update_liftMkStk_inr]; dsimp only [liftMkStk, Function.update]
        rw [update_liftMkStk_inr]; congr 1; funext e; fin_cases e <;> simp [Function.update])
      (fun b => by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, mkC, liftMkStk, mkE]
        simp only [List.map_nil, List.head?_nil, Option.map_none, Option.isSome_none, cond_false,
          List.tail_nil]
        congr 2; rw [update_liftMkStk_inr]; congr 1
        funext e; fin_cases e <;> simp [Function.update])
      rs []
    simpa only [foldl_cons_id, List.append_nil] using h
  have hp3 : ∀ (a : List σΓ) (b : List (Option τΓ)), ∃ t ≤ b.length + 1,
      (flip bind big.step)^[t] (some (mkC (some (.inr 3)) emptyM [] a [] [] b [] [])) =
      some (mkC (some (.inr 4)) emptyM [] a b.reverse [] [] [] []) := fun a b => by
    have h := while_list_loop (tm := big)
      (fun l r => mkC (some (.inr 3)) emptyM [] a r [] l [] [])
      (fun x r => x :: r)
      (fun r => mkC (some (.inr 4)) emptyM [] a r [] [] [] [])
      (fun x l r => by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, mkC, liftMkStk, mkE]
        simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true, List.tail_cons]
        congr 2; rw [update_liftMkStk_inr]; dsimp only [liftMkStk, Function.update]
        rw [update_liftMkStk_inr]; congr 1; funext e; fin_cases e <;> simp [Function.update])
      (fun r => by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, mkC, liftMkStk, mkE]
        simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
        congr 2; rw [update_liftMkStk_inr]; congr 1
        funext e; fin_cases e <;> simp [Function.update])
      b []
    simpa only [foldl_cons_id, List.append_nil] using h
  have hp5 : ∀ (a : List σΓ) (rem : List (Option τΓ)), ∃ t ≤ a.length + 1,
      (flip bind big.step)^[t] (some (mkC (some (.inr 5)) emptyM [] a rem [] [] [] [])) =
      some (mkC (some (.inr 6)) emptyM [] [] rem [] [] (none :: a.reverse.map (some ∘ .inl)) []) :=
      fun a rem => by
    have h := while_list_loop (tm := big)
      (fun l p => mkC (some (.inr 5)) emptyM [] l rem [] [] p [])
      (fun x p => some (.inl x) :: p)
      (fun p => mkC (some (.inr 6)) emptyM [] [] rem [] [] (none :: p) [])
      (fun x l p => by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, mkC, liftMkStk, mkE]
        simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true, List.tail_cons]
        congr 2; rw [update_liftMkStk_inr]; dsimp only [liftMkStk, Function.update]
        rw [update_liftMkStk_inr]; congr 1; funext e; fin_cases e <;> simp [Function.update])
      (fun p => by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, mkC, liftMkStk, mkE]
        simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
        congr 2; rw [update_liftMkStk_inr]; dsimp only [liftMkStk, Function.update]
        rw [update_liftMkStk_inr]; congr 1; funext e; fin_cases e <;> simp [Function.update])
      a []
    rw [foldl_cons_map (f := fun x : σΓ => (some (Sum.inl x) : PairΓ)), List.append_nil] at h
    exact h
  have hp6 : ∀ (ts : List τΓ) (rem : List (Option τΓ)) (p : List PairΓ),
      ∃ t ≤ ts.length + 1,
        (flip bind big.step)^[t]
          (some (mkC (some (.inr 6)) emptyM [] [] (ts.map some ++ none :: rem) [] [] p [])) =
        some (mkC (some (.inr 7)) emptyM [] [] rem [] [] (ts.reverse.map (some ∘ .inr) ++ p) []) :=
      fun ts rem p => by
    have h := while_list_loop (tm := big)
      (fun l q => mkC (some (.inr 6)) emptyM [] [] (l.map some ++ none :: rem) [] [] q [])
      (fun x q => some (.inr x) :: q)
      (fun q => mkC (some (.inr 7)) emptyM [] [] rem [] [] q [])
      (fun x l q => by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, mkC, liftMkStk, mkE]
        simp only [List.map_cons, List.cons_append, List.head?_cons, Option.map_some, cond_true,
          List.tail_cons]
        congr 2; rw [update_liftMkStk_inr]; dsimp only [liftMkStk, Function.update]
        rw [update_liftMkStk_inr]; congr 1; funext e; fin_cases e <;> simp [Function.update])
      (fun q => by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, mkC, liftMkStk, mkE]
        simp only [List.map_nil, List.nil_append, List.head?_cons, Option.map_some, cond_false,
          List.tail_cons]
        congr 2; rw [update_liftMkStk_inr]; congr 1
        funext e; fin_cases e <;> simp [Function.update])
      ts p
    rw [foldl_cons_map (f := fun x : τΓ => (some (Sum.inr x) : PairΓ))] at h
    exact h
  have hp7 : ∀ (ps : List PairΓ) (rem : List (Option τΓ)), ∃ t ≤ ps.length + 1,
      (flip bind big.step)^[t] (some (mkC (some (.inr 7)) emptyM [] [] rem [] [] ps [])) =
      some (mkC (some (.inl M.tm.main)) (initList M.tm (ps.reverse.map M.inputAlphabet.symm)).stk
        [] [] rem [] [] [] []) := fun ps rem => by
    have h := while_list_loop (tm := big)
      (fun l ms => mkC (some (.inr 7)) (initList M.tm ms).stk [] [] rem [] [] l [])
      (fun p ms => M.inputAlphabet.symm p :: ms)
      (fun ms => mkC (some (.inl M.tm.main)) (initList M.tm ms).stk [] [] rem [] [] [] [])
      (fun p l ms => by
        have hk0 : (initList M.tm ms).stk M.tm.k₀ = ms := by simp [initList]
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, mkC, liftMkStk, mkE]
        simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true, List.tail_cons]
        congr 2; rw [update_liftMkStk_inr]; dsimp only [liftMkStk]; rw [hk0]
        rw [update_liftMkStk_inl]; congr 1
        · funext k; by_cases hk : k = M.tm.k₀
          · subst hk; simp only [Function.update, initList, ↓reduceDIte]; rfl
          · simp only [Function.update, initList, dif_neg hk]
        · funext e; fin_cases e <;> simp [Function.update])
      (fun ms => by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, mkC, liftMkStk, mkE]
        simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
        congr 2; rw [update_liftMkStk_inr]; congr 1
        funext e; fin_cases e <;> simp [Function.update])
      ps []
    rw [hinit_nil, foldl_cons_map (f := fun p : PairΓ => M.inputAlphabet.symm p),
      List.append_nil] at h
    exact h
  have hp8 : ∀ (ms : List (M.tm.Γ M.tm.k₁)) (rem : List (Option τΓ)), ∃ t ≤ ms.length + 1,
      (flip bind big.step)^[t]
        (some (mkC (some (.inr 8)) (haltList M.tm ms).stk [] [] rem [] [] [] [])) =
      some (mkC (some (.inr 9)) emptyM [] [] rem (ms.reverse.map M.outputAlphabet) [] [] []) :=
      fun ms rem => by
    have h := while_list_loop (tm := big)
      (fun l b => mkC (some (.inr 8)) (haltList M.tm l).stk [] [] rem b [] [] [])
      (fun y b => M.outputAlphabet y :: b)
      (fun b => mkC (some (.inr 9)) emptyM [] [] rem b [] [] [])
      (fun y l b => by
        have hk1 : (haltList M.tm (y :: l)).stk M.tm.k₁ = y :: l := by simp [haltList]
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, mkC, liftMkStk, mkE]
        simp only [hk1, List.head?_cons, Option.map_some, Option.isSome_some, cond_true,
          List.tail_cons]
        congr 2; rw [update_liftMkStk_inl]; dsimp only [liftMkStk]; rw [update_liftMkStk_inr]
        congr 1
        · funext k; by_cases hk : k = M.tm.k₁
          · subst hk; simp only [Function.update, haltList, ↓reduceDIte]; rfl
          · simp only [Function.update, haltList, dif_neg hk]
        · funext e; fin_cases e <;> simp [Function.update])
      (fun b => by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, mkC, liftMkStk, mkE]
        simp only [hhalt_nil, emptyM, List.head?_nil, Option.map_none, Option.isSome_none,
          cond_false, List.tail_nil]
        congr 2; rw [update_liftMkStk_inl]; congr 1
        funext k; by_cases hk : k = M.tm.k₁
        · subst hk; simp only [Function.update, ↓reduceDIte]
        · simp only [Function.update, dif_neg hk])
      ms []
    simpa only [foldl_cons_map M.outputAlphabet, List.append_nil] using h
  have hp9 : ∀ (rem : List (Option τΓ)) (b : List σΓ), ∃ t ≤ b.length + 1,
      (flip bind big.step)^[t] (some (mkC (some (.inr 9)) emptyM [] [] rem b [] [] [])) =
      some (mkC (some (.inr 4)) emptyM [] b.reverse rem [] [] [] []) := fun rem b => by
    have h := while_list_loop (tm := big)
      (fun l a => mkC (some (.inr 9)) emptyM [] a rem l [] [] [])
      (fun x a => x :: a)
      (fun a => mkC (some (.inr 4)) emptyM [] a rem [] [] [] [])
      (fun x l a => by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, mkC, liftMkStk, mkE]
        simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true, List.tail_cons]
        congr 2; rw [update_liftMkStk_inr]; dsimp only [liftMkStk, Function.update]
        rw [update_liftMkStk_inr]; congr 1; funext e; fin_cases e <;> simp [Function.update])
      (fun a => by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, mkC, liftMkStk, mkE]
        simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
        congr 2; rw [update_liftMkStk_inr]; congr 1
        funext e; fin_cases e <;> simp [Function.update])
      b []
    simpa only [foldl_cons_id, List.append_nil] using h
  have hp10 : ∀ (a : List σΓ), ∃ t ≤ a.length + 1,
      (flip bind big.step)^[t] (some (mkC (some (.inr 10)) emptyM [] a [] [] [] [] [])) =
      some (mkC (some (.inr 11)) emptyM [] [] [] a.reverse [] [] []) := fun a => by
    have h := while_list_loop (tm := big)
      (fun l b => mkC (some (.inr 10)) emptyM [] l [] b [] [] [])
      (fun x b => x :: b)
      (fun b => mkC (some (.inr 11)) emptyM [] [] [] b [] [] [])
      (fun x l b => by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, mkC, liftMkStk, mkE]
        simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true, List.tail_cons]
        congr 2; rw [update_liftMkStk_inr]; dsimp only [liftMkStk, Function.update]
        rw [update_liftMkStk_inr]; congr 1; funext e; fin_cases e <;> simp [Function.update])
      (fun b => by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, mkC, liftMkStk, mkE]
        simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
        congr 2; rw [update_liftMkStk_inr]; congr 1
        funext e; fin_cases e <;> simp [Function.update])
      a []
    simpa only [foldl_cons_id, List.append_nil] using h
  have hp11 : ∀ (b : List σΓ), ∃ t ≤ b.length + 1,
      (flip bind big.step)^[t] (some (mkC (some (.inr 11)) emptyM [] [] [] b [] [] [])) =
      some (mkC none emptyM [] [] [] [] [] [] b.reverse) := fun b => by
    have h := while_list_loop (tm := big)
      (fun l out => mkC (some (.inr 11)) emptyM [] [] [] l [] [] out)
      (fun x out => x :: out)
      (fun out => mkC none emptyM [] [] [] [] [] [] out)
      (fun x l out => by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, mkC, liftMkStk, mkE]
        simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true, List.tail_cons]
        congr 2; rw [update_liftMkStk_inr]; dsimp only [liftMkStk, Function.update]
        rw [update_liftMkStk_inr]; congr 1; funext e; fin_cases e <;> simp [Function.update])
      (fun out => by
        dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, mkC, liftMkStk, mkE]
        simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
        congr 2; rw [update_liftMkStk_inr]; congr 1
        funext e; fin_cases e <;> simp [Function.update])
      b []
    simpa only [foldl_cons_id, List.append_nil] using h
  let StepPoly : Polynomial ℕ := C 4 * B + C 2 * X + M.time.comp (B + X) + C 7
  let Tpoly : Polynomial ℕ := C 2 * X + C 4 + X * StepPoly + C 2 * B + C 3
  refine mkPolyTimeGen_refl big
    (fun k => by
      cases k with
      | inl k1 => exact hfinM k1
      | inr e => fin_cases e <;> dsimp [big, liftOneFinTM2, liftΓ, EΓ] <;> infer_instance)
    rfl rfl Tpoly fun ⟨s0, xs⟩ => ?_
  let L := (encPair es (encList et) (s0, xs)).length
  have hinit : initList big (encPair es (encList et) (s0, xs)) =
      mkC (some (.inr 0)) emptyM
        ((es s0).map (some ∘ .inl) ++ none :: (encList et xs).map (some ∘ .inr))
        [] [] [] [] [] [] := by
    dsimp only [initList, big, liftOneFinTM2, mkC, encPair, emptyM]
    simp only [List.append_assoc, List.singleton_append]
    congr 1; funext k
    cases k with
    | inl k1 =>
      have hne : (Sum.inl k1 : LiftK M.tm (Fin 7)) ≠ Sum.inr 0 := Sum.inl_ne_inr
      simp only [liftMkStk, dif_neg hne]
    | inr e => fin_cases e <;> simp [liftMkStk, mkE]
  have hhalt : haltList big (es (xs.foldl (fun s x => f (s, x)) s0)) =
      mkC none emptyM [] [] [] [] [] [] (es (xs.foldl (fun s x => f (s, x)) s0)) := by
    dsimp only [haltList, big, liftOneFinTM2, mkC, emptyM]
    congr 1; funext k
    cases k with
    | inl k1 =>
      have hne : (Sum.inl k1 : LiftK M.tm (Fin 7)) ≠ Sum.inr 6 := Sum.inl_ne_inr
      simp only [liftMkStk, dif_neg hne]
    | inr e => fin_cases e <;> simp [liftMkStk, mkE]
  dsimp only
  rw [hinit, hhalt]
  have hloop : ∀ (rem : List τ) (s : σ),
      (∀ pfx : List τ, pfx <+: rem →
        (es (pfx.foldl (fun a x => f (a, x)) s)).length ≤ B.eval L) →
      (encList et rem).length ≤ L →
      ∃ t ≤ rem.length * StepPoly.eval L + 1,
        (flip bind big.step)^[t]
          (some (mkC (some (.inr 4)) emptyM [] (es s) (encList et rem) [] [] [] [])) =
        some (mkC (some (.inr 10)) emptyM []
          (es (rem.foldl (fun a x => f (a, x)) s)) [] [] [] [] []) := by
    intro rem
    induction rem with
    | nil =>
      intro s _ _
      refine ⟨1, by simp, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, big, liftOneFinTM2, em,
        TM2.stepAux, mkC, liftMkStk, mkE, encList_nil]
      simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.foldl_nil]
      rfl
    | cons x rem' ih =>
      intro s hBs hremL
      have hlen_s : (es s).length ≤ B.eval L := by
        simpa using hBs [] (List.nil_prefix)
      have hlen_fs : (es (f (s, x))).length ≤ B.eval L := by
        simpa using hBs [x] ⟨rem', rfl⟩
      have hlen_x : (et x).length + 1 ≤ L :=
        (mem_length_le_encList et List.mem_cons_self).trans hremL
      have hrem'_le : (encList et rem').length ≤ L := by
        have hcons := encList_cons et x rem'
        have := congrArg List.length hcons
        simp only [List.length_append, List.length_map, List.length_singleton] at this
        omega
      have hpeek : big.step
          (mkC (some (.inr 4)) emptyM [] (es s) (encList et (x :: rem')) [] [] [] []) =
          some (mkC (some (.inr 5)) emptyM [] (es s) (encList et (x :: rem')) [] [] [] []) := by
        have hne : encList et (x :: rem') ≠ [] := by
          rw [encList_cons]; intro h
          have := congrArg List.length h; simp at this
        cases hcons : encList et (x :: rem') with
        | nil => exact absurd hcons hne
        | cons r rs =>
          dsimp only [FinTM2.step, TM2.step, big, liftOneFinTM2, em, TM2.stepAux, mkC, liftMkStk,
            mkE]
          simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true]
          rfl
      have h5 := hp5 (es s) (encList et (x :: rem'))
      have h6 := hp6 (et x) (encList et rem') (none :: (es s).reverse.map (some ∘ .inl))
      have henc_rev :
          ((et x).reverse.map (some ∘ .inr) ++ none :: (es s).reverse.map (some ∘ .inl)) =
          (encPair es et (s, x)).reverse := by
        simp only [encPair, List.reverse_append, List.reverse_cons,
          List.map_reverse, List.append_assoc, List.singleton_append]
      have hcons' : encList et (x :: rem') = (et x).map some ++ none :: encList et rem' := by
        simp [encList_cons]
      rw [← hcons'] at h6
      rw [henc_rev] at h6
      have h7 := hp7 (encPair es et (s, x)).reverse (encList et rem')
      simp only [List.reverse_reverse] at h7
      have hM := M.outputsFun (s, x)
      have hsim : ∃ t ≤ M.time.eval (encPair es et (s, x)).length,
          (flip bind big.step)^[t]
            (some (mkC (some (.inl M.tm.main))
              (initList M.tm ((encPair es et (s, x)).map M.inputAlphabet.symm)).stk
              [] [] (encList et rem') [] [] [] [])) =
          some (mkC (some (.inr 8))
            (haltList M.tm ((es (f (s, x))).map M.outputAlphabet.symm)).stk
            [] [] (encList et rem') [] [] [] []) :=
        ⟨hM.steps, hM.steps_le_m,
          sim_liftOneFinTM2 M.tm (none : Eσ) (mkE [] [] (encList et rem') [] [] [] []) hM.steps
            hM.evals_in_steps⟩
      have h8 := hp8 ((es (f (s, x))).map M.outputAlphabet.symm) (encList et rem')
      have hmap_cancel :
          ((es (f (s, x))).map M.outputAlphabet.symm).reverse.map M.outputAlphabet =
          (es (f (s, x))).reverse := by
        rw [List.map_reverse, List.map_map]; simp [Function.comp_def]
      rw [hmap_cancel] at h8
      have h9 := hp9 (encList et rem') (es (f (s, x))).reverse
      simp only [List.reverse_reverse] at h9
      have hih := ih (f (s, x))
        (fun pfx hpfx => by
          have : x :: pfx <+: x :: rem' := List.cons_prefix_cons.mpr ⟨rfl, hpfx⟩
          simpa only [List.foldl_cons] using hBs (x :: pfx) this)
        hrem'_le
      have hiter := rIn_trans (rIn_single hpeek)
        (rIn_trans h5 (rIn_trans h6 (rIn_trans h7 (rIn_trans hsim (rIn_trans h8 h9)))))
      have hM_le : M.time.eval (encPair es et (s, x)).length ≤ M.time.eval (B.eval L + L) := by
        apply eval_mono
        rw [encPair_length]; omega
      have hstep_le :
          1 + ((es s).length + 1 + ((et x).length + 1 + ((encPair es et (s, x)).reverse.length + 1 +
            (M.time.eval (encPair es et (s, x)).length +
              (((es (f (s, x))).map M.outputAlphabet.symm).length + 1 +
                ((es (f (s, x))).reverse.length + 1)))))) ≤ StepPoly.eval L := by
        simp only [StepPoly, eval_add, eval_mul, eval_C, eval_X, eval_comp,
          List.length_reverse, List.length_map, encPair_length] at hM_le ⊢
        linarith
      have hcomb := rIn_trans (rIn_le hstep_le hiter) hih
      refine rIn_le ?_ (by simpa only [List.foldl_cons] using hcomb)
      simp only [List.length_cons, Nat.succ_mul]
      omega
  have h0 := hp0 (es s0) ((encList et xs).map (some ∘ .inr))
  have h1 := hp1 ((encList et xs).map (some ∘ .inr)) (es s0).reverse
  simp only [List.reverse_reverse] at h1
  have h2 := hp2 (encList et xs) (es s0)
  have h3 := hp3 (es s0) (encList et xs).reverse
  simp only [List.reverse_reverse] at h3
  have hsum_le : (es s0).length + (encList et xs).length ≤ L := by
    dsimp only [L]; rw [encPair_length]; omega
  have hB_L : ∀ pfx : List τ, pfx <+: xs →
      (es (pfx.foldl (fun a x => f (a, x)) s0)).length ≤ B.eval L :=
    fun pfx hpfx => (hB s0 xs pfx hpfx).trans (eval_mono B hsum_le)
  have hl := hloop xs s0 hB_L (by dsimp only [L]; rw [encPair_length]; omega)
  have h10 := hp10 (es (xs.foldl (fun s x => f (s, x)) s0))
  have h11 := hp11 (es (xs.foldl (fun s x => f (s, x)) s0)).reverse
  simp only [List.reverse_reverse] at h11
  have hfin_len : (es (xs.foldl (fun s x => f (s, x)) s0)).length ≤ B.eval L :=
    hB_L xs List.prefix_rfl
  have hxs_len : xs.length ≤ L :=
    (length_le_encList et xs).trans (by dsimp only [L]; rw [encPair_length]; omega)
  have hmul_le : xs.length * StepPoly.eval L ≤ L * StepPoly.eval L :=
    Nat.mul_le_mul_right _ hxs_len
  refine rIn_le ?_ (rIn_trans (rIn_trans (rIn_trans (rIn_trans h0 h1) h2) h3)
    (rIn_trans hl (rIn_trans h10 h11)))
  simp only [Tpoly, eval_add, eval_mul, eval_C, eval_X, List.length_reverse]
  dsimp only [L] at hsum_le hmul_le hfin_len ⊢
  rw [encPair_length] at hsum_le hmul_le hfin_len ⊢
  linarith


/-! ### 1. Universal 1-input FST (`polyTimeGen_fst2`) -/

/-- Convert a pair of optional outputs `(o1, o2)` into a list of length ≤ 2. -/
private def opt2ToList {βΓ : Type} : Option βΓ × Option βΓ → List βΓ
  | (none, none) => []
  | (some a, none) => [a]
  | (none, some b) => [b]
  | (some a, some b) => [a, b]

/-- Push `o1` then `o2` onto a reversed buffer `buf`. -/
private def pushOpt2Rev {βΓ : Type} (p : Option βΓ × Option βΓ) (buf : List βΓ) : List βΓ :=
  (opt2ToList p).reverse ++ buf

private lemma pushOpt2Rev_eq {βΓ : Type} (o1 o2 : Option βΓ) (buf : List βΓ) :
    pushOpt2Rev (o1, o2) buf =
      (match o2 with | some b => [b] | none => []) ++
      (match o1 with | some a => [a] | none => []) ++ buf := by
  cases o1 <;> cases o2 <;> rfl

/-- Run a 2-output FST on `xs`. -/
private def runFST2 {Q αΓ βΓ : Type} (q : Q) (step : Q → αΓ → Q × Option βΓ × Option βΓ)
    (fin : Q → Option βΓ × Option βΓ) : List αΓ → List βΓ
  | [] => opt2ToList (fin q)
  | x :: xs =>
      let r := step q x
      opt2ToList r.2 ++ runFST2 r.1 step fin xs

private lemma runFST2_length_le {Q αΓ βΓ : Type} (q : Q)
    (step : Q → αΓ → Q × Option βΓ × Option βΓ)
    (fin : Q → Option βΓ × Option βΓ) (xs : List αΓ) :
    (runFST2 q step fin xs).length ≤ 2 * xs.length + 2 := by
  induction xs generalizing q with
  | nil =>
    simp only [runFST2, List.length_nil, mul_zero, zero_add]
    rcases fin q with ⟨o1, o2⟩; cases o1 <;> cases o2 <;> simp [opt2ToList]
  | cons x xs ih =>
    simp only [runFST2, List.length_append, List.length_cons]
    have h1 : (opt2ToList (step q x).2).length ≤ 2 := by
      rcases (step q x).2 with ⟨o1, o2⟩; cases o1 <;> cases o2 <;> simp [opt2ToList]
    have h2 := ih (step q x).1
    omega

/-- Push up to 2 optional symbols extracted from state `s` onto stack `k`. -/
private def pushOpt2Stmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    (k : K) [Inhabited (Γ k)] (get : σ → Option (Γ k) × Option (Γ k)) (next : TM2.Stmt Γ Λ σ) :
    TM2.Stmt Γ Λ σ :=
  .branch (fun s => (get s).1.isSome)
    (.push k (fun s => (get s).1.getD default)
      (.branch (fun s => (get s).2.isSome)
        (.push k (fun s => (get s).2.getD default) next)
        next))
    (.branch (fun s => (get s).2.isSome)
      (.push k (fun s => (get s).2.getD default) next)
      next)

private lemma stepAux_pushOpt2Stmt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) [Inhabited (Γ k)] (get : σ → Option (Γ k) × Option (Γ k))
    (next : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (pushOpt2Stmt k get next) v S =
      TM2.stepAux next v (Function.update S k (pushOpt2Rev (get v) (S k))) := by
  dsimp only [pushOpt2Stmt]
  rcases h : get v with ⟨o1, o2⟩
  cases o1 <;> cases o2 <;>
    simp [TM2.stepAux, h, pushOpt2Rev, opt2ToList, Function.update_idem, Function.update_eq_self]

/-- Universal linear-time FST combinator: any function computed by a finite-state transducer
emitting ≤ 2 output symbols per input symbol (and ≤ 2 at EOF) is in `PolyTimeGen`. -/
private lemma polyTimeGen_fst2 {α β αΓ βΓ Q : Type}
    [Fintype αΓ] [Inhabited αΓ] [Fintype βΓ] [Inhabited βΓ] [Fintype Q]
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (q0 : Q) (step : Q → αΓ → Q × Option βΓ × Option βΓ)
    (fin : Q → Option βΓ × Option βΓ)
    (hspec : ∀ a : α, eb (f a) = runFST2 q0 step fin (ea a)) :
    PolyTimeGen ea eb f := by
  let Γ3 : Fin 3 → Type := fun | 0 => αΓ | 1 => βΓ | 2 => βΓ
  let σT := Q × Option (αΓ ⊕ βΓ)
  let tm : FinTM2 := {
    K := Fin 3, kDecidableEq := inferInstance, kFin := inferInstance
    k₀ := 0, k₁ := 2, Γ := Γ3
    Λ := Bool, main := false, ΛFin := inferInstance
    σ := σT, initialState := (q0, none), σFin := inferInstance
    Γk₀Fin := inferInstance
    m := fun
      | false => .pop 0 (fun s o => (s.1, o.map .inl))
          (.branch (fun s => s.2.isSome)
            (pushOpt2Stmt 1
              (fun s => match s.2 with
                | some (.inl x) => (step s.1 x).2
                | _ => (none, none))
              (.load (fun s => match s.2 with
                | some (.inl x) => ((step s.1 x).1, none)
                | _ => (s.1, none))
                (.goto fun _ => false)))
            (pushOpt2Stmt 1 (fun s => fin s.1)
              (.load (fun _ => (q0, none)) (.goto fun _ => true))))
      | true => .pop 1 (fun s o => (s.1, o.map .inr))
          (.branch (fun s => s.2.isSome)
            (.push 2 (fun s => match s.2 with | some (.inr y) => y | _ => default)
              (.load (fun s => (s.1, none)) (.goto fun _ => true)))
            .halt)
  }
  let mkS (s0 : List αΓ) (s1 s2 : List βΓ) : ∀ k : Fin 3, List (Γ3 k)
    | 0 => s0 | 1 => s1 | 2 => s2
  have hp0 : ∀ (xs : List αΓ) (q : Q) (buf : List βΓ), ∃ t ≤ xs.length + 1,
      (flip bind tm.step)^[t] (some ⟨some false, (q, none), mkS xs buf []⟩) =
      some ⟨some true, (q0, none), mkS [] ((runFST2 q step fin xs).reverse ++ buf) []⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro q buf
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
      simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil,
        runFST2]
      rw [stepAux_pushOpt2Stmt]
      dsimp only [TM2.stepAux, pushOpt2Rev]
      congr 2; funext k; fin_cases k <;> simp [Function.update]
    | cons x xs ih =>
      intro q buf
      have hs : tm.step ⟨some false, (q, none), mkS (x :: xs) buf []⟩ =
          some ⟨some false, ((step q x).1, none),
            mkS xs (pushOpt2Rev (step q x).2 buf) []⟩ := by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true, List.tail_cons]
        rw [stepAux_pushOpt2Stmt]
        dsimp only [TM2.stepAux]
        congr 2; funext k; fin_cases k <;> simp [Function.update]
      have hcomb := rIn_le (m₂ := (x :: xs).length + 1) (by simp; omega)
        (rIn_trans (rIn_single hs) (ih (step q x).1 (pushOpt2Rev (step q x).2 buf)))
      simpa only [runFST2, List.reverse_append, pushOpt2Rev, List.append_assoc] using hcomb
  have hp1 : ∀ (buf : List βΓ), ∃ t ≤ buf.length + 1,
      (flip bind tm.step)^[t] (some ⟨some true, (q0, none), mkS [] buf []⟩) =
      some ⟨none, (q0, none), mkS [] [] buf.reverse⟩ := fun buf => by
    have h := while_list_loop (tm := tm)
      (fun l out => ⟨some true, (q0, none), mkS [] l out⟩)
      (fun y out => y :: out)
      (fun out => ⟨none, (q0, none), mkS [] [] out⟩)
      (fun y l out => by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true, List.tail_cons]
        congr 2; funext k; fin_cases k <;> simp [Function.update])
      (fun out => by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
        congr 2; funext k; fin_cases k <;> simp [Function.update])
      buf []
    simpa only [foldl_cons_id, List.append_nil] using h
  refine mkPolyTimeGen_refl tm (fun k => by fin_cases k <;> dsimp [tm, Γ3] <;> infer_instance)
    rfl rfl (C 3 * X + C 4) fun a => ?_
  have hinit : initList tm (ea a) = (⟨some false, (q0, none), mkS (ea a) [] []⟩ : tm.Cfg) := by
    dsimp only [initList, tm]; congr 1; funext k; fin_cases k <;> simp [mkS]
  have hhalt : haltList tm (eb (f a)) = (⟨none, (q0, none), mkS [] [] (eb (f a))⟩ : tm.Cfg) := by
    dsimp only [haltList, tm]; congr 1; funext k; fin_cases k <;> simp [mkS]
  rw [hinit, hhalt, hspec a]
  have h0 := hp0 (ea a) q0 []
  simp only [List.append_nil] at h0
  have h1 := hp1 (runFST2 q0 step fin (ea a)).reverse
  simp only [List.reverse_reverse] at h1
  refine rIn_le ?_ (rIn_trans h0 h1)
  have hlen := runFST2_length_le q0 step fin (ea a)
  simp only [List.length_reverse, eval_add, eval_mul, eval_C, eval_X]
  omega

/-! ### 2. Universal 2-bitstream Transducer (`polyTimeGen_twoBit`) -/

private def runTwoBit {Q βΓ : Type} (q : Q)
    (step : Q → Option Bool → Option Bool → Q × Option βΓ)
    (fin : Q → Option βΓ × Option βΓ) : List Bool → List Bool → List βΓ
  | [], [] => opt2ToList (fin q)
  | [], y :: ys =>
      let r := step q none (some y)
      (match r.2 with | some z => [z] | none => []) ++ runTwoBit r.1 step fin [] ys
  | x :: xs, [] =>
      let r := step q (some x) none
      (match r.2 with | some z => [z] | none => []) ++ runTwoBit r.1 step fin xs []
  | x :: xs, y :: ys =>
      let r := step q (some x) (some y)
      (match r.2 with | some z => [z] | none => []) ++ runTwoBit r.1 step fin xs ys

private lemma runTwoBit_length_le {Q βΓ : Type} (q : Q)
    (step : Q → Option Bool → Option Bool → Q × Option βΓ)
    (fin : Q → Option βΓ × Option βΓ) (xs ys : List Bool) :
    (runTwoBit q step fin xs ys).length ≤ xs.length + ys.length + 2 := by
  induction xs generalizing q ys with
  | nil =>
    induction ys generalizing q with
    | nil =>
      simp only [runTwoBit, List.length_nil, add_zero]
      rcases fin q with ⟨o1, o2⟩; cases o1 <;> cases o2 <;> simp [opt2ToList]
    | cons y ys ihy =>
      simp only [runTwoBit, List.length_append, List.length_cons]
      have h1 : (match (step q none (some y)).2 with | some z => [z] | none => []).length ≤ 1 := by
        cases (step q none (some y)).2 <;> simp
      have h2 := ihy (step q none (some y)).1
      omega
  | cons x xs ihx =>
    cases ys with
    | nil =>
      simp only [runTwoBit, List.length_append, List.length_cons]
      have h1 : (match (step q (some x) none).2 with | some z => [z] | none => []).length ≤ 1 := by
        cases (step q (some x) none).2 <;> simp
      have h2 := ihx (step q (some x) none).1 []
      omega
    | cons y ys =>
      simp only [runTwoBit, List.length_append, List.length_cons]
      have h1 :
          (match (step q (some x) (some y)).2 with | some z => [z] | none => []).length ≤ 1 := by
        cases (step q (some x) (some y)).2 <;> simp
      have h2 := ihx (step q (some x) (some y)).1 ys
      omega

/-- Universal linear-time 2-bitstream transducer: computes any synchronized LSB-first scan of two
`List Bool`s (covering `natCmp`, `natAdd`, and `natSubRaw`). -/
private lemma polyTimeGen_twoBit {α β γ βΓ Q : Type}
    [Fintype βΓ] [Inhabited βΓ] [Fintype Q]
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List βΓ} {f : α × β → γ}
    (q0 : Q) (step : Q → Option Bool → Option Bool → Q × Option βΓ)
    (fin : Q → Option βΓ × Option βΓ)
    (hspec : ∀ a b, ec (f (a, b)) = runTwoBit q0 step fin (ea a) (eb b)) :
    PolyTimeGen (encPair ea eb) ec f := by
  let InΓ := Option (Bool ⊕ Bool)
  -- Stacks: 0=in, 1=revA, 2=revB, 3=A, 4=B, 5=buf, 6=out
  let Γ7 : Fin 7 → Type := fun
    | 0 => InΓ | 1 => Bool | 2 => Bool | 3 => Bool | 4 => Bool | 5 => βΓ | 6 => βΓ
  let σT := Q × Option Bool × Option Bool × Option (InΓ ⊕ βΓ)
  let tm : FinTM2 := {
    K := Fin 7, kDecidableEq := inferInstance, kFin := inferInstance
    k₀ := 0, k₁ := 6, Γ := Γ7
    Λ := Fin 6, main := 0, ΛFin := inferInstance
    σ := σT, initialState := (q0, none, none, none), σFin := inferInstance
    Γk₀Fin := inferInstance
    m := fun
      | 0 => .pop 0 (fun s o => (s.1, none, none, o.map .inl))
          (.branch (fun s => match s.2.2.2 with | some (.inl (some (.inl _))) => true | _ => false)
            (.push 1 (fun s => match s.2.2.2 with | some (.inl (some (.inl b))) => b | _ => false)
              (.load (fun s => (s.1, none, none, none)) (.goto fun _ => 0)))
            (.load (fun s => (s.1, none, none, none)) (.goto fun _ => 1)))
      | 1 => .pop 0 (fun s o => (s.1, none, none, o.map .inl))
          (.branch (fun s => s.2.2.2.isSome)
            (.push 2 (fun s => match s.2.2.2 with | some (.inl (some (.inr b))) => b | _ => false)
              (.load (fun s => (s.1, none, none, none)) (.goto fun _ => 1)))
            (.goto fun _ => 2))
      | 2 => .pop 1 (fun s o => (s.1, o, none, none))
          (.branch (fun s => s.2.1.isSome)
            (.push 3 (fun s => s.2.1.getD false)
              (.load (fun s => (s.1, none, none, none)) (.goto fun _ => 2)))
            (.goto fun _ => 3))
      | 3 => .pop 2 (fun s o => (s.1, none, o, none))
          (.branch (fun s => s.2.2.1.isSome)
            (.push 4 (fun s => s.2.2.1.getD false)
              (.load (fun s => (s.1, none, none, none)) (.goto fun _ => 3)))
            (.goto fun _ => 4))
      | 4 => .pop 3 (fun s ox => (s.1, ox, none, none))
          (.pop 4 (fun s oy => (s.1, s.2.1, oy, none))
            (.branch (fun s => s.2.1.isSome || s.2.2.1.isSome)
              (.branch (fun s => (step s.1 s.2.1 s.2.2.1).2.isSome)
                (.push 5 (fun s => (step s.1 s.2.1 s.2.2.1).2.getD default)
                  (.load (fun s => ((step s.1 s.2.1 s.2.2.1).1, none, none, none))
                    (.goto fun _ => 4)))
                (.load (fun s => ((step s.1 s.2.1 s.2.2.1).1, none, none, none))
                  (.goto fun _ => 4)))
              (pushOpt2Stmt 5 (fun s => fin s.1)
                (.load (fun _ => (q0, none, none, none)) (.goto fun _ => 5)))))
      | 5 => .pop 5 (fun s o => (s.1, none, none, o.map .inr))
          (.branch (fun s => s.2.2.2.isSome)
            (.push 6 (fun s => match s.2.2.2 with | some (.inr y) => y | _ => default)
              (.load (fun s => (s.1, none, none, none)) (.goto fun _ => 5)))
            .halt)
  }
  let mkS (s0 : List InΓ) (s1 s2 s3 s4 : List Bool) (s5 s6 : List βΓ) :
      ∀ k : Fin 7, List (Γ7 k)
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | 5 => s5 | 6 => s6
  have hp0 : ∀ (xs : List Bool) (rest : List InΓ), ∃ t ≤ xs.length + 1,
      (flip bind tm.step)^[t]
        (some ⟨some 0, (q0, none, none, none),
          mkS (xs.map (some ∘ .inl) ++ none :: rest) [] [] [] [] [] []⟩) =
      some ⟨some 1, (q0, none, none, none), mkS rest xs.reverse [] [] [] [] []⟩ := fun xs rest => by
    have h := while_list_loop (tm := tm)
      (fun l b => ⟨some 0, (q0, none, none, none),
        mkS (l.map (some ∘ .inl) ++ none :: rest) b [] [] [] [] []⟩)
      (fun x b => x :: b)
      (fun b => ⟨some 1, (q0, none, none, none), mkS rest b [] [] [] [] []⟩)
      (fun x l b => by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.map_cons, Function.comp_apply, List.cons_append, List.head?_cons,
          Option.map_some, cond_true, List.tail_cons]
        congr 2; funext k; fin_cases k <;> simp [Function.update])
      (fun b => by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.map_nil, List.nil_append, List.head?_cons, Option.map_some, cond_false,
          List.tail_cons]
        congr 2; funext k; fin_cases k <;> simp [Function.update])
      xs []
    simpa only [foldl_cons_id, List.append_nil] using h
  have hp1 : ∀ (ys rA : List Bool), ∃ t ≤ ys.length + 1,
      (flip bind tm.step)^[t]
        (some ⟨some 1, (q0, none, none, none),
          mkS (ys.map (some ∘ .inr)) rA [] [] [] [] []⟩) =
      some ⟨some 2, (q0, none, none, none), mkS [] rA ys.reverse [] [] [] []⟩ := fun ys rA => by
    have h := while_list_loop (tm := tm)
      (fun l b => ⟨some 1, (q0, none, none, none), mkS (l.map (some ∘ .inr)) rA b [] [] [] []⟩)
      (fun y b => y :: b)
      (fun b => ⟨some 2, (q0, none, none, none), mkS [] rA b [] [] [] []⟩)
      (fun y l b => by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.map_cons, Function.comp_apply, List.head?_cons, Option.map_some,
          Option.isSome_some, cond_true, List.tail_cons]
        congr 2; funext k; fin_cases k <;> simp [Function.update])
      (fun b => by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.map_nil, List.head?_nil, Option.map_none, Option.isSome_none, cond_false,
          List.tail_nil]
        congr 2; funext k; fin_cases k <;> simp [Function.update])
      ys []
    simpa only [foldl_cons_id, List.append_nil] using h
  have hp2 : ∀ (rA rB : List Bool), ∃ t ≤ rA.length + 1,
      (flip bind tm.step)^[t] (some ⟨some 2, (q0, none, none, none), mkS [] rA rB [] [] [] []⟩) =
      some ⟨some 3, (q0, none, none, none), mkS [] [] rB rA.reverse [] [] []⟩ := fun rA rB => by
    have h := while_list_loop (tm := tm)
      (fun l a => ⟨some 2, (q0, none, none, none), mkS [] l rB a [] [] []⟩)
      (fun x a => x :: a)
      (fun a => ⟨some 3, (q0, none, none, none), mkS [] [] rB a [] [] []⟩)
      (fun x l a => by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
          List.tail_cons]
        congr 2; funext k; fin_cases k <;> simp [Function.update])
      (fun a => by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
        congr 2; funext k; fin_cases k <;> simp [Function.update])
      rA []
    simpa only [foldl_cons_id, List.append_nil] using h
  have hp3 : ∀ (rB A : List Bool), ∃ t ≤ rB.length + 1,
      (flip bind tm.step)^[t] (some ⟨some 3, (q0, none, none, none), mkS [] [] rB A [] [] []⟩) =
      some ⟨some 4, (q0, none, none, none), mkS [] [] [] A rB.reverse [] []⟩ := fun rB A => by
    have h := while_list_loop (tm := tm)
      (fun l b => ⟨some 3, (q0, none, none, none), mkS [] [] l A b [] []⟩)
      (fun y b => y :: b)
      (fun b => ⟨some 4, (q0, none, none, none), mkS [] [] [] A b [] []⟩)
      (fun y l b => by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
          List.tail_cons]
        congr 2; funext k; fin_cases k <;> simp [Function.update])
      (fun b => by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
        congr 2; funext k; fin_cases k <;> simp [Function.update])
      rB []
    simpa only [foldl_cons_id, List.append_nil] using h
  have hp4 : ∀ (xs ys : List Bool) (q : Q) (buf : List βΓ), ∃ t ≤ xs.length + ys.length + 1,
      (flip bind tm.step)^[t]
        (some ⟨some 4, (q, none, none, none), mkS [] [] [] xs ys buf []⟩) =
      some ⟨some 5, (q0, none, none, none),
        mkS [] [] [] [] [] ((runTwoBit q step fin xs ys).reverse ++ buf) []⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro ys
      induction ys with
      | nil =>
        intro q buf
        refine ⟨1, le_rfl, ?_⟩
        rw [Function.iterate_one]
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.head?_nil, Option.isSome_none, Bool.or_self, cond_false, List.tail_nil,
          Function.update_of_ne (by decide : (4 : Fin 7) ≠ 3), runTwoBit]
        rw [stepAux_pushOpt2Stmt]
        dsimp only [TM2.stepAux, pushOpt2Rev]
        congr 2; funext k; fin_cases k <;> simp [Function.update]
      | cons y ys ihy =>
        intro q buf
        let r := step q none (some y)
        let buf' := (match r.2 with | some z => [z] | none => []) ++ buf
        have hs : tm.step ⟨some 4, (q, none, none, none), mkS [] [] [] [] (y :: ys) buf []⟩ =
            some ⟨some 4, (r.1, none, none, none), mkS [] [] [] [] ys buf' []⟩ := by
          dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
          simp only [List.head?_nil, List.head?_cons, Option.isSome_none, Option.isSome_some,
            Bool.false_or, cond_true, List.tail_nil, List.tail_cons,
            Function.update_of_ne (by decide : (4 : Fin 7) ≠ 3)]
          cases ho : r.2 with
          | none =>
            dsimp only [r, buf'] at ho ⊢
            simp only [ho, Option.isSome_none, cond_false, List.nil_append]
            congr 2; funext k; fin_cases k <;> simp [Function.update]
          | some z =>
            dsimp only [r, buf'] at ho ⊢
            simp only [ho, Option.isSome_some, cond_true, Option.getD_some, List.singleton_append]
            congr 2; funext k; fin_cases k <;> simp [Function.update]
        have hcomb := rIn_le (m₂ := ([] : List Bool).length + (y :: ys).length + 1)
          (by simp; omega) (rIn_trans (rIn_single hs) (ihy r.1 buf'))
        have heq : (runTwoBit r.1 step fin [] ys).reverse ++ buf' =
            (runTwoBit q step fin [] (y :: ys)).reverse ++ buf := by
          rw [runTwoBit]
          dsimp only [r, buf']
          cases (step q none (some y)).2 <;> simp
        rwa [heq] at hcomb
    | cons x xs ihx =>
      intro ys q buf
      cases ys with
      | nil =>
        let r := step q (some x) none
        let buf' := (match r.2 with | some z => [z] | none => []) ++ buf
        have hs : tm.step ⟨some 4, (q, none, none, none), mkS [] [] [] (x :: xs) [] buf []⟩ =
            some ⟨some 4, (r.1, none, none, none), mkS [] [] [] xs [] buf' []⟩ := by
          dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
          simp only [List.head?_nil, List.head?_cons, Option.isSome_none, Option.isSome_some,
            Bool.true_or, cond_true, List.tail_nil, List.tail_cons,
            Function.update_of_ne (by decide : (4 : Fin 7) ≠ 3)]
          cases ho : r.2 with
          | none =>
            dsimp only [r, buf'] at ho ⊢
            simp only [ho, Option.isSome_none, cond_false, List.nil_append]
            congr 2; funext k; fin_cases k <;> simp [Function.update]
          | some z =>
            dsimp only [r, buf'] at ho ⊢
            simp only [ho, Option.isSome_some, cond_true, Option.getD_some, List.singleton_append]
            congr 2; funext k; fin_cases k <;> simp [Function.update]
        have hcomb := rIn_le (m₂ := (x :: xs).length + ([] : List Bool).length + 1)
          (by simp; omega) (rIn_trans (rIn_single hs) (ihx [] r.1 buf'))
        have heq : (runTwoBit r.1 step fin xs []).reverse ++ buf' =
            (runTwoBit q step fin (x :: xs) []).reverse ++ buf := by
          rw [runTwoBit]
          dsimp only [r, buf']
          cases (step q (some x) none).2 <;> simp
        rwa [heq] at hcomb
      | cons y ys =>
        let r := step q (some x) (some y)
        let buf' := (match r.2 with | some z => [z] | none => []) ++ buf
        have hs : tm.step ⟨some 4, (q, none, none, none),
            mkS [] [] [] (x :: xs) (y :: ys) buf []⟩ =
            some ⟨some 4, (r.1, none, none, none), mkS [] [] [] xs ys buf' []⟩ := by
          dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
          simp only [List.head?_cons, Option.isSome_some, Bool.or_self, cond_true, List.tail_cons,
            Function.update_of_ne (by decide : (4 : Fin 7) ≠ 3)]
          cases ho : r.2 with
          | none =>
            dsimp only [r, buf'] at ho ⊢
            simp only [ho, Option.isSome_none, cond_false, List.nil_append]
            congr 2; funext k; fin_cases k <;> simp [Function.update]
          | some z =>
            dsimp only [r, buf'] at ho ⊢
            simp only [ho, Option.isSome_some, cond_true, Option.getD_some, List.singleton_append]
            congr 2; funext k; fin_cases k <;> simp [Function.update]
        have hcomb := rIn_le (m₂ := (x :: xs).length + (y :: ys).length + 1)
          (by simp; omega) (rIn_trans (rIn_single hs) (ihx ys r.1 buf'))
        have heq : (runTwoBit r.1 step fin xs ys).reverse ++ buf' =
            (runTwoBit q step fin (x :: xs) (y :: ys)).reverse ++ buf := by
          rw [runTwoBit]
          dsimp only [r, buf']
          cases (step q (some x) (some y)).2 <;> simp
        rwa [heq] at hcomb
  have hp5 : ∀ (buf : List βΓ), ∃ t ≤ buf.length + 1,
      (flip bind tm.step)^[t]
        (some ⟨some 5, (q0, none, none, none), mkS [] [] [] [] [] buf []⟩) =
      some ⟨none, (q0, none, none, none), mkS [] [] [] [] [] [] buf.reverse⟩ := fun buf => by
    have h := while_list_loop (tm := tm)
      (fun l out => ⟨some 5, (q0, none, none, none), mkS [] [] [] [] [] l out⟩)
      (fun y out => y :: out)
      (fun out => ⟨none, (q0, none, none, none), mkS [] [] [] [] [] [] out⟩)
      (fun y l out => by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true, List.tail_cons]
        congr 2; funext k; fin_cases k <;> simp [Function.update])
      (fun out => by
        dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
        simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
        congr 2; funext k; fin_cases k <;> simp [Function.update])
      buf []
    simpa only [foldl_cons_id, List.append_nil] using h
  refine mkPolyTimeGen_refl tm (fun k => by fin_cases k <;> dsimp [tm, Γ7] <;> infer_instance)
    rfl rfl (C 4 * X + C 8) fun ⟨a, b⟩ => ?_
  have hinit : initList tm (encPair ea eb (a, b)) =
      (⟨some 0, (q0, none, none, none),
        mkS ((ea a).map (some ∘ .inl) ++ none :: (eb b).map (some ∘ .inr))
          [] [] [] [] [] []⟩ : tm.Cfg) := by
    dsimp only [initList, tm, encPair]
    simp only [List.append_assoc, List.singleton_append]
    congr 1; funext k; fin_cases k <;> simp [mkS]
  have hhalt : haltList tm (ec (f (a, b))) =
      (⟨none, (q0, none, none, none), mkS [] [] [] [] [] [] (ec (f (a, b)))⟩ : tm.Cfg) := by
    dsimp only [haltList, tm]; congr 1; funext k; fin_cases k <;> simp [mkS]
  rw [hinit, hhalt, hspec a b]
  have h0 := hp0 (ea a) ((eb b).map (some ∘ .inr))
  have h1 := hp1 (eb b) (ea a).reverse
  have h2 := hp2 (ea a).reverse (eb b).reverse
  simp only [List.reverse_reverse] at h2
  have h3 := hp3 (eb b).reverse (ea a)
  simp only [List.reverse_reverse] at h3
  have h4 := hp4 (ea a) (eb b) q0 []
  simp only [List.append_nil] at h4
  have h5 := hp5 (runTwoBit q0 step fin (ea a) (eb b)).reverse
  simp only [List.reverse_reverse] at h5
  refine rIn_le ?_ (rIn_trans (rIn_trans (rIn_trans h0 h1) (rIn_trans h2 h3)) (rIn_trans h4 h5))
  have hlen := runTwoBit_length_le q0 step fin (ea a) (eb b)
  simp only [encPair_length, List.length_reverse, eval_add, eval_mul, eval_C, eval_X]
  omega

/-- Linear-time raw list reversal (`List αΓ → List αΓ` under `id`). -/
private lemma polyTimeGen_rawReverse {αΓ : Type} [Fintype αΓ] [Inhabited αΓ] :
    PolyTimeGen (id : List αΓ → List αΓ) id List.reverse := by
  let tm : FinTM2 := {
    K := Bool, kDecidableEq := inferInstance, kFin := inferInstance
    k₀ := false, k₁ := true, Γ := fun _ => αΓ
    Λ := Unit, main := (), ΛFin := inferInstance
    σ := Option αΓ, initialState := none, σFin := inferInstance
    Γk₀Fin := inferInstance
    m := fun _ =>
      .pop false (fun _ o => o)
        (.branch Option.isSome
          (.push true (fun o => o.getD default) (.load (fun _ => none) (.goto fun _ => ())))
          .halt)
  }
  let mkS (s0 s1 : List αΓ) : Bool → List αΓ | false => s0 | true => s1
  refine mkPolyTimeGen_refl tm (fun _ => inferInstance) rfl rfl (X + C 1) fun xs => ?_
  have hinit : initList tm xs = (⟨some (), none, mkS xs []⟩ : tm.Cfg) := by
    dsimp only [initList, tm]; congr 1; funext k; cases k <;> simp [mkS]
  have hhalt : haltList tm xs.reverse = (⟨none, none, mkS [] xs.reverse⟩ : tm.Cfg) := by
    dsimp only [haltList, tm]; congr 1; funext k; cases k <;> simp [mkS]
  dsimp only [id]
  rw [hinit, hhalt]
  have h := while_list_loop (tm := tm)
    (fun l out => ⟨some (), none, mkS l out⟩)
    (fun x out => x :: out)
    (fun out => ⟨none, none, mkS [] out⟩)
    (fun x l out => by
      dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
      simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
      congr 2; funext k; cases k <;> simp [Function.update])
    (fun out => by
      dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS]
      simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
      congr 2; funext k; cases k <;> simp [Function.update])
    xs []
  simpa only [foldl_cons_id, List.append_nil, eval_add, eval_X, eval_C] using h


end CoreCombinators

/-! ## Part A3: Binary Arithmetic & `Sym` Encoding Lemmas -/

section BinaryArith

private def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

private def isCanonBits : List Bool → Bool
  | [] => true
  | [b] => b
  | _ :: b :: bs => isCanonBits (b :: bs)

private lemma isCanonBits_cons_cons (a b : Bool) (bs : List Bool) :
    isCanonBits (a :: b :: bs) = isCanonBits (b :: bs) := rfl

private lemma bitsToNat_bits (n : ℕ) : bitsToNat n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => simp [bitsToNat]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · rcases h with ⟨rfl, rfl⟩; simp [bitsToNat]
    · rw [Nat.bits_append_bit n b (fun hn => by
        cases b
        · exact absurd ⟨hn, rfl⟩ h
        · simp)]
      cases b <;> (simp [bitsToNat, ih]; try omega)

private lemma isCanonBits_bits (n : ℕ) : isCanonBits n.bits = true := by
  induction n using Nat.binaryRec with
  | zero => simp [isCanonBits]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · rcases h with ⟨rfl, rfl⟩; simp [isCanonBits]
    · rw [Nat.bits_append_bit n b (fun hn => by
        cases b
        · exact absurd ⟨hn, rfl⟩ h
        · simp)]
      cases hn : n.bits with
      | nil =>
        have hn0 : n = 0 := by
          have := bitsToNat_bits n; rw [hn] at this; simpa [bitsToNat] using this.symm
        cases b
        · exact absurd ⟨hn0, rfl⟩ h
        · simp [isCanonBits]
      | cons c cs =>
        rw [isCanonBits_cons_cons, ← hn]
        exact ih

private lemma bits_bitsToNat {bs : List Bool} (h : isCanonBits bs = true) :
    (bitsToNat bs).bits = bs := by
  induction bs with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    cases bs with
    | nil =>
      simp only [isCanonBits] at h
      subst h
      simp [bitsToNat]
    | cons c cs =>
      rw [isCanonBits_cons_cons] at h
      have ih' := ih h
      have hne : bitsToNat (c :: cs) ≠ 0 := by
        intro hz
        rw [hz] at ih'
        simp at ih'
      have hbit : bitsToNat (b :: c :: cs) = Nat.bit b (bitsToNat (c :: cs)) := by
        cases b <;> (simp [bitsToNat]; try omega)
      rw [hbit, Nat.bits_append_bit _ _ (fun hz => absurd hz hne), ih']

private lemma isCanonBits_iff_exists_bits (bs : List Bool) :
    isCanonBits bs = true ↔ ∃ n : ℕ, n.bits = bs :=
  ⟨fun h => ⟨bitsToNat bs, bits_bitsToNat h⟩, fun ⟨n, hn⟩ => hn ▸ isCanonBits_bits n⟩

private lemma bits_injective {a b : ℕ} (h : a.bits = b.bits) : a = b := by
  have := congrArg bitsToNat h
  simpa [bitsToNat_bits] using this

/-! ### Bit-level arithmetic -/

private def bitsAddAux : Bool → List Bool → List Bool → List Bool
  | false, [], ys => ys
  | true, [], [] => [true]
  | true, [], y :: ys => (!y) :: bitsAddAux y [] ys
  | false, x :: xs, [] => x :: xs
  | true, x :: xs, [] => (!x) :: bitsAddAux x xs []
  | c, x :: xs, y :: ys =>
      xor (xor x y) c :: bitsAddAux ((x && y) || (c && (x || y))) xs ys

private lemma bitsToNat_bitsAddAux (c : Bool) (xs ys : List Bool) :
    bitsToNat (bitsAddAux c xs ys) = (if c then 1 else 0) + bitsToNat xs + bitsToNat ys := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [bitsAddAux, bitsToNat]
    | cons y ys ihy =>
      cases c
      · simp [bitsAddAux, bitsToNat]
      · simp only [bitsAddAux, bitsToNat, ihy y]
        cases y <;> (simp; try omega)
  | cons x xs ihx =>
    cases ys with
    | nil =>
      cases c
      · simp [bitsAddAux, bitsToNat]
      · simp only [bitsAddAux, bitsToNat, ihx x []]
        cases x <;> (simp; try omega)
    | cons y ys =>
      simp only [bitsAddAux, bitsToNat, ihx ((x && y) || (c && (x || y))) ys]
      cases c <;> cases x <;> cases y <;> simp <;> omega

private lemma isCanonBits_bitsAddAux {c : Bool} {xs ys : List Bool}
    (hx : isCanonBits xs = true) (hy : isCanonBits ys = true) :
    isCanonBits (bitsAddAux c xs ys) = true := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [bitsAddAux, isCanonBits]
    | cons y ys ihy =>
      cases c
      · simpa [bitsAddAux] using hy
      · cases ys with
        | nil =>
          simp only [isCanonBits] at hy; subst hy
          simp [bitsAddAux, isCanonBits]
        | cons y2 ys2 =>
          rw [isCanonBits_cons_cons] at hy
          simp only [bitsAddAux]
          have hne : bitsAddAux y [] (y2 :: ys2) ≠ [] := by
            cases y <;> simp [bitsAddAux]
          cases hrec : bitsAddAux y [] (y2 :: ys2) with
          | nil => exact absurd hrec hne
          | cons z zs =>
            rw [isCanonBits_cons_cons, ← hrec]
            exact ihy hy
  | cons x xs ihx =>
    cases ys with
    | nil =>
      cases c
      · simpa [bitsAddAux] using hx
      · cases xs with
        | nil =>
          simp only [isCanonBits] at hx; subst hx
          simp [bitsAddAux, isCanonBits]
        | cons x2 xs2 =>
          rw [isCanonBits_cons_cons] at hx
          simp only [bitsAddAux]
          have hne : bitsAddAux x (x2 :: xs2) [] ≠ [] := by
            cases x <;> simp [bitsAddAux]
          cases hrec : bitsAddAux x (x2 :: xs2) [] with
          | nil => exact absurd hrec hne
          | cons z zs =>
            rw [isCanonBits_cons_cons, ← hrec]
            exact ihx hx (by simp [isCanonBits])
    | cons y ys =>
      simp only [bitsAddAux]
      cases xs with
      | nil =>
        simp only [isCanonBits] at hx; subst hx
        cases ys with
        | nil =>
          simp only [isCanonBits] at hy; subst hy
          cases c <;> simp [bitsAddAux, isCanonBits]
        | cons y2 ys2 =>
          rw [isCanonBits_cons_cons] at hy
          have hne : bitsAddAux ((true && y) || (c && (true || y))) [] (y2 :: ys2) ≠ [] := by
            cases c <;> cases y <;> simp [bitsAddAux]
          cases hrec : bitsAddAux ((true && y) || (c && (true || y))) [] (y2 :: ys2) with
          | nil => exact absurd hrec hne
          | cons z zs =>
            rw [isCanonBits_cons_cons, ← hrec]
            exact ihx (by simp [isCanonBits]) hy
      | cons x2 xs2 =>
        rw [isCanonBits_cons_cons] at hx
        cases ys with
        | nil =>
          simp only [isCanonBits] at hy; subst hy
          have hne : bitsAddAux ((x && true) || (c && (x || true))) (x2 :: xs2) [] ≠ [] := by
            cases c <;> cases x <;> simp [bitsAddAux]
          cases hrec : bitsAddAux ((x && true) || (c && (x || true))) (x2 :: xs2) [] with
          | nil => exact absurd hrec hne
          | cons z zs =>
            rw [isCanonBits_cons_cons, ← hrec]
            exact ihx hx (by simp [isCanonBits])
        | cons y2 ys2 =>
          rw [isCanonBits_cons_cons] at hy
          have hne : bitsAddAux ((x && y) || (c && (x || y))) (x2 :: xs2) (y2 :: ys2) ≠ [] := by
            simp [bitsAddAux]
          cases hrec : bitsAddAux ((x && y) || (c && (x || y))) (x2 :: xs2) (y2 :: ys2) with
          | nil => exact absurd hrec hne
          | cons z zs =>
            rw [isCanonBits_cons_cons, ← hrec]
            exact ihx hx hy

private lemma bitsAddAux_eq_add_bits (a b : ℕ) :
    bitsAddAux false a.bits b.bits = (a + b).bits := by
  have hc := isCanonBits_bitsAddAux (c := false) (isCanonBits_bits a) (isCanonBits_bits b)
  have hv := bitsToNat_bitsAddAux false a.bits b.bits
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, bitsToNat_bits] at hv
  rw [← hv, bits_bitsToNat hc]

private def bitsCmpStep (lt eq x y : Bool) : Bool × Bool :=
  if x == y then (lt, eq)
  else if !x && y then (true, false)
  else (false, false)

private def bitsCmpAux : Bool → Bool → List Bool → List Bool → Bool × Bool
  | lt, eq, [], [] => (lt, eq)
  | lt, eq, [], y :: ys =>
      let p := bitsCmpStep lt eq false y
      bitsCmpAux p.1 p.2 [] ys
  | lt, eq, x :: xs, [] =>
      let p := bitsCmpStep lt eq x false
      bitsCmpAux p.1 p.2 xs []
  | lt, eq, x :: xs, y :: ys =>
      let p := bitsCmpStep lt eq x y
      bitsCmpAux p.1 p.2 xs ys

private lemma bitsCmpStep_spec (lt eq x y : Bool) (a b : ℕ) :
    let p := bitsCmpStep lt eq x y
    (decide (a < b ∨ (a = b ∧ p.1 = true)), decide (a = b ∧ p.2 = true)) =
    (decide ((if x then 1 else 0) + 2 * a < (if y then 1 else 0) + 2 * b ∨
        ((if x then 1 else 0) + 2 * a = (if y then 1 else 0) + 2 * b ∧ lt = true)),
     decide ((if x then 1 else 0) + 2 * a = (if y then 1 else 0) + 2 * b ∧ eq = true)) := by
  dsimp only [bitsCmpStep]
  have h1 : (if x then 1 else 0) + 2 * a < (if y then 1 else 0) + 2 * b ↔
      a < b ∨ (a = b ∧ x = false ∧ y = true) := by
    cases x <;> cases y <;> (simp; try omega)
  have h2 : (if x then 1 else 0) + 2 * a = (if y then 1 else 0) + 2 * b ↔
      a = b ∧ x = y := by
    cases x <;> cases y <;> (simp; try omega)
  simp only [h1, h2]
  cases x <;> cases y <;> cases lt <;> cases eq <;>
    by_cases hlt : a < b <;> by_cases heq : a = b <;> simp [hlt, heq]

private lemma bitsCmpAux_spec (lt eq : Bool) (xs ys : List Bool) :
    bitsCmpAux lt eq xs ys =
      (decide (bitsToNat xs < bitsToNat ys ∨ (bitsToNat xs = bitsToNat ys ∧ lt = true)),
       decide (bitsToNat xs = bitsToNat ys ∧ eq = true)) := by
  induction xs generalizing lt eq ys with
  | nil =>
    induction ys generalizing lt eq with
    | nil => cases lt <;> cases eq <;> simp [bitsCmpAux, bitsToNat]
    | cons y ys ihy =>
      simp only [bitsCmpAux, bitsToNat, ihy]
      have h := bitsCmpStep_spec lt eq false y 0 (bitsToNat ys)
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at h
      exact h
  | cons x xs ihx =>
    cases ys with
    | nil =>
      simp only [bitsCmpAux, bitsToNat, ihx]
      have h := bitsCmpStep_spec lt eq x false (bitsToNat xs) 0
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at h
      exact h
    | cons y ys =>
      simp only [bitsCmpAux, bitsToNat, ihx]
      exact bitsCmpStep_spec lt eq x y (bitsToNat xs) (bitsToNat ys)

private lemma bitsCmpAux_bits (a b : ℕ) :
    bitsCmpAux false true a.bits b.bits = (decide (a < b), decide (a = b)) := by
  rw [bitsCmpAux_spec]
  simp [bitsToNat_bits]

private def stripLeadingFalse : List Bool → List Bool
  | [] => []
  | false :: xs => stripLeadingFalse xs
  | true :: xs => true :: xs

private def stripTrailingFalse (xs : List Bool) : List Bool :=
  (stripLeadingFalse xs.reverse).reverse

private lemma bitsToNat_append_false (xs : List Bool) :
    bitsToNat (xs ++ [false]) = bitsToNat xs := by
  induction xs with
  | nil => simp [bitsToNat]
  | cons x xs ih => simp [bitsToNat, ih]

private lemma bitsToNat_stripTrailingFalse (xs : List Bool) :
    bitsToNat (stripTrailingFalse xs) = bitsToNat xs := by
  unfold stripTrailingFalse
  suffices ∀ rs : List Bool, bitsToNat (stripLeadingFalse rs).reverse = bitsToNat rs.reverse by
    simpa using this xs.reverse
  intro rs
  induction rs with
  | nil => simp [stripLeadingFalse]
  | cons r rs ih =>
    cases r
    · simp only [stripLeadingFalse, List.reverse_cons, bitsToNat_append_false, ih]
    · simp [stripLeadingFalse]

private lemma isCanonBits_reverse_true_cons (xs : List Bool) :
    isCanonBits (xs.reverse ++ [true]) = true := by
  induction xs.reverse with
  | nil => simp [isCanonBits]
  | cons a as ih =>
    cases as with
    | nil => simp [isCanonBits]
    | cons b bs =>
      simpa only [List.cons_append, isCanonBits_cons_cons] using ih

private lemma isCanonBits_stripTrailingFalse (xs : List Bool) :
    isCanonBits (stripTrailingFalse xs) = true := by
  unfold stripTrailingFalse
  suffices ∀ rs : List Bool, isCanonBits (stripLeadingFalse rs).reverse = true from this xs.reverse
  intro rs
  induction rs with
  | nil => simp [stripLeadingFalse, isCanonBits]
  | cons r rs ih =>
    cases r
    · simpa [stripLeadingFalse] using ih
    · simp only [stripLeadingFalse, List.reverse_cons]
      exact isCanonBits_reverse_true_cons rs

private def bitsSubRaw : Bool → List Bool → List Bool → List Bool
  | _, [], _ => []
  | false, x :: xs, [] => x :: xs
  | true, x :: xs, [] => (!x) :: bitsSubRaw (!x) xs []
  | br, x :: xs, y :: ys =>
      xor (xor x y) br :: bitsSubRaw (((!x) && (y || br)) || (y && br)) xs ys

private lemma bitsToNat_bitsSubRaw (br : Bool) (xs ys : List Bool)
    (hle : bitsToNat ys + (if br then 1 else 0) ≤ bitsToNat xs) :
    bitsToNat (bitsSubRaw br xs ys) = bitsToNat xs - bitsToNat ys - (if br then 1 else 0) := by
  induction xs generalizing br ys with
  | nil =>
    simp [bitsToNat] at hle
    simp [bitsSubRaw, bitsToNat]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      cases br
      · simp [bitsSubRaw, bitsToNat]
      · simp only [bitsSubRaw, bitsToNat]
        have hle' : bitsToNat ([] : List Bool) + (if !x then 1 else 0) ≤ bitsToNat xs := by
          cases x <;> (simp [bitsToNat] at hle ⊢; try omega)
        rw [ihx (!x) [] hle']
        cases x <;> (simp [bitsToNat] at hle ⊢; try omega)
    | cons y ys =>
      simp only [bitsSubRaw, bitsToNat]
      have hle' : bitsToNat ys + (if ((!x) && (y || br)) || (y && br) then 1 else 0) ≤
          bitsToNat xs := by
        cases br <;> cases x <;> cases y <;> simp [bitsToNat] at hle ⊢ <;> omega
      rw [ihx _ ys hle']
      cases br <;> cases x <;> cases y <;> simp [bitsToNat] at hle ⊢ <;> omega

private lemma stripTrailingFalse_bitsSubRaw_bits {a b : ℕ} (hle : b ≤ a) :
    stripTrailingFalse (bitsSubRaw false a.bits b.bits) = (a - b).bits := by
  have hc := isCanonBits_stripTrailingFalse (bitsSubRaw false a.bits b.bits)
  have hv := bitsToNat_stripTrailingFalse (bitsSubRaw false a.bits b.bits)
  have hle' : bitsToNat b.bits + (if false then 1 else 0) ≤ bitsToNat a.bits := by
    simpa [bitsToNat_bits] using hle
  rw [bitsToNat_bitsSubRaw false a.bits b.bits hle'] at hv
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, bitsToNat_bits] at hv
  rw [← hv, bits_bitsToNat hc]

/-! ### 2-bit symbol stream `Sym` -/

inductive Sym
  | b0 | b1 | sep | blk
  deriving DecidableEq, Inhabited

private instance : Fintype Sym :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun | 0 => .b0 | 1 => .b1 | 2 => .sep | 3 => .blk
      invFun := fun | .b0 => 0 | .b1 => 1 | .sep => 2 | .blk => 3
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by cases s <;> rfl }

private def symToBools : Sym → List Bool
  | .b0 => [false, false]
  | .b1 => [false, true]
  | .sep => [true, false]
  | .blk => [true, true]

private def encodeSyms (ss : List Sym) : List Bool :=
  ss.flatMap symToBools

private def decodeSyms : List Bool → Option (List Sym)
  | [] => some []
  | [_] => none
  | false :: false :: r => (decodeSyms r).map (.b0 :: ·)
  | false :: true :: r => (decodeSyms r).map (.b1 :: ·)
  | true :: false :: r => (decodeSyms r).map (.sep :: ·)
  | true :: true :: r => (decodeSyms r).map (.blk :: ·)

private lemma decodeSyms_encodeSyms (ss : List Sym) :
    decodeSyms (encodeSyms ss) = some ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    unfold encodeSyms at ih ⊢
    cases s <;> simp [symToBools, decodeSyms, ih]

private lemma encodeSyms_of_decodeSyms : ∀ {bs : List Bool} {ss : List Sym},
    decodeSyms bs = some ss → encodeSyms ss = bs
  | [], ss, h => by simp [decodeSyms] at h; subst h; rfl
  | [_], _, h => by simp [decodeSyms] at h
  | a :: b :: r, ss, h => by
    cases a <;> cases b <;> simp only [decodeSyms, Option.map_eq_some_iff] at h <;>
      rcases h with ⟨ss', hss', rfl⟩ <;>
      have hr := encodeSyms_of_decodeSyms hss' <;>
      (unfold encodeSyms at hr ⊢; simp [symToBools, hr])

private lemma encodeSyms_injective {s₁ s₂ : List Sym}
    (h : encodeSyms s₁ = encodeSyms s₂) : s₁ = s₂ := by
  have := congrArg decodeSyms h
  simpa [decodeSyms_encodeSyms] using this


def natSyms (n : ℕ) : List Sym :=
  (n.bits.map fun b => if b then .b1 else .b0) ++ [.sep]

def intSyms (z : ℤ) : List Sym :=
  (if z < 0 then .b1 else .b0) :: (z.natAbs.bits.map fun b => if b then .b1 else .b0) ++ [.sep]

def unarySyms (n : ℕ) : List Sym :=
  List.replicate n .b1 ++ [.sep]

def litSyms (l : ℕ × Bool) : List Sym :=
  (if l.2 then .b1 else .b0) :: natSyms l.1

lemma encodeSyms_natSyms (n : ℕ) : encodeSyms (natSyms n) = encNat n := by
  unfold encodeSyms natSyms encNat
  rw [List.flatMap_append, List.flatMap_map]
  have h : (fun b : Bool => symToBools (if b then Sym.b1 else Sym.b0)) = fun b => [false, b] := by
    funext b; cases b <;> rfl
  change (n.bits.flatMap fun b => symToBools (if b then Sym.b1 else Sym.b0)) ++
    [Sym.sep].flatMap symToBools = _
  rw [h]; simp [symToBools]

lemma encodeSyms_intSyms (z : ℤ) : encodeSyms (intSyms z) = encInt z := by
  unfold encodeSyms intSyms encInt
  have hcons : (if z < 0 then Sym.b1 else Sym.b0) ::
      (z.natAbs.bits.map fun b => if b then Sym.b1 else Sym.b0) ++ [Sym.sep] =
      [if z < 0 then Sym.b1 else Sym.b0] ++
      (z.natAbs.bits.map fun b => if b then Sym.b1 else Sym.b0) ++ [Sym.sep] := rfl
  rw [hcons, List.flatMap_append, List.flatMap_append, List.flatMap_map]
  have h : (fun b : Bool => symToBools (if b then Sym.b1 else Sym.b0)) = fun b => [false, b] := by
    funext b; cases b <;> rfl
  have hs : symToBools (if z < 0 then Sym.b1 else Sym.b0) = [false, decide (z < 0)] := by
    by_cases hz : z < 0 <;> simp [hz, symToBools]
  change (symToBools (if z < 0 then Sym.b1 else Sym.b0) ++ []) ++
    (z.natAbs.bits.flatMap fun b => symToBools (if b then Sym.b1 else Sym.b0)) ++
    [Sym.sep].flatMap symToBools = _
  rw [h, hs]; simp [symToBools]

lemma encodeSyms_unarySyms (n : ℕ) : encodeSyms (unarySyms n) = encUnary n := by
  unfold encodeSyms unarySyms encUnary
  rw [List.flatMap_append]
  have h : (List.replicate n Sym.b1).flatMap symToBools =
      (List.replicate n true).flatMap (fun b => [false, b]) := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, symToBools, ih]
  simp [h, symToBools]

/-! ### Splitting on `blk` and `sep` -/

/-- Split a `List Sym` into blocks terminated by `Sym.blk`.
Returns `none` if there is any trailing symbol after the last `Sym.blk`. -/
def splitBlkTerm : List Sym → Option (List (List Sym))
  | [] => some []
  | s :: ss => go [s] ss
where
  go (cur : List Sym) : List Sym → Option (List (List Sym))
    | [] => none
    | .blk :: rest =>
      match splitBlkTerm rest with
      | none => none
      | some blks => some (cur.reverse :: blks)
    | s :: rest => go (s :: cur) rest

/-- Simpler structural definition of `splitBlkTerm` (easier for BOTH proofs and TM!). -/
def splitOnBlkAux (cur : List Sym) : List Sym → Option (List (List Sym))
  | [] => if cur.isEmpty then some [] else none
  | .blk :: rest => (splitOnBlkAux [] rest).map (cur.reverse :: ·)
  | s :: rest => splitOnBlkAux (s :: cur) rest

def splitOnBlk (ss : List Sym) : Option (List (List Sym)) :=
  splitOnBlkAux [] ss

lemma splitOnBlkAux_append_blk (cur b rest : List Sym) (hnb : Sym.blk ∉ b) :
    splitOnBlkAux cur (b ++ .blk :: rest) =
      (splitOnBlkAux [] rest).map ((cur.reverse ++ b) :: ·) := by
  induction b generalizing cur with
  | nil => simp [splitOnBlkAux]
  | cons s ss ih =>
    have hs : s ≠ Sym.blk := fun h => hnb (h ▸ List.mem_cons_self)
    have hss : Sym.blk ∉ ss := fun h => hnb (List.mem_cons_of_mem s h)
    cases s with
    | blk => exact absurd rfl hs
    | b0 => simpa [splitOnBlkAux, List.append_assoc] using ih (.b0 :: cur) hss
    | b1 => simpa [splitOnBlkAux, List.append_assoc] using ih (.b1 :: cur) hss
    | sep => simpa [splitOnBlkAux, List.append_assoc] using ih (.sep :: cur) hss

lemma splitOnBlk_flatMap (blks : List (List Sym)) (hnb : ∀ b ∈ blks, Sym.blk ∉ b) :
    splitOnBlk (blks.flatMap fun b => b ++ [.blk]) = some blks := by
  induction blks with
  | nil => rfl
  | cons b bs ih =>
    unfold splitOnBlk
    simp only [List.flatMap_cons, List.append_assoc, List.singleton_append]
    rw [splitOnBlkAux_append_blk [] b _ (hnb b List.mem_cons_self)]
    have hrec : splitOnBlkAux [] (bs.flatMap fun b => b ++ [.blk]) = some bs :=
      ih fun x hx => hnb x (List.mem_cons_of_mem b hx)
    simp [hrec]

lemma flatMap_of_splitOnBlkAux {cur ss : List Sym} {blks : List (List Sym)}
    (hcur : Sym.blk ∉ cur) (h : splitOnBlkAux cur ss = some blks) :
    (∀ b ∈ blks, Sym.blk ∉ b) ∧
    cur.reverse ++ ss = blks.flatMap (fun b => b ++ [.blk]) := by
  induction ss generalizing cur blks with
  | nil =>
    unfold splitOnBlkAux at h
    cases cur with
    | nil => simp at h; subst h; simp
    | cons _ _ => simp at h
  | cons s rest ih =>
    cases s with
    | blk =>
      simp only [splitOnBlkAux, Option.map_eq_some_iff] at h
      rcases h with ⟨bs, hbs, rfl⟩
      have ⟨hnb, hfm⟩ := ih (cur := []) (by simp) hbs
      refine ⟨fun b hb => ?_, ?_⟩
      · rcases List.mem_cons.mp hb with rfl | hmem
        · simpa using hcur
        · exact hnb b hmem
      · simp only [List.reverse_nil, List.nil_append] at hfm
        simp [List.flatMap_cons, hfm]
    | b0 =>
      have hcur' : Sym.blk ∉ Sym.b0 :: cur := by simp [hcur]
      have ⟨hnb, hfm⟩ := ih hcur' h
      exact ⟨hnb, by simpa [List.append_assoc] using hfm⟩
    | b1 =>
      have hcur' : Sym.blk ∉ Sym.b1 :: cur := by simp [hcur]
      have ⟨hnb, hfm⟩ := ih hcur' h
      exact ⟨hnb, by simpa [List.append_assoc] using hfm⟩
    | sep =>
      have hcur' : Sym.blk ∉ Sym.sep :: cur := by simp [hcur]
      have ⟨hnb, hfm⟩ := ih hcur' h
      exact ⟨hnb, by simpa [List.append_assoc] using hfm⟩

lemma splitOnBlk_eq_some_iff (ss : List Sym) (blks : List (List Sym)) :
    splitOnBlk ss = some blks ↔
      (∀ b ∈ blks, Sym.blk ∉ b) ∧ ss = blks.flatMap (fun b => b ++ [.blk]) := by
  constructor
  · intro h
    have ⟨hnb, hfm⟩ := flatMap_of_splitOnBlkAux (cur := []) (by simp) h
    exact ⟨hnb, by simpa using hfm⟩
  · rintro ⟨hnb, rfl⟩
    exact splitOnBlk_flatMap blks hnb

/-- Split a block of `Sym` (expected `b0`/`b1`/`sep`) into bit-lists terminated by `Sym.sep`.
Returns `none` if `Sym.blk` appears or if there are trailing bits without `Sym.sep`. -/
def splitOnSepAux (cur : List Bool) : List Sym → Option (List (List Bool))
  | [] => if cur.isEmpty then some [] else none
  | .blk :: _ => none
  | .sep :: rest => (splitOnSepAux [] rest).map (cur.reverse :: ·)
  | .b0 :: rest => splitOnSepAux (false :: cur) rest
  | .b1 :: rest => splitOnSepAux (true :: cur) rest

def splitOnSep (ss : List Sym) : Option (List (List Bool)) :=
  splitOnSepAux [] ss

def boolsToSyms (bs : List Bool) : List Sym :=
  bs.map fun b => if b then .b1 else .b0

lemma splitOnSepAux_append_sep (cur bs : List Bool) (rest : List Sym) :
    splitOnSepAux cur (boolsToSyms bs ++ .sep :: rest) =
      (splitOnSepAux [] rest).map ((cur.reverse ++ bs) :: ·) := by
  induction bs generalizing cur with
  | nil => simp [boolsToSyms, splitOnSepAux]
  | cons b bs ih =>
    cases b <;> simpa [boolsToSyms, splitOnSepAux, List.append_assoc] using ih (_ :: cur)

lemma splitOnSep_flatMap (items : List (List Bool)) :
    splitOnSep (items.flatMap fun bs => boolsToSyms bs ++ [.sep]) = some items := by
  induction items with
  | nil => rfl
  | cons bs rest ih =>
    unfold splitOnSep
    simp only [List.flatMap_cons, List.append_assoc, List.singleton_append]
    rw [splitOnSepAux_append_sep [] bs _]
    have hrec : splitOnSepAux [] (rest.flatMap fun bs => boolsToSyms bs ++ [.sep]) = some rest := ih
    simp [hrec]

lemma flatMap_of_splitOnSepAux {cur : List Bool} {ss : List Sym} {items : List (List Bool)}
    (h : splitOnSepAux cur ss = some items) :
    boolsToSyms cur.reverse ++ ss = items.flatMap (fun bs => boolsToSyms bs ++ [.sep]) := by
  induction ss generalizing cur items with
  | nil =>
    unfold splitOnSepAux at h
    cases cur with
    | nil => simp at h; subst h; simp [boolsToSyms]
    | cons _ _ => simp at h
  | cons s rest ih =>
    cases s with
    | blk => simp [splitOnSepAux] at h
    | sep =>
      simp only [splitOnSepAux, Option.map_eq_some_iff] at h
      rcases h with ⟨is, his, rfl⟩
      have hfm := ih (cur := []) his
      simp only [List.reverse_nil, List.nil_append, show boolsToSyms [] = [] from rfl] at hfm
      simp [List.flatMap_cons, hfm]
    | b0 =>
      have hfm := ih (cur := false :: cur) h
      simpa [boolsToSyms, List.append_assoc] using hfm
    | b1 =>
      have hfm := ih (cur := true :: cur) h
      simpa [boolsToSyms, List.append_assoc] using hfm

lemma splitOnSep_eq_some_iff (ss : List Sym) (items : List (List Bool)) :
    splitOnSep ss = some items ↔
      ss = items.flatMap (fun bs => boolsToSyms bs ++ [.sep]) := by
  constructor
  · intro h
    simpa [boolsToSyms] using flatMap_of_splitOnSepAux (cur := []) h
  · rintro rfl
    exact splitOnSep_flatMap items


end BinaryArith

/-! ## Part A4: Derived `PolyTimeGen` Library (List/Option, `ℕ`/`ℤ` Arithmetic, `Sym`/Parsing) -/

section DerivedLib

private abbrev encBool : Bool → List Bool := fun b => [b]
private abbrev encUnit : Unit → List Unit := fun _ => []
private abbrev encSym : Sym → List Sym := fun s => [s]
private abbrev encN : ℕ → List Bool := Nat.bits

private lemma flatMap_singleton_eq_map {α β : Type} (f : α → β) (xs : List α) :
    xs.flatMap (fun x => [f x]) = xs.map f := by
  induction xs with | nil => rfl | cons x xs ih => simp [ih]

private def zToPair (z : ℤ) : Bool × ℕ := (decide (z < 0), z.natAbs)

private def pairToZ : Bool × ℕ → ℤ
  | (false, n) => (n : ℤ)
  | (true, n) => -(n : ℤ)

private def encZ : ℤ → List (Option (Bool ⊕ Bool)) := fun z => encPair encBool encN (zToPair z)

private lemma pairToZ_zToPair (z : ℤ) : pairToZ (zToPair z) = z := by
  unfold pairToZ zToPair
  by_cases h : z < 0
  · simp only [h, decide_true]
    have := Int.ofNat_natAbs_of_nonpos (le_of_lt h); omega
  · simp only [h, decide_false]
    exact Int.natAbs_of_nonneg (not_lt.mp h)

private lemma zToPair_pairToZ (s : Bool) (n : ℕ) :
    zToPair (pairToZ (s, n)) = (if n = 0 then false else s, n) := by
  cases s with
  | false =>
    cases n with
    | zero => simp [zToPair, pairToZ]
    | succ m =>
      simp [zToPair, pairToZ]; omega
  | true =>
    cases n with
    | zero => simp [zToPair, pairToZ]
    | succ m =>
      dsimp only [zToPair, pairToZ]
      simp only [Prod.mk.injEq, Nat.succ_ne_zero, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
      exact ⟨decide_eq_true (by omega), trivial⟩

private lemma encList_append {α αΓ : Type} (ea : α → List αΓ) (xs ys : List α) :
    encList ea (xs ++ ys) = encList ea xs ++ encList ea ys := by
  simp [encList]

private lemma encList_reverse_length {α αΓ : Type} (ea : α → List αΓ) (xs : List α) :
    (encList ea xs.reverse).length = (encList ea xs).length := by
  induction xs with
  | nil => simp [encList]
  | cons x xs ih =>
    rw [List.reverse_cons, encList_append, encList_cons, encList_cons, encList_nil]
    simp only [List.length_append, List.length_map, List.length_singleton, List.length_nil] at ih ⊢
    omega

private lemma prefix_encList_length_le {α αΓ : Type} (ea : α → List αΓ) {pfx xs : List α}
    (h : pfx <+: xs) : (encList ea pfx).length ≤ (encList ea xs).length := by
  rcases h with ⟨sfx, rfl⟩
  rw [encList_append, List.length_append]; omega

private lemma runFST2_stateless {αΓ βΓ : Type}
    (f : αΓ → Option βΓ × Option βΓ) (fin : Option βΓ × Option βΓ) (xs : List αΓ) :
    runFST2 () (fun _ x => ((), f x)) (fun _ => fin) xs =
      xs.flatMap (fun x => opt2ToList (f x)) ++ opt2ToList fin := by
  induction xs with
  | nil => simp [runFST2]
  | cons x xs ih => simp [runFST2, ih, List.append_assoc]

private lemma pt_congr {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f g : α → β} (hf : PolyTimeGen ea eb f) (h : ∀ a, f a = g a) :
    PolyTimeGen ea eb g := by
  have : f = g := funext h; rwa [← this]

private lemma pt_mapSnd {α β γ αΓ βΓ γΓ : Type}
    [Fintype αΓ] [Inhabited αΓ] [Fintype βΓ] [Inhabited βΓ] [Fintype γΓ] [Inhabited γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {g : β → γ}
    (hg : PolyTimeGen eb ec g) :
    PolyTimeGen (encPair ea eb) (encPair ea ec) (fun p => (p.1, g p.2)) :=
  pt_congr
    (polyTimeGen_comp
      (polyTimeGen_comp (polyTimeGen_swap ea eb) (polyTimeGen_mapFst (ec := ea) hg))
      (polyTimeGen_swap ec ea))
    (fun ⟨_, _⟩ => rfl)

private lemma pt_pair {α β γ αΓ βΓ γΓ : Type}
    [Fintype αΓ] [Inhabited αΓ] [Fintype βΓ] [Inhabited βΓ] [Fintype γΓ] [Inhabited γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : α → γ}
    (hf : PolyTimeGen ea eb f) (hg : PolyTimeGen ea ec g) :
    PolyTimeGen ea (encPair eb ec) (fun a => (f a, g a)) :=
  pt_congr
    (polyTimeGen_comp
      (polyTimeGen_comp (polyTimeGen_dup ea) (polyTimeGen_mapFst (ec := ea) hf))
      (pt_mapSnd (ea := eb) hg))
    (fun _ => rfl)

private lemma pt_cond {α β αΓ βΓ : Type}
    [Fintype αΓ] [Inhabited αΓ] [Fintype βΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {p : α → Bool} {f g : α → β}
    (hp : PolyTimeGen ea encBool p) (hf : PolyTimeGen ea eb f) (hg : PolyTimeGen ea eb g) :
    PolyTimeGen ea eb (fun a => if p a then f a else g a) :=
  pt_congr
    (polyTimeGen_comp (pt_pair hp (pt_pair hf hg)) (polyTimeGen_selectBool eb))
    (fun _ => rfl)

/-! ### Boolean primitives -/

private lemma pt_boolNot : PolyTimeGen encBool encBool (fun b => !b) :=
  polyTimeGen_fst2 () (fun _ b => ((), some (!b), none)) (fun _ => (none, none))
    (fun b => by simp [encBool, runFST2, opt2ToList])

private lemma pt_boolBinOp (op : Bool → Bool → Bool) :
    PolyTimeGen (encPair encBool encBool) encBool (fun p => op p.1 p.2) :=
  polyTimeGen_fst2 (none : Option Bool)
    (fun q x => match x with
      | some (.inl a) => (some a, none, none)
      | none => (q, none, none)
      | some (.inr b) => (q, some (op (q.getD false) b), none))
    (fun _ => (none, none))
    (fun ⟨a, b⟩ => by simp [encPair, encBool, runFST2, opt2ToList])

/-! ### List & Option FST primitives -/

private lemma pt_listCons {α αΓ : Type} [Fintype αΓ] [Inhabited αΓ] (ea : α → List αΓ) :
    PolyTimeGen (encPair ea (encList ea)) (encList ea) (fun p => p.1 :: p.2) :=
  polyTimeGen_fst2 ()
    (fun _ x => match x with
      | some (.inl a) => ((), some (some a), none)
      | none => ((), some none, none)
      | some (.inr r) => ((), some r, none))
    (fun _ => (none, none))
    (fun ⟨a, xs⟩ => by
      rw [runFST2_stateless, encList_cons, encPair]
      simp [opt2ToList, List.flatMap_map, flatMap_singleton_eq_map, List.append_assoc])

private lemma pt_listSingle {α αΓ : Type} [Fintype αΓ] [Inhabited αΓ] (ea : α → List αΓ) :
    PolyTimeGen ea (encList ea) (fun a => [a]) :=
  polyTimeGen_fst2 ()
    (fun _ x => ((), some (some x), none))
    (fun _ => (some none, none))
    (fun a => by rw [runFST2_stateless]; simp [encList, opt2ToList, flatMap_singleton_eq_map])

private lemma pt_listAppend {α αΓ : Type} [Fintype αΓ] [Inhabited αΓ] (ea : α → List αΓ) :
    PolyTimeGen (encPair (encList ea) (encList ea)) (encList ea) (fun p => p.1 ++ p.2) :=
  polyTimeGen_fst2 ()
    (fun _ x => match x with
      | some (.inl r) => ((), some r, none)
      | none => ((), none, none)
      | some (.inr r) => ((), some r, none))
    (fun _ => (none, none))
    (fun ⟨xs, ys⟩ => by
      rw [runFST2_stateless, encList_append, encPair]
      simp [opt2ToList, List.flatMap_map])

private lemma pt_listConcat {α αΓ : Type} [Fintype αΓ] [Inhabited αΓ] (ea : α → List αΓ) :
    PolyTimeGen (encList (encList ea)) (encList ea) List.flatten :=
  polyTimeGen_fst2 ()
    (fun _ x => match x with
      | some r => ((), some r, none)
      | none => ((), none, none))
    (fun _ => (none, none))
    (fun xss => by
      rw [runFST2_stateless]
      induction xss with
      | nil => simp [encList, opt2ToList]
      | cons xs xss ih =>
        rw [List.flatten_cons, encList_append, encList_cons]
        simp [opt2ToList, List.flatMap_map] at ih ⊢
        rw [ih])

private lemma pt_optSome {α αΓ : Type} [Fintype αΓ] [Inhabited αΓ] (ea : α → List αΓ) :
    PolyTimeGen ea (encOpt ea) some :=
  polyTimeGen_fst2 false
    (fun started x =>
      if started then (true, some (some x), none)
      else (true, some none, some (some x)))
    (fun started => if started then (none, none) else (some none, none))
    (fun a => by
      dsimp only [encOpt]
      cases ea a with
      | nil => simp [runFST2, opt2ToList]
      | cons x xs =>
        simp only [List.map_cons, runFST2, Bool.false_eq_true, ↓reduceIte, opt2ToList,
          List.cons_append, List.nil_append]
        congr 1; congr 1
        induction xs with
        | nil => simp [runFST2, opt2ToList]
        | cons y ys ih => simp [runFST2, opt2ToList, ih])

private lemma pt_optToList {α αΓ : Type} [Fintype αΓ] [Inhabited αΓ] (ea : α → List αΓ) :
    PolyTimeGen (encOpt ea) (encList ea) Option.toList :=
  polyTimeGen_fst2 false
    (fun started x => match started, x with
      | false, none => (true, none, none)
      | _, some a => (true, some (some a), none)
      | true, none => (true, none, none))
    (fun started => if started then (some none, none) else (none, none))
    (fun o => by
      cases o with
      | none => simp [encOpt, encList, runFST2, opt2ToList]
      | some a =>
        simp only [Option.toList_some, encOpt, encList, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, runFST2, opt2ToList, List.nil_append]
        induction (ea a) with
        | nil => simp [runFST2, opt2ToList]
        | cons x xs ih => simp [runFST2, opt2ToList, ih])

private lemma pt_listHead? {α αΓ : Type} [Fintype αΓ] [Inhabited αΓ] (ea : α → List αΓ) :
    PolyTimeGen (encList ea) (encOpt ea) List.head? :=
  polyTimeGen_fst2 (0 : Fin 3)
    (fun q x => match q, x with
      | 0, some a => (1, some none, some (some a))
      | 0, none => (2, some none, none)
      | 1, some a => (1, some (some a), none)
      | 1, none => (2, none, none)
      | 2, _ => (2, none, none))
    (fun _ => (none, none))
    (fun xs => by
      let st : Fin 3 → Option αΓ → Fin 3 × Option (Option αΓ) × Option (Option αΓ) :=
        fun q x => match q, x with
          | 0, some a => (1, some none, some (some a))
          | 0, none => (2, some none, none)
          | 1, some a => (1, some (some a), none)
          | 1, none => (2, none, none)
          | 2, _ => (2, none, none)
      have h2 : ∀ ys : List (Option αΓ),
          runFST2 (2 : Fin 3) st (fun _ => (none, none)) ys = [] := by
        intro ys; induction ys with
        | nil => rfl
        | cons y ys ih => simpa [runFST2, st, opt2ToList] using ih
      have h1 : ∀ (as : List αΓ) (rest : List (Option αΓ)),
          runFST2 (1 : Fin 3) st (fun _ => (none, none)) (as.map some ++ none :: rest) =
            as.map some := by
        intro as rest; induction as with
        | nil => simpa [runFST2, st, opt2ToList] using h2 rest
        | cons a as ih => simp [runFST2, st, opt2ToList, ih]
      cases xs with
      | nil => rfl
      | cons x xs =>
        change encOpt ea (some x) = runFST2 0 st (fun _ => (none, none)) (encList ea (x :: xs))
        simp only [encOpt, encList_cons, List.append_assoc, List.singleton_append]
        cases h : ea x with
        | nil => simpa [runFST2, st, opt2ToList] using (h2 (encList ea xs)).symm
        | cons a as =>
          simp only [List.map_cons, List.cons_append, runFST2, st, opt2ToList]
          rw [h1 as (encList ea xs)]; rfl)

private lemma pt_listPopHead {α αΓ : Type} [Fintype αΓ] [Inhabited αΓ] (ea : α → List αΓ) :
    PolyTimeGen (encList ea) (encOpt (encPair ea (encList ea)))
      (fun xs => match xs with | [] => none | x :: xs => some (x, xs)) :=
  polyTimeGen_fst2 (0 : Fin 3)
    (fun q x => match q, x with
      | 0, some a => (1, some none, some (some (some (.inl a))))
      | 0, none => (2, some none, some (some none))
      | 1, some a => (1, some (some (some (.inl a))), none)
      | 1, none => (2, some (some none), none)
      | 2, r => (2, some (some (some (.inr r))), none))
    (fun _ => (none, none))
    (fun xs => by
      let st : Fin 3 → Option αΓ → Fin 3 × Option (Option (Option (αΓ ⊕ Option αΓ))) ×
          Option (Option (Option (αΓ ⊕ Option αΓ))) := fun q x => match q, x with
        | 0, some a => (1, some none, some (some (some (.inl a))))
        | 0, none => (2, some none, some (some none))
        | 1, some a => (1, some (some (some (.inl a))), none)
        | 1, none => (2, some (some none), none)
        | 2, r => (2, some (some (some (.inr r))), none)
      have h2 : ∀ ys : List (Option αΓ),
          runFST2 (2 : Fin 3) st (fun _ => (none, none)) ys =
            ys.map (fun r => some (some (.inr r))) := by
        intro ys; induction ys with
        | nil => rfl
        | cons y ys ih => simp [runFST2, st, opt2ToList, ih]
      have h1 : ∀ (as : List αΓ) (rest : List (Option αΓ)),
          runFST2 (1 : Fin 3) st (fun _ => (none, none)) (as.map some ++ none :: rest) =
            as.map (fun a => some (some (.inl a))) ++ some none ::
              rest.map (fun r => some (some (.inr r))) := by
        intro as rest; induction as with
        | nil => simp [runFST2, st, opt2ToList, h2]
        | cons a as ih => simp [runFST2, st, opt2ToList, ih]
      cases xs with
      | nil => rfl
      | cons x xs =>
        change encOpt (encPair ea (encList ea)) (some (x, xs)) =
          runFST2 0 st (fun _ => (none, none)) (encList ea (x :: xs))
        simp only [encOpt, encPair, encList_cons, List.map_append, List.map_map,
          List.append_assoc, List.singleton_append, List.map_cons, Function.comp_def]
        cases h : ea x with
        | nil => simp only [List.map_nil, List.nil_append, runFST2, st, opt2ToList, h2]; rfl
        | cons a as =>
          simp only [List.map_cons, List.cons_append, runFST2, st, opt2ToList, h1]; rfl)

private lemma pt_optGetD {α αΓ : Type} [Fintype αΓ] [Inhabited αΓ] (ea : α → List αΓ) :
    PolyTimeGen (encPair (encOpt ea) ea) ea (fun p => p.1.getD p.2) :=
  polyTimeGen_fst2 (0 : Fin 3)
    (fun q x => match q, x with
      | 0, some (.inl none) => (1, none, none)
      | 0, none => (2, none, none)
      | 0, _ => (0, none, none)
      | 1, some (.inl (some a)) => (1, some a, none)
      | 1, _ => (1, none, none)
      | 2, some (.inr d) => (2, some d, none)
      | 2, _ => (2, none, none))
    (fun _ => (none, none))
    (fun ⟨o, d⟩ => by
      let st : Fin 3 → Option (Option αΓ ⊕ αΓ) → Fin 3 × Option αΓ × Option αΓ :=
        fun q x => match q, x with
          | 0, some (.inl none) => (1, none, none)
          | 0, none => (2, none, none)
          | 0, _ => (0, none, none)
          | 1, some (.inl (some a)) => (1, some a, none)
          | 1, _ => (1, none, none)
          | 2, some (.inr d) => (2, some d, none)
          | 2, _ => (2, none, none)
      have h1d : ∀ ds : List αΓ,
          runFST2 (1 : Fin 3) st (fun _ => (none, none)) (ds.map (some ∘ .inr)) = [] := by
        intro ds; induction ds with
        | nil => rfl
        | cons x xs ih => simpa [runFST2, st, opt2ToList] using ih
      have h1a : ∀ (as ds : List αΓ),
          runFST2 (1 : Fin 3) st (fun _ => (none, none))
            (as.map (fun a => some (.inl (some a))) ++ none :: ds.map (some ∘ .inr)) = as := by
        intro as ds; induction as with
        | nil => simpa [runFST2, st, opt2ToList] using h1d ds
        | cons x xs ih => simp [runFST2, st, opt2ToList, ih]
      have h2d : ∀ ds : List αΓ,
          runFST2 (2 : Fin 3) st (fun _ => (none, none)) (ds.map (some ∘ .inr)) = ds := by
        intro ds; induction ds with
        | nil => rfl
        | cons x xs ih => simp [runFST2, st, opt2ToList, ih]
      cases o with
      | none =>
        change ea d = runFST2 0 st (fun _ => (none, none)) (encPair (encOpt ea) ea (none, d))
        simp [encPair, encOpt, runFST2, st, opt2ToList, h2d]
      | some a =>
        change ea a = runFST2 0 st (fun _ => (none, none)) (encPair (encOpt ea) ea (some a, d))
        simp only [encPair, encOpt, List.map_cons, List.map_map, List.cons_append,
          List.append_assoc, Function.comp_def, runFST2, st, opt2ToList, List.nil_append]
        exact (h1a (ea a) (ea d)).symm)

private lemma pt_optIsSome {α αΓ : Type} [Fintype αΓ] [Inhabited αΓ] (ea : α → List αΓ) :
    PolyTimeGen (encOpt ea) encBool Option.isSome :=
  polyTimeGen_fst2 false
    (fun _ _ => (true, none, none))
    (fun b => (some b, none))
    (fun o => by
      cases o with
      | none => rfl
      | some a =>
        simp only [Option.isSome_some, encBool, encOpt, runFST2, opt2ToList, List.nil_append]
        induction (ea a) with
        | nil => rfl
        | cons x xs ih => simpa [runFST2, opt2ToList] using ih)

private lemma pt_listAll : PolyTimeGen (encList encBool) encBool (fun bs => bs.all id) :=
  polyTimeGen_fst2 true
    (fun acc x => match x with
      | some false => (false, none, none)
      | _ => (acc, none, none))
    (fun acc => (some acc, none))
    (fun bs => by
      suffices ∀ (bs : List Bool) (acc : Bool),
          [acc && bs.all id] =
          runFST2 acc
            (fun a x => match x with | some false => (false, none, none) | _ => (a, none, none))
            (fun a => (some a, none)) (encList encBool bs) by
        simpa using this bs true
      intro bs; induction bs with
      | nil => intro acc; simp [encList, runFST2, opt2ToList]
      | cons b bs ih =>
        intro acc; rw [encList_cons]
        cases b <;> cases acc <;> simp [encBool, runFST2, opt2ToList, ← ih])

/-! ### Higher-order List combinators via `polyTimeGen_foldl` -/

private lemma pt_listReverse {α αΓ : Type} [Fintype αΓ] [Inhabited αΓ] (ea : α → List αΓ) :
    PolyTimeGen (encList ea) (encList ea) List.reverse := by
  have hstep : PolyTimeGen (encPair (encList ea) ea) (encList ea) (fun p => p.2 :: p.1) :=
    polyTimeGen_comp (polyTimeGen_swap (encList ea) ea) (pt_listCons ea)
  have hfold := polyTimeGen_foldl hstep X fun s0 xs pfx hpfx => by
    have hlen : ∀ (l acc : List α),
        (encList ea (l.foldl (fun s x => x :: s) acc)).length =
        (encList ea acc).length + (encList ea l).length := by
      intro l; induction l with
      | nil => intro acc; simp [encList]
      | cons x l ih =>
        intro acc
        simp only [List.foldl_cons, ih, encList_cons, List.length_append, List.length_map,
          List.length_singleton]
        omega
    rw [hlen pfx s0, eval_X]
    have := prefix_encList_length_le ea hpfx; omega
  have hcomb := polyTimeGen_comp
    (pt_pair (polyTimeGen_const (encList ea) (encList ea) []) (polyTimeGen_id (encList ea)))
    hfold
  refine pt_congr hcomb fun xs => ?_
  dsimp only [Function.comp_apply, id_eq]
  simp

private lemma pt_listMapWithCtx {α τ β αΓ τΓ βΓ : Type}
    [Fintype αΓ] [Inhabited αΓ] [Fintype τΓ] [Inhabited τΓ] [Fintype βΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {et : τ → List τΓ} {eb : β → List βΓ} {g : α × τ → β}
    (hg : PolyTimeGen (encPair ea et) eb g) :
    PolyTimeGen (encPair ea (encList et)) (encList eb)
      (fun p => p.2.map (fun x => g (p.1, x))) := by
  obtain ⟨Qg, hQg⟩ := polyTimeGen_output_bound hg
  let es := encPair ea (encList eb)
  let stepFn : (α × List β) × τ → α × List β := fun ((a, acc), x) => (a, g (a, x) :: acc)
  have hstep : PolyTimeGen (encPair es et) es stepFn := by
    have hA : PolyTimeGen (encPair es et) ea (fun s => s.1.1) :=
      polyTimeGen_comp (polyTimeGen_fst es et) (polyTimeGen_fst ea (encList eb))
    have hAcc : PolyTimeGen (encPair es et) (encList eb) (fun s => s.1.2) :=
      polyTimeGen_comp (polyTimeGen_fst es et) (polyTimeGen_snd ea (encList eb))
    have hX : PolyTimeGen (encPair es et) et (fun s => s.2) := polyTimeGen_snd es et
    have hG : PolyTimeGen (encPair es et) eb (fun s => g (s.1.1, s.2)) :=
      polyTimeGen_comp (pt_pair hA hX) hg
    have hCons : PolyTimeGen (encPair es et) (encList eb) (fun s => g (s.1.1, s.2) :: s.1.2) :=
      polyTimeGen_comp (pt_pair hG hAcc) (pt_listCons eb)
    exact pt_congr (pt_pair hA hCons) (fun ⟨⟨_, _⟩, _⟩ => rfl)
  let B : Polynomial ℕ := X + X * (Qg.comp (X + C 1) + C 1) + C 1
  have hinv : ∀ (a : α) (l : List τ) (b : List β),
      l.foldl (fun s x => stepFn (s, x)) (a, b) =
        (a, (l.map (fun x => g (a, x))).reverse ++ b) := by
    intro a l; induction l with
    | nil => intro b; simp
    | cons x l ih =>
      intro b
      simp only [List.foldl_cons, stepFn, ih, List.map_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append]
  have hfold := polyTimeGen_foldl hstep B fun ⟨a, acc⟩ xs pfx hpfx => by
    rw [hinv a pfx acc]
    simp only [es, encPair_length, encList_append, List.length_append, encList_reverse_length]
    have hmap_len : ∀ l : List τ, (∀ x ∈ l, x ∈ xs) →
        (encList eb (l.map (fun x => g (a, x)))).length ≤
          l.length * (Qg.eval ((ea a).length + (encList et xs).length + 1) + 1) := by
      intro l hl; induction l with
      | nil => simp [encList]
      | cons x l ih =>
        rw [List.map_cons, encList_cons, List.length_append, List.length_append, List.length_map,
          List.length_singleton, List.length_cons, Nat.succ_mul]
        have hx : x ∈ xs := hl x List.mem_cons_self
        have hgx : (eb (g (a, x))).length ≤
            Qg.eval ((ea a).length + (encList et xs).length + 1) := by
          refine (hQg (a, x)).trans (eval_mono Qg ?_)
          rw [encPair_length]; have := mem_length_le_encList et hx; omega
        have hrec := ih (fun y hy => hl y (List.mem_cons_of_mem x hy))
        omega
    have hml := hmap_len pfx (fun x hx => hpfx.subset hx)
    have hpfx_len : pfx.length ≤ (encList et xs).length :=
      (length_le_encList et pfx).trans (prefix_encList_length_le et hpfx)
    have hQle : Qg.eval ((ea a).length + (encList et xs).length + 1) ≤
        Qg.eval ((encPair ea (encList eb) (a, acc)).length + (encList et xs).length + 1) :=
      eval_mono Qg (by rw [encPair_length]; omega)
    have hmul : pfx.length * (Qg.eval ((ea a).length + (encList et xs).length + 1) + 1) ≤
        ((encPair ea (encList eb) (a, acc)).length + (encList et xs).length) *
        (Qg.eval ((encPair ea (encList eb) (a, acc)).length + (encList et xs).length + 1) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    simp only [B, eval_add, eval_mul, eval_X, eval_C, eval_comp]
    rw [encPair_length] at hmul
    omega
  have hInit : PolyTimeGen (encPair ea (encList et)) (encPair es (encList et))
      (fun p => ((p.1, ([] : List β)), p.2)) :=
    polyTimeGen_mapFst (ec := encList et)
      (pt_pair (polyTimeGen_id ea) (polyTimeGen_const ea (encList eb) []))
  have hRun := polyTimeGen_comp
    (polyTimeGen_comp (polyTimeGen_comp hInit hfold) (polyTimeGen_snd ea (encList eb)))
    (pt_listReverse eb)
  refine pt_congr hRun fun ⟨a, xs⟩ => ?_
  dsimp only [Function.comp_apply]
  rw [hinv a xs []]; simp

private lemma pt_listMap {τ β τΓ βΓ : Type}
    [Fintype τΓ] [Inhabited τΓ] [Fintype βΓ] [Inhabited βΓ]
    {et : τ → List τΓ} {eb : β → List βΓ} {g : τ → β}
    (hg : PolyTimeGen et eb g) :
    PolyTimeGen (encList et) (encList eb) (List.map g) :=
  pt_congr
    (polyTimeGen_comp
      (pt_pair (polyTimeGen_const (encList et) encUnit ()) (polyTimeGen_id (encList et)))
      (pt_listMapWithCtx (polyTimeGen_comp (polyTimeGen_snd encUnit et) hg)))
    (fun _ => rfl)

private lemma pt_listFlatMapWithCtx {α τ β αΓ τΓ βΓ : Type}
    [Fintype αΓ] [Inhabited αΓ] [Fintype τΓ] [Inhabited τΓ] [Fintype βΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {et : τ → List τΓ} {eb : β → List βΓ} {g : α × τ → List β}
    (hg : PolyTimeGen (encPair ea et) (encList eb) g) :
    PolyTimeGen (encPair ea (encList et)) (encList eb)
      (fun p => p.2.flatMap (fun x => g (p.1, x))) :=
  pt_congr (polyTimeGen_comp (pt_listMapWithCtx hg) (pt_listConcat eb))
    (fun ⟨_, _⟩ => by simp [List.flatMap_def])

private lemma pt_listFlatMap {τ β τΓ βΓ : Type}
    [Fintype τΓ] [Inhabited τΓ] [Fintype βΓ] [Inhabited βΓ]
    {et : τ → List τΓ} {eb : β → List βΓ} {g : τ → List β}
    (hg : PolyTimeGen et (encList eb) g) :
    PolyTimeGen (encList et) (encList eb) (List.flatMap g) :=
  pt_congr (polyTimeGen_comp (pt_listMap hg) (pt_listConcat eb))
    (fun _ => by simp [List.flatMap_def])

private lemma pt_optMap {α β αΓ βΓ : Type}
    [Fintype αΓ] [Inhabited αΓ] [Fintype βΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {g : α → β}
    (hg : PolyTimeGen ea eb g) :
    PolyTimeGen (encOpt ea) (encOpt eb) (Option.map g) :=
  pt_congr
    (polyTimeGen_comp (polyTimeGen_comp (pt_optToList ea) (pt_listMap hg)) (pt_listHead? eb))
    (fun o => by cases o <;> rfl)

private lemma pt_optBind {α β αΓ βΓ : Type}
    [Fintype αΓ] [Inhabited αΓ] [Fintype βΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {g : α → Option β}
    (hg : PolyTimeGen ea (encOpt eb) g) :
    PolyTimeGen (encOpt ea) (encOpt eb) (fun o => o.bind g) :=
  pt_congr
    (polyTimeGen_comp
      (polyTimeGen_comp (pt_optToList ea) (pt_listFlatMap (polyTimeGen_comp hg (pt_optToList eb))))
      (pt_listHead? eb))
    (fun o => by cases o with | none => rfl | some a => cases h : g a <;> simp [h])

/-! ### Binary `ℕ` arithmetic primitives -/

private lemma lt_two_pow_bits_length (n : ℕ) : n < 2 ^ n.bits.length := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [Nat.bits_append_bit n b (fun hn => by
        cases b with
        | false => exact absurd ⟨hn, rfl⟩ h
        | true => rfl)]
      simp only [List.length_cons, pow_succ]
      cases b <;> (simp; try omega)

private lemma bits_length_le_of_lt_two_pow : ∀ {n k : ℕ}, n < 2 ^ k → n.bits.length ≤ k := by
  intro n
  induction n using Nat.binaryRec with
  | zero => intro k _; simp
  | bit b n ih =>
    intro k hk
    by_cases h : n = 0 ∧ b = false
    · rcases h with ⟨rfl, rfl⟩; simp
    · cases k with
      | zero =>
        exfalso; apply h
        cases b with
        | false => simp at hk; exact ⟨by omega, rfl⟩
        | true => simp at hk
      | succ k =>
        rw [Nat.bits_append_bit n b (fun hn => by
          cases b with
          | false => exact absurd ⟨hn, rfl⟩ h
          | true => rfl)]
        simp only [List.length_cons]
        have hn : n < 2 ^ k := by
          rw [pow_succ] at hk
          cases b <;> (simp at hk; omega)
        have := ih hn; omega

private lemma runTwoBit_cmp (lt eq : Bool) (xs ys : List Bool) (pick : Bool × Bool → Bool) :
    runTwoBit (lt, eq)
      (fun q ox oy => (bitsCmpStep q.1 q.2 (ox.getD false) (oy.getD false), none))
      (fun q => (some (pick q), none)) xs ys =
    [pick (bitsCmpAux lt eq xs ys)] := by
  induction xs generalizing lt eq ys with
  | nil =>
    induction ys generalizing lt eq with
    | nil => simp [runTwoBit, bitsCmpAux, opt2ToList]
    | cons y ys ihy =>
      rw [runTwoBit, bitsCmpAux]
      simpa using ihy (bitsCmpStep lt eq false y).1 (bitsCmpStep lt eq false y).2
  | cons x xs ihx =>
    cases ys with
    | nil =>
      rw [runTwoBit, bitsCmpAux]
      simpa using ihx (bitsCmpStep lt eq x false).1 (bitsCmpStep lt eq x false).2 []
    | cons y ys =>
      rw [runTwoBit, bitsCmpAux]
      simpa using ihx (bitsCmpStep lt eq x y).1 (bitsCmpStep lt eq x y).2 ys

private lemma pt_natLt :
    PolyTimeGen (encPair encN encN) encBool (fun p : ℕ × ℕ => decide (p.1 < p.2)) :=
  polyTimeGen_twoBit (false, true)
    (fun q ox oy => (bitsCmpStep q.1 q.2 (ox.getD false) (oy.getD false), none))
    (fun q => (some q.1, none))
    (fun a b => by rw [runTwoBit_cmp, bitsCmpAux_bits])

private lemma pt_natEq :
    PolyTimeGen (encPair encN encN) encBool (fun p : ℕ × ℕ => decide (p.1 = p.2)) :=
  polyTimeGen_twoBit (false, true)
    (fun q ox oy => (bitsCmpStep q.1 q.2 (ox.getD false) (oy.getD false), none))
    (fun q => (some q.2, none))
    (fun a b => by rw [runTwoBit_cmp, bitsCmpAux_bits])

private lemma pt_natLe :
    PolyTimeGen (encPair encN encN) encBool (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) :=
  pt_congr (polyTimeGen_comp (polyTimeGen_comp (polyTimeGen_swap encN encN) pt_natLt) pt_boolNot)
    (fun ⟨a, b⟩ => by
      by_cases h : a ≤ b
      · simp [h]
      · have hlt : b < a := by omega
        simp [h, hlt])

private lemma runTwoBit_add (c : Bool) (xs ys : List Bool) :
    runTwoBit c
      (fun c ox oy =>
        let x := ox.getD false; let y := oy.getD false
        ((x && y) || (c && (x || y)), some (xor (xor x y) c)))
      (fun c => (if c then some true else none, none)) xs ys =
    bitsAddAux c xs ys := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [runTwoBit, bitsAddAux, opt2ToList]
    | cons y ys ihy =>
      rw [runTwoBit]; dsimp only; rw [ihy]; cases c <;> cases y <;> cases ys <;> simp [bitsAddAux]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      rw [runTwoBit]; dsimp only; rw [ihx]; cases c <;> cases x <;> cases xs <;> simp [bitsAddAux]
    | cons y ys => rw [runTwoBit, bitsAddAux]; dsimp only; rw [ihx]; rfl

private lemma pt_natAdd :
    PolyTimeGen (encPair encN encN) encN (fun p : ℕ × ℕ => p.1 + p.2) :=
  polyTimeGen_twoBit false
    (fun c ox oy =>
      let x := ox.getD false; let y := oy.getD false
      ((x && y) || (c && (x || y)), some (xor (xor x y) c)))
    (fun c => (if c then some true else none, none))
    (fun a b => by rw [runTwoBit_add, bitsAddAux_eq_add_bits])

private lemma pt_stripLeadingFalse :
    PolyTimeGen (id : List Bool → List Bool) id stripLeadingFalse :=
  polyTimeGen_fst2 false
    (fun seen b =>
      if seen then (true, some b, none)
      else if b then (true, some true, none)
      else (false, none, none))
    (fun _ => (none, none))
    (fun xs => by
      have htrue : ∀ ys : List Bool,
          runFST2 true
            (fun seen b => if seen then (true, some b, none)
              else if b then (true, some true, none) else (false, none, none))
            (fun _ => (none, none)) ys = ys := by
        intro ys; induction ys with
        | nil => rfl
        | cons y ys ih => simp [runFST2, opt2ToList, ih]
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        cases x
        · simpa [stripLeadingFalse, runFST2, opt2ToList] using ih
        · simp [stripLeadingFalse, runFST2, opt2ToList, htrue])

private lemma pt_stripTrailingFalse :
    PolyTimeGen (id : List Bool → List Bool) id stripTrailingFalse :=
  pt_congr
    (polyTimeGen_comp
      (polyTimeGen_comp (polyTimeGen_rawReverse (αΓ := Bool)) pt_stripLeadingFalse)
      (polyTimeGen_rawReverse (αΓ := Bool)))
    (fun _ => rfl)

private lemma runTwoBit_subRaw (br : Bool) (xs ys : List Bool) :
    runTwoBit br
      (fun br ox oy => match ox with
        | none => (br, none)
        | some x =>
            let y := oy.getD false
            (((!x) && (y || br)) || (y && br), some (xor (xor x y) br)))
      (fun _ => (none, none)) xs ys =
    bitsSubRaw br xs ys := by
  induction xs generalizing br ys with
  | nil =>
    induction ys generalizing br with
    | nil => simp [runTwoBit, bitsSubRaw, opt2ToList]
    | cons y ys ihy => rw [runTwoBit, bitsSubRaw]; dsimp only; rw [ihy]; rfl
  | cons x xs ihx =>
    cases ys with
    | nil =>
      rw [runTwoBit]; dsimp only; rw [ihx]; cases br <;> cases x <;> cases xs <;> simp [bitsSubRaw]
    | cons y ys => rw [runTwoBit, bitsSubRaw]; dsimp only; rw [ihx]; rfl

private lemma pt_natSub :
    PolyTimeGen (encPair encN encN) encN (fun p : ℕ × ℕ => p.1 - p.2) := by
  have hraw : PolyTimeGen (encPair encN encN) id
      (fun p : ℕ × ℕ => bitsSubRaw false p.1.bits p.2.bits) :=
    polyTimeGen_twoBit false
      (fun br ox oy => match ox with
        | none => (br, none)
        | some x =>
            let y := oy.getD false
            (((!x) && (y || br)) || (y && br), some (xor (xor x y) br)))
      (fun _ => (none, none))
      (fun a b => by rw [runTwoBit_subRaw]; rfl)
  have hstrip := polyTimeGen_comp hraw pt_stripTrailingFalse
  have hsub_bits := pt_cond pt_natLt (polyTimeGen_const (encPair encN encN) id []) hstrip
  have heq : ∀ p : ℕ × ℕ, encN (p.1 - p.2) =
      (if decide (p.1 < p.2) then []
       else stripTrailingFalse (bitsSubRaw false p.1.bits p.2.bits)) := by
    rintro ⟨a, b⟩
    by_cases h : a < b
    · simp only [h, decide_true, ↓reduceIte, Nat.sub_eq_zero_of_le (le_of_lt h)]; rfl
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (stripTrailingFalse_bitsSubRaw_bits (not_lt.mp h)).symm
  obtain ⟨M, hfin⟩ := hsub_bits
  refine ⟨{
    tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun p => by
      have h := M.outputsFun p; dsimp only [id, Function.comp_apply] at h
      rwa [← heq p] at h
  }, hfin⟩

private lemma pt_natDouble : PolyTimeGen encN encN (fun n : ℕ => 2 * n) :=
  polyTimeGen_fst2 false
    (fun started b => if started then (true, some b, none) else (true, some false, some b))
    (fun _ => (none, none))
    (fun n => by
      have htrue : ∀ ys : List Bool,
          runFST2 true
            (fun started b => if started then (true, some b, none) else (true, some false, some b))
            (fun _ => (none, none)) ys = ys := by
        intro ys; induction ys with
        | nil => rfl
        | cons y ys ih => simp [runFST2, opt2ToList, ih]
      cases n with
      | zero => simp [runFST2, opt2ToList]
      | succ m =>
        have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
        have hbits : (2 * (m + 1)).bits = false :: (m + 1).bits := by
          have hbit : 2 * (m + 1) = Nat.bit false (m + 1) := by simp
          rw [hbit, Nat.bits_append_bit _ _ (fun h0 => absurd h0 hne)]
        have hcons : (m + 1).bits ≠ [] := by
          intro h0; have := lt_two_pow_bits_length (m + 1); rw [h0] at this; simp at this
        cases hb : (m + 1).bits with
        | nil => exact absurd hb hcons
        | cons b bs =>
          simp only [hbits, hb, runFST2, Bool.false_eq_true, ↓reduceIte, opt2ToList,
            List.cons_append, List.nil_append, htrue])

private lemma pt_natToBitsList :
    PolyTimeGen encN (encList encBool) (fun n : ℕ => n.bits) :=
  polyTimeGen_fst2 ()
    (fun _ b => ((), some (some b), some none))
    (fun _ => (none, none))
    (fun n => by rw [runFST2_stateless]; simp [encList, opt2ToList])

private lemma pt_natMul :
    PolyTimeGen (encPair encN encN) encN (fun p : ℕ × ℕ => p.1 * p.2) := by
  let es := encPair encN encN
  let stepFn : (ℕ × ℕ) × Bool → ℕ × ℕ :=
    fun ((b, acc), bit) => (b, if bit then 2 * acc + b else 2 * acc)
  have hstep : PolyTimeGen (encPair es encBool) es stepFn := by
    have hB : PolyTimeGen (encPair es encBool) encN (fun s => s.1.1) :=
      polyTimeGen_comp (polyTimeGen_fst es encBool) (polyTimeGen_fst encN encN)
    have hAcc : PolyTimeGen (encPair es encBool) encN (fun s => s.1.2) :=
      polyTimeGen_comp (polyTimeGen_fst es encBool) (polyTimeGen_snd encN encN)
    have hBit : PolyTimeGen (encPair es encBool) encBool (fun s => s.2) :=
      polyTimeGen_snd es encBool
    have h2Acc : PolyTimeGen (encPair es encBool) encN (fun s => 2 * s.1.2) :=
      polyTimeGen_comp hAcc pt_natDouble
    have h2AccB : PolyTimeGen (encPair es encBool) encN (fun s => 2 * s.1.2 + s.1.1) :=
      polyTimeGen_comp (pt_pair h2Acc hB) pt_natAdd
    exact pt_congr (pt_pair hB (pt_cond hBit h2AccB h2Acc)) (fun ⟨⟨_, _⟩, _⟩ => rfl)
  have hinv_le : ∀ (l : List Bool) (b acc : ℕ),
      (l.foldl (fun s x => stepFn (s, x)) (b, acc)).1 = b ∧
      (l.foldl (fun s x => stepFn (s, x)) (b, acc)).2 ≤ (acc + b) * 2 ^ l.length := by
    intro l; induction l with
    | nil => intro b acc; simp
    | cons bit l ih =>
      intro b acc
      simp only [List.foldl_cons, stepFn, List.length_cons, pow_succ]
      have ⟨h1, h2⟩ := ih b (if bit then 2 * acc + b else 2 * acc)
      refine ⟨h1, h2.trans ?_⟩
      calc ((if bit then 2 * acc + b else 2 * acc) + b) * 2 ^ l.length
          ≤ (2 * (acc + b)) * 2 ^ l.length :=
            Nat.mul_le_mul_right _ (by cases bit <;> (simp; omega))
        _ = (acc + b) * (2 ^ l.length * 2) := by ring
  let B : Polynomial ℕ := C 2 * X + C 4
  have hfold := polyTimeGen_foldl hstep B fun ⟨b, acc⟩ xs pfx hpfx => by
    have ⟨h1, h2⟩ := hinv_le pfx b acc
    have hlt : (pfx.foldl (fun s x => stepFn (s, x)) (b, acc)).2 <
        2 ^ (acc.bits.length + b.bits.length + 1 + pfx.length) := by
      have ha := lt_two_pow_bits_length acc
      have hb := lt_two_pow_bits_length b
      have hsum : acc + b < 2 ^ (acc.bits.length + b.bits.length + 1) := by
        have h1' : 2 ^ acc.bits.length ≤ 2 ^ (acc.bits.length + b.bits.length) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
        have h2' : 2 ^ b.bits.length ≤ 2 ^ (acc.bits.length + b.bits.length) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
        rw [pow_succ]; omega
      calc (pfx.foldl (fun s x => stepFn (s, x)) (b, acc)).2
          ≤ (acc + b) * 2 ^ pfx.length := h2
        _ < 2 ^ (acc.bits.length + b.bits.length + 1) * 2 ^ pfx.length :=
            Nat.mul_lt_mul_of_pos_right hsum (by positivity)
        _ = 2 ^ (acc.bits.length + b.bits.length + 1 + pfx.length) := by rw [← pow_add]
    have hbits_le := bits_length_le_of_lt_two_pow hlt
    have hpfx_len : pfx.length ≤ (encList encBool xs).length :=
      (length_le_encList encBool pfx).trans (prefix_encList_length_le encBool hpfx)
    have hpair_eq : pfx.foldl (fun s x => stepFn (s, x)) (b, acc) =
        (b, (pfx.foldl (fun s x => stepFn (s, x)) (b, acc)).2) := Prod.ext h1 rfl
    rw [hpair_eq]
    simp only [es, encPair_length, B, eval_add, eval_mul, eval_C, eval_X]
    dsimp only [encN]
    omega
  have hPrep : PolyTimeGen (encPair encN encN) (encPair es (encList encBool))
      (fun p : ℕ × ℕ => ((p.2, 0), p.1.bits.reverse)) :=
    pt_pair
      (pt_pair (polyTimeGen_snd encN encN) (polyTimeGen_const (encPair encN encN) encN 0))
      (polyTimeGen_comp (polyTimeGen_comp (polyTimeGen_fst encN encN) pt_natToBitsList)
        (pt_listReverse encBool))
  have hRun := polyTimeGen_comp (polyTimeGen_comp hPrep hfold) (polyTimeGen_snd encN encN)
  refine pt_congr hRun fun ⟨a, b⟩ => ?_
  dsimp only [Function.comp_apply]
  suffices ∀ (n acc : ℕ),
      (n.bits.reverse.foldl (fun s x => stepFn (s, x)) (b, acc)).2 =
        acc * 2 ^ n.bits.length + n * b by
    simpa using this a 0
  intro n; induction n using Nat.binaryRec with
  | zero => intro acc; simp
  | bit bit n ih =>
    intro acc
    by_cases h : n = 0 ∧ bit = false
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [Nat.bits_append_bit n bit (fun hn => by
        cases bit with
        | false => exact absurd ⟨hn, rfl⟩ h
        | true => rfl)]
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.length_cons, pow_succ]
      have hfst := (hinv_le n.bits.reverse b acc).1
      have hpair : n.bits.reverse.foldl (fun s x => stepFn (s, x)) (b, acc) =
          (b, (n.bits.reverse.foldl (fun s x => stepFn (s, x)) (b, acc)).2) := Prod.ext hfst rfl
      rw [hpair]; simp only [stepFn, ih acc]
      cases bit <;> (simp; ring)

private lemma pt_natPow2Unary :
    PolyTimeGen (encList encUnit) encN (fun xs : List Unit => 2 ^ xs.length) :=
  polyTimeGen_fst2 ()
    (fun _ _ => ((), some false, none))
    (fun _ => (some true, none))
    (fun xs => by
      rw [runFST2_stateless]
      have hbits : ∀ k : ℕ, (2 ^ k).bits = List.replicate k false ++ [true] := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          have h2 : 2 ^ (k + 1) = Nat.bit false (2 ^ k) := by rw [pow_succ', Nat.bit_false]
          rw [h2, Nat.bits_append_bit _ _
            (fun h0 => absurd h0 (pow_ne_zero k (by decide : (2 : ℕ) ≠ 0))),
            ih, List.replicate_succ]; rfl
      dsimp only [encN]
      rw [hbits xs.length]
      induction xs with
      | nil => simp [encList, opt2ToList]
      | cons u xs ih =>
        rw [encList_cons]
        simpa [opt2ToList, List.replicate_succ] using ih)

/-! ### Binary `ℤ` arithmetic -/

private lemma pt_zToPair : PolyTimeGen encZ (encPair encBool encN) zToPair := by
  obtain ⟨M, hfin⟩ := polyTimeGen_id (encPair encBool encN)
  exact ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
           time := M.time, outputsFun := fun z => M.outputsFun (zToPair z) }, hfin⟩

private lemma pt_pairToZ : PolyTimeGen (encPair encBool encN) encZ pairToZ := by
  have hEq0 : PolyTimeGen (encPair encBool encN) encBool (fun p : Bool × ℕ => decide (p.2 = 0)) :=
    polyTimeGen_comp
      (pt_pair (polyTimeGen_snd encBool encN) (polyTimeGen_const (encPair encBool encN) encN 0))
      pt_natEq
  have hSgn := pt_cond hEq0 (polyTimeGen_const (encPair encBool encN) encBool false)
    (polyTimeGen_fst encBool encN)
  obtain ⟨M, hfin⟩ := pt_pair hSgn (polyTimeGen_snd encBool encN)
  refine ⟨{
    tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun p => by
      have h := M.outputsFun p
      have hz : zToPair (pairToZ p) = (if decide (p.2 = 0) then false else p.1, p.2) := by
        rcases p with ⟨s, n⟩
        rw [zToPair_pairToZ]; by_cases hn : n = 0 <;> simp [hn]
      simpa only [encZ, hz] using h
  }, hfin⟩

private lemma pt_intOfNat : PolyTimeGen encN encZ (fun n : ℕ => (n : ℤ)) :=
  pt_congr
    (polyTimeGen_comp (pt_pair (polyTimeGen_const encN encBool false) (polyTimeGen_id encN))
      pt_pairToZ)
    (fun _ => rfl)

private lemma pt_intNeg : PolyTimeGen encZ encZ (fun z : ℤ => -z) :=
  pt_congr
    (polyTimeGen_comp (polyTimeGen_comp pt_zToPair (polyTimeGen_mapFst (ec := encN) pt_boolNot))
      pt_pairToZ)
    (fun z => by
      dsimp only [Function.comp_apply, zToPair, pairToZ]
      by_cases h : z < 0
      · simp only [h, decide_true, Bool.not_true]
        have := Int.ofNat_natAbs_of_nonpos (le_of_lt h); omega
      · simp only [h, decide_false, Bool.not_false]
        have := Int.natAbs_of_nonneg (not_lt.mp h); omega)

private lemma pt_zSgn : PolyTimeGen encZ encBool (fun z => (zToPair z).1) :=
  pt_congr (polyTimeGen_comp pt_zToPair (polyTimeGen_fst encBool encN)) (fun _ => rfl)

private lemma pt_zMag : PolyTimeGen encZ encN (fun z => (zToPair z).2) :=
  pt_congr (polyTimeGen_comp pt_zToPair (polyTimeGen_snd encBool encN)) (fun _ => rfl)

private lemma pt_intEqZero : PolyTimeGen encZ encBool (fun z : ℤ => decide (z = 0)) :=
  pt_congr
    (polyTimeGen_comp (pt_pair pt_zMag (polyTimeGen_const encZ encN 0)) pt_natEq)
    (fun z => by by_cases h : z = 0 <;> simp [zToPair, h, Int.natAbs_eq_zero])

private lemma pt_intMul : PolyTimeGen (encPair encZ encZ) encZ (fun p : ℤ × ℤ => p.1 * p.2) := by
  have hS1 := polyTimeGen_comp (polyTimeGen_fst encZ encZ) pt_zSgn
  have hS2 := polyTimeGen_comp (polyTimeGen_snd encZ encZ) pt_zSgn
  have hN1 := polyTimeGen_comp (polyTimeGen_fst encZ encZ) pt_zMag
  have hN2 := polyTimeGen_comp (polyTimeGen_snd encZ encZ) pt_zMag
  have hRes := polyTimeGen_comp
    (pt_pair (polyTimeGen_comp (pt_pair hS1 hS2) (pt_boolBinOp xor))
      (polyTimeGen_comp (pt_pair hN1 hN2) pt_natMul))
    pt_pairToZ
  refine pt_congr hRes fun ⟨a, b⟩ => ?_
  dsimp only [Function.comp_apply, zToPair, pairToZ]
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · simp only [ha, hb, decide_true, bne_self_eq_false]
    have h1 := Int.ofNat_natAbs_of_nonpos (le_of_lt ha)
    have h2 := Int.ofNat_natAbs_of_nonpos (le_of_lt hb); rw [Nat.cast_mul, h1, h2]; ring
  · simp only [ha, hb, decide_true, decide_false, Bool.true_xor, Bool.not_false]
    have h1 := Int.ofNat_natAbs_of_nonpos (le_of_lt ha)
    have h2 := Int.natAbs_of_nonneg (not_lt.mp hb); rw [Nat.cast_mul, h1, h2]; ring
  · simp only [ha, hb, decide_false, decide_true, Bool.false_xor]
    have h1 := Int.natAbs_of_nonneg (not_lt.mp ha)
    have h2 := Int.ofNat_natAbs_of_nonpos (le_of_lt hb); rw [Nat.cast_mul, h1, h2]; ring
  · simp only [ha, hb, decide_false, bne_self_eq_false]
    have h1 := Int.natAbs_of_nonneg (not_lt.mp ha)
    have h2 := Int.natAbs_of_nonneg (not_lt.mp hb); rw [Nat.cast_mul, h1, h2]

private lemma pt_intAdd : PolyTimeGen (encPair encZ encZ) encZ (fun p : ℤ × ℤ => p.1 + p.2) := by
  have hS1 := polyTimeGen_comp (polyTimeGen_fst encZ encZ) pt_zSgn
  have hS2 := polyTimeGen_comp (polyTimeGen_snd encZ encZ) pt_zSgn
  have hN1 := polyTimeGen_comp (polyTimeGen_fst encZ encZ) pt_zMag
  have hN2 := polyTimeGen_comp (polyTimeGen_snd encZ encZ) pt_zMag
  have hSameSgn := polyTimeGen_comp (pt_pair hS1 hS2) (pt_boolBinOp (· == ·))
  have hLt := polyTimeGen_comp (pt_pair hN1 hN2) pt_natLt
  have hSum := polyTimeGen_comp (pt_pair hN1 hN2) pt_natAdd
  have hSub12 := polyTimeGen_comp (pt_pair hN1 hN2) pt_natSub
  have hSub21 := polyTimeGen_comp (pt_pair hN2 hN1) pt_natSub
  have hDiff := pt_cond hLt (pt_pair hS2 hSub21) (pt_pair hS1 hSub12)
  have hRes := polyTimeGen_comp (pt_cond hSameSgn (pt_pair hS1 hSum) hDiff) pt_pairToZ
  refine pt_congr hRes fun ⟨a, b⟩ => ?_
  dsimp only [Function.comp_apply, zToPair]
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · simp only [ha, hb, decide_true, beq_self_eq_true, ↓reduceIte, pairToZ]
    have h1 := Int.ofNat_natAbs_of_nonpos (le_of_lt ha)
    have h2 := Int.ofNat_natAbs_of_nonpos (le_of_lt hb); omega
  · have h1 := Int.ofNat_natAbs_of_nonpos (le_of_lt ha)
    have h2 := Int.natAbs_of_nonneg (not_lt.mp hb)
    by_cases hlt : a.natAbs < b.natAbs <;> (simp [ha, hb, hlt, pairToZ]; omega)
  · have h1 := Int.natAbs_of_nonneg (not_lt.mp ha)
    have h2 := Int.ofNat_natAbs_of_nonpos (le_of_lt hb)
    by_cases hlt : a.natAbs < b.natAbs <;> (simp [ha, hb, hlt, pairToZ]; omega)
  · simp only [ha, hb, decide_false, beq_self_eq_true, ↓reduceIte, pairToZ]
    have h1 := Int.natAbs_of_nonneg (not_lt.mp ha)
    have h2 := Int.natAbs_of_nonneg (not_lt.mp hb); omega

private lemma pt_intSub : PolyTimeGen (encPair encZ encZ) encZ (fun p : ℤ × ℤ => p.1 - p.2) :=
  pt_congr (polyTimeGen_comp (pt_mapSnd pt_intNeg) pt_intAdd)
    (fun ⟨_, _⟩ => by simp [sub_eq_add_neg])

private lemma pt_intLe :
    PolyTimeGen (encPair encZ encZ) encBool (fun p : ℤ × ℤ => decide (p.1 ≤ p.2)) := by
  have hS1 := polyTimeGen_comp (polyTimeGen_fst encZ encZ) pt_zSgn
  have hS2 := polyTimeGen_comp (polyTimeGen_snd encZ encZ) pt_zSgn
  have hN1 := polyTimeGen_comp (polyTimeGen_fst encZ encZ) pt_zMag
  have hN2 := polyTimeGen_comp (polyTimeGen_snd encZ encZ) pt_zMag
  have hLe12 := polyTimeGen_comp (pt_pair hN1 hN2) pt_natLe
  have hLe21 := polyTimeGen_comp (pt_pair hN2 hN1) pt_natLe
  have hRes := pt_cond hS1
    (pt_cond hS2 hLe21 (polyTimeGen_const (encPair encZ encZ) encBool true))
    (pt_cond hS2 (polyTimeGen_const (encPair encZ encZ) encBool false) hLe12)
  refine pt_congr hRes fun ⟨a, b⟩ => ?_
  dsimp only [Function.comp_apply, zToPair]
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · simp only [ha, hb, decide_true, ↓reduceIte, decide_eq_decide]
    have h1 := Int.ofNat_natAbs_of_nonpos (le_of_lt ha)
    have h2 := Int.ofNat_natAbs_of_nonpos (le_of_lt hb); omega
  · simp only [ha, hb, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    symm; exact decide_eq_true (by omega)
  · simp only [ha, hb, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
    symm; exact decide_eq_false (by omega)
  · simp only [ha, hb, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_decide]
    have h1 := Int.natAbs_of_nonneg (not_lt.mp ha)
    have h2 := Int.natAbs_of_nonneg (not_lt.mp hb); omega

/-! ### Higher-level List helpers (`listSeqOpt`, `listChunk3`, `listLen`, `listZip`) -/

private def listSeqOpt {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some a :: xs => (listSeqOpt xs).map (a :: ·)

private lemma listSeqOpt_eq_some_iff {α : Type} (xs : List (Option α)) (ys : List α) :
    listSeqOpt xs = some ys ↔ xs = ys.map some := by
  induction xs generalizing ys with
  | nil =>
    simp only [listSeqOpt, Option.some.injEq]
    constructor
    · intro h; subst h; rfl
    · intro h; cases ys <;> simp at h ⊢
  | cons x xs ih =>
    cases x with
    | none =>
      simp only [listSeqOpt, reduceCtorEq, false_iff]
      intro h; cases ys <;> simp at h
    | some a =>
      simp only [listSeqOpt, Option.map_eq_some_iff]
      constructor
      · rintro ⟨ys', hys', rfl⟩
        simp [(ih ys').mp hys']
      · intro h
        cases ys with
        | nil => simp at h
        | cons b bs =>
          simp only [List.map_cons, List.cons.injEq, Option.some.injEq] at h
          rcases h with ⟨rfl, hbs⟩
          exact ⟨bs, (ih bs).mpr hbs, rfl⟩

private lemma pt_listSeqOpt {α αΓ : Type} [Fintype αΓ] [Inhabited αΓ] (ea : α → List αΓ) :
    PolyTimeGen (encList (encOpt ea)) (encOpt (encList ea)) listSeqOpt := by
  have hall : PolyTimeGen (encList (encOpt ea)) encBool (fun xs => xs.all Option.isSome) :=
    pt_congr (polyTimeGen_comp (pt_listMap (pt_optIsSome ea)) pt_listAll)
      (fun xs => by induction xs with | nil => rfl | cons x xs _ => simp)
  have hraw : PolyTimeGen (encList (encOpt ea)) (encList ea) (fun xs => xs.filterMap id) :=
    polyTimeGen_fst2 false
      (fun inSome x => match inSome, x with
        | false, some none => (true, none, none)
        | false, none => (false, none, none)
        | _, some (some a) => (true, some (some a), none)
        | true, none => (false, some none, none)
        | true, some none => (true, none, none))
      (fun _ => (none, none))
      (fun xs => by
        let st : Bool → Option (Option αΓ) → Bool × Option (Option αΓ) × Option (Option αΓ) :=
          fun inSome x => match inSome, x with
            | false, some none => (true, none, none)
            | false, none => (false, none, none)
            | _, some (some a) => (true, some (some a), none)
            | true, none => (false, some none, none)
            | true, some none => (true, none, none)
        have hElem : ∀ (as : List αΓ) (rest : List (Option (Option αΓ))),
            runFST2 true st (fun _ => (none, none))
              (as.map (fun a => some (some a)) ++ none :: rest) =
            as.map some ++ none :: runFST2 false st (fun _ => (none, none)) rest := by
          intro as rest; induction as with
          | nil => simp [runFST2, st, opt2ToList]
          | cons a as ih => simp [runFST2, st, opt2ToList, ih]
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          cases x with
          | none =>
            change encList ea (xs.filterMap id) =
              runFST2 false st (fun _ => (none, none)) (encList (encOpt ea) (none :: xs))
            rw [encList_cons, encOpt]
            simpa [runFST2, st, opt2ToList] using ih
          | some a =>
            change encList ea (a :: xs.filterMap id) =
              runFST2 false st (fun _ => (none, none)) (encList (encOpt ea) (some a :: xs))
            rw [encList_cons, encList_cons, encOpt]
            simp only [List.map_cons, List.map_map, List.cons_append, List.append_assoc,
              Function.comp_def, runFST2, st, opt2ToList, List.nil_append]
            rw [hElem (ea a) (encList (encOpt ea) xs), ← ih])
  have hcond := pt_cond hall (polyTimeGen_comp hraw (pt_optSome (encList ea)))
    (polyTimeGen_const (encList (encOpt ea)) (encOpt (encList ea)) none)
  refine pt_congr hcond fun xs => ?_
  dsimp only [Function.comp_apply]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => simp [listSeqOpt]
    | some a =>
      simp only [List.all_cons, Option.isSome_some, Bool.true_and, List.filterMap_cons, id_eq,
        listSeqOpt]
      cases h : xs.all Option.isSome
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at ih ⊢; rw [← ih]; rfl
      · simp only [h, ↓reduceIte] at ih ⊢; rw [← ih]; rfl

private def listChunk3 {α : Type} : List α → Option (List (α × α × α))
  | [] => some []
  | a :: b :: c :: rest => (listChunk3 rest).map ((a, b, c) :: ·)
  | _ => none

private lemma listChunk3_eq_some_iff {α : Type} (xs : List α) (ts : List (α × α × α)) :
    listChunk3 xs = some ts ↔ xs = ts.flatMap (fun t => [t.1, t.2.1, t.2.2]) := by
  constructor
  · intro h
    match xs with
    | [] => simp [listChunk3] at h; subst h; rfl
    | [_] => simp [listChunk3] at h
    | [_, _] => simp [listChunk3] at h
    | a :: b :: c :: rest =>
      simp only [listChunk3, Option.map_eq_some_iff] at h
      rcases h with ⟨ts', hts', rfl⟩
      have hrest := (listChunk3_eq_some_iff rest ts').mp hts'
      simp [List.flatMap_cons, hrest]
  · intro h
    subst h
    induction ts with
    | nil => rfl
    | cons t ts ih => simp [List.flatMap_cons, listChunk3, ih]

private lemma pt_listChunk3 {α αΓ : Type} [Fintype αΓ] [Inhabited αΓ] (ea : α → List αΓ) :
    PolyTimeGen (encList ea) (encOpt (encList (encPair ea (encPair ea ea)))) listChunk3 := by
  let OutΓ := Option (Option (αΓ ⊕ Option (αΓ ⊕ αΓ)))
  let stMod : Fin 3 → Option αΓ → Fin 3 × Option Bool × Option Bool := fun q x =>
    match x with
    | some _ => (q, none, none)
    | none => (if q = 0 then 1 else if q = 1 then 2 else 0, none, none)
  have hMod3 : PolyTimeGen (encList ea) encBool (fun xs => decide (xs.length % 3 = 0)) :=
    polyTimeGen_fst2 (0 : Fin 3) stMod (fun q => (some (decide (q = 0)), none)) (fun xs => by
      have hskip : ∀ (q : Fin 3) (as : List αΓ) (rest : List (Option αΓ)),
          runFST2 q stMod (fun q => (some (decide (q = 0)), none)) (as.map some ++ rest) =
          runFST2 q stMod (fun q => (some (decide (q = 0)), none)) rest := by
        intro q as rest; induction as with
        | nil => rfl
        | cons _ _ ih => simpa [runFST2, stMod, opt2ToList] using ih
      suffices ∀ (xs : List α) (q : Fin 3),
          [decide ((q.val + xs.length) % 3 = 0)] =
          runFST2 q stMod (fun q => (some (decide (q = 0)), none)) (encList ea xs) by
        simpa using this xs 0
      intro xs; induction xs with
      | nil => intro q; fin_cases q <;> rfl
      | cons x xs ih =>
        intro q
        rw [encList_cons, List.append_assoc, List.singleton_append, hskip]
        simp only [runFST2, stMod, opt2ToList, List.nil_append, ← ih, List.length_cons]
        fin_cases q <;> simp [decide_eq_decide] <;> omega)
  let stCh : Fin 3 → Option αΓ → Fin 3 × Option OutΓ × Option OutΓ := fun q x =>
    match q, x with
    | 0, some a => (0, some (some (some (.inl a))), none)
    | 0, none => (1, some (some none), none)
    | 1, some b => (1, some (some (some (.inr (some (.inl b))))), none)
    | 1, none => (2, some (some (some (.inr none))), none)
    | 2, some c => (2, some (some (some (.inr (some (.inr c))))), none)
    | 2, none => (0, some none, none)
  let rawFn : List α → List OutΓ := fun xs => runFST2 0 stCh (fun _ => (none, none)) (encList ea xs)
  have hRaw : PolyTimeGen (encList ea) id rawFn :=
    polyTimeGen_fst2 (0 : Fin 3) stCh (fun _ => (none, none)) (fun _ => rfl)
  have hCond := pt_cond hMod3 (polyTimeGen_comp hRaw (pt_optSome id))
    (polyTimeGen_const (encList ea) (encOpt id) none)
  have hRawSpec : ∀ ts : List (α × α × α),
      rawFn (ts.flatMap fun t => [t.1, t.2.1, t.2.2]) =
      encList (encPair ea (encPair ea ea)) ts := by
    have h0 : ∀ (as : List αΓ) (rest : List (Option αΓ)),
        runFST2 (0 : Fin 3) stCh (fun _ => (none, none)) (as.map some ++ none :: rest) =
        as.map (fun a => some (some (.inl a))) ++ some none ::
          runFST2 1 stCh (fun _ => (none, none)) rest := by
      intro as rest; induction as with
      | nil => simp [runFST2, stCh, opt2ToList]
      | cons a as ih => simp [runFST2, stCh, opt2ToList, ih]
    have h1 : ∀ (bs : List αΓ) (rest : List (Option αΓ)),
        runFST2 (1 : Fin 3) stCh (fun _ => (none, none)) (bs.map some ++ none :: rest) =
        bs.map (fun b => some (some (.inr (some (.inl b))))) ++ some (some (.inr none)) ::
          runFST2 2 stCh (fun _ => (none, none)) rest := by
      intro bs rest; induction bs with
      | nil => simp [runFST2, stCh, opt2ToList]
      | cons b bs ih => simp [runFST2, stCh, opt2ToList, ih]
    have h2 : ∀ (cs : List αΓ) (rest : List (Option αΓ)),
        runFST2 (2 : Fin 3) stCh (fun _ => (none, none)) (cs.map some ++ none :: rest) =
        cs.map (fun c => some (some (.inr (some (.inr c))))) ++ none ::
          runFST2 0 stCh (fun _ => (none, none)) rest := by
      intro cs rest; induction cs with
      | nil => simp [runFST2, stCh, opt2ToList]
      | cons c cs ih => simp [runFST2, stCh, opt2ToList, ih]
    intro ts; induction ts with
    | nil => rfl
    | cons t ts ih =>
      rcases t with ⟨a, b, c⟩
      change runFST2 0 stCh (fun _ => (none, none))
        (encList ea (a :: b :: c :: ts.flatMap fun t => [t.1, t.2.1, t.2.2])) =
        encList (encPair ea (encPair ea ea)) ((a, b, c) :: ts)
      rw [encList_cons, encList_cons, encList_cons, encList_cons]
      simp only [List.append_assoc, List.singleton_append]
      dsimp only [rawFn] at ih
      rw [h0, h1, h2, ih]
      simp [encPair, List.map_append, List.map_map, Function.comp_def, List.append_assoc]
  have hModEq : ∀ xs : List α,
      encOpt id (if decide (xs.length % 3 = 0) then some (rawFn xs) else none) =
      encOpt (encList (encPair ea (encPair ea ea))) (listChunk3 xs) := by
    intro xs
    cases hc : listChunk3 xs with
    | none =>
      have hne : xs.length % 3 ≠ 0 := by
        intro h0
        have hex : ∃ ts, listChunk3 xs = some ts := by
          have : ∀ (k : ℕ) (l : List α), l.length = 3 * k → ∃ ts, listChunk3 l = some ts := by
            intro k; induction k with
            | zero => intro l hl; cases l with | nil => exact ⟨[], rfl⟩ | cons _ _ => simp at hl
            | succ k ih =>
              intro l hl
              match l with
              | a :: b :: c :: r =>
                obtain ⟨ts, hts⟩ := ih r (by simp at hl; omega)
                exact ⟨(a, b, c) :: ts, by simp [listChunk3, hts]⟩
              | [] | [_] | [_, _] => simp at hl; try omega
          exact this (xs.length / 3) xs (by omega)
        rcases hex with ⟨ts, hts⟩; rw [hts] at hc; cases hc
      simp [hne, encOpt]
    | some ts =>
      have hfm := (listChunk3_eq_some_iff xs ts).mp hc
      have hlen : xs.length % 3 = 0 := by
        rw [hfm]
        have : (ts.flatMap fun t => [t.1, t.2.1, t.2.2]).length = 3 * ts.length := by
          induction ts with | nil => rfl | cons _ _ _ => simp; omega
        omega
      simp only [hlen, decide_true, ↓reduceIte, encOpt, id]
      rw [hfm, hRawSpec ts]
  obtain ⟨M, hfin⟩ := hCond
  refine ⟨{
    tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun xs => by
      have h := M.outputsFun xs; dsimp only [Function.comp_apply] at h
      rwa [hModEq xs] at h
  }, hfin⟩

private lemma pt_listToUnary {α αΓ : Type} [Fintype αΓ] [Inhabited αΓ] (ea : α → List αΓ) :
    PolyTimeGen (encList ea) (encList encUnit) (fun xs => List.replicate xs.length ()) :=
  polyTimeGen_fst2 ()
    (fun _ x => match x with | some _ => ((), none, none) | none => ((), some none, none))
    (fun _ => (none, none))
    (fun xs => by
      rw [runFST2_stateless]
      induction xs with
      | nil => simp [encList, opt2ToList]
      | cons x xs ih =>
        rw [encList_cons, List.length_cons, List.replicate_succ, encList_cons]
        simp only [List.flatMap_append, List.flatMap_map, List.flatMap_cons, List.flatMap_nil,
          opt2ToList, List.append_nil] at ih ⊢
        have hzero : (ea x).flatMap (fun _ => ([] : List (Option Unit))) = [] := by
          induction (ea x) with | nil => rfl | cons _ _ h => simp [h]
        rw [hzero, List.nil_append, ih]; rfl)

private lemma pt_listLen {α αΓ : Type} [Fintype αΓ] [Inhabited αΓ] (ea : α → List αΓ) :
    PolyTimeGen (encList ea) encN List.length := by
  have hstep : PolyTimeGen (encPair encN ea) encN (fun p : ℕ × α => p.1 + 1) :=
    pt_congr
      (polyTimeGen_comp
        (pt_pair (polyTimeGen_fst encN ea) (polyTimeGen_const (encPair encN ea) encN 1))
        pt_natAdd)
      (fun _ => rfl)
  have hfold := polyTimeGen_foldl hstep (X + C 2) fun s0 xs pfx hpfx => by
    have hinv : ∀ (l : List α) (n : ℕ), l.foldl (fun a _ => a + 1) n = n + l.length := by
      intro l; induction l with | nil => intro n; simp | cons _ _ ih => intro n; simp [ih]; omega
    rw [hinv pfx s0]
    have hlt : s0 + pfx.length < 2 ^ (s0.bits.length + pfx.length + 1) := by
      have hs0 := lt_two_pow_bits_length s0
      have hp : pfx.length < 2 ^ pfx.length := Nat.lt_two_pow_self
      have h1 : 2 ^ s0.bits.length ≤ 2 ^ (s0.bits.length + pfx.length) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
      have h2 : 2 ^ pfx.length ≤ 2 ^ (s0.bits.length + pfx.length) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
      rw [pow_succ]; omega
    have hb := bits_length_le_of_lt_two_pow hlt
    have hpfx_len : pfx.length ≤ (encList ea xs).length :=
      (length_le_encList ea pfx).trans (prefix_encList_length_le ea hpfx)
    simp only [eval_add, eval_X, eval_C]; dsimp only [encN]; omega
  have hRun := polyTimeGen_comp
    (pt_pair (polyTimeGen_const (encList ea) encN 0) (polyTimeGen_id (encList ea))) hfold
  refine pt_congr hRun fun xs => ?_
  dsimp only [Function.comp_apply, id_eq]
  suffices ∀ (l : List α) (n : ℕ), l.foldl (fun a _ => a + 1) n = n + l.length by
    simp [this xs 0]
  intro l; induction l with | nil => intro n; simp | cons _ _ ih => intro n; simp [ih]; omega

private lemma pt_listZip {α β αΓ βΓ : Type}
    [Fintype αΓ] [Inhabited αΓ] [Fintype βΓ] [Inhabited βΓ] [Inhabited β]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    PolyTimeGen (encPair (encList ea) (encList eb)) (encList (encPair ea eb))
      (fun p => p.1.zip p.2) := by
  let es := encPair (encList eb) (encList (encPair ea eb))
  let stepFn : (List β × List (α × β)) × α → List β × List (α × β) :=
    fun ((ys, acc), x) => match ys with | [] => ([], acc) | y :: ys' => (ys', (x, y) :: acc)
  have hstep : PolyTimeGen (encPair es ea) es stepFn := by
    have hYs : PolyTimeGen (encPair es ea) (encList eb) (fun s => s.1.1) :=
      polyTimeGen_comp (polyTimeGen_fst es ea)
        (polyTimeGen_fst (encList eb) (encList (encPair ea eb)))
    have hAcc : PolyTimeGen (encPair es ea) (encList (encPair ea eb)) (fun s => s.1.2) :=
      polyTimeGen_comp (polyTimeGen_fst es ea)
        (polyTimeGen_snd (encList eb) (encList (encPair ea eb)))
    have hX : PolyTimeGen (encPair es ea) ea (fun s => s.2) := polyTimeGen_snd es ea
    have hPop := polyTimeGen_comp hYs (pt_listPopHead eb)
    have hHas := polyTimeGen_comp hPop (pt_optIsSome (encPair eb (encList eb)))
    have hPairDef := polyTimeGen_comp
      (pt_pair hPop (polyTimeGen_const (encPair es ea) (encPair eb (encList eb)) (default, [])))
      (pt_optGetD (encPair eb (encList eb)))
    have hY := polyTimeGen_comp hPairDef (polyTimeGen_fst eb (encList eb))
    have hYs' := polyTimeGen_comp hPairDef (polyTimeGen_snd eb (encList eb))
    have hNewAcc := polyTimeGen_comp (pt_pair (pt_pair hX hY) hAcc) (pt_listCons (encPair ea eb))
    have hRes := pt_cond hHas (pt_pair hYs' hNewAcc) (pt_pair hYs hAcc)
    refine pt_congr hRes fun ⟨⟨ys, acc⟩, x⟩ => ?_
    cases ys <;> rfl
  have hinv_len : ∀ (l : List α) (ys : List β) (acc : List (α × β)),
      (es (l.foldl (fun s x => stepFn (s, x)) (ys, acc))).length ≤
      (es (ys, acc)).length + 2 * (encList ea l).length := by
    intro l; induction l with
    | nil => intro ys acc; simp
    | cons x l ih =>
      intro ys acc
      simp only [List.foldl_cons, stepFn]
      cases ys with
      | nil =>
        refine (ih [] acc).trans ?_
        rw [encList_cons]; simp only [List.length_append, List.length_map, List.length_singleton]
        omega
      | cons y ys' =>
        refine (ih ys' ((x, y) :: acc)).trans ?_
        simp only [es, encPair_length, encList_cons, List.length_append, List.length_map,
          List.length_singleton]
        omega
  have hfold := polyTimeGen_foldl hstep (C 3 * X + C 2) fun ⟨ys, acc⟩ xs pfx hpfx => by
    have h1 := hinv_len pfx ys acc
    have h2 := prefix_encList_length_le ea hpfx
    simp only [eval_add, eval_mul, eval_C, eval_X]; omega
  have hPrep : PolyTimeGen (encPair (encList ea) (encList eb)) (encPair es (encList ea))
      (fun p => ((p.2, ([] : List (α × β))), p.1)) :=
    pt_pair
      (pt_pair (polyTimeGen_snd (encList ea) (encList eb))
        (polyTimeGen_const (encPair (encList ea) (encList eb)) (encList (encPair ea eb)) []))
      (polyTimeGen_fst (encList ea) (encList eb))
  have hRun := polyTimeGen_comp
    (polyTimeGen_comp (polyTimeGen_comp hPrep hfold)
      (polyTimeGen_snd (encList eb) (encList (encPair ea eb))))
    (pt_listReverse (encPair ea eb))
  refine pt_congr hRun fun ⟨xs, ys⟩ => ?_
  dsimp only [Function.comp_apply]
  suffices ∀ (xs : List α) (ys : List β) (acc : List (α × β)),
      (xs.foldl (fun s x => stepFn (s, x)) (ys, acc)).2 = (xs.zip ys).reverse ++ acc by
    rw [this xs ys []]; simp
  intro xs; induction xs with
  | nil => intro ys acc; simp
  | cons x xs ih =>
    intro ys acc
    cases ys with
    | nil =>
      have hnil : ∀ (l : List α) (a : List (α × β)),
          (l.foldl (fun s x => stepFn (s, x)) ([], a)).2 = a := by
        intro l; induction l with | nil => intro a; rfl | cons _ _ ihl => intro a; exact ihl a
      simp [stepFn, hnil]
    | cons y ys' => simp [stepFn, ih, List.append_assoc]

private lemma pt_listZipIdx {α αΓ : Type} [Fintype αΓ] [Inhabited αΓ] (ea : α → List αΓ) :
    PolyTimeGen (encList ea) (encList (encPair ea encN)) (fun xs => xs.zipIdx 0) := by
  let es := encPair encN (encList (encPair ea encN))
  let stepFn : (ℕ × List (α × ℕ)) × α → ℕ × List (α × ℕ) :=
    fun ((idx, acc), x) => (idx + 1, (x, idx) :: acc)
  have hstep : PolyTimeGen (encPair es ea) es stepFn := by
    have hIdx : PolyTimeGen (encPair es ea) encN (fun s => s.1.1) :=
      polyTimeGen_comp (polyTimeGen_fst es ea) (polyTimeGen_fst encN (encList (encPair ea encN)))
    have hAcc : PolyTimeGen (encPair es ea) (encList (encPair ea encN)) (fun s => s.1.2) :=
      polyTimeGen_comp (polyTimeGen_fst es ea) (polyTimeGen_snd encN (encList (encPair ea encN)))
    have hX : PolyTimeGen (encPair es ea) ea (fun s => s.2) := polyTimeGen_snd es ea
    have hNextIdx :=
      polyTimeGen_comp (pt_pair hIdx (polyTimeGen_const (encPair es ea) encN 1)) pt_natAdd
    have hCons := polyTimeGen_comp (pt_pair (pt_pair hX hIdx) hAcc) (pt_listCons (encPair ea encN))
    exact pt_congr (pt_pair hNextIdx hCons) (fun ⟨⟨_, _⟩, _⟩ => rfl)
  have hinv : ∀ (l : List α) (k : ℕ) (acc : List (α × ℕ)),
      l.foldl (fun s x => stepFn (s, x)) (k, acc) =
        (k + l.length, (l.zipIdx k).reverse ++ acc) := by
    intro l; induction l with
    | nil => intro k acc; simp
    | cons x l ih =>
      intro k acc
      simp only [List.foldl_cons, stepFn, ih, List.zipIdx_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append, List.length_cons]
      congr 1; omega
  have hbits_add : ∀ (k m : ℕ), (k + m).bits.length ≤ k.bits.length + m + 1 := by
    intro k m; apply bits_length_le_of_lt_two_pow
    have hk := lt_two_pow_bits_length k
    have hm : m < 2 ^ m := Nat.lt_two_pow_self
    have h1 : 2 ^ k.bits.length ≤ 2 ^ (k.bits.length + m) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
    have h2 : 2 ^ m ≤ 2 ^ (k.bits.length + m) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
    rw [pow_succ]; omega
  let B : Polynomial ℕ := C 2 * X * X + C 5 * X + C 5
  have hfold := polyTimeGen_foldl hstep B fun ⟨k, acc⟩ xs pfx hpfx => by
    rw [hinv pfx k acc]
    simp only [es, encPair_length, encList_append, List.length_append, encList_reverse_length]
    have hzip_len : ∀ (l : List α) (j : ℕ),
        (encList (encPair ea encN) (l.zipIdx j)).length ≤
        (encList ea l).length + l.length * (j.bits.length + l.length + 3) := by
      intro l; induction l with
      | nil => intro j; simp [encList]
      | cons x l ih =>
        intro j
        rw [List.zipIdx_cons, encList_cons, encList_cons, List.length_append, List.length_append,
          List.length_map, List.length_singleton, List.length_append, List.length_append,
          List.length_map, List.length_singleton, encPair_length, List.length_cons]
        have hrec := ih (j + 1)
        have hj1' : (j + 1).bits.length ≤ j.bits.length + 1 := by
          apply bits_length_le_of_lt_two_pow
          have := lt_two_pow_bits_length j; rw [pow_succ]; omega
        have hmul : l.length * ((j + 1).bits.length + l.length + 3) ≤
            l.length * (j.bits.length + (l.length + 1) + 3) :=
          Nat.mul_le_mul_left _ (by omega)
        dsimp only [encN] at hrec ⊢; rw [Nat.succ_mul]; omega
    have hzl := hzip_len pfx k
    have hpfx_e := prefix_encList_length_le ea hpfx
    have hpfx_l : pfx.length ≤ (encList ea xs).length :=
      (length_le_encList ea pfx).trans hpfx_e
    have hk_end := hbits_add k pfx.length
    let M := (encPair encN (encList (encPair ea encN)) (k, acc)).length + (encList ea xs).length
    have hkm : k.bits.length + pfx.length + 3 ≤ M + 3 := by
      dsimp only [M]; rw [encPair_length]; dsimp only [encN]; omega
    have hmul : pfx.length * (k.bits.length + pfx.length + 3) ≤ M * (M + 3) :=
      Nat.mul_le_mul (by dsimp only [M]; omega) hkm
    simp only [B, eval_add, eval_mul, eval_C, eval_X]
    dsimp only [M] at hmul
    rw [encPair_length] at hmul
    dsimp only [encN] at hmul ⊢
    nlinarith
  have hPrep : PolyTimeGen (encList ea) (encPair es (encList ea))
      (fun xs => ((0, ([] : List (α × ℕ))), xs)) :=
    pt_pair (polyTimeGen_const (encList ea) es (0, [])) (polyTimeGen_id (encList ea))
  have hRun := polyTimeGen_comp
    (polyTimeGen_comp (polyTimeGen_comp hPrep hfold)
      (polyTimeGen_snd encN (encList (encPair ea encN))))
    (pt_listReverse (encPair ea encN))
  refine pt_congr hRun fun xs => ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [hinv xs 0 []]; simp

private def zipUnaryIdxAux {α : Type} : List Unit → List α → List (α × List Unit)
  | _, [] => []
  | u, x :: xs => (x, u) :: zipUnaryIdxAux (() :: u) xs

private lemma pt_listZipUnaryIdx {α αΓ : Type} [Fintype αΓ] [Inhabited αΓ] (ea : α → List αΓ) :
    PolyTimeGen (encList ea) (encList (encPair ea (encList encUnit))) (zipUnaryIdxAux []) := by
  let es := encPair (encList encUnit) (encList (encPair ea (encList encUnit)))
  let stepFn : (List Unit × List (α × List Unit)) × α → List Unit × List (α × List Unit) :=
    fun ((u, acc), x) => (() :: u, (x, u) :: acc)
  have hstep : PolyTimeGen (encPair es ea) es stepFn := by
    have hU : PolyTimeGen (encPair es ea) (encList encUnit) (fun s => s.1.1) :=
      polyTimeGen_comp (polyTimeGen_fst es ea)
        (polyTimeGen_fst (encList encUnit) (encList (encPair ea (encList encUnit))))
    have hAcc : PolyTimeGen (encPair es ea)
        (encList (encPair ea (encList encUnit))) (fun s => s.1.2) :=
      polyTimeGen_comp (polyTimeGen_fst es ea)
        (polyTimeGen_snd (encList encUnit) (encList (encPair ea (encList encUnit))))
    have hX : PolyTimeGen (encPair es ea) ea (fun s => s.2) := polyTimeGen_snd es ea
    have hNextU := polyTimeGen_comp
      (pt_pair (polyTimeGen_const (encPair es ea) encUnit ()) hU) (pt_listCons encUnit)
    have hCons := polyTimeGen_comp
      (pt_pair (pt_pair hX hU) hAcc) (pt_listCons (encPair ea (encList encUnit)))
    exact pt_congr (pt_pair hNextU hCons) (fun ⟨⟨_, _⟩, _⟩ => rfl)
  have hinv : ∀ (l : List α) (u : List Unit) (acc : List (α × List Unit)),
      l.foldl (fun s x => stepFn (s, x)) (u, acc) =
        (List.replicate l.length () ++ u, (zipUnaryIdxAux u l).reverse ++ acc) := by
    intro l; induction l with
    | nil => intro u acc; simp [zipUnaryIdxAux]
    | cons x l ih =>
      intro u acc
      simp only [List.foldl_cons, stepFn, ih, zipUnaryIdxAux, List.reverse_cons,
        List.append_assoc, List.singleton_append, List.length_cons]
      congr 1
      rw [List.replicate_succ', List.append_assoc]; rfl
  have hU_len : ∀ u : List Unit, (encList encUnit u).length = u.length := by
    intro u; induction u with
    | nil => rfl
    | cons _ _ ih => rw [encList_cons]; simp [ih]
  let B : Polynomial ℕ := C 2 * X * X + C 5 * X + C 5
  have hfold := polyTimeGen_foldl hstep B fun ⟨u, acc⟩ xs pfx hpfx => by
    rw [hinv pfx u acc]
    simp only [es, encPair_length, encList_append, List.length_append, encList_reverse_length,
      hU_len, List.length_replicate]
    have hzip_len : ∀ (l : List α) (v : List Unit),
        (encList (encPair ea (encList encUnit)) (zipUnaryIdxAux v l)).length ≤
        (encList ea l).length + l.length * (v.length + l.length + 2) := by
      intro l; induction l with
      | nil => intro v; simp [zipUnaryIdxAux, encList]
      | cons x l ih =>
        intro v
        rw [zipUnaryIdxAux, encList_cons, encList_cons, List.length_append, List.length_append,
          List.length_map, List.length_singleton, List.length_append, List.length_append,
          List.length_map, List.length_singleton, encPair_length, hU_len, List.length_cons]
        have hrec := ih (() :: v)
        simp only [List.length_cons] at hrec
        rw [show v.length + 1 + l.length + 2 = v.length + (l.length + 1) + 2 by omega] at hrec
        rw [Nat.succ_mul]; omega
    have hzl := hzip_len pfx u
    have hpfx_e := prefix_encList_length_le ea hpfx
    have hpfx_l : pfx.length ≤ (encList ea xs).length :=
      (length_le_encList ea pfx).trans hpfx_e
    let M := (encPair (encList encUnit) (encList (encPair ea (encList encUnit))) (u, acc)).length +
      (encList ea xs).length
    have hmul : pfx.length * (u.length + pfx.length + 2) ≤ M * (M + 2) :=
      Nat.mul_le_mul (by dsimp only [M]; omega)
        (by dsimp only [M]; rw [encPair_length, hU_len]; omega)
    simp only [B, eval_add, eval_mul, eval_C, eval_X]
    dsimp only [M] at hmul
    rw [encPair_length, hU_len] at hmul
    nlinarith
  have hPrep : PolyTimeGen (encList ea) (encPair es (encList ea))
      (fun xs => (([], ([] : List (α × List Unit))), xs)) :=
    pt_pair (polyTimeGen_const (encList ea) es ([], [])) (polyTimeGen_id (encList ea))
  have hRun := polyTimeGen_comp
    (polyTimeGen_comp (polyTimeGen_comp hPrep hfold)
      (polyTimeGen_snd (encList encUnit) (encList (encPair ea (encList encUnit)))))
    (pt_listReverse (encPair ea (encList encUnit)))
  refine pt_congr hRun fun xs => ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [hinv xs [] []]; simp

/-! ### `Sym`, Encoding, Splitting, and Parsing Primitives -/

private lemma pt_encodeSyms : PolyTimeGen (encList encSym) id encodeSyms :=
  polyTimeGen_fst2 ()
    (fun _ x => match x with
      | some .b0 => ((), some false, some false)
      | some .b1 => ((), some false, some true)
      | some .sep => ((), some true, some false)
      | some .blk => ((), some true, some true)
      | none => ((), none, none))
    (fun _ => (none, none))
    (fun ss => by
      rw [runFST2_stateless]
      induction ss with
      | nil => rfl
      | cons s ss ih =>
        rw [encList_cons]
        cases s <;> simpa [encodeSyms, symToBools, opt2ToList] using ih)

private def pairToSym : Bool → Bool → Sym
  | false, false => .b0 | false, true => .b1
  | true, false => .sep | true, true => .blk

private def decodeSymsRaw : List Bool → List Sym
  | false :: false :: r => .b0 :: decodeSymsRaw r
  | false :: true :: r => .b1 :: decodeSymsRaw r
  | true :: false :: r => .sep :: decodeSymsRaw r
  | true :: true :: r => .blk :: decodeSymsRaw r
  | _ => []

private lemma decodeSymsRaw_fst : ∀ bs : List Bool,
    encList encSym (decodeSymsRaw bs) =
    runFST2 (none : Option Bool)
      (fun q b => match q with
        | none => (some b, none, none)
        | some a => (none, some (some (pairToSym a b)), some none))
      (fun _ => (none, none)) bs
  | [] => rfl
  | [_] => by simp [decodeSymsRaw, encList, runFST2, opt2ToList]
  | a :: b :: r => by
    have ih := decodeSymsRaw_fst r
    cases a <;> cases b <;>
      simp [decodeSymsRaw, pairToSym, encList_cons, runFST2, opt2ToList, ih]

private lemma decodeSymsRaw_eq : ∀ l : List Bool,
    (if decide (l.length % 2 = 0) then some (decodeSymsRaw l) else none) = decodeSyms l
  | [] => rfl
  | [_] => rfl
  | a :: b :: r => by
    have ih := decodeSymsRaw_eq r
    have hmod : (a :: b :: r).length % 2 = r.length % 2 := by simp; omega
    cases a <;> cases b <;> simp only [decodeSyms, decodeSymsRaw, hmod] <;>
      (by_cases hr : r.length % 2 = 0 <;> simp [hr] at ih ⊢ <;> rw [← ih])

private lemma pt_decodeSyms : PolyTimeGen id (encOpt (encList encSym)) decodeSyms := by
  have hEven : PolyTimeGen id encBool (fun bs : List Bool => decide (bs.length % 2 = 0)) :=
    polyTimeGen_fst2 true (fun q _ => (!q, none, none)) (fun q => (some q, none)) (fun bs => by
      suffices ∀ (bs : List Bool) (q : Bool),
          [if q then decide (bs.length % 2 = 0) else decide (bs.length % 2 = 1)] =
          runFST2 q (fun q _ => (!q, none, none)) (fun q => (some q, none)) bs by
        simpa using this bs true
      intro bs; induction bs with
      | nil => intro q; cases q <;> rfl
      | cons _ bs ih =>
        intro q; simp only [runFST2, opt2ToList, List.nil_append, ← ih, List.length_cons]
        cases q <;> simp [decide_eq_decide] <;> omega)
  have hRaw : PolyTimeGen id (encList encSym) decodeSymsRaw :=
    polyTimeGen_fst2 (none : Option Bool)
      (fun q b => match q with
        | none => (some b, none, none)
        | some a => (none, some (some (pairToSym a b)), some none))
      (fun _ => (none, none))
      decodeSymsRaw_fst
  have hCond := pt_cond hEven (polyTimeGen_comp hRaw (pt_optSome (encList encSym)))
    (polyTimeGen_const id (encOpt (encList encSym)) none)
  exact pt_congr hCond decodeSymsRaw_eq

private lemma pt_splitOnBlk :
    PolyTimeGen (encList encSym) (encOpt (encList (encList encSym))) splitOnBlk := by
  let stV : Bool → Option Sym → Bool × Option Bool × Option Bool := fun q x =>
    match x with
    | some .blk => (true, none, none)
    | some _ => (false, none, none)
    | none => (q, none, none)
  let validBlk (ss : List Sym) : Bool := (splitOnBlk ss).isSome
  have hValid : PolyTimeGen (encList encSym) encBool validBlk :=
    polyTimeGen_fst2 true stV (fun q => (some q, none)) (fun ss => by
      suffices ∀ (ss : List Sym) (cur : List Sym),
          [(splitOnBlkAux cur ss).isSome] =
          runFST2 cur.isEmpty stV (fun q => (some q, none)) (encList encSym ss) by
        simpa [validBlk, splitOnBlk] using this ss []
      intro ss; induction ss with
      | nil => intro cur; cases cur <;> simp [splitOnBlkAux, encList, runFST2, opt2ToList]
      | cons s ss ih =>
        intro cur
        rw [encList_cons]
        cases s with
        | blk =>
          simp only [splitOnBlkAux, Option.isSome_map, List.map_cons, List.map_nil,
            List.cons_append, List.nil_append, runFST2, stV, opt2ToList]
          simpa using ih []
        | b0 =>
          simp only [splitOnBlkAux, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
            runFST2, stV, opt2ToList]
          simpa using ih (.b0 :: cur)
        | b1 =>
          simp only [splitOnBlkAux, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
            runFST2, stV, opt2ToList]
          simpa using ih (.b1 :: cur)
        | sep =>
          simp only [splitOnBlkAux, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
            runFST2, stV, opt2ToList]
          simpa using ih (.sep :: cur))
  let stRaw : Unit → Option Sym →
      Unit × Option (Option (Option Sym)) × Option (Option (Option Sym)) :=
    fun _ x => match x with
      | some .blk => ((), some none, none)
      | some s => ((), some (some (some s)), some (some none))
      | none => ((), none, none)
  let rawFn (ss : List Sym) : List (Option (Option Sym)) :=
    runFST2 () stRaw (fun _ => (none, none)) (encList encSym ss)
  have hRaw : PolyTimeGen (encList encSym) id rawFn :=
    polyTimeGen_fst2 () stRaw (fun _ => (none, none)) (fun _ => rfl)
  have hCond := pt_cond hValid (polyTimeGen_comp hRaw (pt_optSome id))
    (polyTimeGen_const (encList encSym) (encOpt id) none)
  have hRawSpec : ∀ blks : List (List Sym), (∀ b ∈ blks, Sym.blk ∉ b) →
      rawFn (blks.flatMap fun b => b ++ [.blk]) = encList (encList encSym) blks := by
    have hBlk : ∀ (b : List Sym), Sym.blk ∉ b →
        rawFn (b ++ [.blk]) = (encList encSym b).map some ++ [none] := by
      intro b hnb
      dsimp only [rawFn]
      rw [runFST2_stateless]
      induction b with
      | nil => simp [encList, opt2ToList]
      | cons s ss ih =>
        have hs : s ≠ Sym.blk := fun h => hnb (h ▸ List.mem_cons_self)
        have hss : Sym.blk ∉ ss := fun h => hnb (List.mem_cons_of_mem s h)
        cases s with
        | blk => exact absurd rfl hs
        | b0 =>
          simp only [List.cons_append, encList_cons, List.map_cons, List.map_nil,
            List.nil_append, List.flatMap_cons, opt2ToList] at ih ⊢
          simpa [List.append_assoc] using ih hss
        | b1 =>
          simp only [List.cons_append, encList_cons, List.map_cons, List.map_nil,
            List.nil_append, List.flatMap_cons, opt2ToList] at ih ⊢
          simpa [List.append_assoc] using ih hss
        | sep =>
          simp only [List.cons_append, encList_cons, List.map_cons, List.map_nil,
            List.nil_append, List.flatMap_cons, opt2ToList] at ih ⊢
          simpa [List.append_assoc] using ih hss
    intro blks hnb; induction blks with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.flatMap_cons, encList_cons]
      have h1 : rawFn ((b ++ [.blk]) ++ bs.flatMap fun b => b ++ [.blk]) =
          rawFn (b ++ [.blk]) ++ rawFn (bs.flatMap fun b => b ++ [.blk]) := by
        dsimp only [rawFn]
        rw [encList_append, runFST2_stateless, runFST2_stateless, runFST2_stateless]
        simp [opt2ToList]
      rw [h1, hBlk b (hnb b List.mem_cons_self), ih (fun x hx => hnb x (List.mem_cons_of_mem b hx))]
  obtain ⟨M, hfin⟩ := hCond
  refine ⟨{
    tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun ss => by
      have h := M.outputsFun ss; dsimp only [Function.comp_apply] at h
      have heq : encOpt id (if validBlk ss then some (rawFn ss) else none) =
          encOpt (encList (encList encSym)) (splitOnBlk ss) := by
        cases hsp : splitOnBlk ss with
        | none => simp [validBlk, hsp, encOpt]
        | some blks =>
          have ⟨hnb, hfm⟩ := (splitOnBlk_eq_some_iff ss blks).mp hsp
          simp only [validBlk, hsp, Option.isSome_some, ↓reduceIte, encOpt, id]
          rw [hfm, hRawSpec blks hnb]
      rwa [heq] at h
  }, hfin⟩

private lemma pt_splitOnSep :
    PolyTimeGen (encList encSym) (encOpt (encList id)) splitOnSep := by
  let stV : Fin 3 → Option Sym → Fin 3 × Option Bool × Option Bool := fun q x =>
    match q, x with
    | 2, _ => (2, none, none)
    | _, some .blk => (2, none, none)
    | _, some .sep => (0, none, none)
    | _, some .b0 => (1, none, none)
    | _, some .b1 => (1, none, none)
    | q, none => (q, none, none)
  let validSep (ss : List Sym) : Bool := (splitOnSep ss).isSome
  have hValid : PolyTimeGen (encList encSym) encBool validSep :=
    polyTimeGen_fst2 (0 : Fin 3) stV (fun q => (some (decide (q = 0)), none)) (fun ss => by
      have hdead : ∀ rest : List (Option Sym),
          runFST2 (2 : Fin 3) stV (fun q => (some (decide (q = 0)), none)) rest = [false] := by
        intro rest; induction rest with
        | nil => rfl | cons _ _ ih => simpa [runFST2, stV, opt2ToList] using ih
      suffices ∀ (ss : List Sym) (cur : List Bool),
          [(splitOnSepAux cur ss).isSome] =
          runFST2 (if cur.isEmpty then 0 else 1) stV (fun q => (some (decide (q = 0)), none))
            (encList encSym ss) by
        simpa [validSep, splitOnSep] using this ss []
      intro ss; induction ss with
      | nil => intro cur; cases cur <;> simp [splitOnSepAux, encList, runFST2, opt2ToList]
      | cons s ss ih =>
        intro cur
        rw [encList_cons]
        cases s with
        | blk => cases cur <;> simp [splitOnSepAux, runFST2, stV, opt2ToList, hdead]
        | sep =>
          cases cur <;>
            (simp only [splitOnSepAux, Option.isSome_map, List.map_cons, List.map_nil,
              List.cons_append, List.nil_append, List.isEmpty_nil, List.isEmpty_cons, ↓reduceIte,
              Bool.false_eq_true, runFST2, stV, opt2ToList]; simpa using ih [])
        | b0 =>
          cases cur <;>
            (simp only [splitOnSepAux, List.map_cons, List.map_nil, List.cons_append,
              List.nil_append, List.isEmpty_nil, List.isEmpty_cons, ↓reduceIte, Bool.false_eq_true,
              runFST2, stV, opt2ToList]; simpa using ih (false :: _))
        | b1 =>
          cases cur <;>
            (simp only [splitOnSepAux, List.map_cons, List.map_nil, List.cons_append,
              List.nil_append, List.isEmpty_nil, List.isEmpty_cons, ↓reduceIte, Bool.false_eq_true,
              runFST2, stV, opt2ToList]; simpa using ih (true :: _)))
  let stRaw : Unit → Option Sym → Unit × Option (Option Bool) × Option (Option Bool) :=
    fun _ x => match x with
      | some .b0 => ((), some (some false), none)
      | some .b1 => ((), some (some true), none)
      | some .sep => ((), some none, none)
      | _ => ((), none, none)
  let rawFn (ss : List Sym) : List (Option Bool) :=
    runFST2 () stRaw (fun _ => (none, none)) (encList encSym ss)
  have hRaw : PolyTimeGen (encList encSym) id rawFn :=
    polyTimeGen_fst2 () stRaw (fun _ => (none, none)) (fun _ => rfl)
  have hCond := pt_cond hValid (polyTimeGen_comp hRaw (pt_optSome id))
    (polyTimeGen_const (encList encSym) (encOpt id) none)
  have hRawSpec : ∀ items : List (List Bool),
      rawFn (items.flatMap fun bs => boolsToSyms bs ++ [.sep]) = encList id items := by
    have hItem : ∀ bs : List Bool, rawFn (boolsToSyms bs ++ [.sep]) = bs.map some ++ [none] := by
      intro bs; dsimp only [rawFn]; rw [runFST2_stateless]
      induction bs with
      | nil => simp [boolsToSyms, encList, opt2ToList]
      | cons b bs ih =>
        cases b <;>
          (simp only [boolsToSyms, List.map_cons, List.cons_append, encList_cons,
            List.map_nil, List.nil_append, List.flatMap_cons, opt2ToList] at ih ⊢;
           simpa [List.append_assoc] using ih)
    intro items; induction items with
    | nil => rfl
    | cons bs rest ih =>
      simp only [List.flatMap_cons, encList_cons, id]
      have h1 : rawFn ((boolsToSyms bs ++ [.sep]) ++
          rest.flatMap fun b => boolsToSyms b ++ [.sep]) =
          rawFn (boolsToSyms bs ++ [.sep]) ++
          rawFn (rest.flatMap fun b => boolsToSyms b ++ [.sep]) := by
        dsimp only [rawFn]
        rw [encList_append, runFST2_stateless, runFST2_stateless, runFST2_stateless]
        simp [opt2ToList]
      rw [h1, hItem bs, ih]
  obtain ⟨M, hfin⟩ := hCond
  refine ⟨{
    tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun ss => by
      have h := M.outputsFun ss; dsimp only [Function.comp_apply] at h
      have heq : encOpt id (if validSep ss then some (rawFn ss) else none) =
          encOpt (encList id) (splitOnSep ss) := by
        cases hsp : splitOnSep ss with
        | none => simp [validSep, hsp, encOpt]
        | some items =>
          have hfm := (splitOnSep_eq_some_iff ss items).mp hsp
          simp only [validSep, hsp, Option.isSome_some, ↓reduceIte, encOpt, id]
          rw [hfm, hRawSpec items]
      rwa [heq] at h
  }, hfin⟩

private lemma pt_splitEncodePair :
    PolyTimeGen encodePair (encPair id id) id :=
  polyTimeGen_fst2 (0 : Fin 3)
    (fun q b => match q, b with
      | 0, true => (1, none, none)
      | 0, false => (2, some none, none)
      | 1, b => (0, some (some (.inl b)), none)
      | 2, b => (2, some (some (.inr b)), none))
    (fun _ => (none, none))
    (fun ⟨x, w⟩ => by
      let st : Fin 3 → Bool →
          Fin 3 × Option (Option (Bool ⊕ Bool)) × Option (Option (Bool ⊕ Bool)) :=
        fun q b => match q, b with
          | 0, true => (1, none, none)
          | 0, false => (2, some none, none)
          | 1, b => (0, some (some (.inl b)), none)
          | 2, b => (2, some (some (.inr b)), none)
      have hw : ∀ ws : List Bool,
          runFST2 (2 : Fin 3) st (fun _ => (none, none)) ws = ws.map (some ∘ .inr) := by
        intro ws; induction ws with
        | nil => rfl | cons b ws ih => simp [runFST2, st, opt2ToList, ih]
      change encPair id id (x, w) =
        runFST2 0 st (fun _ => (none, none)) (x.flatMap (fun bit => [true, bit]) ++ false :: w)
      induction x with
      | nil => simp [encPair, runFST2, st, opt2ToList, hw]
      | cons b xs ih =>
        simp only [encPair, id, List.map_cons, Function.comp_apply, List.cons_append,
          List.flatMap_cons, runFST2, st, opt2ToList, List.nil_append] at ih ⊢
        rw [← ih])

private lemma pt_isCanonBits : PolyTimeGen id encBool isCanonBits :=
  polyTimeGen_fst2 true (fun _ b => (b, none, none)) (fun q => (some q, none)) (fun bs => by
    suffices ∀ (bs : List Bool) (q : Bool),
        [match bs with | [] => q | _ => isCanonBits bs] =
        runFST2 q (fun _ b => (b, none, none)) (fun q => (some q, none)) bs by
      have := this bs true
      cases bs <;> simpa [isCanonBits] using this
    intro bs; induction bs with
    | nil => intro q; rfl
    | cons a bs ih =>
      intro q; cases bs with
      | nil => simp [isCanonBits, runFST2, opt2ToList]
      | cons b cs => simpa [isCanonBits_cons_cons, runFST2, opt2ToList] using ih a)

private def parseNat (bs : List Bool) : Option ℕ :=
  if isCanonBits bs then some (bitsToNat bs) else none

private lemma parseNat_eq_some_iff (bs : List Bool) (n : ℕ) :
    parseNat bs = some n ↔ bs = n.bits := by
  unfold parseNat
  constructor
  · intro h
    by_cases hc : isCanonBits bs = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h; rw [← h, bits_bitsToNat hc]
    · simp [hc] at h
  · intro h; subst h; simp [isCanonBits_bits, bitsToNat_bits]

private lemma pt_parseNat : PolyTimeGen id (encOpt encN) parseNat := by
  have hCond := pt_cond pt_isCanonBits (pt_optSome id) (polyTimeGen_const id (encOpt id) none)
  obtain ⟨M, hfin⟩ := hCond
  refine ⟨{
    tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun bs => by
      have h := M.outputsFun bs
      have heq : encOpt id (if isCanonBits bs then some bs else none) =
          encOpt encN (parseNat bs) := by
        unfold parseNat
        by_cases hc : isCanonBits bs = true
        · simp only [hc, ↓reduceIte, encOpt, id, bits_bitsToNat hc]
        · simp [hc, encOpt]
      rwa [heq] at h
  }, hfin⟩

private def popBoolHead : List Bool → Option (Bool × List Bool)
  | [] => none
  | b :: bs => some (b, bs)

private lemma pt_popBoolHead : PolyTimeGen id (encOpt (encPair encBool id)) popBoolHead := by
  have hNE : PolyTimeGen id encBool (fun bs : List Bool => !bs.isEmpty) :=
    polyTimeGen_fst2 false (fun _ _ => (true, none, none)) (fun q => (some q, none)) (fun bs => by
      cases bs with
      | nil => rfl
      | cons _ bs =>
        simp only [List.isEmpty_cons, Bool.not_false]
        change [true] = runFST2 true (fun _ _ => (true, none, none)) (fun q => (some q, none)) bs
        induction bs with | nil => rfl | cons _ _ ih => simpa [runFST2, opt2ToList] using ih)
  have hSplit : PolyTimeGen id (encPair encBool id)
      (fun bs : List Bool => match bs with | [] => (false, []) | b :: r => (b, r)) :=
    polyTimeGen_fst2 false
      (fun started b =>
        if started then (true, some (some (.inr b)), none)
        else (true, some (some (.inl b)), some none))
      (fun started => if started then (none, none) else (some (some (.inl false)), some none))
      (fun bs => by
        have htrue : ∀ rs : List Bool,
            runFST2 true
              (fun started b => if started then (true, some (some (Sum.inr b)), none)
                else (true, some (some (Sum.inl b)), some none))
              (fun started => if started then (none, none)
                else (some (some (Sum.inl false)), some none)) rs =
            rs.map (some ∘ Sum.inr : Bool → Option (Bool ⊕ Bool)) := by
          intro rs; induction rs with
          | nil => rfl | cons r rs ih => simp [runFST2, opt2ToList, ih]
        cases bs with
        | nil => simp [encPair, runFST2, opt2ToList]
        | cons b rs => simp [encPair, runFST2, opt2ToList, htrue])
  have hCond := pt_cond hNE (polyTimeGen_comp hSplit (pt_optSome (encPair encBool id)))
    (polyTimeGen_const id (encOpt (encPair encBool id)) none)
  exact pt_congr hCond (fun bs => by cases bs <;> rfl)

private def parseInt (bs : List Bool) : Option ℤ :=
  (popBoolHead bs).bind fun (sgn, mag) =>
    (parseNat mag).bind fun n =>
      if sgn && decide (n = 0) then none else some (pairToZ (sgn, n))

private lemma parseInt_eq_some_iff (bs : List Bool) (z : ℤ) :
    parseInt bs = some z ↔ bs = decide (z < 0) :: z.natAbs.bits := by
  unfold parseInt
  constructor
  · intro h
    cases bs with
    | nil => simp [popBoolHead] at h
    | cons s mag =>
      simp only [popBoolHead, Option.bind_some, Option.bind_eq_some_iff] at h
      rcases h with ⟨n, hn, hz⟩
      have hmag := (parseNat_eq_some_iff mag n).mp hn
      by_cases hbad : s = true ∧ n = 0
      · rcases hbad with ⟨rfl, rfl⟩; simp at hz
      · have hcond : (s && decide (n = 0)) = false := by
          cases s <;> by_cases hn0 : n = 0 <;> simp_all
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hz
        subst hz
        have hzp := zToPair_pairToZ s n
        have hif : (if n = 0 then false else s) = s := by
          by_cases hn0 : n = 0
          · subst hn0; cases s with | false => rfl | true => exact absurd ⟨rfl, rfl⟩ hbad
          · simp [hn0]
        rw [hif] at hzp
        simp only [zToPair, Prod.mk.injEq] at hzp
        rw [hzp.1, hzp.2, hmag]
  · intro h; subst h
    simp only [popBoolHead, Option.bind_some, (parseNat_eq_some_iff _ _).mpr rfl]
    have hnot : (decide (z < 0) && decide (z.natAbs = 0)) = false := by
      by_cases hz : z < 0
      · have : z.natAbs ≠ 0 := by omega
        simp [hz, this]
      · simp [hz]
    simp only [hnot, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    exact pairToZ_zToPair z

private lemma pt_parseInt : PolyTimeGen id (encOpt encZ) parseInt := by
  have hInner : PolyTimeGen (encPair encBool encN) (encOpt encZ)
      (fun p : Bool × ℕ => if p.1 && decide (p.2 = 0) then none else some (pairToZ p)) := by
    have hEq0 := polyTimeGen_comp
      (pt_pair (polyTimeGen_snd encBool encN) (polyTimeGen_const (encPair encBool encN) encN 0))
      pt_natEq
    have hBad := polyTimeGen_comp (pt_pair (polyTimeGen_fst encBool encN) hEq0)
      (pt_boolBinOp (· && ·))
    exact pt_cond hBad (polyTimeGen_const (encPair encBool encN) (encOpt encZ) none)
      (polyTimeGen_comp pt_pairToZ (pt_optSome encZ))
  have hStep : PolyTimeGen (encPair encBool id) (encOpt encZ)
      (fun p : Bool × List Bool => (parseNat p.2).bind fun n =>
        if p.1 && decide (n = 0) then none else some (pairToZ (p.1, n))) := by
    -- Lift `p.1` inside `Option` via `pt_listMapWithCtx` on `(p.1, (parseNat p.2).toList)`!
    have hList : PolyTimeGen (encPair encBool id) (encPair encBool (encList encN))
        (fun p => (p.1, (parseNat p.2).toList)) :=
      pt_mapSnd (polyTimeGen_comp pt_parseNat (pt_optToList encN))
    have hMap := pt_listMapWithCtx (polyTimeGen_comp hInner (pt_optToList encZ))
    have hRun := polyTimeGen_comp
      (polyTimeGen_comp (polyTimeGen_comp hList hMap) (pt_listConcat encZ))
      (pt_listHead? encZ)
    refine pt_congr hRun fun ⟨s, mag⟩ => ?_
    dsimp only [Function.comp_apply]
    cases parseNat mag with
    | none => rfl
    | some n =>
      dsimp only [Function.comp_apply, Option.toList_some, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil, Option.bind_some]
      cases s <;> by_cases hn : n = 0 <;> simp [hn]
  exact pt_congr (polyTimeGen_comp pt_popBoolHead (pt_optBind hStep))
    (fun bs => by cases bs <;> rfl)

private def parseUnary (bs : List Bool) : Option (List Unit) :=
  if bs.all id then some (List.replicate bs.length ()) else none

private lemma parseUnary_eq_some_iff (bs : List Bool) (u : List Unit) :
    parseUnary bs = some u ↔ bs = List.replicate u.length true := by
  have hall_rep : ∀ l : List Bool, l.all id = true → l = List.replicate l.length true := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons b l ih =>
      intro ha
      simp only [List.all_cons, id_eq, Bool.and_eq_true] at ha
      rw [ha.1, List.length_cons, List.replicate_succ, ← ih ha.2]
  unfold parseUnary
  constructor
  · intro h
    by_cases ha : bs.all id = true
    · simp only [ha, ↓reduceIte, Option.some.injEq] at h
      rw [← h, List.length_replicate]; exact hall_rep bs ha
    · simp [ha] at h
  · intro h; subst h
    have hall : (List.replicate u.length true).all id = true := by
      induction u.length with | zero => rfl | succ _ ih => simp [List.replicate_succ, ih]
    have hu : List.replicate u.length () = u := by
      induction u with | nil => rfl | cons x xs ih => cases x; simp [List.replicate_succ, ih]
    simp [hall, hu]

private lemma pt_parseUnary : PolyTimeGen id (encOpt (encList encUnit)) parseUnary := by
  have hAll : PolyTimeGen id encBool (fun bs : List Bool => bs.all id) :=
    polyTimeGen_fst2 true (fun q b => (q && b, none, none)) (fun q => (some q, none)) (fun bs => by
      suffices ∀ (bs : List Bool) (q : Bool),
          [q && bs.all id] =
            runFST2 q (fun q b => (q && b, none, none)) (fun q => (some q, none)) bs by
        simpa using this bs true
      intro bs; induction bs with
      | nil => intro q; simp [runFST2, opt2ToList]
      | cons b bs ih => intro q; cases q <;> cases b <;> simp [runFST2, opt2ToList, ← ih])
  have hUnits : PolyTimeGen id (encList encUnit)
      (fun bs : List Bool => List.replicate bs.length ()) :=
    polyTimeGen_fst2 () (fun _ _ => ((), some none, none)) (fun _ => (none, none)) (fun bs => by
      rw [runFST2_stateless]
      induction bs with
      | nil => simp [encList, opt2ToList]
      | cons _ bs ih =>
        rw [List.length_cons, List.replicate_succ, encList_cons]
        simpa [opt2ToList] using ih)
  exact pt_cond hAll (polyTimeGen_comp hUnits (pt_optSome (encList encUnit)))
    (polyTimeGen_const id (encOpt (encList encUnit)) none)

private def parseLit (bs : List Bool) : Option (ℕ × Bool) :=
  (popBoolHead bs).bind fun (pol, mag) => (parseNat mag).map (·, pol)

private lemma parseLit_eq_some_iff (bs : List Bool) (l : ℕ × Bool) :
    parseLit bs = some l ↔ bs = l.2 :: l.1.bits := by
  unfold parseLit
  cases bs with
  | nil => simp [popBoolHead]
  | cons p mag =>
    simp only [popBoolHead, Option.bind_some, Option.map_eq_some_iff, parseNat_eq_some_iff,
      List.cons.injEq]
    constructor
    · rintro ⟨n, rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨l.1, rfl, rfl⟩

private lemma pt_parseLit : PolyTimeGen id (encOpt (encPair encN encBool)) parseLit := by
  have hStep : PolyTimeGen (encPair encBool id) (encOpt (encPair encN encBool))
      (fun p : Bool × List Bool => (parseNat p.2).map (·, p.1)) := by
    have hList : PolyTimeGen (encPair encBool id) (encPair encBool (encList encN))
        (fun p => (p.1, (parseNat p.2).toList)) :=
      pt_mapSnd (polyTimeGen_comp pt_parseNat (pt_optToList encN))
    have hMap := pt_listMapWithCtx (polyTimeGen_swap encBool encN)
    have hRun := polyTimeGen_comp (polyTimeGen_comp hList hMap)
      (pt_listHead? (encPair encN encBool))
    refine pt_congr hRun fun ⟨p, mag⟩ => ?_
    dsimp only [Function.comp_apply]
    cases parseNat mag <;> rfl
  exact pt_congr (polyTimeGen_comp pt_popBoolHead (pt_optBind hStep))
    (fun bs => by cases bs <;> rfl)

private lemma pt_natSyms : PolyTimeGen encN (encList encSym) natSyms :=
  polyTimeGen_fst2 ()
    (fun _ b => ((), some (some (if b then Sym.b1 else Sym.b0)), some none))
    (fun _ => (some (some Sym.sep), some none))
    (fun n => by
      rw [runFST2_stateless]
      unfold natSyms
      rw [encList_append]
      dsimp only [encN]
      generalize n.bits = bs
      induction bs with
      | nil => simp [encList, opt2ToList]
      | cons b bs ih =>
        rw [List.map_cons, encList_cons]
        simpa [opt2ToList, List.append_assoc] using ih)

private lemma pt_intSyms : PolyTimeGen encZ (encList encSym) intSyms :=
  polyTimeGen_fst2 ()
    (fun _ x => match x with
      | some (.inl s) => ((), some (some (if s then Sym.b1 else Sym.b0)), some none)
      | none => ((), none, none)
      | some (.inr b) => ((), some (some (if b then Sym.b1 else Sym.b0)), some none))
    (fun _ => (some (some Sym.sep), some none))
    (fun z => by
      rw [runFST2_stateless]
      unfold intSyms encZ encPair zToPair
      simp only [List.map_cons, List.map_nil, Function.comp_apply, List.cons_append,
        List.nil_append, List.flatMap_cons, List.flatMap_map, opt2ToList]
      have hs : (if decide (z < 0) then Sym.b1 else Sym.b0) =
          (if z < 0 then Sym.b1 else Sym.b0) := by
        by_cases h : z < 0 <;> simp [h]
      rw [hs, encList_cons, encList_append]
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      congr 1; congr 1
      dsimp only [encN]
      generalize z.natAbs.bits = bs
      induction bs with
      | nil => simp [encList]
      | cons b bs ih =>
        rw [List.map_cons, encList_cons]
        simpa [List.append_assoc] using ih)

private lemma pt_unarySyms :
    PolyTimeGen (encList encUnit) (encList encSym) (fun u : List Unit => unarySyms u.length) :=
  polyTimeGen_fst2 ()
    (fun _ _ => ((), some (some Sym.b1), some none))
    (fun _ => (some (some Sym.sep), some none))
    (fun u => by
      rw [runFST2_stateless]
      unfold unarySyms
      rw [encList_append]
      induction u with
      | nil => simp [encList, opt2ToList]
      | cons _ xs ih =>
        rw [List.length_cons, List.replicate_succ, encList_cons (ea := encSym),
          encList_cons (ea := encUnit)]
        simpa [opt2ToList, List.append_assoc] using ih)

/-! ### Option-with-context, exact-length destructors, and List sums -/

private lemma pt_optBindWithCtx {α τ β αΓ τΓ βΓ : Type}
    [Fintype αΓ] [Inhabited αΓ] [Fintype τΓ] [Inhabited τΓ] [Fintype βΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {et : τ → List τΓ} {eb : β → List βΓ} {g : α × τ → Option β}
    (hg : PolyTimeGen (encPair ea et) (encOpt eb) g) :
    PolyTimeGen (encPair ea (encOpt et)) (encOpt eb) (fun p => p.2.bind fun t => g (p.1, t)) := by
  have hList := pt_mapSnd (ea := ea) (pt_optToList et)
  have hFlat := pt_listFlatMapWithCtx (polyTimeGen_comp hg (pt_optToList eb))
  refine pt_congr
    (polyTimeGen_comp (polyTimeGen_comp hList hFlat) (pt_listHead? eb)) fun ⟨a, o⟩ => ?_
  cases o with
  | none => rfl
  | some t =>
    dsimp only [Function.comp_apply, Option.toList_some, Option.bind_some]
    cases h : g (a, t) <;> simp [h]

private lemma pt_listIsEmpty {α αΓ : Type} [Fintype αΓ] [Inhabited αΓ] (ea : α → List αΓ) :
    PolyTimeGen (encList ea) encBool List.isEmpty :=
  pt_congr (polyTimeGen_comp (polyTimeGen_comp (pt_listHead? ea) (pt_optIsSome ea)) pt_boolNot)
    (fun xs => by cases xs <;> rfl)

private def exact1 {α : Type} : List α → Option α
  | [a] => some a
  | _ => none

private lemma exact1_eq_some_iff {α : Type} (xs : List α) (a : α) :
    exact1 xs = some a ↔ xs = [a] := by
  cases xs with
  | nil => simp [exact1]
  | cons x r => cases r <;> simp [exact1]

private lemma pt_exact1 {α αΓ : Type} [Fintype αΓ] [Inhabited αΓ] (ea : α → List αΓ) :
    PolyTimeGen (encList ea) (encOpt ea) exact1 := by
  have hInner : PolyTimeGen (encPair ea (encList ea)) (encOpt ea)
      (fun p => if p.2.isEmpty then some p.1 else none) :=
    pt_cond (polyTimeGen_comp (polyTimeGen_snd ea (encList ea)) (pt_listIsEmpty ea))
      (polyTimeGen_comp (polyTimeGen_fst ea (encList ea)) (pt_optSome ea))
      (polyTimeGen_const (encPair ea (encList ea)) (encOpt ea) none)
  refine pt_congr (polyTimeGen_comp (pt_listPopHead ea) (pt_optBind hInner)) fun xs => ?_
  cases xs with
  | nil => rfl
  | cons x r => cases r <;> rfl

private def exact2 {α : Type} : List α → Option (α × α)
  | [a, b] => some (a, b)
  | _ => none

private lemma exact2_eq_some_iff {α : Type} (xs : List α) (p : α × α) :
    exact2 xs = some p ↔ xs = [p.1, p.2] := by
  rcases p with ⟨a, b⟩
  cases xs with
  | nil => simp [exact2]
  | cons x r =>
    cases r with
    | nil => simp [exact2]
    | cons y r2 => cases r2 <;> simp [exact2]

private lemma pt_exact2 {α αΓ : Type} [Fintype αΓ] [Inhabited αΓ] (ea : α → List αΓ) :
    PolyTimeGen (encList ea) (encOpt (encPair ea ea)) exact2 := by
  have hStep : PolyTimeGen (encPair ea (encList ea)) (encOpt (encPair ea ea))
      (fun p => (exact1 p.2).bind fun b => some (p.1, b)) :=
    polyTimeGen_comp (pt_mapSnd (ea := ea) (pt_exact1 ea))
      (pt_optBindWithCtx (pt_optSome (encPair ea ea)))
  refine pt_congr (polyTimeGen_comp (pt_listPopHead ea) (pt_optBind hStep)) fun xs => ?_
  cases xs with
  | nil => rfl
  | cons x r =>
    cases r with
    | nil => rfl
    | cons y r2 => cases r2 <;> rfl

private def exact3 {α : Type} : List α → Option (α × α × α)
  | [a, b, c] => some (a, b, c)
  | _ => none

private lemma exact3_eq_some_iff {α : Type} (xs : List α) (t : α × α × α) :
    exact3 xs = some t ↔ xs = [t.1, t.2.1, t.2.2] := by
  rcases t with ⟨a, b, c⟩
  cases xs with
  | nil => simp [exact3]
  | cons x r =>
    cases r with
    | nil => simp [exact3]
    | cons y r2 =>
      cases r2 with
      | nil => simp [exact3]
      | cons z r3 => cases r3 <;> simp [exact3]

private lemma pt_exact3 {α αΓ : Type} [Fintype αΓ] [Inhabited αΓ] (ea : α → List αΓ) :
    PolyTimeGen (encList ea) (encOpt (encPair ea (encPair ea ea))) exact3 := by
  have hStep : PolyTimeGen (encPair ea (encList ea)) (encOpt (encPair ea (encPair ea ea)))
      (fun p => (exact2 p.2).bind fun bc => some (p.1, bc)) :=
    polyTimeGen_comp (pt_mapSnd (ea := ea) (pt_exact2 ea))
      (pt_optBindWithCtx (pt_optSome (encPair ea (encPair ea ea))))
  refine pt_congr (polyTimeGen_comp (pt_listPopHead ea) (pt_optBind hStep)) fun xs => ?_
  cases xs with
  | nil => rfl
  | cons x r =>
    cases r with
    | nil => rfl
    | cons y r2 =>
      cases r2 with
      | nil => rfl
      | cons z r3 => cases r3 <;> rfl

private lemma pt_sumNatList : PolyTimeGen (encList encN) encN List.sum := by
  have hfold_eq : ∀ (l : List ℕ) (s : ℕ), l.foldl (fun a b => a + b) s = s + l.sum := by
    intro l; induction l with
    | nil => intro s; simp
    | cons x l ih => intro s; simp [ih]; omega
  have hsum_le : ∀ (l : List ℕ) (B : ℕ), (∀ x ∈ l, x < B) → l.sum ≤ l.length * B := by
    intro l B; induction l with
    | nil => intro _; simp
    | cons x l ih =>
      intro h
      have hx := h x List.mem_cons_self
      have hl := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul]; omega
  have hfold := polyTimeGen_foldl pt_natAdd (C 2 * X + C 2) fun s0 xs pfx hpfx => by
    rw [hfold_eq pfx s0]
    let M := s0.bits.length + (encList encN xs).length
    have hs0 : s0 < 2 ^ M :=
      (lt_two_pow_bits_length s0).trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
    have hmem : ∀ a ∈ pfx, a < 2 ^ M := fun a ha => by
      have ha_xs : a ∈ xs := hpfx.subset ha
      have hlen := mem_length_le_encList encN ha_xs
      exact (lt_two_pow_bits_length a).trans_le
        (Nat.pow_le_pow_right (by omega) (by dsimp only [M]; dsimp only [encN] at hlen ⊢; omega))
    have hpfx_sum := hsum_le pfx (2 ^ M) hmem
    have hpfx_len : pfx.length ≤ M := by
      have := (length_le_encList encN pfx).trans (prefix_encList_length_le encN hpfx)
      dsimp only [M]; omega
    have hlt : s0 + pfx.sum < 2 ^ (2 * M + 1) := by
      calc s0 + pfx.sum
          < 2 ^ M + pfx.length * 2 ^ M := by omega
        _ = (pfx.length + 1) * 2 ^ M := by ring
        _ ≤ 2 ^ (pfx.length + 1) * 2 ^ M :=
            Nat.mul_le_mul_right _ (le_of_lt Nat.lt_two_pow_self)
        _ = 2 ^ (pfx.length + 1 + M) := by rw [← pow_add]
        _ ≤ 2 ^ (2 * M + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hb := bits_length_le_of_lt_two_pow hlt
    simp only [eval_add, eval_mul, eval_C, eval_X]
    dsimp only [M, encN] at hb ⊢; omega
  have hRun := polyTimeGen_comp
    (pt_pair (polyTimeGen_const (encList encN) encN 0) (polyTimeGen_id (encList encN))) hfold
  refine pt_congr hRun fun xs => ?_
  dsimp only [Function.comp_apply, id_eq]; rw [hfold_eq]; omega

private lemma pt_sumIntList : PolyTimeGen (encList encZ) encZ List.sum := by
  have hfold_eq : ∀ (l : List ℤ) (s : ℤ), l.foldl (fun a b => a + b) s = s + l.sum := by
    intro l; induction l with
    | nil => intro s; simp
    | cons x l ih => intro s; simp [ih]; omega
  have habs_le : ∀ (l : List ℤ) (B : ℕ), (∀ z ∈ l, z.natAbs < B) → l.sum.natAbs ≤ l.length * B := by
    intro l B; induction l with
    | nil => intro _; simp
    | cons z l ih =>
      intro h
      have hz := h z List.mem_cons_self
      have hl := ih (fun y hy => h y (List.mem_cons_of_mem z hy))
      have htri := Int.natAbs_add_le z l.sum
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul]; omega
  have hEncZ_len : ∀ z : ℤ, (encZ z).length = z.natAbs.bits.length + 2 := fun z => by
    simp only [encZ, encPair_length, zToPair, List.length_singleton]; dsimp only [encN]; omega
  have hfold := polyTimeGen_foldl pt_intAdd (C 2 * X + C 4) fun s0 xs pfx hpfx => by
    rw [hfold_eq pfx s0, hEncZ_len]
    let M := (encZ s0).length + (encList encZ xs).length
    have hs0 : s0.natAbs < 2 ^ M :=
      (lt_two_pow_bits_length s0.natAbs).trans_le
        (Nat.pow_le_pow_right (by omega) (by dsimp only [M]; rw [hEncZ_len]; omega))
    have hmem : ∀ z ∈ pfx, z.natAbs < 2 ^ M := fun z hz => by
      have hz_xs : z ∈ xs := hpfx.subset hz
      have hlen := mem_length_le_encList encZ hz_xs
      rw [hEncZ_len] at hlen
      exact (lt_two_pow_bits_length z.natAbs).trans_le
        (Nat.pow_le_pow_right (by omega) (by dsimp only [M]; omega))
    have hpfx_abs := habs_le pfx (2 ^ M) hmem
    have hpfx_len : pfx.length ≤ M := by
      have := (length_le_encList encZ pfx).trans (prefix_encList_length_le encZ hpfx)
      dsimp only [M]; omega
    have hlt : (s0 + pfx.sum).natAbs < 2 ^ (2 * M + 1) := by
      calc (s0 + pfx.sum).natAbs
          ≤ s0.natAbs + pfx.sum.natAbs := Int.natAbs_add_le s0 pfx.sum
        _ < 2 ^ M + pfx.length * 2 ^ M := by omega
        _ = (pfx.length + 1) * 2 ^ M := by ring
        _ ≤ 2 ^ (pfx.length + 1) * 2 ^ M :=
            Nat.mul_le_mul_right _ (le_of_lt Nat.lt_two_pow_self)
        _ = 2 ^ (pfx.length + 1 + M) := by rw [← pow_add]
        _ ≤ 2 ^ (2 * M + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hb := bits_length_le_of_lt_two_pow hlt
    simp only [eval_add, eval_mul, eval_C, eval_X]
    dsimp only [M] at hb; omega
  have hRun := polyTimeGen_comp
    (pt_pair (polyTimeGen_const (encList encZ) encZ 0) (polyTimeGen_id (encList encZ))) hfold
  refine pt_congr hRun fun xs => ?_
  dsimp only [Function.comp_apply, id_eq]; rw [hfold_eq]; omega

end DerivedLib

/-! ## Part B: Pure Math — `UnboundedSubsetSum ↔ NiceLatticeDomination` -/

section USSToNLD

private lemma fin_lt_succ_succ {n : ℕ} (i : Fin n) : i.val + 1 < n + 2 :=
  Nat.add_lt_add_right (Nat.lt_succ_of_lt i.isLt) 1

private def ussGenList (I : UnboundedSubsetSumInstance) :
    List (Fin (I.weights.length + 2) × Fin (I.weights.length + 2) × ℤ) :=
  let n := I.weights.length
  let M : ℤ := (I.target : ℤ) + 1
  let N : ℤ := 2 * (I.target : ℤ) + 1
  let v0 : Fin (n + 2) × Fin (n + 2) × ℤ :=
    (⟨0, Nat.zero_lt_succ _⟩, ⟨n + 1, Nat.lt_succ_self _⟩, M * N)
  v0 :: (List.finRange n).flatMap fun i =>
    let a : ℤ := (I.weights.get i : ℤ)
    [ (⟨i.val + 1, fin_lt_succ_succ i⟩, ⟨0, Nat.zero_lt_succ _⟩, M * a),
      (⟨i.val + 1, fin_lt_succ_succ i⟩, ⟨n + 1, Nat.lt_succ_self _⟩, N * a) ]

private lemma ussGenList_valid (I : UnboundedSubsetSumInstance) :
    ∀ g ∈ ussGenList I, g.1 ≠ g.2.1 ∧ g.2.2 ≠ 0 := by
  intro g hg
  simp only [ussGenList, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | ⟨i, rfl | rfl⟩
  · constructor
    · intro h; have := congrArg Fin.val h; simp at this
    · positivity
  · have ha : 0 < I.weights.get i := I.weights_pos _ (List.get_mem _ _)
    constructor
    · intro h; have := congrArg Fin.val h; simp at this
    · have : (0 : ℤ) < (I.weights.get i : ℤ) := by exact_mod_cast ha
      positivity
  · have ha : 0 < I.weights.get i := I.weights_pos _ (List.get_mem _ _)
    constructor
    · intro h; have := congrArg Fin.val h; simp at this; omega
    · have : (0 : ℤ) < (I.weights.get i : ℤ) := by exact_mod_cast ha
      positivity

private def ussTarget (I : UnboundedSubsetSumInstance) : Fin (I.weights.length + 2) → ℤ :=
  fun k =>
    if k.val = 0 then 1
    else if k.val = I.weights.length + 1 then -(2 * (I.target : ℤ) + 1)
    else 0

private def ussToNLD (I : UnboundedSubsetSumInstance) : NiceLatticeInstance where
  n := I.weights.length + 2
  gens := ussGenList I
  gens_valid := ussGenList_valid I
  target := ussTarget I

private lemma sum_niceVec_eq_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) (w : ℤ) :
    (∑ k : Fin n, niceVec i j w k) = 0 := by
  have hpt : ∀ k : Fin n, niceVec i j w k =
      (if k = i then w else 0) + (if k = j then -w else 0) := by
    intro k
    simp only [niceVec]
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma sum_mem_latticeSpan_eq_zero (I : NiceLatticeInstance) {y : Fin I.n → ℤ}
    (hy : y ∈ latticeSpan I.genVecs) : (∑ k : Fin I.n, y k) = 0 := by
  induction hy using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨idx, rfl⟩ := hv
    have hval := I.gens_valid _ (List.get_mem _ idx)
    exact sum_niceVec_eq_zero hval.1 _
  | zero => simp
  | add u v _ _ hu hv =>
    simp only [Pi.add_apply, Finset.sum_add_distrib, hu, hv, add_zero]
  | smul r u _ hu =>
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu, mul_zero]

private lemma mem_span_of_mem_gens (I : NiceLatticeInstance) {g : Fin I.n × Fin I.n × ℤ}
    (hg : g ∈ I.gens) : niceVec g.1 g.2.1 g.2.2 ∈ latticeSpan I.genVecs := by
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp hg
  refine Submodule.subset_span ⟨k, ?_⟩
  simp only [NiceLatticeInstance.genVecs, hk]

private lemma dvd_of_mem_latticeSpan (I : NiceLatticeInstance) (d : ℤ) (idx : Fin I.n)
    (hgen : ∀ g ∈ I.gens, d ∣ niceVec g.1 g.2.1 g.2.2 idx)
    {y : Fin I.n → ℤ} (hy : y ∈ latticeSpan I.genVecs) : d ∣ y idx := by
  induction hy using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨k, rfl⟩ := hv
    exact hgen _ (List.get_mem _ k)
  | zero => simp
  | add _ _ _ _ h1 h2 => exact dvd_add h1 h2
  | smul r _ _ h1 => exact dvd_mul_of_dvd_right h1 r

private lemma ussToNLD_iff (I : UnboundedSubsetSumInstance) :
    I.HasSolution ↔ (ussToNLD I).IsDominated := by
  let D : ℤ := (I.target : ℤ)
  let M : ℤ := D + 1
  let N : ℤ := 2 * D + 1
  have hM_pos : 0 < M := by dsimp [M, D]; positivity
  have hN_pos : 0 < N := by dsimp [N, D]; positivity
  let idx0 : Fin (I.weights.length + 2) := ⟨0, Nat.zero_lt_succ _⟩
  let idxLast : Fin (I.weights.length + 2) := ⟨I.weights.length + 1, Nat.lt_succ_self _⟩
  constructor
  · rintro ⟨c, hc⟩
    have hcZ : (∑ i : Fin I.weights.length, (c i : ℤ) * (I.weights.get i : ℤ)) = D := by
      dsimp [D]; exact_mod_cast hc
    let v0 : Fin (I.weights.length + 2) → ℤ := niceVec idx0 idxLast (M * N)
    let ui (i : Fin I.weights.length) : Fin (I.weights.length + 2) → ℤ :=
      niceVec ⟨i.val + 1, fin_lt_succ_succ i⟩ idx0 (M * (I.weights.get i : ℤ))
    let wi (i : Fin I.weights.length) : Fin (I.weights.length + 2) → ℤ :=
      niceVec ⟨i.val + 1, fin_lt_succ_succ i⟩ idxLast (N * (I.weights.get i : ℤ))
    let y : Fin (I.weights.length + 2) → ℤ :=
      v0 + ∑ i : Fin I.weights.length, (c i : ℤ) • (2 • ui i - wi i)
    have hv0_mem : v0 ∈ latticeSpan (ussToNLD I).genVecs :=
      mem_span_of_mem_gens (ussToNLD I) (g := (idx0, idxLast, M * N)) List.mem_cons_self
    have hui_mem : ∀ i : Fin I.weights.length,
        ui i ∈ latticeSpan (ussToNLD I).genVecs := fun i => by
      have hg : (⟨i.val + 1, fin_lt_succ_succ i⟩, idx0, M * (I.weights.get i : ℤ)) ∈
          ussGenList I := by
        simp only [ussGenList, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and]
        exact Or.inr ⟨i, Or.inl rfl⟩
      exact mem_span_of_mem_gens (ussToNLD I) hg
    have hwi_mem : ∀ i : Fin I.weights.length,
        wi i ∈ latticeSpan (ussToNLD I).genVecs := fun i => by
      have hg : (⟨i.val + 1, fin_lt_succ_succ i⟩, idxLast, N * (I.weights.get i : ℤ)) ∈
          ussGenList I := by
        simp only [ussGenList, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and]
        exact Or.inr ⟨i, Or.inr (Or.inl rfl)⟩
      exact mem_span_of_mem_gens (ussToNLD I) hg
    have hy_mem : y ∈ latticeSpan (ussToNLD I).genVecs := by
      refine Submodule.add_mem _ hv0_mem (Submodule.sum_mem _ fun i _ => ?_)
      exact Submodule.smul_mem _ _
        (Submodule.sub_mem _ (Submodule.smul_mem _ _ (hui_mem i)) (hwi_mem i))
    refine ⟨y, hy_mem, ?_⟩
    change ∀ k : Fin (I.weights.length + 2), ussTarget I k ≤ y k
    intro k
    by_cases hk0 : k.val = 0
    · have hk : k = idx0 := Fin.ext hk0
      subst hk
      have hsum : (∑ i : Fin I.weights.length, ((c i : ℤ) • (2 • ui i - wi i)) idx0) =
          -2 * M * D := by
        have hterm : ∀ i : Fin I.weights.length, ((c i : ℤ) • (2 • ui i - wi i)) idx0 =
            (-2 * M) * ((c i : ℤ) * (I.weights.get i : ℤ)) := fun i => by
          have hne1 : idx0 ≠ ⟨i.val + 1, fin_lt_succ_succ i⟩ := by
            intro h; have := congrArg Fin.val h; simp [idx0] at this
          have hne2 : idx0 ≠ idxLast := by
            intro h; have := congrArg Fin.val h; simp [idx0, idxLast] at this
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ui, wi, niceVec, hne1, hne2,
            ↓reduceIte]
          ring
        simp_rw [hterm, ← Finset.mul_sum, hcZ]
      have hy0 : y idx0 = M := by
        simp only [y, Pi.add_apply, Finset.sum_apply, hsum, v0, niceVec, ↓reduceIte]
        dsimp [M, N]; ring
      change ussTarget I idx0 ≤ y idx0
      simp only [ussTarget, idx0, ↓reduceIte]
      rw [hy0]; dsimp [M, D]; omega
    · by_cases hkl : k.val = I.weights.length + 1
      · have hk : k = idxLast := Fin.ext hkl
        subst hk
        have hsum : (∑ i : Fin I.weights.length, ((c i : ℤ) • (2 • ui i - wi i)) idxLast) =
            N * D := by
          have hterm : ∀ i : Fin I.weights.length, ((c i : ℤ) • (2 • ui i - wi i)) idxLast =
              N * ((c i : ℤ) * (I.weights.get i : ℤ)) := fun i => by
            have hne1 : idxLast ≠ ⟨i.val + 1, fin_lt_succ_succ i⟩ := by
              intro h; have := congrArg Fin.val h; simp [idxLast] at this; omega
            have hne2 : idxLast ≠ idx0 := by
              intro h; have := congrArg Fin.val h; simp [idx0, idxLast] at this
            simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ui, wi, niceVec, hne1, hne2,
              ↓reduceIte]
            ring
          simp_rw [hterm, ← Finset.mul_sum, hcZ]
        have hyl : y idxLast = -N := by
          have hne : idxLast ≠ idx0 := by
            intro h; have := congrArg Fin.val h; simp [idx0, idxLast] at this
          simp only [y, Pi.add_apply, Finset.sum_apply, hsum, v0, niceVec, hne, ↓reduceIte]
          dsimp [M, N]; ring
        change ussTarget I idxLast ≤ y idxLast
        simp only [ussTarget, idxLast, hk0, ↓reduceIte]
        rw [hyl]
      · have hk_mid : 0 < k.val ∧ k.val - 1 < I.weights.length := by
          have hklt : k.val < I.weights.length + 2 := k.isLt; omega
        let j : Fin I.weights.length := ⟨k.val - 1, hk_mid.2⟩
        have hkj : k = ⟨j.val + 1, fin_lt_succ_succ j⟩ := Fin.ext (by dsimp [j]; omega)
        have hne0 : k ≠ idx0 := fun h => hk0 (congrArg Fin.val h)
        have hnel : k ≠ idxLast := fun h => hkl (congrArg Fin.val h)
        have hterm : ∀ i : Fin I.weights.length, ((c i : ℤ) • (2 • ui i - wi i)) k =
            if i = j then (c j : ℤ) * (I.weights.get j : ℤ) else 0 := fun i => by
          by_cases hij : i = j
          · subst hij
            simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ui, wi, niceVec, hkj,
              ↓reduceIte]
            dsimp [M, N]; ring
          · have hki : k ≠ ⟨i.val + 1, fin_lt_succ_succ i⟩ := by
              intro h; apply hij; apply Fin.ext
              have := congrArg Fin.val (hkj.symm.trans h); simp at this; omega
            simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ui, wi, niceVec, hki, hne0, hnel,
              ↓reduceIte, hij]
            ring
        have hyk : y k = (c j : ℤ) * (I.weights.get j : ℤ) := by
          simp only [y, Pi.add_apply, Finset.sum_apply, v0, niceVec, hne0, hnel, ↓reduceIte,
            zero_add, hterm, Finset.sum_ite_eq', Finset.mem_univ]
        change ussTarget I k ≤ y k
        simp only [ussTarget, hk0, hkl, ↓reduceIte]
        rw [hyk]; positivity
  · rintro ⟨y, hy_mem, hy_dom⟩
    have hsum0 : (∑ k : Fin (I.weights.length + 2), y k) = 0 :=
      sum_mem_latticeSpan_eq_zero (ussToNLD I) hy_mem
    have hmem_uss : ∀ g : Fin (I.weights.length + 2) × Fin (I.weights.length + 2) × ℤ,
        g ∈ ussGenList I →
        g = (idx0, idxLast, M * N) ∨
        ∃ i : Fin I.weights.length,
          g = (⟨i.val + 1, fin_lt_succ_succ i⟩, idx0, M * (I.weights.get i : ℤ)) ∨
          g = (⟨i.val + 1, fin_lt_succ_succ i⟩, idxLast, N * (I.weights.get i : ℤ)) := by
      intro g hg
      simpa only [ussGenList, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and,
        List.not_mem_nil, or_false] using hg
    have hdvd0 : M ∣ y idx0 := by
      refine dvd_of_mem_latticeSpan (ussToNLD I) M idx0 (fun g hg => ?_) hy_mem
      dsimp only [ussToNLD]
      rcases hmem_uss g hg with rfl | ⟨i, rfl | rfl⟩
      · simp [niceVec, idx0, M, D]
      · have hne : idx0 ≠ ⟨i.val + 1, fin_lt_succ_succ i⟩ := by
          intro h; have := congrArg Fin.val h; simp [idx0] at this
        simp only [niceVec, hne, ↓reduceIte]
        exact dvd_neg.mpr (dvd_mul_right M _)
      · have hne1 : idx0 ≠ ⟨i.val + 1, fin_lt_succ_succ i⟩ := by
          intro h; have := congrArg Fin.val h; simp [idx0] at this
        have hne2 : idx0 ≠ idxLast := by
          intro h; have := congrArg Fin.val h; simp [idx0, idxLast] at this
        simp [niceVec, hne1, hne2]
    have hdvdLast : N ∣ y idxLast := by
      refine dvd_of_mem_latticeSpan (ussToNLD I) N idxLast (fun g hg => ?_) hy_mem
      dsimp only [ussToNLD]
      rcases hmem_uss g hg with rfl | ⟨i, rfl | rfl⟩
      · have hne : idxLast ≠ idx0 := by
          intro h; have := congrArg Fin.val h; simp [idx0, idxLast] at this
        simp only [niceVec, hne, ↓reduceIte]
        exact dvd_neg.mpr (dvd_mul_left N M)
      · have hne1 : idxLast ≠ ⟨i.val + 1, fin_lt_succ_succ i⟩ := by
          intro h; have := congrArg Fin.val h; simp [idxLast] at this; omega
        have hne2 : idxLast ≠ idx0 := by
          intro h; have := congrArg Fin.val h; simp [idx0, idxLast] at this
        simp [niceVec, hne1, hne2]
      · have hne1 : idxLast ≠ ⟨i.val + 1, fin_lt_succ_succ i⟩ := by
          intro h; have := congrArg Fin.val h; simp [idxLast] at this; omega
        simp only [niceVec, hne1, ↓reduceIte]
        exact dvd_neg.mpr (dvd_mul_right N _)
    have hdvdMid : ∀ j : Fin I.weights.length,
        (I.weights.get j : ℤ) ∣ y ⟨j.val + 1, fin_lt_succ_succ j⟩ := fun j => by
      refine dvd_of_mem_latticeSpan (ussToNLD I) (I.weights.get j : ℤ)
        ⟨j.val + 1, fin_lt_succ_succ j⟩ (fun g hg => ?_) hy_mem
      dsimp only [ussToNLD]
      have hne0 : (⟨j.val + 1, fin_lt_succ_succ j⟩ : Fin (I.weights.length + 2)) ≠ idx0 := by
        intro h; have := congrArg Fin.val h; simp [idx0] at this
      have hneL : (⟨j.val + 1, fin_lt_succ_succ j⟩ : Fin (I.weights.length + 2)) ≠ idxLast := by
        intro h; have := congrArg Fin.val h; simp [idxLast] at this; omega
      rcases hmem_uss g hg with rfl | ⟨i, rfl | rfl⟩
      · simp [niceVec, hne0, hneL]
      · by_cases hij : j = i
        · subst hij; simp only [niceVec, ↓reduceIte]; exact dvd_mul_left _ M
        · have hne : (⟨j.val + 1, fin_lt_succ_succ j⟩ : Fin (I.weights.length + 2)) ≠
              ⟨i.val + 1, fin_lt_succ_succ i⟩ := by
            intro h; apply hij; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
          simp [niceVec, hne, hne0]
      · by_cases hij : j = i
        · subst hij; simp only [niceVec, ↓reduceIte]; exact dvd_mul_left _ N
        · have hne : (⟨j.val + 1, fin_lt_succ_succ j⟩ : Fin (I.weights.length + 2)) ≠
              ⟨i.val + 1, fin_lt_succ_succ i⟩ := by
            intro h; apply hij; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
          simp [niceVec, hne, hneL]
    have hy0_ge1 : 1 ≤ y idx0 := by
      have h := hy_dom idx0
      change ussTarget I idx0 ≤ y idx0 at h
      simpa [ussTarget, idx0] using h
    have hyL_ge : -N ≤ y idxLast := by
      have h := hy_dom idxLast
      change ussTarget I idxLast ≤ y idxLast at h
      simp only [ussTarget, idxLast, Nat.add_one_ne_zero, ↓reduceIte] at h
      exact h
    have hyMid_ge : ∀ j : Fin I.weights.length, 0 ≤ y ⟨j.val + 1, fin_lt_succ_succ j⟩ := fun j => by
      have h := hy_dom ⟨j.val + 1, fin_lt_succ_succ j⟩
      change ussTarget I ⟨j.val + 1, fin_lt_succ_succ j⟩ ≤ y ⟨j.val + 1, fin_lt_succ_succ j⟩ at h
      have h1 : j.val + 1 ≠ 0 := by omega
      have h2 : j.val ≠ I.weights.length := by omega
      simpa [ussTarget, h1, h2] using h
    have hy0_geM : M ≤ y idx0 := by
      obtain ⟨q, hq⟩ := hdvd0
      have hq_pos : 1 ≤ q := by nlinarith
      nlinarith
    have hsum_split : (∑ k : Fin (I.weights.length + 2), y k) =
        y idx0 + (∑ j : Fin I.weights.length, y ⟨j.val + 1, fin_lt_succ_succ j⟩) + y idxLast := by
      have h1 := Fin.sum_univ_castSucc (f := (y : Fin (I.weights.length + 2) → ℤ))
      rw [h1, Fin.sum_univ_succ]
      have hidx0 : (0 : Fin (I.weights.length + 1)).castSucc = idx0 := rfl
      have hidxL : Fin.last (I.weights.length + 1) = idxLast := rfl
      rw [hidx0, hidxL]
      have hmid : (∑ j : Fin I.weights.length, y j.succ.castSucc) =
          ∑ j : Fin I.weights.length, y ⟨j.val + 1, fin_lt_succ_succ j⟩ := by
        apply Finset.sum_congr rfl; intro j _; rfl
      rw [hmid]
    rw [hsum_split] at hsum0
    have hmid_nonneg : 0 ≤ ∑ j : Fin I.weights.length, y ⟨j.val + 1, fin_lt_succ_succ j⟩ :=
      Finset.sum_nonneg fun j _ => hyMid_ge j
    have hyL_neg : y idxLast < 0 := by linarith
    have hyL_eq : y idxLast = -N := by
      obtain ⟨q, hq⟩ := hdvdLast
      have hq1 : q ≤ -1 := by nlinarith
      have hq2 : -1 ≤ q := by nlinarith
      have : q = -1 := by omega
      rw [hq, this]; ring
    have hy0_eq : y idx0 = M := by
      obtain ⟨q, hq⟩ := hdvd0
      have hle : y idx0 ≤ N := by linarith
      have hq1 : 1 ≤ q := by nlinarith
      have hq2 : q < 2 := by dsimp [M, N] at hle hq ⊢; nlinarith
      have : q = 1 := by omega
      rw [hq, this]; ring
    have hmid_sum : (∑ j : Fin I.weights.length, y ⟨j.val + 1, fin_lt_succ_succ j⟩) = D := by
      dsimp [M, N] at hy0_eq hyL_eq; linarith
    have hc_ex : ∀ j : Fin I.weights.length, ∃ c : ℕ, (c : ℤ) * (I.weights.get j : ℤ) =
        y ⟨j.val + 1, fin_lt_succ_succ j⟩ := fun j => by
      obtain ⟨q, hq⟩ := hdvdMid j
      have ha : (0 : ℤ) < (I.weights.get j : ℤ) := by
        exact_mod_cast I.weights_pos _ (List.get_mem _ _)
      have hq_nn : 0 ≤ q := by
        have := hyMid_ge j; nlinarith
      refine ⟨q.toNat, ?_⟩
      rw [Int.toNat_of_nonneg hq_nn, mul_comm, hq]
    choose c hc using hc_ex
    refine ⟨c, ?_⟩
    have : ((∑ j : Fin I.weights.length, c j * I.weights.get j : ℕ) : ℤ) = (I.target : ℤ) := by
      push_cast
      simp_rw [hc]
      exact hmid_sum
    exact_mod_cast this

end USSToNLD

/-! ## Part C: Pure Math — `ThreeSAT ↔ UnboundedSubsetSum` -/

section SATToUSS

private def satBase (v c : ℕ) : ℕ := 2 ^ (v + 2 * c + 2)

private lemma satBase_gt (v c : ℕ) : v + 2 * c + 3 < satBase v c := by
  unfold satBase
  generalize h : v + 2 * c = m
  clear h
  induction m with
  | zero => decide
  | succ m ih =>
    have : 2 ^ (m + 1 + 2) = 2 * 2 ^ (m + 2) := by ring
    omega

private lemma base_repr_unique {B : ℕ} (hB : 1 < B) :
    ∀ (K : ℕ) (d₁ d₂ : ℕ → ℕ),
      (∀ p < K, d₁ p < B) → (∀ p < K, d₂ p < B) →
      (∑ p ∈ Finset.range (K + 1), d₁ p * B ^ p) =
        (∑ p ∈ Finset.range (K + 1), d₂ p * B ^ p) →
      ∀ p ≤ K, d₁ p = d₂ p := by
  intro K
  induction K with
  | zero =>
    intro d₁ d₂ _ _ hsum p hp
    have hp0 : p = 0 := Nat.le_zero.mp hp
    subst hp0
    simpa using hsum
  | succ K ih =>
    intro d₁ d₂ h1 h2 hsum
    have hsplit : ∀ d : ℕ → ℕ,
        (∑ p ∈ Finset.range (K + 2), d p * B ^ p) =
          d 0 + B * (∑ p ∈ Finset.range (K + 1), d (p + 1) * B ^ p) := fun d => by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, pow_succ', ← mul_assoc, Finset.mul_sum]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hsplit d₁, hsplit d₂] at hsum
    have hd0 : d₁ 0 = d₂ 0 := by
      have hm1 : (d₁ 0 + B * ∑ p ∈ Finset.range (K + 1), d₁ (p + 1) * B ^ p) % B = d₁ 0 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h1 0 (Nat.zero_lt_succ _))]
      have hm2 : (d₂ 0 + B * ∑ p ∈ Finset.range (K + 1), d₂ (p + 1) * B ^ p) % B = d₂ 0 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h2 0 (Nat.zero_lt_succ _))]
      rw [← hm1, hsum, hm2]
    have htail : (∑ p ∈ Finset.range (K + 1), d₁ (p + 1) * B ^ p) =
        (∑ p ∈ Finset.range (K + 1), d₂ (p + 1) * B ^ p) := by
      rw [hd0] at hsum
      have hBpos : 0 < B := by omega
      exact Nat.eq_of_mul_eq_mul_left hBpos (Nat.add_left_cancel hsum)
    have hrec := ih (fun p => d₁ (p + 1)) (fun p => d₂ (p + 1))
      (fun p hp => h1 (p + 1) (Nat.add_lt_add_right hp 1))
      (fun p hp => h2 (p + 1) (Nat.add_lt_add_right hp 1)) htail
    intro p hp
    cases p with
    | zero => exact hd0
    | succ q => exact hrec q (Nat.le_of_succ_le_succ hp)

private def litInClause {n : ℕ} (l : Fin n × Bool)
    (cl : (Fin n × Bool) × (Fin n × Bool) × (Fin n × Bool)) : Bool :=
  decide (l = cl.1 ∨ l = cl.2.1 ∨ l = cl.2.2)

private def satItemVar (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (pol : Bool) : ℕ :=
  let v := Φ.numVars
  let c := Φ.clauses.length
  let B := satBase v c
  B ^ (v + 2 * c) + B ^ i.val +
    ∑ j : Fin c, if litInClause (i, pol) (Φ.clauses.get j) then B ^ (v + j.val) else 0

private def satItemSlack (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) : ℕ :=
  let v := Φ.numVars
  let c := Φ.clauses.length
  let B := satBase v c
  B ^ (v + 2 * c) + B ^ (v + j.val) + B ^ (v + c + j.val)

private def satItemPad (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) : ℕ :=
  let v := Φ.numVars
  let c := Φ.clauses.length
  let B := satBase v c
  B ^ (v + 2 * c) + B ^ (v + c + j.val)

private def satTarget (Φ : ThreeSATInstance) : ℕ :=
  let v := Φ.numVars
  let c := Φ.clauses.length
  let B := satBase v c
  (v + 2 * c) * B ^ (v + 2 * c) +
    (∑ i : Fin v, B ^ i.val) +
    (∑ j : Fin c, 3 * B ^ (v + j.val)) +
    (∑ j : Fin c, 2 * B ^ (v + c + j.val))

private def satWeights (Φ : ThreeSATInstance) : List ℕ :=
  ((List.finRange Φ.numVars).flatMap fun i => [satItemVar Φ i true, satItemVar Φ i false]) ++
  ((List.finRange Φ.clauses.length).flatMap fun j => [satItemSlack Φ j, satItemPad Φ j])

private lemma satWeights_pos (Φ : ThreeSATInstance) : ∀ a ∈ satWeights Φ, 0 < a := by
  intro a ha
  have hB : 0 < satBase Φ.numVars Φ.clauses.length := by unfold satBase; positivity
  simp only [satWeights, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with ⟨i, rfl | rfl⟩ | ⟨j, rfl | rfl⟩
  · unfold satItemVar; positivity
  · unfold satItemVar; positivity
  · unfold satItemSlack; positivity
  · unfold satItemPad; positivity

private def satToUSS (Φ : ThreeSATInstance) : UnboundedSubsetSumInstance where
  weights := satWeights Φ
  weights_pos := satWeights_pos Φ
  target := satTarget Φ

private def satTargetDigit (v c p : ℕ) : ℕ :=
  if p = v + 2 * c then v + 2 * c
  else if p < v then 1
  else if p < v + c then 3
  else if p < v + 2 * c then 2
  else 0

private lemma satTarget_eq_sum_digits (Φ : ThreeSATInstance) :
    satTarget Φ = ∑ p ∈ Finset.range (Φ.numVars + 2 * Φ.clauses.length + 1),
      satTargetDigit Φ.numVars Φ.clauses.length p *
        (satBase Φ.numVars Φ.clauses.length) ^ p := by
  set v := Φ.numVars
  set c := Φ.clauses.length
  set B := satBase v c
  have hsplit : ∀ p ∈ Finset.range (v + 2 * c + 1),
      satTargetDigit v c p * B ^ p =
        (if p = v + 2 * c then (v + 2 * c) * B ^ (v + 2 * c) else 0) +
        (if p < v then B ^ p else 0) +
        (if v ≤ p ∧ p < v + c then 3 * B ^ p else 0) +
        (if v + c ≤ p ∧ p < v + 2 * c then 2 * B ^ p else 0) := by
    intro p _
    unfold satTargetDigit
    by_cases h1 : p = v + 2 * c
    · subst h1; simp [show ¬ (v + 2 * c < v) by omega, show ¬ (v + 2 * c < v + c) by omega]
    · by_cases h2 : p < v
      · have h3 : ¬ (v ≤ p) := by omega
        have h4 : ¬ (v + c ≤ p) := by omega
        simp [h1, h2, h3, h4]
      · by_cases h3 : p < v + c
        · have h4 : v ≤ p := by omega
          have h5 : ¬ (v + c ≤ p) := by omega
          simp [h1, h2, h3, h4, h5]
        · by_cases h4 : p < v + 2 * c
          · have h5 : v + c ≤ p := by omega
            simp [h1, h2, h3, h4, h5]
          · simp [h1, h2, h3, h4]
  rw [Finset.sum_congr rfl hsplit]
  simp only [Finset.sum_add_distrib]
  have s1 : (∑ p ∈ Finset.range (v + 2 * c + 1),
      if p = v + 2 * c then (v + 2 * c) * B ^ (v + 2 * c) else 0) =
      (v + 2 * c) * B ^ (v + 2 * c) := by
    simp
  have s2 : (∑ p ∈ Finset.range (v + 2 * c + 1), if p < v then B ^ p else 0) =
      ∑ i : Fin v, B ^ i.val := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (v + 2 * c + 1)).filter (· < v) = Finset.range v := by
      ext p; simp; omega
    rw [hfilt, Fin.sum_univ_eq_sum_range]
  have s3 : (∑ p ∈ Finset.range (v + 2 * c + 1),
      if v ≤ p ∧ p < v + c then 3 * B ^ p else 0) =
      ∑ j : Fin c, 3 * B ^ (v + j.val) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ => ⟨p - v, by
        have := (Finset.mem_filter.mp ‹_›).2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have := congrArg Fin.val heq; simp at this; omega
    · intro j _
      refine ⟨v + j.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, ?_⟩
      ext; simp
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      have : v + (p - v) = p := by omega
      simp [this]
  have s4 : (∑ p ∈ Finset.range (v + 2 * c + 1),
      if v + c ≤ p ∧ p < v + 2 * c then 2 * B ^ p else 0) =
      ∑ j : Fin c, 2 * B ^ (v + c + j.val) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ => ⟨p - (v + c), by
        have := (Finset.mem_filter.mp ‹_›).2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have := congrArg Fin.val heq; simp at this; omega
    · intro j _
      refine ⟨v + c + j.val,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, ?_⟩
      ext; simp
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      have : v + c + (p - (v + c)) = p := by omega
      simp [this]
  rw [s1, s2, s3, s4]
  rfl

private lemma satWeights_length (Φ : ThreeSATInstance) :
    (satWeights Φ).length = 2 * Φ.numVars + 2 * Φ.clauses.length := by
  simp [satWeights, List.length_flatMap, List.map_const', List.sum_replicate, mul_comm]

private lemma sum_satWeights_equiv (Φ : ThreeSATInstance) :
    (∃ c : Fin (satWeights Φ).length → ℕ,
      (∑ k : Fin (satWeights Φ).length, c k * (satWeights Φ).get k) = satTarget Φ) ↔
    (∃ (p q : Fin Φ.numVars → ℕ) (r u : Fin Φ.clauses.length → ℕ),
      (∑ i : Fin Φ.numVars, (p i * satItemVar Φ i true + q i * satItemVar Φ i false)) +
      (∑ j : Fin Φ.clauses.length, (r j * satItemSlack Φ j + u j * satItemPad Φ j)) =
      satTarget Φ) := by
  set v := Φ.numVars
  set c := Φ.clauses.length
  have hlen : (satWeights Φ).length = 2 * v + 2 * c := satWeights_length Φ
  have hget_t : ∀ i : Fin v,
      (satWeights Φ).get ⟨2 * i.val, by rw [hlen]; omega⟩ = satItemVar Φ i true := fun i => by
    have hl : ((List.finRange Φ.numVars).flatMap fun i =>
        [satItemVar Φ i true, satItemVar Φ i false]).length = 2 * v := by
      simp [v, List.length_flatMap, List.map_const', List.sum_replicate, mul_comm]
    simp only [satWeights, List.get_eq_getElem]
    rw [List.getElem_append_left (by rw [hl]; omega)]
    have hidx : ∀ (L : List (Fin v)) (k : ℕ) (hk : k < L.length),
        (L.flatMap fun i => [satItemVar Φ i true, satItemVar Φ i false])[2 * k]'(by
          simp [List.length_flatMap, List.map_const', List.sum_replicate]; omega) =
        satItemVar Φ (L[k]'hk) true := by
      intro L
      induction L with
      | nil => intro k hk; simp at hk
      | cons x xs ih =>
        intro k hk
        cases k with
        | zero => simp
        | succ k =>
          have hk' : k < xs.length := Nat.lt_of_succ_lt_succ hk
          simpa [Nat.mul_succ, add_assoc] using ih k hk'
    simpa using hidx (List.finRange v) i.val (by simp)
  have hget_f : ∀ i : Fin v,
      (satWeights Φ).get ⟨2 * i.val + 1, by rw [hlen]; omega⟩ = satItemVar Φ i false := fun i => by
    have hl : ((List.finRange Φ.numVars).flatMap fun i =>
        [satItemVar Φ i true, satItemVar Φ i false]).length = 2 * v := by
      simp [v, List.length_flatMap, List.map_const', List.sum_replicate, mul_comm]
    simp only [satWeights, List.get_eq_getElem]
    rw [List.getElem_append_left (by rw [hl]; omega)]
    have hidx : ∀ (L : List (Fin v)) (k : ℕ) (hk : k < L.length),
        (L.flatMap fun i => [satItemVar Φ i true, satItemVar Φ i false])[2 * k + 1]'(by
          simp [List.length_flatMap, List.map_const', List.sum_replicate]; omega) =
        satItemVar Φ (L[k]'hk) false := by
      intro L
      induction L with
      | nil => intro k hk; simp at hk
      | cons x xs ih =>
        intro k hk
        cases k with
        | zero => simp
        | succ k =>
          have hk' : k < xs.length := Nat.lt_of_succ_lt_succ hk
          simpa [Nat.mul_succ, add_assoc] using ih k hk'
    simpa using hidx (List.finRange v) i.val (by simp)
  have hget_s : ∀ j : Fin c,
      (satWeights Φ).get ⟨2 * v + 2 * j.val, by rw [hlen]; omega⟩ = satItemSlack Φ j := fun j => by
    have hl : ((List.finRange Φ.numVars).flatMap fun i =>
        [satItemVar Φ i true, satItemVar Φ i false]).length = 2 * v := by
      simp [v, List.length_flatMap, List.map_const', List.sum_replicate, mul_comm]
    simp only [satWeights, List.get_eq_getElem]
    rw [List.getElem_append_right (by rw [hl]; omega)]
    have hsub : 2 * v + 2 * j.val -
        ((List.finRange Φ.numVars).flatMap fun i =>
          [satItemVar Φ i true, satItemVar Φ i false]).length = 2 * j.val := by rw [hl]; omega
    simp only [hsub]
    have hidx : ∀ (L : List (Fin c)) (k : ℕ) (hk : k < L.length),
        (L.flatMap fun j => [satItemSlack Φ j, satItemPad Φ j])[2 * k]'(by
          simp [List.length_flatMap, List.map_const', List.sum_replicate]; omega) =
        satItemSlack Φ (L[k]'hk) := by
      intro L
      induction L with
      | nil => intro k hk; simp at hk
      | cons x xs ih =>
        intro k hk
        cases k with
        | zero => simp
        | succ k =>
          have hk' : k < xs.length := Nat.lt_of_succ_lt_succ hk
          simpa [Nat.mul_succ, add_assoc] using ih k hk'
    simpa using hidx (List.finRange c) j.val (by simp)
  have hget_z : ∀ j : Fin c,
      (satWeights Φ).get ⟨2 * v + 2 * j.val + 1, by rw [hlen]; omega⟩ =
        satItemPad Φ j := fun j => by
    have hl : ((List.finRange Φ.numVars).flatMap fun i =>
        [satItemVar Φ i true, satItemVar Φ i false]).length = 2 * v := by
      simp [v, List.length_flatMap, List.map_const', List.sum_replicate, mul_comm]
    simp only [satWeights, List.get_eq_getElem]
    rw [List.getElem_append_right (by rw [hl]; omega)]
    have hsub : 2 * v + 2 * j.val + 1 -
        ((List.finRange Φ.numVars).flatMap fun i =>
          [satItemVar Φ i true, satItemVar Φ i false]).length = 2 * j.val + 1 := by rw [hl]; omega
    simp only [hsub]
    have hidx : ∀ (L : List (Fin c)) (k : ℕ) (hk : k < L.length),
        (L.flatMap fun j => [satItemSlack Φ j, satItemPad Φ j])[2 * k + 1]'(by
          simp [List.length_flatMap, List.map_const', List.sum_replicate]; omega) =
        satItemPad Φ (L[k]'hk) := by
      intro L
      induction L with
      | nil => intro k hk; simp at hk
      | cons x xs ih =>
        intro k hk
        cases k with
        | zero => simp
        | succ k =>
          have hk' : k < xs.length := Nat.lt_of_succ_lt_succ hk
          simpa [Nat.mul_succ, add_assoc] using ih k hk'
    simpa using hidx (List.finRange c) j.val (by simp)
  have hsum_eq : ∀ f : Fin (satWeights Φ).length → ℕ,
      (∑ k : Fin (satWeights Φ).length, f k) =
      (∑ i : Fin v, (f ⟨2 * i.val, by rw [hlen]; omega⟩ +
        f ⟨2 * i.val + 1, by rw [hlen]; omega⟩)) +
      (∑ j : Fin c, (f ⟨2 * v + 2 * j.val, by rw [hlen]; omega⟩ +
        f ⟨2 * v + 2 * j.val + 1, by rw [hlen]; omega⟩)) := by
    intro f
    have h1 : ∀ (m : ℕ) (g : Fin (2 * m) → ℕ),
        (∑ k : Fin (2 * m), g k) =
        ∑ i : Fin m, (g ⟨2 * i.val, by omega⟩ + g ⟨2 * i.val + 1, by omega⟩) := by
      intro m
      induction m with
      | zero => intro g; simp
      | succ m ih =>
        intro g
        have hcast : (∑ k : Fin (2 * (m + 1)), g k) =
            (∑ k : Fin (2 * m), g ⟨k.val, by omega⟩) +
            (g ⟨2 * m, by omega⟩ + g ⟨2 * m + 1, by omega⟩) := by
          let G : ℕ → ℕ := fun k => if hk : k < 2 * (m + 1) then g ⟨k, hk⟩ else 0
          have hr : (∑ k : Fin (2 * (m + 1)), g k) = ∑ k ∈ Finset.range (2 * (m + 1)), G k := by
            rw [← Fin.sum_univ_eq_sum_range]
            apply Finset.sum_congr rfl; intro k _; simp [G, k.isLt]
          rw [hr]
          conv_lhs => rw [show 2 * (m + 1) = 2 * m + 2 by omega]
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hr2 : (∑ k ∈ Finset.range (2 * m), G k) =
              ∑ k : Fin (2 * m), g ⟨k.val, by omega⟩ := by
            rw [← Fin.sum_univ_eq_sum_range]
            apply Finset.sum_congr rfl; intro k _
            have hlt : k.val < 2 * (m + 1) := by omega
            simp [G, hlt]
          have hlt1 : 2 * m < 2 * (m + 1) := by omega
          have hlt2 : 2 * m + 1 < 2 * (m + 1) := by omega
          rw [hr2]; simp only [G, hlt1, hlt2, ↓reduceDIte]; ring
        rw [hcast, ih (fun k => g ⟨k.val, by omega⟩), Fin.sum_univ_castSucc]
        rfl
    have hsplit : (∑ k : Fin (satWeights Φ).length, f k) =
        (∑ k : Fin (2 * v), f ⟨k.val, by rw [hlen]; omega⟩) +
        (∑ k : Fin (2 * c), f ⟨2 * v + k.val, by rw [hlen]; omega⟩) := by
      let Ff : ℕ → ℕ := fun k => if hk : k < (satWeights Φ).length then f ⟨k, hk⟩ else 0
      have hr : (∑ k : Fin (satWeights Φ).length, f k) =
          ∑ k ∈ Finset.range (satWeights Φ).length, Ff k := by
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl; intro k _; simp [Ff, k.isLt]
      rw [hr]
      conv_lhs => rw [hlen]
      rw [Finset.sum_range_add]
      congr 1
      · rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl; intro k _
        have hlt : k.val < (satWeights Φ).length := by rw [hlen]; omega
        simp [Ff, hlt]
      · rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl; intro k _
        have hlt : 2 * v + k.val < (satWeights Φ).length := by rw [hlen]; omega
        simp [Ff, hlt]
    rw [hsplit, h1 v, h1 c]
    rfl
  constructor
  · rintro ⟨coef, hcoef⟩
    refine ⟨fun i => coef ⟨2 * i.val, by rw [hlen]; omega⟩,
            fun i => coef ⟨2 * i.val + 1, by rw [hlen]; omega⟩,
            fun j => coef ⟨2 * v + 2 * j.val, by rw [hlen]; omega⟩,
            fun j => coef ⟨2 * v + 2 * j.val + 1, by rw [hlen]; omega⟩, ?_⟩
    rw [← hcoef, hsum_eq]
    congr 1
    · apply Finset.sum_congr rfl; intro i _; rw [hget_t i, hget_f i]
    · apply Finset.sum_congr rfl; intro j _; rw [hget_s j, hget_z j]
  · rintro ⟨p, q, r, u, heq⟩
    let coef : Fin (satWeights Φ).length → ℕ := fun k =>
      if h : k.val < 2 * v then
        if k.val % 2 = 0 then p ⟨k.val / 2, by omega⟩ else q ⟨k.val / 2, by omega⟩
      else
        if (k.val - 2 * v) % 2 = 0 then r ⟨(k.val - 2 * v) / 2, by rw [hlen] at k; omega⟩
        else u ⟨(k.val - 2 * v) / 2, by rw [hlen] at k; omega⟩
    refine ⟨coef, ?_⟩
    rw [hsum_eq, ← heq]
    congr 1
    · apply Finset.sum_congr rfl; intro i _
      rw [hget_t i, hget_f i]
      have hlt1 : 2 * i.val < 2 * v := by omega
      have hlt2 : 2 * i.val + 1 < 2 * v := by omega
      have hdiv2 : (2 * i.val + 1) / 2 = i.val := by omega
      simp [coef, hlt1, hlt2, hdiv2]
    · apply Finset.sum_congr rfl; intro j _
      rw [hget_s j, hget_z j]
      have hge1 : ¬ (2 * v + 2 * j.val < 2 * v) := by omega
      have hge2 : ¬ (2 * v + 2 * j.val + 1 < 2 * v) := by omega
      have hsub1 : 2 * v + 2 * j.val - 2 * v = 2 * j.val := by omega
      have hsub2 : 2 * v + 2 * j.val + 1 - 2 * v = 2 * j.val + 1 := by omega
      have hdiv2 : (2 * j.val + 1) / 2 = j.val := by omega
      simp [coef, hge1, hge2, hsub1, hsub2, hdiv2]

private lemma card_true_lits_bounds {n : ℕ} (a : Fin n → Bool)
    (cl : (Fin n × Bool) × (Fin n × Bool) × (Fin n × Bool)) :
    (∑ i : Fin n, if litInClause (i, a i) cl then (1 : ℕ) else 0) ≤ 3 ∧
    ((evalLit a cl.1 = true ∨ evalLit a cl.2.1 = true ∨ evalLit a cl.2.2 = true) ↔
      1 ≤ ∑ i : Fin n, if litInClause (i, a i) cl then (1 : ℕ) else 0) := by
  let S : Finset (Fin n) := Finset.univ.filter fun i => litInClause (i, a i) cl = true
  have hsum : (∑ i : Fin n, if litInClause (i, a i) cl then (1 : ℕ) else 0) = S.card := by
    simp [S]
  rw [hsum]
  have hsub : S ⊆ {cl.1.1, cl.2.1.1, cl.2.2.1} := by
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, litInClause,
      decide_eq_true_eq] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hi with h | h | h
    · left; exact congrArg Prod.fst h
    · right; left; exact congrArg Prod.fst h
    · right; right; exact congrArg Prod.fst h
  have hcard : S.card ≤ 3 :=
    (Finset.card_le_card hsub).trans (by
      calc ({cl.1.1, cl.2.1.1, cl.2.2.1} : Finset (Fin n)).card
          ≤ ({cl.2.1.1, cl.2.2.1} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({cl.2.2.1} : Finset (Fin n)).card + 1 + 1 := by
            have := Finset.card_insert_le cl.2.1.1 {cl.2.2.1}; omega
        _ = 3 := by simp)
  refine ⟨hcard, ?_⟩
  have hlit : ∀ l : Fin n × Bool, evalLit a l = true ↔ l = (l.1, a l.1) := fun l => by
    rcases l with ⟨idx, pol⟩
    cases pol <;> cases h : a idx <;> simp [evalLit, h]
  constructor
  · intro hsat
    rw [Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
    rcases hsat with h | h | h
    · refine ⟨cl.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp only [litInClause, decide_eq_true_eq]; left; exact ((hlit cl.1).mp h).symm
    · refine ⟨cl.2.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp only [litInClause, decide_eq_true_eq]; right; left; exact ((hlit cl.2.1).mp h).symm
    · refine ⟨cl.2.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp only [litInClause, decide_eq_true_eq]; right; right; exact ((hlit cl.2.2).mp h).symm
  · intro hpos
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, litInClause,
      decide_eq_true_eq] at hi
    rcases hi with h | h | h
    · left; rw [← h]; cases ha : a i <;> simp [evalLit, ha]
    · right; left; rw [← h]; cases ha : a i <;> simp [evalLit, ha]
    · right; right; rw [← h]; cases ha : a i <;> simp [evalLit, ha]

private lemma satToUSS_iff (Φ : ThreeSATInstance) :
    Φ.IsSatisfiable ↔ (satToUSS Φ).HasSolution := by
  dsimp only [satToUSS, UnboundedSubsetSumInstance.HasSolution]
  rw [sum_satWeights_equiv]
  set v := Φ.numVars
  set c := Φ.clauses.length
  set K := v + 2 * c
  set B := satBase v c
  have hBgt : K + 3 < B := satBase_gt v c
  have hB1 : 1 < B := by omega
  constructor
  · rintro ⟨a, ha⟩
    let p : Fin v → ℕ := fun i => if a i then 1 else 0
    let q : Fin v → ℕ := fun i => if a i then 0 else 1
    let m (j : Fin c) : ℕ :=
      ∑ i : Fin v, if litInClause (i, a i) (Φ.clauses.get j) then 1 else 0
    let r : Fin c → ℕ := fun j => 3 - m j
    let u : Fin c → ℕ := fun j => m j - 1
    refine ⟨p, q, r, u, ?_⟩
    have hpq : ∀ i : Fin v, p i + q i = 1 := fun i => by cases h : a i <;> simp [p, q, h]
    have hm_bounds : ∀ j : Fin c, 1 ≤ m j ∧ m j ≤ 3 := fun j => by
      have hb := card_true_lits_bounds a (Φ.clauses.get j)
      exact ⟨hb.2.mp (ha _ (List.get_mem _ j)), hb.1⟩
    have hru : ∀ j : Fin c, r j + u j = 2 ∧ m j + r j = 3 := fun j => by
      have ⟨h1, h2⟩ := hm_bounds j; dsimp [r, u]; omega
    have hvar : ∀ i : Fin v,
        p i * satItemVar Φ i true + q i * satItemVar Φ i false = satItemVar Φ i (a i) := fun i => by
      cases h : a i <;> simp [p, q, h]
    simp_rw [hvar]
    have hsum_var : (∑ i : Fin v, satItemVar Φ i (a i)) =
        v * B ^ K + (∑ i : Fin v, B ^ i.val) + (∑ j : Fin c, m j * B ^ (v + j.val)) := by
      simp only [satItemVar, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp only [m, Finset.sum_mul, ite_mul, one_mul, zero_mul]
      rfl
    have hsum_cl : (∑ j : Fin c, (r j * satItemSlack Φ j + u j * satItemPad Φ j)) =
        (2 * c) * B ^ K + (∑ j : Fin c, r j * B ^ (v + j.val)) +
          (∑ j : Fin c, 2 * B ^ (v + c + j.val)) := by
      have hterm : ∀ j : Fin c, r j * satItemSlack Φ j + u j * satItemPad Φ j =
          2 * B ^ K + r j * B ^ (v + j.val) + 2 * B ^ (v + c + j.val) := fun j => by
        have h1 := (hru j).1
        simp only [satItemSlack, satItemPad]
        calc r j * (B ^ K + B ^ (v + j.val) + B ^ (v + c + j.val)) +
              u j * (B ^ K + B ^ (v + c + j.val))
            = (r j + u j) * B ^ K + r j * B ^ (v + j.val) +
              (r j + u j) * B ^ (v + c + j.val) := by ring
          _ = 2 * B ^ K + r j * B ^ (v + j.val) + 2 * B ^ (v + c + j.val) := by rw [h1]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]
      ring
    rw [hsum_var, hsum_cl]
    have hcl_comb : (∑ j : Fin c, m j * B ^ (v + j.val)) +
        (∑ j : Fin c, r j * B ^ (v + j.val)) = ∑ j : Fin c, 3 * B ^ (v + j.val) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have h2 := (hru j).2
      calc m j * B ^ (v + j.val) + r j * B ^ (v + j.val)
          = (m j + r j) * B ^ (v + j.val) := by ring
        _ = 3 * B ^ (v + j.val) := by rw [h2]
    unfold satTarget
    calc v * B ^ K + ∑ i : Fin v, B ^ i.val + ∑ j : Fin c, m j * B ^ (v + j.val) +
          (2 * c * B ^ K + ∑ j : Fin c, r j * B ^ (v + j.val) +
            ∑ j : Fin c, 2 * B ^ (v + c + j.val))
        = (v + 2 * c) * B ^ K + ∑ i : Fin v, B ^ i.val +
          ((∑ j : Fin c, m j * B ^ (v + j.val)) + ∑ j : Fin c, r j * B ^ (v + j.val)) +
          ∑ j : Fin c, 2 * B ^ (v + c + j.val) := by ring
      _ = (v + 2 * c) * B ^ K + ∑ i : Fin v, B ^ i.val +
          ∑ j : Fin c, 3 * B ^ (v + j.val) + ∑ j : Fin c, 2 * B ^ (v + c + j.val) := by
          rw [hcl_comb]
  · rintro ⟨p, q, r, u, hsum⟩
    let S : ℕ := (∑ i : Fin v, (p i + q i)) + (∑ j : Fin c, (r j + u j))
    let d1 : ℕ → ℕ := fun pos =>
      if pos = K then S
      else if h : pos < v then p ⟨pos, h⟩ + q ⟨pos, h⟩
      else if h : pos < v + c then
        (∑ i : Fin v, ((if litInClause (i, true) (Φ.clauses.get ⟨pos - v, by omega⟩)
            then p i else 0) +
          (if litInClause (i, false) (Φ.clauses.get ⟨pos - v, by omega⟩)
            then q i else 0))) + r ⟨pos - v, by omega⟩
      else if h : pos < v + 2 * c then
        r ⟨pos - (v + c), by omega⟩ + u ⟨pos - (v + c), by omega⟩
      else 0
    have hlhs : (∑ i : Fin v, (p i * satItemVar Φ i true + q i * satItemVar Φ i false)) +
        (∑ j : Fin c, (r j * satItemSlack Φ j + u j * satItemPad Φ j)) =
        ∑ pos ∈ Finset.range (K + 1), d1 pos * B ^ pos := by
      have hsplit : ∀ pos ∈ Finset.range (K + 1),
          d1 pos * B ^ pos =
            (if pos = K then S * B ^ K else 0) +
            (if h : pos < v then (p ⟨pos, h⟩ + q ⟨pos, h⟩) * B ^ pos else 0) +
            (if h : v ≤ pos ∧ pos < v + c then
              ((∑ i : Fin v,
                ((if litInClause (i, true) (Φ.clauses.get ⟨pos - v, by omega⟩) then p i else 0) +
                (if litInClause (i, false) (Φ.clauses.get ⟨pos - v, by omega⟩) then q i else 0))) +
                r ⟨pos - v, by omega⟩) * B ^ pos else 0) +
            (if h : v + c ≤ pos ∧ pos < v + 2 * c then
              (r ⟨pos - (v + c), by omega⟩ + u ⟨pos - (v + c), by omega⟩) * B ^ pos else 0) := by
        intro pos _
        dsimp only [d1]
        by_cases h1 : pos = K
        · subst h1
          simp [show ¬ (K < v) by omega, show ¬ (K < v + c) by omega,
            show ¬ (K < v + 2 * c) by omega]
        · by_cases h2 : pos < v
          · simp [h1, h2, show ¬ (v ≤ pos) by omega, show ¬ (v + c ≤ pos) by omega]
          · by_cases h3 : pos < v + c
            · simp [h1, h2, h3, show v ≤ pos by omega, show ¬ (v + c ≤ pos) by omega]
            · by_cases h4 : pos < v + 2 * c
              · simp [h1, h2, h3, h4, show v + c ≤ pos by omega]
              · simp [h1, h2, h3, h4]
      rw [Finset.sum_congr rfl hsplit]
      conv_rhs =>
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have t1 : (∑ pos ∈ Finset.range (K + 1), if pos = K then S * B ^ K else 0) = S * B ^ K := by
        simp
      have t2 : (∑ pos ∈ Finset.range (K + 1),
          if h : pos < v then (p ⟨pos, h⟩ + q ⟨pos, h⟩) * B ^ pos else 0) =
          ∑ i : Fin v, (p i + q i) * B ^ i.val := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun pos => pos < v) (Finset.range (K + 1)))
          (fun pos hmem hnot => by
            have hnv : ¬ pos < v := fun h => hnot (Finset.mem_filter.mpr ⟨hmem, h⟩)
            simp [hnv])]
        refine Finset.sum_bij (fun pos hp => ⟨pos, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Fin.val h
        · intro i _
          exact ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), i.isLt⟩, rfl⟩
        · intro pos hp; simp [(Finset.mem_filter.mp hp).2]
      have t3 : (∑ pos ∈ Finset.range (K + 1),
          if h : v ≤ pos ∧ pos < v + c then
            ((∑ i : Fin v,
              ((if litInClause (i, true) (Φ.clauses.get ⟨pos - v, by omega⟩) then p i else 0) +
              (if litInClause (i, false) (Φ.clauses.get ⟨pos - v, by omega⟩) then q i else 0))) +
              r ⟨pos - v, by omega⟩) * B ^ pos else 0) =
          (∑ j : Fin c,
            ((∑ i : Fin v,
              ((if litInClause (i, true) (Φ.clauses.get j) then p i else 0) +
              (if litInClause (i, false) (Φ.clauses.get j) then q i else 0))) +
              r j) * B ^ (v + j.val)) := by
        rw [← Finset.sum_subset
          (Finset.filter_subset (fun pos => v ≤ pos ∧ pos < v + c) (Finset.range (K + 1)))
          (fun pos hmem hnot => by
            have hnp : ¬ (v ≤ pos ∧ pos < v + c) := fun h => hnot (Finset.mem_filter.mpr ⟨hmem, h⟩)
            simp [hnp])]
        refine Finset.sum_bij
          (fun pos hp => ⟨pos - v, by have := (Finset.mem_filter.mp hp).2; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          have := congrArg Fin.val heq; simp at this; omega
        · intro j _
          refine ⟨v + j.val,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, ?_⟩
          ext; simp
        · intro pos hp
          have h := (Finset.mem_filter.mp hp).2
          have hadd : v + (pos - v) = pos := by omega
          simp [h, hadd]
      have t4 : (∑ pos ∈ Finset.range (K + 1),
          if h : v + c ≤ pos ∧ pos < v + 2 * c then
            (r ⟨pos - (v + c), by omega⟩ + u ⟨pos - (v + c), by omega⟩) * B ^ pos else 0) =
          ∑ j : Fin c, (r j + u j) * B ^ (v + c + j.val) := by
        rw [← Finset.sum_subset
          (Finset.filter_subset (fun pos => v + c ≤ pos ∧ pos < v + 2 * c) (Finset.range (K + 1)))
          (fun pos hmem hnot => by
            have hnp : ¬ (v + c ≤ pos ∧ pos < v + 2 * c) :=
              fun h => hnot (Finset.mem_filter.mpr ⟨hmem, h⟩)
            simp [hnp])]
        refine Finset.sum_bij
          (fun pos hp => ⟨pos - (v + c), by have := (Finset.mem_filter.mp hp).2; omega⟩)
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          have := congrArg Fin.val heq; simp at this; omega
        · intro j _
          refine ⟨v + c + j.val,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, ?_⟩
          ext; simp
        · intro pos hp
          have h := (Finset.mem_filter.mp hp).2
          have hadd : v + c + (pos - (v + c)) = pos := by omega
          simp [h, hadd]
      rw [t1, t2, t3, t4]
      simp only [satItemVar, satItemSlack, satItemPad, mul_add, add_mul, Finset.mul_sum,
        Finset.sum_mul, Finset.sum_add_distrib, S]
      have hcomm1 : (∑ i : Fin v, ∑ j : Fin c,
          p i * if litInClause (i, true) (Φ.clauses.get j) then B ^ (v + j.val) else 0) =
          ∑ j : Fin c, ∑ i : Fin v,
            (if litInClause (i, true) (Φ.clauses.get j) then p i else 0) * B ^ (v + j.val) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro i _
        split_ifs <;> simp
      have hcomm2 : (∑ i : Fin v, ∑ j : Fin c,
          q i * if litInClause (i, false) (Φ.clauses.get j) then B ^ (v + j.val) else 0) =
          ∑ j : Fin c, ∑ i : Fin v,
            (if litInClause (i, false) (Φ.clauses.get j) then q i else 0) * B ^ (v + j.val) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro i _
        split_ifs <;> simp
      rw [hcomm1, hcomm2]
      ring
    have hS_le : S ≤ K := by
      have hlow : S * B ^ K ≤ satTarget Φ := by
        rw [← hsum, hlhs, Finset.sum_range_succ]
        have : d1 K = S := by simp [d1]
        rw [this]; omega
      have hhigh : satTarget Φ < (K + 1) * B ^ K := by
        rw [satTarget_eq_sum_digits, Finset.sum_range_succ]
        have htop : satTargetDigit v c K = K := by simp [satTargetDigit, K]
        rw [htop]
        have hrem : (∑ p ∈ Finset.range K, satTargetDigit v c p * B ^ p) < B ^ K := by
          have hle : ∀ p ∈ Finset.range K, satTargetDigit v c p * B ^ p ≤ (B - 1) * B ^ p := by
            intro p hp
            apply Nat.mul_le_mul_right
            unfold satTargetDigit; split_ifs <;> omega
          have hgeom : ∀ m : ℕ, (∑ p ∈ Finset.range m, (B - 1) * B ^ p) + 1 = B ^ m := by
            intro m
            induction m with
            | zero => simp
            | succ m ih =>
              rw [Finset.sum_range_succ]
              have hBge1 : 1 ≤ B := by omega
              have : (B - 1) * B ^ m + B ^ m = B * B ^ m := by
                zify [hBge1]; ring
              rw [pow_succ']
              linarith
          have hs := Finset.sum_le_sum hle
          have hg := hgeom K
          omega
        linarith
      have hBpow : 0 < B ^ K := by positivity
      have hmul : S * B ^ K < (K + 1) * B ^ K := lt_of_le_of_lt hlow hhigh
      have : S < K + 1 := Nat.lt_of_mul_lt_mul_right hmul
      omega
    have hd1_lt : ∀ pos < K, d1 pos < B := by
      intro pos hpos
      have hne : pos ≠ K := by omega
      dsimp only [d1]
      rw [if_neg hne]
      split_ifs with h1 h2
      · have hle : p ⟨pos, h1⟩ + q ⟨pos, h1⟩ ≤ ∑ i : Fin v, (p i + q i) :=
          Finset.single_le_sum (f := fun i => p i + q i) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ _)
        dsimp [S] at hS_le; omega
      · have hle1 : (∑ i : Fin v,
            ((if litInClause (i, true) (Φ.clauses.get ⟨pos - v, by omega⟩) then p i else 0) +
            (if litInClause (i, false) (Φ.clauses.get ⟨pos - v, by omega⟩) then q i else 0))) ≤
            ∑ i : Fin v, (p i + q i) := by
          apply Finset.sum_le_sum; intro i _; split_ifs <;> omega
        have hle2 : r ⟨pos - v, by omega⟩ ≤ ∑ j : Fin c, (r j + u j) :=
          (Nat.le_add_right _ _).trans
            (Finset.single_le_sum (f := fun j : Fin c => r j + u j)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨pos - v, by omega⟩ : Fin c)))
        dsimp [S] at hS_le; omega
      · have hle : r ⟨pos - (v + c), by omega⟩ + u ⟨pos - (v + c), by omega⟩ ≤
            ∑ j : Fin c, (r j + u j) :=
          Finset.single_le_sum (f := fun j : Fin c => r j + u j) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ _)
        dsimp [S] at hS_le; omega
    have hd2_lt : ∀ pos < K, satTargetDigit v c pos < B := by
      intro pos hpos
      unfold satTargetDigit
      split_ifs <;> omega
    have heq_digits := base_repr_unique hB1 K d1 (satTargetDigit v c) hd1_lt hd2_lt
      (by rw [← hlhs, hsum, satTarget_eq_sum_digits])
    let a : Fin v → Bool := fun i => decide (p i = 1)
    have hpq_eq : ∀ i : Fin v, p i + q i = 1 := fun i => by
      have hd := heq_digits i.val (by omega)
      have hne : i.val ≠ K := by omega
      have hne' : i.val ≠ v + 2 * c := hne
      simpa [d1, satTargetDigit, hne, hne', i.isLt] using hd
    have hpa : ∀ i : Fin v, p i = (if a i then 1 else 0) ∧ q i = (if a i then 0 else 1) := by
      intro i
      have h := hpq_eq i
      by_cases hp1 : p i = 1
      · simp [a, hp1]; omega
      · have hp0 : p i = 0 := by omega
        simp [a, hp0]; omega
    refine ⟨a, fun cl hcl => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hcl
    have hru_eq : r j + u j = 2 := by
      have hd := heq_digits (v + c + j.val) (by omega)
      have hne : v + c + j.val ≠ K := by omega
      have hne' : v + c + j.val ≠ v + 2 * c := hne
      have h1 : ¬ (v + c + j.val < v) := by omega
      have h2 : ¬ (v + c + j.val < v + c) := by omega
      have h3 : v + c + j.val < v + 2 * c := by omega
      have hsub : v + c + j.val - (v + c) = j.val := by omega
      simpa [d1, satTargetDigit, hne, hne', h1, h2, h3, hsub] using hd
    have hcl_eq :
        (∑ i : Fin v, if litInClause (i, a i) (Φ.clauses.get j) then 1 else 0) + r j = 3 := by
      have hd := heq_digits (v + j.val) (by omega)
      have hne : v + j.val ≠ K := by omega
      have hne' : v + j.val ≠ v + 2 * c := hne
      have h1 : ¬ (v + j.val < v) := by omega
      have h2 : v + j.val < v + c := by omega
      have hsub : v + j.val - v = j.val := by omega
      simp only [d1, satTargetDigit, hne, hne', h1, h2, ↓reduceDIte, ↓reduceIte, hsub] at hd
      rw [← hd]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      obtain ⟨hp, hq⟩ := hpa i
      cases hai : a i <;> simp [hp, hq, hai]
    have hpos : 1 ≤ ∑ i : Fin v, if litInClause (i, a i) (Φ.clauses.get j) then 1 else 0 := by
      omega
    exact (card_true_lits_bounds a (Φ.clauses.get j)).2.mpr hpos

end SATToUSS

/-! ## Part D: Pure Math — Spanning-Forest Polynomial Witness Bound for `InNP` -/

section WitnessBound

private def stepEdge {n m : ℕ} (gens : Fin m → Fin n × Fin n × ℤ)
    (F : Finset (Fin m)) (x y : Fin n) : Prop :=
  ∃ k ∈ F, ((gens k).1 = x ∧ (gens k).2.1 = y) ∨ ((gens k).2.1 = x ∧ (gens k).1 = y)

private def reach {n m : ℕ} (gens : Fin m → Fin n × Fin n × ℤ)
    (F : Finset (Fin m)) (x y : Fin n) : Prop :=
  Relation.ReflTransGen (stepEdge gens F) x y

private lemma reach_symm {n m : ℕ} (gens : Fin m → Fin n × Fin n × ℤ)
    (F : Finset (Fin m)) {x y : Fin n} (h : reach gens F x y) : reach gens F y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hstep ih =>
    have hrev : stepEdge gens F c b := by
      obtain ⟨k, hk, h1 | h2⟩ := hstep
      · exact ⟨k, hk, Or.inr ⟨h1.2, h1.1⟩⟩
      · exact ⟨k, hk, Or.inl ⟨h2.2, h2.1⟩⟩
    exact Relation.ReflTransGen.head hrev ih

private lemma reach_mono {n m : ℕ} (gens : Fin m → Fin n × Fin n × ℤ)
    {F₁ F₂ : Finset (Fin m)} (hsub : F₁ ⊆ F₂) {x y : Fin n}
    (h : reach gens F₁ x y) : reach gens F₂ x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨k, hk, hlr⟩ := hstep
    exact ih.tail ⟨k, hsub hk, hlr⟩

private lemma reach_insert_iff {n m : ℕ} (gens : Fin m → Fin n × Fin n × ℤ)
    (F : Finset (Fin m)) (e : Fin m) (x y : Fin n) :
    reach gens (insert e F) x y ↔
      reach gens F x y ∨
      (reach gens F x (gens e).1 ∧ reach gens F (gens e).2.1 y) ∨
      (reach gens F x (gens e).2.1 ∧ reach gens F (gens e).1 y) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | @tail b c _ hstep ih =>
      obtain ⟨k, hk, hlr⟩ := hstep
      rcases Finset.mem_insert.mp hk with rfl | hkF
      · rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
          · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
          · exact Or.inl h1
        · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)
      · have hs : stepEdge gens F b c := ⟨k, hkF, hlr⟩
        rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (h1.tail hs)
        · exact Or.inr (Or.inl ⟨h1, h2.tail hs⟩)
        · exact Or.inr (Or.inr ⟨h1, h2.tail hs⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact reach_mono gens (Finset.subset_insert e F) h
    · exact ((reach_mono gens (Finset.subset_insert e F) h1).tail
        ⟨e, Finset.mem_insert_self e F, Or.inl ⟨rfl, rfl⟩⟩).trans
        (reach_mono gens (Finset.subset_insert e F) h2)
    · exact ((reach_mono gens (Finset.subset_insert e F) h1).tail
        ⟨e, Finset.mem_insert_self e F, Or.inr ⟨rfl, rfl⟩⟩).trans
        (reach_mono gens (Finset.subset_insert e F) h2)

private lemma exists_spanning_forest {n m : ℕ} (gens : Fin m → Fin n × Fin n × ℤ) :
    ∃ F : Finset (Fin m),
      (∀ k : Fin m, reach gens F (gens k).1 (gens k).2.1) ∧
      (∀ f ∈ F, ¬ reach gens (F.erase f) (gens f).1 (gens f).2.1) := by
  classical
  suffices ∀ (S : Finset (Fin m)),
      ∃ F ⊆ S,
        (∀ k ∈ S, reach gens F (gens k).1 (gens k).2.1) ∧
        (∀ f ∈ F, ¬ reach gens (F.erase f) (gens f).1 (gens f).2.1) by
    obtain ⟨F, _, h1, h2⟩ := this Finset.univ
    exact ⟨F, fun k => h1 k (Finset.mem_univ k), h2⟩
  intro S
  induction S using Finset.induction with
  | empty => exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | insert e S he ih =>
    obtain ⟨F, hFS, hreach, hacyc⟩ := ih
    by_cases hconn : reach gens F (gens e).1 (gens e).2.1
    · refine ⟨F, hFS.trans (Finset.subset_insert e S), fun k hk => ?_, hacyc⟩
      rcases Finset.mem_insert.mp hk with rfl | hkS
      · exact hconn
      · exact hreach k hkS
    · refine ⟨insert e F, Finset.insert_subset_insert e hFS, fun k hk => ?_, fun f hf => ?_⟩
      · rcases Finset.mem_insert.mp hk with rfl | hkS
        · exact Relation.ReflTransGen.single ⟨k, Finset.mem_insert_self k F, Or.inl ⟨rfl, rfl⟩⟩
        · exact reach_mono gens (Finset.subset_insert e F) (hreach k hkS)
      · have heF : e ∉ F := fun h => he (hFS h)
        rcases Finset.mem_insert.mp hf with rfl | hfF
        · rw [Finset.erase_insert heF]; exact hconn
        · have hne : e ≠ f := fun h => heF (h ▸ hfF)
          rw [Finset.erase_insert_of_ne hne, reach_insert_iff]
          rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact hacyc f hfF h1
          · apply hconn
            have hsub : F.erase f ⊆ F := Finset.erase_subset f F
            exact (reach_symm gens F (reach_mono gens hsub h1)).trans
              ((Relation.ReflTransGen.single ⟨f, hfF, Or.inl ⟨rfl, rfl⟩⟩).trans
                (reach_symm gens F (reach_mono gens hsub h2)))
          · apply hconn
            have hsub : F.erase f ⊆ F := Finset.erase_subset f F
            exact (reach_mono gens hsub h2).trans
              ((Relation.ReflTransGen.single ⟨f, hfF, Or.inr ⟨rfl, rfl⟩⟩).trans
                (reach_mono gens hsub h1))

private lemma exists_short_path {n m : ℕ} (gens : Fin m → Fin n × Fin n × ℤ)
    (F : Finset (Fin m)) {x y : Fin n} (h : reach gens F x y) :
    ∃ (vs : List (Fin n)) (es : List (Fin m)),
      vs.Nodup ∧ vs.length ≤ n ∧ es.length + 1 = vs.length ∧
      vs.head? = some x ∧ vs.getLast? = some y ∧
      (∀ e ∈ es, e ∈ F) ∧
      (∀ i (hi : i < es.length) (h1 : i < vs.length) (h2 : i + 1 < vs.length),
        let u := vs[i]'h1
        let v := vs[i + 1]'h2
        let e := es[i]'hi
        ((gens e).1 = u ∧ (gens e).2.1 = v) ∨ ((gens e).2.1 = u ∧ (gens e).1 = v)) := by
  have hex : ∃ (vs : List (Fin n)) (es : List (Fin m)),
      es.length + 1 = vs.length ∧ vs.head? = some x ∧ vs.getLast? = some y ∧
      (∀ e ∈ es, e ∈ F) ∧
      (∀ i (hi : i < es.length) (h1 : i < vs.length) (h2 : i + 1 < vs.length),
        let u := vs[i]'h1
        let v := vs[i + 1]'h2
        let e := es[i]'hi
        ((gens e).1 = u ∧ (gens e).2.1 = v) ∨ ((gens e).2.1 = u ∧ (gens e).1 = v)) := by
    induction h with
    | refl =>
      exact ⟨[x], [], rfl, rfl, rfl, by simp, fun i hi _ _ => by simp at hi⟩
    | @tail b c _ hstep ih =>
      obtain ⟨vs, es, hlen, hhead, hlast, hF, hadj⟩ := ih
      obtain ⟨k, hkF, hlr⟩ := hstep
      refine ⟨vs ++ [c], es ++ [k], by simp; omega, ?_, by simp, ?_, ?_⟩
      · cases vs with
        | nil => simp at hhead
        | cons v0 rest => simpa using hhead
      · intro e he
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hF e he
        · exact hkF
      · intro i hi h1' h2'
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < es.length
        · have h1 : (vs ++ [c])[i]'h1' = vs[i]'(by omega) :=
            List.getElem_append_left (by omega)
          have h2 : (vs ++ [c])[i + 1]'h2' = vs[i + 1]'(by omega) :=
            List.getElem_append_left (by omega)
          have h3 : (es ++ [k])[i]'(by simp; omega) = es[i]'hlt :=
            List.getElem_append_left hlt
          simpa only [h1, h2, h3] using hadj i hlt (by omega) (by omega)
        · have hieq : i = es.length := by omega
          subst hieq
          have h1 : (vs ++ [c])[es.length]'h1' = b := by
            rw [List.getElem_append_left (by omega)]
            have hne : vs ≠ [] := by intro h; simp [h] at hhead
            have hgl := List.getLast?_eq_some_getLast hne
            rw [hlast, Option.some.injEq] at hgl
            rw [hgl, List.getLast_eq_getElem]
            congr 1; omega
          have h2 : (vs ++ [c])[es.length + 1]'h2' = c := by
            rw [List.getElem_append_right (by omega)]
            have hz : es.length + 1 - vs.length = 0 := by omega
            simp [hz]
          have h3 : (es ++ [k])[es.length]'(by simp) = k := by
            rw [List.getElem_append_right (le_refl _)]
            simp
          simpa only [h1, h2, h3] using hlr
  classical
  let P (L : ℕ) : Prop :=
    ∃ (vs : List (Fin n)) (es : List (Fin m)),
      es.length = L ∧ es.length + 1 = vs.length ∧ vs.head? = some x ∧ vs.getLast? = some y ∧
      (∀ e ∈ es, e ∈ F) ∧
      (∀ i (hi : i < es.length) (h1 : i < vs.length) (h2 : i + 1 < vs.length),
        let u := vs[i]'h1
        let v := vs[i + 1]'h2
        let e := es[i]'hi
        ((gens e).1 = u ∧ (gens e).2.1 = v) ∨ ((gens e).2.1 = u ∧ (gens e).1 = v))
  have hP : ∃ L, P L := by
    obtain ⟨vs, es, h1, h2, h3, h4, h5⟩ := hex
    exact ⟨es.length, vs, es, rfl, h1, h2, h3, h4, h5⟩
  let L0 := Nat.find hP
  obtain ⟨vs, es, hL0, hlen, hhead, hlast, hF, hadj⟩ := Nat.find_spec hP
  have hnodup : vs.Nodup := by
    by_contra hnd
    rw [List.nodup_iff_injective_get, Function.Injective] at hnd
    push Not at hnd
    obtain ⟨a, b, hab, hne⟩ := hnd
    wlog hlt : a.val < b.val generalizing a b
    · exact this b a hab.symm hne.symm (by omega)
    let vs' := vs.take a.val ++ vs.drop b.val
    let es' := es.take a.val ++ es.drop b.val
    have hlt_len : es'.length < L0 := by
      simp only [es', List.length_append, List.length_take, List.length_drop]
      omega
    have hP' : P es'.length := by
      refine ⟨vs', es', rfl, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [vs', es', List.length_append, List.length_take, List.length_drop]; omega
      · cases ha0 : a.val with
        | zero =>
          have hvs0 : vs[0]'(by omega) = x := by
            cases vs with
            | nil => simp at hhead
            | cons v0 rest => simpa using hhead
          have hvb : vs[b.val]'b.isLt = x := by
            have : vs.get a = vs[0]'(by omega) := by simp [ha0]
            rw [← hvs0, ← this, hab]; simp
          simp only [vs', ha0, List.take_zero, List.nil_append]
          rw [List.head?_eq_some_iff]
          refine ⟨(vs.drop b.val).tail, ?_⟩
          rw [List.drop_eq_getElem_cons b.isLt, hvb]; simp
        | succ a' =>
          cases vs with
          | nil => simp at hhead
          | cons v0 rest => simpa [vs', ha0] using hhead
      · have hne_drop : vs.drop b.val ≠ [] := by
          intro h; have := congrArg List.length h; simp at this; omega
        rw [show vs' = vs.take a.val ++ vs.drop b.val from rfl,
          List.getLast?_append_of_ne_nil _ hne_drop, List.getLast?_drop,
          if_neg (by omega)]
        exact hlast
      · intro e he
        simp only [es', List.mem_append] at he
        rcases he with he | he
        · exact hF e (List.mem_of_mem_take he)
        · exact hF e (List.mem_of_mem_drop he)
      · intro i hi h1' h2'
        simp only [es', List.length_append, List.length_take, List.length_drop] at hi
        by_cases hia : i < a.val
        · have h1 : vs'[i]'h1' = vs[i]'(by omega) := by
            dsimp [vs']; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
          have h3 : es'[i]'(by simp [es']; omega) = es[i]'(by omega) := by
            dsimp [es']; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
          by_cases hia1 : i + 1 < a.val
          · have h2 : vs'[i + 1]'h2' = vs[i + 1]'(by omega) := by
              dsimp [vs']; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
            simpa only [h1, h2, h3] using hadj i (by omega) (by omega) (by omega)
          · have hieq : i + 1 = a.val := by omega
            have h2 : vs'[i + 1]'h2' = vs[i + 1]'(by omega) := by
              dsimp [vs']
              rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
              have hidx : b.val + (i + 1 - (vs.take a.val).length) = b.val := by simp; omega
              simp only [hidx]
              have hba : vs[b.val]'b.isLt = vs[a.val]'a.isLt := by
                simpa [List.get_eq_getElem] using hab.symm
              simpa [hieq] using hba
            simpa only [h1, h2, h3] using hadj i (by omega) (by omega) (by omega)
        · have hidx1 : b.val + (i - a.val) < es.length := by omega
          have h1 : vs'[i]'h1' = vs[b.val + (i - a.val)]'(by omega) := by
            dsimp [vs']
            rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
            congr 1; simp
          have h2 : vs'[i + 1]'h2' =
              vs[b.val + (i - a.val) + 1]'(by omega) := by
            dsimp [vs']
            rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
            congr 1; simp; omega
          have h3 : es'[i]'(by simp [es']; omega) = es[b.val + (i - a.val)]'hidx1 := by
            dsimp [es']
            rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
            congr 1; simp; omega
          simpa only [h1, h2, h3] using hadj (b.val + (i - a.val)) hidx1 (by omega) (by omega)
    exact Nat.find_min hP hlt_len hP'
  have hcard : vs.length ≤ n := by
    have h1 := hnodup.length_le_card
    simpa [Fintype.card_fin] using h1
  exact ⟨vs, es, hnodup, hcard, hlen, hhead, hlast, hF, hadj⟩

private lemma cons_getElem_eraseIdx_perm {α : Type*} :
    ∀ (L : List α) (i : ℕ) (hi : i < L.length), (L[i]'hi :: L.eraseIdx i).Perm L
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => List.Perm.refl _
  | x :: xs, i + 1, hi => by
    simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
    exact (List.Perm.swap x (xs[i]'(Nat.lt_of_succ_lt_succ hi)) (xs.eraseIdx i)).trans
      ((cons_getElem_eraseIdx_perm xs i (Nat.lt_of_succ_lt_succ hi)).cons x)

private def maxWeight (I : NiceLatticeInstance) : ℕ :=
  1 + I.gens.foldr (fun g acc => max g.2.2.natAbs acc) 0

private lemma weight_le_maxWeight (I : NiceLatticeInstance) (k : Fin I.gens.length) :
    (I.gens.get k).2.2.natAbs ≤ maxWeight I := by
  have hm := List.get_mem I.gens k
  suffices ∀ (L : List (Fin I.n × Fin I.n × ℤ)) (g : Fin I.n × Fin I.n × ℤ),
      g ∈ L → g.2.2.natAbs ≤ L.foldr (fun g acc => max g.2.2.natAbs acc) 0 by
    have := this I.gens (I.gens.get k) hm
    unfold maxWeight; omega
  intro L g hg
  induction L with
  | nil => simp at hg
  | cons x xs ih =>
    simp only [List.mem_cons] at hg
    simp only [List.foldr_cons]
    rcases hg with rfl | hg
    · exact le_max_left _ _
    · exact (ih hg).trans (le_max_right _ _)

private lemma maxWeight_pos (I : NiceLatticeInstance) : 1 ≤ maxWeight I := by
  unfold maxWeight; omega

private lemma exists_cycle_vec (I : NiceLatticeInstance) (F : Finset (Fin I.gens.length))
    (k : Fin I.gens.length) (hk : k ∉ F)
    (hreach : reach (fun r => I.gens.get r) F (I.gens.get k).1 (I.gens.get k).2.1) :
    ∃ γ : Fin I.gens.length → ℤ,
      (∑ j, γ j • I.genVecs j) = 0 ∧
      1 ≤ γ k ∧ γ k ≤ (maxWeight I : ℤ) ^ I.n ∧
      ∀ j, j ∉ F → j ≠ k → γ j = 0 := by
  let gens := fun r : Fin I.gens.length => I.gens.get r
  obtain ⟨vs, es, _, hvlen, helen, hhead, hlast, hF, hadj⟩ :=
    exists_short_path gens F (reach_symm gens F hreach)
  let Q : ℤ := (es.map fun e => ((gens e).2.2.natAbs : ℤ)).prod
  have hQ_pos : 1 ≤ Q := by
    dsimp [Q]
    suffices ∀ (L : List (Fin I.gens.length)),
        1 ≤ (L.map fun e => ((gens e).2.2.natAbs : ℤ)).prod from this es
    intro L
    induction L with
    | nil => simp
    | cons e rest ih =>
      simp only [List.map_cons, List.prod_cons]
      have hne : (gens e).2.2 ≠ 0 := (I.gens_valid _ (List.get_mem _ e)).2
      have hge1 : (1 : ℤ) ≤ ((gens e).2.2.natAbs : ℤ) := by
        exact_mod_cast Int.natAbs_pos.mpr hne
      nlinarith
  have hQ_le : Q ≤ (maxWeight I : ℤ) ^ I.n := by
    have h1 : Q ≤ (maxWeight I : ℤ) ^ es.length := by
      dsimp [Q]
      suffices ∀ (L : List (Fin I.gens.length)),
          (L.map fun e => ((gens e).2.2.natAbs : ℤ)).prod ≤ (maxWeight I : ℤ) ^ L.length
        from this es
      intro L
      induction L with
      | nil => simp
      | cons e rest ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
        have hw : ((gens e).2.2.natAbs : ℤ) ≤ (maxWeight I : ℤ) := by
          exact_mod_cast weight_le_maxWeight I e
        have hw_nn : (0 : ℤ) ≤ ((gens e).2.2.natAbs : ℤ) := by positivity
        have hp_nn : (0 : ℤ) ≤ (rest.map fun e => ((gens e).2.2.natAbs : ℤ)).prod := by
          apply List.prod_nonneg; intro x hx
          simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; positivity
        exact mul_le_mul hw ih hp_nn (by positivity)
    have hmw : (1 : ℤ) ≤ (maxWeight I : ℤ) := by exact_mod_cast maxWeight_pos I
    exact h1.trans (pow_le_pow_right₀ hmw (by omega))
  -- Build the cycle vector as a sum of individual path step contributions
  let wk : ℤ := (gens k).2.2
  let stepSign (i : Fin es.length) : ℤ :=
    let u := vs[i.val]'(by omega)
    let e := es[i.val]'i.isLt
    let we := (gens e).2.2
    let sgn : ℤ := if (gens e).1 = u then 1 else -1
    let wsgn : ℤ := if 0 ≤ we then 1 else -1
    sgn * wsgn
  let stepCoeff (i : Fin es.length) : ℤ :=
    let e := es[i.val]'i.isLt
    let Qdiv : ℤ := ((es.eraseIdx i.val).map fun r => ((gens r).2.2.natAbs : ℤ)).prod
    stepSign i * wk * Qdiv
  let γ : Fin I.gens.length → ℤ := fun j =>
    (if j = k then Q else 0) +
    ∑ i : Fin es.length, if es[i.val]'i.isLt = j then stepCoeff i else 0
  have hQ_factor : ∀ i : Fin es.length,
      ((gens (es[i.val]'i.isLt)).2.2.natAbs : ℤ) *
        ((es.eraseIdx i.val).map fun r => ((gens r).2.2.natAbs : ℤ)).prod = Q := by
    intro i
    dsimp [Q]
    have hperm := cons_getElem_eraseIdx_perm es i.val i.isLt
    have hmap := hperm.map (fun r => ((gens r).2.2.natAbs : ℤ))
    simpa [List.map_cons, List.prod_cons] using hmap.prod_eq
  have hstep_vec : ∀ i : Fin es.length,
      stepCoeff i • I.genVecs (es[i.val]'i.isLt) =
        niceVec (vs[i.val]'(by omega)) (vs[i.val + 1]'(by omega)) (wk * Q) := by
    intro i
    set e := es[i.val]'i.isLt
    set u := vs[i.val]'(by omega)
    set v := vs[i.val + 1]'(by omega)
    set we := (gens e).2.2
    have hne_e : (gens e).1 ≠ (gens e).2.1 := (I.gens_valid _ (List.get_mem _ e)).1
    have hw_abs : (if 0 ≤ we then (1 : ℤ) else -1) * we = (we.natAbs : ℤ) := by
      by_cases h0 : 0 ≤ we
      · simp [h0, Int.natAbs_of_nonneg h0]
      · simp [h0, Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0)]
    have hcoef_mul : stepCoeff i * we =
        (if (gens e).1 = u then (1 : ℤ) else -1) * (wk * Q) := by
      dsimp only [stepCoeff, stepSign]
      calc (if (gens e).1 = u then (1 : ℤ) else -1) *
            (if 0 ≤ we then (1 : ℤ) else -1) * wk *
            ((es.eraseIdx i.val).map fun r => ((gens r).2.2.natAbs : ℤ)).prod * we
          = (if (gens e).1 = u then (1 : ℤ) else -1) * wk *
            (((if 0 ≤ we then (1 : ℤ) else -1) * we) *
              ((es.eraseIdx i.val).map fun r => ((gens r).2.2.natAbs : ℤ)).prod) := by ring
        _ = (if (gens e).1 = u then (1 : ℤ) else -1) * (wk * Q) := by
            rw [hw_abs, hQ_factor i]; ring
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, NiceLatticeInstance.genVecs]
    have hge1 : (I.gens.get e).1 = (gens e).1 := rfl
    have hge2 : (I.gens.get e).2.1 = (gens e).2.1 := rfl
    have hge3 : (I.gens.get e).2.2 = we := rfl
    rw [hge1, hge2, hge3]
    rcases hadj i.val i.isLt (by omega) (by omega) with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · change (gens e).1 = u at hu
      change (gens e).2.1 = v at hv
      rw [if_pos hu] at hcoef_mul
      simp only [niceVec, hu, hv]
      by_cases hxu : x = u
      · subst hxu; simp only [↓reduceIte]; linarith
      · by_cases hxv : x = v
        · subst hxv; simp only [hxu, ↓reduceIte]; linarith
        · simp only [hxu, hxv, ↓reduceIte, mul_zero]
    · change (gens e).2.1 = u at hu
      change (gens e).1 = v at hv
      have hne_u : (gens e).1 ≠ u := by rw [← hu]; exact hne_e
      rw [if_neg hne_u] at hcoef_mul
      simp only [niceVec, hu, hv]
      by_cases hxu : x = u
      · subst hxu
        have huv : u ≠ v := by rw [← hu, ← hv]; exact hne_e.symm
        simp only [huv, ↓reduceIte]; linarith
      · by_cases hxv : x = v
        · subst hxv; simp only [hxu, ↓reduceIte]; linarith
        · simp only [hxu, hxv, ↓reduceIte, mul_zero]
  have hsum_zero : (∑ j, γ j • I.genVecs j) = 0 := by
    have hrewrite : (∑ j, γ j • I.genVecs j) =
        Q • I.genVecs k + ∑ i : Fin es.length, stepCoeff i • I.genVecs (es[i.val]'i.isLt) := by
      simp only [γ, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      congr 1
      simp only [Finset.sum_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp
    rw [hrewrite]
    simp_rw [hstep_vec]
    funext x
    let stepTerm (i : ℕ) : ℤ :=
      if hi : i < es.length then
        niceVec (vs[i]'(by omega)) (vs[i + 1]'(by omega)) (wk * Q) x
      else 0
    have htele : ∀ (L : ℕ) (hL : L ≤ es.length),
        (∑ i ∈ Finset.range L, stepTerm i) =
        (if x = vs[0]'(by omega) then wk * Q else 0) -
          (if x = vs[L]'(by omega) then wk * Q else 0) := by
      intro L hL
      induction L with
      | zero => simp
      | succ L ih =>
        rw [Finset.sum_range_succ, ih (by omega)]
        have hLlt : L < es.length := by omega
        have hne : vs[L]'(by omega) ≠ vs[L + 1]'(by omega) := by
          rcases hadj L hLlt (by omega) (by omega) with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [← hu, ← hv]; exact (I.gens_valid _ (List.get_mem _ _)).1
          · rw [← hu, ← hv]; exact (I.gens_valid _ (List.get_mem _ _)).1.symm
        have hstep_x : stepTerm L =
            (if x = vs[L]'(by omega) then wk * Q else 0) -
              (if x = vs[L + 1]'(by omega) then wk * Q else 0) := by
          simp only [stepTerm, hLlt, ↓reduceDIte, niceVec]
          by_cases h1 : x = vs[L]'(by omega)
          · subst h1; simp [hne]
          · by_cases h2 : x = vs[L + 1]'(by omega)
            · subst h2; simp [hne.symm]
            · simp [h1, h2]
        rw [hstep_x]; ring
    have hsum_fin : (∑ i : Fin es.length,
        niceVec (vs[i.val]'(by omega)) (vs[i.val + 1]'(by omega)) (wk * Q) x) =
        ∑ i ∈ Finset.range es.length, stepTerm i := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro i _
      simp [stepTerm, i.isLt]
    have hvs0 : vs[0]'(by omega) = (gens k).2.1 := by
      cases vs with
      | nil => simp at hhead
      | cons v0 rest =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        exact hhead
    have hvsl : vs[es.length]'(by omega) = (gens k).1 := by
      have hne : vs ≠ [] := by intro h; simp [h] at hhead
      have hgl := List.getLast?_eq_some_getLast hne
      rw [hlast, Option.some.injEq] at hgl
      rw [hgl, List.getLast_eq_getElem]
      congr 1; omega
    have hne_k : (gens k).1 ≠ (gens k).2.1 := (I.gens_valid _ (List.get_mem _ k)).1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Finset.sum_apply, smul_eq_mul,
      hsum_fin, htele es.length le_rfl, hvs0, hvsl, NiceLatticeInstance.genVecs]
    have hgk1 : (I.gens.get k).1 = (gens k).1 := rfl
    have hgk2 : (I.gens.get k).2.1 = (gens k).2.1 := rfl
    have hgk3 : (I.gens.get k).2.2 = wk := rfl
    rw [hgk1, hgk2, hgk3]
    simp only [niceVec]
    by_cases hx1 : x = (gens k).1
    · subst hx1; simp [hne_k]; ring
    · by_cases hx2 : x = (gens k).2.1
      · subst hx2; simp [hne_k.symm]; ring
      · simp [hx1, hx2]
  have hγk : γ k = Q := by
    have hzero : ∀ i : Fin es.length, (if es[i.val]'i.isLt = k then stepCoeff i else 0) = 0 := by
      intro i
      have hne : es[i.val]'i.isLt ≠ k := fun heq => hk (heq ▸ hF _ (List.getElem_mem _))
      simp [hne]
    simp [γ, hzero]
  have hγ_supp : ∀ j, j ∉ F → j ≠ k → γ j = 0 := by
    intro j hjF hjk
    have hzero : ∀ i : Fin es.length, (if es[i.val]'i.isLt = j then stepCoeff i else 0) = 0 := by
      intro i
      have hne : es[i.val]'i.isLt ≠ j := fun heq => hjF (heq ▸ hF _ (List.getElem_mem _))
      simp [hne]
    simp [γ, hjk, hzero]
  exact ⟨γ, hsum_zero, hγk ▸ hQ_pos, hγk ▸ hQ_le, hγ_supp⟩

private lemma exists_short_witness (I : NiceLatticeInstance) (hdom : I.IsDominated) :
    ∃ c : Fin I.gens.length → ℤ,
      (∀ i : Fin I.n, I.target i ≤ (∑ k, c k • I.genVecs k) i) ∧
      ∀ k : Fin I.gens.length,
        (c k).natAbs ≤
          I.n * (∑ i : Fin I.n, (I.target i).natAbs) +
          2 * I.gens.length * (maxWeight I) ^ (I.n + 1) := by
  classical
  obtain ⟨y, hy_mem, hy_dom⟩ := hdom
  rw [latticeSpan, Submodule.mem_span_range_iff_exists_fun] at hy_mem
  obtain ⟨c0, hc0⟩ := hy_mem
  let gens := fun r : Fin I.gens.length => I.gens.get r
  obtain ⟨F, hreach, hacyc⟩ := exists_spanning_forest gens
  have hcyc : ∀ k : Fin I.gens.length, k ∉ F →
      ∃ γ : Fin I.gens.length → ℤ,
        (∑ j, γ j • I.genVecs j) = 0 ∧
        1 ≤ γ k ∧ γ k ≤ (maxWeight I : ℤ) ^ I.n ∧
        ∀ j, j ∉ F → j ≠ k → γ j = 0 :=
    fun k hk => exists_cycle_vec I F k hk (hreach k)
  let γOf (k : Fin I.gens.length) : Fin I.gens.length → ℤ :=
    if h : k ∉ F then Classical.choose (hcyc k h) else 0
  let c : Fin I.gens.length → ℤ := fun j =>
    c0 j - ∑ k ∈ Finset.univ.filter (· ∉ F), (c0 k / γOf k k) * γOf k j
  have hc_sum : (∑ j, c j • I.genVecs j) = y := by
    have hsplit : (∑ j, c j • I.genVecs j) =
        (∑ j, c0 j • I.genVecs j) -
        ∑ k ∈ Finset.univ.filter (· ∉ F), (c0 k / γOf k k) • ∑ j, γOf k j • I.genVecs j := by
      simp only [c, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      simp [Finset.smul_sum, mul_smul]
    rw [hsplit, hc0]
    have hzero : (∑ k ∈ Finset.univ.filter (· ∉ F),
        (c0 k / γOf k k) • ∑ j, γOf k j • I.genVecs j) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hkF : k ∉ F := (Finset.mem_filter.mp hk).2
      have hspec := (Classical.choose_spec (hcyc k hkF)).1
      simp only [γOf, dif_pos hkF, hspec, smul_zero]
    rw [hzero, sub_zero]
  have hy_abs : ∀ i : Fin I.n, (y i).natAbs ≤ ∑ j : Fin I.n, (I.target j).natAbs := by
    intro i
    have hsum0 : (∑ j : Fin I.n, y j) = 0 := by
      rw [← hc0]
      exact sum_mem_latticeSpan_eq_zero I (Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
    have hlow : I.target i ≤ y i := hy_dom i
    have hhigh : y i ≤ ∑ j : Fin I.n, ((I.target j).natAbs : ℤ) := by
      have h1 : y i = - ∑ j ∈ Finset.univ.erase i, y j := by
        have := Finset.add_sum_erase Finset.univ y (Finset.mem_univ i)
        linarith
      rw [h1]
      have h2 : ∑ j ∈ Finset.univ.erase i, I.target j ≤ ∑ j ∈ Finset.univ.erase i, y j :=
        Finset.sum_le_sum fun j _ => hy_dom j
      have h3 : - ∑ j ∈ Finset.univ.erase i, I.target j ≤
          ∑ j ∈ Finset.univ.erase i, ((I.target j).natAbs : ℤ) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun j _ => by
          have := neg_le_abs (I.target j); rwa [Int.abs_eq_natAbs] at this
      have h4 : ∑ j ∈ Finset.univ.erase i, ((I.target j).natAbs : ℤ) ≤
          ∑ j : Fin I.n, ((I.target j).natAbs : ℤ) :=
        Finset.sum_le_univ_sum_of_nonneg fun j => by positivity
      linarith
    have hlow2 : - (∑ j : Fin I.n, ((I.target j).natAbs : ℤ)) ≤ y i := by
      have h1 : - ((I.target i).natAbs : ℤ) ≤ I.target i := by
        have := neg_abs_le (I.target i); rwa [Int.abs_eq_natAbs] at this
      have h2 : ((I.target i).natAbs : ℤ) ≤ ∑ j : Fin I.n, ((I.target j).natAbs : ℤ) :=
        Finset.single_le_sum (f := fun j : Fin I.n => ((I.target j).natAbs : ℤ))
          (fun _ _ => by positivity) (Finset.mem_univ i)
      linarith
    have habs : ((y i).natAbs : ℤ) ≤ ∑ j : Fin I.n, ((I.target j).natAbs : ℤ) := by
      rw [← Int.abs_eq_natAbs, abs_le]
      exact ⟨hlow2, hhigh⟩
    exact_mod_cast habs
  have hc_nonF : ∀ k : Fin I.gens.length, k ∉ F → (c k).natAbs ≤ (maxWeight I) ^ I.n := by
    intro k hkF
    have hspec := Classical.choose_spec (hcyc k hkF)
    have hsum_single : (∑ r ∈ Finset.univ.filter (· ∉ F), (c0 r / γOf r r) * γOf r k) =
        (c0 k / γOf k k) * γOf k k := by
      rw [Finset.sum_eq_single k]
      · intro r hr hrk
        have hrF : r ∉ F := (Finset.mem_filter.mp hr).2
        have hz := (Classical.choose_spec (hcyc r hrF)).2.2.2 k hkF (Ne.symm hrk)
        simp [γOf, hrF, hz]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkF⟩) h
    have hγk : γOf k k = Classical.choose (hcyc k hkF) k := by
      dsimp only [γOf]; rw [dif_pos hkF]
    have hck : c k = c0 k % γOf k k := by
      simp only [c, hsum_single, Int.emod_def]
      ring
    have hpos : 0 < γOf k k := by rw [hγk]; linarith [hspec.2.1]
    have hnn : 0 ≤ c k := hck ▸ Int.emod_nonneg _ (ne_of_gt hpos)
    have hlt : c k < γOf k k := hck ▸ Int.emod_lt_of_pos _ hpos
    have hle : ((c k).natAbs : ℤ) ≤ (maxWeight I : ℤ) ^ I.n := by
      rw [Int.natAbs_of_nonneg hnn]
      rw [hγk] at hlt
      linarith [hspec.2.2.1]
    exact_mod_cast hle
  refine ⟨c, fun i => hc_sum.symm ▸ hy_dom i, fun f => ?_⟩
  by_cases hfF : f ∈ F
  · let z : Fin I.n → ℤ := ∑ g ∈ F, c g • I.genVecs g
    have hz_eq : z = y - ∑ k ∈ Finset.univ.filter (· ∉ F), c k • I.genVecs k := by
      have hpart : (∑ j : Fin I.gens.length, c j • I.genVecs j) =
          (∑ j ∈ F, c j • I.genVecs j) +
            ∑ j ∈ Finset.univ.filter (· ∉ F), c j • I.genVecs j := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ F)]
        congr 1; apply Finset.sum_congr _ (fun _ _ => rfl)
        ext x; simp
      dsimp [z]; rw [← hc_sum, hpart]; abel
    let S : Finset (Fin I.n) := Finset.univ.filter (fun x => reach gens (F.erase f) (gens f).1 x)
    have huS : (gens f).1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hvS : (gens f).2.1 ∉ S := fun h => hacyc f hfF (Finset.mem_filter.mp h).2
    have hcut_other : ∀ g ∈ F, g ≠ f → (∑ i ∈ S, I.genVecs g i) = 0 := by
      intro g hgF hgf
      have hgEr : g ∈ F.erase f := Finset.mem_erase.mpr ⟨hgf, hgF⟩
      have hne_g : (I.gens.get g).1 ≠ (I.gens.get g).2.1 := (I.gens_valid _ (List.get_mem _ g)).1
      have hiff : (gens g).1 ∈ S ↔ (gens g).2.1 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.tail ⟨g, hgEr, Or.inl ⟨rfl, rfl⟩⟩,
               fun h => h.tail ⟨g, hgEr, Or.inr ⟨rfl, rfl⟩⟩⟩
      have hsum_g : (∑ i ∈ S, I.genVecs g i) =
          (if (gens g).1 ∈ S then (gens g).2.2 else 0) +
            (if (gens g).2.1 ∈ S then -(gens g).2.2 else 0) := by
        have hpt : ∀ i : Fin I.n, I.genVecs g i =
            (if i = (gens g).1 then (gens g).2.2 else 0) +
              (if i = (gens g).2.1 then -(gens g).2.2 else 0) := by
          intro i
          simp only [NiceLatticeInstance.genVecs, niceVec, gens]
          by_cases h1 : i = (I.gens.get g).1
          · subst h1; simp only [hne_g, ↓reduceIte, add_zero]
          · by_cases h2 : i = (I.gens.get g).2.1
            · subst h2; simp only [h1, ↓reduceIte, zero_add]
            · simp only [h1, h2, ↓reduceIte, add_zero]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
      rw [hsum_g]
      by_cases h1 : (gens g).1 ∈ S
      · have h2 : (gens g).2.1 ∈ S := hiff.mp h1; simp [h1, h2]
      · have h2 : (gens g).2.1 ∉ S := fun h => h1 (hiff.mpr h); simp [h1, h2]
    have hcut_f : (∑ i ∈ S, I.genVecs f i) = (gens f).2.2 := by
      have hne_f : (I.gens.get f).1 ≠ (I.gens.get f).2.1 := (I.gens_valid _ (List.get_mem _ f)).1
      have hpt : ∀ i : Fin I.n, I.genVecs f i =
          (if i = (gens f).1 then (gens f).2.2 else 0) +
            (if i = (gens f).2.1 then -(gens f).2.2 else 0) := by
        intro i
        simp only [NiceLatticeInstance.genVecs, niceVec, gens]
        by_cases h1 : i = (I.gens.get f).1
        · subst h1; simp only [hne_f, ↓reduceIte, add_zero]
        · by_cases h2 : i = (I.gens.get f).2.1
          · subst h2; simp only [h1, ↓reduceIte, zero_add]
          · simp only [h1, h2, ↓reduceIte, add_zero]
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [huS, hvS]
    have hsum_z : (∑ i ∈ S, z i) = c f * (gens f).2.2 := by
      simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single f]
      · rw [← Finset.mul_sum, hcut_f]
      · intro g hgF hgf; rw [← Finset.mul_sum, hcut_other g hgF hgf, mul_zero]
      · intro h; exact absurd hfF h
    have hwf_pos : 1 ≤ (gens f).2.2.natAbs :=
      Int.natAbs_pos.mpr (I.gens_valid _ (List.get_mem _ f)).2
    have hcf_le_z : (c f).natAbs ≤ ∑ i : Fin I.n, (z i).natAbs := by
      have h1 : (c f).natAbs ≤ (c f * (gens f).2.2).natAbs := by
        rw [Int.natAbs_mul]
        exact Nat.le_mul_of_pos_right _ hwf_pos
      have h2 : ((∑ i ∈ S, z i).natAbs : ℤ) ≤ ∑ i ∈ S, ((z i).natAbs : ℤ) := by
        rw [← Int.abs_eq_natAbs]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp only [Int.abs_eq_natAbs, le_refl])
      have h2N : (∑ i ∈ S, z i).natAbs ≤ ∑ i ∈ S, (z i).natAbs :=
        Int.ofNat_le.mp (by simpa only [Nat.cast_sum] using h2)
      have h3 : ∑ i ∈ S, (z i).natAbs ≤ ∑ i : Fin I.n, (z i).natAbs :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      exact h1.trans ((hsum_z ▸ h2N).trans h3)
    have hz_bound : (∑ i : Fin I.n, (z i).natAbs) ≤
        I.n * (∑ j : Fin I.n, (I.target j).natAbs) +
        2 * I.gens.length * (maxWeight I) ^ (I.n + 1) := by
      have hpt : ∀ i : Fin I.n, ((z i).natAbs : ℤ) ≤ ((y i).natAbs : ℤ) +
          ∑ k ∈ Finset.univ.filter (· ∉ F), ((c k).natAbs : ℤ) * ((I.genVecs k i).natAbs : ℤ) := by
        intro i
        rw [hz_eq, Pi.sub_apply, Finset.sum_apply, ← Int.abs_eq_natAbs]
        have habs_sum :
            |∑ k ∈ Finset.univ.filter (· ∉ F), (c k • I.genVecs k) i| ≤
            ∑ k ∈ Finset.univ.filter (· ∉ F), |(c k • I.genVecs k) i| :=
          Finset.abs_sum_le_sum_abs (fun k => (c k • I.genVecs k) i) _
        have hstep1 :
            |y i - ∑ k ∈ Finset.univ.filter (· ∉ F), (c k • I.genVecs k) i| ≤
            |y i| + ∑ k ∈ Finset.univ.filter (· ∉ F), |(c k • I.genVecs k) i| :=
          (abs_sub _ _).trans (add_le_add le_rfl habs_sum)
        have hstep2 :
            |y i| + ∑ k ∈ Finset.univ.filter (· ∉ F), |(c k • I.genVecs k) i| =
            ((y i).natAbs : ℤ) +
              ∑ k ∈ Finset.univ.filter (· ∉ F),
                ((c k).natAbs : ℤ) * ((I.genVecs k i).natAbs : ℤ) := by
          simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_eq_natAbs]
        exact hstep2 ▸ hstep1
      have hptN : ∀ i : Fin I.n, (z i).natAbs ≤ (y i).natAbs +
          ∑ k ∈ Finset.univ.filter (· ∉ F), (c k).natAbs * (I.genVecs k i).natAbs :=
        fun i => Int.ofNat_le.mp (by
          simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] using hpt i)
      calc (∑ i : Fin I.n, (z i).natAbs)
          ≤ ∑ i : Fin I.n, ((y i).natAbs +
              ∑ k ∈ Finset.univ.filter (· ∉ F), (c k).natAbs * (I.genVecs k i).natAbs) :=
            Finset.sum_le_sum fun i _ => hptN i
        _ = (∑ i : Fin I.n, (y i).natAbs) +
            ∑ k ∈ Finset.univ.filter (· ∉ F),
              (c k).natAbs * (∑ i : Fin I.n, (I.genVecs k i).natAbs) := by
            rw [Finset.sum_add_distrib, Finset.sum_comm]
            congr 1; apply Finset.sum_congr rfl; intro k _
            rw [Finset.mul_sum]
        _ ≤ I.n * (∑ j : Fin I.n, (I.target j).natAbs) +
            2 * I.gens.length * (maxWeight I) ^ (I.n + 1) := by
            apply Nat.add_le_add
            · calc (∑ i : Fin I.n, (y i).natAbs)
                  ≤ ∑ _i : Fin I.n, ∑ j : Fin I.n, (I.target j).natAbs :=
                    Finset.sum_le_sum fun i _ => hy_abs i
                _ = I.n * ∑ j : Fin I.n, (I.target j).natAbs := by simp
            · have hterm : ∀ k ∈ Finset.univ.filter (· ∉ F),
                  (c k).natAbs * (∑ i : Fin I.n, (I.genVecs k i).natAbs) ≤
                  2 * (maxWeight I) ^ (I.n + 1) := by
                intro k hk
                have hkF : k ∉ F := (Finset.mem_filter.mp hk).2
                have hgv : (∑ i : Fin I.n, (I.genVecs k i).natAbs) ≤ 2 * maxWeight I := by
                  have hne : (I.gens.get k).1 ≠ (I.gens.get k).2.1 :=
                    (I.gens_valid _ (List.get_mem _ k)).1
                  have hptg : ∀ i : Fin I.n, (I.genVecs k i).natAbs =
                      (if i = (gens k).1 then (gens k).2.2.natAbs else 0) +
                        (if i = (gens k).2.1 then (gens k).2.2.natAbs else 0) := by
                    intro i
                    simp only [NiceLatticeInstance.genVecs, niceVec, gens]
                    by_cases h1 : i = (I.gens.get k).1
                    · subst h1; simp only [hne, ↓reduceIte, add_zero]
                    · by_cases h2 : i = (I.gens.get k).2.1
                      · subst h2; simp only [h1, ↓reduceIte, zero_add, Int.natAbs_neg]
                      · simp only [h1, h2, ↓reduceIte, add_zero, Int.natAbs_zero]
                  simp only [hptg, Finset.sum_add_distrib, Finset.sum_ite_eq',
                    Finset.mem_univ, ↓reduceIte]
                  have hw := weight_le_maxWeight I k
                  dsimp only [gens]
                  omega
                calc (c k).natAbs * (∑ i : Fin I.n, (I.genVecs k i).natAbs)
                    ≤ (maxWeight I) ^ I.n * (2 * maxWeight I) :=
                      Nat.mul_le_mul (hc_nonF k hkF) hgv
                  _ = 2 * (maxWeight I) ^ (I.n + 1) := by rw [pow_succ]; ring
              calc (∑ k ∈ Finset.univ.filter (· ∉ F),
                      (c k).natAbs * (∑ i : Fin I.n, (I.genVecs k i).natAbs))
                  ≤ ∑ _k ∈ Finset.univ.filter (· ∉ F), 2 * (maxWeight I) ^ (I.n + 1) :=
                    Finset.sum_le_sum hterm
                _ = (Finset.univ.filter (· ∉ F)).card * (2 * (maxWeight I) ^ (I.n + 1)) := by simp
                _ ≤ I.gens.length * (2 * (maxWeight I) ^ (I.n + 1)) := by
                    apply Nat.mul_le_mul_right
                    simpa using Finset.card_le_univ (Finset.univ.filter (· ∉ F))
                _ = 2 * I.gens.length * (maxWeight I) ^ (I.n + 1) := by ring
    exact hcf_le_z.trans hz_bound
  · have h1 := hc_nonF f hfF
    have hmw : 1 ≤ maxWeight I := maxWeight_pos I
    have hpow : (maxWeight I) ^ I.n ≤ (maxWeight I) ^ (I.n + 1) :=
      Nat.pow_le_pow_right hmw (Nat.le_succ _)
    have hlen : 1 ≤ I.gens.length := by
      have := f.isLt; omega
    calc (c f).natAbs ≤ (maxWeight I) ^ I.n := h1
      _ ≤ (maxWeight I) ^ (I.n + 1) := hpow
      _ ≤ 2 * I.gens.length * (maxWeight I) ^ (I.n + 1) := by
          have : 1 ≤ 2 * I.gens.length := by omega
          simpa using Nat.mul_le_mul_right ((maxWeight I) ^ (I.n + 1)) this
      _ ≤ _ := Nat.le_add_left _ _

end WitnessBound

/-! ## Parts E, F, G: Parsers, Reductions (`USS ≤_p NLD`, `3-SAT ≤_p NLD`), and `InNP NLD` -/

section PartsEFG

/-! ### Encoding & Option helpers -/

private abbrev encBits : List Bool → List Bool := id

private lemma flatMap_flatMap {α β γ : Type} (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap (fun x => (f x).flatMap g) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.flatMap_append, ih]

private lemma listSeqOpt_map_eq_some_iff {α β : Type} (f : α → Option β) (g : β → α)
    (hfg : ∀ a b, f a = some b ↔ a = g b) (xs : List α) (ys : List β) :
    listSeqOpt (xs.map f) = some ys ↔ xs = ys.map g := by
  rw [listSeqOpt_eq_some_iff]
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq, hfg, ih ys]

private def optPair {α β : Type} (oa : Option α) (ob : Option β) : Option (α × β) :=
  oa.bind fun a => ob.bind fun b => some (a, b)

private lemma optPair_eq_some_iff {α β : Type} (oa : Option α) (ob : Option β) (p : α × β) :
    optPair oa ob = some p ↔ oa = some p.1 ∧ ob = some p.2 := by
  rcases p with ⟨a, b⟩
  cases oa <;> cases ob <;> simp [optPair]

private lemma pt_optPair {α β αΓ βΓ : Type}
    [Fintype αΓ] [Inhabited αΓ] [Fintype βΓ] [Inhabited βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    PolyTimeGen (encPair (encOpt ea) (encOpt eb)) (encOpt (encPair ea eb))
      (fun p => optPair p.1 p.2) := by
  have h1 : PolyTimeGen (encPair (encOpt eb) ea) (encOpt (encPair ea eb))
      (fun p => p.1.bind fun b => some (p.2, b)) :=
    pt_congr
      (polyTimeGen_comp (polyTimeGen_swap (encOpt eb) ea)
        (pt_optBindWithCtx (pt_optSome (encPair ea eb))))
      (fun ⟨_, _⟩ => rfl)
  refine pt_congr
    (polyTimeGen_comp (polyTimeGen_swap (encOpt ea) (encOpt eb)) (pt_optBindWithCtx h1))
    fun ⟨oa, ob⟩ => ?_
  cases oa <;> cases ob <;> rfl

private lemma encodeSyms_append (s1 s2 : List Sym) :
    encodeSyms (s1 ++ s2) = encodeSyms s1 ++ encodeSyms s2 :=
  List.flatMap_append

private lemma encodeSyms_flatMap {α : Type} (f : α → List Sym) (xs : List α) :
    encodeSyms (xs.flatMap f) = xs.flatMap (fun x => encodeSyms (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, encodeSyms_append, ih]

private lemma natSyms_eq_boolsToSyms (n : ℕ) :
    natSyms n = boolsToSyms n.bits ++ [.sep] := rfl

private lemma intSyms_eq_boolsToSyms (z : ℤ) :
    intSyms z = boolsToSyms (decide (z < 0) :: z.natAbs.bits) ++ [.sep] := by
  unfold intSyms boolsToSyms
  by_cases h : z < 0 <;> simp [h]

private lemma unarySyms_eq_boolsToSyms (n : ℕ) :
    unarySyms n = boolsToSyms (List.replicate n true) ++ [.sep] := by
  unfold unarySyms boolsToSyms
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.replicate_succ, List.map_cons, ih]; rfl

private lemma litSyms_eq_boolsToSyms (l : ℕ × Bool) :
    litSyms l = boolsToSyms (l.2 :: l.1.bits) ++ [.sep] := by
  unfold litSyms natSyms boolsToSyms
  cases l.2 <;> rfl

private lemma encodeSyms_litSyms {n : ℕ} (l : Fin n × Bool) :
    encodeSyms (litSyms (l.1.val, l.2)) = encodeLit l := by
  unfold litSyms encodeLit
  change symToBools (if l.2 then Sym.b1 else Sym.b0) ++ encodeSyms (natSyms l.1.val) = _
  rw [encodeSyms_natSyms]
  cases l.2 <;> rfl

private lemma blk_not_mem_boolsToSyms (bs : List Bool) : Sym.blk ∉ boolsToSyms bs := by
  intro h
  simp only [boolsToSyms, List.mem_map] at h
  rcases h with ⟨b, _, hb⟩
  cases b <;> cases hb

private lemma blk_not_mem_sepItems (items : List (List Bool)) :
    Sym.blk ∉ items.flatMap (fun bs => boolsToSyms bs ++ [.sep]) := by
  intro h
  rw [List.mem_flatMap] at h
  rcases h with ⟨bs, _, hbs⟩
  rw [List.mem_append] at hbs
  rcases hbs with h1 | h2
  · exact blk_not_mem_boolsToSyms bs h1
  · simp only [List.mem_singleton] at h2; cases h2

private lemma blk_not_mem_natSyms (n : ℕ) : Sym.blk ∉ natSyms n := fun h =>
  blk_not_mem_sepItems [n.bits] (by simpa [natSyms_eq_boolsToSyms] using h)

private lemma blk_not_mem_intSyms (z : ℤ) : Sym.blk ∉ intSyms z := fun h =>
  blk_not_mem_sepItems [decide (z < 0) :: z.natAbs.bits] (by simpa [intSyms_eq_boolsToSyms] using h)

private lemma blk_not_mem_unarySyms (n : ℕ) : Sym.blk ∉ unarySyms n := fun h =>
  blk_not_mem_sepItems [List.replicate n true] (by simpa [unarySyms_eq_boolsToSyms] using h)

private lemma blk_not_mem_litSyms (l : ℕ × Bool) : Sym.blk ∉ litSyms l := fun h =>
  blk_not_mem_sepItems [l.2 :: l.1.bits] (by simpa [litSyms_eq_boolsToSyms] using h)

private lemma zipIdx_eq_finRange_map {α : Type} (xs : List α) :
    xs.zipIdx 0 = (List.finRange xs.length).map fun i => (xs.get i, i.val) := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp

private lemma zipUnaryIdxAux_length {α : Type} :
    ∀ (l : List α) (u : List Unit), (zipUnaryIdxAux u l).length = l.length
  | [], _ => rfl
  | _ :: l, u => by simp [zipUnaryIdxAux, zipUnaryIdxAux_length l (() :: u)]

private lemma zipUnaryIdxAux_getElem {α : Type} :
    ∀ (l : List α) (u : List Unit) (k : ℕ) (hk : k < l.length),
      (zipUnaryIdxAux u l)[k]'(by rw [zipUnaryIdxAux_length]; exact hk) =
        (l[k], List.replicate k () ++ u)
  | [], _, _, hk => by simp at hk
  | x :: l, u, 0, _ => by simp [zipUnaryIdxAux]
  | x :: l, u, k + 1, hk => by
    have hk' : k < l.length := by simpa using hk
    simp only [zipUnaryIdxAux, List.getElem_cons_succ, zipUnaryIdxAux_getElem l (() :: u) k hk',
      Prod.mk.injEq, true_and]
    rw [List.replicate_succ', List.append_assoc]; rfl

private lemma zipUnaryIdxAux_eq_finRange_map {α : Type} (xs : List α) :
    zipUnaryIdxAux [] xs =
      (List.finRange xs.length).map fun i => (xs.get i, List.replicate i.val ()) := by
  apply List.ext_getElem
  · simp [zipUnaryIdxAux_length]
  · intro k h1 h2
    have hk : k < xs.length := by simpa [zipUnaryIdxAux_length] using h1
    rw [zipUnaryIdxAux_getElem xs [] k hk]
    simp

private lemma list_sum_map_finRange_nat : ∀ {n : ℕ} (f : Fin n → ℕ),
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i
  | 0, _ => rfl
  | n + 1, f => by
    rw [List.finRange_succ, List.map_cons, List.map_map, List.sum_cons, Fin.sum_univ_succ,
      list_sum_map_finRange_nat (f ∘ Fin.succ)]; rfl

private lemma list_sum_map_finRange_int : ∀ {n : ℕ} (f : Fin n → ℤ),
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i
  | 0, _ => rfl
  | n + 1, f => by
    rw [List.finRange_succ, List.map_cons, List.map_map, List.sum_cons, Fin.sum_univ_succ,
      list_sum_map_finRange_int (f ∘ Fin.succ)]; rfl

/-! ### 1. Raw NLD Encoder, Parser, and `encodeNiceLattice` Injectivity -/

private abbrev RawGen := ℕ × ℕ × ℤ
private abbrev RawNLD := (ℕ × List RawGen) × List ℤ

private abbrev encRawGen := encPair encN (encPair encN encZ)
private abbrev encRawNLD := encPair (encPair encN (encList encRawGen)) (encList encZ)

private def rawNLDSyms (r : RawNLD) : List Sym :=
  natSyms r.1.1 ++ [.blk] ++
  (r.1.2.flatMap fun g => natSyms g.1 ++ natSyms g.2.1 ++ intSyms g.2.2) ++ [.blk] ++
  (r.2.flatMap intSyms) ++ [.blk]

private def encodeRawNLD (r : RawNLD) : List Bool :=
  encodeSyms (rawNLDSyms r)

private lemma encodeRawNLD_eq (I : NiceLatticeInstance) :
    encodeRawNLD ((I.n, I.gens.map fun g => (g.1.val, g.2.1.val, g.2.2)),
      (List.finRange I.n).map I.target) = encodeNiceLattice I := by
  unfold encodeRawNLD rawNLDSyms encodeNiceLattice
  simp only [encodeSyms_append, encodeSyms_flatMap, encodeSyms_natSyms, encodeSyms_intSyms,
    List.flatMap_map]
  rfl

private lemma pt_encodeRawNLD : PolyTimeGen encRawNLD id encodeRawNLD := by
  have hN : PolyTimeGen encRawNLD (encList encSym) (fun r => natSyms r.1.1) :=
    polyTimeGen_comp
      (polyTimeGen_comp (polyTimeGen_fst (encPair encN (encList encRawGen)) (encList encZ))
        (polyTimeGen_fst encN (encList encRawGen)))
      pt_natSyms
  have hGen1 : PolyTimeGen encRawGen (encList encSym)
      (fun g => natSyms g.1 ++ natSyms g.2.1 ++ intSyms g.2.2) := by
    have hU := polyTimeGen_comp (polyTimeGen_fst encN (encPair encN encZ)) pt_natSyms
    have hV := polyTimeGen_comp
      (polyTimeGen_comp (polyTimeGen_snd encN (encPair encN encZ)) (polyTimeGen_fst encN encZ))
      pt_natSyms
    have hW := polyTimeGen_comp
      (polyTimeGen_comp (polyTimeGen_snd encN (encPair encN encZ)) (polyTimeGen_snd encN encZ))
      pt_intSyms
    exact polyTimeGen_comp
      (pt_pair (polyTimeGen_comp (pt_pair hU hV) (pt_listAppend encSym)) hW)
      (pt_listAppend encSym)
  have hGens :=
    polyTimeGen_comp
      (polyTimeGen_comp (polyTimeGen_fst (encPair encN (encList encRawGen)) (encList encZ))
        (polyTimeGen_snd encN (encList encRawGen)))
      (pt_listFlatMap hGen1)
  have hTs :=
    polyTimeGen_comp (polyTimeGen_snd (encPair encN (encList encRawGen)) (encList encZ))
      (pt_listFlatMap pt_intSyms)
  have hBlk : PolyTimeGen encRawNLD (encList encSym) (fun _ => [Sym.blk]) :=
    polyTimeGen_const encRawNLD (encList encSym) [Sym.blk]
  have h1 := polyTimeGen_comp (pt_pair hN hBlk) (pt_listAppend encSym)
  have h2 := polyTimeGen_comp (pt_pair h1 hGens) (pt_listAppend encSym)
  have h3 := polyTimeGen_comp (pt_pair h2 hBlk) (pt_listAppend encSym)
  have h4 := polyTimeGen_comp (pt_pair h3 hTs) (pt_listAppend encSym)
  have h5 := polyTimeGen_comp (pt_pair h4 hBlk) (pt_listAppend encSym)
  exact pt_congr (polyTimeGen_comp h5 pt_encodeSyms) (fun _ => rfl)

private def parseRawGenTriple (t : List Bool × List Bool × List Bool) : Option RawGen :=
  optPair (parseNat t.1) (optPair (parseNat t.2.1) (parseInt t.2.2))

private lemma parseRawGenTriple_eq_some_iff (t : List Bool × List Bool × List Bool) (g : RawGen) :
    parseRawGenTriple t = some g ↔
      t = (g.1.bits, g.2.1.bits, decide (g.2.2 < 0) :: g.2.2.natAbs.bits) := by
  rcases t with ⟨c1, c2, c3⟩
  simp [parseRawGenTriple, optPair_eq_some_iff, parseNat_eq_some_iff, parseInt_eq_some_iff]

private lemma pt_parseRawGenTriple :
    PolyTimeGen (encPair encBits (encPair encBits encBits))
      (encOpt encRawGen) parseRawGenTriple := by
  have h1 := polyTimeGen_comp (polyTimeGen_fst encBits (encPair encBits encBits)) pt_parseNat
  have h2 := polyTimeGen_comp
    (polyTimeGen_comp (polyTimeGen_snd encBits (encPair encBits encBits))
      (polyTimeGen_fst encBits encBits)) pt_parseNat
  have h3 := polyTimeGen_comp
    (polyTimeGen_comp (polyTimeGen_snd encBits (encPair encBits encBits))
      (polyTimeGen_snd encBits encBits)) pt_parseInt
  have h23 := polyTimeGen_comp (pt_pair h2 h3) (pt_optPair encN encZ)
  exact pt_congr (polyTimeGen_comp (pt_pair h1 h23) (pt_optPair encN (encPair encN encZ)))
    (fun _ => rfl)

private def rawNLDValid (r : RawNLD) : Bool :=
  decide (r.2.length = r.1.1) &&
  r.1.2.all (fun g =>
    decide (g.1 < r.1.1) && decide (g.2.1 < r.1.1) &&
    !(decide (g.1 = g.2.1)) && !(decide (g.2.2 = 0)))

private lemma pt_rawNLDValid : PolyTimeGen encRawNLD encBool rawNLDValid := by
  have hN := polyTimeGen_comp
    (polyTimeGen_fst (encPair encN (encList encRawGen)) (encList encZ))
    (polyTimeGen_fst encN (encList encRawGen))
  have hGens := polyTimeGen_comp
    (polyTimeGen_fst (encPair encN (encList encRawGen)) (encList encZ))
    (polyTimeGen_snd encN (encList encRawGen))
  have hTs := polyTimeGen_snd (encPair encN (encList encRawGen)) (encList encZ)
  have hLenEq := polyTimeGen_comp (pt_pair (polyTimeGen_comp hTs (pt_listLen encZ)) hN) pt_natEq
  have hGenOk : PolyTimeGen (encPair encN encRawGen) encBool
      (fun p =>
        decide (p.2.1 < p.1) && decide (p.2.2.1 < p.1) &&
        !(decide (p.2.1 = p.2.2.1)) && !(decide (p.2.2.2 = 0))) := by
    have hP1 := polyTimeGen_fst encN encRawGen
    have hG := polyTimeGen_snd encN encRawGen
    have hU := polyTimeGen_comp hG (polyTimeGen_fst encN (encPair encN encZ))
    have hV := polyTimeGen_comp (polyTimeGen_comp hG (polyTimeGen_snd encN (encPair encN encZ)))
      (polyTimeGen_fst encN encZ)
    have hW := polyTimeGen_comp (polyTimeGen_comp hG (polyTimeGen_snd encN (encPair encN encZ)))
      (polyTimeGen_snd encN encZ)
    have hLtU := polyTimeGen_comp (pt_pair hU hP1) pt_natLt
    have hLtV := polyTimeGen_comp (pt_pair hV hP1) pt_natLt
    have hNeUV := polyTimeGen_comp (polyTimeGen_comp (pt_pair hU hV) pt_natEq) pt_boolNot
    have hNeW := polyTimeGen_comp (polyTimeGen_comp hW pt_intEqZero) pt_boolNot
    have hA1 := polyTimeGen_comp (pt_pair hLtU hLtV) (pt_boolBinOp (· && ·))
    have hA2 := polyTimeGen_comp (pt_pair hA1 hNeUV) (pt_boolBinOp (· && ·))
    exact pt_congr (polyTimeGen_comp (pt_pair hA2 hNeW) (pt_boolBinOp (· && ·))) (fun _ => rfl)
  have hAllGens : PolyTimeGen encRawNLD encBool
      (fun r => r.1.2.all (fun g =>
        decide (g.1 < r.1.1) && decide (g.2.1 < r.1.1) &&
        !(decide (g.1 = g.2.1)) && !(decide (g.2.2 = 0)))) :=
    pt_congr (polyTimeGen_comp
      (polyTimeGen_comp (pt_pair hN hGens) (pt_listMapWithCtx hGenOk)) pt_listAll)
      (fun r => by
        dsimp only [Function.comp_apply]
        induction r.1.2 with | nil => rfl | cons _ _ ih => simp [ih])
  exact pt_congr (polyTimeGen_comp (pt_pair hLenEq hAllGens) (pt_boolBinOp (· && ·)))
    (fun _ => rfl)

private def parseRawNLD (w : List Bool) : Option RawNLD :=
  (decodeSyms w).bind fun ss =>
    (splitOnBlk ss).bind fun blks =>
      (exact3 blks).bind fun (b0, b1, b2) =>
        let on := (splitOnSep b0).bind fun xs0 => (exact1 xs0).bind parseNat
        let og := (splitOnSep b1).bind fun xs1 =>
          (listChunk3 xs1).bind fun ts => listSeqOpt (ts.map parseRawGenTriple)
        let ot := (splitOnSep b2).bind fun xs2 => listSeqOpt (xs2.map parseInt)
        (optPair (optPair on og) ot).bind fun r =>
          if rawNLDValid r then some r else none

private lemma pt_parseRawNLD : PolyTimeGen id (encOpt encRawNLD) parseRawNLD := by
  have hOn : PolyTimeGen (encList encSym) (encOpt encN)
      (fun b0 => (splitOnSep b0).bind fun xs0 => (exact1 xs0).bind parseNat) :=
    polyTimeGen_comp pt_splitOnSep
      (pt_optBind (polyTimeGen_comp (pt_exact1 id) (pt_optBind pt_parseNat)))
  have hOg : PolyTimeGen (encList encSym) (encOpt (encList encRawGen))
      (fun b1 => (splitOnSep b1).bind fun xs1 =>
        (listChunk3 xs1).bind fun ts => listSeqOpt (ts.map parseRawGenTriple)) :=
    polyTimeGen_comp pt_splitOnSep
      (pt_optBind (polyTimeGen_comp (pt_listChunk3 id)
        (pt_optBind
          (polyTimeGen_comp (pt_listMap pt_parseRawGenTriple) (pt_listSeqOpt encRawGen)))))
  have hOt : PolyTimeGen (encList encSym) (encOpt (encList encZ))
      (fun b2 => (splitOnSep b2).bind fun xs2 => listSeqOpt (xs2.map parseInt)) :=
    polyTimeGen_comp pt_splitOnSep
      (pt_optBind (polyTimeGen_comp (pt_listMap pt_parseInt) (pt_listSeqOpt encZ)))
  have hCheck : PolyTimeGen encRawNLD (encOpt encRawNLD)
      (fun r => if rawNLDValid r then some r else none) :=
    pt_cond pt_rawNLDValid (pt_optSome encRawNLD)
      (polyTimeGen_const encRawNLD (encOpt encRawNLD) none)
  have hB3 : PolyTimeGen (encPair (encList encSym) (encPair (encList encSym) (encList encSym)))
      (encOpt encRawNLD) (fun t =>
        (optPair (optPair
          ((splitOnSep t.1).bind fun xs0 => (exact1 xs0).bind parseNat)
          ((splitOnSep t.2.1).bind fun xs1 =>
            (listChunk3 xs1).bind fun ts => listSeqOpt (ts.map parseRawGenTriple)))
          ((splitOnSep t.2.2).bind fun xs2 => listSeqOpt (xs2.map parseInt))).bind
          fun r => if rawNLDValid r then some r else none) := by
    have h0 := polyTimeGen_comp (polyTimeGen_fst (encList encSym)
      (encPair (encList encSym) (encList encSym))) hOn
    have h1 := polyTimeGen_comp
      (polyTimeGen_comp (polyTimeGen_snd (encList encSym)
        (encPair (encList encSym) (encList encSym)))
        (polyTimeGen_fst (encList encSym) (encList encSym)))
      hOg
    have h2 := polyTimeGen_comp
      (polyTimeGen_comp (polyTimeGen_snd (encList encSym)
        (encPair (encList encSym) (encList encSym)))
        (polyTimeGen_snd (encList encSym) (encList encSym)))
      hOt
    have h01 := polyTimeGen_comp (pt_pair h0 h1) (pt_optPair encN (encList encRawGen))
    have h012 := polyTimeGen_comp (pt_pair h01 h2)
      (pt_optPair (encPair encN (encList encRawGen)) (encList encZ))
    exact pt_congr (polyTimeGen_comp h012 (pt_optBind hCheck)) (fun _ => rfl)
  exact pt_congr
    (polyTimeGen_comp pt_decodeSyms
      (pt_optBind (polyTimeGen_comp pt_splitOnBlk
        (pt_optBind (polyTimeGen_comp (pt_exact3 (encList encSym)) (pt_optBind hB3))))))
    (fun _ => rfl)

private lemma parseRawNLD_eq_some_iff (w : List Bool) (r : RawNLD) :
    parseRawNLD w = some r ↔ rawNLDValid r = true ∧ w = encodeRawNLD r := by
  rcases r with ⟨⟨n, gens⟩, ts⟩
  unfold parseRawNLD
  constructor
  · intro h
    simp only [Option.bind_eq_some_iff] at h
    rcases h with ⟨ss, hss, blks, hblks, ⟨b0, b1, b2⟩, hb3, r', hr', hchk⟩
    have hw : encodeSyms ss = w := encodeSyms_of_decodeSyms hss
    have ⟨hnb, hss_eq⟩ := (splitOnBlk_eq_some_iff ss blks).mp hblks
    have hblks_eq := (exact3_eq_some_iff blks (b0, b1, b2)).mp hb3
    subst hblks_eq
    have hval : rawNLDValid r' = true ∧ r' = ((n, gens), ts) := by
      by_cases hv : rawNLDValid r' = true
      · simp [hv] at hchk; exact ⟨hv, hchk⟩
      · simp [hv] at hchk
    rcases hval with ⟨hval, rfl⟩
    rw [optPair_eq_some_iff, optPair_eq_some_iff] at hr'
    rcases hr' with ⟨⟨hon, hog⟩, hot⟩
    simp only [Option.bind_eq_some_iff] at hon hog hot
    rcases hon with ⟨xs0, hxs0, s0, hs0, hn⟩
    have hb0 : b0 = natSyms n := by
      have h1 := (splitOnSep_eq_some_iff b0 xs0).mp hxs0
      have h2 := (exact1_eq_some_iff xs0 s0).mp hs0
      have h3 := (parseNat_eq_some_iff s0 n).mp hn
      subst h2; subst h3; simpa [natSyms_eq_boolsToSyms] using h1
    rcases hog with ⟨xs1, hxs1, chunks, hch, hseqG⟩
    have hb1 : b1 = gens.flatMap (fun g => natSyms g.1 ++ natSyms g.2.1 ++ intSyms g.2.2) := by
      have h1 := (splitOnSep_eq_some_iff b1 xs1).mp hxs1
      have h2 := (listChunk3_eq_some_iff xs1 chunks).mp hch
      have h3 := (listSeqOpt_map_eq_some_iff parseRawGenTriple
        (fun g => (g.1.bits, g.2.1.bits, decide (g.2.2 < 0) :: g.2.2.natAbs.bits))
        parseRawGenTriple_eq_some_iff chunks gens).mp hseqG
      rw [h1, h2, h3, List.flatMap_map, flatMap_flatMap]
      apply List.flatMap_congr
      intro g _
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        natSyms_eq_boolsToSyms, intSyms_eq_boolsToSyms, List.append_assoc]
    rcases hot with ⟨xs2, hxs2, hseqT⟩
    have hb2 : b2 = ts.flatMap intSyms := by
      have h1 := (splitOnSep_eq_some_iff b2 xs2).mp hxs2
      have h2 := (listSeqOpt_map_eq_some_iff parseInt
        (fun z => decide (z < 0) :: z.natAbs.bits) parseInt_eq_some_iff xs2 ts).mp hseqT
      rw [h1, h2, List.flatMap_map]
      apply List.flatMap_congr
      intro z _
      exact (intSyms_eq_boolsToSyms z).symm
    refine ⟨hval, ?_⟩
    rw [← hw, hss_eq]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hb0, hb1, hb2,
      encodeRawNLD, rawNLDSyms, List.append_assoc]
  · rintro ⟨hval, rfl⟩
    unfold encodeRawNLD rawNLDSyms
    rw [decodeSyms_encodeSyms]
    simp only [Option.bind_some]
    have hss : natSyms n ++ [Sym.blk] ++
        (gens.flatMap fun g => natSyms g.1 ++ natSyms g.2.1 ++ intSyms g.2.2) ++ [Sym.blk] ++
        ts.flatMap intSyms ++ [Sym.blk] =
        ([natSyms n, gens.flatMap (fun g => natSyms g.1 ++ natSyms g.2.1 ++ intSyms g.2.2),
          ts.flatMap intSyms]).flatMap fun b => b ++ [.blk] := by
      simp [List.flatMap_cons, List.append_assoc]
    have hnb : ∀ b ∈ [natSyms n,
        gens.flatMap (fun g => natSyms g.1 ++ natSyms g.2.1 ++ intSyms g.2.2),
        ts.flatMap intSyms], Sym.blk ∉ b := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact blk_not_mem_natSyms n
      · intro h
        rw [List.mem_flatMap] at h
        rcases h with ⟨g, _, hg⟩
        simp only [List.mem_append] at hg
        rcases hg with (h1 | h2) | h3
        · exact blk_not_mem_natSyms g.1 h1
        · exact blk_not_mem_natSyms g.2.1 h2
        · exact blk_not_mem_intSyms g.2.2 h3
      · intro h
        rw [List.mem_flatMap] at h
        rcases h with ⟨z, _, hz⟩
        exact blk_not_mem_intSyms z hz
    rw [hss, (splitOnBlk_eq_some_iff _ _).mpr ⟨hnb, rfl⟩]
    simp only [Option.bind_some, exact3]
    have hb0 : splitOnSep (natSyms n) = some [n.bits] :=
      (splitOnSep_eq_some_iff _ _).mpr (by simp [natSyms_eq_boolsToSyms])
    have hb1 : splitOnSep (gens.flatMap fun g => natSyms g.1 ++ natSyms g.2.1 ++ intSyms g.2.2) =
        some (gens.flatMap fun g =>
          [g.1.bits, g.2.1.bits, decide (g.2.2 < 0) :: g.2.2.natAbs.bits]) :=
      (splitOnSep_eq_some_iff _ _).mpr (by
        rw [flatMap_flatMap]
        apply List.flatMap_congr
        intro g _
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          natSyms_eq_boolsToSyms, intSyms_eq_boolsToSyms, List.append_assoc])
    have hb2 : splitOnSep (ts.flatMap intSyms) =
        some (ts.map fun z => decide (z < 0) :: z.natAbs.bits) :=
      (splitOnSep_eq_some_iff _ _).mpr (by
        rw [List.flatMap_map]
        apply List.flatMap_congr
        intro z _
        exact intSyms_eq_boolsToSyms z)
    have hch : listChunk3
        (gens.flatMap fun g => [g.1.bits, g.2.1.bits, decide (g.2.2 < 0) :: g.2.2.natAbs.bits]) =
        some (gens.map fun g => (g.1.bits, g.2.1.bits, decide (g.2.2 < 0) :: g.2.2.natAbs.bits)) :=
      (listChunk3_eq_some_iff _ _).mpr (by simp [List.flatMap_map])
    have hseqG : listSeqOpt
        ((gens.map fun g => (g.1.bits, g.2.1.bits, decide (g.2.2 < 0) :: g.2.2.natAbs.bits)).map
          parseRawGenTriple) = some gens :=
      (listSeqOpt_eq_some_iff _ _).mpr (by
        rw [List.map_map]
        apply List.map_congr_left
        intro g _
        simp [Function.comp_apply, parseRawGenTriple, optPair_eq_some_iff,
          parseNat_eq_some_iff, parseInt_eq_some_iff])
    have hseqT : listSeqOpt ((ts.map fun z => decide (z < 0) :: z.natAbs.bits).map parseInt) =
        some ts :=
      (listSeqOpt_eq_some_iff _ _).mpr (by
        rw [List.map_map]
        apply List.map_congr_left
        intro z _
        simp [Function.comp_apply, parseInt_eq_some_iff])
    rw [hb0, hb1, hb2]
    simp only [Option.bind_some, exact1, (parseNat_eq_some_iff n.bits n).mpr rfl, hch, hseqG, hseqT,
      optPair, hval, ↓reduceIte]

private lemma parseRawNLD_encodeNiceLattice (I : NiceLatticeInstance) :
    parseRawNLD (encodeNiceLattice I) =
      some ((I.n, I.gens.map fun g => (g.1.val, g.2.1.val, g.2.2)),
            (List.finRange I.n).map I.target) := by
  rw [parseRawNLD_eq_some_iff]
  refine ⟨?_, (encodeRawNLD_eq I).symm⟩
  simp only [rawNLDValid, List.length_map, List.length_finRange, decide_true, Bool.true_and,
    List.all_eq_true, List.mem_map, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]
  rintro _ ⟨g, hg, rfl⟩
  have hv := I.gens_valid g hg
  refine ⟨⟨⟨g.1.isLt, g.2.1.isLt⟩, fun h => hv.1 (Fin.ext h)⟩, hv.2⟩

private lemma encodeNiceLattice_injective {I J : NiceLatticeInstance}
    (h : encodeNiceLattice I = encodeNiceLattice J) : I = J := by
  have hp := congrArg parseRawNLD h
  rw [parseRawNLD_encodeNiceLattice, parseRawNLD_encodeNiceLattice] at hp
  simp only [Option.some.injEq, Prod.mk.injEq] at hp
  rcases hp with ⟨⟨hn, hgens⟩, htarget⟩
  cases I with
  | mk n1 g1 gv1 t1 =>
    cases J with
    | mk n2 g2 gv2 t2 =>
      dsimp only at hn hgens htarget
      subst hn
      have hg : g1 = g2 := by
        have hlen : g1.length = g2.length := by simpa using congrArg List.length hgens
        apply List.ext_getElem hlen
        intro k hk1 hk2
        have hk := congrArg (fun l => l[k]?) hgens
        simp only [List.getElem?_map, List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2,
          Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
        rcases hk with ⟨h1, h2, h3⟩
        exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) h3)
      have ht : t1 = t2 := by
        funext i
        have hi := congrArg (fun l => l[i.val]?) htarget
        have hlt : i.val < (List.finRange n1).length := by simp [i.isLt]
        simp only [List.getElem?_map, List.getElem?_eq_getElem hlt, List.getElem_finRange,
          Option.map_some, Option.some.injEq] at hi
        simpa [Fin.eta] using hi
      subst hg; subst ht; rfl

private lemma not_nld_nil : ¬ NiceLatticeDomination [] := by
  rintro ⟨I, h, _⟩
  have hlen := congrArg List.length h
  simp [encodeNiceLattice] at hlen

/-! ### 2. Part E — `PolyTimeReducible UnboundedSubsetSum NiceLatticeDomination` -/

private abbrev RawUSS := ℕ × List ℕ
private abbrev encRawUSS := encPair encN (encList encN)

private def rawUSSSyms (p : RawUSS) : List Sym :=
  natSyms p.1 ++ [.blk] ++ p.2.flatMap natSyms ++ [.blk]

private def encodeRawUSS (p : RawUSS) : List Bool :=
  encodeSyms (rawUSSSyms p)

private lemma encodeRawUSS_eq (I : UnboundedSubsetSumInstance) :
    encodeRawUSS (I.target, I.weights) = encodeUSS I := by
  unfold encodeRawUSS rawUSSSyms encodeUSS
  simp only [encodeSyms_append, encodeSyms_flatMap, encodeSyms_natSyms]
  rfl

private lemma pt_encodeRawUSS : PolyTimeGen encRawUSS id encodeRawUSS := by
  have hT := polyTimeGen_comp (polyTimeGen_fst encN (encList encN)) pt_natSyms
  have hW := polyTimeGen_comp (polyTimeGen_snd encN (encList encN)) (pt_listFlatMap pt_natSyms)
  have hBlk := polyTimeGen_const encRawUSS (encList encSym) [Sym.blk]
  have h1 := polyTimeGen_comp (pt_pair hT hBlk) (pt_listAppend encSym)
  have h2 := polyTimeGen_comp (pt_pair h1 hW) (pt_listAppend encSym)
  have h3 := polyTimeGen_comp (pt_pair h2 hBlk) (pt_listAppend encSym)
  exact pt_congr (polyTimeGen_comp h3 pt_encodeSyms) (fun _ => rfl)

private def parseRawUSS (w : List Bool) : Option RawUSS :=
  (decodeSyms w).bind fun ss =>
    (splitOnBlk ss).bind fun blks =>
      (exact2 blks).bind fun (b0, b1) =>
        let ot := (splitOnSep b0).bind fun xs0 => (exact1 xs0).bind parseNat
        let ow := (splitOnSep b1).bind fun xs1 =>
          (listSeqOpt (xs1.map parseNat)).bind fun ws =>
            if ws.all (fun a => decide (0 < a)) then some ws else none
        optPair ot ow

private lemma pt_parseRawUSS : PolyTimeGen id (encOpt encRawUSS) parseRawUSS := by
  have hOt : PolyTimeGen (encList encSym) (encOpt encN)
      (fun b0 => (splitOnSep b0).bind fun xs0 => (exact1 xs0).bind parseNat) :=
    polyTimeGen_comp pt_splitOnSep
      (pt_optBind (polyTimeGen_comp (pt_exact1 id) (pt_optBind pt_parseNat)))
  have hPos : PolyTimeGen encN encBool (fun a : ℕ => decide (0 < a)) :=
    polyTimeGen_comp (pt_pair (polyTimeGen_const encN encN 0) (polyTimeGen_id encN)) pt_natLt
  have hAllPos : PolyTimeGen (encList encN) encBool (fun ws => ws.all (fun a => decide (0 < a))) :=
    pt_congr (polyTimeGen_comp (pt_listMap hPos) pt_listAll)
      (fun ws => by induction ws with | nil => rfl | cons _ _ _ => simp)
  have hChkPos : PolyTimeGen (encList encN) (encOpt (encList encN))
      (fun ws => if ws.all (fun a => decide (0 < a)) then some ws else none) :=
    pt_cond hAllPos (pt_optSome (encList encN))
      (polyTimeGen_const (encList encN) (encOpt (encList encN)) none)
  have hOw : PolyTimeGen (encList encSym) (encOpt (encList encN))
      (fun b1 => (splitOnSep b1).bind fun xs1 =>
        (listSeqOpt (xs1.map parseNat)).bind fun ws =>
          if ws.all (fun a => decide (0 < a)) then some ws else none) :=
    polyTimeGen_comp pt_splitOnSep
      (pt_optBind (polyTimeGen_comp (pt_listMap pt_parseNat)
        (polyTimeGen_comp (pt_listSeqOpt encN) (pt_optBind hChkPos))))
  have hB2 := polyTimeGen_comp
    (pt_pair (polyTimeGen_comp (polyTimeGen_fst (encList encSym) (encList encSym)) hOt)
             (polyTimeGen_comp (polyTimeGen_snd (encList encSym) (encList encSym)) hOw))
    (pt_optPair encN (encList encN))
  exact pt_congr
    (polyTimeGen_comp pt_decodeSyms
      (pt_optBind (polyTimeGen_comp pt_splitOnBlk
        (pt_optBind (polyTimeGen_comp (pt_exact2 (encList encSym)) (pt_optBind hB2))))))
    (fun _ => rfl)

private lemma parseRawUSS_eq_some_iff (w : List Bool) (t : ℕ) (ws : List ℕ) :
    parseRawUSS w = some (t, ws) ↔ (∀ a ∈ ws, 0 < a) ∧ w = encodeRawUSS (t, ws) := by
  unfold parseRawUSS
  constructor
  · intro h
    simp only [Option.bind_eq_some_iff] at h
    rcases h with ⟨ss, hss, blks, hblks, ⟨b0, b1⟩, hb2, hop⟩
    have hw := encodeSyms_of_decodeSyms hss
    have ⟨_, hss_eq⟩ := (splitOnBlk_eq_some_iff ss blks).mp hblks
    have hblks_eq := (exact2_eq_some_iff blks (b0, b1)).mp hb2
    subst hblks_eq
    rw [optPair_eq_some_iff] at hop
    rcases hop with ⟨hot, how⟩
    simp only [Option.bind_eq_some_iff] at hot how
    rcases hot with ⟨xs0, hxs0, s0, hs0, ht⟩
    have hb0 : b0 = natSyms t := by
      have h1 := (splitOnSep_eq_some_iff b0 xs0).mp hxs0
      have h2 := (exact1_eq_some_iff xs0 s0).mp hs0
      have h3 := (parseNat_eq_some_iff s0 t).mp ht
      subst h2; subst h3; simpa [natSyms_eq_boolsToSyms] using h1
    rcases how with ⟨xs1, hxs1, ws', hseq, hchk⟩
    have hpos : (∀ a ∈ ws, 0 < a) ∧ ws = ws' := by
      by_cases hp : ws'.all (fun a => decide (0 < a)) = true
      · simp only [hp, ↓reduceIte, Option.some.injEq] at hchk
        subst hchk
        exact ⟨fun a ha => decide_eq_true_eq.mp (List.all_eq_true.mp hp a ha), rfl⟩
      · simp [hp] at hchk
    rcases hpos with ⟨hpos, hws_eq⟩
    subst hws_eq
    have hb1 : b1 = ws.flatMap natSyms := by
      have h1 := (splitOnSep_eq_some_iff b1 xs1).mp hxs1
      have h2 := (listSeqOpt_map_eq_some_iff parseNat Nat.bits parseNat_eq_some_iff xs1 ws).mp hseq
      rw [h1, h2, List.flatMap_map]
      rfl
    refine ⟨hpos, ?_⟩
    rw [← hw, hss_eq]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hb0, hb1,
      encodeRawUSS, rawUSSSyms, List.append_assoc]
  · rintro ⟨hpos, rfl⟩
    unfold encodeRawUSS rawUSSSyms
    rw [decodeSyms_encodeSyms]
    simp only [Option.bind_some]
    have hss : natSyms t ++ [Sym.blk] ++ ws.flatMap natSyms ++ [Sym.blk] =
        ([natSyms t, ws.flatMap natSyms]).flatMap fun b => b ++ [.blk] := by
      simp [List.flatMap_cons, List.append_assoc]
    have hnb : ∀ b ∈ [natSyms t, ws.flatMap natSyms], Sym.blk ∉ b := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact blk_not_mem_natSyms t
      · intro h; rw [List.mem_flatMap] at h; rcases h with ⟨a, _, ha⟩
        exact blk_not_mem_natSyms a ha
    rw [hss, (splitOnBlk_eq_some_iff _ _).mpr ⟨hnb, rfl⟩]
    simp only [Option.bind_some, exact2]
    have hb0 : splitOnSep (natSyms t) = some [t.bits] :=
      (splitOnSep_eq_some_iff _ _).mpr (by simp [natSyms_eq_boolsToSyms])
    have hb1 : splitOnSep (ws.flatMap natSyms) = some (ws.map Nat.bits) :=
      (splitOnSep_eq_some_iff _ _).mpr (by rw [List.flatMap_map]; rfl)
    have hseq : listSeqOpt ((ws.map Nat.bits).map parseNat) = some ws :=
      (listSeqOpt_eq_some_iff _ _).mpr (by
        rw [List.map_map]
        apply List.map_congr_left
        intro a _; simp [Function.comp_apply, parseNat_eq_some_iff])
    have hall : ws.all (fun a => decide (0 < a)) = true := by
      rw [List.all_eq_true]; intro a ha; exact decide_eq_true (hpos a ha)
    rw [hb0, hb1]
    simp only [Option.bind_some, exact1, (parseNat_eq_some_iff t.bits t).mpr rfl, hseq, hall,
      ↓reduceIte, optPair]

private lemma encodeUSS_injective {I J : UnboundedSubsetSumInstance}
    (h : encodeUSS I = encodeUSS J) : I = J := by
  have h1 : parseRawUSS (encodeUSS I) = some (I.target, I.weights) :=
    (parseRawUSS_eq_some_iff _ _ _).mpr ⟨I.weights_pos, (encodeRawUSS_eq I).symm⟩
  have h2 : parseRawUSS (encodeUSS J) = some (J.target, J.weights) :=
    (parseRawUSS_eq_some_iff _ _ _).mpr ⟨J.weights_pos, (encodeRawUSS_eq J).symm⟩
  rw [h, h2] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  cases I; cases J; simp only at h1; rcases h1 with ⟨rfl, rfl⟩; rfl

private lemma not_uss_nil : ¬ UnboundedSubsetSum [] := by
  rintro ⟨I, h, _⟩
  have hlen := congrArg List.length h
  simp [encodeUSS] at hlen

private def ussToNLD_raw (p : RawUSS) : RawNLD :=
  let t := p.1
  let ws := p.2
  let m := ws.length
  let M : ℤ := (t : ℤ) + 1
  let N : ℤ := 2 * (t : ℤ) + 1
  let v0 : RawGen := (0, m + 1, M * N)
  let rest : List RawGen := (ws.zipIdx 0).flatMap fun (a, i) =>
    [(i + 1, 0, M * (a : ℤ)), (i + 1, m + 1, N * (a : ℤ))]
  let targets : List ℤ := (1 : ℤ) :: ws.map (fun _ => (0 : ℤ)) ++ [-N]
  ((m + 2, v0 :: rest), targets)

private lemma encodeRawNLD_ussToNLD_raw (I : UnboundedSubsetSumInstance) :
    encodeRawNLD (ussToNLD_raw (I.target, I.weights)) = encodeNiceLattice (ussToNLD I) := by
  rw [← encodeRawNLD_eq (ussToNLD I)]
  congr 1
  dsimp only [ussToNLD_raw, ussToNLD, ussGenList]
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · simp only [List.map_cons, List.cons.injEq, true_and]
    rw [zipIdx_eq_finRange_map, List.flatMap_map, List.map_flatMap]
    rfl
  · apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.length_cons, List.length_append, List.length_map, List.length_nil] at hk1
      simp only [List.getElem_map, List.getElem_finRange, ussTarget, Fin.val_cast]
      cases k with
      | zero => rfl
      | succ k' =>
        simp only [List.cons_append, List.getElem_cons_succ]
        rw [if_neg (by omega : k' + 1 ≠ 0)]
        by_cases hlast : k' = I.weights.length
        · subst hlast
          have hidx : (I.weights.map (fun _ => (0 : ℤ)) ++
              [-(2 * (I.target : ℤ) + 1)])[I.weights.length]'(by simp) =
              -(2 * (I.target : ℤ) + 1) := by
            rw [List.getElem_append_right (by simp)]
            simp
          rw [if_pos rfl, hidx]
        · have hlt : k' < I.weights.length := by omega
          rw [List.getElem_append_left (by simp [hlt]), if_neg (by omega)]
          simp

private lemma pt_ussToNLD_raw : PolyTimeGen encRawUSS encRawNLD ussToNLD_raw := by
  have hT := polyTimeGen_fst encN (encList encN)
  have hWs := polyTimeGen_snd encN (encList encN)
  have hM_len := polyTimeGen_comp hWs (pt_listLen encN)
  have hM1 := polyTimeGen_comp (pt_pair hM_len (polyTimeGen_const encRawUSS encN 1)) pt_natAdd
  have hM2 := polyTimeGen_comp (pt_pair hM_len (polyTimeGen_const encRawUSS encN 2)) pt_natAdd
  have hTZ := polyTimeGen_comp hT pt_intOfNat
  have hM := polyTimeGen_comp (pt_pair hTZ (polyTimeGen_const encRawUSS encZ 1)) pt_intAdd
  have h2T := polyTimeGen_comp (pt_pair (polyTimeGen_const encRawUSS encZ 2) hTZ) pt_intMul
  have hN := polyTimeGen_comp (pt_pair h2T (polyTimeGen_const encRawUSS encZ 1)) pt_intAdd
  have hMN := polyTimeGen_comp (pt_pair hM hN) pt_intMul
  have hV0 := pt_pair (polyTimeGen_const encRawUSS encN 0) (pt_pair hM1 hMN)
  let encCtx := encPair encN (encPair encZ encZ)
  have hCtx := pt_pair hM1 (pt_pair hM hN)
  have hStep : PolyTimeGen (encPair encCtx (encPair encN encN)) (encList encRawGen)
      (fun p =>
        let m1 := p.1.1; let M := p.1.2.1; let N := p.1.2.2
        let a := p.2.1; let i := p.2.2
        [(i + 1, 0, M * (a : ℤ)), (i + 1, m1, N * (a : ℤ))]) := by
    have hP1 := polyTimeGen_fst encCtx (encPair encN encN)
    have hP2 := polyTimeGen_snd encCtx (encPair encN encN)
    have hm1 := polyTimeGen_comp hP1 (polyTimeGen_fst encN (encPair encZ encZ))
    have hMc := polyTimeGen_comp (polyTimeGen_comp hP1 (polyTimeGen_snd encN (encPair encZ encZ)))
      (polyTimeGen_fst encZ encZ)
    have hNc := polyTimeGen_comp (polyTimeGen_comp hP1 (polyTimeGen_snd encN (encPair encZ encZ)))
      (polyTimeGen_snd encZ encZ)
    have hA := polyTimeGen_comp (polyTimeGen_comp hP2 (polyTimeGen_fst encN encN)) pt_intOfNat
    have hI := polyTimeGen_comp hP2 (polyTimeGen_snd encN encN)
    have hI1 := polyTimeGen_comp (pt_pair hI (polyTimeGen_const _ encN 1)) pt_natAdd
    have hG1 := pt_pair hI1 (pt_pair (polyTimeGen_const _ encN 0)
      (polyTimeGen_comp (pt_pair hMc hA) pt_intMul))
    have hG2 := pt_pair hI1 (pt_pair hm1 (polyTimeGen_comp (pt_pair hNc hA) pt_intMul))
    have hL2 := polyTimeGen_comp hG2 (pt_listSingle encRawGen)
    exact pt_congr (polyTimeGen_comp (pt_pair hG1 hL2) (pt_listCons encRawGen)) (fun _ => rfl)
  have hRest := polyTimeGen_comp
    (pt_pair hCtx (polyTimeGen_comp hWs (pt_listZipIdx encN)))
    (pt_listFlatMapWithCtx hStep)
  have hGens := polyTimeGen_comp (pt_pair hV0 hRest) (pt_listCons encRawGen)
  have hZeros := polyTimeGen_comp hWs (pt_listMap (polyTimeGen_const encN encZ 0))
  have hNegN := polyTimeGen_comp (polyTimeGen_comp hN pt_intNeg) (pt_listSingle encZ)
  have hMid := polyTimeGen_comp
    (pt_pair (polyTimeGen_const encRawUSS encZ 1) hZeros) (pt_listCons encZ)
  have hTargets := polyTimeGen_comp (pt_pair hMid hNegN) (pt_listAppend encZ)
  exact pt_congr (pt_pair (pt_pair hM2 hGens) hTargets) (fun _ => rfl)

private def reduceUSS (w : List Bool) : List Bool :=
  ((parseRawUSS w).map (encodeRawNLD ∘ ussToNLD_raw)).getD []

private lemma pt_reduceUSS : PolyTime id id reduceUSS :=
  pt_congr
    (polyTimeGen_comp
      (pt_pair
        (polyTimeGen_comp pt_parseRawUSS
          (pt_optMap (polyTimeGen_comp pt_ussToNLD_raw pt_encodeRawNLD)))
        (polyTimeGen_const id id []))
      (pt_optGetD id))
    (fun _ => rfl)

private lemma uss_reducible_to_nld :
    PolyTimeReducible UnboundedSubsetSum NiceLatticeDomination := by
  refine ⟨reduceUSS, pt_reduceUSS, fun w => ?_⟩
  constructor
  · rintro ⟨I, rfl, hsol⟩
    have hp : parseRawUSS (encodeUSS I) = some (I.target, I.weights) :=
      (parseRawUSS_eq_some_iff _ _ _).mpr ⟨I.weights_pos, (encodeRawUSS_eq I).symm⟩
    have hred : reduceUSS (encodeUSS I) = encodeNiceLattice (ussToNLD I) := by
      simp only [reduceUSS, hp, Option.map_some, Function.comp_apply, Option.getD_some]
      exact encodeRawNLD_ussToNLD_raw I
    rw [hred]
    exact ⟨ussToNLD I, rfl, (ussToNLD_iff I).mp hsol⟩
  · intro hdom
    cases hp : parseRawUSS w with
    | none =>
      have hred : reduceUSS w = [] := by simp [reduceUSS, hp]
      rw [hred] at hdom
      exact absurd hdom not_nld_nil
    | some p =>
      rcases p with ⟨t, ws⟩
      have ⟨hpos, hw⟩ := (parseRawUSS_eq_some_iff w t ws).mp hp
      let I : UnboundedSubsetSumInstance := ⟨ws, hpos, t⟩
      have hI_enc : encodeUSS I = w := by rw [hw]; exact (encodeRawUSS_eq I).symm
      have hred : reduceUSS w = encodeNiceLattice (ussToNLD I) := by
        simp only [reduceUSS, hp, Option.map_some, Function.comp_apply, Option.getD_some]
        exact encodeRawNLD_ussToNLD_raw I
      rw [hred] at hdom
      rcases hdom with ⟨J, hJ_enc, hJ_dom⟩
      have hJI : J = ussToNLD I := encodeNiceLattice_injective hJ_enc
      subst hJI
      exact ⟨I, hI_enc, (ussToNLD_iff I).mpr hJ_dom⟩

/-! ### 3. Part F — `PolyTimeReducible ThreeSAT NiceLatticeDomination` and `InP` consequence -/

private abbrev RawLit := ℕ × Bool
private abbrev RawClause := RawLit × RawLit × RawLit
private abbrev RawSAT := List Unit × List RawClause

private abbrev encRawLit := encPair encN encBool
private abbrev encRawClause := encPair encRawLit (encPair encRawLit encRawLit)
private abbrev encRawSAT := encPair (encList encUnit) (encList encRawClause)

private def rawSATValid (p : RawSAT) : Bool :=
  let v := p.1.length
  p.2.all fun cl => decide (cl.1.1 < v) && decide (cl.2.1.1 < v) && decide (cl.2.2.1 < v)

private lemma pt_rawSATValid : PolyTimeGen encRawSAT encBool rawSATValid := by
  have hV := polyTimeGen_comp (polyTimeGen_fst (encList encUnit) (encList encRawClause))
    (pt_listLen encUnit)
  have hCls := polyTimeGen_snd (encList encUnit) (encList encRawClause)
  have hClOk : PolyTimeGen (encPair encN encRawClause) encBool
      (fun p =>
        decide (p.2.1.1 < p.1) && decide (p.2.2.1.1 < p.1) && decide (p.2.2.2.1 < p.1)) := by
    have hP1 := polyTimeGen_fst encN encRawClause
    have hC := polyTimeGen_snd encN encRawClause
    have hL1 := polyTimeGen_comp
      (polyTimeGen_comp hC (polyTimeGen_fst encRawLit (encPair encRawLit encRawLit)))
      (polyTimeGen_fst encN encBool)
    have hC23 := polyTimeGen_comp hC (polyTimeGen_snd encRawLit (encPair encRawLit encRawLit))
    have hL2 := polyTimeGen_comp (polyTimeGen_comp hC23 (polyTimeGen_fst encRawLit encRawLit))
      (polyTimeGen_fst encN encBool)
    have hL3 := polyTimeGen_comp (polyTimeGen_comp hC23 (polyTimeGen_snd encRawLit encRawLit))
      (polyTimeGen_fst encN encBool)
    have h1 := polyTimeGen_comp (pt_pair hL1 hP1) pt_natLt
    have h2 := polyTimeGen_comp (pt_pair hL2 hP1) pt_natLt
    have h3 := polyTimeGen_comp (pt_pair hL3 hP1) pt_natLt
    have h12 := polyTimeGen_comp (pt_pair h1 h2) (pt_boolBinOp (· && ·))
    exact pt_congr (polyTimeGen_comp (pt_pair h12 h3) (pt_boolBinOp (· && ·))) (fun _ => rfl)
  exact pt_congr
    (polyTimeGen_comp (polyTimeGen_comp (pt_pair hV hCls) (pt_listMapWithCtx hClOk)) pt_listAll)
    (fun p => by
      dsimp only [Function.comp_apply, rawSATValid]
      induction p.2 with | nil => rfl | cons _ _ ih => simp [ih])

private def parseRawSAT (w : List Bool) : Option RawSAT :=
  (decodeSyms w).bind fun ss =>
    (splitOnBlk ss).bind fun blks =>
      (exact2 blks).bind fun (b0, b1) =>
        let ov := (splitOnSep b0).bind fun xs0 => (exact1 xs0).bind parseUnary
        let oc := (splitOnSep b1).bind fun xs1 =>
          (listSeqOpt (xs1.map parseLit)).bind listChunk3
        (optPair ov oc).bind fun p =>
          if rawSATValid p then some p else none

private lemma pt_parseRawSAT : PolyTimeGen id (encOpt encRawSAT) parseRawSAT := by
  have hOv : PolyTimeGen (encList encSym) (encOpt (encList encUnit))
      (fun b0 => (splitOnSep b0).bind fun xs0 => (exact1 xs0).bind parseUnary) :=
    polyTimeGen_comp pt_splitOnSep
      (pt_optBind (polyTimeGen_comp (pt_exact1 id) (pt_optBind pt_parseUnary)))
  have hOc : PolyTimeGen (encList encSym) (encOpt (encList encRawClause))
      (fun b1 => (splitOnSep b1).bind fun xs1 => (listSeqOpt (xs1.map parseLit)).bind listChunk3) :=
    polyTimeGen_comp pt_splitOnSep
      (pt_optBind (polyTimeGen_comp (pt_listMap pt_parseLit)
        (polyTimeGen_comp (pt_listSeqOpt encRawLit) (pt_optBind (pt_listChunk3 encRawLit)))))
  have hChk : PolyTimeGen encRawSAT (encOpt encRawSAT)
      (fun p => if rawSATValid p then some p else none) :=
    pt_cond pt_rawSATValid (pt_optSome encRawSAT)
      (polyTimeGen_const encRawSAT (encOpt encRawSAT) none)
  have hB2 := polyTimeGen_comp
    (polyTimeGen_comp
      (pt_pair (polyTimeGen_comp (polyTimeGen_fst (encList encSym) (encList encSym)) hOv)
               (polyTimeGen_comp (polyTimeGen_snd (encList encSym) (encList encSym)) hOc))
      (pt_optPair (encList encUnit) (encList encRawClause)))
    (pt_optBind hChk)
  exact pt_congr
    (polyTimeGen_comp pt_decodeSyms
      (pt_optBind (polyTimeGen_comp pt_splitOnBlk
        (pt_optBind (polyTimeGen_comp (pt_exact2 (encList encSym)) (pt_optBind hB2))))))
    (fun _ => rfl)

private def rawSATSyms (p : RawSAT) : List Sym :=
  unarySyms p.1.length ++ [.blk] ++
  (p.2.flatMap fun cl => litSyms cl.1 ++ litSyms cl.2.1 ++ litSyms cl.2.2) ++ [.blk]

private def satToRaw (Φ : ThreeSATInstance) : RawSAT :=
  (List.replicate Φ.numVars (),
   Φ.clauses.map fun cl =>
     ((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2), (cl.2.2.1.val, cl.2.2.2)))

private lemma encodeSyms_rawSATSyms (Φ : ThreeSATInstance) :
    encodeSyms (rawSATSyms (satToRaw Φ)) = encodeThreeSAT Φ := by
  unfold rawSATSyms satToRaw encodeThreeSAT
  simp only [List.length_replicate, encodeSyms_append, encodeSyms_flatMap, encodeSyms_unarySyms,
    List.flatMap_map, encodeSyms_litSyms]
  rfl

private lemma parseRawSAT_eq_some_iff (w : List Bool) (p : RawSAT) :
    parseRawSAT w = some p ↔ rawSATValid p = true ∧ w = encodeSyms (rawSATSyms p) := by
  rcases p with ⟨varsU, cls⟩
  unfold parseRawSAT
  constructor
  · intro h
    simp only [Option.bind_eq_some_iff] at h
    rcases h with ⟨ss, hss, blks, hblks, ⟨b0, b1⟩, hb2, p', hp', hchk⟩
    have hw := encodeSyms_of_decodeSyms hss
    have ⟨_, hss_eq⟩ := (splitOnBlk_eq_some_iff ss blks).mp hblks
    have hblks_eq := (exact2_eq_some_iff blks (b0, b1)).mp hb2
    subst hblks_eq
    have hval : rawSATValid p' = true ∧ p' = (varsU, cls) := by
      by_cases hv : rawSATValid p' = true
      · simp [hv] at hchk; exact ⟨hv, hchk⟩
      · simp [hv] at hchk
    rcases hval with ⟨hval, rfl⟩
    rw [optPair_eq_some_iff] at hp'
    rcases hp' with ⟨hov, hoc⟩
    simp only [Option.bind_eq_some_iff] at hov hoc
    rcases hov with ⟨xs0, hxs0, s0, hs0, hv⟩
    have hb0 : b0 = unarySyms varsU.length := by
      have h1 := (splitOnSep_eq_some_iff b0 xs0).mp hxs0
      have h2 := (exact1_eq_some_iff xs0 s0).mp hs0
      have h3 := (parseUnary_eq_some_iff s0 varsU).mp hv
      subst h2; subst h3; simpa [unarySyms_eq_boolsToSyms] using h1
    rcases hoc with ⟨xs1, hxs1, lits, hseq, hch⟩
    have hb1 : b1 = cls.flatMap fun cl => litSyms cl.1 ++ litSyms cl.2.1 ++ litSyms cl.2.2 := by
      have h1 := (splitOnSep_eq_some_iff b1 xs1).mp hxs1
      have h2 := (listSeqOpt_map_eq_some_iff parseLit (fun l => l.2 :: l.1.bits)
        parseLit_eq_some_iff xs1 lits).mp hseq
      have h3 := (listChunk3_eq_some_iff lits cls).mp hch
      rw [h1, h2, h3, List.flatMap_map, flatMap_flatMap]
      apply List.flatMap_congr
      intro cl _
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, litSyms_eq_boolsToSyms,
        List.append_assoc]
    refine ⟨hval, ?_⟩
    rw [← hw, hss_eq]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hb0, hb1,
      rawSATSyms, List.append_assoc]
  · rintro ⟨hval, rfl⟩
    unfold rawSATSyms
    rw [decodeSyms_encodeSyms]
    simp only [Option.bind_some]
    have hss : unarySyms varsU.length ++ [Sym.blk] ++
        (cls.flatMap fun cl => litSyms cl.1 ++ litSyms cl.2.1 ++ litSyms cl.2.2) ++ [Sym.blk] =
        ([unarySyms varsU.length,
          cls.flatMap fun cl => litSyms cl.1 ++ litSyms cl.2.1 ++ litSyms cl.2.2]).flatMap
          fun b => b ++ [.blk] := by
      simp [List.flatMap_cons, List.append_assoc]
    have hnb : ∀ b ∈ [unarySyms varsU.length,
        cls.flatMap fun cl => litSyms cl.1 ++ litSyms cl.2.1 ++ litSyms cl.2.2], Sym.blk ∉ b := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact blk_not_mem_unarySyms varsU.length
      · intro h; rw [List.mem_flatMap] at h; rcases h with ⟨cl, _, hcl⟩
        simp only [List.mem_append] at hcl
        rcases hcl with (h1 | h2) | h3
        · exact blk_not_mem_litSyms cl.1 h1
        · exact blk_not_mem_litSyms cl.2.1 h2
        · exact blk_not_mem_litSyms cl.2.2 h3
    rw [hss, (splitOnBlk_eq_some_iff _ _).mpr ⟨hnb, rfl⟩]
    simp only [Option.bind_some, exact2]
    have hb0 : splitOnSep (unarySyms varsU.length) = some [List.replicate varsU.length true] :=
      (splitOnSep_eq_some_iff _ _).mpr (by simp [unarySyms_eq_boolsToSyms])
    have hb1 : splitOnSep (cls.flatMap fun cl => litSyms cl.1 ++ litSyms cl.2.1 ++ litSyms cl.2.2) =
        some (cls.flatMap fun cl => [cl.1.2 :: cl.1.1.bits, cl.2.1.2 :: cl.2.1.1.bits,
          cl.2.2.2 :: cl.2.2.1.bits]) :=
      (splitOnSep_eq_some_iff _ _).mpr (by
        rw [flatMap_flatMap]
        apply List.flatMap_congr
        intro cl _
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, litSyms_eq_boolsToSyms,
          List.append_assoc])
    have hseq : listSeqOpt
        ((cls.flatMap fun cl => [cl.1.2 :: cl.1.1.bits, cl.2.1.2 :: cl.2.1.1.bits,
          cl.2.2.2 :: cl.2.2.1.bits]).map parseLit) =
        some (cls.flatMap fun cl => [cl.1, cl.2.1, cl.2.2]) :=
      (listSeqOpt_map_eq_some_iff parseLit (fun l => l.2 :: l.1.bits)
        parseLit_eq_some_iff _ _).mpr (by
          rw [List.map_flatMap]
          apply List.flatMap_congr
          intro cl _; rfl)
    have hch : listChunk3 (cls.flatMap fun cl => [cl.1, cl.2.1, cl.2.2]) = some cls :=
      (listChunk3_eq_some_iff _ _).mpr rfl
    rw [hb0, hb1]
    simp only [Option.bind_some, exact1, (parseUnary_eq_some_iff _ varsU).mpr rfl, hseq, hch,
      optPair, hval, ↓reduceIte]

private def powB (kU posU : List Unit) : ℕ :=
  2 ^ (posU.flatMap fun _ => kU).length

private lemma powB_eq (kU posU : List Unit) :
    powB kU posU = (2 ^ kU.length) ^ posU.length := by
  unfold powB
  have hlen : (posU.flatMap fun _ => kU).length = posU.length * kU.length := by
    induction posU with
    | nil => simp
    | cons _ ps ih => simp [ih, Nat.succ_mul]; omega
  rw [hlen, mul_comm, pow_mul]

private lemma pt_powB :
    PolyTimeGen (encPair (encList encUnit) (encList encUnit)) encN (fun p => powB p.1 p.2) :=
  pt_congr
    (polyTimeGen_comp (pt_listFlatMapWithCtx (polyTimeGen_fst (encList encUnit) encUnit))
      pt_natPow2Unary)
    (fun _ => rfl)

private def litEqRaw (a b : RawLit) : Bool :=
  decide (a.1 = b.1) && (a.2 == b.2)

private lemma pt_litEqRaw :
    PolyTimeGen (encPair encRawLit encRawLit) encBool (fun p => litEqRaw p.1 p.2) := by
  have hA := polyTimeGen_fst encRawLit encRawLit
  have hB := polyTimeGen_snd encRawLit encRawLit
  have hEqN := polyTimeGen_comp
    (pt_pair (polyTimeGen_comp hA (polyTimeGen_fst encN encBool))
             (polyTimeGen_comp hB (polyTimeGen_fst encN encBool)))
    pt_natEq
  have hEqB := polyTimeGen_comp
    (pt_pair (polyTimeGen_comp hA (polyTimeGen_snd encN encBool))
             (polyTimeGen_comp hB (polyTimeGen_snd encN encBool)))
    (pt_boolBinOp (· == ·))
  exact pt_congr (polyTimeGen_comp (pt_pair hEqN hEqB) (pt_boolBinOp (· && ·))) (fun _ => rfl)

private def litInClauseRaw (l : RawLit) (cl : RawClause) : Bool :=
  litEqRaw l cl.1 || litEqRaw l cl.2.1 || litEqRaw l cl.2.2

private lemma pt_litInClauseRaw :
    PolyTimeGen (encPair encRawLit encRawClause) encBool (fun p => litInClauseRaw p.1 p.2) := by
  have hL := polyTimeGen_fst encRawLit encRawClause
  have hC := polyTimeGen_snd encRawLit encRawClause
  have hC1 := polyTimeGen_comp hC (polyTimeGen_fst encRawLit (encPair encRawLit encRawLit))
  have hC23 := polyTimeGen_comp hC (polyTimeGen_snd encRawLit (encPair encRawLit encRawLit))
  have hC2 := polyTimeGen_comp hC23 (polyTimeGen_fst encRawLit encRawLit)
  have hC3 := polyTimeGen_comp hC23 (polyTimeGen_snd encRawLit encRawLit)
  have h1 := polyTimeGen_comp (pt_pair hL hC1) pt_litEqRaw
  have h2 := polyTimeGen_comp (pt_pair hL hC2) pt_litEqRaw
  have h3 := polyTimeGen_comp (pt_pair hL hC3) pt_litEqRaw
  have h12 := polyTimeGen_comp (pt_pair h1 h2) (pt_boolBinOp (· || ·))
  exact pt_congr (polyTimeGen_comp (pt_pair h12 h3) (pt_boolBinOp (· || ·))) (fun _ => rfl)

private def satToUSS_raw (p : RawSAT) : RawUSS :=
  let varsU := p.1
  let cls := p.2
  let clsU := List.replicate cls.length ()
  let topU := varsU ++ clsU ++ clsU
  let kU := topU ++ [(), ()]
  let topPow := powB kU topU
  let varsIdx := zipUnaryIdxAux [] varsU
  let clsIdx := zipUnaryIdxAux [] cls
  let itemVar (iU : List Unit) (pol : Bool) : ℕ :=
    let i := iU.length
    topPow + powB kU iU +
      (clsIdx.map fun (cl, jU) =>
        if litInClauseRaw (i, pol) cl then powB kU (varsU ++ jU) else 0).sum
  let varWs := varsIdx.flatMap fun (_, iU) => [itemVar iU true, itemVar iU false]
  let clWs := clsIdx.flatMap fun (_, jU) =>
    [ topPow + powB kU (varsU ++ jU) + powB kU (varsU ++ clsU ++ jU),
      topPow + powB kU (varsU ++ clsU ++ jU) ]
  let target :=
    topU.length * topPow +
    (varsIdx.map fun (_, iU) => powB kU iU).sum +
    (clsIdx.map fun (_, jU) => 3 * powB kU (varsU ++ jU)).sum +
    (clsIdx.map fun (_, jU) => 2 * powB kU (varsU ++ clsU ++ jU)).sum
  (target, varWs ++ clWs)

private lemma satToUSS_raw_eq (Φ : ThreeSATInstance) :
    satToUSS_raw (satToRaw Φ) = ((satToUSS Φ).target, (satToUSS Φ).weights) := by
  dsimp only [satToUSS_raw, satToRaw, satToUSS, satTarget, satWeights]
  have hvarsIdx : zipUnaryIdxAux [] (List.replicate Φ.numVars ()) =
      (List.finRange Φ.numVars).map fun i => ((), List.replicate i.val ()) := by
    apply List.ext_getElem
    · simp [zipUnaryIdxAux_length]
    · intro k h1 h2
      have hk : k < (List.replicate Φ.numVars ()).length := by
        simpa [zipUnaryIdxAux_length] using h1
      rw [zipUnaryIdxAux_getElem _ _ _ hk]
      simp
  have hclsIdx : zipUnaryIdxAux []
      (Φ.clauses.map fun cl =>
        ((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2), (cl.2.2.1.val, cl.2.2.2))) =
      (List.finRange Φ.clauses.length).map fun j =>
        let cl := Φ.clauses.get j
        (((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2), (cl.2.2.1.val, cl.2.2.2)),
         List.replicate j.val ()) := by
    apply List.ext_getElem
    · simp [zipUnaryIdxAux_length]
    · intro k h1 h2
      have hk : k < (Φ.clauses.map fun cl =>
          ((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2), (cl.2.2.1.val, cl.2.2.2))).length := by
        simpa [zipUnaryIdxAux_length] using h1
      rw [zipUnaryIdxAux_getElem _ _ _ hk]
      simp
  have hlit : ∀ (i : Fin Φ.numVars) (pol : Bool) (j : Fin Φ.clauses.length),
      let cl := Φ.clauses.get j
      litInClauseRaw (i.val, pol)
        ((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2), (cl.2.2.1.val, cl.2.2.2)) =
      litInClause (i, pol) cl := fun i pol j => by
    dsimp only [litInClauseRaw, litEqRaw, litInClause]
    rcases Φ.clauses.get j with ⟨⟨v1, b1⟩, ⟨v2, b2⟩, ⟨v3, b3⟩⟩
    cases pol <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp [Fin.ext_iff, Bool.or_assoc]
  have hlen2 : ([(), ()] : List Unit).length = 2 := rfl
  have htop : Φ.numVars + Φ.clauses.length + Φ.clauses.length =
      Φ.numVars + 2 * Φ.clauses.length := by omega
  have hbase : 2 ^ (Φ.numVars + 2 * Φ.clauses.length + 2) =
      satBase Φ.numVars Φ.clauses.length := rfl
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [hvarsIdx, hclsIdx]
    simp only [List.map_map, powB_eq, List.length_append, List.length_replicate, List.length_map,
      hlen2, htop, hbase]
    rw [list_sum_map_finRange_nat, list_sum_map_finRange_nat, list_sum_map_finRange_nat]
    simp only [Function.comp_apply, List.length_replicate]
  · dsimp only
    rw [hvarsIdx, hclsIdx]
    congr 1
    · rw [List.flatMap_map]
      apply List.flatMap_congr
      intro i _
      simp only [List.map_map, powB_eq, List.length_append, List.length_replicate, List.length_map,
        hlen2, htop, hbase, satItemVar]
      rw [list_sum_map_finRange_nat, list_sum_map_finRange_nat]
      simp only [Function.comp_apply, List.length_replicate, hlit]
    · rw [List.flatMap_map]
      apply List.flatMap_congr
      intro j _
      simp only [powB_eq, List.length_append, List.length_replicate, List.length_map,
        hlen2, htop, hbase, satItemSlack, satItemPad]

private lemma pt_satToUSS_raw : PolyTimeGen encRawSAT encRawUSS satToUSS_raw := by
  have hVarsU := polyTimeGen_fst (encList encUnit) (encList encRawClause)
  have hCls := polyTimeGen_snd (encList encUnit) (encList encRawClause)
  have hClsU := polyTimeGen_comp hCls (pt_listToUnary encRawClause)
  have hV_C := polyTimeGen_comp (pt_pair hVarsU hClsU) (pt_listAppend encUnit)
  have hTopU := polyTimeGen_comp (pt_pair hV_C hClsU) (pt_listAppend encUnit)
  have hKU := polyTimeGen_comp
    (pt_pair hTopU (polyTimeGen_const encRawSAT (encList encUnit) [(), ()]))
    (pt_listAppend encUnit)
  have hTopPow := polyTimeGen_comp (pt_pair hKU hTopU) pt_powB
  have hVarsIdx := polyTimeGen_comp hVarsU (pt_listZipUnaryIdx encUnit)
  have hClsIdx := polyTimeGen_comp hCls (pt_listZipUnaryIdx encRawClause)
  -- Context for `itemVar`: `((varsU, kU), (clsIdx, topPow))`
  let encClsIdx := encList (encPair encRawClause (encList encUnit))
  let encVCtx := encPair (encPair (encList encUnit) (encList encUnit)) (encPair encClsIdx encN)
  have hVCtx := pt_pair (pt_pair hVarsU hKU) (pt_pair hClsIdx hTopPow)
  have hItemVar (pol : Bool) :
      PolyTimeGen (encPair encVCtx (encPair encUnit (encList encUnit))) encN
      (fun p =>
        let varsU := p.1.1.1; let kU := p.1.1.2
        let clsIdx := p.1.2.1; let topPow := p.1.2.2
        let iU := p.2.2
        topPow + powB kU iU +
          (clsIdx.map fun (cl, jU) =>
            if litInClauseRaw (iU.length, pol) cl then powB kU (varsU ++ jU) else 0).sum) := by
    have hP1 := polyTimeGen_fst encVCtx (encPair encUnit (encList encUnit))
    have hP2 := polyTimeGen_snd encVCtx (encPair encUnit (encList encUnit))
    have hVU := polyTimeGen_comp (polyTimeGen_comp hP1
      (polyTimeGen_fst (encPair (encList encUnit) (encList encUnit)) (encPair encClsIdx encN)))
      (polyTimeGen_fst (encList encUnit) (encList encUnit))
    have hK := polyTimeGen_comp (polyTimeGen_comp hP1
      (polyTimeGen_fst (encPair (encList encUnit) (encList encUnit)) (encPair encClsIdx encN)))
      (polyTimeGen_snd (encList encUnit) (encList encUnit))
    have hCI := polyTimeGen_comp (polyTimeGen_comp hP1
      (polyTimeGen_snd (encPair (encList encUnit) (encList encUnit)) (encPair encClsIdx encN)))
      (polyTimeGen_fst encClsIdx encN)
    have hTP := polyTimeGen_comp (polyTimeGen_comp hP1
      (polyTimeGen_snd (encPair (encList encUnit) (encList encUnit)) (encPair encClsIdx encN)))
      (polyTimeGen_snd encClsIdx encN)
    have hIU := polyTimeGen_comp hP2 (polyTimeGen_snd encUnit (encList encUnit))
    have hI := polyTimeGen_comp hIU (pt_listLen encUnit)
    have hVPow := polyTimeGen_comp (pt_pair hK hIU) pt_powB
    let encInner := encPair encN (encPair (encList encUnit) (encList encUnit))
    have hInner := pt_pair hI (pt_pair hVU hK)
    have hTerm : PolyTimeGen (encPair encInner (encPair encRawClause (encList encUnit))) encN
        (fun q =>
          if litInClauseRaw (q.1.1, pol) q.2.1 then powB q.1.2.2 (q.1.2.1 ++ q.2.2) else 0) := by
      have q1 := polyTimeGen_fst encInner (encPair encRawClause (encList encUnit))
      have q2 := polyTimeGen_snd encInner (encPair encRawClause (encList encUnit))
      have qI := polyTimeGen_comp q1
        (polyTimeGen_fst encN (encPair (encList encUnit) (encList encUnit)))
      have qVU := polyTimeGen_comp (polyTimeGen_comp q1
        (polyTimeGen_snd encN (encPair (encList encUnit) (encList encUnit))))
        (polyTimeGen_fst (encList encUnit) (encList encUnit))
      have qK := polyTimeGen_comp (polyTimeGen_comp q1
        (polyTimeGen_snd encN (encPair (encList encUnit) (encList encUnit))))
        (polyTimeGen_snd (encList encUnit) (encList encUnit))
      have qCl := polyTimeGen_comp q2 (polyTimeGen_fst encRawClause (encList encUnit))
      have qJU := polyTimeGen_comp q2 (polyTimeGen_snd encRawClause (encList encUnit))
      have qLit := pt_pair qI (polyTimeGen_const _ encBool pol)
      have qIn := polyTimeGen_comp (pt_pair qLit qCl) pt_litInClauseRaw
      have qPow := polyTimeGen_comp
        (pt_pair qK (polyTimeGen_comp (pt_pair qVU qJU) (pt_listAppend encUnit))) pt_powB
      exact pt_congr (pt_cond qIn qPow (polyTimeGen_const _ encN 0)) (fun _ => rfl)
    have hSum := polyTimeGen_comp (polyTimeGen_comp (pt_pair hInner hCI) (pt_listMapWithCtx hTerm))
      pt_sumNatList
    have hAdd1 := polyTimeGen_comp (pt_pair hTP hVPow) pt_natAdd
    exact pt_congr (polyTimeGen_comp (pt_pair hAdd1 hSum) pt_natAdd) (fun _ => rfl)
  have hVarPair :=
    polyTimeGen_comp
      (pt_pair (hItemVar true) (polyTimeGen_comp (hItemVar false) (pt_listSingle encN)))
      (pt_listCons encN)
  have hVarWs := polyTimeGen_comp (pt_pair hVCtx hVarsIdx) (pt_listFlatMapWithCtx hVarPair)
  -- Context for `clWs`: `((varsU, clsU), (kU, topPow))`
  let encCCtx :=
    encPair (encPair (encList encUnit) (encList encUnit)) (encPair (encList encUnit) encN)
  have hCCtx := pt_pair (pt_pair hVarsU hClsU) (pt_pair hKU hTopPow)
  have hClStep :
      PolyTimeGen (encPair encCCtx (encPair encRawClause (encList encUnit))) (encList encN)
      (fun p =>
        let varsU := p.1.1.1; let clsU := p.1.1.2; let kU := p.1.2.1; let topPow := p.1.2.2
        let jU := p.2.2
        [ topPow + powB kU (varsU ++ jU) + powB kU (varsU ++ clsU ++ jU),
          topPow + powB kU (varsU ++ clsU ++ jU) ]) := by
    have p1 := polyTimeGen_fst encCCtx (encPair encRawClause (encList encUnit))
    have p2 := polyTimeGen_snd encCCtx (encPair encRawClause (encList encUnit))
    have pVU := polyTimeGen_comp (polyTimeGen_comp p1 (polyTimeGen_fst _ _)) (polyTimeGen_fst _ _)
    have pCU := polyTimeGen_comp (polyTimeGen_comp p1 (polyTimeGen_fst _ _)) (polyTimeGen_snd _ _)
    have pK := polyTimeGen_comp (polyTimeGen_comp p1 (polyTimeGen_snd _ _)) (polyTimeGen_fst _ _)
    have pTP := polyTimeGen_comp (polyTimeGen_comp p1 (polyTimeGen_snd _ _)) (polyTimeGen_snd _ _)
    have pJU := polyTimeGen_comp p2 (polyTimeGen_snd encRawClause (encList encUnit))
    have pVJ := polyTimeGen_comp (pt_pair pVU pJU) (pt_listAppend encUnit)
    have pVC := polyTimeGen_comp (pt_pair pVU pCU) (pt_listAppend encUnit)
    have pVCJ := polyTimeGen_comp (pt_pair pVC pJU) (pt_listAppend encUnit)
    have pB1 := polyTimeGen_comp (pt_pair pK pVJ) pt_powB
    have pB2 := polyTimeGen_comp (pt_pair pK pVCJ) pt_powB
    have hPad := polyTimeGen_comp (pt_pair pTP pB2) pt_natAdd
    have hSlk := polyTimeGen_comp
      (pt_pair (polyTimeGen_comp (pt_pair pTP pB1) pt_natAdd) pB2) pt_natAdd
    exact pt_congr (polyTimeGen_comp (pt_pair hSlk (polyTimeGen_comp hPad (pt_listSingle encN)))
      (pt_listCons encN)) (fun _ => rfl)
  have hClWs := polyTimeGen_comp (pt_pair hCCtx hClsIdx) (pt_listFlatMapWithCtx hClStep)
  have hAllWs := polyTimeGen_comp (pt_pair hVarWs hClWs) (pt_listAppend encN)
  -- Target terms
  have hT0 := polyTimeGen_comp
    (pt_pair (polyTimeGen_comp hTopU (pt_listLen encUnit)) hTopPow) pt_natMul
  have hT1Step : PolyTimeGen (encPair (encList encUnit) (encPair encUnit (encList encUnit))) encN
      (fun p => powB p.1 p.2.2) :=
    pt_congr
      (polyTimeGen_comp
        (pt_pair (polyTimeGen_fst _ _)
          (polyTimeGen_comp (polyTimeGen_snd _ _) (polyTimeGen_snd encUnit (encList encUnit))))
        pt_powB)
      (fun _ => rfl)
  have hT1 := polyTimeGen_comp (polyTimeGen_comp (pt_pair hKU hVarsIdx) (pt_listMapWithCtx hT1Step))
    pt_sumNatList
  let encU2 := encPair (encList encUnit) (encList encUnit)
  let encClU := encPair encRawClause (encList encUnit)
  have hT2Step : PolyTimeGen (encPair encU2 encClU) encN
      (fun p => 3 * powB p.1.2 (p.1.1 ++ p.2.2)) := by
    have p1 := polyTimeGen_fst encU2 encClU
    have p2 := polyTimeGen_snd encU2 encClU
    have pVU := polyTimeGen_comp p1 (polyTimeGen_fst (encList encUnit) (encList encUnit))
    have pK := polyTimeGen_comp p1 (polyTimeGen_snd (encList encUnit) (encList encUnit))
    have pJU := polyTimeGen_comp p2 (polyTimeGen_snd encRawClause (encList encUnit))
    have pPow := polyTimeGen_comp
      (pt_pair pK (polyTimeGen_comp (pt_pair pVU pJU) (pt_listAppend encUnit))) pt_powB
    exact pt_congr
      (polyTimeGen_comp (pt_pair (polyTimeGen_const (encPair encU2 encClU) encN 3) pPow) pt_natMul)
      (fun _ => rfl)
  have hT2 := polyTimeGen_comp
    (polyTimeGen_comp (pt_pair (pt_pair hVarsU hKU) hClsIdx) (pt_listMapWithCtx hT2Step))
    pt_sumNatList
  have hT3Step : PolyTimeGen (encPair encU2 encClU) encN
      (fun p => 2 * powB p.1.2 (p.1.1 ++ p.2.2)) := by
    have p1 := polyTimeGen_fst encU2 encClU
    have p2 := polyTimeGen_snd encU2 encClU
    have pVC := polyTimeGen_comp p1 (polyTimeGen_fst (encList encUnit) (encList encUnit))
    have pK := polyTimeGen_comp p1 (polyTimeGen_snd (encList encUnit) (encList encUnit))
    have pJU := polyTimeGen_comp p2 (polyTimeGen_snd encRawClause (encList encUnit))
    have pPow := polyTimeGen_comp
      (pt_pair pK (polyTimeGen_comp (pt_pair pVC pJU) (pt_listAppend encUnit))) pt_powB
    exact pt_congr
      (polyTimeGen_comp (pt_pair (polyTimeGen_const (encPair encU2 encClU) encN 2) pPow) pt_natMul)
      (fun _ => rfl)
  have hT3 := polyTimeGen_comp
    (polyTimeGen_comp (pt_pair (pt_pair hV_C hKU) hClsIdx) (pt_listMapWithCtx hT3Step))
    pt_sumNatList
  have hTgt := polyTimeGen_comp
    (pt_pair
      (polyTimeGen_comp (pt_pair (polyTimeGen_comp (pt_pair hT0 hT1) pt_natAdd) hT2) pt_natAdd)
      hT3)
    pt_natAdd
  exact pt_congr (pt_pair hTgt hAllWs) (fun _ => rfl)

private def reduceSATToUSS (w : List Bool) : List Bool :=
  ((parseRawSAT w).map (encodeRawUSS ∘ satToUSS_raw)).getD []

private lemma pt_reduceSATToUSS : PolyTime id id reduceSATToUSS :=
  pt_congr
    (polyTimeGen_comp
      (pt_pair
        (polyTimeGen_comp pt_parseRawSAT
          (pt_optMap (polyTimeGen_comp pt_satToUSS_raw pt_encodeRawUSS)))
        (polyTimeGen_const id id []))
      (pt_optGetD id))
    (fun _ => rfl)

private lemma threeSAT_reducible_to_uss :
    PolyTimeReducible ThreeSAT UnboundedSubsetSum := by
  refine ⟨reduceSATToUSS, pt_reduceSATToUSS, fun w => ?_⟩
  constructor
  · rintro ⟨Φ, rfl, hsat⟩
    have hval : rawSATValid (satToRaw Φ) = true := by
      simp only [rawSATValid, satToRaw, List.length_replicate, List.all_eq_true, List.mem_map,
        Bool.and_eq_true, decide_eq_true_eq]
      rintro _ ⟨cl, _, rfl⟩
      exact ⟨⟨cl.1.1.isLt, cl.2.1.1.isLt⟩, cl.2.2.1.isLt⟩
    have hp : parseRawSAT (encodeThreeSAT Φ) = some (satToRaw Φ) :=
      (parseRawSAT_eq_some_iff _ _).mpr ⟨hval, (encodeSyms_rawSATSyms Φ).symm⟩
    have hred : reduceSATToUSS (encodeThreeSAT Φ) = encodeUSS (satToUSS Φ) := by
      simp only [reduceSATToUSS, hp, Option.map_some, Function.comp_apply, Option.getD_some,
        satToUSS_raw_eq]
      exact encodeRawUSS_eq (satToUSS Φ)
    rw [hred]
    exact ⟨satToUSS Φ, rfl, (satToUSS_iff Φ).mp hsat⟩
  · intro huss
    cases hp : parseRawSAT w with
    | none =>
      have hred : reduceSATToUSS w = [] := by simp [reduceSATToUSS, hp]
      rw [hred] at huss
      exact absurd huss not_uss_nil
    | some p =>
      rcases p with ⟨varsU, cls⟩
      have ⟨hval, hw⟩ := (parseRawSAT_eq_some_iff w (varsU, cls)).mp hp
      have hbounds : ∀ cl ∈ cls,
          cl.1.1 < varsU.length ∧ cl.2.1.1 < varsU.length ∧ cl.2.2.1 < varsU.length := by
        intro cl hcl
        have h := (List.all_eq_true.mp hval) cl hcl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨h.1.1, h.1.2, h.2⟩
      let clsFin : List ((Fin varsU.length × Bool) × (Fin varsU.length × Bool) ×
          (Fin varsU.length × Bool)) :=
        cls.attach.map fun ⟨cl, hcl⟩ =>
          let hb := hbounds cl hcl
          ((⟨cl.1.1, hb.1⟩, cl.1.2), (⟨cl.2.1.1, hb.2.1⟩, cl.2.1.2), (⟨cl.2.2.1, hb.2.2⟩, cl.2.2.2))
      let Φ : ThreeSATInstance := ⟨varsU.length, clsFin⟩
      have hsatRaw : satToRaw Φ = (varsU, cls) := by
        apply Prod.ext
        · change List.replicate varsU.length () = varsU
          suffices ∀ u : List Unit, List.replicate u.length () = u from this varsU
          intro u; induction u with
          | nil => rfl
          | cons x xs ih => cases x; simp [List.replicate_succ, ih]
        · apply List.ext_getElem
          · simp [satToRaw, Φ, clsFin]
          · intro k hk1 hk2
            simp [satToRaw, Φ, clsFin]
      have hΦ_enc : encodeThreeSAT Φ = w := by
        rw [← encodeSyms_rawSATSyms Φ, hsatRaw, hw]
      have hred : reduceSATToUSS w = encodeUSS (satToUSS Φ) := by
        simp only [reduceSATToUSS, hp, Option.map_some, Function.comp_apply, Option.getD_some,
          ← hsatRaw, satToUSS_raw_eq]
        exact encodeRawUSS_eq (satToUSS Φ)
      rw [hred] at huss
      rcases huss with ⟨J, hJ_enc, hJ_sol⟩
      have hJI : J = satToUSS Φ := encodeUSS_injective hJ_enc
      subst hJI
      exact ⟨Φ, hΦ_enc, (satToUSS_iff Φ).mpr hJ_sol⟩

private lemma threeSAT_reducible_to_nld :
    PolyTimeReducible ThreeSAT NiceLatticeDomination := by
  obtain ⟨r1, hr1, hiff1⟩ := threeSAT_reducible_to_uss
  obtain ⟨r2, hr2, hiff2⟩ := uss_reducible_to_nld
  exact ⟨r2 ∘ r1, polyTime_comp hr1 hr2, fun x => (hiff1 x).trans (hiff2 (r1 x))⟩

private lemma inP_nld_imp_inP_threeSAT :
    InP NiceLatticeDomination → InP ThreeSAT := by
  rintro ⟨decNLD, hPT, hdec⟩
  obtain ⟨red, hredPT, hredIff⟩ := threeSAT_reducible_to_nld
  exact ⟨decNLD ∘ red, polyTime_comp hredPT hPT, fun x => (hdec (red x)).trans (hredIff x).symm⟩

/-! ### 4. Part G — `InNP NiceLatticeDomination` -/

private def parseCert (w : List Bool) : Option (List ℤ) :=
  (decodeSyms w).bind fun ss =>
    (splitOnSep ss).bind fun items =>
      listSeqOpt (items.map parseInt)

private lemma pt_parseCert : PolyTimeGen id (encOpt (encList encZ)) parseCert :=
  pt_congr
    (polyTimeGen_comp pt_decodeSyms
      (pt_optBind (polyTimeGen_comp pt_splitOnSep
        (pt_optBind (polyTimeGen_comp (pt_listMap pt_parseInt) (pt_listSeqOpt encZ))))))
    (fun _ => rfl)

private lemma parseCert_eq_some_iff (w : List Bool) (cs : List ℤ) :
    parseCert w = some cs ↔ w = cs.flatMap encInt := by
  unfold parseCert
  constructor
  · intro h
    simp only [Option.bind_eq_some_iff] at h
    rcases h with ⟨ss, hss, items, hitems, hseq⟩
    have hw := encodeSyms_of_decodeSyms hss
    have h1 := (splitOnSep_eq_some_iff ss items).mp hitems
    have hitems_eq := (listSeqOpt_map_eq_some_iff parseInt
      (fun z => decide (z < 0) :: z.natAbs.bits) parseInt_eq_some_iff items cs).mp hseq
    have hss_eq : ss = cs.flatMap intSyms := by
      rw [h1, hitems_eq, List.flatMap_map]
      apply List.flatMap_congr
      intro z _; exact (intSyms_eq_boolsToSyms z).symm
    rw [← hw, hss_eq, encodeSyms_flatMap]
    simp [encodeSyms_intSyms]
  · rintro rfl
    have henc : cs.flatMap encInt = encodeSyms (cs.flatMap intSyms) := by
      rw [encodeSyms_flatMap]; simp [encodeSyms_intSyms]
    rw [henc, decodeSyms_encodeSyms]
    simp only [Option.bind_some]
    have hsp : splitOnSep (cs.flatMap intSyms) =
        some (cs.map fun z => decide (z < 0) :: z.natAbs.bits) :=
      (splitOnSep_eq_some_iff _ _).mpr (by
        rw [List.flatMap_map]
        apply List.flatMap_congr
        intro z _; exact intSyms_eq_boolsToSyms z)
    rw [hsp]
    simp only [Option.bind_some]
    exact (listSeqOpt_eq_some_iff _ _).mpr (by
      rw [List.map_map]
      apply List.map_congr_left
      intro z _; simp [Function.comp_apply, parseInt_eq_some_iff])

private def checkRawNLD (p : RawNLD × List ℤ) : Bool :=
  let gens := p.1.1.2
  let targets := p.1.2
  let cs := p.2
  let gc := gens.zip cs
  decide (cs.length = gens.length) &&
  (targets.zipIdx 0).all fun (t, i) =>
    decide (t ≤ (gc.map fun (g, ck) =>
      if decide (i = g.1) then ck * g.2.2
      else if decide (i = g.2.1) then -(ck * g.2.2)
      else 0).sum)

private lemma pt_checkRawNLD :
    PolyTimeGen (encPair encRawNLD (encList encZ)) encBool checkRawNLD := by
  have hR := polyTimeGen_fst encRawNLD (encList encZ)
  have hCs := polyTimeGen_snd encRawNLD (encList encZ)
  have hGens := polyTimeGen_comp
    (polyTimeGen_comp hR (polyTimeGen_fst (encPair encN (encList encRawGen)) (encList encZ)))
    (polyTimeGen_snd encN (encList encRawGen))
  have hTs := polyTimeGen_comp hR
    (polyTimeGen_snd (encPair encN (encList encRawGen)) (encList encZ))
  have hLenEq := polyTimeGen_comp
    (pt_pair (polyTimeGen_comp hCs (pt_listLen encZ))
      (polyTimeGen_comp hGens (pt_listLen encRawGen)))
    pt_natEq
  have hGC := polyTimeGen_comp (pt_pair hGens hCs) (pt_listZip encRawGen encZ)
  have hTIdx := polyTimeGen_comp hTs (pt_listZipIdx encZ)
  let encGC := encList (encPair encRawGen encZ)
  have hCoordOk : PolyTimeGen (encPair encGC (encPair encZ encN)) encBool
      (fun q =>
        decide (q.2.1 ≤ (q.1.map fun (g, ck) =>
          if decide (q.2.2 = g.1) then ck * g.2.2
          else if decide (q.2.2 = g.2.1) then -(ck * g.2.2)
          else 0).sum)) := by
    have qGC := polyTimeGen_fst encGC (encPair encZ encN)
    have qT := polyTimeGen_comp
      (polyTimeGen_snd encGC (encPair encZ encN)) (polyTimeGen_fst encZ encN)
    have qI := polyTimeGen_comp
      (polyTimeGen_snd encGC (encPair encZ encN)) (polyTimeGen_snd encZ encN)
    have hTerm : PolyTimeGen (encPair encN (encPair encRawGen encZ)) encZ
        (fun s =>
          if decide (s.1 = s.2.1.1) then s.2.2 * s.2.1.2.2
          else if decide (s.1 = s.2.1.2.1) then -(s.2.2 * s.2.1.2.2)
          else 0) := by
      have sI := polyTimeGen_fst encN (encPair encRawGen encZ)
      have sGC := polyTimeGen_snd encN (encPair encRawGen encZ)
      have sG := polyTimeGen_comp sGC (polyTimeGen_fst encRawGen encZ)
      have sC := polyTimeGen_comp sGC (polyTimeGen_snd encRawGen encZ)
      have sU := polyTimeGen_comp sG (polyTimeGen_fst encN (encPair encN encZ))
      have sV := polyTimeGen_comp (polyTimeGen_comp sG (polyTimeGen_snd encN (encPair encN encZ)))
        (polyTimeGen_fst encN encZ)
      have sW := polyTimeGen_comp (polyTimeGen_comp sG (polyTimeGen_snd encN (encPair encN encZ)))
        (polyTimeGen_snd encN encZ)
      have sCW := polyTimeGen_comp (pt_pair sC sW) pt_intMul
      have sNegCW := polyTimeGen_comp sCW pt_intNeg
      have sEqU := polyTimeGen_comp (pt_pair sI sU) pt_natEq
      have sEqV := polyTimeGen_comp (pt_pair sI sV) pt_natEq
      exact pt_congr
        (pt_cond sEqU sCW (pt_cond sEqV sNegCW (polyTimeGen_const _ encZ 0)))
        (fun _ => rfl)
    have hSum := polyTimeGen_comp (polyTimeGen_comp (pt_pair qI qGC) (pt_listMapWithCtx hTerm))
      pt_sumIntList
    exact pt_congr (polyTimeGen_comp (pt_pair qT hSum) pt_intLe) (fun _ => rfl)
  have hAllDom : PolyTimeGen (encPair encRawNLD (encList encZ)) encBool
      (fun p => (p.1.2.zipIdx 0).all fun (t, i) =>
        decide (t ≤ ((p.1.1.2.zip p.2).map fun (g, ck) =>
          if decide (i = g.1) then ck * g.2.2
          else if decide (i = g.2.1) then -(ck * g.2.2)
          else 0).sum)) :=
    pt_congr (polyTimeGen_comp
      (polyTimeGen_comp (pt_pair hGC hTIdx) (pt_listMapWithCtx hCoordOk)) pt_listAll)
      (fun p => by
        dsimp only [Function.comp_apply]
        induction (p.1.2.zipIdx 0) with | nil => rfl | cons _ _ _ => simp)
  exact pt_congr (polyTimeGen_comp (pt_pair hLenEq hAllDom) (pt_boolBinOp (· && ·))) (fun _ => rfl)

private def verifyNLD_fn (p : List Bool × List Bool) : Bool :=
  ((optPair (parseRawNLD p.1) (parseCert p.2)).map checkRawNLD).getD false

private lemma pt_verifyNLD_fn : PolyTime encodePair encBool verifyNLD_fn := by
  have hP := polyTimeGen_comp pt_splitEncodePair
    (pt_pair (polyTimeGen_comp (polyTimeGen_fst id id) pt_parseRawNLD)
             (polyTimeGen_comp (polyTimeGen_snd id id) pt_parseCert))
  have hOpt := polyTimeGen_comp (polyTimeGen_comp hP (pt_optPair encRawNLD (encList encZ)))
    (pt_optMap pt_checkRawNLD)
  exact pt_congr
    (polyTimeGen_comp
      (pt_pair hOpt (polyTimeGen_const encodePair encBool false)) (pt_optGetD encBool))
    (fun _ => rfl)

private lemma encInt_length (z : ℤ) : (encInt z).length = 2 * z.natAbs.bits.length + 4 := by
  unfold encInt
  simp only [List.length_append, List.length_cons, List.length_nil]
  have h : (z.natAbs.bits.flatMap fun b => [false, b]).length = 2 * z.natAbs.bits.length := by
    induction z.natAbs.bits with
    | nil => simp
    | cons _ _ ih => simp [ih]; omega
  omega

private lemma encNat_length (n : ℕ) : (encNat n).length = 2 * n.bits.length + 2 := by
  unfold encNat
  simp only [List.length_append, List.length_cons, List.length_nil]
  have h : (n.bits.flatMap fun b => [false, b]).length = 2 * n.bits.length := by
    induction n.bits with
    | nil => simp
    | cons _ _ ih => simp [ih]; omega
  omega

private lemma inNP_nld : InNP NiceLatticeDomination := by
  let bound : Polynomial ℕ := C 2 * X ^ 3 + C 6 * X ^ 2 + C 8 * X + C 8
  refine ⟨bound, verifyNLD_fn, pt_verifyNLD_fn, fun x => ?_⟩
  constructor
  · rintro ⟨I, rfl, hdom⟩
    obtain ⟨c, hdom_c, hbd_c⟩ := exists_short_witness I hdom
    let cs : List ℤ := (List.finRange I.gens.length).map c
    let w : List Bool := cs.flatMap encInt
    refine ⟨w, ?_, ?_⟩
    · -- Cubic length bound on `w`
      set L := (encodeNiceLattice I).length
      have hL_gens_len : ∀ l : List (Fin I.n × Fin I.n × ℤ),
          l.length ≤
            (l.flatMap fun g => encNat g.1.val ++ encNat g.2.1.val ++ encInt g.2.2).length ∧
          ∀ g ∈ l, 2 * g.2.2.natAbs.bits.length + 4 ≤
            (l.flatMap fun g => encNat g.1.val ++ encNat g.2.1.val ++ encInt g.2.2).length := by
        intro l; induction l with
        | nil => simp
        | cons g gs ih =>
          simp only [List.flatMap_cons, List.length_append, encNat_length, encInt_length,
            List.length_cons, List.mem_cons]
          refine ⟨by omega, ?_⟩
          rintro g' (rfl | hg')
          · omega
          · have := ih.2 g' hg'; omega
      have hL_ts_len : ∀ l : List (Fin I.n),
          l.length ≤ (l.flatMap fun i => encInt (I.target i)).length ∧
          ∀ i ∈ l, 2 * (I.target i).natAbs.bits.length + 4 ≤
            (l.flatMap fun i => encInt (I.target i)).length := by
        intro l; induction l with
        | nil => simp
        | cons i is ih =>
          simp only [List.flatMap_cons, List.length_append, encInt_length, List.length_cons,
            List.mem_cons]
          refine ⟨by omega, ?_⟩
          rintro i' (rfl | hi')
          · omega
          · have := ih.2 i' hi'; omega
      have hL_eq : L = (encNat I.n).length + 2 +
          (I.gens.flatMap fun g => encNat g.1.val ++ encNat g.2.1.val ++ encInt g.2.2).length + 2 +
          ((List.finRange I.n).flatMap fun i => encInt (I.target i)).length + 2 := by
        simp only [L, encodeNiceLattice, List.length_append, List.length_cons, List.length_nil]
      have hG_le : I.gens.length ≤ L := by
        have := (hL_gens_len I.gens).1; omega
      have hN_le : I.n ≤ L := by
        have := (hL_ts_len (List.finRange I.n)).1; rw [List.length_finRange] at this; omega
      have hmw_le : maxWeight I ≤ 2 ^ L := by
        unfold maxWeight
        suffices ∀ l : List (Fin I.n × Fin I.n × ℤ),
            (∀ g ∈ l, g.2.2.natAbs.bits.length ≤ L) →
            1 + l.foldr (fun g acc => max g.2.2.natAbs acc) 0 ≤ 2 ^ L by
          apply this I.gens
          intro g hg
          have := (hL_gens_len I.gens).2 g hg; omega
        intro l; induction l with
        | nil => intro _; simp; exact Nat.one_le_two_pow
        | cons g gs ih =>
          intro h
          simp only [List.foldr_cons]
          have hg := h g List.mem_cons_self
          have hgs := ih (fun g' hg' => h g' (List.mem_cons_of_mem g hg'))
          have hg_lt : g.2.2.natAbs < 2 ^ L :=
            (lt_two_pow_bits_length g.2.2.natAbs).trans_le (Nat.pow_le_pow_right (by omega) hg)
          omega
      have ht_sum_le : (∑ j : Fin I.n, (I.target j).natAbs) ≤ L * 2 ^ L := by
        have ht_each : ∀ j : Fin I.n, (I.target j).natAbs ≤ 2 ^ L := fun j => by
          have hj := (hL_ts_len (List.finRange I.n)).2 j (List.mem_finRange j)
          exact le_of_lt ((lt_two_pow_bits_length (I.target j).natAbs).trans_le
            (Nat.pow_le_pow_right (by omega) (by omega)))
        calc (∑ j : Fin I.n, (I.target j).natAbs)
            ≤ ∑ _j : Fin I.n, 2 ^ L := Finset.sum_le_sum fun j _ => ht_each j
          _ = I.n * 2 ^ L := by simp
          _ ≤ L * 2 ^ L := Nat.mul_le_mul_right _ hN_le
      have hck_bits : ∀ k : Fin I.gens.length, (c k).natAbs.bits.length ≤ L * L + 3 * L + 2 := by
        intro k
        apply bits_length_le_of_lt_two_pow
        have hltL : L < 2 ^ L := Nat.lt_two_pow_self
        have ht1 : I.n * (∑ j : Fin I.n, (I.target j).natAbs) < 2 ^ (L * L + 3 * L + 1) := by
          calc I.n * (∑ j : Fin I.n, (I.target j).natAbs)
              ≤ L * (L * 2 ^ L) := Nat.mul_le_mul hN_le ht_sum_le
            _ < 2 ^ L * (2 ^ L * 2 ^ L) := by
                have h1 : L * 2 ^ L < 2 ^ L * 2 ^ L :=
                  Nat.mul_lt_mul_of_pos_right hltL (by positivity)
                calc L * (L * 2 ^ L)
                    ≤ L * (2 ^ L * 2 ^ L) := Nat.mul_le_mul_left _ (le_of_lt h1)
                  _ < 2 ^ L * (2 ^ L * 2 ^ L) :=
                      Nat.mul_lt_mul_of_pos_right hltL (by positivity)
            _ = 2 ^ (3 * L) := by rw [← pow_add, ← pow_add]; congr 1; ring
            _ ≤ 2 ^ (L * L + 3 * L + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have ht2 : 2 * I.gens.length * (maxWeight I) ^ (I.n + 1) < 2 ^ (L * L + 3 * L + 1) := by
          have hpow : (maxWeight I) ^ (I.n + 1) ≤ 2 ^ (L * (I.n + 1)) := by
            calc (maxWeight I) ^ (I.n + 1)
                ≤ (2 ^ L) ^ (I.n + 1) := Nat.pow_le_pow_left hmw_le _
              _ = 2 ^ (L * (I.n + 1)) := by rw [← pow_mul]
          calc 2 * I.gens.length * (maxWeight I) ^ (I.n + 1)
              ≤ 2 * L * 2 ^ (L * (I.n + 1)) :=
                Nat.mul_le_mul (by omega) hpow
            _ < 2 * 2 ^ L * 2 ^ (L * (I.n + 1)) :=
                Nat.mul_lt_mul_of_pos_right
                  (Nat.mul_lt_mul_of_pos_left hltL (by omega)) (by positivity)
            _ = 2 ^ (L + 1 + L * (I.n + 1)) := by
                rw [show 2 * 2 ^ L = 2 ^ (L + 1) by rw [pow_succ]; ring, ← pow_add]
            _ ≤ 2 ^ (L * L + 3 * L + 1) :=
                Nat.pow_le_pow_right (by omega) (by nlinarith)
        have hbd := hbd_c k
        rw [pow_succ]; omega
      have hw_le : w.length ≤ cs.length * (2 * L * L + 6 * L + 8) := by
        have hgen : ∀ l : List (Fin I.gens.length),
            ((l.map c).flatMap encInt).length ≤ l.length * (2 * L * L + 6 * L + 8) := by
          intro l; induction l with
          | nil => simp
          | cons k ks ih =>
            rw [List.map_cons, List.flatMap_cons, List.length_append, encInt_length,
              List.length_cons, Nat.add_mul, one_mul]
            have := hck_bits k; nlinarith
        simpa [w, cs] using hgen (List.finRange I.gens.length)
      have hcs_len : cs.length ≤ L := by simpa [cs] using hG_le
      have hmul := Nat.mul_le_mul_right (2 * L * L + 6 * L + 8) hcs_len
      simp only [bound, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      nlinarith
    · -- `verifyNLD_fn (encodeNiceLattice I, w) = true`
      unfold verifyNLD_fn
      rw [parseRawNLD_encodeNiceLattice I, (parseCert_eq_some_iff w cs).mpr rfl]
      simp only [optPair, Option.bind_some, Option.map_some, Option.getD_some, checkRawNLD,
        List.length_map, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by simp [cs], ?_⟩
      rw [zipIdx_eq_finRange_map]
      simp only [List.mem_map, List.mem_finRange, true_and, List.get_eq_getElem,
        List.getElem_map, List.getElem_finRange]
      rintro ⟨t, i_val⟩ ⟨i, hti⟩
      simp only [Prod.mk.injEq] at hti
      rcases hti with ⟨rfl, rfl⟩
      let i' : Fin I.n := ⟨i.val, by simpa using i.isLt⟩
      have hzip : (I.gens.map fun g => (g.1.val, g.2.1.val, g.2.2)).zip cs =
          (List.finRange I.gens.length).map fun k =>
            let g := I.gens.get k
            ((g.1.val, g.2.1.val, g.2.2), c k) := by
        apply List.ext_getElem
        · simp [cs]
        · intro k hk1 hk2
          simp [cs]
      rw [hzip, List.map_map, list_sum_map_finRange_int]
      have hsum_eq : (∑ k : Fin I.gens.length,
          ((fun p : RawGen × ℤ =>
            if i'.val = p.1.1 then p.2 * p.1.2.2
            else if i'.val = p.1.2.1 then -(p.2 * p.1.2.2)
            else 0) ∘
            fun k => let g := I.gens.get k; ((g.1.val, g.2.1.val, g.2.2), c k)) k) =
          (∑ k : Fin I.gens.length, c k • I.genVecs k) i' := by
        rw [Finset.sum_apply]
        apply Finset.sum_congr rfl
        intro k _
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, NiceLatticeInstance.genVecs,
          niceVec, List.get_eq_getElem]
        by_cases h1 : i' = I.gens[k.val].1
        · rw [if_pos h1, if_pos (congrArg Fin.val h1)]
        · have h1' : i'.val ≠ I.gens[k.val].1.val := fun hv => h1 (Fin.ext hv)
          by_cases h2 : i' = I.gens[k.val].2.1
          · rw [if_neg h1, if_neg h1', if_pos h2, if_pos (congrArg Fin.val h2)]; ring
          · have h2' : i'.val ≠ I.gens[k.val].2.1.val := fun hv => h2 (Fin.ext hv)
            rw [if_neg h1, if_neg h1', if_neg h2, if_neg h2', mul_zero]
      change I.target i' ≤ _
      rw [hsum_eq]
      exact hdom_c i'
  · rintro ⟨w, _, hv⟩
    unfold verifyNLD_fn at hv
    cases hp : parseRawNLD x with
    | none => simp [hp, optPair] at hv
    | some r =>
      cases hc : parseCert w with
      | none => simp [hp, hc, optPair] at hv
      | some cs =>
        simp only [hp, hc, optPair, Option.bind_some, Option.map_some, Option.getD_some] at hv
        rcases r with ⟨⟨n, gens⟩, ts⟩
        have ⟨hval, hx⟩ := (parseRawNLD_eq_some_iff x ((n, gens), ts)).mp hp
        simp only [rawNLDValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          Bool.not_eq_true', decide_eq_false_iff_not] at hval
        rcases hval with ⟨hts_len, hgens_val⟩
        let gensFin : List (Fin n × Fin n × ℤ) :=
          gens.attach.map fun ⟨g, hg⟩ =>
            let h := hgens_val g hg
            (⟨g.1, h.1.1.1⟩, ⟨g.2.1, h.1.1.2⟩, g.2.2)
        have hgensFin_valid : ∀ g ∈ gensFin, g.1 ≠ g.2.1 ∧ g.2.2 ≠ 0 := by
          intro g hg
          simp only [gensFin, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hg
          rcases hg with ⟨g0, hg0, rfl⟩
          have h := hgens_val g0 hg0
          exact ⟨fun heq => h.1.2 (congrArg Fin.val heq), h.2⟩
        let targetFn : Fin n → ℤ := fun i => ts[i.val]'(by omega)
        let I : NiceLatticeInstance := ⟨n, gensFin, hgensFin_valid, targetFn⟩
        have hgens_map : (I.gens.map fun g => (g.1.val, g.2.1.val, g.2.2)) = gens := by
          apply List.ext_getElem
          · simp [I, gensFin]
          · intro k hk1 hk2
            simp [I, gensFin]
        have hts_map : (List.finRange I.n).map I.target = ts := by
          apply List.ext_getElem
          · simp [I, hts_len]
          · intro k hk1 hk2
            simp [I, targetFn]
        have hI_enc : encodeNiceLattice I = x := by
          rw [← encodeRawNLD_eq I, hgens_map, hts_map, hx]
        simp only [checkRawNLD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
        rcases hv with ⟨hcs_len, hall_dom⟩
        have hlen_I : I.gens.length = cs.length := by
          have : I.gens.length = gens.length := by
            simpa using congrArg List.length hgens_map
          omega
        let cFn : Fin I.gens.length → ℤ := fun k => cs[k.val]'(by omega)
        refine ⟨I, hI_enc, ∑ k : Fin I.gens.length, cFn k • I.genVecs k, ?_, ?_⟩
        · exact Submodule.sum_mem _ fun k _ =>
            Submodule.smul_mem _ (cFn k) (Submodule.subset_span ⟨k, rfl⟩)
        · intro i
          have hi_lt : i.val < ts.length := by
            have : i.val < n := i.isLt
            omega
          have hmem : (ts[i.val]'hi_lt, i.val) ∈ ts.zipIdx 0 := by
            rw [zipIdx_eq_finRange_map, List.mem_map]
            exact ⟨⟨i.val, hi_lt⟩, List.mem_finRange _, by simp⟩
          have hdom_i := hall_dom _ hmem
          have hzip : gens.zip cs = (List.finRange I.gens.length).map fun k =>
              let g := I.gens.get k
              ((g.1.val, g.2.1.val, g.2.2), cFn k) := by
            apply List.ext_getElem
            · simp [← hgens_map, ← hlen_I]
            · intro k hk1 hk2
              simp only [List.length_map, List.length_finRange] at hk2
              simp only [List.getElem_zip, List.getElem_map, List.getElem_finRange,
                List.get_eq_getElem, cFn, Prod.mk.injEq]
              refine ⟨?_, rfl⟩
              have hk : (I.gens.map fun g => (g.1.val, g.2.1.val, g.2.2))[k]'(by simp; exact hk2) =
                  gens[k]'(by rw [← hgens_map]; simp; exact hk2) := by
                simp [hgens_map]
              simpa using hk.symm
          rw [hzip, List.map_map, list_sum_map_finRange_int] at hdom_i
          have hsum_eq : (∑ k : Fin I.gens.length,
              ((fun p : RawGen × ℤ =>
                if (ts[i.val]'hi_lt, i.val).2 = p.1.1 then p.2 * p.1.2.2
                else if (ts[i.val]'hi_lt, i.val).2 = p.1.2.1 then -(p.2 * p.1.2.2)
                else 0) ∘
                fun k => let g := I.gens.get k; ((g.1.val, g.2.1.val, g.2.2), cFn k)) k) =
              (∑ k : Fin I.gens.length, cFn k • I.genVecs k) i := by
            rw [Finset.sum_apply]
            apply Finset.sum_congr rfl
            intro k _
            simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul,
              NiceLatticeInstance.genVecs, niceVec, List.get_eq_getElem]
            by_cases h1 : i = I.gens[k.val].1
            · rw [if_pos h1, if_pos (congrArg Fin.val h1)]
            · have h1' : i.val ≠ I.gens[k.val].1.val := fun hv => h1 (Fin.ext hv)
              by_cases h2 : i = I.gens[k.val].2.1
              · rw [if_neg h1, if_neg h1', if_pos h2, if_pos (congrArg Fin.val h2)]; ring
              · have h2' : i.val ≠ I.gens[k.val].2.1.val := fun hv => h2 (Fin.ext hv)
                rw [if_neg h1, if_neg h1', if_neg h2, if_neg h2', mul_zero]
          rw [hsum_eq] at hdom_i
          exact hdom_i

end PartsEFG

end MO56281Proof

theorem OMA.solution : type_of% @OMA.S_mo_56281.main :=
  ⟨MO56281Proof.inNP_nld, MO56281Proof.uss_reducible_to_nld,
   MO56281Proof.threeSAT_reducible_to_nld, MO56281Proof.inP_nld_imp_inP_threeSAT⟩
