import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1
import Mathlib

-- Step Erdos78.erdos_78.variants.li_strongly_explicit.R1.H1.R1.H2: hypothesis H2 of reduction Erdos78.erdos_78.variants.li_strongly_explicit.R1.H1.R1
-- Credit: @tanaeem-moosa
-- H2 := ∀ f : ℕ × ℕ × ℕ → Bool, IsPolyTime f →     IsPolyTime (fun p : ℕ × ℕ × ℕ => f (2 ^ Nat.size p.1, p.2))

/-!
# Proof of `Erdos78.erdos_78.variants.li_strongly_explicit.R1.H1.R1.H2`
-/

namespace Erdos78LiStronglyExplicitH1H2Proof

open Computability Turing Turing.TM2 StateTransition ComplexityTheory BitstringEncoding

/- ### Section 1: Encoding of `2 ^ Nat.size n` and Length of `encodeNat n` -/

private def pow2PosNum : ℕ → PosNum
  | 0 => .one
  | w + 1 => .bit0 (pow2PosNum w)

private lemma cast_pow2PosNum (w : ℕ) : ((pow2PosNum w : PosNum) : ℕ) = 2 ^ w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp [pow2PosNum, PosNum.cast_bit0, ih, pow_succ]
    omega

private lemma encodePosNum_pow2PosNum (w : ℕ) :
    Computability.encodePosNum (pow2PosNum w) = List.replicate w false ++ [true] := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp [pow2PosNum, Computability.encodePosNum, ih, List.replicate_succ]

private lemma encodeNat_two_pow (w : ℕ) :
    Computability.encodeNat (2 ^ w) = List.replicate w false ++ [true] := by
  have hnum : ((2 ^ w : ℕ) : Num) = Num.pos (pow2PosNum w) := by
    have hnat : (((Num.pos (pow2PosNum w) : Num) : ℕ)) = 2 ^ w := by
      simpa using cast_pow2PosNum w
    rw [← hnat, Num.of_to_nat]
  unfold Computability.encodeNat
  rw [hnum, Computability.encodeNum, encodePosNum_pow2PosNum]

private lemma posNum_one_le (m : PosNum) : 1 ≤ (m : ℕ) := by
  induction m with
  | one => exact le_rfl
  | bit0 k ih => simp [PosNum.cast_bit0]; omega
  | bit1 k ih => simp [PosNum.cast_bit1]

private lemma length_encodePosNum (p : PosNum) :
    (Computability.encodePosNum p).length = Nat.size (p : ℕ) := by
  induction p with
  | one =>
    simp [Computability.encodePosNum]
  | bit0 k ih =>
    have hk := posNum_one_le k
    have hbit : Nat.bit false (k : ℕ) = (k : ℕ) + (k : ℕ) := by simp [Nat.bit]; omega
    have hne : Nat.bit false (k : ℕ) ≠ 0 := by omega
    rw [Computability.encodePosNum, List.length_cons, ih, PosNum.cast_bit0, ← hbit,
      Nat.size_bit hne]
  | bit1 k ih =>
    have hbit : Nat.bit true (k : ℕ) = (k : ℕ) + (k : ℕ) + 1 := by simp [Nat.bit]; omega
    have hne : Nat.bit true (k : ℕ) ≠ 0 := by omega
    rw [Computability.encodePosNum, List.length_cons, ih, PosNum.cast_bit1, ← hbit,
      Nat.size_bit hne]

private lemma length_encodeNat (n : ℕ) :
    (Computability.encodeNat n).length = Nat.size n := by
  have hn : ((n : Num) : ℕ) = n := Num.to_of_nat n
  unfold Computability.encodeNat
  cases hn' : (n : Num) with
  | zero =>
    have h0 : n = 0 := by rw [← hn, hn']; rfl
    subst h0; rfl
  | pos p =>
    have hp : n = (p : ℕ) := by rw [← hn, hn']; rfl
    rw [Computability.encodeNum, hp, length_encodePosNum]

/- ### Section 2: Two-Stack Wrapper `FinTM2` -/

private inductive q51 : Type
  | inp
  | bak
  deriving DecidableEq

private def q45 : q51 ≃ Fin 2 where
  toFun
    | .inp => 0
    | .bak => 1
  invFun
    | ⟨0, _⟩ => .inp
    | ⟨1, _⟩ => .bak
  left_inv k := by cases k <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype q51 := Fintype.ofEquiv (Fin 2) q45.symm

private inductive q47 : Type
  | readN
  | readRest
  | feedM
  deriving DecidableEq

private def q44 : q47 ≃ Fin 3 where
  toFun
    | .readN => 0
    | .readRest => 1
    | .feedM => 2
  invFun
    | ⟨0, _⟩ => .readN
    | ⟨1, _⟩ => .readRest
    | ⟨2, _⟩ => .feedM
  left_inv l := by cases l <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype q47 := Fintype.ofEquiv (Fin 3) q44.symm

section Wrapper

variable {f : ℕ × ℕ × ℕ → Bool}
variable (M : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding (α := ℕ × ℕ × ℕ)).encode
  (BitstringEncoding.toEncoding (α := Bool)).encode f)

private abbrev WK : Type := Sum q51 M.tm.K

private abbrev WΓ : WK M → Type
  | Sum.inl _ => Bool
  | Sum.inr k => M.tm.Γ k

private abbrev WΛ : Type := Sum q47 M.tm.Λ
private abbrev Wσ : Type := Option Bool × M.tm.σ

private def q17 :
    TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → TM2.Stmt (WΓ M) (WΛ M) (Wσ M)
  | .push k g q => .push (Sum.inr k) (fun v => g v.2) (q17 q)
  | .peek k g q => .peek (Sum.inr k) (fun v o => (v.1, g v.2 o)) (q17 q)
  | .pop k g q => .pop (Sum.inr k) (fun v o => (v.1, g v.2 o)) (q17 q)
  | .load g q => .load (fun v => (v.1, g v.2)) (q17 q)
  | .branch g q₁ q₂ => .branch (fun v => g v.2) (q17 q₁) (q17 q₂)
  | .goto g => .goto (fun v => Sum.inr (g v.2))
  | .halt => .halt

private def q12 : q47 → TM2.Stmt (WΓ M) (WΛ M) (Wσ M)
  | .readN =>
      .pop (Sum.inl .inp) (fun v o => (o, v.2)) <|
      .branch (fun v => decide (v.1 = some true))
        (.pop (Sum.inl .inp) (fun v o => (o, v.2)) <|
         .push (Sum.inl .bak) (fun _ => true) <|
         .push (Sum.inl .bak) (fun _ => false) <|
         .goto (fun _ => Sum.inl .readN))
        (.push (Sum.inl .bak) (fun _ => true) <|
         .push (Sum.inl .bak) (fun _ => true) <|
         .push (Sum.inl .bak) (fun _ => false) <|
         .goto (fun _ => Sum.inl .readRest))
  | .readRest =>
      .pop (Sum.inl .inp) (fun v o => (o, v.2)) <|
      .branch (fun v => v.1.isSome)
        (.push (Sum.inl .bak) (fun v => v.1.getD false) <|
         .goto (fun _ => Sum.inl .readRest))
        (.goto (fun _ => Sum.inl .feedM))
  | .feedM =>
      .pop (Sum.inl .bak) (fun v o => (o, v.2)) <|
      .branch (fun v => v.1.isSome)
        (.push (Sum.inr M.tm.k₀) (fun v => M.inputAlphabet.symm (v.1.getD false)) <|
         .goto (fun _ => Sum.inl .feedM))
        (.load (fun v => (none, v.2)) <|
         .goto (fun _ => Sum.inr M.tm.main))

private def q7 : WΛ M → TM2.Stmt (WΓ M) (WΛ M) (Wσ M)
  | Sum.inl l => q12 M l
  | Sum.inr l => q17 M (M.tm.m l)

private abbrev q6 : FinTM2 where
  K := WK M
  kDecidableEq := inferInstance
  kFin := @instFintypeSum q51 M.tm.K _ M.tm.kFin
  k₀ := Sum.inl .inp
  k₁ := Sum.inr M.tm.k₁
  Γ := WΓ M
  Λ := WΛ M
  main := Sum.inl .readN
  ΛFin := @instFintypeSum q47 M.tm.Λ _ M.tm.ΛFin
  σ := Wσ M
  initialState := (none, M.tm.initialState)
  σFin := @instFintypeProd (Option Bool) M.tm.σ _ M.tm.σFin
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := q7 M

/- ### Section 3: Helper Stack Builder and Step/Simulation Lemmas -/

private lemma q37 {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ}
    (hl : c₁.l = c₂.l) (hvar : c₁.var = c₂.var) (hstk : c₁.stk = c₂.stk) : c₁ = c₂ := by
  cases c₁; cases c₂; cases hl; cases hvar; cases hstk; rfl

private def q0 (inp bak : List Bool) (rhs : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    ∀ k : WK M, List (WΓ M k)
  | Sum.inl .inp => inp
  | Sum.inl .bak => bak
  | Sum.inr k => rhs k

private def q2 : ∀ k : M.tm.K, List (M.tm.Γ k) := fun _ => []

private def q10 (s : List (M.tm.Γ M.tm.k₀)) : ∀ k : M.tm.K, List (M.tm.Γ k) :=
  fun k => @dite (List (M.tm.Γ k)) (k = M.tm.k₀) (M.tm.kDecidableEq k M.tm.k₀)
    (fun h => by rw [h]; exact s) (fun _ => [])

private lemma q11 (inp' inp bak : List Bool) (rhs : ∀ k, List (M.tm.Γ k)) :
    Function.update (q0 M inp bak rhs) (Sum.inl .inp) inp' =
      q0 M inp' bak rhs := by
  funext k; cases k with
  | inl pk => cases pk <;> simp [Function.update, q0]
  | inr rk => simp [Function.update, q0]

private lemma q4 (bak' inp bak : List Bool) (rhs : ∀ k, List (M.tm.Γ k)) :
    Function.update (q0 M inp bak rhs) (Sum.inl .bak) bak' =
      q0 M inp bak' rhs := by
  funext k; cases k with
  | inl pk => cases pk <;> simp [Function.update, q0]
  | inr rk => simp [Function.update, q0]

private lemma q18 (k₀ : M.tm.K) (v : List (M.tm.Γ k₀))
    (inp bak : List Bool) (rhs : ∀ k, List (M.tm.Γ k)) :
    Function.update (q0 M inp bak rhs) (Sum.inr k₀) v =
      q0 M inp bak (Function.update rhs k₀ v) := by
  funext k; cases k with
  | inl pk => cases pk <;> simp [Function.update, q0]
  | inr rk =>
    by_cases h : rk = k₀
    · subst h; simp [Function.update, q0]
    · simp [Function.update, q0, h]

private def q5 {α : Type*} (step : α → Option α) {a b : α} (h : step a = some b) :
    EvalsToInTime step a (some b) 1 where
  steps := 1
  evals_in_steps := by simpa [Function.iterate_one, flip] using h
  steps_le_m := le_refl 1

private def q3 {α : Type*} {step : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h₁ : EvalsToInTime step a (some b) m₁) (h₂ : EvalsToInTime step b c m₂) :
    EvalsToInTime step a c (m₂ + m₁) :=
  EvalsToInTime.trans step m₁ m₂ a b c h₁ h₂

private def q13 {α : Type*} {step : α → Option α} {a : α} {b : Option α} {m₁ m₂ : ℕ}
    (h : EvalsToInTime step a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime step a b m₂ where
  steps := h.steps
  evals_in_steps := h.evals_in_steps
  steps_le_m := h.steps_le_m.trans hle

private def q23 (c : M.tm.Cfg) : (q6 M).Cfg where
  l := c.l.map Sum.inr
  var := (none, c.var)
  stk := q0 M [] [] c.stk

private lemma q30 (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ)
    (v : M.tm.σ) (S : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    TM2.stepAux (q17 M q) (none, v) (q0 M [] [] S) =
      q23 M (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k g q ih =>
    dsimp only [q17, TM2.stepAux, q0]
    rw [q18]
    exact ih v (Function.update S k (g v :: S k))
  | peek k g q ih =>
    dsimp only [q17, TM2.stepAux, q0]
    exact ih (g v (S k).head?) S
  | pop k g q ih =>
    dsimp only [q17, TM2.stepAux, q0]
    rw [q18]
    exact ih (g v (S k).head?) (Function.update S k (S k).tail)
  | load g q ih =>
    dsimp only [q17, TM2.stepAux]
    exact ih (g v) S
  | branch g q₁ q₂ ih₁ ih₂ =>
    dsimp only [q17, TM2.stepAux]
    cases g v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto g => rfl
  | halt => rfl

private lemma q42 (c : M.tm.Cfg) :
    (q6 M).step (q23 M c) = (M.tm.step c).map (q23 M) := by
  rcases c with ⟨l, var, stk⟩
  cases l with
  | none => rfl
  | some l =>
    exact congrArg some (q30 M (M.tm.m l) var stk)

private lemma q28 (n : ℕ) (c : M.tm.Cfg) :
    (flip Option.bind (q6 M).step)^[n] (some (q23 M c)) =
      ((flip Option.bind M.tm.step)^[n] (some c)).map (q23 M) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [flip, Option.bind_some, q42]
    cases h : M.tm.step c with
    | none =>
      simp only [Option.map_none]
      clear ih h c
      induction n with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        simp only [flip, Option.bind_none]
        exact ihk
    | some c' =>
      simp only [Option.map_some]
      exact ih c'

private lemma q31 (s : List (M.tm.Γ M.tm.k₀)) :
    q23 M (initList M.tm s) =
      ⟨some (Sum.inr M.tm.main), (none, M.tm.initialState),
        q0 M [] [] (q10 M s)⟩ := by
  rfl

private lemma q32 (s : List (M.tm.Γ M.tm.k₁)) :
    q23 M (haltList M.tm s) = haltList (q6 M) s := by
  apply q37
  · rfl
  · rfl
  · funext k
    cases k with
    | inl pk => cases pk <;> simp [q23, haltList, q0]
    | inr rk =>
      simp only [q23, haltList, q0]
      by_cases hrk : rk = M.tm.k₁
      · subst hrk; simp
      · simp [hrk]

private def q43 {s : List (M.tm.Γ M.tm.k₀)} {out : List (M.tm.Γ M.tm.k₁)} {m : ℕ}
    (h : TM2OutputsInTime M.tm s (some out) m) :
    EvalsToInTime (q6 M).step
      ⟨some (Sum.inr M.tm.main), (none, M.tm.initialState),
        q0 M [] [] (q10 M s)⟩
      (some (haltList (q6 M) out)) m where
  steps := h.steps
  evals_in_steps := by
    rw [← q31]
    have hstep := q28 M h.steps (initList M.tm s)
    change (flip Option.bind (q6 M).step)^[h.steps] (some (q23 M (initList M.tm s))) = _
    rw [hstep]
    have hev := h.evals_in_steps
    change (flip Option.bind M.tm.step)^[h.steps] (some (initList M.tm s)) =
      some (haltList M.tm out) at hev
    rw [hev, Option.map_some, q32]
  steps_le_m := h.steps_le_m

/- ### Section 4: Phase-by-Phase Execution Lemmas -/

private def q48 (a rest bak : List Bool) (p : Option Bool) :
    EvalsToInTime (q6 M).step
      ⟨some (Sum.inl .readN), (p, M.tm.initialState),
        q0 M (delimit a ++ rest) bak (q2 M)⟩
      (some ⟨some (Sum.inl .readRest), (some false, M.tm.initialState),
        q0 M rest ((delimit (List.replicate a.length false ++ [true])).reverse ++ bak) (q2 M)⟩)
      (a.length + 1) := by
  induction a generalizing bak p with
  | nil =>
    refine q5 (q6 M).step ?_
    simp [FinTM2.step, q7, q12, delimit, TM2.step, TM2.stepAux, q0, q11, q4]; rfl
  | cons b a ih =>
    have h1 : (q6 M).step
        ⟨some (Sum.inl .readN), (p, M.tm.initialState),
          q0 M (delimit (b :: a) ++ rest) bak (q2 M)⟩ =
        some ⟨some (Sum.inl .readN), (some b, M.tm.initialState),
          q0 M (delimit a ++ rest) (false :: true :: bak) (q2 M)⟩ := by
      simp [FinTM2.step, q7, q12, delimit, TM2.step, TM2.stepAux, q0, q11, q4]; rfl
    have h2 := ih (false :: true :: bak) (some b)
    have hcat : (delimit (List.replicate a.length false ++ [true])).reverse ++ (false :: true :: bak) =
        (delimit (List.replicate (b :: a).length false ++ [true])).reverse ++ bak := by
      simp [delimit, List.replicate_succ, List.append_assoc]
    rw [hcat] at h2
    exact q13 (q3 (q5 _ h1) h2) (by simp)

private def q49 (rest bak : List Bool) (p : Option Bool) :
    EvalsToInTime (q6 M).step
      ⟨some (Sum.inl .readRest), (p, M.tm.initialState),
        q0 M rest bak (q2 M)⟩
      (some ⟨some (Sum.inl .feedM), (none, M.tm.initialState),
        q0 M [] (rest.reverse ++ bak) (q2 M)⟩)
      (rest.length + 1) := by
  induction rest generalizing bak p with
  | nil =>
    refine q5 (q6 M).step ?_
    simp [FinTM2.step, q7, q12, TM2.step, TM2.stepAux, q0, q11]; rfl
  | cons b s ih =>
    have h1 : (q6 M).step
        ⟨some (Sum.inl .readRest), (p, M.tm.initialState),
          q0 M (b :: s) bak (q2 M)⟩ =
        some ⟨some (Sum.inl .readRest), (some b, M.tm.initialState),
          q0 M s (b :: bak) (q2 M)⟩ := by
      simp [FinTM2.step, q7, q12, TM2.step, TM2.stepAux, q0, q11, q4]; rfl
    have h2 := ih (b :: bak) (some b)
    have hcat : s.reverse ++ (b :: bak) = (b :: s).reverse ++ bak := by simp [List.append_assoc]
    rw [hcat] at h2
    exact q13 (q3 (q5 _ h1) h2) (by simp)

private lemma q29 (a : M.tm.Γ M.tm.k₀) (acc : List (M.tm.Γ M.tm.k₀)) :
    Function.update (q10 M acc) M.tm.k₀ (a :: acc) = q10 M (a :: acc) := by
  funext k
  by_cases h : k = M.tm.k₀
  · subst h; simp [Function.update, q10]
  · simp [Function.update, q10, h]

private def q41 (bak : List Bool) (acc : List (M.tm.Γ M.tm.k₀)) (p : Option Bool) :
    EvalsToInTime (q6 M).step
      ⟨some (Sum.inl .feedM), (p, M.tm.initialState),
        q0 M [] bak (q10 M acc)⟩
      (some ⟨some (Sum.inr M.tm.main), (none, M.tm.initialState),
        q0 M [] [] (q10 M (List.map M.inputAlphabet.symm bak.reverse ++ acc))⟩)
      (bak.length + 1) := by
  induction bak generalizing acc p with
  | nil =>
    refine q5 (q6 M).step ?_
    simp [FinTM2.step, q7, q12, TM2.step, TM2.stepAux, q0, q4]; rfl
  | cons b s ih =>
    have h1 : (q6 M).step
        ⟨some (Sum.inl .feedM), (p, M.tm.initialState),
          q0 M [] (b :: s) (q10 M acc)⟩ =
        some ⟨some (Sum.inl .feedM), (some b, M.tm.initialState),
          q0 M [] s (q10 M (M.inputAlphabet.symm b :: acc))⟩ := by
      simp only [FinTM2.step, q7, q12, TM2.step, TM2.stepAux, q0, q4,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some]
      rw [q18]
      have hmk : q10 M acc M.tm.k₀ = acc := by simp [q10]
      rw [hmk, q29]; rfl
    have h2 := ih (M.inputAlphabet.symm b :: acc) (some b)
    have hcat : List.map M.inputAlphabet.symm s.reverse ++ (M.inputAlphabet.symm b :: acc) =
        List.map M.inputAlphabet.symm (b :: s).reverse ++ acc := by
      simp [List.append_assoc]
    rw [hcat] at h2
    exact q13 (q3 (q5 _ h1) h2) (by simp)

private lemma q22 : q2 M = q10 M [] := by
  funext k
  by_cases h : k = M.tm.k₀
  · subst h; simp [q2, q10]
  · simp [q2, q10, h]

private lemma q36 (L : List Bool) :
    initList (q6 M) L =
      ⟨some (Sum.inl .readN), (none, M.tm.initialState),
        q0 M L [] (q2 M)⟩ := by
  apply q37
  · rfl
  · rfl
  · funext k
    cases k with
    | inl pk => cases pk <;> simp [initList, q0]
    | inr rk => simp [initList, q0, q2]

private noncomputable def q38 :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := ℕ × ℕ × ℕ)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode
      (fun p : ℕ × ℕ × ℕ => f (2 ^ Nat.size p.1, p.2)) where
  tm := q6 M
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := M.outputAlphabet
  time := Polynomial.C 3 * Polynomial.X + Polynomial.C 5 + M.time.comp (Polynomial.X + Polynomial.C 2)
  outputsFun x := by
    rcases x with ⟨n, u, v⟩
    let en : List Bool := Computability.encodeNat n
    let rest : List Bool := delimit (Computability.encodeNat u) ++ Computability.encodeNat v
    let L : List Bool := delimit en ++ rest
    let en' : List Bool := List.replicate en.length false ++ [true]
    let L' : List Bool := delimit en' ++ rest
    have hL_eq : (BitstringEncoding.toEncoding (α := ℕ × ℕ × ℕ)).encode (n, u, v) = L := rfl
    have hpow_en : Computability.encodeNat (2 ^ Nat.size n) = en' := by
      rw [encodeNat_two_pow, ← length_encodeNat n]
    have hL'_eq : (BitstringEncoding.toEncoding (α := ℕ × ℕ × ℕ)).encode (2 ^ Nat.size n, u, v) = L' := by
      change delimit (Computability.encodeNat (2 ^ Nat.size n)) ++
        (delimit (Computability.encodeNat u) ++ Computability.encodeNat v) = L'
      rw [hpow_en]
    have hL_len : L.length = 2 * en.length + 1 + rest.length := by
      simp [L, length_delimit]
    have hL'_len : L'.length = L.length + 2 := by
      simp [L', en', length_delimit, hL_len]; omega
    have h1 := q48 M en rest [] none
    rw [List.append_nil] at h1
    have h2 := q49 M rest (delimit en').reverse (some false)
    have hbak_eq : rest.reverse ++ (delimit en').reverse = L'.reverse := by
      simp [L', List.reverse_append]
    rw [hbak_eq] at h2
    have h3 := q41 M L'.reverse [] none
    rw [← q22] at h3
    rw [List.reverse_reverse, List.append_nil] at h3
    have hpre := q3 (q3 h1 h2) h3
    have hM := M.outputsFun (2 ^ Nat.size n, u, v)
    rw [hL'_eq] at hM
    have hsim := q43 M hM
    have hfull := q3 hpre hsim
    have hbound : M.time.eval L'.length + (L'.reverse.length + 1 + (rest.length + 1 + (en.length + 1))) ≤
        (Polynomial.C 3 * Polynomial.X + Polynomial.C 5 + M.time.comp (Polynomial.X + Polynomial.C 2)).eval
          L.length := by
      have heval :
          (Polynomial.C 3 * Polynomial.X + Polynomial.C 5 + M.time.comp (Polynomial.X + Polynomial.C 2)).eval
            L.length =
          3 * L.length + 5 + M.time.eval (L.length + 2) := by
        simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_X,
          Polynomial.eval_C]
      rw [heval, ← hL'_len]
      simp only [List.length_reverse]
      omega
    change TM2OutputsInTime (q6 M) (List.map id L)
      (some (List.map M.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := Bool)).encode (f (2 ^ Nat.size n, u, v)))))
      ((Polynomial.C 3 * Polynomial.X + Polynomial.C 5 + M.time.comp (Polynomial.X + Polynomial.C 2)).eval
        L.length)
    rw [List.map_id]
    unfold TM2OutputsInTime
    rw [q36]
    exact q13 hfull hbound

end Wrapper

private theorem q54 :
    OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1.H2 := by
  intro f hf
  rcases hf with ⟨M⟩
  exact ⟨q38 M⟩

end Erdos78LiStronglyExplicitH1H2Proof

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1.H2 :=
  Erdos78LiStronglyExplicitH1H2Proof.q54
