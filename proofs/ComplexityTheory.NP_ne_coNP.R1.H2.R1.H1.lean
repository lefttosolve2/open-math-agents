import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1
import Mathlib

/-!
# Baseline Polynomial-Time Proof System for Every Inhabited `coNP` Language

Proves `ComplexityTheory.NP_ne_coNP.R1.H2.R1.H1`: every inhabited language `L ∈ coNP`
(witnessed by `L a = true`) admits a polynomial-time proof system `F₀ : List Bool → List Bool`
satisfying `IsPolyTime F₀` and `∀ x, L x = true ↔ ∃ v, F₀ v = x`.

## Construction
Since `L ∈ coNP`, its complement `Lᶜ` lies in `NP`, yielding a polynomial `p : Polynomial ℕ`
and a polynomial-time verifier `R : List Bool × List Bool → Bool` such that
`L x = true ↔ ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false`.

Given an input `v : List Bool`, `F₀ v` parses `undelimit v`:
- If `undelimit v = none`, it outputs the fallback witness `a`.
- If `undelimit v = some (x, pad)`, it runs a budgeted shortlex enumeration `checkLoop` over all
  bitstrings `w` of length at most `p.eval x.length`, performing at most `pad.length` calls to
  `R (x, w)`: if all such `w` are checked within budget and satisfy `R (x, w) = false`, it
  outputs `x`; otherwise it outputs `a`.

Soundness (`F₀ v = x → L x = true`) and completeness
(`L x = true → F₀ (delimit x ++ List.replicate (2 ^ (p.eval x.length + 1)) false) = x`) follow
by induction on the budget using the binary-counter characterization of shortlex increment.
Polynomial time (`IsPolyTime F₀`) is witnessed by an explicit `FinTM2` machine embedding the
verifier `M` for `R`, computing `p.eval x.length` in unary, and executing at most
`pad.length + 1` loop iterations each bounded by a polynomial in `(bitEncode v).length`.
-/

namespace OMA.CoNPBaselineProofSystem

open ComplexityTheory BitstringEncoding Turing

/- ### Section 1: Shortlex enumeration and budgeted coNP checker -/

private def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: t => (if b then 1 else 0) + 2 * bitsToNat t

private lemma bitsToNat_lt_two_pow (w : List Bool) : bitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsToNat]
  | cons b t ih =>
    simp only [bitsToNat, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

private lemma bitsToNat_injective_of_length_eq {w₁ w₂ : List Bool}
    (hlen : w₁.length = w₂.length) (hval : bitsToNat w₁ = bitsToNat w₂) : w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b₁ t₁ ih =>
    cases w₂ with
    | nil => simp at hlen
    | cons b₂ t₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [bitsToNat] at hval
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂ <;> simp at hval <;> try rfl
        · omega
        · omega
      subst hb
      have ht : bitsToNat t₁ = bitsToNat t₂ := by
        cases b₁ <;> simp at hval <;> omega
      rw [ih hlen ht]

private def incWord : List Bool → List Bool × Bool
  | [] => ([false], true)
  | false :: t => (true :: t, false)
  | true :: t =>
    let r := incWord t
    (false :: r.1, r.2)

private lemma incWord_false_spec {w w' : List Bool} (h : incWord w = (w', false)) :
    w'.length = w.length ∧ bitsToNat w' = bitsToNat w + 1 := by
  induction w generalizing w' with
  | nil => simp [incWord] at h
  | cons b t ih =>
    cases b with
    | false =>
      simp only [incWord, Prod.mk.injEq, and_true] at h
      subst h
      simp [bitsToNat]
      omega
    | true =>
      simp only [incWord] at h
      cases hr : incWord t with
      | mk r₁ r₂ =>
        rw [hr] at h
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hl, hv⟩ := ih hr
        simp [List.length_cons, bitsToNat, hl, hv]
        omega

private lemma bitsToNat_replicate_false (k : ℕ) :
    bitsToNat (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, bitsToNat, ih]

private lemma incWord_true_spec {w w' : List Bool} (h : incWord w = (w', true)) :
    w' = List.replicate (w.length + 1) false ∧ bitsToNat w + 1 = 2 ^ w.length := by
  induction w generalizing w' with
  | nil =>
    simp only [incWord, Prod.mk.injEq, and_true] at h
    subst h
    simp [bitsToNat]
  | cons b t ih =>
    cases b with
    | false => simp [incWord] at h
    | true =>
      simp only [incWord] at h
      cases hr : incWord t with
      | mk r₁ r₂ =>
        rw [hr] at h
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hw', hv⟩ := ih hr
        refine ⟨?_, ?_⟩
        · simp [hw', List.replicate_succ]
        · simp only [bitsToNat, ↓reduceIte, List.length_cons, pow_succ]
          omega

private def checkLoop (R : List Bool × List Bool → Bool) (x : List Bool) :
    ℕ → ℕ → List Bool → Bool
  | 0, _, _ => false
  | budget + 1, rem, w =>
    if R (x, w) then false
    else
      match incWord w with
      | (w', false) => checkLoop R x budget rem w'
      | (w', true) =>
        match rem with
        | 0 => true
        | rem' + 1 => checkLoop R x budget rem' w'

private lemma checkLoop_sound {R : List Bool × List Bool → Bool} {x : List Bool}
    {budget rem : ℕ} {w : List Bool}
    (h : checkLoop R x budget rem w = true) :
    ∀ u : List Bool,
      ((u.length = w.length ∧ bitsToNat w ≤ bitsToNat u) ∨
        (w.length < u.length ∧ u.length ≤ w.length + rem)) →
      R (x, u) = false := by
  induction budget generalizing rem w with
  | zero => simp [checkLoop] at h
  | succ b ih =>
    simp only [checkLoop] at h
    cases hR : R (x, w) with
    | true => simp [hR] at h
    | false =>
      simp only [hR, Bool.false_eq_true, ↓reduceIte] at h
      cases hinc : incWord w with
      | mk w' carry =>
        rw [hinc] at h
        cases carry with
        | false =>
          obtain ⟨hlen, hval⟩ := incWord_false_spec hinc
          intro u hu
          rcases hu with ⟨hul, huv⟩ | ⟨hgt, hle⟩
          · rcases Nat.eq_or_lt_of_le huv with heq | hlt
            · have huw : u = w := bitsToNat_injective_of_length_eq hul heq.symm
              rwa [huw]
            · exact ih h u (Or.inl ⟨hul.trans hlen.symm, by omega⟩)
          · exact ih h u (Or.inr ⟨by omega, by omega⟩)
        | true =>
          obtain ⟨hw', hmax⟩ := incWord_true_spec hinc
          intro u hu
          rcases hu with ⟨hul, huv⟩ | ⟨hgt, hle⟩
          · have hlt := bitsToNat_lt_two_pow u
            rw [hul] at hlt
            have heq : bitsToNat u = bitsToNat w := by omega
            have huw : u = w := bitsToNat_injective_of_length_eq hul heq
            rwa [huw]
          · cases rem with
            | zero => omega
            | succ rem' =>
              have hw'len : w'.length = w.length + 1 := by rw [hw', List.length_replicate]
              have hw'val : bitsToNat w' = 0 := by rw [hw', bitsToNat_replicate_false]
              rcases Nat.eq_or_lt_of_le (show w.length + 1 ≤ u.length by omega) with heq | hlt
              · exact ih h u (Or.inl ⟨heq.symm.trans hw'len.symm, by omega⟩)
              · exact ih h u (Or.inr ⟨by omega, by omega⟩)

private def stepsLeft (rem : ℕ) (w : List Bool) : ℕ :=
  (2 ^ (w.length + rem + 1) - 1) - ((2 ^ w.length - 1) + bitsToNat w)

private lemma two_pow_pos (k : ℕ) : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)

private lemma stepsLeft_pos (rem : ℕ) (w : List Bool) : 1 ≤ stepsLeft rem w := by
  unfold stepsLeft
  have hlt := bitsToNat_lt_two_pow w
  have h1 : 2 ^ w.length ≤ 2 ^ (w.length + rem) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ (w.length + rem + 1) = 2 * 2 ^ (w.length + rem) := by
    rw [pow_succ, Nat.mul_comm]
  have hp := two_pow_pos w.length
  omega

private lemma checkLoop_complete {R : List Bool × List Bool → Bool} {x : List Bool}
    {budget rem : ℕ} {w : List Bool}
    (hall : ∀ u : List Bool, u.length ≤ w.length + rem → R (x, u) = false)
    (hbud : stepsLeft rem w ≤ budget) :
    checkLoop R x budget rem w = true := by
  induction budget generalizing rem w with
  | zero =>
    have := stepsLeft_pos rem w
    omega
  | succ b ih =>
    simp only [checkLoop]
    have hRw : R (x, w) = false := hall w (by omega)
    simp only [hRw, Bool.false_eq_true, ↓reduceIte]
    cases hinc : incWord w with
    | mk w' carry =>
      cases carry with
      | false =>
        obtain ⟨hlen, hval⟩ := incWord_false_spec hinc
        refine ih (fun u hu => hall u (by omega)) ?_
        have hlt := bitsToNat_lt_two_pow w
        have hp := two_pow_pos w.length
        have h1 : 2 ^ w.length ≤ 2 ^ (w.length + rem) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ (w.length + rem + 1) = 2 * 2 ^ (w.length + rem) := by
          rw [pow_succ, Nat.mul_comm]
        unfold stepsLeft at hbud ⊢
        rw [hlen, hval]
        omega
      | true =>
        obtain ⟨hw', hmax⟩ := incWord_true_spec hinc
        cases rem with
        | zero => rfl
        | succ rem' =>
          have hw'len : w'.length = w.length + 1 := by rw [hw', List.length_replicate]
          have hw'val : bitsToNat w' = 0 := by rw [hw', bitsToNat_replicate_false]
          refine ih (fun u hu => hall u (by omega)) ?_
          have hp := two_pow_pos w.length
          have hp1 : 2 ^ (w.length + 1) = 2 * 2 ^ w.length := by rw [pow_succ, Nat.mul_comm]
          have h1 : 2 ^ (w.length + 1) ≤ 2 ^ (w.length + (rem' + 1)) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : 2 ^ (w.length + (rem' + 1) + 1) = 2 * 2 ^ (w.length + (rem' + 1)) := by
            rw [pow_succ, Nat.mul_comm]
          unfold stepsLeft at hbud ⊢
          rw [hw'len, hw'val]
          have heq : w.length + 1 + rem' + 1 = w.length + (rem' + 1) + 1 := by omega
          rw [heq]
          omega

private def baselineSys (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) (a : List Bool)
    (v : List Bool) : List Bool :=
  match undelimit v with
  | none => a
  | some (x, pad) =>
    if checkLoop R x pad.length (p.eval x.length) [] then x else a

private lemma baselineSys_spec {L : DecisionProblem} {a : List Bool} (ha : L a = true)
    {p : Polynomial ℕ} {R : List Bool × List Bool → Bool}
    (hspec : ∀ x, L x = true ↔ ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false)
    (x : List Bool) :
    L x = true ↔ ∃ v, baselineSys p R a v = x := by
  constructor
  · intro hx
    refine ⟨delimit x ++ List.replicate (2 ^ (p.eval x.length + 1)) false, ?_⟩
    simp only [baselineSys, undelimit_delimit, List.length_replicate]
    have hc : checkLoop R x (2 ^ (p.eval x.length + 1)) (p.eval x.length) [] = true := by
      refine checkLoop_complete (fun u hu => (hspec x).mp hx u (by simpa using hu)) ?_
      unfold stepsLeft
      simp [bitsToNat]
    simp [hc]
  · rintro ⟨v, rfl⟩
    unfold baselineSys
    cases h : undelimit v with
    | none => exact ha
    | some pair =>
      rcases pair with ⟨x₀, pad⟩
      dsimp only
      split_ifs with hc
      · refine (hspec x₀).mpr fun w hw => checkLoop_sound hc w ?_
        cases w with
        | nil => exact Or.inl ⟨rfl, le_rfl⟩
        | cons _ _ => exact Or.inr ⟨by simp, by simpa using hw⟩
      · exact ha

/- ### Section 2: General `FinTM2` run-composition helpers -/

private lemma rIn_single {α : Type} {f : α → Option α} {a b : α} (h : f a = some b) :
    ∃ n ≤ 1, (flip bind f)^[n] (some a) = some b :=
  ⟨1, le_rfl, h⟩

private lemma rIn_zero {α : Type} {f : α → Option α} {a : α} :
    ∃ n ≤ 0, (flip bind f)^[n] (some a) = some a :=
  ⟨0, le_rfl, rfl⟩

private lemma rIn_trans {α : Type} {f : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h₁ : ∃ n ≤ m₁, (flip bind f)^[n] (some a) = some b)
    (h₂ : ∃ n ≤ m₂, (flip bind f)^[n] (some b) = c) :
    ∃ n ≤ m₁ + m₂, (flip bind f)^[n] (some a) = c := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

private lemma rIn_mono {α : Type} {f : α → Option α} {a : α} {b : Option α} {m m' : ℕ}
    (h : ∃ n ≤ m, (flip bind f)^[n] (some a) = b) (hm : m ≤ m') :
    ∃ n ≤ m', (flip bind f)^[n] (some a) = b := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

private lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hr
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private lemma iterate_flip_bind_none {α : Type} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih

private lemma undelimit_length_le {v x pad : List Bool} (h : undelimit v = some (x, pad)) :
    2 * x.length + 1 + pad.length = v.length := by
  have aux : ∀ m : ℕ, ∀ v x pad : List Bool, v.length = m → undelimit v = some (x, pad) →
      2 * x.length + 1 + pad.length = v.length := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro v x pad hm h
      cases v with
      | nil => simp [undelimit] at h
      | cons b₁ t₁ =>
        cases b₁ with
        | false =>
          simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp; omega
        | true =>
          cases t₁ with
          | nil => simp [undelimit] at h
          | cons b₂ t₂ =>
            simp only [undelimit, Option.map_eq_some_iff] at h
            rcases h with ⟨⟨x', pad'⟩, h', heq⟩
            simp only [Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            have := ih t₂.length (by simp at hm; omega) t₂ x' pad' rfl h'
            simp only [List.length_cons]
            omega
  exact aux v.length v x pad rfl h

private lemma delimit_bitEncode_cons (b : Bool) (t : List Bool) :
    delimit (bitEncode (b :: t)) =
      true :: true :: true :: b :: true :: false :: delimit (bitEncode t) := rfl

private lemma bitEncode_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma bitEncode_pair_len (x w : List Bool) :
    (bitEncode (x, w)).length = 6 * x.length + 3 * w.length + 1 := by
  have h1 : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  rw [h1, List.length_append, length_delimit,
    OMA.R_ComplexityTheory_NP_ne_coNP_R1.word_encoding_length,
    OMA.R_ComplexityTheory_NP_ne_coNP_R1.word_encoding_length]
  omega

/- ### Section 3: Explicit `FinTM2` machine for `baselineSys` -/

private inductive Phase (d maxC : ℕ) (ΛR : Type) where
  | parse0
  | parse1
  | readPad
  | revX
  | polyInit (i : Fin (d + 1))
  | polyPowStep (i k : Fin (d + 1))
  | polyPowCopy1 (i k : Fin (d + 1))
  | polyPowCopy2 (i k : Fin (d + 1))
  | polyPowFin1 (i k : Fin (d + 1))
  | polyPowFin2 (i k : Fin (d + 1))
  | polyPowFin3 (i k : Fin (d + 1))
  | polyCoeffStep (i : Fin (d + 1)) (c : Fin (maxC + 1))
  | polyCoeffRest (i : Fin (d + 1)) (c : Fin (maxC + 1))
  | polyClearPow (i : Fin (d + 1))
  | polyClearN
  | loopHead
  | encX1
  | encX2
  | encW1
  | encW2
  | loadR
  | subR (l : ΛR)
  | readR
  | incW
  | unwindW
  | emitA (s : Fin 10)
  | emitXClrPad
  | emitXClrScr
  | emitXEnc
  | emitXRev
  deriving DecidableEq

private abbrev PhaseCode (d maxC : ℕ) (ΛR : Type) : Type :=
  Fin 18 ⊕ Fin 10 ⊕ ΛR ⊕ (Fin 2 × Fin (d + 1)) ⊕
    (Fin 6 × Fin (d + 1) × Fin (d + 1)) ⊕ (Fin 2 × Fin (d + 1) × Fin (maxC + 1))

private def phaseToCode {d maxC : ℕ} {ΛR : Type} : Phase d maxC ΛR → PhaseCode d maxC ΛR
  | .parse0 => .inl 0
  | .parse1 => .inl 1
  | .readPad => .inl 2
  | .revX => .inl 3
  | .polyClearN => .inl 4
  | .loopHead => .inl 5
  | .encX1 => .inl 6
  | .encX2 => .inl 7
  | .encW1 => .inl 8
  | .encW2 => .inl 9
  | .loadR => .inl 10
  | .readR => .inl 11
  | .incW => .inl 12
  | .unwindW => .inl 13
  | .emitXClrPad => .inl 14
  | .emitXClrScr => .inl 15
  | .emitXEnc => .inl 16
  | .emitXRev => .inl 17
  | .emitA s => .inr (.inl s)
  | .subR l => .inr (.inr (.inl l))
  | .polyInit i => .inr (.inr (.inr (.inl (0, i))))
  | .polyClearPow i => .inr (.inr (.inr (.inl (1, i))))
  | .polyPowStep i k => .inr (.inr (.inr (.inr (.inl (0, i, k)))))
  | .polyPowCopy1 i k => .inr (.inr (.inr (.inr (.inl (1, i, k)))))
  | .polyPowCopy2 i k => .inr (.inr (.inr (.inr (.inl (2, i, k)))))
  | .polyPowFin1 i k => .inr (.inr (.inr (.inr (.inl (3, i, k)))))
  | .polyPowFin2 i k => .inr (.inr (.inr (.inr (.inl (4, i, k)))))
  | .polyPowFin3 i k => .inr (.inr (.inr (.inr (.inl (5, i, k)))))
  | .polyCoeffStep i c => .inr (.inr (.inr (.inr (.inr (0, i, c)))))
  | .polyCoeffRest i c => .inr (.inr (.inr (.inr (.inr (1, i, c)))))

private def codeToPhase {d maxC : ℕ} {ΛR : Type} : PhaseCode d maxC ΛR → Phase d maxC ΛR
  | .inl f =>
    match f.1 with
    | 0 => .parse0
    | 1 => .parse1
    | 2 => .readPad
    | 3 => .revX
    | 4 => .polyClearN
    | 5 => .loopHead
    | 6 => .encX1
    | 7 => .encX2
    | 8 => .encW1
    | 9 => .encW2
    | 10 => .loadR
    | 11 => .readR
    | 12 => .incW
    | 13 => .unwindW
    | 14 => .emitXClrPad
    | 15 => .emitXClrScr
    | 16 => .emitXEnc
    | _ => .emitXRev
  | .inr (.inl s) => .emitA s
  | .inr (.inr (.inl l)) => .subR l
  | .inr (.inr (.inr (.inl (b, i)))) =>
    if b.1 = 0 then .polyInit i else .polyClearPow i
  | .inr (.inr (.inr (.inr (.inl (b, i, k))))) =>
    match b.1 with
    | 0 => .polyPowStep i k
    | 1 => .polyPowCopy1 i k
    | 2 => .polyPowCopy2 i k
    | 3 => .polyPowFin1 i k
    | 4 => .polyPowFin2 i k
    | _ => .polyPowFin3 i k
  | .inr (.inr (.inr (.inr (.inr (b, i, c))))) =>
    if b.1 = 0 then .polyCoeffStep i c else .polyCoeffRest i c

private def phaseEquiv (d maxC : ℕ) (ΛR : Type) : Phase d maxC ΛR ≃ PhaseCode d maxC ΛR where
  toFun := phaseToCode
  invFun := codeToPhase
  left_inv := by
    intro x
    cases x <;> rfl
  right_inv := by
    intro y
    rcases y with f | s | l | ⟨b, i⟩ | ⟨b, i, k⟩ | ⟨b, i, c⟩
    · fin_cases f <;> rfl
    · rfl
    · rfl
    · fin_cases b <;> rfl
    · fin_cases b <;> rfl
    · fin_cases b <;> rfl

private abbrev kIO : Fin 10 := 0
private abbrev kX : Fin 10 := 1
private abbrev kPad : Fin 10 := 2
private abbrev kRem : Fin 10 := 3
private abbrev kW : Fin 10 := 4
private abbrev kScr1 : Fin 10 := 5
private abbrev kScr2 : Fin 10 := 6
private abbrev kEnc : Fin 10 := 7
private abbrev kPow : Fin 10 := 8
private abbrev kN : Fin 10 := 9

private abbrev empB : Fin 10 → List Bool := fun _ => []

private abbrev mkPolyB (x : List Bool) (pad : List Bool) (rem pow nL : ℕ) : Fin 10 → List Bool :=
  Function.update (Function.update (Function.update (Function.update (Function.update empB kX x)
    kPad pad) kRem (List.replicate rem false)) kPow (List.replicate pow false))
    kN (List.replicate nL false)

private abbrev mkLoopB (x : List Bool) (budget rem : ℕ) (w : List Bool) : Fin 10 → List Bool :=
  Function.update (Function.update (Function.update (Function.update empB kX x)
    kPad (List.replicate budget false)) kRem (List.replicate rem false)) kW w

private lemma rep_rev (k : ℕ) : (List.replicate k false).reverse = List.replicate k false :=
  List.reverse_replicate

private lemma rep_add (a b : ℕ) :
    List.replicate a false ++ List.replicate b false = List.replicate (a + b) false :=
  (List.replicate_add a b false).symm

private structure Ctx where
  p : Polynomial ℕ
  R : List Bool × List Bool → Bool
  a : List Bool
  M : TM2ComputableInPolyTime
    (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode
    (BitstringEncoding.toEncoding (α := Bool)).encode R

namespace Ctx

private abbrev eR (c : Ctx) : FinTM2 := c.M.tm
private abbrev d (c : Ctx) : ℕ := c.p.natDegree
private abbrev maxC (c : Ctx) : ℕ := (Finset.range (c.d + 1)).sup (fun i => c.p.coeff i)
private lemma hcoeff_le (c : Ctx) : ∀ i : Fin (c.d + 1), c.p.coeff i.1 ≤ c.maxC := fun i =>
  Finset.le_sup (f := fun j => c.p.coeff j) (Finset.mem_range.mpr i.2)
private abbrev K_N (c : Ctx) : Type := Fin 10 ⊕ c.eR.K
private abbrev G (c : Ctx) : c.K_N → Type :=
  fun k => Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool) c.eR.Γ
private abbrev Λ_N (c : Ctx) : Type := Phase c.d c.maxC c.eR.Λ
private abbrev σ_N (c : Ctx) : Type := Option Bool × c.eR.σ
private abbrev initR (c : Ctx) : c.eR.σ := c.eR.initialState
private abbrev empR (c : Ctx) : ∀ k : c.eR.K, List (c.eR.Γ k) := fun _ => []

private abbrev mkStk (c : Ctx) (B : Fin 10 → List Bool) (S : ∀ k : c.eR.K, List (c.eR.Γ k)) :
    ∀ k : c.K_N, List (c.G k) :=
  fun k => match k with
    | Sum.inl j => B j
    | Sum.inr kr => S kr

private def writeOut (c : Ctx) : List Bool → TM2.Stmt c.G c.Λ_N c.σ_N :=
  fun u => u.foldr (fun b st => TM2.Stmt.push (Sum.inl kIO) (fun _ => b) st) TM2.Stmt.halt

private noncomputable def liftStmt (c : Ctx) : TM2.Stmt c.eR.Γ c.eR.Λ c.eR.σ → TM2.Stmt c.G c.Λ_N c.σ_N :=
  @TM2.Stmt.rec c.eR.K c.eR.Γ c.eR.Λ c.eR.σ (fun _ => TM2.Stmt c.G c.Λ_N c.σ_N)
    (fun k f _ ih => TM2.Stmt.push (Sum.inr k) (fun v => f v.2) ih)
    (fun k f _ ih => TM2.Stmt.peek (Sum.inr k) (fun v o => (v.1, f v.2 o)) ih)
    (fun k f _ ih => TM2.Stmt.pop (Sum.inr k) (fun v o => (v.1, f v.2 o)) ih)
    (fun afn _ ih => TM2.Stmt.load (fun v => (v.1, afn v.2)) ih)
    (fun f _ _ ih₁ ih₂ => TM2.Stmt.branch (fun v => f v.2) ih₁ ih₂)
    (fun f => TM2.Stmt.goto (fun v => Phase.subR (f v.2)))
    (TM2.Stmt.goto (fun _ => Phase.readR))

private def stmtClear (c : Ctx) (j : Fin 10) (self next : c.Λ_N) : TM2.Stmt c.G c.Λ_N c.σ_N :=
  TM2.Stmt.pop (Sum.inl j) (fun v o => (o, v.2)) <|
    TM2.Stmt.branch (fun v => v.1.isSome)
      (TM2.Stmt.goto fun _ => self)
      (TM2.Stmt.goto fun _ => next)

private def stmtMove (c : Ctx) (src dst : Fin 10) (self next : c.Λ_N) : TM2.Stmt c.G c.Λ_N c.σ_N :=
  TM2.Stmt.pop (Sum.inl src) (fun v o => (o, v.2)) <|
    TM2.Stmt.branch (fun v => v.1.isSome)
      (TM2.Stmt.push (Sum.inl dst) (fun v => v.1.getD false) <|
        TM2.Stmt.goto fun _ => self)
      (TM2.Stmt.goto fun _ => next)

private def stmtCopy2 (c : Ctx) (src dst1 dst2 : Fin 10) (self next : c.Λ_N) :
    TM2.Stmt c.G c.Λ_N c.σ_N :=
  TM2.Stmt.pop (Sum.inl src) (fun v o => (o, v.2)) <|
    TM2.Stmt.branch (fun v => v.1.isSome)
      (TM2.Stmt.push (Sum.inl dst1) (fun v => v.1.getD false) <|
        TM2.Stmt.push (Sum.inl dst2) (fun v => v.1.getD false) <|
          TM2.Stmt.goto fun _ => self)
      (TM2.Stmt.goto fun _ => next)

private noncomputable def prog (c : Ctx) : c.Λ_N → TM2.Stmt c.G c.Λ_N c.σ_N
  | .parse0 =>
    TM2.Stmt.pop (Sum.inl kIO) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.pop (Sum.inl kIO) (fun v o => (o, v.2)) <|
          TM2.Stmt.pop (Sum.inl kIO) (fun v _ => v) <|
            TM2.Stmt.branch (fun v => v.1 == some true)
              (TM2.Stmt.load (fun v => (none, v.2)) <| TM2.Stmt.goto fun _ => .parse1)
              (TM2.Stmt.load (fun v => (none, v.2)) <| TM2.Stmt.goto fun _ => .readPad))
        (TM2.Stmt.goto fun _ => .emitA 0)
  | .parse1 =>
    TM2.Stmt.pop (Sum.inl kIO) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.pop (Sum.inl kIO) (fun v o => (o, v.2)) <|
          TM2.Stmt.pop (Sum.inl kIO) (fun v _ => v) <|
            TM2.Stmt.push (Sum.inl kScr1) (fun v => v.1.getD false) <|
              TM2.Stmt.push (Sum.inl kN) (fun _ => false) <|
                TM2.Stmt.load (fun v => (none, v.2)) <|
                  TM2.Stmt.goto fun _ => .parse0)
        (TM2.Stmt.goto fun _ => .emitA 0)
  | .readPad =>
    TM2.Stmt.pop (Sum.inl kIO) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.pop (Sum.inl kIO) (fun v _ => v) <|
          TM2.Stmt.pop (Sum.inl kIO) (fun v _ => (none, v.2)) <|
            TM2.Stmt.push (Sum.inl kPad) (fun _ => false) <|
              TM2.Stmt.goto fun _ => .readPad)
        (TM2.Stmt.goto fun _ => .revX)
  | .revX => c.stmtMove kScr1 kX .revX (.polyInit ⟨0, Nat.succ_pos c.d⟩)
  | .polyInit i =>
    TM2.Stmt.push (Sum.inl kPow) (fun _ => false) <|
      TM2.Stmt.goto fun _ => .polyPowStep i ⟨0, Nat.succ_pos c.d⟩
  | .polyPowStep i k =>
    if k.1 < i.1 then
      TM2.Stmt.pop (Sum.inl kN) (fun v o => (o, v.2)) <|
        TM2.Stmt.branch (fun v => v.1.isSome)
          (TM2.Stmt.push (Sum.inl kScr2) (fun _ => false) <|
            TM2.Stmt.load (fun v => (none, v.2)) <|
              TM2.Stmt.goto fun _ => .polyPowCopy1 i k)
          (TM2.Stmt.goto fun _ => .polyPowFin1 i k)
    else
      TM2.Stmt.goto fun _ => .polyCoeffStep i ⟨0, Nat.succ_pos c.maxC⟩
  | .polyPowCopy1 i k => c.stmtCopy2 kPow kScr1 kEnc (.polyPowCopy1 i k) (.polyPowCopy2 i k)
  | .polyPowCopy2 i k => c.stmtMove kEnc kPow (.polyPowCopy2 i k) (.polyPowStep i k)
  | .polyPowFin1 i k => c.stmtMove kScr2 kN (.polyPowFin1 i k) (.polyPowFin2 i k)
  | .polyPowFin2 i k => c.stmtClear kPow (.polyPowFin2 i k) (.polyPowFin3 i k)
  | .polyPowFin3 i k =>
    if h : k.1 + 1 < c.d + 1 then
      c.stmtMove kScr1 kPow (.polyPowFin3 i k) (.polyPowStep i ⟨k.1 + 1, h⟩)
    else
      TM2.Stmt.goto fun _ => .polyCoeffStep i ⟨0, Nat.succ_pos c.maxC⟩
  | .polyCoeffStep i ci =>
    if ci.1 < c.p.coeff i.1 then
      c.stmtCopy2 kPow kRem kEnc (.polyCoeffStep i ci) (.polyCoeffRest i ci)
    else
      TM2.Stmt.goto fun _ => .polyClearPow i
  | .polyCoeffRest i ci =>
    if h : ci.1 + 1 < c.maxC + 1 then
      c.stmtMove kEnc kPow (.polyCoeffRest i ci) (.polyCoeffStep i ⟨ci.1 + 1, h⟩)
    else
      TM2.Stmt.goto fun _ => .polyClearPow i
  | .polyClearPow i =>
    if h : i.1 + 1 < c.d + 1 then
      c.stmtClear kPow (.polyClearPow i) (.polyInit ⟨i.1 + 1, h⟩)
    else
      c.stmtClear kPow (.polyClearPow i) .polyClearN
  | .polyClearN => c.stmtClear kN .polyClearN .loopHead
  | .loopHead =>
    TM2.Stmt.pop (Sum.inl kPad) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.load (fun v => (none, v.2)) <| TM2.Stmt.goto fun _ => .encX1)
        (TM2.Stmt.goto fun _ => .emitA 0)
  | .encX1 =>
    TM2.Stmt.pop (Sum.inl kX) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.push (Sum.inl kScr2) (fun v => v.1.getD false) <|
          TM2.Stmt.push (Sum.inl kScr1) (fun _ => true) <|
            TM2.Stmt.push (Sum.inl kScr1) (fun _ => true) <|
              TM2.Stmt.push (Sum.inl kScr1) (fun _ => true) <|
                TM2.Stmt.push (Sum.inl kScr1) (fun v => v.1.getD false) <|
                  TM2.Stmt.push (Sum.inl kScr1) (fun _ => true) <|
                    TM2.Stmt.push (Sum.inl kScr1) (fun _ => false) <|
                      TM2.Stmt.load (fun v => (none, v.2)) <|
                        TM2.Stmt.goto fun _ => .encX1)
        (TM2.Stmt.push (Sum.inl kScr1) (fun _ => false) <|
          TM2.Stmt.goto fun _ => .encX2)
  | .encX2 => c.stmtMove kScr2 kX .encX2 .encW1
  | .encW1 =>
    TM2.Stmt.pop (Sum.inl kW) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.push (Sum.inl kScr2) (fun v => v.1.getD false) <|
          TM2.Stmt.push (Sum.inl kScr1) (fun _ => true) <|
            TM2.Stmt.push (Sum.inl kScr1) (fun v => v.1.getD false) <|
              TM2.Stmt.push (Sum.inl kScr1) (fun _ => false) <|
                TM2.Stmt.load (fun v => (none, v.2)) <|
                  TM2.Stmt.goto fun _ => .encW1)
        (TM2.Stmt.goto fun _ => .encW2)
  | .encW2 => c.stmtMove kScr2 kW .encW2 .loadR
  | .loadR =>
    TM2.Stmt.pop (Sum.inl kScr1) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.push (Sum.inr c.eR.k₀) (fun v => c.M.inputAlphabet.symm (v.1.getD false)) <|
          TM2.Stmt.load (fun v => (none, v.2)) <|
            TM2.Stmt.goto fun _ => .loadR)
        (TM2.Stmt.goto fun _ => .subR c.eR.main)
  | .subR l => c.liftStmt (c.eR.m l)
  | .readR =>
    TM2.Stmt.pop (Sum.inr c.eR.k₁) (fun v o => (o.map c.M.outputAlphabet, v.2)) <|
      TM2.Stmt.branch (fun v => v.1 == some true)
        (TM2.Stmt.load (fun _ => (none, c.initR)) <| TM2.Stmt.goto fun _ => .emitA 0)
        (TM2.Stmt.load (fun _ => (none, c.initR)) <| TM2.Stmt.goto fun _ => .incW)
  | .incW =>
    TM2.Stmt.pop (Sum.inl kW) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.branch (fun v => v.1 == some true)
          (TM2.Stmt.push (Sum.inl kScr1) (fun _ => false) <|
            TM2.Stmt.load (fun v => (none, v.2)) <|
              TM2.Stmt.goto fun _ => .incW)
          (TM2.Stmt.push (Sum.inl kW) (fun _ => true) <|
            TM2.Stmt.load (fun v => (none, v.2)) <|
              TM2.Stmt.goto fun _ => .unwindW))
        (TM2.Stmt.pop (Sum.inl kRem) (fun v o => (o, v.2)) <|
          TM2.Stmt.branch (fun v => v.1.isSome)
            (TM2.Stmt.push (Sum.inl kW) (fun _ => false) <|
              TM2.Stmt.load (fun v => (none, v.2)) <|
                TM2.Stmt.goto fun _ => .unwindW)
            (TM2.Stmt.goto fun _ => .emitXClrPad))
  | .unwindW => c.stmtMove kScr1 kW .unwindW .loopHead
  | .emitA s =>
    if h : s.1 + 1 < 10 then
      c.stmtClear s (.emitA s) (.emitA ⟨s.1 + 1, h⟩)
    else
      TM2.Stmt.pop (Sum.inl s) (fun v o => (o, v.2)) <|
        TM2.Stmt.branch (fun v => v.1.isSome)
          (TM2.Stmt.goto fun _ => .emitA s)
          (c.writeOut (bitEncode c.a).reverse)
  | .emitXClrPad => c.stmtClear kPad .emitXClrPad .emitXClrScr
  | .emitXClrScr => c.stmtClear kScr1 .emitXClrScr .emitXEnc
  | .emitXEnc =>
    TM2.Stmt.pop (Sum.inl kX) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.push (Sum.inl kScr1) (fun _ => true) <|
          TM2.Stmt.push (Sum.inl kScr1) (fun v => v.1.getD false) <|
            TM2.Stmt.push (Sum.inl kScr1) (fun _ => false) <|
              TM2.Stmt.load (fun v => (none, v.2)) <|
                TM2.Stmt.goto fun _ => .emitXEnc)
        (TM2.Stmt.goto fun _ => .emitXRev)
  | .emitXRev =>
    TM2.Stmt.pop (Sum.inl kScr1) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.push (Sum.inl kIO) (fun v => v.1.getD false) <|
          TM2.Stmt.load (fun v => (none, v.2)) <|
            TM2.Stmt.goto fun _ => .emitXRev)
        TM2.Stmt.halt

private noncomputable def N (c : Ctx) : FinTM2 :=
  letI : Fintype c.eR.K := c.eR.kFin
  letI : Fintype c.eR.Λ := c.eR.ΛFin
  letI : Fintype c.eR.σ := c.eR.σFin
  letI : Fintype c.Λ_N :=
    Fintype.ofEquiv (PhaseCode c.d c.maxC c.eR.Λ) (phaseEquiv c.d c.maxC c.eR.Λ).symm
  { K := c.K_N
    k₀ := Sum.inl kIO
    k₁ := Sum.inl kIO
    Γ := c.G
    Λ := c.Λ_N
    main := Phase.parse0
    σ := c.σ_N
    initialState := (none, c.initR)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := c.prog }

private abbrev liftCfg (c : Ctx) (B : Fin 10 → List Bool) (cfg : c.eR.Cfg) : c.N.Cfg :=
  ⟨match cfg.l with
   | none => some Phase.readR
   | some l => some (Phase.subR l),
   (none, cfg.var),
   c.mkStk B cfg.stk⟩

private abbrev polyStepBound (c : Ctx) (n : ℕ) : ℕ :=
  (c.d + 1) * (c.d * (4 * (n + 1) ^ c.d + 4 * n + 4) +
    c.maxC * (2 * (n + 1) ^ c.d + 2) + (n + 1) ^ c.d + 5) + (n + 1)

private abbrev loopIterBound (c : Ctx) (xlen M_len : ℕ) : ℕ :=
  8 * xlen + 7 * M_len + 16 + c.M.time.eval (6 * xlen + 3 * M_len + 1)

private lemma mkStk_inl (c : Ctx) (B : Fin 10 → List Bool) (S : ∀ k, List (c.eR.Γ k)) (j : Fin 10) :
    c.mkStk B S (Sum.inl j) = B j := rfl

private lemma mkStk_inr (c : Ctx) (B : Fin 10 → List Bool) (S : ∀ k, List (c.eR.Γ k)) (kr : c.eR.K) :
    c.mkStk B S (Sum.inr kr) = S kr := rfl

private lemma upd_inl (c : Ctx) (B : Fin 10 → List Bool) (S : ∀ k, List (c.eR.Γ k)) (j : Fin 10)
    (xs : List (c.G (Sum.inl j))) :
    Function.update (c.mkStk B S) (Sum.inl j) xs = c.mkStk (Function.update B j xs) S := by
  funext k
  rcases k with j' | kr
  · by_cases hj : j' = j
    · subst hj; simp [mkStk]
    · have hne : (Sum.inl j' : c.K_N) ≠ Sum.inl j := fun h => hj (Sum.inl.inj h)
      rw [Function.update_of_ne hne]; simp [mkStk, Function.update_of_ne hj]
  · simp [Function.update, mkStk]

private lemma upd_inr (c : Ctx) (B : Fin 10 → List Bool) (S : ∀ k, List (c.eR.Γ k)) (kr : c.eR.K)
    (xs : List (c.G (Sum.inr kr))) :
    Function.update (c.mkStk B S) (Sum.inr kr) xs = c.mkStk B (Function.update S kr xs) := by
  funext k
  rcases k with j | kr'
  · simp [Function.update, mkStk]
  · by_cases hk : kr' = kr
    · subst hk; simp [mkStk]
    · have hne : (Sum.inr kr' : c.K_N) ≠ Sum.inr kr := fun h => hk (Sum.inr.inj h)
      rw [Function.update_of_ne hne]; simp [mkStk, Function.update_of_ne hk]

private lemma mkCfg_eq (c : Ctx) {l : Option c.Λ_N} {v : c.σ_N} {B₁ B₂ : Fin 10 → List Bool}
    {S₁ S₂ : ∀ k, List (c.eR.Γ k)} (hB : B₁ = B₂) (hS : S₁ = S₂) :
    (some ⟨l, v, c.mkStk B₁ S₁⟩ : Option c.N.Cfg) = some ⟨l, v, c.mkStk B₂ S₂⟩ := by
  rw [hB, hS]

private lemma mkCfg_eq' (c : Ctx) {l : Option c.Λ_N} {v : c.σ_N} {B₁ B₂ : Fin 10 → List Bool}
    {S₁ S₂ : ∀ k, List (c.eR.Γ k)} (hB : B₁ = B₂) (hS : S₁ = S₂) :
    (⟨l, v, c.mkStk B₁ S₁⟩ : c.N.Cfg) = ⟨l, v, c.mkStk B₂ S₂⟩ := by
  rw [hB, hS]

private lemma stepAux_writeOut (c : Ctx) (u : List Bool) (B : Fin 10 → List Bool) :
    TM2.stepAux (c.writeOut u) (none, c.initR) (c.mkStk B c.empR) =
      ⟨none, (none, c.initR), c.mkStk (Function.update B kIO (u.reverse ++ B kIO)) c.empR⟩ := by
  induction u generalizing B with
  | nil =>
    simp only [writeOut, List.foldr_nil, TM2.stepAux, List.reverse_nil, List.nil_append,
      Function.update_eq_self]
  | cons b u ih =>
    change TM2.stepAux (TM2.Stmt.push (Sum.inl kIO) (fun _ => b) (c.writeOut u))
      (none, c.initR) (c.mkStk B c.empR) = _
    simp only [TM2.stepAux]
    rw [c.upd_inl, ih]
    simp [mkStk_inl, Function.update_self, Function.update_idem, List.reverse_cons, List.append_assoc]

private lemma initList_N (c : Ctx) (s : List Bool) :
    initList c.N s = ⟨some Phase.parse0, (none, c.initR), c.mkStk (Function.update empB kIO s) c.empR⟩ := by
  simp only [initList, N]
  congr 1
  funext k
  rcases k with j | kr
  · by_cases hj : j = kIO
    · subst hj; rfl
    · have hne : (Sum.inl j : c.K_N) ≠ Sum.inl kIO := fun h => hj (Sum.inl.inj h)
      simp [mkStk, hj, hne, empB]
  · simp [mkStk, empR]

private lemma haltList_N (c : Ctx) (s : List Bool) :
    haltList c.N s = ⟨none, (none, c.initR), c.mkStk (Function.update empB kIO s) c.empR⟩ := by
  simp only [haltList, N]
  congr 1
  funext k
  rcases k with j | kr
  · by_cases hj : j = kIO
    · subst hj; rfl
    · have hne : (Sum.inl j : c.K_N) ≠ Sum.inl kIO := fun h => hj (Sum.inl.inj h)
      simp [mkStk, hj, hne, empB]
  · simp [mkStk, empR]
-- Generic reusable Bool-stack loop lemmas

private lemma clear_run (c : Ctx) (j : Fin 10) (self next : c.Λ_N) (hprog : c.prog self = c.stmtClear j self next)
    (B : Fin 10 → List Bool) (o : Option Bool) :
    ∃ n ≤ (B j).length + 1,
      (flip bind c.N.step)^[n] (some ⟨some self, (o, c.initR), c.mkStk B c.empR⟩) =
        some ⟨some next, (none, c.initR), c.mkStk (Function.update B j []) c.empR⟩ := by
  generalize hl : B j = xs
  induction xs generalizing B o with
  | nil =>
    refine rIn_single ?_
    show some (TM2.stepAux (c.prog self) (o, c.initR) (c.mkStk B c.empR)) = _
    rw [hprog]
    simp [stmtClear, TM2.stepAux, mkStk_inl, mkStk_inr, hl, upd_inl]; rfl
  | cons b xs ih =>
    have h1 : c.N.step ⟨some self, (o, c.initR), c.mkStk B c.empR⟩ =
        some ⟨some self, (some b, c.initR), c.mkStk (Function.update B j xs) c.empR⟩ := by
      show some (TM2.stepAux (c.prog self) (o, c.initR) (c.mkStk B c.empR)) = _
      rw [hprog]
      simp [stmtClear, TM2.stepAux, mkStk_inl, mkStk_inr, hl, upd_inl]; rfl
    have h2 := ih (Function.update B j xs) (some b) (Function.update_self j xs B)
    rw [Function.update_idem] at h2
    refine rIn_mono (rIn_trans (rIn_single h1) h2) ?_
    simp only [List.length_cons]
    omega

private lemma move_run (c : Ctx) (src dst : Fin 10) (hne : src ≠ dst) (self next : c.Λ_N)
    (hprog : c.prog self = c.stmtMove src dst self next) (B : Fin 10 → List Bool) (o : Option Bool) :
    ∃ n ≤ (B src).length + 1,
      (flip bind c.N.step)^[n] (some ⟨some self, (o, c.initR), c.mkStk B c.empR⟩) =
        some ⟨some next, (none, c.initR),
          c.mkStk (Function.update (Function.update B src []) dst ((B src).reverse ++ B dst)) c.empR⟩ := by
  generalize hl : B src = xs
  induction xs generalizing B o with
  | nil =>
    refine rIn_single ?_
    show some (TM2.stepAux (c.prog self) (o, c.initR) (c.mkStk B c.empR)) = _
    rw [hprog]
    simp only [stmtMove, TM2.stepAux, mkStk_inl, mkStk_inr, hl, List.head?_nil, List.tail_nil, upd_inl,
      Option.isSome_none, Bool.cond_false, List.reverse_nil, List.nil_append]
    refine c.mkCfg_eq ?_ rfl
    exact (Function.update_eq_self_iff.mpr (by rw [Function.update_of_ne hne.symm])).symm
  | cons b xs ih =>
    let B' : Fin 10 → List Bool := Function.update (Function.update B src xs) dst (b :: B dst)
    have h1 : c.N.step ⟨some self, (o, c.initR), c.mkStk B c.empR⟩ =
        some ⟨some self, (some b, c.initR), c.mkStk B' c.empR⟩ := by
      show some (TM2.stepAux (c.prog self) (o, c.initR) (c.mkStk B c.empR)) = _
      rw [hprog]
      simp only [stmtMove, TM2.stepAux, mkStk_inl, mkStk_inr, hl, List.head?_cons, List.tail_cons, upd_inl,
        Option.isSome_some, Bool.cond_true, Option.getD_some, Function.update_of_ne hne.symm, B']; rfl
    have hB'src : B' src = xs := by simp [B', Function.update_of_ne hne]
    have hB'dst : B' dst = b :: B dst := by simp [B']
    have h2 := ih B' (some b) hB'src
    rw [hB'dst] at h2
    have hfin : Function.update (Function.update B' src []) dst (xs.reverse ++ b :: B dst) =
        Function.update (Function.update B src []) dst ((b :: xs).reverse ++ B dst) := by
      funext k
      by_cases hkd : k = dst
      · subst hkd; simp [List.reverse_cons, List.append_assoc]
      · by_cases hks : k = src
        · subst hks; simp [Function.update_of_ne hkd]
        · simp [B', Function.update_of_ne hkd, Function.update_of_ne hks]
    rw [hfin] at h2
    refine rIn_mono (rIn_trans (rIn_single h1) h2) (by simp only [List.length_cons]; omega)

private lemma copy2_run (c : Ctx) (src dst1 dst2 : Fin 10) (h12 : src ≠ dst1) (h13 : src ≠ dst2)
    (h23 : dst1 ≠ dst2) (self next : c.Λ_N)
    (hprog : c.prog self = c.stmtCopy2 src dst1 dst2 self next)
    (B : Fin 10 → List Bool) (o : Option Bool) :
    ∃ n ≤ (B src).length + 1,
      (flip bind c.N.step)^[n] (some ⟨some self, (o, c.initR), c.mkStk B c.empR⟩) =
        some ⟨some next, (none, c.initR),
          c.mkStk (Function.update (Function.update (Function.update B src [])
            dst1 ((B src).reverse ++ B dst1)) dst2 ((B src).reverse ++ B dst2)) c.empR⟩ := by
  generalize hl : B src = xs
  induction xs generalizing B o with
  | nil =>
    refine rIn_single ?_
    show some (TM2.stepAux (c.prog self) (o, c.initR) (c.mkStk B c.empR)) = _
    rw [hprog]
    simp only [stmtCopy2, TM2.stepAux, mkStk_inl, mkStk_inr, hl, List.head?_nil, List.tail_nil, upd_inl,
      Option.isSome_none, Bool.cond_false, List.reverse_nil, List.nil_append]
    refine c.mkCfg_eq ?_ rfl
    funext k
    by_cases hk2 : k = dst2
    · subst hk2; simp [Function.update_of_ne h23.symm, Function.update_of_ne h13.symm]
    · by_cases hk1 : k = dst1
      · subst hk1; simp [Function.update_of_ne hk2, Function.update_of_ne h12.symm]
      · simp [Function.update_of_ne hk2, Function.update_of_ne hk1]
  | cons b xs ih =>
    let B' : Fin 10 → List Bool :=
      Function.update (Function.update (Function.update B src xs) dst1 (b :: B dst1))
        dst2 (b :: B dst2)
    have h1 : c.N.step ⟨some self, (o, c.initR), c.mkStk B c.empR⟩ =
        some ⟨some self, (some b, c.initR), c.mkStk B' c.empR⟩ := by
      show some (TM2.stepAux (c.prog self) (o, c.initR) (c.mkStk B c.empR)) = _
      rw [hprog]
      simp only [stmtCopy2, TM2.stepAux, mkStk_inl, mkStk_inr, hl, List.head?_cons, List.tail_cons, upd_inl,
        Option.isSome_some, Bool.cond_true, Option.getD_some,
        Function.update_of_ne h12.symm, Function.update_of_ne h23.symm,
        Function.update_of_ne h13.symm, B']; rfl
    have hB'src : B' src = xs := by
      simp [B', Function.update_of_ne h13, Function.update_of_ne h12]
    have hB'1 : B' dst1 = b :: B dst1 := by simp [B', Function.update_of_ne h23]
    have hB'2 : B' dst2 = b :: B dst2 := by simp [B']
    have h2 := ih B' (some b) hB'src
    rw [hB'1, hB'2] at h2
    have hfin :
        Function.update (Function.update (Function.update B' src [])
          dst1 (xs.reverse ++ b :: B dst1)) dst2 (xs.reverse ++ b :: B dst2) =
        Function.update (Function.update (Function.update B src [])
          dst1 ((b :: xs).reverse ++ B dst1)) dst2 ((b :: xs).reverse ++ B dst2) := by
      funext k
      by_cases hk2 : k = dst2
      · subst hk2; simp [List.reverse_cons, List.append_assoc]
      · by_cases hk1 : k = dst1
        · subst hk1; simp [Function.update_of_ne hk2, List.reverse_cons, List.append_assoc]
        · by_cases hks : k = src
          · subst hks; simp [Function.update_of_ne hk2, Function.update_of_ne hk1]
          · simp [B', Function.update_of_ne hk2, Function.update_of_ne hk1,
              Function.update_of_ne hks]
    rw [hfin] at h2
    refine rIn_mono (rIn_trans (rIn_single h1) h2) (by simp only [List.length_cons]; omega)
-- Embedded verifier lift

private lemma stepAux_lift (c : Ctx) (B : Fin 10 → List Bool) (q : TM2.Stmt c.eR.Γ c.eR.Λ c.eR.σ)
    (v : c.eR.σ) (S : ∀ k, List (c.eR.Γ k)) :
    TM2.stepAux (c.liftStmt q) (none, v) (c.mkStk B S) = c.liftCfg B (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    change TM2.stepAux (TM2.Stmt.push (Sum.inr k) (fun w => f w.2) (c.liftStmt q))
      (none, v) (c.mkStk B S) = _
    simp only [TM2.stepAux, upd_inr, mkStk_inl, mkStk_inr]
    exact ih _ _
  | peek k f q ih =>
    change TM2.stepAux (TM2.Stmt.peek (Sum.inr k) (fun w o => (w.1, f w.2 o)) (c.liftStmt q))
      (none, v) (c.mkStk B S) = _
    simp only [TM2.stepAux, mkStk_inl, mkStk_inr]
    exact ih _ _
  | pop k f q ih =>
    change TM2.stepAux (TM2.Stmt.pop (Sum.inr k) (fun w o => (w.1, f w.2 o)) (c.liftStmt q))
      (none, v) (c.mkStk B S) = _
    simp only [TM2.stepAux, upd_inr, mkStk_inl, mkStk_inr]
    exact ih _ _
  | load afn q ih =>
    change TM2.stepAux (TM2.Stmt.load (fun w => (w.1, afn w.2)) (c.liftStmt q))
      (none, v) (c.mkStk B S) = _
    simp only [TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    change TM2.stepAux (TM2.Stmt.branch (fun w => f w.2) (c.liftStmt q₁) (c.liftStmt q₂))
      (none, v) (c.mkStk B S) = _
    simp only [TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt =>
    rfl

private lemma iterate_lift (c : Ctx) (B : Fin 10 → List Bool) (n : ℕ) (c₀ c₁ : c.eR.Cfg)
    (h : (flip bind c.eR.step)^[n] (some c₀) = some c₁) :
    (flip bind c.N.step)^[n] (some (c.liftCfg B c₀)) = some (c.liftCfg B c₁) := by
  induction n generalizing c₀ with
  | zero =>
    cases Option.some.inj h
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    rcases c₀ with ⟨_ | l, v, S⟩
    · change (flip bind c.eR.step)^[n] none = some c₁ at h
      rw [iterate_flip_bind_none] at h
      cases h
    · have hstep_sub : c.eR.step ⟨some l, v, S⟩ = some (TM2.stepAux (c.eR.m l) v S) := rfl
      have hstep_N : c.N.step (c.liftCfg B ⟨some l, v, S⟩) =
          some (c.liftCfg B (TM2.stepAux (c.eR.m l) v S)) :=
        congrArg some (c.stepAux_lift B (c.eR.m l) v S)
      change (flip bind c.eR.step)^[n] (c.eR.step ⟨some l, v, S⟩) = some c₁ at h
      rw [hstep_sub] at h
      change (flip bind c.N.step)^[n] (c.N.step (c.liftCfg B ⟨some l, v, S⟩)) = some (c.liftCfg B c₁)
      rw [hstep_N]
      exact ih _ h
-- EmitA run: from emitA s with any B and c.empR, clears s..9 and halts with bitEncode c.a

private lemma emitA_run_from (c : Ctx) (s : Fin 10) (B : Fin 10 → List Bool) (o : Option Bool)
    (hprev : ∀ j : Fin 10, j.1 < s.1 → B j = []) :
    ∃ n ≤ (∑ j ∈ Finset.univ.filter (fun j : Fin 10 => s.1 ≤ j.1), ((B j).length + 1)),
      (flip bind c.N.step)^[n] (some ⟨some (.emitA s), (o, c.initR), c.mkStk B c.empR⟩) =
        some (haltList c.N (bitEncode c.a)) := by
  have aux : ∀ k : ℕ, (hk : k < 10) → ∀ (B : Fin 10 → List Bool) (o : Option Bool),
      (∀ j : Fin 10, j.1 < 9 - k → B j = []) →
      ∃ n ≤ (∑ j ∈ Finset.univ.filter (fun j : Fin 10 => 9 - k ≤ j.1), ((B j).length + 1)),
        (flip bind c.N.step)^[n] (some ⟨some (.emitA ⟨9 - k, by omega⟩), (o, c.initR), c.mkStk B c.empR⟩) =
          some (haltList c.N (bitEncode c.a)) := by
    intro k
    induction k with
    | zero =>
      intro _ B o hprev
      have hlast : (⟨9, by omega⟩ : Fin 10).1 = 9 := rfl
      have hrun : ∀ (xs : List Bool) (B' : Fin 10 → List Bool) (o' : Option Bool),
          B' 9 = xs → (∀ j : Fin 10, j.1 < 9 → B' j = []) →
          ∃ n ≤ xs.length + 1,
            (flip bind c.N.step)^[n] (some ⟨some (.emitA 9), (o', c.initR), c.mkStk B' c.empR⟩) =
              some (haltList c.N (bitEncode c.a)) := by
        intro xs
        induction xs with
        | nil =>
          intro B' o' h9 hlt9
          refine rIn_single ?_
          have hB'emp : B' = empB := by
            funext j
            by_cases hj : j = 9
            · subst hj; exact h9
            · exact hlt9 j (by omega)
          rw [hB'emp, c.haltList_N]
          show some (TM2.stepAux (c.prog (.emitA 9)) (o', c.initR) (c.mkStk empB c.empR)) = _
          have hnot : ¬ ((9 : Fin 10).1 + 1 < 10) := by decide
          dsimp only [prog]
          rw [dif_neg hnot]
          simp only [TM2.stepAux, mkStk_inl, mkStk_inr, empB, List.head?_nil, List.tail_nil, upd_inl,
            Function.update_eq_self, Option.isSome_none, Bool.cond_false]
          rw [c.stepAux_writeOut]
          simp [empB, List.reverse_reverse]; rfl
        | cons b xs ih =>
          intro B' o' h9 hlt9
          have h1 : c.N.step ⟨some (.emitA 9), (o', c.initR), c.mkStk B' c.empR⟩ =
              some ⟨some (.emitA 9), (some b, c.initR), c.mkStk (Function.update B' 9 xs) c.empR⟩ := by
            show some (TM2.stepAux (c.prog (.emitA 9)) (o', c.initR) (c.mkStk B' c.empR)) = _
            have hnot : ¬ ((9 : Fin 10).1 + 1 < 10) := by decide
            dsimp only [prog]
            rw [dif_neg hnot]
            simp only [TM2.stepAux, mkStk_inl, mkStk_inr, h9, List.head?_cons, List.tail_cons, upd_inl,
              Option.isSome_some, Bool.cond_true]; rfl
          have h2 := ih (Function.update B' 9 xs) (some b) (Function.update_self 9 xs B')
            (fun j hj => by rw [Function.update_of_ne (by intro h; subst h; omega)]; exact hlt9 j hj)
          refine rIn_mono (rIn_trans (rIn_single h1) h2) (by simp only [List.length_cons]; omega)
      have hfilt : Finset.univ.filter (fun j : Fin 10 => 9 - 0 ≤ j.1) = {9} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor <;> intro hj
        · exact Fin.ext (by omega)
        · subst hj; decide
      rw [hfilt, Finset.sum_singleton]
      exact hrun (B 9) B o rfl hprev
    | succ k ih =>
      intro hk B o hprev
      let s' : Fin 10 := ⟨9 - (k + 1), by omega⟩
      have hs'_lt : s'.1 + 1 < 10 := by dsimp [s']; omega
      have hprog_s : c.prog (.emitA s') = c.stmtClear s' (.emitA s') (.emitA ⟨s'.1 + 1, hs'_lt⟩) := by
        dsimp only [prog]; rw [dif_pos hs'_lt]
      have h1 := c.clear_run s' (.emitA s') (.emitA ⟨s'.1 + 1, hs'_lt⟩) hprog_s B o
      have hidx : (⟨s'.1 + 1, hs'_lt⟩ : Fin 10) = ⟨9 - k, by omega⟩ := Fin.ext (by dsimp [s']; omega)
      rw [hidx] at h1
      have hprev' : ∀ j : Fin 10, j.1 < 9 - k → Function.update B s' [] j = [] := by
        intro j hj
        by_cases hje : j = s'
        · subst hje; simp
        · rw [Function.update_of_ne hje]
          exact hprev j (by have : j.1 ≠ s'.1 := fun h => hje (Fin.ext h); dsimp [s'] at *; omega)
      have h2 := ih (by omega) (Function.update B s' []) none hprev'
      have hcomb := rIn_trans h1 h2
      refine rIn_mono hcomb ?_
      have hdisj : s' ∉ Finset.univ.filter (fun j : Fin 10 => 9 - k ≤ j.1) := by
        simp [s']; omega
      have hfilt_eq : Finset.univ.filter (fun j : Fin 10 => 9 - (k + 1) ≤ j.1) =
          insert s' (Finset.univ.filter (fun j : Fin 10 => 9 - k ≤ j.1)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hj
          by_cases hje : j = s'
          · exact Or.inl hje
          · exact Or.inr (by have : j.1 ≠ s'.1 := fun h => hje (Fin.ext h); dsimp [s'] at *; omega)
        · rintro (rfl | hj)
          · dsimp [s']; omega
          · omega
      rw [hfilt_eq, Finset.sum_insert hdisj]
      have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin 10 => 9 - k ≤ j.1),
          ((Function.update B s' [] j).length + 1) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin 10 => 9 - k ≤ j.1), ((B j).length + 1) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ s' := by intro h; subst h; exact hdisj hj
        rw [Function.update_of_ne hne]
      rw [hsum_eq]
  have hs_lt : s.1 < 10 := s.isLt
  have hs_eq : (⟨9 - (9 - s.1), by omega⟩ : Fin 10) = s := Fin.ext (by dsimp only; omega)
  have hres := aux (9 - s.1) (by omega) B o (fun j hj => hprev j (by omega))
  have hfilt_eq : Finset.univ.filter (fun j : Fin 10 => 9 - (9 - s.1) ≤ j.1) =
      Finset.univ.filter (fun j : Fin 10 => s.1 ≤ j.1) := by
    ext j; have := j.isLt; simp; omega
  rw [hs_eq, hfilt_eq] at hres
  exact hres

private lemma emitA_run (c : Ctx) (B : Fin 10 → List Bool) (o : Option Bool) :
    ∃ n ≤ (∑ j : Fin 10, ((B j).length + 1)),
      (flip bind c.N.step)^[n] (some ⟨some (.emitA 0), (o, c.initR), c.mkStk B c.empR⟩) =
        some (haltList c.N (bitEncode c.a)) := by
  have h := c.emitA_run_from 0 B o (fun j hj => by omega)
  have hfilt : Finset.univ.filter (fun j : Fin 10 => (0 : Fin 10).1 ≤ j.1) = Finset.univ := by
    ext j; simp
  rw [hfilt] at h
  exact h
-- EmitX run: given B with B kX = x, all stacks except kX, kPad, kScr1 empty

private lemma emitXEnc_run (c : Ctx) (x : List Bool) (B : Fin 10 → List Bool) (o : Option Bool)
    (hX : B kX = x) :
    ∃ n ≤ x.length + 1,
      (flip bind c.N.step)^[n] (some ⟨some .emitXEnc, (o, c.initR), c.mkStk B c.empR⟩) =
        some ⟨some .emitXRev, (none, c.initR),
          c.mkStk (Function.update (Function.update B kX []) kScr1
            ((bitEncode x).reverse ++ B kScr1)) c.empR⟩ := by
  induction x generalizing B o with
  | nil =>
    refine rIn_single ?_
    show some (TM2.stepAux (c.prog .emitXEnc) (o, c.initR) (c.mkStk B c.empR)) = _
    simp only [prog, TM2.stepAux, mkStk_inl, mkStk_inr, hX, List.head?_nil, List.tail_nil, upd_inl,
      Option.isSome_none, Bool.cond_false]
    have hnil : bitEncode ([] : List Bool) = [] := rfl
    rw [hnil, List.reverse_nil, List.nil_append]
    refine c.mkCfg_eq ?_ rfl
    exact (Function.update_eq_self_iff.mpr (by rw [Function.update_of_ne (by decide : kScr1 ≠ kX)])).symm
  | cons b x ih =>
    let B' : Fin 10 → List Bool :=
      Function.update (Function.update B kX x) kScr1 (false :: b :: true :: B kScr1)
    have h1 : c.N.step ⟨some .emitXEnc, (o, c.initR), c.mkStk B c.empR⟩ =
        some ⟨some .emitXEnc, (none, c.initR), c.mkStk B' c.empR⟩ := by
      show some (TM2.stepAux (c.prog .emitXEnc) (o, c.initR) (c.mkStk B c.empR)) = _
      simp only [prog, TM2.stepAux, mkStk_inl, mkStk_inr, hX, List.head?_cons, List.tail_cons, upd_inl,
        Option.isSome_some, Bool.cond_true, Option.getD_some,
        Function.update_of_ne (by decide : kScr1 ≠ kX), Function.update_self,
        Function.update_idem, B']; rfl
    have h2 := ih B' none (by simp [B', Function.update_of_ne (by decide : kX ≠ kScr1)])
    have hB'scr : B' kScr1 = false :: b :: true :: B kScr1 := by simp [B']
    rw [hB'scr] at h2
    have hfin :
        Function.update (Function.update B' kX []) kScr1
          ((bitEncode x).reverse ++ false :: b :: true :: B kScr1) =
        Function.update (Function.update B kX []) kScr1
          ((bitEncode (b :: x)).reverse ++ B kScr1) := by
      funext k
      by_cases hk1 : k = kScr1
      · subst hk1
        simp only [Function.update_self, bitEncode_cons, List.reverse_cons, List.append_assoc,
          List.cons_append, List.nil_append]
      · by_cases hk2 : k = kX
        · subst hk2; simp [Function.update_of_ne hk1]
        · simp [B', Function.update_of_ne hk1, Function.update_of_ne hk2]
    rw [hfin] at h2
    refine rIn_mono (rIn_trans (rIn_single h1) h2) (by simp only [List.length_cons]; omega)

private lemma emitXRev_run (c : Ctx) (xs : List Bool) (B : Fin 10 → List Bool) (o : Option Bool)
    (hS : B kScr1 = xs) :
    ∃ n ≤ xs.length + 1,
      (flip bind c.N.step)^[n] (some ⟨some .emitXRev, (o, c.initR), c.mkStk B c.empR⟩) =
        some ⟨none, (none, c.initR),
          c.mkStk (Function.update (Function.update B kScr1 []) kIO (xs.reverse ++ B kIO)) c.empR⟩ := by
  induction xs generalizing B o with
  | nil =>
    refine rIn_single ?_
    show some (TM2.stepAux (c.prog .emitXRev) (o, c.initR) (c.mkStk B c.empR)) = _
    simp only [prog, TM2.stepAux, mkStk_inl, mkStk_inr, hS, List.head?_nil, List.tail_nil, upd_inl,
      Option.isSome_none, Bool.cond_false, List.reverse_nil, List.nil_append]
    refine c.mkCfg_eq ?_ rfl
    exact (Function.update_eq_self_iff.mpr (by rw [Function.update_of_ne (by decide : kIO ≠ kScr1)])).symm
  | cons b xs ih =>
    let B' : Fin 10 → List Bool :=
      Function.update (Function.update B kScr1 xs) kIO (b :: B kIO)
    have h1 : c.N.step ⟨some .emitXRev, (o, c.initR), c.mkStk B c.empR⟩ =
        some ⟨some .emitXRev, (none, c.initR), c.mkStk B' c.empR⟩ := by
      show some (TM2.stepAux (c.prog .emitXRev) (o, c.initR) (c.mkStk B c.empR)) = _
      simp only [prog, TM2.stepAux, mkStk_inl, mkStk_inr, hS, List.head?_cons, List.tail_cons, upd_inl,
        Option.isSome_some, Bool.cond_true, Option.getD_some,
        Function.update_of_ne (by decide : kIO ≠ kScr1), B']; rfl
    have h2 := ih B' none (by simp [B', Function.update_of_ne (by decide : kScr1 ≠ kIO)])
    have hB'io : B' kIO = b :: B kIO := by simp [B']
    rw [hB'io] at h2
    have hfin :
        Function.update (Function.update B' kScr1 []) kIO (xs.reverse ++ b :: B kIO) =
        Function.update (Function.update B kScr1 []) kIO ((b :: xs).reverse ++ B kIO) := by
      funext k
      by_cases hk1 : k = kIO
      · subst hk1; simp [List.reverse_cons, List.append_assoc]
      · by_cases hk2 : k = kScr1
        · subst hk2; simp [Function.update_of_ne hk1]
        · simp [B', Function.update_of_ne hk1, Function.update_of_ne hk2]
    rw [hfin] at h2
    refine rIn_mono (rIn_trans (rIn_single h1) h2) (by simp only [List.length_cons]; omega)
-- Phase 0: parsing `bitEncode v` according to `undelimit v`

private lemma readPad_run (c : Ctx) (pad : List Bool) (B : Fin 10 → List Bool) (o : Option Bool)
    (hIO : B kIO = bitEncode pad) :
    ∃ n ≤ pad.length + 1,
      (flip bind c.N.step)^[n] (some ⟨some .readPad, (o, c.initR), c.mkStk B c.empR⟩) =
        some ⟨some .revX, (none, c.initR),
          c.mkStk (Function.update (Function.update B kIO []) kPad
            (List.replicate pad.length false ++ B kPad)) c.empR⟩ := by
  induction pad generalizing B o with
  | nil =>
    refine rIn_single ?_
    show some (TM2.stepAux (c.prog .readPad) (o, c.initR) (c.mkStk B c.empR)) = _
    have hnil : bitEncode ([] : List Bool) = [] := rfl
    rw [hnil] at hIO
    simp only [prog, TM2.stepAux, mkStk_inl, mkStk_inr, hIO, List.head?_nil, List.tail_nil, upd_inl,
      Option.isSome_none, Bool.cond_false, List.length_nil, List.replicate_zero, List.nil_append]
    refine c.mkCfg_eq ?_ rfl
    exact (Function.update_eq_self_iff.mpr (by rw [Function.update_of_ne (by decide : kPad ≠ kIO)])).symm
  | cons b pad ih =>
    let B' : Fin 10 → List Bool :=
      Function.update (Function.update B kIO (bitEncode pad)) kPad (false :: B kPad)
    have h1 : c.N.step ⟨some .readPad, (o, c.initR), c.mkStk B c.empR⟩ =
        some ⟨some .readPad, (none, c.initR), c.mkStk B' c.empR⟩ := by
      show some (TM2.stepAux (c.prog .readPad) (o, c.initR) (c.mkStk B c.empR)) = _
      rw [bitEncode_cons] at hIO
      simp only [prog, TM2.stepAux, mkStk_inl, mkStk_inr, hIO, List.head?_cons, List.tail_cons, upd_inl,
        Option.isSome_some, Bool.cond_true, Function.update_self, Function.update_idem,
        Function.update_of_ne (by decide : kPad ≠ kIO), B']; rfl
    have h2 := ih B' none (by simp [B', Function.update_of_ne (by decide : kIO ≠ kPad)])
    have hB'p : B' kPad = false :: B kPad := by simp [B']
    rw [hB'p] at h2
    have hfin :
        Function.update (Function.update B' kIO []) kPad
          (List.replicate pad.length false ++ false :: B kPad) =
        Function.update (Function.update B kIO []) kPad
          (List.replicate (b :: pad).length false ++ B kPad) := by
      funext k
      by_cases hk1 : k = kPad
      · subst hk1
        simp only [Function.update_self, List.length_cons, List.replicate_succ', List.append_assoc,
          List.singleton_append]
      · by_cases hk2 : k = kIO
        · subst hk2; simp [Function.update_of_ne hk1]
        · simp [B', Function.update_of_ne hk1, Function.update_of_ne hk2]
    rw [hfin] at h2
    refine rIn_mono (rIn_trans (rIn_single h1) h2) (by simp only [List.length_cons]; omega)
-- Parse `undelimit v` from `parse0`

private lemma parse_run (c : Ctx) (v : List Bool) (accX : List Bool) (B : Fin 10 → List Bool)
    (hIO : B kIO = bitEncode v) (hS1 : B kScr1 = accX)
    (hN : B kN = List.replicate accX.length false)
    (hOthers : ∀ j : Fin 10, j ≠ kIO → j ≠ kScr1 → j ≠ kN → B j = []) :
    match undelimit v with
    | none =>
      ∃ n ≤ v.length + 1 + (2 * (v.length + accX.length) + 10),
        (flip bind c.N.step)^[n] (some ⟨some .parse0, (none, c.initR), c.mkStk B c.empR⟩) =
          some (haltList c.N (bitEncode c.a))
    | some (x, pad) =>
      ∃ n ≤ 2 * v.length + accX.length + 4,
        (flip bind c.N.step)^[n] (some ⟨some .parse0, (none, c.initR), c.mkStk B c.empR⟩) =
          some ⟨some (.polyInit ⟨0, Nat.succ_pos c.d⟩), (none, c.initR),
            c.mkStk (Function.update (Function.update (Function.update empB kX (accX.reverse ++ x))
              kPad (List.replicate pad.length false))
              kN (List.replicate (accX.length + x.length) false)) c.empR⟩ := by
  -- Strong induction on `v.length`
  have aux : ∀ m : ℕ, ∀ (v accX : List Bool) (B : Fin 10 → List Bool),
      v.length = m → B kIO = bitEncode v → B kScr1 = accX →
      B kN = List.replicate accX.length false →
      (∀ j : Fin 10, j ≠ kIO → j ≠ kScr1 → j ≠ kN → B j = []) →
      match undelimit v with
      | none =>
        ∃ n ≤ v.length + 1 + (2 * (v.length + accX.length) + 10),
          (flip bind c.N.step)^[n] (some ⟨some .parse0, (none, c.initR), c.mkStk B c.empR⟩) =
            some (haltList c.N (bitEncode c.a))
      | some (x, pad) =>
        ∃ n ≤ 2 * v.length + accX.length + 4,
          (flip bind c.N.step)^[n] (some ⟨some .parse0, (none, c.initR), c.mkStk B c.empR⟩) =
            some ⟨some (.polyInit ⟨0, Nat.succ_pos c.d⟩), (none, c.initR),
              c.mkStk (Function.update (Function.update (Function.update empB kX (accX.reverse ++ x))
                kPad (List.replicate pad.length false))
                kN (List.replicate (accX.length + x.length) false)) c.empR⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro v accX B hlen hIO hS1 hN hOth
      cases v with
      | nil =>
        simp only [undelimit]
        have h1 : c.N.step ⟨some .parse0, (none, c.initR), c.mkStk B c.empR⟩ =
            some ⟨some (.emitA 0), (none, c.initR), c.mkStk B c.empR⟩ := by
          show some (TM2.stepAux (c.prog .parse0) (none, c.initR) (c.mkStk B c.empR)) = _
          have hnil : bitEncode ([] : List Bool) = [] := rfl
          rw [hnil] at hIO
          simp only [prog, TM2.stepAux, mkStk_inl, mkStk_inr, hIO, List.head?_nil, List.tail_nil, upd_inl,
            Option.isSome_none, Bool.cond_false]
          refine c.mkCfg_eq ?_ rfl
          exact Function.update_eq_self_iff.mpr hIO.symm
        have h2 := c.emitA_run B none
        refine rIn_mono (rIn_trans (rIn_single h1) h2) ?_
        have hsum : (∑ j : Fin 10, ((B j).length + 1)) ≤ 2 * accX.length + 10 := by
          have hle : ∀ j : Fin 10, (B j).length ≤
              (if j = kScr1 then accX.length else if j = kN then accX.length else 0) := by
            intro j
            by_cases h1 : j = kScr1
            · subst h1; simp [hS1]
            · by_cases h2 : j = kN
              · subst h2; simp [h1, hN]
              · by_cases h3 : j = kIO
                · subst h3; have hnil : bitEncode ([] : List Bool) = [] := rfl; simp [h1, h2, hIO, hnil]
                · simp [h1, h2, hOth j h3 h1 h2]
          calc ∑ j : Fin 10, ((B j).length + 1)
              ≤ ∑ j : Fin 10, ((if j = kScr1 then accX.length else if j = kN then accX.length else 0) + 1) :=
                Finset.sum_le_sum fun j _ => Nat.add_le_add_right (hle j) 1
            _ = 2 * accX.length + 10 := by
                simp [Fin.sum_univ_succ, kScr1, kN]
                omega
        simp only [List.length_nil]
        omega
      | cons b₁ t₁ =>
        cases b₁ with
        | false =>
          simp only [undelimit]
          let B1 : Fin 10 → List Bool := Function.update B kIO (bitEncode t₁)
          have h1 : c.N.step ⟨some .parse0, (none, c.initR), c.mkStk B c.empR⟩ =
              some ⟨some .readPad, (none, c.initR), c.mkStk B1 c.empR⟩ := by
            show some (TM2.stepAux (c.prog .parse0) (none, c.initR) (c.mkStk B c.empR)) = _
            rw [bitEncode_cons] at hIO
            simp only [prog, TM2.stepAux, mkStk_inl, mkStk_inr, hIO, List.head?_cons, List.tail_cons, upd_inl,
              Option.isSome_some, Bool.cond_true, Function.update_self, Function.update_idem,
              beq_iff_eq, Option.some.injEq, Bool.false_eq_true, Bool.cond_false, B1]; rfl
          have h2 := c.readPad_run t₁ B1 none (by simp [B1])
          let B2 : Fin 10 → List Bool :=
            Function.update (Function.update B1 kIO []) kPad (List.replicate t₁.length false ++ B1 kPad)
          have h3 := c.move_run kScr1 kX (by decide) .revX (.polyInit ⟨0, Nat.succ_pos c.d⟩) rfl B2 none
          have hB2_scr : B2 kScr1 = accX := by
            simp [B2, B1, Function.update_of_ne (by decide : kScr1 ≠ kPad),
              Function.update_of_ne (by decide : kScr1 ≠ kIO), hS1]
          have hB2_fin :
              Function.update (Function.update B2 kScr1 []) kX ((B2 kScr1).reverse ++ B2 kX) =
              Function.update (Function.update (Function.update empB kX (accX.reverse ++ []))
                kPad (List.replicate t₁.length false))
                kN (List.replicate (accX.length + ([] : List Bool).length) false) := by
            funext j
            by_cases hjN : j = kN
            · subst hjN
              simp [B2, B1, Function.update_of_ne (by decide : kN ≠ kX),
                Function.update_of_ne (by decide : kN ≠ kScr1),
                Function.update_of_ne (by decide : kN ≠ kPad),
                Function.update_of_ne (by decide : kN ≠ kIO), hN]
            · by_cases hjP : j = kPad
              · subst hjP
                have hBp : B kPad = [] := hOth kPad (by decide) (by decide) (by decide)
                simp [B2, B1, Function.update_of_ne (by decide : kPad ≠ kX),
                  Function.update_of_ne (by decide : kPad ≠ kScr1),
                  Function.update_of_ne (by decide : kPad ≠ kIO),
                  Function.update_of_ne (by decide : kPad ≠ kN), hBp]
              · by_cases hjX : j = kX
                · subst hjX
                  have hBx : B kX = [] := hOth kX (by decide) (by decide) (by decide)
                  rw [hB2_scr]
                  simp [B2, B1, hBx, kX, kPad, kIO, kN, kScr1]
                · by_cases hjS : j = kScr1
                  · subst hjS; simp [Function.update_of_ne hjX, Function.update_of_ne hjP,
                      Function.update_of_ne hjN, empB]
                  · by_cases hjI : j = kIO
                    · subst hjI; simp [B2, Function.update_of_ne hjX, Function.update_of_ne hjS,
                        Function.update_of_ne hjP, Function.update_of_ne hjN, empB]
                    · simp [B2, B1, Function.update_of_ne hjX, Function.update_of_ne hjS,
                        Function.update_of_ne hjP, Function.update_of_ne hjI,
                        Function.update_of_ne hjN, hOth j hjI hjS hjN, empB]
          rw [hB2_fin] at h3
          have hB2_scr_len : (B2 kScr1).length = accX.length := by rw [hB2_scr]
          rw [hB2_scr_len] at h3
          refine rIn_mono (rIn_trans (rIn_trans (rIn_single h1) h2) h3) ?_
          simp only [List.length_cons]
          omega
        | true =>
          let B1 : Fin 10 → List Bool := Function.update B kIO (bitEncode t₁)
          have h1 : c.N.step ⟨some .parse0, (none, c.initR), c.mkStk B c.empR⟩ =
              some ⟨some .parse1, (none, c.initR), c.mkStk B1 c.empR⟩ := by
            show some (TM2.stepAux (c.prog .parse0) (none, c.initR) (c.mkStk B c.empR)) = _
            rw [bitEncode_cons] at hIO
            simp only [prog, TM2.stepAux, mkStk_inl, mkStk_inr, hIO, List.head?_cons, List.tail_cons, upd_inl,
              Option.isSome_some, Bool.cond_true, Function.update_self, Function.update_idem,
              beq_self_eq_true, B1]; rfl
          cases t₁ with
          | nil =>
            simp only [undelimit]
            have h2 : c.N.step ⟨some .parse1, (none, c.initR), c.mkStk B1 c.empR⟩ =
                some ⟨some (.emitA 0), (none, c.initR), c.mkStk B1 c.empR⟩ := by
              show some (TM2.stepAux (c.prog .parse1) (none, c.initR) (c.mkStk B1 c.empR)) = _
              have hB1 : B1 kIO = [] := by simp [B1]; rfl
              simp only [prog, TM2.stepAux, mkStk_inl, mkStk_inr, hB1, List.head?_nil, List.tail_nil, upd_inl,
                Option.isSome_none, Bool.cond_false]
              refine c.mkCfg_eq ?_ rfl
              exact Function.update_eq_self_iff.mpr hB1.symm
            have h3 := c.emitA_run B1 none
            refine rIn_mono (rIn_trans (rIn_trans (rIn_single h1) (rIn_single h2)) h3) ?_
            have hsum : (∑ j : Fin 10, ((B1 j).length + 1)) ≤ 2 * accX.length + 10 := by
              have hle : ∀ j : Fin 10, (B1 j).length ≤
                  (if j = kScr1 then accX.length else if j = kN then accX.length else 0) := by
                intro j
                by_cases h1j : j = kScr1
                · subst h1j; simp [B1, Function.update_of_ne (by decide : kScr1 ≠ kIO), hS1]
                · by_cases h2j : j = kN
                  · subst h2j; simp [B1, h1j, Function.update_of_ne (by decide : kN ≠ kIO), hN]
                  · by_cases h3j : j = kIO
                    · subst h3j; have hnil : bitEncode ([] : List Bool) = [] := rfl
                      simp [B1, h1j, h2j, hnil]
                    · simp [B1, h1j, h2j, Function.update_of_ne h3j, hOth j h3j h1j h2j]
              calc ∑ j : Fin 10, ((B1 j).length + 1)
                  ≤ ∑ j : Fin 10, ((if j = kScr1 then accX.length else if j = kN then accX.length else 0) + 1) :=
                    Finset.sum_le_sum fun j _ => Nat.add_le_add_right (hle j) 1
                _ = 2 * accX.length + 10 := by
                    simp [Fin.sum_univ_succ, kScr1, kN]
                    omega
            simp only [List.length_cons, List.length_nil]
            omega
          | cons b₂ t₂ =>
            let B2 : Fin 10 → List Bool :=
              Function.update (Function.update (Function.update B1 kIO (bitEncode t₂))
                kScr1 (b₂ :: accX)) kN (false :: List.replicate accX.length false)
            have h2 : c.N.step ⟨some .parse1, (none, c.initR), c.mkStk B1 c.empR⟩ =
                some ⟨some .parse0, (none, c.initR), c.mkStk B2 c.empR⟩ := by
              show some (TM2.stepAux (c.prog .parse1) (none, c.initR) (c.mkStk B1 c.empR)) = _
              have hB1 : B1 kIO = true :: b₂ :: false :: bitEncode t₂ := by
                simp [B1, bitEncode_cons]
              have hB1s : B1 kScr1 = accX := by
                simp [B1, Function.update_of_ne (by decide : kScr1 ≠ kIO), hS1]
              have hB1n : B1 kN = List.replicate accX.length false := by
                simp [B1, Function.update_of_ne (by decide : kN ≠ kIO), hN]
              simp only [prog, TM2.stepAux, mkStk_inl, mkStk_inr, hB1, List.head?_cons, List.tail_cons, upd_inl,
                Option.isSome_some, Bool.cond_true, Function.update_self, Function.update_idem,
                Option.getD_some, Function.update_of_ne (by decide : kScr1 ≠ kIO),
                Function.update_of_ne (by decide : kN ≠ kScr1),
                Function.update_of_ne (by decide : kN ≠ kIO), hB1s, hB1n, B2]; rfl
            have hrec := ih t₂.length (by simp only [List.length_cons] at hlen; omega)
              t₂ (b₂ :: accX) B2 rfl
              (by simp [B2, Function.update_of_ne (by decide : kIO ≠ kN),
                Function.update_of_ne (by decide : kIO ≠ kScr1)])
              (by simp [B2, Function.update_of_ne (by decide : kScr1 ≠ kN)])
              (by simp [B2, List.length_cons, List.replicate_succ])
              (fun j hI hS hNj => by
                simp [B2, B1, Function.update_of_ne hNj, Function.update_of_ne hS,
                  Function.update_of_ne hI, hOth j hI hS hNj])
            simp only [undelimit]
            cases hu : undelimit t₂ with
            | none =>
              rw [hu] at hrec
              simp only [Option.map_none]
              refine rIn_mono (rIn_trans (rIn_trans (rIn_single h1) (rIn_single h2)) hrec) ?_
              simp only [List.length_cons]
              omega
            | some pair =>
              rcases pair with ⟨x', pad'⟩
              rw [hu] at hrec
              simp only [Option.map_some, List.reverse_cons, List.append_assoc,
                List.singleton_append, List.length_cons] at hrec ⊢
              have hadd : accX.length + 1 + x'.length = accX.length + (x'.length + 1) := by omega
              rw [hadd] at hrec
              refine rIn_mono (rIn_trans (rIn_trans (rIn_single h1) (rIn_single h2)) hrec) ?_
              omega
  exact aux v.length v accX B rfl hIO hS1 hN hOthers
-- Phase 1: unary evaluation of `c.p.eval n` onto `kRem`

private lemma polyPowMul_loop (c : Ctx) (i k : Fin (c.d + 1)) (hki : k.1 < i.1) (x pad : List Bool)
    (rem m nRem nDone s1 : ℕ) :
    ∃ n ≤ nRem * (2 * m + 3) + 1,
      (flip bind c.N.step)^[n]
        (some ⟨some (.polyPowStep i k), (none, c.initR),
          c.mkStk (Function.update (Function.update (mkPolyB x pad rem m nRem)
            kScr1 (List.replicate s1 false)) kScr2 (List.replicate nDone false)) c.empR⟩) =
        some ⟨some (.polyPowFin1 i k), (none, c.initR),
          c.mkStk (Function.update (Function.update (mkPolyB x pad rem m 0)
            kScr1 (List.replicate (nRem * m + s1) false))
            kScr2 (List.replicate (nRem + nDone) false)) c.empR⟩ := by
  induction nRem generalizing nDone s1 with
  | zero =>
    simp only [zero_mul, zero_add]
    refine rIn_single ?_
    show some (TM2.stepAux (c.prog (.polyPowStep i k)) (none, c.initR) _) = _
    dsimp only [prog]
    rw [if_pos hki]
    have hN0 : (Function.update (Function.update (mkPolyB x pad rem m 0)
        kScr1 (List.replicate s1 false)) kScr2 (List.replicate nDone false)) kN = [] := by
      simp [mkPolyB, kN, kScr1, kScr2]
    simp only [TM2.stepAux, mkStk_inl, mkStk_inr, hN0, List.head?_nil, List.tail_nil, upd_inl,
      Option.isSome_none, Bool.cond_false, zero_mul, zero_add]
    refine c.mkCfg_eq ?_ rfl
    funext j
    by_cases hj : j = kN
    · subst hj; simp [mkPolyB, kN, kScr1, kScr2]
    · simp [Function.update_of_ne hj]
  | succ r ih =>
    let B0 : Fin 10 → List Bool :=
      Function.update (Function.update (mkPolyB x pad rem m (r + 1))
        kScr1 (List.replicate s1 false)) kScr2 (List.replicate nDone false)
    let B1 : Fin 10 → List Bool :=
      Function.update (Function.update (mkPolyB x pad rem m r)
        kScr1 (List.replicate s1 false)) kScr2 (List.replicate (nDone + 1) false)
    have h1 : c.N.step ⟨some (.polyPowStep i k), (none, c.initR), c.mkStk B0 c.empR⟩ =
        some ⟨some (.polyPowCopy1 i k), (none, c.initR), c.mkStk B1 c.empR⟩ := by
      show some (TM2.stepAux (c.prog (.polyPowStep i k)) (none, c.initR) (c.mkStk B0 c.empR)) = _
      dsimp only [prog]
      rw [if_pos hki]
      have hNr : B0 kN = false :: List.replicate r false := by
        simp [B0, mkPolyB, kN, kScr1, kScr2, List.replicate_succ]
      have hS2 : B0 kScr2 = List.replicate nDone false := by simp [B0]
      simp only [TM2.stepAux, mkStk_inl, mkStk_inr, hNr, List.head?_cons, List.tail_cons, upd_inl,
        Option.isSome_some, Bool.cond_true, Function.update_of_ne (by decide : kScr2 ≠ kN), hS2]
      refine c.mkCfg_eq ?_ rfl
      funext j
      fin_cases j <;> simp [B0, B1, mkPolyB, empB, kX, kPad, kRem, kPow, kN, kScr1, kScr2, List.replicate_succ]
    have h2 := c.copy2_run kPow kScr1 kEnc (by decide) (by decide) (by decide)
      (.polyPowCopy1 i k) (.polyPowCopy2 i k) rfl B1 none
    have hB1pow : B1 kPow = List.replicate m false := by
      simp [B1, mkPolyB, kPow, kScr1, kScr2, kN]
    let B2 : Fin 10 → List Bool :=
      Function.update (Function.update (Function.update B1 kPow [])
        kScr1 ((B1 kPow).reverse ++ B1 kScr1)) kEnc ((B1 kPow).reverse ++ B1 kEnc)
    have h3 := c.move_run kEnc kPow (by decide) (.polyPowCopy2 i k) (.polyPowStep i k) rfl B2 none
    have hB2enc : B2 kEnc = List.replicate m false := by
      have hBe : B1 kEnc = [] := by simp [B1, mkPolyB, empB, kEnc, kScr1, kScr2, kN, kPow, kRem, kPad, kX]
      simp [B2, hB1pow, rep_rev, hBe]
    have hB3_eq :
        Function.update (Function.update B2 kEnc []) kPow ((B2 kEnc).reverse ++ B2 kPow) =
        Function.update (Function.update (mkPolyB x pad rem m r)
          kScr1 (List.replicate (m + s1) false)) kScr2 (List.replicate (nDone + 1) false) := by
      funext j
      have hB1s1 : B1 kScr1 = List.replicate s1 false := by simp [B1, Function.update_of_ne (by decide : kScr1 ≠ kScr2)]
      have hB2pow : B2 kPow = [] := by
        simp [B2, Function.update_of_ne (by decide : kPow ≠ kEnc),
          Function.update_of_ne (by decide : kPow ≠ kScr1)]
      by_cases hjP : j = kPow
      · subst hjP; simp [hB2enc, rep_rev, hB2pow, mkPolyB, kPow, kScr1, kScr2, kN]
      · by_cases hjE : j = kEnc
        · subst hjE; simp [Function.update_of_ne hjP, mkPolyB, empB, kEnc, kScr1, kScr2, kN, kPow, kRem, kPad, kX]
        · by_cases hjS1 : j = kScr1
          · subst hjS1
            simp [B2, Function.update_of_ne hjP, Function.update_of_ne hjE, hB1pow, hB1s1,
              rep_rev, rep_add, Function.update_of_ne (by decide : kScr1 ≠ kScr2)]
          · fin_cases j <;> simp_all [B2, B1, mkPolyB, empB, kX, kPad, kRem, kPow, kN, kScr1, kScr2, kEnc]
    rw [hB3_eq] at h3
    have h4 := ih (nDone + 1) (m + s1)
    have hcomb := rIn_trans (rIn_trans (rIn_trans (rIn_single h1) h2) h3) h4
    have hmul_eq : r * m + (m + s1) = (r + 1) * m + s1 := by ring
    have hadd_eq : r + (nDone + 1) = (r + 1) + nDone := by omega
    rw [hmul_eq, hadd_eq] at hcomb
    refine rIn_mono hcomb ?_
    simp only [hB1pow, hB2enc, List.length_replicate]
    ring_nf
    omega
-- One full power step: `polyPowStep i k` (`k < i`) multiplies `pow = m` by `n` and goes to `k + 1`

private lemma polyPow_one (c : Ctx) (i k : Fin (c.d + 1)) (hki : k.1 < i.1) (x pad : List Bool) (rem m n : ℕ) :
    ∃ t ≤ 3 * n * m + 4 * n + m + 4,
      (flip bind c.N.step)^[t]
        (some ⟨some (.polyPowStep i k), (none, c.initR), c.mkStk (mkPolyB x pad rem m n) c.empR⟩) =
        some ⟨some (.polyPowStep i ⟨k.1 + 1, by omega⟩), (none, c.initR),
          c.mkStk (mkPolyB x pad rem (n * m) n) c.empR⟩ := by
  have hB0_eq :
      Function.update (Function.update (mkPolyB x pad rem m n) kScr1 (List.replicate 0 false))
        kScr2 (List.replicate 0 false) = mkPolyB x pad rem m n := by
    funext j
    by_cases h2 : j = kScr2
    · subst h2; simp [mkPolyB, empB, kScr2, kN, kPow, kRem, kPad, kX]
    · by_cases h1 : j = kScr1
      · subst h1; simp [Function.update_of_ne h2, mkPolyB, empB, kScr1, kN, kPow, kRem, kPad, kX]
      · simp [Function.update_of_ne h2, Function.update_of_ne h1]
  have h1 := c.polyPowMul_loop i k hki x pad rem m n 0 0
  rw [hB0_eq, add_zero, add_zero] at h1
  let B1 : Fin 10 → List Bool :=
    Function.update (Function.update (mkPolyB x pad rem m 0)
      kScr1 (List.replicate (n * m) false)) kScr2 (List.replicate n false)
  have h2 := c.move_run kScr2 kN (by decide) (.polyPowFin1 i k) (.polyPowFin2 i k) rfl B1 none
  let B2 : Fin 10 → List Bool :=
    Function.update (Function.update B1 kScr2 []) kN ((B1 kScr2).reverse ++ B1 kN)
  have h3 := c.clear_run kPow (.polyPowFin2 i k) (.polyPowFin3 i k) rfl B2 none
  let B3 : Fin 10 → List Bool := Function.update B2 kPow []
  have hk1_lt : k.1 + 1 < c.d + 1 := by omega
  have hprog3 : c.prog (.polyPowFin3 i k) =
      c.stmtMove kScr1 kPow (.polyPowFin3 i k) (.polyPowStep i ⟨k.1 + 1, hk1_lt⟩) := by
    dsimp only [prog]; rw [dif_pos hk1_lt]
  have h4 := c.move_run kScr1 kPow (by decide) (.polyPowFin3 i k)
    (.polyPowStep i ⟨k.1 + 1, hk1_lt⟩) hprog3 B3 none
  have hB1s2 : B1 kScr2 = List.replicate n false := by simp [B1]
  have hB2pow : B2 kPow = List.replicate m false := by
    simp [B2, B1, mkPolyB, kPow, kN, kScr2, kScr1]
  have hB3s1 : B3 kScr1 = List.replicate (n * m) false := by
    simp [B3, B2, B1, Function.update_of_ne (by decide : kScr1 ≠ kPow),
      Function.update_of_ne (by decide : kScr1 ≠ kN),
      Function.update_of_ne (by decide : kScr1 ≠ kScr2)]
  have hB4_eq :
      Function.update (Function.update B3 kScr1 []) kPow ((B3 kScr1).reverse ++ B3 kPow) =
      mkPolyB x pad rem (n * m) n := by
    funext j
    have hB1n : B1 kN = [] := by simp [B1, mkPolyB, kN, kScr2, kScr1]
    by_cases hjP : j = kPow
    · subst hjP; simp [B3, hB3s1, rep_rev, mkPolyB, kPow, kN]
    · by_cases hjS1 : j = kScr1
      · subst hjS1; simp [Function.update_of_ne hjP, mkPolyB, empB, kScr1, kN, kPow, kRem, kPad, kX]
      · by_cases hjN : j = kN
        · subst hjN; simp [B3, B2, Function.update_of_ne hjP, Function.update_of_ne hjS1,
            hB1s2, hB1n, rep_rev, mkPolyB, kN]
        · by_cases hjS2 : j = kScr2
          · subst hjS2; simp [B3, B2, Function.update_of_ne hjP, Function.update_of_ne hjS1,
              Function.update_of_ne hjN, mkPolyB, empB, kScr2, kN, kPow, kRem, kPad, kX]
          · fin_cases j <;> simp_all [B3, B2, B1, mkPolyB, empB, kX, kPad, kRem, kPow, kN, kScr1, kScr2]
  rw [hB4_eq] at h4
  refine rIn_mono (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) ?_
  simp only [hB1s2, hB2pow, hB3s1, List.length_replicate]
  ring_nf
  omega
-- Compute `n ^ i.1` from `polyInit i` to `polyCoeffStep i 0`

private lemma polyPow_all (c : Ctx) (i : Fin (c.d + 1)) (x pad : List Bool) (rem n : ℕ) :
    ∃ t ≤ i.1 * (4 * (n + 1) ^ i.1 + 4 * n + 4) + 2,
      (flip bind c.N.step)^[t]
        (some ⟨some (.polyInit i), (none, c.initR), c.mkStk (mkPolyB x pad rem 0 n) c.empR⟩) =
        some ⟨some (.polyCoeffStep i ⟨0, Nat.succ_pos c.maxC⟩), (none, c.initR),
          c.mkStk (mkPolyB x pad rem (n ^ i.1) n) c.empR⟩ := by
  have hinit : c.N.step ⟨some (.polyInit i), (none, c.initR), c.mkStk (mkPolyB x pad rem 0 n) c.empR⟩ =
      some ⟨some (.polyPowStep i ⟨0, Nat.succ_pos c.d⟩), (none, c.initR),
        c.mkStk (mkPolyB x pad rem 1 n) c.empR⟩ := by
    show some (TM2.stepAux (c.prog (.polyInit i)) (none, c.initR) _) = _
    have hpow0 : mkPolyB x pad rem 0 n kPow = [] := by simp [mkPolyB, kPow, kN]
    simp only [prog, TM2.stepAux, upd_inl, mkStk_inl, mkStk_inr, hpow0]
    refine c.mkCfg_eq ?_ rfl
    funext j
    fin_cases j <;> simp [mkPolyB, empB, kX, kPad, kRem, kPow, kN]
  have hloop : ∀ r : ℕ, (hr : r ≤ i.1) →
      ∃ t ≤ r * (4 * (n + 1) ^ i.1 + 4 * n + 4),
        (flip bind c.N.step)^[t]
          (some ⟨some (.polyPowStep i ⟨0, Nat.succ_pos c.d⟩), (none, c.initR),
            c.mkStk (mkPolyB x pad rem 1 n) c.empR⟩) =
          some ⟨some (.polyPowStep i ⟨r, by omega⟩), (none, c.initR),
            c.mkStk (mkPolyB x pad rem (n ^ r) n) c.empR⟩ := by
    intro r
    induction r with
    | zero => intro _; simpa using (rIn_zero (f := c.N.step))
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have hstep := c.polyPow_one i ⟨r, by omega⟩ (by dsimp; omega) x pad rem (n ^ r) n
      have hpow_eq : n * n ^ r = n ^ (r + 1) := by rw [pow_succ, Nat.mul_comm]
      rw [hpow_eq] at hstep
      refine rIn_mono (rIn_trans hprev hstep) ?_
      have hle1 : n ^ r ≤ (n + 1) ^ i.1 :=
        (Nat.pow_le_pow_left (Nat.le_succ n) r).trans
          (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))
      have hle2 : n * n ^ r ≤ (n + 1) ^ i.1 := by
        calc n * n ^ r ≤ (n + 1) * (n + 1) ^ r :=
              Nat.mul_le_mul (Nat.le_succ n) (Nat.pow_le_pow_left (Nat.le_succ n) r)
          _ = (n + 1) ^ (r + 1) := by rw [pow_succ, Nat.mul_comm]
          _ ≤ (n + 1) ^ i.1 := Nat.pow_le_pow_right (Nat.succ_pos n) hr
      have hstep_le : 3 * n * n ^ r + 4 * n + n ^ r + 4 ≤
          4 * (n + 1) ^ i.1 + 4 * n + 4 := by
        have : 3 * n * n ^ r = 3 * (n * n ^ r) := by ring
        omega
      rw [Nat.succ_mul]
      linarith
  have hfin : c.N.step ⟨some (.polyPowStep i i), (none, c.initR),
      c.mkStk (mkPolyB x pad rem (n ^ i.1) n) c.empR⟩ =
      some ⟨some (.polyCoeffStep i ⟨0, Nat.succ_pos c.maxC⟩), (none, c.initR),
        c.mkStk (mkPolyB x pad rem (n ^ i.1) n) c.empR⟩ := by
    show some (TM2.stepAux (c.prog (.polyPowStep i i)) (none, c.initR) _) = _
    dsimp only [prog]
    rw [if_neg (Nat.lt_irrefl _)]
    rfl
  have hl := hloop i.1 le_rfl
  have hi_eq : (⟨i.1, by omega⟩ : Fin (c.d + 1)) = i := Fin.ext rfl
  rw [hi_eq] at hl
  refine rIn_mono (rIn_trans (rIn_trans (rIn_single hinit) hl) (rIn_single hfin)) ?_
  omega
-- Add `c.p.coeff i.1 * m` onto `kRem` from `polyCoeffStep i 0` to `polyClearPow i`

private lemma polyCoeff_all (c : Ctx) (i : Fin (c.d + 1)) (x pad : List Bool) (rem m n : ℕ) :
    ∃ t ≤ c.p.coeff i.1 * (2 * m + 2) + 1,
      (flip bind c.N.step)^[t]
        (some ⟨some (.polyCoeffStep i ⟨0, Nat.succ_pos c.maxC⟩), (none, c.initR),
          c.mkStk (mkPolyB x pad rem m n) c.empR⟩) =
        some ⟨some (.polyClearPow i), (none, c.initR),
          c.mkStk (mkPolyB x pad (rem + c.p.coeff i.1 * m) m n) c.empR⟩ := by
  have hloop : ∀ r : ℕ, (hr : r ≤ c.p.coeff i.1) →
      ∃ t ≤ r * (2 * m + 2),
        (flip bind c.N.step)^[t]
          (some ⟨some (.polyCoeffStep i ⟨0, Nat.succ_pos c.maxC⟩), (none, c.initR),
            c.mkStk (mkPolyB x pad rem m n) c.empR⟩) =
          some ⟨some (.polyCoeffStep i ⟨r, lt_of_le_of_lt (hr.trans (c.hcoeff_le i)) (Nat.lt_succ_self c.maxC)⟩),
            (none, c.initR), c.mkStk (mkPolyB x pad (rem + r * m) m n) c.empR⟩ := by
    intro r
    induction r with
    | zero => intro _; simpa using (rIn_zero (f := c.N.step))
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      let cFin : Fin (c.maxC + 1) :=
        ⟨r, lt_of_le_of_lt ((Nat.le_of_succ_le hr).trans (c.hcoeff_le i)) (Nat.lt_succ_self c.maxC)⟩
      have hc_lt : cFin.1 < c.p.coeff i.1 := by dsimp [cFin]; omega
      have hc1_lt : cFin.1 + 1 < c.maxC + 1 :=
        lt_of_le_of_lt (hr.trans (c.hcoeff_le i)) (Nat.lt_succ_self c.maxC)
      have hprog1 : c.prog (.polyCoeffStep i cFin) =
          c.stmtCopy2 kPow kRem kEnc (.polyCoeffStep i cFin) (.polyCoeffRest i cFin) := by
        dsimp only [prog]; rw [if_pos hc_lt]
      have hprog2 : c.prog (.polyCoeffRest i cFin) =
          c.stmtMove kEnc kPow (.polyCoeffRest i cFin) (.polyCoeffStep i ⟨cFin.1 + 1, hc1_lt⟩) := by
        dsimp only [prog]; rw [dif_pos hc1_lt]
      let B0 := mkPolyB x pad (rem + r * m) m n
      have h1 := c.copy2_run kPow kRem kEnc (by decide) (by decide) (by decide)
        (.polyCoeffStep i cFin) (.polyCoeffRest i cFin) hprog1 B0 none
      let B1 : Fin 10 → List Bool :=
        Function.update (Function.update (Function.update B0 kPow [])
          kRem ((B0 kPow).reverse ++ B0 kRem)) kEnc ((B0 kPow).reverse ++ B0 kEnc)
      have h2 := c.move_run kEnc kPow (by decide) (.polyCoeffRest i cFin)
        (.polyCoeffStep i ⟨cFin.1 + 1, hc1_lt⟩) hprog2 B1 none
      have hB0pow : B0 kPow = List.replicate m false := by simp [B0, mkPolyB, kPow, kN]
      have hB0enc : B0 kEnc = [] := by simp [B0, mkPolyB, empB, kEnc, kN, kPow, kRem, kPad, kX]
      have hB0rem : B0 kRem = List.replicate (rem + r * m) false := by simp [B0, mkPolyB, kRem, kPow, kN]
      have hB1enc : B1 kEnc = List.replicate m false := by simp [B1, hB0pow, hB0enc, rep_rev]
      have hB2_eq :
          Function.update (Function.update B1 kEnc []) kPow ((B1 kEnc).reverse ++ B1 kPow) =
          mkPolyB x pad (rem + (r + 1) * m) m n := by
        funext j
        have hB1pow : B1 kPow = [] := by
          simp [B1, Function.update_of_ne (by decide : kPow ≠ kEnc),
            Function.update_of_ne (by decide : kPow ≠ kRem)]
        by_cases hjP : j = kPow
        · subst hjP; simp [hB1enc, rep_rev, hB1pow, mkPolyB, kPow, kN]
        · by_cases hjE : j = kEnc
          · subst hjE; simp [Function.update_of_ne hjP, mkPolyB, empB, kEnc, kN, kPow, kRem, kPad, kX]
          · by_cases hjR : j = kRem
            · subst hjR
              have hadd : m + (rem + r * m) = rem + (r + 1) * m := by ring
              simp [B1, Function.update_of_ne hjP, Function.update_of_ne hjE, hB0pow, hB0rem,
                rep_rev, rep_add, hadd, mkPolyB, kRem, kPow, kN]
            · fin_cases j <;> simp_all [B1, B0, mkPolyB, empB, kX, kPad, kRem, kPow, kN, kEnc]
      rw [hB2_eq] at h2
      have hlen0 : (B0 kPow).length = m := by rw [hB0pow, List.length_replicate]
      have hlen1 : (B1 kEnc).length = m := by rw [hB1enc, List.length_replicate]
      rw [hlen0] at h1
      rw [hlen1] at h2
      refine rIn_mono (rIn_trans hprev (rIn_trans h1 h2)) ?_
      rw [Nat.succ_mul]
      linarith
  have hl := hloop (c.p.coeff i.1) le_rfl
  let cEnd : Fin (c.maxC + 1) :=
    ⟨c.p.coeff i.1, lt_of_le_of_lt (c.hcoeff_le i) (Nat.lt_succ_self c.maxC)⟩
  have hfin : c.N.step ⟨some (.polyCoeffStep i cEnd), (none, c.initR),
      c.mkStk (mkPolyB x pad (rem + c.p.coeff i.1 * m) m n) c.empR⟩ =
      some ⟨some (.polyClearPow i), (none, c.initR),
        c.mkStk (mkPolyB x pad (rem + c.p.coeff i.1 * m) m n) c.empR⟩ := by
    show some (TM2.stepAux (c.prog (.polyCoeffStep i cEnd)) (none, c.initR) _) = _
    dsimp only [prog]
    rw [if_neg (Nat.lt_irrefl _)]
    rfl
  refine rIn_mono (rIn_trans hl (rIn_single hfin)) ?_
  omega
-- Full Phase 1: from `polyInit 0` to `loopHead` with `kRem = rep (c.p.eval x.length)`

private lemma poly_all (c : Ctx) (x pad : List Bool) :
    ∃ t ≤ c.polyStepBound x.length,
      (flip bind c.N.step)^[t]
        (some ⟨some (.polyInit ⟨0, Nat.succ_pos c.d⟩), (none, c.initR),
          c.mkStk (mkPolyB x pad 0 0 x.length) c.empR⟩) =
        some ⟨some .loopHead, (none, c.initR),
          c.mkStk (mkPolyB x pad (c.p.eval x.length) 0 0) c.empR⟩ := by
  let n : ℕ := x.length
  have hterm : ∀ r : ℕ, (hr : r ≤ c.d + 1) →
      ∃ t ≤ r * (c.d * (4 * (n + 1) ^ c.d + 4 * n + 4) + c.maxC * (2 * (n + 1) ^ c.d + 2) + (n + 1) ^ c.d + 5),
        (flip bind c.N.step)^[t]
          (some ⟨some (.polyInit ⟨0, Nat.succ_pos c.d⟩), (none, c.initR),
            c.mkStk (mkPolyB x pad 0 0 n) c.empR⟩) =
          some ⟨some (if h : r < c.d + 1 then .polyInit ⟨r, h⟩ else .polyClearN), (none, c.initR),
            c.mkStk (mkPolyB x pad (∑ j ∈ Finset.range r, c.p.coeff j * n ^ j) 0 n) c.empR⟩ := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [Nat.succ_pos, ↓reduceDIte, Finset.range_zero, Finset.sum_empty, zero_mul]
      exact rIn_zero
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have hr_lt : r < c.d + 1 := by omega
      simp only [hr_lt, ↓reduceDIte] at hprev
      let iFin : Fin (c.d + 1) := ⟨r, hr_lt⟩
      let rem0 : ℕ := ∑ j ∈ Finset.range r, c.p.coeff j * n ^ j
      have h1 := c.polyPow_all iFin x pad rem0 n
      have h2 := c.polyCoeff_all iFin x pad rem0 (n ^ r) n
      have hrem_eq : rem0 + c.p.coeff r * n ^ r = ∑ j ∈ Finset.range (r + 1), c.p.coeff j * n ^ j := by
        rw [Finset.sum_range_succ]
      rw [hrem_eq] at h2
      let nextLbl : c.Λ_N := if h : r + 1 < c.d + 1 then .polyInit ⟨r + 1, h⟩ else .polyClearN
      have hprog_clr : c.prog (.polyClearPow iFin) =
          c.stmtClear kPow (.polyClearPow iFin) nextLbl := by
        dsimp only [prog, nextLbl, iFin]
        split_ifs <;> rfl
      have h3 := c.clear_run kPow (.polyClearPow iFin) nextLbl hprog_clr
        (mkPolyB x pad (∑ j ∈ Finset.range (r + 1), c.p.coeff j * n ^ j) (n ^ r) n) none
      have hB3_eq :
          Function.update (mkPolyB x pad (∑ j ∈ Finset.range (r + 1), c.p.coeff j * n ^ j) (n ^ r) n)
            kPow [] =
          mkPolyB x pad (∑ j ∈ Finset.range (r + 1), c.p.coeff j * n ^ j) 0 n := by
        funext j
        fin_cases j <;> simp [mkPolyB, empB, kX, kPad, kRem, kPow, kN]
      rw [hB3_eq] at h3
      have hpow_le : (n + 1) ^ r ≤ (n + 1) ^ c.d :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
      have hnr_le : n ^ r ≤ (n + 1) ^ c.d :=
        (Nat.pow_le_pow_left (Nat.le_succ n) r).trans hpow_le
      have hcoeff_le' : c.p.coeff r ≤ c.maxC := c.hcoeff_le iFin
      have hB3pow : (mkPolyB x pad (∑ j ∈ Finset.range (r + 1), c.p.coeff j * n ^ j) (n ^ r) n kPow).length = n ^ r := by
        simp [mkPolyB, kPow, kN]
      rw [hB3pow] at h3
      dsimp only [iFin] at h1 h2
      refine rIn_mono (rIn_trans hprev (rIn_trans (rIn_trans h1 h2) h3)) ?_
      have hm1 : r * (4 * (n + 1) ^ r + 4 * n + 4) ≤ c.d * (4 * (n + 1) ^ c.d + 4 * n + 4) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hm2 : c.p.coeff r * (2 * n ^ r + 2) ≤ c.maxC * (2 * (n + 1) ^ c.d + 2) :=
        Nat.mul_le_mul hcoeff_le' (by omega)
      rw [Nat.succ_mul]
      linarith
  have hl := hterm (c.d + 1) le_rfl
  have hnot : ¬ (c.d + 1 < c.d + 1) := Nat.lt_irrefl _
  simp only [hnot, ↓reduceDIte] at hl
  have heval : ∑ j ∈ Finset.range (c.d + 1), c.p.coeff j * n ^ j = c.p.eval n :=
    (Polynomial.eval_eq_sum_range n).symm
  rw [heval] at hl
  have hclr := c.clear_run kN .polyClearN .loopHead rfl (mkPolyB x pad (c.p.eval n) 0 n) none
  have hclr_eq : Function.update (mkPolyB x pad (c.p.eval n) 0 n) kN [] =
      mkPolyB x pad (c.p.eval n) 0 0 := by
    funext j
    by_cases hj : j = kN
    · subst hj; simp [mkPolyB, kN]
    · simp [mkPolyB, Function.update_of_ne hj]
  rw [hclr_eq] at hclr
  have hlenN : (mkPolyB x pad (c.p.eval n) 0 n kN).length = n := by simp [mkPolyB, kN]
  refine rIn_mono (rIn_trans hl hclr) ?_
  rw [hlenN]
-- Phase 2: Main loop mirroring `checkLoop`

private lemma encX1_run (c : Ctx) (xs : List Bool) (B : Fin 10 → List Bool) (o : Option Bool) (hX : B kX = xs) :
    ∃ t ≤ xs.length + 1,
      (flip bind c.N.step)^[t] (some ⟨some .encX1, (o, c.initR), c.mkStk B c.empR⟩) =
        some ⟨some .encX2, (none, c.initR),
          c.mkStk (Function.update (Function.update (Function.update B kX [])
            kScr2 (xs.reverse ++ B kScr2))
            kScr1 ((delimit (bitEncode xs)).reverse ++ B kScr1)) c.empR⟩ := by
  induction xs generalizing B o with
  | nil =>
    refine rIn_single ?_
    show some (TM2.stepAux (c.prog .encX1) (o, c.initR) (c.mkStk B c.empR)) = _
    simp only [prog, TM2.stepAux, mkStk_inl, mkStk_inr, hX, List.head?_nil, List.tail_nil, upd_inl,
      Option.isSome_none, Bool.cond_false, List.reverse_nil, List.nil_append]
    refine c.mkCfg_eq ?_ rfl
    funext j
    have hdnil : delimit (bitEncode ([] : List Bool)) = [false] := rfl
    by_cases hj1 : j = kScr1
    · subst hj1; simp [hdnil, Function.update_of_ne (by decide : kScr1 ≠ kX)]
    · by_cases hj2 : j = kScr2
      · subst hj2; simp [Function.update_of_ne hj1, Function.update_of_ne (by decide : kScr2 ≠ kX)]
      · by_cases hjX : j = kX
        · subst hjX; simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
        · simp [Function.update_of_ne hj1, Function.update_of_ne hj2, Function.update_of_ne hjX]
  | cons b xs ih =>
    let B' : Fin 10 → List Bool :=
      Function.update (Function.update (Function.update B kX xs)
        kScr2 (b :: B kScr2)) kScr1 (false :: true :: b :: true :: true :: true :: B kScr1)
    have h1 : c.N.step ⟨some .encX1, (o, c.initR), c.mkStk B c.empR⟩ =
        some ⟨some .encX1, (none, c.initR), c.mkStk B' c.empR⟩ := by
      show some (TM2.stepAux (c.prog .encX1) (o, c.initR) (c.mkStk B c.empR)) = _
      simp only [prog, TM2.stepAux, mkStk_inl, mkStk_inr, hX, List.head?_cons, List.tail_cons, upd_inl,
        Option.isSome_some, Bool.cond_true, Option.getD_some,
        Function.update_of_ne (by decide : kScr2 ≠ kX),
        Function.update_of_ne (by decide : kScr1 ≠ kScr2),
        Function.update_of_ne (by decide : kScr1 ≠ kX),
        Function.update_self, Function.update_idem, B']; rfl
    have h2 := ih B' none (by simp [B', Function.update_of_ne (by decide : kX ≠ kScr1),
      Function.update_of_ne (by decide : kX ≠ kScr2)])
    have hB's2 : B' kScr2 = b :: B kScr2 := by
      simp [B', Function.update_of_ne (by decide : kScr2 ≠ kScr1)]
    have hB's1 : B' kScr1 = false :: true :: b :: true :: true :: true :: B kScr1 := by simp [B']
    rw [hB's2, hB's1] at h2
    have hfin :
        Function.update (Function.update (Function.update B' kX [])
          kScr2 (xs.reverse ++ b :: B kScr2))
          kScr1 ((delimit (bitEncode xs)).reverse ++
            false :: true :: b :: true :: true :: true :: B kScr1) =
        Function.update (Function.update (Function.update B kX [])
          kScr2 ((b :: xs).reverse ++ B kScr2))
          kScr1 ((delimit (bitEncode (b :: xs))).reverse ++ B kScr1) := by
      funext j
      by_cases hj1 : j = kScr1
      · subst hj1
        simp only [Function.update_self, delimit_bitEncode_cons, List.reverse_cons,
          List.append_assoc, List.cons_append, List.nil_append]
      · by_cases hj2 : j = kScr2
        · subst hj2
          simp [Function.update_of_ne hj1, List.reverse_cons, List.append_assoc]
        · by_cases hjX : j = kX
          · subst hjX; simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
          · simp [B', Function.update_of_ne hj1, Function.update_of_ne hj2, Function.update_of_ne hjX]
    rw [hfin] at h2
    refine rIn_mono (rIn_trans (rIn_single h1) h2) (by simp only [List.length_cons]; omega)
-- Encode `w` onto `kScr1` while reversing `w` into `kScr2`

private lemma encW1_run (c : Ctx) (ws : List Bool) (B : Fin 10 → List Bool) (o : Option Bool) (hW : B kW = ws) :
    ∃ t ≤ ws.length + 1,
      (flip bind c.N.step)^[t] (some ⟨some .encW1, (o, c.initR), c.mkStk B c.empR⟩) =
        some ⟨some .encW2, (none, c.initR),
          c.mkStk (Function.update (Function.update (Function.update B kW [])
            kScr2 (ws.reverse ++ B kScr2))
            kScr1 ((bitEncode ws).reverse ++ B kScr1)) c.empR⟩ := by
  induction ws generalizing B o with
  | nil =>
    refine rIn_single ?_
    show some (TM2.stepAux (c.prog .encW1) (o, c.initR) (c.mkStk B c.empR)) = _
    simp only [prog, TM2.stepAux, mkStk_inl, mkStk_inr, hW, List.head?_nil, List.tail_nil, upd_inl,
      Option.isSome_none, Bool.cond_false, List.reverse_nil, List.nil_append]
    refine c.mkCfg_eq ?_ rfl
    funext j
    have hnil : bitEncode ([] : List Bool) = [] := rfl
    by_cases hj1 : j = kScr1
    · subst hj1; simp [hnil, Function.update_of_ne (by decide : kScr1 ≠ kW)]
    · by_cases hj2 : j = kScr2
      · subst hj2; simp [Function.update_of_ne hj1, Function.update_of_ne (by decide : kScr2 ≠ kW)]
      · by_cases hjW : j = kW
        · subst hjW; simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
        · simp [Function.update_of_ne hj1, Function.update_of_ne hj2, Function.update_of_ne hjW]
  | cons b ws ih =>
    let B' : Fin 10 → List Bool :=
      Function.update (Function.update (Function.update B kW ws)
        kScr2 (b :: B kScr2)) kScr1 (false :: b :: true :: B kScr1)
    have h1 : c.N.step ⟨some .encW1, (o, c.initR), c.mkStk B c.empR⟩ =
        some ⟨some .encW1, (none, c.initR), c.mkStk B' c.empR⟩ := by
      show some (TM2.stepAux (c.prog .encW1) (o, c.initR) (c.mkStk B c.empR)) = _
      simp only [prog, TM2.stepAux, mkStk_inl, mkStk_inr, hW, List.head?_cons, List.tail_cons, upd_inl,
        Option.isSome_some, Bool.cond_true, Option.getD_some,
        Function.update_of_ne (by decide : kScr2 ≠ kW),
        Function.update_of_ne (by decide : kScr1 ≠ kScr2),
        Function.update_of_ne (by decide : kScr1 ≠ kW),
        Function.update_self, Function.update_idem, B']; rfl
    have h2 := ih B' none (by simp [B', Function.update_of_ne (by decide : kW ≠ kScr1),
      Function.update_of_ne (by decide : kW ≠ kScr2)])
    have hB's2 : B' kScr2 = b :: B kScr2 := by
      simp [B', Function.update_of_ne (by decide : kScr2 ≠ kScr1)]
    have hB's1 : B' kScr1 = false :: b :: true :: B kScr1 := by simp [B']
    rw [hB's2, hB's1] at h2
    have hfin :
        Function.update (Function.update (Function.update B' kW [])
          kScr2 (ws.reverse ++ b :: B kScr2))
          kScr1 ((bitEncode ws).reverse ++ false :: b :: true :: B kScr1) =
        Function.update (Function.update (Function.update B kW [])
          kScr2 ((b :: ws).reverse ++ B kScr2))
          kScr1 ((bitEncode (b :: ws)).reverse ++ B kScr1) := by
      funext j
      by_cases hj1 : j = kScr1
      · subst hj1
        simp only [Function.update_self, bitEncode_cons, List.reverse_cons,
          List.append_assoc, List.cons_append, List.nil_append]
      · by_cases hj2 : j = kScr2
        · subst hj2
          simp [Function.update_of_ne hj1, List.reverse_cons, List.append_assoc]
        · by_cases hjW : j = kW
          · subst hjW; simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
          · simp [B', Function.update_of_ne hj1, Function.update_of_ne hj2, Function.update_of_ne hjW]
    rw [hfin] at h2
    refine rIn_mono (rIn_trans (rIn_single h1) h2) (by simp only [List.length_cons]; omega)
-- Load `kScr1` (reversed) into `Sum.inr c.eR.k₀`

private lemma loadR_run (c : Ctx) (s : List Bool) (B : Fin 10 → List Bool) (acc : List (c.eR.Γ c.eR.k₀)) (o : Option Bool)
    (hS : B kScr1 = s) :
    ∃ t ≤ s.length + 1,
      (flip bind c.N.step)^[t]
        (some ⟨some .loadR, (o, c.initR), c.mkStk B (Function.update c.empR c.eR.k₀ acc)⟩) =
        some (c.liftCfg (Function.update B kScr1 [])
          ⟨some c.eR.main, c.initR,
            Function.update c.empR c.eR.k₀ ((s.map c.M.inputAlphabet.symm).reverse ++ acc)⟩) := by
  induction s generalizing B acc o with
  | nil =>
    refine rIn_single ?_
    show some (TM2.stepAux (c.prog .loadR) (o, c.initR) _) = _
    simp only [prog, TM2.stepAux, mkStk_inl, mkStk_inr, hS, List.head?_nil, List.tail_nil, upd_inl,
      Option.isSome_none, Bool.cond_false, List.map_nil, List.reverse_nil, List.nil_append,
      liftCfg]; rfl
  | cons b s ih =>
    have h1 : c.N.step ⟨some .loadR, (o, c.initR), c.mkStk B (Function.update c.empR c.eR.k₀ acc)⟩ =
        some ⟨some .loadR, (none, c.initR),
          c.mkStk (Function.update B kScr1 s)
            (Function.update c.empR c.eR.k₀ (c.M.inputAlphabet.symm b :: acc))⟩ := by
      show some (TM2.stepAux (c.prog .loadR) (o, c.initR) _) = _
      simp only [prog, TM2.stepAux, mkStk_inl, mkStk_inr, hS, List.head?_cons, List.tail_cons, upd_inl,
        Option.isSome_some, Bool.cond_true, Option.getD_some, upd_inr, Function.update_self,
        Function.update_idem]; rfl
    have h2 := ih (Function.update B kScr1 s) (c.M.inputAlphabet.symm b :: acc) none
      (Function.update_self kScr1 s B)
    rw [Function.update_idem] at h2
    have hrev : ((b :: s).map c.M.inputAlphabet.symm).reverse ++ acc =
        (s.map c.M.inputAlphabet.symm).reverse ++ c.M.inputAlphabet.symm b :: acc := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev]
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp only [List.length_cons]; omega)
-- Increment `w` via `incW` + `unwindW`

private lemma incW_run (c : Ctx) (x : List Bool) (budget rem : ℕ) (w : List Bool) (k : ℕ) :
    match incWord w with
    | (w', false) =>
      ∃ t ≤ 2 * w.length + k + 2,
        (flip bind c.N.step)^[t]
          (some ⟨some .incW, (none, c.initR),
            c.mkStk (Function.update (mkLoopB x budget rem w) kScr1 (List.replicate k false)) c.empR⟩) =
          some ⟨some .loopHead, (none, c.initR),
            c.mkStk (mkLoopB x budget rem (List.replicate k false ++ w')) c.empR⟩
    | (w', true) =>
      match rem with
      | 0 =>
        ∃ t ≤ w.length + 1,
          (flip bind c.N.step)^[t]
            (some ⟨some .incW, (none, c.initR),
              c.mkStk (Function.update (mkLoopB x budget 0 w) kScr1 (List.replicate k false)) c.empR⟩) =
            some ⟨some .emitXClrPad, (none, c.initR),
              c.mkStk (Function.update (mkLoopB x budget 0 []) kScr1 (List.replicate (w.length + k) false)) c.empR⟩
      | rem' + 1 =>
        ∃ t ≤ 2 * w.length + k + 2,
          (flip bind c.N.step)^[t]
            (some ⟨some .incW, (none, c.initR),
              c.mkStk (Function.update (mkLoopB x budget (rem' + 1) w) kScr1 (List.replicate k false)) c.empR⟩) =
            some ⟨some .loopHead, (none, c.initR),
              c.mkStk (mkLoopB x budget rem' (List.replicate k false ++ w')) c.empR⟩ := by
  induction w generalizing k with
  | nil =>
    simp only [incWord]
    cases rem with
    | zero =>
      refine rIn_single ?_
      show some (TM2.stepAux (c.prog .incW) (none, c.initR) _) = _
      have hW : (Function.update (mkLoopB x budget 0 []) kScr1 (List.replicate k false)) kW = [] := by
        simp [mkLoopB, kW, kScr1]
      have hR0 : (Function.update (mkLoopB x budget 0 []) kScr1 (List.replicate k false)) kRem = [] := by
        simp [mkLoopB, kRem, kScr1, kW]
      simp only [prog, TM2.stepAux, mkStk_inl, mkStk_inr, hW, List.head?_nil, List.tail_nil, upd_inl,
        Option.isSome_none, Bool.cond_false, Function.update_of_ne (by decide : kRem ≠ kW),
        hR0, List.length_nil, zero_add]
      refine c.mkCfg_eq ?_ rfl
      funext j
      by_cases hjR : j = kRem
      · subst hjR; simp [mkLoopB, kRem, kScr1, kW]
      · by_cases hjW : j = kW
        · subst hjW; simp [Function.update_of_ne hjR, mkLoopB, kW, kScr1]
        · simp [Function.update_of_ne hjR, Function.update_of_ne hjW]
    | succ rem' =>
      let B0 := Function.update (mkLoopB x budget (rem' + 1) []) kScr1 (List.replicate k false)
      let B1 := Function.update (mkLoopB x budget rem' [false]) kScr1 (List.replicate k false)
      have h1 : c.N.step ⟨some .incW, (none, c.initR), c.mkStk B0 c.empR⟩ =
          some ⟨some .unwindW, (none, c.initR), c.mkStk B1 c.empR⟩ := by
        show some (TM2.stepAux (c.prog .incW) (none, c.initR) (c.mkStk B0 c.empR)) = _
        have hW : B0 kW = [] := by simp [B0, mkLoopB, kW, kScr1]
        have hRr : B0 kRem = false :: List.replicate rem' false := by
          simp [B0, mkLoopB, kRem, kScr1, kW, List.replicate_succ]
        simp only [prog, TM2.stepAux, mkStk_inl, mkStk_inr, hW, List.head?_nil, List.tail_nil, upd_inl,
          Option.isSome_none, Bool.cond_false, Function.update_of_ne (by decide : kRem ≠ kW),
          hRr, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
          Function.update_of_ne (by decide : kW ≠ kRem), Function.update_self]
        refine c.mkCfg_eq ?_ rfl
        funext j
        fin_cases j <;> simp [B0, B1, mkLoopB, empB, kX, kPad, kRem, kW, kScr1]
      have h2 := c.move_run kScr1 kW (by decide) .unwindW .loopHead rfl B1 none
      have hB1s : B1 kScr1 = List.replicate k false := by simp [B1]
      have hB2_eq :
          Function.update (Function.update B1 kScr1 []) kW ((B1 kScr1).reverse ++ B1 kW) =
          mkLoopB x budget rem' (List.replicate k false ++ [false]) := by
        funext j
        fin_cases j <;> simp [B1, hB1s, rep_rev, mkLoopB, empB, kX, kPad, kRem, kW, kScr1]
      rw [hB2_eq] at h2
      refine rIn_mono (rIn_trans (rIn_single h1) h2) ?_
      rw [hB1s, List.length_replicate, List.length_nil]
      omega
  | cons b t ih =>
    cases b with
    | false =>
      simp only [incWord]
      let B0 := Function.update (mkLoopB x budget rem (false :: t)) kScr1 (List.replicate k false)
      let B1 := Function.update (mkLoopB x budget rem (true :: t)) kScr1 (List.replicate k false)
      have h1 : c.N.step ⟨some .incW, (none, c.initR), c.mkStk B0 c.empR⟩ =
          some ⟨some .unwindW, (none, c.initR), c.mkStk B1 c.empR⟩ := by
        show some (TM2.stepAux (c.prog .incW) (none, c.initR) (c.mkStk B0 c.empR)) = _
        have hW : B0 kW = false :: t := by simp [B0, mkLoopB, kW, kScr1]
        simp only [prog, TM2.stepAux, mkStk_inl, mkStk_inr, hW, List.head?_cons, List.tail_cons, upd_inl,
          Option.isSome_some, Bool.cond_true, beq_iff_eq, Option.some.injEq, Bool.false_eq_true,
          Bool.cond_false, Function.update_self, Function.update_idem]
        refine c.mkCfg_eq ?_ rfl
        funext j
        fin_cases j <;> simp [B0, B1, mkLoopB, empB, kX, kPad, kRem, kW, kScr1]
      have h2 := c.move_run kScr1 kW (by decide) .unwindW .loopHead rfl B1 none
      have hB1s : B1 kScr1 = List.replicate k false := by simp [B1]
      have hB2_eq :
          Function.update (Function.update B1 kScr1 []) kW ((B1 kScr1).reverse ++ B1 kW) =
          mkLoopB x budget rem (List.replicate k false ++ true :: t) := by
        funext j
        fin_cases j <;> simp [B1, hB1s, rep_rev, mkLoopB, empB, kX, kPad, kRem, kW, kScr1]
      rw [hB2_eq] at h2
      refine rIn_mono (rIn_trans (rIn_single h1) h2) ?_
      rw [hB1s, List.length_replicate, List.length_cons]
      omega
    | true =>
      let B0 := Function.update (mkLoopB x budget rem (true :: t)) kScr1 (List.replicate k false)
      let B1 := Function.update (mkLoopB x budget rem t) kScr1 (List.replicate (k + 1) false)
      have h1 : c.N.step ⟨some .incW, (none, c.initR), c.mkStk B0 c.empR⟩ =
          some ⟨some .incW, (none, c.initR), c.mkStk B1 c.empR⟩ := by
        show some (TM2.stepAux (c.prog .incW) (none, c.initR) (c.mkStk B0 c.empR)) = _
        have hW : B0 kW = true :: t := by simp [B0, mkLoopB, kW, kScr1]
        have hS : B0 kScr1 = List.replicate k false := by simp [B0]
        simp only [prog, TM2.stepAux, mkStk_inl, mkStk_inr, hW, List.head?_cons, List.tail_cons, upd_inl,
          Option.isSome_some, Bool.cond_true, beq_self_eq_true,
          Function.update_of_ne (by decide : kScr1 ≠ kW), hS]
        refine c.mkCfg_eq ?_ rfl
        funext j
        by_cases hjS : j = kScr1
        · subst hjS; simp [B1, List.replicate_succ]
        · by_cases hjW : j = kW
          · subst hjW; simp [B1, Function.update_of_ne hjS, mkLoopB, kW, kScr1]
          · simp [B0, B1, mkLoopB, Function.update_of_ne hjS, Function.update_of_ne hjW]
      have hrec := ih (k + 1)
      simp only [incWord]
      cases hinc : incWord t with
      | mk r₁ r₂ =>
        rw [hinc] at hrec
        cases r₂ with
        | false =>
          dsimp only at hrec
          have happ : List.replicate (k + 1) false ++ r₁ = List.replicate k false ++ false :: r₁ := by
            rw [List.replicate_succ', List.append_assoc, List.singleton_append]
          rw [happ] at hrec
          refine rIn_mono (rIn_trans (rIn_single h1) hrec) ?_
          simp only [List.length_cons]
          omega
        | true =>
          cases rem with
          | zero =>
            have hadd : t.length + (k + 1) = (true :: t).length + k := by
              simp only [List.length_cons]; omega
            rw [hadd] at hrec
            refine rIn_mono (rIn_trans (rIn_single h1) hrec) ?_
            simp only [List.length_cons]
            omega
          | succ rem' =>
            dsimp only at hrec
            have happ : List.replicate (k + 1) false ++ r₁ = List.replicate k false ++ false :: r₁ := by
              rw [List.replicate_succ', List.append_assoc, List.singleton_append]
            rw [happ] at hrec
            refine rIn_mono (rIn_trans (rIn_single h1) hrec) ?_
            simp only [List.length_cons]
            omega
-- Main loop run by induction on `budget`, with uniform bound using `w.length + rem = M_len`

private lemma loop_run (c : Ctx) (x : List Bool) (M_len : ℕ) (budget rem : ℕ) (w : List Bool)
    (hinv : w.length + rem = M_len) :
    ∃ t ≤ budget * c.loopIterBound x.length M_len + (5 * x.length + budget + 2 * M_len + 20),
      (flip bind c.N.step)^[t]
        (some ⟨some .loopHead, (none, c.initR), c.mkStk (mkLoopB x budget rem w) c.empR⟩) =
        some (haltList c.N (bitEncode (if checkLoop c.R x budget rem w then x else c.a))) := by
  induction budget generalizing rem w with
  | zero =>
    simp only [checkLoop, Bool.false_eq_true, ↓reduceIte]
    have h1 : c.N.step ⟨some .loopHead, (none, c.initR), c.mkStk (mkLoopB x 0 rem w) c.empR⟩ =
        some ⟨some (.emitA 0), (none, c.initR), c.mkStk (mkLoopB x 0 rem w) c.empR⟩ := by
      show some (TM2.stepAux (c.prog .loopHead) (none, c.initR) _) = _
      have hP : mkLoopB x 0 rem w kPad = [] := by simp [mkLoopB, kPad, kW, kRem]
      simp only [prog, TM2.stepAux, mkStk_inl, mkStk_inr, hP, List.head?_nil, List.tail_nil, upd_inl,
        Option.isSome_none, Bool.cond_false]
      refine c.mkCfg_eq ?_ rfl
      exact Function.update_eq_self_iff.mpr hP.symm
    have h2 := c.emitA_run (mkLoopB x 0 rem w) none
    refine rIn_mono (rIn_trans (rIn_single h1) h2) ?_
    have hsum : (∑ j : Fin 10, ((mkLoopB x 0 rem w j).length + 1)) ≤
        x.length + M_len + 10 := by
      have hle : ∀ j : Fin 10, (mkLoopB x 0 rem w j).length ≤
          (if j = kX then x.length else if j = kRem then rem else if j = kW then w.length else 0) := by
        intro j
        fin_cases j <;> simp [mkLoopB, empB, kX, kPad, kRem, kW]
      calc ∑ j : Fin 10, ((mkLoopB x 0 rem w j).length + 1)
          ≤ ∑ j : Fin 10, ((if j = kX then x.length else if j = kRem then rem else if j = kW then w.length else 0) + 1) :=
            Finset.sum_le_sum fun j _ => Nat.add_le_add_right (hle j) 1
        _ = x.length + rem + w.length + 10 := by
            simp [Fin.sum_univ_succ, kX, kRem, kW]
            omega
        _ = x.length + M_len + 10 := by omega
    omega
  | succ b ih =>
    -- Step 1: pop budget
    have hpop : c.N.step ⟨some .loopHead, (none, c.initR), c.mkStk (mkLoopB x (b + 1) rem w) c.empR⟩ =
        some ⟨some .encX1, (none, c.initR), c.mkStk (mkLoopB x b rem w) c.empR⟩ := by
      show some (TM2.stepAux (c.prog .loopHead) (none, c.initR) _) = _
      have hP : mkLoopB x (b + 1) rem w kPad = false :: List.replicate b false := by
        simp [mkLoopB, kPad, kW, kRem, List.replicate_succ]
      simp only [prog, TM2.stepAux, mkStk_inl, mkStk_inr, hP, List.head?_cons, List.tail_cons, upd_inl,
        Option.isSome_some, Bool.cond_true]
      refine c.mkCfg_eq ?_ rfl
      funext j
      fin_cases j <;> simp [mkLoopB, empB, kX, kPad, kRem, kW]
    let Bl := mkLoopB x b rem w
    -- Step 2: encode x, restore x, encode w, restore w, loadR
    have heX1 := c.encX1_run x Bl none (by simp [Bl, mkLoopB, kX, kPad, kRem, kW])
    let B1 : Fin 10 → List Bool :=
      Function.update (Function.update (Function.update Bl kX [])
        kScr2 (x.reverse ++ Bl kScr2)) kScr1 ((delimit (bitEncode x)).reverse ++ Bl kScr1)
    have heX2 := c.move_run kScr2 kX (by decide) .encX2 .encW1 rfl B1 none
    have hB1_s2 : B1 kScr2 = x.reverse := by
      have hls2 : Bl kScr2 = [] := by simp [Bl, mkLoopB, empB, kScr2, kW, kRem, kPad, kX]
      simp [B1, Function.update_of_ne (by decide : kScr2 ≠ kScr1), hls2]
    have hB2_eq :
        Function.update (Function.update B1 kScr2 []) kX ((B1 kScr2).reverse ++ B1 kX) =
        Function.update Bl kScr1 (delimit (bitEncode x)).reverse := by
      funext j
      have hls1 : Bl kScr1 = [] := by simp [Bl, mkLoopB, empB, kScr1, kW, kRem, kPad, kX]
      have hB1x : B1 kX = [] := by
        simp [B1, Function.update_of_ne (by decide : kX ≠ kScr1),
          Function.update_of_ne (by decide : kX ≠ kScr2)]
      by_cases hjX : j = kX
      · subst hjX; simp [hB1_s2, hB1x, Bl, mkLoopB, kX, kPad, kRem, kW,
          Function.update_of_ne (by decide : kX ≠ kScr1)]
      · by_cases hj2 : j = kScr2
        · subst hj2; simp [Function.update_of_ne hjX, Bl, mkLoopB, empB, kScr2, kScr1, kW, kRem, kPad, kX]
        · by_cases hj1 : j = kScr1
          · subst hj1; simp [B1, Function.update_of_ne hjX, Function.update_of_ne hj2, hls1]
          · simp [B1, Function.update_of_ne hjX, Function.update_of_ne hj2, Function.update_of_ne hj1]
    rw [hB2_eq] at heX2
    let B2 := Function.update Bl kScr1 (delimit (bitEncode x)).reverse
    have heW1 := c.encW1_run w B2 none (by simp [B2, Bl, mkLoopB, kW, kScr1])
    let B3 : Fin 10 → List Bool :=
      Function.update (Function.update (Function.update B2 kW [])
        kScr2 (w.reverse ++ B2 kScr2)) kScr1 ((bitEncode w).reverse ++ B2 kScr1)
    have heW2 := c.move_run kScr2 kW (by decide) .encW2 .loadR rfl B3 none
    have hB3_s2 : B3 kScr2 = w.reverse := by
      have h2s2 : B2 kScr2 = [] := by simp [B2, Bl, mkLoopB, empB, kScr2, kScr1, kW, kRem, kPad, kX]
      simp [B3, Function.update_of_ne (by decide : kScr2 ≠ kScr1), h2s2]
    have hB4_eq :
        Function.update (Function.update B3 kScr2 []) kW ((B3 kScr2).reverse ++ B3 kW) =
        Function.update Bl kScr1 (bitEncode (x, w)).reverse := by
      funext j
      have hB3w : B3 kW = [] := by
        simp [B3, Function.update_of_ne (by decide : kW ≠ kScr1),
          Function.update_of_ne (by decide : kW ≠ kScr2)]
      have hB2s1 : B2 kScr1 = (delimit (bitEncode x)).reverse := by simp [B2]
      by_cases hjW : j = kW
      · subst hjW; simp [hB3_s2, hB3w, Bl, mkLoopB, kW, Function.update_of_ne (by decide : kW ≠ kScr1)]
      · by_cases hj2 : j = kScr2
        · subst hj2; simp [Function.update_of_ne hjW, Bl, mkLoopB, empB, kScr2, kScr1, kW, kRem, kPad, kX]
        · by_cases hj1 : j = kScr1
          · subst hj1
            have hp : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
            simp [B3, Function.update_of_ne hjW, Function.update_of_ne hj2, hB2s1, hp,
              List.reverse_append]
          · simp [B3, B2, Function.update_of_ne hjW, Function.update_of_ne hj2, Function.update_of_ne hj1]
    rw [hB4_eq] at heW2
    let B4 := Function.update Bl kScr1 (bitEncode (x, w)).reverse
    have hload := c.loadR_run (bitEncode (x, w)).reverse B4 [] none (by simp [B4])
    have hupd_empR : Function.update c.empR c.eR.k₀ [] = c.empR := by
      funext k; by_cases hk : k = c.eR.k₀ <;> simp [hk, empR]
    have hB4_clr : Function.update B4 kScr1 [] = Bl := by
      funext j
      by_cases hj : j = kScr1
      · subst hj; simp [Bl, mkLoopB, empB, kScr1, kW, kRem, kPad, kX]
      · simp [B4, Function.update_of_ne hj]
    have hrev_map : ((bitEncode (x, w)).reverse.map c.M.inputAlphabet.symm).reverse ++ [] =
        List.map c.M.inputAlphabet.invFun (bitEncode (x, w)) := by
      simp [List.map_reverse]
    have hinitR :
        (⟨some c.eR.main, c.initR,
          Function.update c.empR c.eR.k₀ (List.map c.M.inputAlphabet.invFun (bitEncode (x, w)))⟩ : c.eR.Cfg) =
        initList c.eR (List.map c.M.inputAlphabet.invFun (bitEncode (x, w))) := by
      simp only [initList]
      congr 1
      funext k
      by_cases hk : k = c.eR.k₀
      · subst hk; simp [empR]
      · simp [hk, empR]
    rw [hupd_empR, hB4_clr, hrev_map, hinitR] at hload
    -- Step 3: embedded `c.eR` execution
    obtain ⟨⟨n_sub, hn_sub⟩, hle_sub⟩ := c.M.outputsFun (x, w)
    have hsub : ∃ t ≤ c.M.time.eval (bitEncode (x, w)).length,
        (flip bind c.N.step)^[t]
          (some (c.liftCfg Bl (initList c.eR (List.map c.M.inputAlphabet.invFun (bitEncode (x, w)))))) =
          some ⟨some .readR, (none, c.initR),
            c.mkStk Bl (Function.update c.empR c.eR.k₁ [c.M.outputAlphabet.symm (c.R (x, w))])⟩ := by
      refine ⟨n_sub, hle_sub, ?_⟩
      have hlift := c.iterate_lift Bl n_sub _ _ hn_sub
      have hhalt_eq :
          c.liftCfg Bl (haltList c.eR (List.map c.M.outputAlphabet.invFun (bitEncode (c.R (x, w))))) =
          ⟨some .readR, (none, c.initR),
            c.mkStk Bl (Function.update c.empR c.eR.k₁ [c.M.outputAlphabet.symm (c.R (x, w))])⟩ := by
        have hbenc : bitEncode (c.R (x, w)) = [c.R (x, w)] := rfl
        simp only [liftCfg, haltList, hbenc, List.map_cons, List.map_nil]
        refine c.mkCfg_eq' rfl ?_
        funext k
        by_cases hk : k = c.eR.k₁
        · subst hk; simp [empR]
        · simp [hk, empR]
      rwa [← hhalt_eq]
    -- Combine prefix up to `readR`
    have hprefix := rIn_trans (rIn_trans (rIn_trans (rIn_trans (rIn_trans (rIn_trans
      (rIn_single hpop) heX1) heX2) heW1) heW2) hload) hsub
    have hpref_len :
        1 + (x.length + 1) + ((B1 kScr2).length + 1) + (w.length + 1) + ((B3 kScr2).length + 1) +
          ((bitEncode (x, w)).reverse.length + 1) + c.M.time.eval (bitEncode (x, w)).length ≤
        8 * x.length + 5 * M_len + 8 + c.M.time.eval (6 * x.length + 3 * M_len + 1) := by
      rw [hB1_s2, hB3_s2, List.length_reverse, List.length_reverse, List.length_reverse,
        bitEncode_pair_len]
      have htm := eval_mono c.M.time (show 6 * x.length + 3 * w.length + 1 ≤ 6 * x.length + 3 * M_len + 1 by omega)
      omega
    -- Step 4: readR and branch on `c.R (x, w)`
    simp only [checkLoop]
    by_cases hR : c.R (x, w) = true
    · simp only [hR, ↓reduceIte]
      have hread : c.N.step ⟨some .readR, (none, c.initR),
          c.mkStk Bl (Function.update c.empR c.eR.k₁ [c.M.outputAlphabet.symm true])⟩ =
          some ⟨some (.emitA 0), (none, c.initR), c.mkStk Bl c.empR⟩ := by
        show some (TM2.stepAux (c.prog .readR) (none, c.initR) _) = _
        have hpop_emp : Function.update (Function.update c.empR c.eR.k₁ [c.M.outputAlphabet.symm true])
            c.eR.k₁ [] = c.empR := by
          funext k; by_cases hk : k = c.eR.k₁ <;> simp [hk, empR]
        simp only [prog, TM2.stepAux, mkStk_inl, mkStk_inr, Function.update_self, List.head?_cons,
          List.tail_cons, upd_inr, hpop_emp, Option.map_some, Equiv.apply_symm_apply,
          beq_self_eq_true, Bool.cond_true]; rfl
      rw [hR] at hprefix
      have hemit := c.emitA_run Bl none
      refine rIn_mono (rIn_trans (rIn_trans hprefix (rIn_single hread)) hemit) ?_
      have hsum : (∑ j : Fin 10, ((Bl j).length + 1)) ≤ x.length + b + M_len + 10 := by
        have hle : ∀ j : Fin 10, (Bl j).length ≤
            (if j = kX then x.length else if j = kPad then b else if j = kRem then rem else if j = kW then w.length else 0) := by
          intro j
          fin_cases j <;> simp [Bl, mkLoopB, empB, kX, kPad, kRem, kW]
        calc ∑ j : Fin 10, ((Bl j).length + 1)
            ≤ ∑ j : Fin 10, ((if j = kX then x.length else if j = kPad then b else if j = kRem then rem else if j = kW then w.length else 0) + 1) :=
              Finset.sum_le_sum fun j _ => Nat.add_le_add_right (hle j) 1
          _ = x.length + b + rem + w.length + 10 := by
              simp [Fin.sum_univ_succ, kX, kPad, kRem, kW]
              omega
          _ = x.length + b + M_len + 10 := by omega
      dsimp only [loopIterBound]
      rw [Nat.succ_mul]
      omega
    · have hRf : c.R (x, w) = false := Bool.eq_false_iff.mpr hR
      simp only [hRf, Bool.false_eq_true, ↓reduceIte]
      have hread : c.N.step ⟨some .readR, (none, c.initR),
          c.mkStk Bl (Function.update c.empR c.eR.k₁ [c.M.outputAlphabet.symm false])⟩ =
          some ⟨some .incW, (none, c.initR), c.mkStk Bl c.empR⟩ := by
        show some (TM2.stepAux (c.prog .readR) (none, c.initR) _) = _
        have hpop_emp : Function.update (Function.update c.empR c.eR.k₁ [c.M.outputAlphabet.symm false])
            c.eR.k₁ [] = c.empR := by
          funext k; by_cases hk : k = c.eR.k₁ <;> simp [hk, empR]
        simp only [prog, TM2.stepAux, mkStk_inl, mkStk_inr, Function.update_self, List.head?_cons,
          List.tail_cons, upd_inr, hpop_emp, Option.map_some, Equiv.apply_symm_apply,
          beq_iff_eq, Option.some.injEq, Bool.false_eq_true, Bool.cond_false]; rfl
      rw [hRf] at hprefix
      have hBl_s1 : Function.update Bl kScr1 (List.replicate 0 false) = Bl := by
        funext j
        by_cases hj : j = kScr1
        · subst hj; simp [Bl, mkLoopB, empB, kScr1, kW, kRem, kPad, kX]
        · simp [Function.update_of_ne hj]
      have hinc_run := c.incW_run x b rem w 0
      cases hinc : incWord w with
      | mk w' carry =>
        rw [hinc] at hinc_run
        cases carry with
        | false =>
          dsimp only at hinc_run
          rw [hBl_s1, List.replicate_zero, List.nil_append] at hinc_run
          obtain ⟨hlen, _⟩ := incWord_false_spec hinc
          have hrec := ih rem w' (by omega)
          refine rIn_mono (rIn_trans (rIn_trans (rIn_trans hprefix (rIn_single hread)) hinc_run) hrec) ?_
          dsimp only [loopIterBound]
          rw [Nat.succ_mul]
          linarith
        | true =>
          obtain ⟨hw', _⟩ := incWord_true_spec hinc
          cases rem with
          | zero =>
            simp only [↓reduceIte]
            dsimp only at hinc_run
            rw [hBl_s1, add_zero] at hinc_run
            let Bx0 := Function.update (mkLoopB x b 0 []) kScr1 (List.replicate w.length false)
            have hcP := c.clear_run kPad .emitXClrPad .emitXClrScr rfl Bx0 none
            let Bx1 := Function.update Bx0 kPad []
            have hcS := c.clear_run kScr1 .emitXClrScr .emitXEnc rfl Bx1 none
            have hBx2_eq : Function.update Bx1 kScr1 [] = Function.update empB kX x := by
              funext j
              fin_cases j <;> simp [Bx1, Bx0, mkLoopB, empB, kX, kPad, kRem, kW, kScr1]
            rw [hBx2_eq] at hcS
            have heE := c.emitXEnc_run x (Function.update empB kX x) none (by simp)
            have hBx3_eq : Function.update (Function.update (Function.update empB kX x) kX [])
                kScr1 ((bitEncode x).reverse ++ (Function.update empB kX x) kScr1) =
                Function.update empB kScr1 (bitEncode x).reverse := by
              funext j
              fin_cases j <;> simp [empB, kScr1, kX]
            rw [hBx3_eq] at heE
            have heR := c.emitXRev_run (bitEncode x).reverse
              (Function.update empB kScr1 (bitEncode x).reverse) none (by simp)
            have hhalt_x :
                (⟨none, (none, c.initR),
                  c.mkStk (Function.update (Function.update (Function.update empB kScr1 (bitEncode x).reverse)
                    kScr1 []) kIO ((bitEncode x).reverse.reverse ++
                      (Function.update empB kScr1 (bitEncode x).reverse) kIO)) c.empR⟩ : c.N.Cfg) =
                haltList c.N (bitEncode x) := by
              rw [c.haltList_N]
              refine c.mkCfg_eq' ?_ rfl
              funext j
              by_cases hj0 : j = kIO
              · subst hj0; simp [empB, kIO, kScr1]
              · by_cases hj1 : j = kScr1
                · subst hj1; simp [Function.update_of_ne hj0, empB]
                · simp [Function.update_of_ne hj0, Function.update_of_ne hj1]
            rw [hhalt_x] at heR
            have hBx0_p : (Bx0 kPad).length = b := by
              simp [Bx0, mkLoopB, kPad, kScr1, kW, kRem]
            have hBx1_s : (Bx1 kScr1).length = w.length := by
              simp [Bx1, Bx0, kScr1, kPad]
            have hrev_x : (bitEncode x).reverse.length = 3 * x.length := by
              rw [List.length_reverse, OMA.R_ComplexityTheory_NP_ne_coNP_R1.word_encoding_length]
            rw [hBx0_p] at hcP
            rw [hBx1_s] at hcS
            rw [hrev_x] at heR
            refine rIn_mono (rIn_trans (rIn_trans (rIn_trans (rIn_trans (rIn_trans
              (rIn_trans (rIn_mono hprefix hpref_len) (rIn_single hread)) hinc_run) hcP) hcS) heE) heR) ?_
            dsimp only [loopIterBound]
            rw [Nat.succ_mul b]
            omega
          | succ rem' =>
            dsimp only at hinc_run
            rw [hBl_s1, List.replicate_zero, List.nil_append] at hinc_run
            have hw'len : w'.length = w.length + 1 := by rw [hw', List.length_replicate]
            have hrec := ih rem' w' (by omega)
            refine rIn_mono (rIn_trans (rIn_trans (rIn_trans hprefix (rIn_single hread)) hinc_run) hrec) ?_
            dsimp only [loopIterBound]
            rw [Nat.succ_mul]
            linarith
-- Assemble the overall polynomial time bound `P_time : Polynomial ℕ`

private lemma build (c : Ctx) : IsPolyTime (baselineSys c.p c.R c.a) := by
  let polyP : Polynomial ℕ :=
    Polynomial.C (c.d + 1) * (Polynomial.C c.d * (4 * (Polynomial.X + 1) ^ c.d + 4 * Polynomial.X + 4) +
      Polynomial.C c.maxC * (2 * (Polynomial.X + 1) ^ c.d + 2) + (Polynomial.X + 1) ^ c.d + 5) +
      (Polynomial.X + 1)
  let iterP : Polynomial ℕ :=
    8 * Polynomial.X + 7 * c.p + 16 + c.M.time.comp (6 * Polynomial.X + 3 * c.p + 1)
  let P_time : Polynomial ℕ :=
    (3 * Polynomial.X + 20) + polyP + Polynomial.X * iterP + (6 * Polynomial.X + 2 * c.p + 30)
  refine ⟨{ tm := c.N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := P_time
            outputsFun := fun v => ?_ }⟩
  have hin : List.map (Equiv.refl Bool : c.N.Γ c.N.k₀ ≃ Bool).invFun
      ((BitstringEncoding.toEncoding (α := List Bool)).encode v) = bitEncode v :=
    List.map_id (bitEncode v)
  have hout : List.map (Equiv.refl Bool : c.N.Γ c.N.k₁ ≃ Bool).invFun
      ((BitstringEncoding.toEncoding (α := List Bool)).encode (baselineSys c.p c.R c.a v)) =
      bitEncode (baselineSys c.p c.R c.a v) :=
    List.map_id (bitEncode (baselineSys c.p c.R c.a v))
  let L_tot : ℕ := (bitEncode v).length
  have hv_le_L : v.length ≤ L_tot := by
    dsimp only [L_tot]
    rw [OMA.R_ComplexityTheory_NP_ne_coNP_R1.word_encoding_length]
    omega
  have hrun : ∃ t ≤ P_time.eval L_tot,
      (flip bind c.N.step)^[t] (some (initList c.N (bitEncode v))) =
        some (haltList c.N (bitEncode (baselineSys c.p c.R c.a v))) := by
    rw [c.initList_N]
    have hparse := c.parse_run v [] (Function.update empB kIO (bitEncode v))
      (by simp) (by simp [empB, kScr1, kIO]) (by simp [empB, kN, kIO])
      (fun j hI _ _ => by simp [Function.update_of_ne hI, empB])
    unfold baselineSys
    cases hu : undelimit v with
    | none =>
      rw [hu] at hparse
      refine rIn_mono hparse ?_
      dsimp only [P_time]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
        List.length_nil, add_zero]
      omega
    | some pair =>
      rcases pair with ⟨x, pad⟩
      rw [hu] at hparse
      have hlen_sum := undelimit_length_le hu
      have hx_le : x.length ≤ L_tot := by omega
      have hpad_le : pad.length ≤ L_tot := by omega
      have hB_poly_eq :
          Function.update (Function.update (Function.update empB kX (([] : List Bool).reverse ++ x))
            kPad (List.replicate pad.length false))
            kN (List.replicate (([] : List Bool).length + x.length) false) =
          mkPolyB x (List.replicate pad.length false) 0 0 x.length := by
        funext j
        fin_cases j <;> simp [mkPolyB, empB, kX, kPad, kRem, kPow, kN]
      dsimp only at hparse
      rw [hB_poly_eq] at hparse
      have hpoly := c.poly_all x (List.replicate pad.length false)
      have hB_loop_eq :
          mkPolyB x (List.replicate pad.length false) (c.p.eval x.length) 0 0 =
          mkLoopB x pad.length (c.p.eval x.length) [] := by
        funext j
        fin_cases j <;> simp [mkPolyB, mkLoopB, empB, kX, kPad, kRem, kPow, kN, kW]
      rw [hB_loop_eq] at hpoly
      have hloop := c.loop_run x (c.p.eval x.length) pad.length (c.p.eval x.length) [] (by simp)
      refine rIn_mono (rIn_trans (rIn_trans hparse hpoly) hloop) ?_
      have hpoly_le : c.polyStepBound x.length ≤ polyP.eval L_tot := by
        have h1 : c.polyStepBound x.length = polyP.eval x.length := by
          dsimp only [polyStepBound, polyP]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
        rw [h1]
        exact eval_mono polyP hx_le
      have hiter_le : c.loopIterBound x.length (c.p.eval x.length) ≤ iterP.eval L_tot := by
        have h1 : c.loopIterBound x.length (c.p.eval x.length) = iterP.eval x.length := by
          dsimp only [loopIterBound, iterP]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
            Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
        rw [h1]
        exact eval_mono iterP hx_le
      have hp_le : c.p.eval x.length ≤ c.p.eval L_tot := eval_mono c.p hx_le
      have hmul_le : pad.length * c.loopIterBound x.length (c.p.eval x.length) ≤
          L_tot * iterP.eval L_tot := Nat.mul_le_mul hpad_le hiter_le
      dsimp only [P_time]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
        List.length_nil, add_zero]
      omega
  exact Classical.choice (by
    obtain ⟨t, hle, he⟩ := hrun
    refine ⟨⟨⟨t, ?_⟩, hle⟩⟩
    have h1 : List.map (id : Bool → Bool) (bitEncode v) = bitEncode v := List.map_id _
    have h2 : List.map (id : Bool → Bool) (bitEncode (baselineSys c.p c.R c.a v)) =
        bitEncode (baselineSys c.p c.R c.a v) := List.map_id _
    exact (congrArg (fun s : List Bool => (flip bind c.N.step)^[t] (some (initList c.N s))) h1).trans
      (he.trans (congrArg (fun s : List Bool => some (haltList c.N s)) h2.symm)))

end Ctx

private lemma isPolyTime_baselineSys (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (a : List Bool) (hR : IsPolyTime R) :
    IsPolyTime (baselineSys p R a) := by
  obtain ⟨M⟩ := hR
  exact Ctx.build ⟨p, R, a, M⟩

end OMA.CoNPBaselineProofSystem

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1.H1 := by
  intro L a hL_co ha
  obtain ⟨p, R, hR, hspec_c⟩ := hL_co
  have hspec : ∀ x : List Bool,
      L x = true ↔ ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
    intro x
    have hcx := hspec_c x
    change (!L x) = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true at hcx
    constructor
    · intro hx w hw
      by_contra hne
      have hRt : R (x, w) = true := by cases h : R (x, w) <;> simp_all
      have hnot : (!L x) = true := hcx.mpr ⟨w, hw, hRt⟩
      simp [hx] at hnot
    · intro hall
      by_contra hne
      have hLf : L x = false := by cases h : L x <;> simp_all
      have hnot : (!L x) = true := by simp [hLf]
      obtain ⟨w, hw, hRt⟩ := hcx.mp hnot
      have hRf := hall w hw
      simp [hRf] at hRt
  exact ⟨OMA.CoNPBaselineProofSystem.baselineSys p R a,
    OMA.CoNPBaselineProofSystem.isPolyTime_baselineSys p R a hR,
    OMA.CoNPBaselineProofSystem.baselineSys_spec ha hspec⟩
