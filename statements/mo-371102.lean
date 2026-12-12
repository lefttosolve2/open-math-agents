import Mathlib.Computability.Reduce
import Mathlib.Topology.Homeomorph.Lemmas

namespace OMA.S_mo_371102

inductive OracleCode : Type
  | zero : OracleCode
  | succ : OracleCode
  | left : OracleCode
  | right : OracleCode
  | oracle : OracleCode
  | pair : OracleCode → OracleCode → OracleCode
  | comp : OracleCode → OracleCode → OracleCode
  | prec : OracleCode → OracleCode → OracleCode
  | rfind' : OracleCode → OracleCode

def evalOracle (x : ℕ → Bool) : OracleCode → ℕ →. ℕ
  | .zero => pure 0
  | .succ => fun n => Part.some n.succ
  | .left => fun n => Part.some n.unpair.1
  | .right => fun n => Part.some n.unpair.2
  | .oracle => fun n => Part.some (cond (x n) 1 0)
  | .pair cf cg => fun n => Nat.pair <$> evalOracle x cf n <*> evalOracle x cg n
  | .comp cf cg => fun n => evalOracle x cg n >>= evalOracle x cf
  | .prec cf cg =>
      Nat.unpaired fun a n =>
        n.rec (evalOracle x cf a) fun y ih =>
          ih >>= fun i => evalOracle x cg (Nat.pair a (Nat.pair y i))
  | .rfind' cf =>
      Nat.unpaired fun a m =>
        (Nat.rfind fun n => (fun z => Nat.beq z 0) <$> evalOracle x cf (Nat.pair a (n + m))).map
          (· + m)

def decodeOracleAux : ℕ → ℕ → OracleCode
  | 0, _ => .zero
  | _ + 1, 0 => .zero
  | _ + 1, 1 => .succ
  | _ + 1, 2 => .left
  | _ + 1, 3 => .right
  | _ + 1, 4 => .oracle
  | fuel + 1, k + 5 =>
      let q := k / 4
      let r := k % 4
      if Nat.beq r 0 then
        .pair (decodeOracleAux fuel q.unpair.1) (decodeOracleAux fuel q.unpair.2)
      else if Nat.beq r 1 then
        .comp (decodeOracleAux fuel q.unpair.1) (decodeOracleAux fuel q.unpair.2)
      else if Nat.beq r 2 then
        .prec (decodeOracleAux fuel q.unpair.1) (decodeOracleAux fuel q.unpair.2)
      else .rfind' (decodeOracleAux fuel q)

def decodeOracle (e : ℕ) : OracleCode :=
  decodeOracleAux (e + 1) e

def OracleStepAlive (c : OracleCode) (x : ℕ → Bool) (t : ℕ) : Prop :=
  ∀ s < t, ∃ v ∈ evalOracle x c s, v < 3

def OracleEmitsAt (c : OracleCode) (x : ℕ → Bool) (t : ℕ) (b : Bool) : Prop :=
  OracleStepAlive c x t ∧ cond b 2 1 ∈ evalOracle x c t

def IsNthEmission (c : OracleCode) (x : ℕ → Bool) : ℕ → ℕ → Prop
  | 0, t => (∃ b, OracleEmitsAt c x t b) ∧ ∀ s < t, ¬∃ b, OracleEmitsAt c x s b
  | n + 1, t =>
      (∃ b, OracleEmitsAt c x t b) ∧
        ∃ u < t, IsNthEmission c x n u ∧ ∀ s, u < s → s < t → ¬∃ b, OracleEmitsAt c x s b

def DefinesCantorHomeo (c : OracleCode) (f : (ℕ → Bool) ≃ₜ (ℕ → Bool)) : Prop :=
  ∀ (x : ℕ → Bool) (n : ℕ), ∃ t : ℕ, IsNthEmission c x n t ∧ OracleEmitsAt c x t (f x n)

def AreTopologicallyConjugate (f₁ f₂ : (ℕ → Bool) ≃ₜ (ℕ → Bool)) : Prop :=
  ∃ φ : (ℕ → Bool) ≃ₜ (ℕ → Bool), ∀ x : ℕ → Bool, φ (f₁ x) = f₂ (φ x)

def EffectiveCantorIso (p : ℕ) : Prop :=
  ∃ f₁ f₂ : (ℕ → Bool) ≃ₜ (ℕ → Bool),
    DefinesCantorHomeo (decodeOracle p.unpair.1) f₁ ∧
      DefinesCantorHomeo (decodeOracle p.unpair.2) f₂ ∧
      AreTopologicallyConjugate f₁ f₂

def seqPrefix (g : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 => seqPrefix g m ++ [g m]

def IsSigma11 (P : ℕ → Prop) : Prop :=
  ∃ R : ℕ × List ℕ → Prop,
    ComputablePred R ∧ ∀ n : ℕ, P n ↔ ∃ g : ℕ → ℕ, ∀ m : ℕ, R (n, seqPrefix g m)

def IsSigma11Complete (P : ℕ → Prop) : Prop :=
  IsSigma11 P ∧ ∀ Q : ℕ → Prop, IsSigma11 Q → ManyOneReducible Q P

theorem main : IsSigma11Complete EffectiveCantorIso := by
  sorry

end OMA.S_mo_371102
