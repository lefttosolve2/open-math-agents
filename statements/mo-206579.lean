import Mathlib

/-!
# Reusing recovered bits in bits-back coding

https://mathoverflow.net/questions/206579

In the reversible stack model, the second observation draws its latent
symbol by popping the first observation's encoded stack. Decoding runs
in reverse and restores that stack, then the original seed. Each pop
credits its actual codeword length against the transmitted bit count.
-/

namespace OMA.S_mo_206579

abbrev Stack := List Bool

structure StackCode (A : Type) where
  push : A → Stack → Stack
  pop : Stack → Option (A × Stack)
  bits : A → ℕ
  reversible : ∀ a rest s, pop s = some (a, rest) ↔ push a rest = s
  push_length : ∀ a s, (push a s).length = s.length + bits a

def encode {X Z : Type} (prior : StackCode Z) (likelihood : Z → StackCode X)
    (posterior : X → StackCode Z) (x : X) (s : Stack) : Option (Z × Stack) := do
  let (z, rest) ← (posterior x).pop s
  return (z, prior.push z ((likelihood z).push x rest))

def decode {X Z : Type} (prior : StackCode Z) (likelihood : Z → StackCode X)
    (posterior : X → StackCode Z) (s : Stack) : Option (X × Stack) := do
  let (z, tail) ← prior.pop s
  let (x, rest) ← (likelihood z).pop tail
  return (x, (posterior x).push z rest)

theorem main : ∀ {X Z : Type} (prior : StackCode Z) (likelihood : Z → StackCode X)
    (posterior : X → StackCode Z) (x₁ x₂ : X) (z₁ z₂ : Z) (s₀ s₁ s₂ : Stack),
    encode prior likelihood posterior x₁ s₀ = some (z₁, s₁) →
    encode prior likelihood posterior x₂ s₁ = some (z₂, s₂) →
    decode prior likelihood posterior s₂ = some (x₂, s₁) ∧
    decode prior likelihood posterior s₁ = some (x₁, s₀) ∧
    s₂.length + (posterior x₁).bits z₁ + (posterior x₂).bits z₂ =
      s₀.length + prior.bits z₁ + (likelihood z₁).bits x₁ +
        prior.bits z₂ + (likelihood z₂).bits x₂ := by
  sorry

end OMA.S_mo_206579
