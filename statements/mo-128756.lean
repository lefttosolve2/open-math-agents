import Mathlib

/-!
# Sizes of successive differences for the idempotent-generated part of βℕ

Source: https://mathoverflow.net/questions/128756
Credit: @czm111111

Use the iterated-ultrafilter sum of the question, with the first
variable outermost. E denotes the idempotents, layer n the sums of
one through n idempotents, S all nonempty finite sums, and H the
smallest closed subsemigroup containing E. The closure is the usual
Stone–Čech topology on ultrafilters on the discrete naturals.

Every indicated difference has full cardinality. This distinguishes
a single closure operation from allowing arbitrary iterations of sums
and limits. It also distinguishes the union of the closures of the
bounded-length layers from the closure of their union.

For qualitative nonclosure see Hindman and Strauss, Topology
Proceedings 35 (2010), 233–246 and the references there.
-/

noncomputable section
open Set Cardinal

namespace OMA.S_mo_128756

abbrev U := Ultrafilter ℕ

def plus (p q : U) : U := Ultrafilter.add.add p q

def E : Set U := {p | plus p p = p}

def layer : ℕ → Set U
  | 0 => ∅
  | n+1 => E ∪ {r | ∃ p ∈ E, ∃ q ∈ layer n, r = plus p q}

def S : Set U := ⋃ n, layer n

def H : Set U :=
  {x | ∀ A : Set U, E ⊆ A → IsClosed A → (∀ p ∈ A, ∀ q ∈ A, plus p q ∈ A) → x ∈ A}

theorem main :
    (∀ n : ℕ, #(layer (n+1) \ closure (layer n) : Set U) = #U) ∧
    #(closure E \ S : Set U) = #U ∧
    #(closure S \ ⋃ n, closure (layer n) : Set U) = #U ∧
    #(H \ closure S : Set U) = #U ∧
    #(Hᶜ : Set U) = #U := by
  sorry

end OMA.S_mo_128756
end
