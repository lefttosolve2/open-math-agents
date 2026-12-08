import Mathlib

/-!
# Is there an infinite increasing sequence of naturals for which Landau's function can be efficiently computed?

Source: https://mathoverflow.net/questions/192274
Credit: @bry789123-star

The post opens by defining Landau's function `g(n)` as the largest order of an
element of the symmetric group `S_n` and states that, equivalently, `g(n)` is the
largest least common multiple of (the parts of) any partition of `n`.
Stated here is exactly that equivalence of the two descriptions: a number `g` is
the largest element order in `S_n` if and only if it is the largest lcm of a
partition of `n`. The post's wider question (efficient computation of `g` along
a sequence) is not what is stated.
-/

namespace OMA.S_mo_192274

theorem main : ∀ n g : ℕ,
    IsGreatest {k : ℕ | ∃ σ : Equiv.Perm (Fin n), orderOf σ = k} g ↔
      IsGreatest {k : ℕ | ∃ p : n.Partition, p.parts.lcm = k} g := by
  sorry

end OMA.S_mo_192274
