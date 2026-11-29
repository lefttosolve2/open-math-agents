import Mathlib

/-!
# Centers of maximal subgroups in p-groups

Source: https://mathoverflow.net/questions/131045
Credit: @lightsmite

Question (Yassine Guerboussa, MathOverflow 131045, 2013-05-18): "What can one say about a finite
p-group `G` in which the center of any maximal subgroup is equal to the center of `G`? ...
[Cossey and Hawkes, Proc. AMS 128 (2000)] It follows from this that there exists a p-group (of
class 2) satisfying the property in the question. I ask particularly if one can find such a
p-group with class greater than 2." The question has no answers; the comments give further class-2
examples (the relatively free groups `F_n / [F,F,F] F^p`, `n > 2`) but no example of class `> 2`.

Formalization notes:
* `main` states the affirmative alternative of the precise question: there is a prime `p` and a
  finite `p`-group of nilpotency class greater than 2 in which every maximal subgroup `M` has
  `Z(M) = Z(G)`. The open-ended first sentence ("what can one say") is not formalized.
  No `answer(...)` is used.
* A maximal subgroup is a coatom of the subgroup lattice. `Z(M)` is `Subgroup.center M`, a subgroup
  of `M`, pushed into `G` along the inclusion `M.subtype` before comparing with `Subgroup.center G`.
* Nilpotency class greater than 2 is written `Subgroup.upperCentralSeries G 2 ≠ ⊤`: a finite
  `p`-group is nilpotent, and for a nilpotent group the class is `≤ 2` iff the second term of the upper central
  series is the whole group (Mathlib's `upperCentralSeries_eq_top_iff_nilpotencyClass_le`). This
  also excludes the trivial group.
* Sanity check of the reading (Python, brute force): for `p = 3` the free class-2 exponent-3 group
  on three generators (order 729, the comments' example with `n = 3`) has `Z(M) = Z(G)` for all 13
  maximal subgroups, while for the class-3 dihedral group of order 16 the cyclic maximal subgroup
  of order 8 is its own center, so the property fails there.
-/

namespace OMA.S_mo_131045

theorem main : ∃ (p : ℕ) (G : Type) (_ : Group G) (_ : Finite G),
    p.Prime ∧ IsPGroup p G ∧ Subgroup.upperCentralSeries G 2 ≠ ⊤ ∧
      ∀ M : Subgroup G, IsCoatom M → (Subgroup.center M).map M.subtype = Subgroup.center G := by
  sorry

end OMA.S_mo_131045
