import Mathlib

/-!
# A finite layer computing all ordinary cyclotomic p-primary torsion

Source: https://mathoverflow.net/questions/321705 (kdt)
Credit: @asternberg

Start at any finite layer with good ordinary reduction. Write q,e
for its residue size and absolute ramification index. Put
r = v_p(#Ẽ(𝔽_(q^e))). The entire requested group is obtained by taking
p^(2r)-torsion rational over the layer of degree p^(2r) from here.

Indeed even in the full cyclotomic extension the residue degree divides
e. A lift of the e-th residue Frobenius fixing all p-power roots of
unity acts in the ordinary basis with diagonal α^(-e), α^e for the unit
root α. Both diagonal entries minus one have valuation r. On E[p^n]
normalize the fixed-point equations by these units to obtain the two
rows below. No splitting hypothesis on the extension entry c is used.

At each n let H be the points over the cyclotomic ℤ_p-extension, and
s the action of a topological generator. Every orbit factors through
some cyclic p-power quotient. The conclusion simultaneously bounds
the order, exponent and field of definition, independently of n.
-/

namespace OMA.S_mo_321705

theorem main : ∀ (p : ℕ), p.Prime → ∀ (r n : ℕ) (c : ZMod (p^n))
    (H : AddSubgroup (ZMod (p^n) × ZMod (p^n))) (s : H ≃+ H),
    (∀ x : H, (p^r) • x.val.1 + c*x.val.2 = 0 ∧ (p^r) • x.val.2 = 0) →
    (∀ x, ∃ m : ℕ, Function.IsPeriodicPt s (p^m) x) →
    Nat.card H ∣ p^(2*r) ∧
    ∀ x : H, (p^(2*r)) • x = 0 ∧ Function.IsPeriodicPt s (p^(2*r)) x := by
  sorry

end OMA.S_mo_321705
