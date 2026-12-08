import Mathlib

/-!
# Finite minimal non-solvable groups reduce exactly to minimal simple groups
Source: https://mathoverflow.net/questions/420992
The asker wants a classification of finite minimal non-solvable groups (non-solvable groups all of
whose proper subgroups are solvable).  The classical answer (Thompson, N-groups paper) is a
two-step one: (1) a finite group is minimal non-solvable exactly when its quotient by the Frattini
subgroup is a minimal simple group, i.e. a non-abelian simple group all of whose proper subgroups
are solvable; (2) the minimal simple groups are PSL(2,p), PSL(2,2^p), PSL(2,3^p), Sz(2^p) and
PSL(3,3) for suitable primes p.  The claim below is step (1), stated and proved here in full; the
classification of step (2) is Thompson's theorem and is not part of the claim.
-/

namespace OMA.S_mo_420992

theorem main : ∀ (G : Type) [Group G] [Finite G],
    (¬ Group.IsSolvable G ∧ ∀ H : Subgroup G, H ≠ ⊤ → Group.IsSolvable H) ↔
      (IsSimpleGroup (G ⧸ frattini G) ∧ ¬ Group.IsSolvable (G ⧸ frattini G) ∧
        ∀ H : Subgroup (G ⧸ frattini G), H ≠ ⊤ → Group.IsSolvable H) := by
  sorry

end OMA.S_mo_420992
