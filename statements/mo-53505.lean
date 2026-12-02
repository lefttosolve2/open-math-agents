import Mathlib

namespace OMA.S_mo_53505

abbrev Sequence := ℕ → ZMod 2

/-- The direct sum inside the full product of copies of the two-element group. -/
noncomputable def finiteSupport : Submodule (ZMod 2) Sequence :=
  (Finsupp.lcoeFun : (ℕ →₀ ZMod 2) →ₗ[ZMod 2] Sequence).range

/-- Sequences constant on the classes of some positive modulus. -/
def periodic : Submodule (ZMod 2) Sequence where
  carrier := {f | ∃ p : ℕ, 0 < p ∧ Function.Periodic f p}
  zero_mem' := ⟨1, Nat.zero_lt_one, fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨p, hp, hf⟩ ⟨q, hq, hg⟩
    refine ⟨p * q, Nat.mul_pos hp hq, fun n => ?_⟩
    have hfp : Function.Periodic f (p * q) := by simpa [nsmul_eq_mul, Nat.mul_comm] using hf.nsmul q
    have hgp : Function.Periodic g (p * q) := by simpa [nsmul_eq_mul] using hg.nsmul p
    change f (n + p * q) + g (n + p * q) = f n + g n
    rw [hfp n, hgp n]
  smul_mem' := by
    rintro a f ⟨p, hp, hf⟩
    exact ⟨p, hp, fun n => congrArg (a * ·) (hf n)⟩

/-- Maximal subgroups of the binary product disjoint from the direct sum are
exactly algebraic complements. The subgroup coming from congruence partitions
is disjoint from the direct sum but admits a strictly larger disjoint subgroup. -/
theorem main :
    (∀ H : Submodule (ZMod 2) Sequence,
      (Disjoint H finiteSupport ∧
        ∀ K : Submodule (ZMod 2) Sequence, H ≤ K → Disjoint K finiteSupport → K = H) ↔
      IsCompl H finiteSupport) ∧
    Disjoint periodic finiteSupport ∧
    ∃ K : Submodule (ZMod 2) Sequence, periodic < K ∧ Disjoint K finiteSupport := by
  sorry

end OMA.S_mo_53505
