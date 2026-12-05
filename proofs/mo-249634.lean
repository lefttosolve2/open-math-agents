import OMAStatements.S_mo_249634

-- Problem: What are sufficient and necessary conditions to be a generalized Zariski surface over a finite field?
-- Upstream: formal-conjectures statements/mo-249634.lean:0 (declaration OMA.S_mo_249634.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Both directions follow from one transfer lemma: over a finite field `k` of characteristic `p`,
if `f : L →ₐ[k] M` is a bounded purely inseparable inclusion (every `y ^ (p ^ e)` lies in the
image), then so is some `g : M →ₐ[k] L`. Take `m = r e` where `|k| = p ^ r`; the Frobenius power
`y ↦ y ^ (p ^ m)` is `k`-linear (it fixes `k`) and lands in `f.range`, so composing it with the
inverse of `L ≃ f.range` gives `g`, and `g (f y) = y ^ (p ^ m)`.
-/

namespace OMA.MO249634

open OMA.S_mo_249634

theorem transfer {k L M : Type*} [Field k] [Finite k] [Field L] [Field M] [Algebra k L]
    [Algebra k M] (p : ℕ) [hp : Fact p.Prime] [CharP k p] (f : L →ₐ[k] M) (hf : BoundedPI p f) :
    ∃ g : M →ₐ[k] L, BoundedPI p g := by
  obtain ⟨e, he⟩ := hf
  haveI := Fintype.ofFinite k
  obtain ⟨r, -, hcard⟩ := FiniteField.card k p
  set m : ℕ := (r : ℕ) * e with hm
  haveI : CharP M p := charP_of_injective_algebraMap (algebraMap k M).injective p
  have hpm : p ^ m = (Fintype.card k) ^ e := by rw [hcard, hm, pow_mul]
  let φ : M →ₐ[k] M :=
    { iterateFrobenius M p m with
      commutes' := by
        intro c
        change (algebraMap k M c) ^ (p ^ m) = algebraMap k M c
        rw [← map_pow, hpm, FiniteField.pow_card_pow] }
  have hφ : ∀ y, φ y = y ^ (p ^ m) := fun y => rfl
  have hme : e ≤ m := by
    have : 1 ≤ (r : ℕ) := r.pos
    rw [hm]; nlinarith
  have mem : ∀ y, φ y ∈ f.range := by
    intro y
    obtain ⟨x, hx⟩ := he y
    refine ⟨x ^ (p ^ (m - e)), ?_⟩
    rw [hφ, map_pow]
    change (f x) ^ (p ^ (m - e)) = y ^ (p ^ m)
    rw [hx, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hme]
  let ψ : M →ₐ[k] f.range := φ.codRestrict f.range mem
  let E : L ≃ₐ[k] f.range := AlgEquiv.ofInjectiveField f
  refine ⟨E.symm.toAlgHom.comp ψ, m, fun y => ⟨f y, ?_⟩⟩
  change E.symm (ψ (f y)) = y ^ (p ^ m)
  rw [AlgEquiv.symm_apply_eq]
  apply Subtype.ext
  change φ (f y) = f (y ^ (p ^ m))
  rw [hφ, map_pow]

end OMA.MO249634

open OMA.S_mo_249634 OMA.MO249634 in
theorem OMA.solution : type_of% @OMA.S_mo_249634.main := by
  intro k F _ _ _ _ p _ _
  constructor
  · rintro ⟨f, hf⟩
    exact transfer p f hf
  · rintro ⟨g, hg⟩
    exact transfer p g hg
