import OMAStatements.S_mo_211000
import Mathlib

-- Forward: a character to the commutative group of complex units kills the commutator.
-- Backward: if g is not in the commutator subgroup, its image in the finite abelian
-- group Abelianization G is nontrivial, and characters of a finite abelian group
-- separate points (CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity).

theorem OMA.solution : type_of% @OMA.S_mo_211000.main := by
  intro G _ _
  constructor
  · intro h χ
    ext g
    have h1 : commutator G ≤ χ.ker := Abelianization.commutator_subset_ker χ
    have h2 : g ∈ χ.ker := h1 (h ▸ Subgroup.mem_top g)
    have h3 : χ g = 1 := MonoidHom.mem_ker.mp h2
    simp [h3]
  · intro h
    by_contra hne
    obtain ⟨g, hg⟩ : ∃ g : G, g ∉ commutator G := by
      by_contra hall
      push_neg at hall
      exact hne (eq_top_iff.mpr fun x _ => hall x)
    have ha : (Abelianization.of g : Abelianization G) ≠ 1 := by
      intro h1
      exact hg ((QuotientGroup.eq_one_iff g).mp h1)
    haveI : NeZero (Monoid.exponent (Abelianization G)) :=
      ⟨Monoid.exponent_ne_zero_of_finite⟩
    haveI : NeZero ((Monoid.exponent (Abelianization G) : ℕ) : ℂ) :=
      ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
    obtain ⟨φ, hφ⟩ :=
      CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Abelianization G) ℂ ha
    have h2 := h (φ.comp Abelianization.of)
    apply hφ
    have h3 := congrArg (fun f : G →* ℂˣ => f g) h2
    simpa using h3
