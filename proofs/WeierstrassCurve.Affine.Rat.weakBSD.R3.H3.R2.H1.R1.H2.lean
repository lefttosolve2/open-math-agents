import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1
import Mathlib

/-!
Step `WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H1.R1.H2`: a positive integral
`finrank` over `ℤ` forces an element of infinite order.

`Module.finrank = Cardinal.toNat ∘ Module.rank`, so `finrank ℤ A ≠ 0` makes the rank
nonzero; if every element were torsion, every linearly independent set would be empty
(a single torsion element already fails `LinearIndepOn` via `Finsupp.single`), the rank
would be `0`, contradiction.
-/

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1.H2 := by
  intro A _A hfr
  by_contra hna
  push Not at hna
  -- Every element is torsion; show `rank ℤ A = 0`, then `finrank = toNat 0 = 0`.
  have hrank : Module.rank ℤ A = 0 := by
    rw [Module.rank_def]
    refine le_antisymm (ciSup_le fun s => ?_) zero_le
    obtain ⟨s, hs⟩ := s
    have hsempty : (s : Set A) = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]
      rintro ⟨a, ha⟩
      obtain ⟨n, hn0, hna⟩ := hna a
      -- The singleton `{a}` inherits linear independence from `s`.
      have h1 : LinearIndepOn ℤ (id : A → A) ({a} : Set A) :=
        hs.mono (Set.singleton_subset_iff.mpr ha)
      have hb : a ∈ ({a} : Set A) := Set.mem_singleton a
      -- `LinearIndependent` is injectivity of `linearCombination`; feed it `single ⟨a, hb⟩ (n : ℤ)`.
      have h2 : Finsupp.linearCombination ℤ (fun x : ({a} : Set A) => (x : A))
          (Finsupp.single ⟨a, hb⟩ (n : ℤ)) = 0 := by
        classical
        rw [Finsupp.linearCombination_single]
        simpa
      have h3 : Finsupp.single (α := {x : A // x ∈ ({a} : Set A)}) ⟨a, hb⟩ (n : ℤ) = 0 := by
        refine h1 ?_
        rw [map_zero]
        exact h2
      have h4 : (n : ℤ) = 0 := by
        have := congrArg (fun g : (({x : A // x ∈ ({a} : Set A)}) →₀ ℤ) => g ⟨a, hb⟩) h3
        simpa [Finsupp.single_apply] using this
      exact hn0 (Int.natCast_eq_zero.mp h4)
    have h0 : Cardinal.mk {x : A // x ∈ s} = 0 := Cardinal.mk_eq_zero_iff.mpr
      ⟨fun x => by
        have hx : (x : A) ∈ (∅ : Set A) := hsempty ▸ x.2
        exact hx⟩
    exact le_of_eq h0
  exact hfr (Module.finrank_eq_of_rank_eq hrank)
