import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H1_R1_H1_R1

open Polynomial

/- The two-variable unit equation with prescribed nonzero difference.
The product of two copies of the generated group has rank at most 2r. -/
def H1 : Prop :=
  ∀ r : ℕ, ∃ C : ℕ, ∀ G : Finset ℂˣ, G.card ≤ r →
    ∀ d : ℂ, d ≠ 0 → ∀ V : Finset ℂ,
      (∀ z ∈ V, ∃ u v : ℂˣ, u ∈ Subgroup.closure (G : Set ℂˣ) ∧
        v ∈ Subgroup.closure (G : Set ℂˣ) ∧ (u : ℂ) = z ∧ (v : ℂ) = z + d) →
      V.card ≤ C

/- In the splitting field, invert primes over T and the leading coefficient.
At a nonzero supported value, every linear factor is then an S-unit.
The S-unit rank and the number of torsion generators are bounded uniformly
in T of bounded cardinality. -/
def H2 : Prop :=
  ∀ f : ℤ[X], f ≠ 0 → ∀ a b : ℂ, aeval a f = 0 → aeval b f = 0 →
    ∀ s : ℕ, ∃ r : ℕ, ∀ T : Finset ℕ, T.card ≤ s →
      ∃ G : Finset ℂˣ, G.card ≤ r ∧ ∀ x : ℕ, eval (x : ℤ) f ≠ 0 →
        (eval (x : ℤ) f).natAbs.primeFactors ⊆ T →
        ∃ u v : ℂˣ, u ∈ Subgroup.closure (G : Set ℂˣ) ∧
          v ∈ Subgroup.closure (G : Set ℂˣ) ∧ (u : ℂ) = x - a ∧ (v : ℂ) = x - b

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H1_R1.H1 := by
  classical
  intro count factors f hf ⟨a, b, hab, ha, hb⟩ s
  obtain ⟨r, hr⟩ := factors f hf a b ha hb s
  obtain ⟨C, hc⟩ := count r
  let roots := f.roots.toFinset.image Int.natAbs
  refine ⟨roots.card + C, ?_⟩
  intro T W ht hw
  obtain ⟨G, hg, hG⟩ := hr T ht
  let A := W.filter (fun x : ℕ => eval (x : ℤ) f = 0)
  have hA : A ⊆ roots := by
    intro x hx
    exact Finset.mem_image.mpr ⟨(x : ℤ), Multiset.mem_toFinset.mpr
      ((mem_roots hf).mpr (Finset.mem_filter.mp hx).2), rfl⟩
  let shift := fun x : ℕ => (x : ℂ) - a
  have hinj : Function.Injective shift := by
    intro x y h
    exact_mod_cast (sub_left_inj.mp (show (x : ℂ) - a = (y : ℂ) - a from h))
  have hV := hc G hg (a - b) (sub_ne_zero.mpr hab) ((W \ A).image shift) (by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hxW, hxA⟩ := Finset.mem_sdiff.mp hx
    have hn : eval (x : ℤ) f ≠ 0 := fun h => hxA (Finset.mem_filter.mpr ⟨hxW, h⟩)
    obtain ⟨u, v, hu, hv, eu, ev⟩ := hG x hn (hw x hxW)
    exact ⟨u, v, hu, hv, eu, by rw [ev]; dsimp [shift]; ring⟩)
  rw [Finset.card_image_of_injective _ hinj] at hV
  have hz := Finset.card_le_card hA
  have he := Finset.card_sdiff_add_card_eq_card (show A ⊆ W from Finset.filter_subset _ _)
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H1_R1_H1_R1
