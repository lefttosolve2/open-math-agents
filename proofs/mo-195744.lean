import OMAStatements.S_mo_195744

/-!
Lozio. Hilbert's basis theorem gives the same finite generating list
for all points of the small open. The equational criterion for flatness
shows that no further generators are needed after passage to each stalk.
-/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Polynomial
open OMA.S_mo_195744

namespace Lozio

universe u

variable {R S : Type u} [CommRing R] [CommRing S] {n m : ℕ}

lemma polynomial_flat (f : R →+* S) (hf : f.Flat) : (mapRingHom f).Flat := by
  let := f.toAlgebra
  let := Polynomial.algebra R S
  have h : (algebraMap R S).Flat := hf
  have e := RingHom.Flat.isStableUnderBaseChange R S R[X] S[X] h
  exact e

lemma map_rel (f : R →+* S) {p q : Fin n → R} (hq : q ∈ relations p) :
    f ∘ q ∈ relations (f ∘ p) := by
  change ∑ j, p j * q j = 0 at hq
  change ∑ j, f (p j) * f (q j) = 0
  simpa only [map_sum, map_mul, map_zero] using congrArg f hq

lemma flat_span (f : R →+* S) (hf : f.Flat)
    {p : Fin n → R} {q : Fin m → Fin n → R}
    (h : Submodule.span R (Set.range q) = relations p) :
    Submodule.span S (Set.range fun j => f ∘ q j) = relations (f ∘ p) := by
  let := f.toAlgebra
  have : Module.Flat R S := hf
  let M := Submodule.span S (Set.range fun j => f ∘ q j)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hj : q j ∈ relations p := by rw [← h]; exact Submodule.subset_span (Set.mem_range_self j)
    exact map_rel f hj
  intro t ht
  change ∑ i, p i • t i = 0 at ht
  obtain ⟨k,a,y,ht',ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := p) (x := t) ht
  have mapped {b : Fin n → R} (hb : b ∈ relations p) : f ∘ b ∈ M := by
    rw [← h] at hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨j,rfl⟩ := hb
      exact Submodule.subset_span (Set.mem_range_self j)
    | zero =>
      simpa only [show f ∘ (0 : Fin n → R) = 0 by ext; simp] using M.zero_mem
    | add b c _ _ ib ic =>
      rw [show f ∘ (b+c) = (f ∘ b) + (f ∘ c) by ext; simp]
      exact M.add_mem ib ic
    | smul r b _ ib =>
      rw [show f ∘ (r • b) = f r • (f ∘ b) by ext; simp]
      exact M.smul_mem _ ib
  have e : t = ∑ j, y j • (f ∘ (fun i => a i j)) := by
    ext i
    rw [ht' i, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    change f (a i j) * y j = y j * f (a i j)
    exact mul_comm _ _
  rw [e]
  exact M.sum_mem (fun j _ => M.smul_mem (y j) (mapped (ha j)))

end Lozio

open Lozio in
theorem OMA.solution : type_of% @OMA.S_mo_195744.main := by
  intro Y h U x hx n p
  obtain ⟨V,hV,i,R,hR,a,b,hab,hf⟩ := h U x hx
  let t := mapRingHom a ∘ p
  have hg : (relations t).FG := IsNoetherian.noetherian _
  obtain ⟨m,q,hq⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hg
  refine ⟨V,hV,i,m,fun j => mapRingHom b ∘ q j,?_,?_⟩
  · intro j
    have hr : q j ∈ relations t := by rw [← hq]; exact Submodule.subset_span (Set.mem_range_self j)
    rw [← hab, ← mapRingHom_comp]
    exact map_rel (mapRingHom b) hr
  intro y hy
  let g := (Y.presheaf.germ V y hy).hom
  have e : g.comp (b.comp a) = (Y.presheaf.germ U y (i.le hy)).hom := by
    rw [hab]
    exact congrArg CommRingCat.Hom.hom (Y.presheaf.germ_res i y hy)
  have he := flat_span _ (polynomial_flat (g.comp b) (hf y hy)) hq
  rw [← e, ← mapRingHom_comp, ← mapRingHom_comp, ← RingHom.comp_assoc]
  rw [← mapRingHom_comp] at he
  exact he
