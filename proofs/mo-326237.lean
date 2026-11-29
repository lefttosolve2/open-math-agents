import OMAStatements.S_mo_326237
import Mathlib

namespace OMA.P_mo_326237

open OMA.S_mo_326237

abbrev K := ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ).Germ ℂ

/-- Every element of the ultrapower of `ℂ` is a square. -/
lemma exists_sq (g : K) : ∃ y : K, y ^ 2 = g := by
  induction g using Filter.Germ.inductionOn with
  | h f =>
    choose r hr using fun n => IsAlgClosed.exists_pow_nat_eq (f n) two_pos
    refine ⟨((r : ℕ → ℂ) : K), ?_⟩
    rw [← Filter.Germ.coe_pow]
    congr 1
    funext n
    exact hr n

/-- `X i` is not a square in the field of rational functions. -/
lemma not_sq {σ : Type} (i : σ) (z : FractionRing (MvPolynomial σ ℂ)) :
    z ^ 2 ≠ algebraMap _ _ (MvPolynomial.X i : MvPolynomial σ ℂ) := by
  intro h
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ ℂ) z
  have hq' : algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) q ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (K := FractionRing (MvPolynomial σ ℂ)) hq
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hq'), ← map_pow, ← map_pow, ← map_mul] at h
  have h2 : p ^ 2 = MvPolynomial.X i * q ^ 2 := IsFractionRing.injective _ _ h
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp [hq0, MvPolynomial.X_ne_zero] at h2
  have := congrArg MvPolynomial.totalDegree h2
  rw [pow_two, pow_two, MvPolynomial.totalDegree_mul_of_isDomain hp0 hp0,
    MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero i)
      (mul_ne_zero hq0 hq0), MvPolynomial.totalDegree_mul_of_isDomain hq0 hq0,
    MvPolynomial.totalDegree_X] at this
  omega

end OMA.P_mo_326237

open OMA.S_mo_326237 OMA.P_mo_326237 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326237.main) := by
  intro hmain
  obtain ⟨s, hind, hgen⟩ := hmain ℂ ℕ (Filter.hyperfilter ℕ)
  let _ : Algebra ℂ K := (diag ℂ (Filter.hyperfilter ℕ)).toAlgebra
  -- the generating set is nonempty
  obtain ⟨x, hx⟩ : s.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    have hmem : (((fun n : ℕ => (n : ℂ)) : ℕ → ℂ) : K) ∈ (⊤ : IntermediateField ℂ K) := trivial
    rw [← hgen, IntermediateField.adjoin_empty, IntermediateField.mem_bot] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc2 : ∀ᶠ n : ℕ in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), c = (n : ℂ) :=
      Filter.Germ.coe_eq.1 hc
    apply Filter.notMem_hyperfilter_of_finite (s := {n : ℕ | (c : ℂ) = n})
    · apply Set.Subsingleton.finite
      intro a ha b hb
      simp only [Set.mem_ofPred_eq] at ha hb
      exact_mod_cast ha.symm.trans hb
    · exact hc2
  obtain ⟨y, hy⟩ := exists_sq x
  have hrange : Set.range ((↑) : s → K) = s := Subtype.range_coe
  have hgen' : IntermediateField.adjoin ℂ (Set.range ((↑) : s → K)) = ⊤ := by
    rw [hrange]; exact hgen
  set e := hind.aevalEquivField
  have hyt : y ∈ IntermediateField.adjoin ℂ (Set.range ((↑) : s → K)) := by
    rw [hgen']; trivial
  set z := e.symm ⟨y, hyt⟩
  have hinj := (IsFractionRing.lift
    (algebraicIndependent_iff_injective_aeval.2 hind) :
      FractionRing (MvPolynomial s ℂ) →+* K).injective
  apply not_sq (⟨x, hx⟩ : s) z
  apply hinj
  have h1 : IsFractionRing.lift (algebraicIndependent_iff_injective_aeval.2 hind) z = y := by
    have := hind.aevalEquivField_apply_coe z
    rw [← this]
    simp [z, e]
  rw [map_pow, h1, hy]
  have h2 := hind.aevalEquivField_algebraMap_apply_coe (MvPolynomial.X (⟨x, hx⟩ : s))
  rw [hind.aevalEquivField_apply_coe] at h2
  rw [h2]
  simp
