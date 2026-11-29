import OMAStatements.S_mo_326237
import Mathlib

namespace MO326237

open Filter

abbrev K := ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ).Germ ℂ

lemma all_squares (x : K) : ∃ y : K, y * y = x := by
  induction x using Filter.Germ.inductionOn with
  | h f =>
    choose g hg using fun n => IsAlgClosed.exists_eq_mul_self (f n)
    refine ⟨(g : ℕ → ℂ), ?_⟩
    rw [← Filter.Germ.coe_mul]
    congr 1
    funext n
    exact (hg n).symm

lemma not_square {ι : Type} (i : ι) :
    ¬ ∃ y : FractionRing (MvPolynomial ι ℂ),
      y * y = algebraMap (MvPolynomial ι ℂ) _ (MvPolynomial.X i) := by
  rintro ⟨y, hy⟩
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι ℂ) y
  have hq0 : algebraMap (MvPolynomial ι ℂ) (FractionRing (MvPolynomial ι ℂ)) q ≠ 0 := by
    rw [ne_eq, IsFractionRing.to_map_eq_zero_iff]; exact nonZeroDivisors.ne_zero hq
  have hq' : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have key : p * p = MvPolynomial.X i * (q * q) := by
    apply IsFractionRing.injective (MvPolynomial ι ℂ) (FractionRing (MvPolynomial ι ℂ))
    rw [map_mul, map_mul, map_mul, ← hy]
    field_simp
  have hp : p ≠ 0 := by
    rintro rfl
    simp [hq'] at key
  have h1 := congrArg MvPolynomial.totalDegree key
  rw [MvPolynomial.totalDegree_mul_of_isDomain hp hp,
    MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero i) (mul_ne_zero hq' hq'),
    MvPolynomial.totalDegree_mul_of_isDomain hq' hq', MvPolynomial.totalDegree_X] at h1
  omega

theorem solution : ¬ (type_of% @OMA.S_mo_326237.main) := by
  intro h
  have h2 := h ℂ ℕ (Filter.hyperfilter ℕ)
  let _ : Algebra ℂ K :=
    ((Filter.Germ.coeRingHom ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)).comp
      (Pi.constRingHom ℕ ℂ)).toAlgebra
  obtain ⟨ι, ⟨e⟩⟩ := h2
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · -- every element of the rational function field is a constant
    have hconst : ∀ z : FractionRing (MvPolynomial ι ℂ), ∃ c : ℂ, z = algebraMap ℂ _ c := by
      intro z
      obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι ℂ) z
      rw [MvPolynomial.eq_C_of_isEmpty p, MvPolynomial.eq_C_of_isEmpty q]
      refine ⟨MvPolynomial.coeff 0 p / MvPolynomial.coeff 0 q, ?_⟩
      rw [map_div₀, IsScalarTower.algebraMap_apply ℂ (MvPolynomial ι ℂ)
        (FractionRing (MvPolynomial ι ℂ)), IsScalarTower.algebraMap_apply ℂ (MvPolynomial ι ℂ)
        (FractionRing (MvPolynomial ι ℂ)) (MvPolynomial.coeff 0 q)]
      rfl
    obtain ⟨c, hc⟩ := hconst (e (((fun n : ℕ => (n : ℂ)) : ℕ → ℂ) : K))
    have hc' : (((fun n : ℕ => (n : ℂ)) : ℕ → ℂ) : K) = algebraMap ℂ K c := by
      apply e.injective; rw [hc, AlgEquiv.commutes]
    have hev : ∀ᶠ n : ℕ in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), (n : ℂ) = c :=
      Filter.Germ.coe_eq.mp hc'
    have hfin : {n : ℕ | (n : ℂ) = c}.Finite := by
      apply Set.Subsingleton.finite
      intro a ha b hb
      have ha' : (a : ℂ) = c := ha
      have hb' : (b : ℂ) = c := hb
      exact_mod_cast ha'.trans hb'.symm
    exact hfin.notMem_hyperfilter hev
  · obtain ⟨y, hy⟩ := all_squares (e.symm (algebraMap (MvPolynomial ι ℂ) _ (MvPolynomial.X i)))
    apply not_square i
    refine ⟨e y, ?_⟩
    rw [← map_mul, hy, AlgEquiv.apply_symm_apply]

end MO326237

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326237.main) := MO326237.solution
