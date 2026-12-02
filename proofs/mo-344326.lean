import OMAStatements.S_mo_344326
import Mathlib

namespace OMAX
open MvPolynomial

noncomputable section

abbrev I0 : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {(X 0 - 1) * X 1}
abbrev S := MvPolynomial (Fin 2) ℚ ⧸ I0

def lft (a b : Polynomial ℚ) (h : (a - 1) * b = 0) : S →+* Polynomial ℚ :=
  Ideal.Quotient.lift I0 (eval₂Hom Polynomial.C ![a, b]) (by
    intro p hp
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    simp [h])

lemma lft_X0 (a b : Polynomial ℚ) (h) : lft a b h (Ideal.Quotient.mk I0 (X 0)) = a := by
  simp [lft]
lemma lft_X1 (a b : Polynomial ℚ) (h) : lft a b h (Ideal.Quotient.mk I0 (X 1)) = b := by
  simp [lft]

def φ : S →+* Polynomial ℚ := lft Polynomial.X 0 (by simp)
def θ : S →+* Polynomial ℚ := lft 1 Polynomial.X (by simp)
def ev : S →+* ℚ := (Polynomial.evalRingHom 1).comp φ

lemma ev_eq : ev = (Polynomial.evalRingHom 0).comp θ := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    have := Subsingleton.elim ((ev.comp (Ideal.Quotient.mk I0)).comp C)
      (((Polynomial.evalRingHom 0).comp θ).comp (Ideal.Quotient.mk I0) |>.comp C)
    exact congrArg (fun f : ℚ →+* ℚ => f r) this
  · intro i
    fin_cases i
    · simp [ev, φ, θ, lft_X0]
    · simp [ev, φ, θ, lft_X1]

abbrev P : Ideal S := RingHom.ker ev
instance : P.IsPrime := RingHom.ker_isPrime ev
abbrev R := Localization.AtPrime P

lemma mem_compl (s : S) : s ∈ P.primeCompl ↔ ev s ≠ 0 := by
  rw [Ideal.mem_primeCompl_iff, RingHom.mem_ker]

abbrev K := FractionRing (Polynomial ℚ)

def ψ : R →+* K :=
  IsLocalization.lift (M := P.primeCompl) (S := R) (g := (algebraMap (Polynomial ℚ) K).comp φ)
    (by
      intro y
      have hy := (mem_compl y).mp y.2
      have : φ y ≠ 0 := by
        intro h0; apply hy; simp [ev, h0]
      rw [RingHom.comp_apply, isUnit_iff_ne_zero]
      exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr this)

lemma ψ_eq (s : S) : ψ (algebraMap S R s) = algebraMap (Polynomial ℚ) K (φ s) := by
  simp [ψ, IsLocalization.lift_eq]

instance : Unique (Fin 0 ⊕ Fin 1) :=
  { default := Sum.inr 0
    uniq := by
      rintro (i | i)
      · exact i.elim0
      · exact congrArg Sum.inr (Subsingleton.elim i 0) }

end

end OMAX

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
open OMAX MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344326.main) := by
  rintro ⟨H, -⟩
  haveI : IsNoetherianRing R := IsLocalization.isNoetherianRing P.primeCompl R inferInstance
  let u : Fin 1 → R := fun _ => algebraMap S R (Ideal.Quotient.mk I0 (X 0))
  let x : Fin 0 → R := Fin.elim0
  have hu0 : Ideal.Quotient.mk I0 (X 0) ∈ P.primeCompl := by
    rw [mem_compl]; simp [ev, φ, lft_X0]
  have hu : ∀ i, IsUnit (u i) := fun _ => IsLocalization.map_units R (⟨_, hu0⟩ : P.primeCompl)
  have hx : ∀ i, x i ∈ IsLocalRing.maximalIdeal R := fun i => i.elim0
  have hreg : RingTheory.Sequence.IsRegular R (List.ofFn x) := by
    rw [List.ofFn_zero]
    first
      | exact RingTheory.Sequence.IsRegular.nil _ _
      | exact RingTheory.Sequence.IsRegular.nil
      | exact RingTheory.Sequence.isRegular_nil
      | (refine ⟨fun i h => absurd h (by simp), ?_⟩; simp)
  have hai : AlgebraicIndependent ℚ (Sum.elim x u) := by
    apply AlgebraicIndependent.of_comp ψ.toRatAlgHom
    rw [algebraicIndependent_unique_type_iff]
    show Transcendental ℚ (ψ (algebraMap S R (Ideal.Quotient.mk I0 (X 0))))
    rw [ψ_eq]
    simp only [φ, lft_X0]
    exact (transcendental_algebraMap_iff (IsFractionRing.injective _ _)).mpr
      (Polynomial.transcendental_X ℚ)
  have hflat := H ℚ R 0 1 x u hai hx hu hreg
  set f := (MvPolynomial.aeval (Sum.elim x u) :
      MvPolynomial (Fin 0 ⊕ Fin 1) ℚ →ₐ[ℚ] R).toRingHom with hf
  letI inst : Algebra (MvPolynomial (Fin 0 ⊕ Fin 1) ℚ) R := f.toAlgebra
  letI : Module (MvPolynomial (Fin 0 ⊕ Fin 1) ℚ) R := inst.toModule
  have hfl : Module.Flat (MvPolynomial (Fin 0 ⊕ Fin 1) ℚ) R := hflat
  let a : MvPolynomial (Fin 0 ⊕ Fin 1) ℚ := X (Sum.inr 0) - 1
  have ha : a ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h
    simp [a] at this
  have hreg2 :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (M := R) (mem_nonZeroDivisors_of_ne_zero ha)
  let y : R := algebraMap S R (Ideal.Quotient.mk I0 (X 1))
  have hy : y ≠ 0 := by
    intro h
    obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl R _).mp h
    have h1 := congrArg θ hm
    rw [map_mul, θ, lft_X1, map_zero] at h1
    have h2 : θ m = 0 := by
      rcases mul_eq_zero.mp h1 with h3 | h3
      · exact h3
      · exact absurd h3 Polynomial.X_ne_zero
    have h4 := (mem_compl m).mp m.2
    apply h4
    rw [ev_eq, RingHom.comp_apply, h2, map_zero]
  apply hy
  apply hreg2
  change f a * y = f a * 0
  rw [mul_zero]
  have : f a = algebraMap S R (Ideal.Quotient.mk I0 (X 0 - 1)) := by
    simp [hf, a, u]
  rw [this, ← map_mul, ← map_mul]
  have hz : (Ideal.Quotient.mk I0) ((X 0 - 1) * X 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [hz, map_zero]
