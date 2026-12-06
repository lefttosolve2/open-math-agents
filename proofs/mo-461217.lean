import OMAStatements.S_mo_461217
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Tactic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open Polynomial
open scoped RestrictedProduct

noncomputable section

namespace OMA.S_mo_461217

variable (p : ℕ) [Fact p.Prime]

private theorem exists_nonscalar :
    ∃ σ : ℂ_[p] →+* ℂ_[p], Continuous σ ∧ ∃ x, σ x ≠ x := by
  let P : ℚ_[p][X] := X ^ 2 - C (p : ℚ_[p])
  have hno (x : ℚ_[p]) : ¬ IsRoot P x := by
    intro hx
    have hpow : x ^ 2 = (p : ℚ_[p]) := by
      simpa [P, IsRoot, sub_eq_zero] using hx
    have hv := congrArg Padic.valuation hpow
    rw [Padic.valuation_pow, Padic.valuation_p] at hv
    omega
  have hdeg : P.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
  have hi : Irreducible P := irreducible_of_degree_le_three_of_not_isRoot
    (by rw [hdeg]; decide) hno
  have hm : P.Monic := monic_X_pow_sub_C _ (by decide)
  have hP : P ≠ 0 := hi.ne_zero
  have hnon : P.degree ≠ 0 := by
    rw [degree_eq_natDegree hP, hdeg]
    decide
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_aeval_eq_zero (PadicAlgCl p) P hnon
  have hap : a ^ 2 = (p : PadicAlgCl p) := by
    simpa [P, sub_eq_zero] using ha
  have hana : (aeval (-a)) P = 0 := by
    simpa [P, sub_eq_zero, even_two.neg_pow] using hap
  have ha0 : a ≠ 0 := by
    intro h
    have hp0 : (p : PadicAlgCl p) ≠ 0 := by
      exact_mod_cast (Fact.out : p.Prime).ne_zero
    exact hp0 (by simpa [h] using hap.symm)
  have hna : -a ≠ a := by
    exact fun h => ha0 (CharZero.neg_eq_self_iff.mp h)
  have hmin : minpoly ℚ_[p] a = P := (minpoly.eq_of_irreducible_of_monic hi ha hm).symm
  obtain ⟨τ, hτ⟩ := minpoly.exists_algEquiv_of_root' (K := ℚ_[p]) (x := -a)
    (Algebra.IsAlgebraic.isAlgebraic a) (by simpa [hmin] using hana)
  have ht : Isometry τ := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    simp only [dist_eq_norm, ← map_sub]
    exact (spectralNorm_eq_of_equiv τ (x - y)).symm
  let σ := UniformSpace.Completion.mapRingHom τ.toRingHom ht.continuous
  have hc : Continuous σ := by
    change Continuous (UniformSpace.Completion.map τ.toRingHom)
    exact UniformSpace.Completion.continuous_map
  refine ⟨σ, hc, (a : ℂ_[p]), ?_⟩
  rw [show σ (a : ℂ_[p]) = (τ a : ℂ_[p]) from
    UniformSpace.Completion.mapRingHom_coe ht.continuous a, hτ]
  exact fun h => hna (UniformSpace.Completion.coe_injective (PadicAlgCl p) h)

end OMA.S_mo_461217

namespace OMA.S_mo_461217

variable (p : ℕ) [Fact p.Prime]

theorem nonsurjective (I : Type*) [Nonempty I] :
    ∃ F : RProduct p I →+ Target p, Continuous F ∧
      ∀ v : RProduct p I, ∃ w, F w ≠ phase p v w := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨σ, hσ, x, hx⟩ := exists_nonscalar p
  let q := QuotientAddGroup.mk' (unitBall p)
  let ev : RProduct p I →+ ℂ_[p] :=
    { toFun := fun v => v i
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let F := q.comp (σ.toAddMonoidHom.comp ev)
  refine ⟨F, QuotientAddGroup.continuous_mk.comp
    (hσ.comp (RestrictedProduct.continuous_eval i)), ?_⟩
  intro v
  by_contra! hn
  have hz (a : ℂ_[p]) : ‖σ a - v i * a‖ ≤ 1 := by
    have e := hn (RestrictedProduct.single (fun _ : I => unitBall p) i a)
    change q (σ (RestrictedProduct.single (fun _ : I => unitBall p) i a i)) =
      ∑ᶠ j : I, q (v j * RestrictedProduct.single (fun _ : I => unitBall p) i a j) at e
    rw [finsum_eq_single _ i] at e
    · have eq : q (σ a) = q (v i * a) := by
        simpa [RestrictedProduct.single_eq_same] using e
      have hmem : σ a - v i * a ∈ unitBall p := by
        apply (QuotientAddGroup.eq_zero_iff _).mp
        change q (σ a - v i * a) = 0
        rw [map_sub, eq, sub_self]
      exact hmem
    · intro j hj
      simp [RestrictedProduct.single_eq_of_ne _ _ hj]
  have hscaled (a : ℂ_[p]) (n : ℕ) :
      (p : ℝ) ^ n * ‖σ a - v i * a‖ ≤ 1 := by
    have hv := hz (((p : ℂ_[p])⁻¹) ^ n * a)
    have e : σ (((p : ℂ_[p])⁻¹) ^ n * a) - v i * (((p : ℂ_[p])⁻¹) ^ n * a) =
        ((p : ℂ_[p])⁻¹) ^ n * (σ a - v i * a) := by
      rw [map_mul, map_pow, map_inv₀, map_natCast]
      ring
    rw [e, norm_mul, norm_pow, norm_inv] at hv
    have hpn : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
      rw [← PadicComplex.coe_natCast p p, PadicComplex.norm_extends]
      rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p]
      exact (PadicAlgCl.norm_extends p (p : ℚ_[p])).trans Padic.norm_p
    simpa [hpn] using hv
  have hs (a : ℂ_[p]) : σ a = v i * a := by
    by_contra ha
    have hpos : 0 < ‖σ a - v i * a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ha)
    have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖σ a - v i * a‖⁻¹) hp
    have hgt := mul_lt_mul_of_pos_right hn hpos
    rw [inv_mul_cancel₀ hpos.ne'] at hgt
    exact (not_lt_of_ge (hscaled a n)) hgt
  have hv : v i = 1 := by simpa using (hs 1).symm
  exact hx (by simpa [hv] using hs x)

end OMA.S_mo_461217

theorem OMA.solution : type_of% @OMA.S_mo_461217.main := by
  intro q hq I hI h
  letI : Fact q.Prime := hq
  letI : Nonempty I := hI
  obtain ⟨F, hF, hbad⟩ := OMA.S_mo_461217.nonsurjective q I
  obtain ⟨v, hv⟩ := h F hF
  obtain ⟨w, hw⟩ := hbad v
  exact hw (hv w)
