import OMAStatements.S_mo_326100
import Mathlib
open Polynomial TensorProduct

namespace OMA.X_mo_326100

noncomputable abbrev p : ℚ[X] := X ^ 2 + 1

lemma p_ne : p ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval 0) h
  simp at this

lemma p_natDegree : p.natDegree = 2 := by
  unfold p
  compute_degree!

lemma p_irr : Irreducible p := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [p_natDegree]; simp
  · intro x hx
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx
    nlinarith [sq_nonneg x]

instance : Fact (Irreducible p) := ⟨p_irr⟩

abbrev B := AdjoinRoot p

noncomputable instance : Module.Finite ℚ B := (AdjoinRoot.powerBasis p_ne).finite

lemma finrank_B : Module.finrank ℚ B = 2 := by
  rw [(AdjoinRoot.powerBasis p_ne).finrank, AdjoinRoot.powerBasis_dim, p_natDegree]

lemma red (K : Type) [Field K] [Algebra ℚ K] : Nontrivial (B ⊗[ℚ] K) ∧ IsReduced (B ⊗[ℚ] K) := by
  have : Algebra.FormallyUnramified ℚ B := Algebra.FormallyUnramified.of_isSeparable ℚ B
  have hfr : Module.finrank K (K ⊗[ℚ] B) = 2 := by
    rw [Module.finrank_baseChange, finrank_B]
  have hnt : Nontrivial (K ⊗[ℚ] B) := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  have hred : IsReduced (K ⊗[ℚ] B) := Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[ℚ] B)
  let f := (Algebra.TensorProduct.comm ℚ B K)
  constructor
  · exact f.toEquiv.nontrivial
  · exact isReduced_of_injective f.toRingEquiv.toRingHom f.injective

end OMA.X_mo_326100

namespace OMA.X_mo_326100

lemma root_sq : (AdjoinRoot.root p) ^ 2 = -1 := by
  have h := AdjoinRoot.eval₂_root p
  simp only [p, eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h
  linear_combination h

lemma not_conn {T : Type} [CommRing T] (e : T) (he : IsIdempotentElem e) (h0 : e ≠ 0) (h1 : e ≠ 1) :
    ¬ IsConnected (Set.univ : Set (PrimeSpectrum T)) := by
  intro hc
  have : ConnectedSpace (PrimeSpectrum T) := connectedSpace_iff_univ.2 hc
  have hcl : IsClopen (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum T)) :=
    PrimeSpectrum.isClopen_iff.2 ⟨e, he, rfl⟩
  have nil0 : ∀ f : T, IsIdempotentElem f → IsNilpotent f → f = 0 := by
    intro f hf ⟨m, hm⟩
    rw [← hf.pow_succ_eq m, pow_succ, hm, zero_mul]
  rcases _root_.isClopen_iff.1 hcl with h | h
  · apply h0
    apply nil0 e he
    rw [← PrimeSpectrum.basicOpen_eq_bot_iff]
    exact SetLike.ext' h
  · apply h1
    have hf : IsIdempotentElem (1 - e) := he.one_sub
    have : (PrimeSpectrum.basicOpen (1 - e) : Set (PrimeSpectrum T)) = ∅ := by
      rw [← PrimeSpectrum.zeroLocus_eq_basicOpen_of_isIdempotentElem e he]
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have : x ∈ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum T)) := by rw [h]; trivial
      exact this (hx (Set.mem_singleton e))
    have := nil0 (1 - e) hf ((PrimeSpectrum.basicOpen_eq_bot_iff _).1 (SetLike.ext' this))
    exact (sub_eq_zero.1 this).symm

end OMA.X_mo_326100

open OMA.X_mo_326100 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326100.main) := by
  intro h
  obtain ⟨I, hI, _, hconn⟩ := h ℚ B (fun K _ _ => red K)
  have hbot : I = ⊥ := (Ideal.eq_bot_or_top I).resolve_right hI
  subst hbot
  let α : B ⧸ (⊥ : Ideal B) := Ideal.Quotient.mk ⊥ (AdjoinRoot.root p)
  let x : (B ⧸ (⊥ : Ideal B)) ⊗[ℚ] ℂ := α ⊗ₜ Complex.I
  let c : (B ⧸ (⊥ : Ideal B)) ⊗[ℚ] ℂ := algebraMap ℚ _ (1 / 2)
  let e : (B ⧸ (⊥ : Ideal B)) ⊗[ℚ] ℂ := c * (1 - x)
  have hα : α ^ 2 = -1 := by
    simp only [α, ← map_pow, root_sq, map_neg, map_one]
  have hx : x * x = 1 := by
    show (α ⊗ₜ Complex.I) * (α ⊗ₜ Complex.I) = (1 : (B ⧸ (⊥ : Ideal B)) ⊗[ℚ] ℂ)
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← sq, ← sq, hα, Complex.I_sq, neg_tmul, tmul_neg, neg_neg]
    rfl
  have hc : c * c * 2 = c := by
    simp only [c]
    rw [← map_mul, ← map_ofNat (algebraMap ℚ ((B ⧸ (⊥ : Ideal B)) ⊗[ℚ] ℂ)) 2, ← map_mul]
    congr 1; norm_num
  have he : IsIdempotentElem e := by
    show e * e = e
    simp only [e]
    linear_combination (c ^ 2) * hx + (1 - x) * hc
  have hroot : ∀ z : ℂ, z ^ 2 = -1 → p.eval₂ (algebraMap ℚ ℂ) z = 0 := by
    intro z hz; simp [p, hz]
  let φ (z : ℂ) (hz : z ^ 2 = -1) : (B ⧸ (⊥ : Ideal B)) →ₐ[ℚ] ℂ :=
    (Ideal.Quotient.lift ⊥ (AdjoinRoot.lift (algebraMap ℚ ℂ) z (hroot z hz))
      (fun a ha => by rw [Ideal.mem_bot.1 ha, map_zero])).toRatAlgHom
  let ψ (z : ℂ) (hz : z ^ 2 = -1) : (B ⧸ (⊥ : Ideal B)) ⊗[ℚ] ℂ →ₐ[ℚ] ℂ :=
    Algebra.TensorProduct.lift (φ z hz) (AlgHom.id ℚ ℂ) (fun _ _ => Commute.all _ _)
  have hψ : ∀ z hz, ψ z hz e = (1 / 2) * (1 - z * Complex.I) := by
    intro z hz
    have h1 : ψ z hz c = 1 / 2 := by
      simp only [c, AlgHom.commutes]
      simp
    have hφ : φ z hz α = z := by
      simp only [φ, α, RingHom.toRatAlgHom_apply, Ideal.Quotient.lift_mk]
      exact AdjoinRoot.lift_root (hroot z hz)
    have h2 : ψ z hz x = z * Complex.I := by
      show ψ z hz (α ⊗ₜ Complex.I) = z * Complex.I
      exact (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by erw [hφ]; rfl)
    simp only [e, map_mul, map_sub, map_one, h1, h2]
  have hIsq : Complex.I ^ 2 = -1 := Complex.I_sq
  have hnIsq : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
  have h0 : e ≠ 0 := by
    intro h0
    have := hψ Complex.I hIsq
    rw [h0, map_zero, Complex.I_mul_I] at this
    norm_num at this
  have h1 : e ≠ 1 := by
    intro h1
    have := hψ (-Complex.I) hnIsq
    rw [h1, map_one, neg_mul, Complex.I_mul_I] at this
    norm_num at this
  exact not_conn e he h0 h1 (hconn ℂ)
