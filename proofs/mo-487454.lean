import OMAStatements.S_mo_487454
import Mathlib
open OMA.S_mo_487454 MvPolynomial
private theorem specialize {K : Type} [Field K] [IsAlgClosed K] (e : K →+* ℂ) {N : ℕ} (z : Fin N → ℂ) : ∃ w : Fin N → K, ∀ a : P K N, eval₂Hom e z a = 0 → eval₂Hom (RingHom.id K) w a = 0 := by
  let s := eval₂Hom e z
  obtain ⟨M,hM,hsub⟩ := (RingHom.ker s).exists_le_maximal (RingHom.ker_ne_top s)
  letI := hM
  letI := Ideal.Quotient.field M
  haveI : Algebra.FiniteType K ((P K N) ⧸ M) := inferInstance
  haveI : Module.Finite K ((P K N) ⧸ M) := by
    first | exact Algebra.FiniteType.finite_of_isField | exact IsJacobsonRing.finite_of_finite_type_of_isField K _ | exact Algebra.FiniteType.finite_of_isField (Field.toIsField _) | exact finite_of_finite_type_of_isJacobsonRing K _ | exact Algebra.FiniteType.finite_of_field
  let j : ((P K N) ⧸ M) →ₐ[K] K := IsAlgClosed.lift
  let h := j.comp (Ideal.Quotient.mkₐ K M)
  refine ⟨fun i => h (X i), ?_⟩
  intro a ha
  have eqh : aeval (fun i => h (X i)) = h := MvPolynomial.algHom_ext (by simp)
  have hzero : Ideal.Quotient.mk M a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hsub ha)
  change (aeval (fun i => h (X i))) a = 0
  rw [eqh]
  change j (Ideal.Quotient.mk M a) = 0
  simp [hzero]

private theorem transfer {R K L : Type*} [CommRing R] [Field K] [Field L] {s : R →+* K} {t : R →+* L} (h : ∀ a, s a = 0 → t a = 0) {m r : ℕ} {p : Fin r → P R m} {a : P R m} (hc : combo s p a) : combo t p a := by
  obtain ⟨c,hc⟩ := hc
  exact ⟨c,fun d => h _ (hc d)⟩

theorem OMA.solution : type_of% @OMA.S_mo_487454.main := by
  intro K _ _ _ _ e m r n p hp h
  obtain ⟨N,z,f,g,x,t,u,v,hx,ht,hu,hv,huv,hvu⟩ := h
  obtain ⟨w,hw⟩ := specialize e z
  exact ⟨N,w,f,g,x,t,u,v,fun i => hw _ (hx i),fun i => hw _ (ht i),fun i => transfer hw (hu i),fun i => transfer hw (hv i),fun i => transfer hw (huv i),fun i => transfer hw (hvu i)⟩
