-- Upstream: statements/mo-177644.lean (declaration OMA.S_mo_177644.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_177644
import Mathlib

open OMA.S_mo_177644

theorem OMA.solution : type_of% @OMA.S_mo_177644.main := by
  intro k _ sigma m
  have key : ∀ (τ : k ≃+* k) (f : MvPolynomial (Fin m) k) (P : Fin m → k),
      τ (MvPolynomial.eval P (twistPoly m τ.symm f)) = MvPolynomial.eval (τ ∘ P) f := by
    intro τ f P
    induction f using MvPolynomial.induction_on with
    | C a => simp [twistPoly]
    | add p q hp hq => simp_all [twistPoly]
    | mul_X p n hp => simp_all [twistPoly]
  have inv : ∀ (τ : k ≃+* k) (f : MvPolynomial (Fin m) k),
      twistPoly m τ (twistPoly m τ.symm f) = f := by
    intro τ f
    ext d
    simp [twistPoly, MvPolynomial.coeff_map]
  have inv' : ∀ f : MvPolynomial (Fin m) k, twistPoly m sigma.symm (twistPoly m sigma f) = f := by
    intro f
    ext d
    simp [twistPoly, MvPolynomial.coeff_map]
  have zero_iff : ∀ (τ : k ≃+* k) (f : MvPolynomial (Fin m) k) (P : Fin m → k),
      MvPolynomial.eval P (twistPoly m τ.symm f) = 0 ↔ MvPolynomial.eval (τ ∘ P) f = 0 := by
    intro τ f P
    rw [← key τ f P]
    simp
  have bij : Function.Bijective (twistPoly m sigma.symm) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨twistPoly m sigma, fun f => ?_, fun f => ?_⟩
    · exact inv sigma f
    · exact inv' f
  refine ⟨⟨fun f => ⟨inv sigma f, inv' f⟩, fun c => by simp [twistPoly],
    fun i => by simp [twistPoly], fun f d => ⟨fun h => ?_, fun h => ?_⟩⟩,
    ⟨fun f P => key sigma f P, fun idx F P => ?_, fun P => by simp, fun P Q => ⟨?_, ?_⟩⟩,
    ⟨fun P => ?_, fun P i => by simp [twistPoly], fun idx F => ?_⟩, fun P => ?_⟩
  · exact h.map _
  · have := h.map (sigma : k →+* k)
    rwa [show MvPolynomial.map (sigma : k →+* k) (twistPoly m sigma.symm f) = f from inv sigma f] at this
  · simp only [zeroLocus, Set.mem_setOf_eq]
    exact forall_congr' fun j => zero_iff sigma (F j) P
  · rintro ⟨l, hl, h⟩
    exact ⟨sigma l, by simpa using hl, fun i => by simp [h i]⟩
  · rintro ⟨l, hl, h⟩
    refine ⟨sigma.symm l, by simpa using hl, fun i => ?_⟩
    have := congrArg sigma.symm (h i)
    simpa using this
  · ext f
    simp only [pointIdeal, Ideal.mem_comap, RingHom.mem_ker]
    exact zero_iff sigma f P
  · have hr : Set.range (fun j => twistPoly m sigma.symm (F j)) = (twistPoly m sigma.symm) '' Set.range F := by
      rw [← Set.range_comp]; rfl
    rw [hr, ← Ideal.map_span, Ideal.comap_map_of_bijective _ bij]
  · ext f
    simp only [pointIdeal, Ideal.mem_comap, RingHom.mem_ker]
    have := zero_iff sigma.symm f P
    simpa using this
