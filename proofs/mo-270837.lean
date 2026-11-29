import OMAStatements.S_mo_270837

-- Counterexample following comments of Tobias Fritz and Luca Ghidelli on the question: in the
-- Baer *-ring of operators on ℝ², a unitary satisfies both hypotheses for every projection, and
-- the coordinate swap does not commute with the projection onto the first axis.

namespace OMA.P270837

open OMA.S_mo_270837

abbrev H := EuclideanSpace ℝ (Fin 2)

/-- The ring of bounded operators on a finite-dimensional Hilbert space is a Baer *-ring:
the right annihilator of `S` is `pA` for the orthogonal projection `p` onto `⋂_{s ∈ S} ker s`. -/
theorem baer : IsBaer (H →L[ℝ] H) := by
  intro S
  let K : Submodule ℝ H := ⨅ s ∈ S, LinearMap.ker (s : H →ₗ[ℝ] H)
  refine ⟨K.starProjection, ⟨isSelfAdjoint_starProjection K, K.isIdempotentElem_starProjection⟩,
    ?_⟩
  have hmemK : ∀ v : H, v ∈ K ↔ ∀ s ∈ S, s v = 0 := by
    intro v
    simp [K, Submodule.mem_iInf]
  ext x
  simp only [Set.mem_setOf_eq]
  constructor
  · intro hx
    refine ⟨x, ContinuousLinearMap.ext fun v => ?_⟩
    rw [ContinuousLinearMap.mul_apply]
    exact ((Submodule.starProjection_eq_self_iff (K := K)).mpr
      ((hmemK (x v)).mpr fun s hs => by
        have := congrArg (fun f : H →L[ℝ] H => f v) (hx s hs)
        simpa using this)).symm
  · rintro ⟨y, rfl⟩ s hs
    refine ContinuousLinearMap.ext fun v => ?_
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.zero_apply]
    exact (hmemK _).mp (K.starProjection_apply_mem (y v)) s hs

noncomputable def e (i : Fin 2) : H := EuclideanSpace.single i 1

noncomputable def σ : H ≃ₗᵢ[ℝ] H := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 1)

noncomputable def u : unitary (H →L[ℝ] H) := Unitary.linearIsometryEquiv.symm σ

theorem σ_e (i : Fin 2) : σ (e i) = e (Equiv.swap 0 1 i) := by
  simp [σ, e, EuclideanSpace.single]

noncomputable def P : H →L[ℝ] H := (ℝ ∙ e 0).starProjection

theorem pow_mul_pow_one {M : Type} [Monoid M] {x y : M} (h : x * y = 1) :
    ∀ n : ℕ, x ^ n * y ^ n = 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc x ^ (n + 1) * y ^ (n + 1) = x ^ n * (x * y) * y ^ n := by
          rw [pow_succ, pow_succ', mul_assoc, mul_assoc, mul_assoc]
      _ = 1 := by rw [h, mul_one, ih]

theorem disproof_aux : ¬ (∀ (A : Type) [Ring A] [StarRing A], IsBaer A →
    ∀ a p : A, IsProj p → (∀ n : ℕ, a ^ n * (star a) ^ n * p = p) →
      (∀ n : ℕ, (star a) ^ n * a ^ n * p = p) → a * p = p * a) := by
  intro h
  have h1 : (u : H →L[ℝ] H) * star (u : H →L[ℝ] H) = 1 := Unitary.coe_mul_star_self u
  have h2 : star (u : H →L[ℝ] H) * (u : H →L[ℝ] H) = 1 := Unitary.coe_star_mul_self u
  have hc := h (H →L[ℝ] H) baer (u : H →L[ℝ] H) P
    ⟨isSelfAdjoint_starProjection _, Submodule.isIdempotentElem_starProjection _⟩
    (fun n => by rw [pow_mul_pow_one h1 n, one_mul])
    (fun n => by rw [pow_mul_pow_one h2 n, one_mul])
  have hP0 : P (e 0) = e 0 :=
    (Submodule.starProjection_eq_self_iff).mpr (Submodule.mem_span_singleton_self _)
  have hP1 : P (e 1) = 0 := by
    apply (Submodule.starProjection_apply_eq_zero_iff _).mpr
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [e, EuclideanSpace.inner_single_left]
  have hu : ∀ v, (u : H →L[ℝ] H) v = σ v := fun v => rfl
  have hl : ((u : H →L[ℝ] H) * P) (e 0) = e 1 := by
    rw [ContinuousLinearMap.mul_apply, hP0, hu, σ_e]; rfl
  have hr : (P * (u : H →L[ℝ] H)) (e 0) = 0 := by
    rw [ContinuousLinearMap.mul_apply, hu, σ_e, show Equiv.swap (0 : Fin 2) 1 0 = 1 from rfl, hP1]
  rw [hc, hr] at hl
  have := congrArg (fun w : H => w 1) hl
  simp [e] at this

end OMA.P270837

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270837.main) := OMA.P270837.disproof_aux
