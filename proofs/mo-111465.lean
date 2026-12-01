import OMAStatements.S_mo_111465

namespace OMA.W_mo_111465

open KaehlerDifferential

abbrev G := Multiplicative (ZMod 3)
abbrev A := MonoidAlgebra ℚ G

lemma of_pow (g : G) : (MonoidAlgebra.of ℚ G g) ^ 3 = 1 := by
  rw [← map_pow, ← map_one (MonoidAlgebra.of ℚ G)]
  congr 1
  revert g; decide

lemma D_of (g : G) : D ℚ A (MonoidAlgebra.of ℚ G g) = 0 := by
  set u : A := MonoidAlgebra.of ℚ G g with hu
  have h3 : u ^ 3 = 1 := of_pow g
  have h := Derivation.leibniz_pow (D ℚ A) u 3
  rw [h3] at h
  simp only [Derivation.map_one_eq_zero] at h
  have h' : u ^ (3 - 1) • (D ℚ A) u = 0 := by
    have : (3 : ℚ) • (u ^ (3 - 1) • (D ℚ A) u) = 0 := by
      have h2 := h.symm
      rw [← Nat.cast_smul_eq_nsmul ℚ] at h2
      exact_mod_cast h2
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have : u • (u ^ (3 - 1) • (D ℚ A) u) = (D ℚ A) u := by
    rw [smul_smul]
    have : u * u ^ (3 - 1) = 1 := by rw [← h3]; ring
    rw [this, one_smul]
  rw [← this, h', smul_zero]

lemma D_zero (x : A) : D ℚ A x = 0 := by
  induction x using MonoidAlgebra.induction_on with
  | of g => exact D_of g
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a ha => rw [Derivation.map_smul, ha, smul_zero]

instance : Subsingleton (Ω[A⁄ℚ]) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hx : x ∈ Submodule.span A (Set.range (D ℚ A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction ?_ rfl ?_ ?_ hx
  · rintro _ ⟨a, rfl⟩; exact D_zero a
  · intro a b _ _ ha hb; rw [ha, hb, add_zero]
  · intro r a _ ha; rw [ha, smul_zero]

instance : Algebra.FormallyUnramified ℚ A := ⟨inferInstance⟩

instance : Algebra.Etale ℚ A :=
  haveI : Algebra.FormallyEtale ℚ A := Algebra.FormallyEtale.of_formallyUnramified_of_field ℚ A
  ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

lemma not_split (n : ℕ) : ¬ Nonempty (A ≃ₐ[ℚ] (Fin n → ℚ)) := by
  rintro ⟨e⟩
  let g : G := Multiplicative.ofAdd 1
  have h3 : (e (MonoidAlgebra.of ℚ G g)) ^ 3 = 1 := by rw [← map_pow, of_pow, map_one]
  have h1 : e (MonoidAlgebra.of ℚ G g) = 1 := by
    funext i
    have hq := congrFun h3 i
    simp only [Pi.pow_apply, Pi.one_apply] at hq ⊢
    set q := e (MonoidAlgebra.of ℚ G g) i
    have : (q - 1) * (q ^ 2 + q + 1) = 0 := by linear_combination hq
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · nlinarith [sq_nonneg (2 * q + 1)]
  have h2 : MonoidAlgebra.of ℚ G g = 1 := e.injective (by rw [h1, map_one])
  rw [← map_one (MonoidAlgebra.of ℚ G)] at h2
  have := MonoidAlgebra.of_injective h2
  revert this; decide

end OMA.W_mo_111465

theorem OMA.solution : type_of% @OMA.S_mo_111465.main :=
  ⟨ℚ, inferInstance, OMA.W_mo_111465.A, inferInstance, inferInstance,
    inferInstance, inferInstance, OMA.W_mo_111465.not_split⟩
