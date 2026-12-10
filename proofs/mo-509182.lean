import OMAStatements.S_mo_509182

open HopfAlgebra Coalgebra WithConv

namespace Aux509182

variable {B : Type} [Ring B] [HopfAlgebra ℂ B] [StarRing B] [StarModule ℂ B]

lemma sum_sigma (hΔ : ∀ b : B, comul (R := ℂ) (star b) = star (comul (R := ℂ) b))
    (hε : ∀ b : B, counit (R := ℂ) (star b) = star (counit (R := ℂ) b))
    (c : B) {ι : Type} (R : Coalgebra.Repr ℂ c ι) :
    ∑ i ∈ R.index, star (antipode ℂ (star (R.right i))) * R.left i
      = algebraMap ℂ B (counit (R := ℂ) c) := by
  let R' : Coalgebra.Repr ℂ (star c) ι :=
    { index := R.index
      left := fun i => star (R.left i)
      right := fun i => star (R.right i)
      eq := by
        rw [hΔ, ← R.eq, star_sum]
        simp [TensorProduct.star_tmul] }
  have h := sum_mul_antipode_eq_algebraMap_counit R'
  have h2 := congrArg star h
  rw [star_sum] at h2
  simp only [R', star_mul, star_star, hε, algebraMap_star_comm] at h2
  simpa using h2

lemma main_aux (hΔ : ∀ b : B, comul (R := ℂ) (star b) = star (comul (R := ℂ) b))
    (hε : ∀ b : B, counit (R := ℂ) (star b) = star (counit (R := ℂ) b)) (c : B) :
    antipode ℂ (star (antipode ℂ (star c))) = c := by
  let σ : WithConv (B →ₗ[ℂ] B) := star (toConv (antipode ℂ (A := B)))
  have hX : toConv (antipode ℂ (A := B)) * toConv (antipode ℂ (A := B) ∘ₗ σ.ofConv) = 1 := by
    ext x
    rw [(ℛ ℂ x).convMul_apply]
    have hS : ∀ z : ℂ, antipode ℂ (algebraMap ℂ B z) = algebraMap ℂ B z := by
      intro z
      rw [Algebra.algebraMap_eq_smul_one, map_smul, antipode_one]
    have h := congrArg (antipode ℂ) (sum_sigma hΔ hε x (ℛ ℂ x))
    rw [map_sum, hS] at h
    simp only [antipode_mul_antidistrib] at h
    simpa [σ] using h
  have hY : toConv (antipode ℂ (A := B) ∘ₗ σ.ofConv) = toConv LinearMap.id := by
    calc toConv (antipode ℂ (A := B) ∘ₗ σ.ofConv)
        = (toConv LinearMap.id * toConv (antipode ℂ (A := B))) *
            toConv (antipode ℂ (A := B) ∘ₗ σ.ofConv) := by
          rw [LinearMap.id_mul_antipode, one_mul]
      _ = toConv LinearMap.id := by
          rw [mul_assoc, hX, mul_one]
  have := congrArg (fun f : WithConv (B →ₗ[ℂ] B) => f.ofConv c) hY
  simpa [σ] using this

end Aux509182

theorem OMA.solution : type_of% @OMA.S_mo_509182.main := by
  intro A B _ _ _ _ _ _ _ _ hΔ hε φ h1 hnd
  have T : ∀ c : B, antipode ℂ (star (antipode ℂ c)) = star c := by
    intro c
    simpa using Aux509182.main_aux hΔ hε (star c)
  have E : (∀ (a : A) (b : B), φ (star a) b = star (φ a (antipode ℂ (star b)))) ↔
      ∀ b : B, star (antipode ℂ b) = antipode ℂ (star b) := by
    constructor
    · intro h b
      have : ∀ a, φ a (star (antipode ℂ b) - antipode ℂ (star b)) = 0 := by
        intro a
        have e1 := h1 a b
        have e2 := h a b
        have : star (φ a (star (antipode ℂ b))) = star (φ a (antipode ℂ (star b))) := by
          rw [← e1, ← e2]
        have := star_injective this
        simp [map_sub, this]
      exact sub_eq_zero.mp (hnd _ this)
    · intro h a b
      rw [h1, h]
  rw [E]
  constructor
  · intro h b
    have h' := h (star b)
    rw [star_star] at h'
    have h2 := congrArg (antipode ℂ) h'
    rw [T, star_star] at h2
    exact h2.symm
  · intro h b
    have h2 := congrArg (antipode ℂ) (T b)
    rw [h] at h2
    exact h2
