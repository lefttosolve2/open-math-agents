import OMAStatements.S_mo_359733
open OMA.S_mo_359733
namespace OMAAux_S_mo_359733

theorem main_aux :
    ∀ (K : Type) [Field K],
      Subalgebra.center K (MonoidAlgebra K T) = ⊥ ∧
      (∀ a : MonoidAlgebra K T,
        (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y) * a *
          (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y) = 0) ∧
      MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y ≠ 0 ∧
      ¬ ∀ a : MonoidAlgebra K T, ∃ b, a = a * b * a  := by
  intro K _
  have mx : ∀ t : T, t ≠ T.one → ∀ s : T, t * s = t := by
    intro t ht s
    cases t <;> cases s <;> first | rfl | exact absurd rfl ht
  have xx : T.x * T.x = T.x := rfl
  have xy : T.x * T.y = T.x := rfl
  have yx : T.y * T.x = T.y := rfl
  have yy : T.y * T.y = T.y := rfl
  have onem : ∀ t : T, T.one * t = t := fun t => one_mul t
  have mone : ∀ t : T, t * T.one = t := fun t => mul_one t
  set X : MonoidAlgebra K T := MonoidAlgebra.of K T T.x with hX
  set Y : MonoidAlgebra K T := MonoidAlgebra.of K T T.y with hY
  have sx : X = MonoidAlgebra.single T.x 1 := rfl
  have sy : Y = MonoidAlgebra.single T.y 1 := rfl
  have right : ∀ a : MonoidAlgebra K T, ∃ α : K, a * (X - Y) = α • (X - Y) := by
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by rw [zero_mul, zero_smul]⟩
    | add f g hf hg =>
      obtain ⟨α, hα⟩ := hf
      obtain ⟨β, hβ⟩ := hg
      exact ⟨α + β, by rw [add_mul, hα, hβ, add_smul]⟩
    | single t r =>
      by_cases ht : t = T.one
      · refine ⟨r, ?_⟩
        rw [ht, sx, sy, mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, onem, onem,
          smul_sub, MonoidAlgebra.smul_single', MonoidAlgebra.smul_single']
      · refine ⟨0, ?_⟩
        rw [sx, sy, mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mx t ht, mx t ht,
          sub_self, zero_smul]
  have left : (X - Y) * (X - Y) = 0 := by
    rw [sx, sy, sub_mul, mul_sub, mul_sub]
    simp only [MonoidAlgebra.single_mul_single, xx, xy, yx, yy]
    abel
  have zero : ∀ a : MonoidAlgebra K T, (X - Y) * a * (X - Y) = 0 := by
    intro a
    obtain ⟨α, hα⟩ := right a
    rw [mul_assoc, hα, mul_smul_comm, left, smul_zero]
  have ne : X - Y ≠ 0 := by
    intro h
    have h1 := congrArg (fun f : MonoidAlgebra K T => f.coeff T.x) (sub_eq_zero.mp h)
    simp [sx, sy] at h1
  refine ⟨?_, zero, ne, ?_⟩
  · rw [eq_bot_iff]
    intro z hz
    rw [Subalgebra.mem_center_iff] at hz
    have decomp : ∀ a : MonoidAlgebra K T, a = MonoidAlgebra.single T.one (a.coeff T.one) +
        MonoidAlgebra.single T.x (a.coeff T.x) + MonoidAlgebra.single T.y (a.coeff T.y) := by
      intro a
      refine MonoidAlgebra.ext (Finsupp.ext fun t => ?_)
      cases t <;> simp [MonoidAlgebra.coeff_add]
    set α := z.coeff T.one
    set β := z.coeff T.x
    set γ := z.coeff T.y
    have hzd : z = MonoidAlgebra.single T.one α + MonoidAlgebra.single T.x β + MonoidAlgebra.single T.y γ := decomp z
    have cx := hz X
    have cy := hz Y
    rw [hzd, sx, mul_add, mul_add, add_mul, add_mul] at cx
    rw [hzd, sy, mul_add, mul_add, add_mul, add_mul] at cy
    simp only [MonoidAlgebra.single_mul_single, xx, xy, yx, yy, onem, mone, one_mul, mul_one] at cx cy
    have g0 : γ = 0 := by
      have := congrArg (fun f : MonoidAlgebra K T => f.coeff T.y) cx
      simpa [MonoidAlgebra.coeff_add] using this.symm
    have b0 : β = 0 := by
      have := congrArg (fun f : MonoidAlgebra K T => f.coeff T.x) cy
      simpa [MonoidAlgebra.coeff_add] using this.symm
    rw [Algebra.mem_bot]
    refine ⟨α, ?_⟩
    rw [hzd, g0, b0, MonoidAlgebra.single_zero, MonoidAlgebra.single_zero, add_zero, add_zero]
    rfl
  · intro h
    obtain ⟨b, hb⟩ := h (X - Y)
    rw [zero b] at hb
    exact ne hb
end OMAAux_S_mo_359733

theorem OMA.solution : type_of% @OMA.S_mo_359733.main := by exact @OMAAux_S_mo_359733.main_aux
