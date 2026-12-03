import OMAStatements.S_mo_490873
import Mathlib

theorem OMA.W212.coeffMul {G : Type} [Group G] [Fintype G] (f g : MonoidAlgebra ℤ G) (m : G) :
    (f * g).coeff m = ∑ y, f.coeff y * g.coeff (y⁻¹ * m) := by
  classical
  rw [MonoidAlgebra.coeff_mul_antidiag f g m (Finset.univ.filter fun p : G × G => p.1 * p.2 = m)
    (by simp)]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (y⁻¹ * m)]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    apply hb
    rw [← h]
    group
  · simp

theorem OMA.solution : type_of% @OMA.S_mo_490873.main := by
  intro G _ _
  refine ⟨?_, ?_⟩
  · intro A f g hf hg a ha x
    rw [OMA.W212.coeffMul, OMA.W212.coeffMul]
    rw [← Fintype.sum_equiv a.toEquiv (fun y => f.coeff y * g.coeff (y⁻¹ * x))
      (fun y => f.coeff y * g.coeff (y⁻¹ * a x))]
    intro y
    simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
    rw [hf a ha y, ← hg a ha (y⁻¹ * x), map_mul, map_inv]
  · intro H f g hf hg h₁ h1 h₂ h2 x
    rw [OMA.W212.coeffMul, OMA.W212.coeffMul]
    rw [← Fintype.sum_equiv (Equiv.mulLeft h₁) (fun y => f.coeff y * g.coeff (y⁻¹ * x))
      (fun y => f.coeff y * g.coeff (y⁻¹ * (h₁ * x * h₂)))]
    intro y
    simp only [Equiv.coe_mulLeft]
    have e1 := hf h₁ h1 1 H.one_mem y
    have e2 := hg 1 H.one_mem h₂ h2 (y⁻¹ * x)
    simp only [mul_one, one_mul] at e1 e2
    rw [e1, ← e2]
    congr 2
    group
