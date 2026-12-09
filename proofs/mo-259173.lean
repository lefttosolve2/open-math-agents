import OMAStatements.S_mo_259173
import Mathlib

-- Problem: Chevalley-Warning for finite rings: the degree of a non-polynomial
-- Credit: @s-m-a-r-t-ism

/-! If `x` solves the system over `ZMod (p^2)`, then so does `x + p • y` whenever `y` reduces mod `p`
to a vector in the kernel of the Jacobian (mod `p`) of the non-constant equations (first-order Taylor
expansion; `p² = 0`). There are fewer such equations than variables, so the kernel is nonzero and the
solution is not unique. -/

namespace CW259173
open MvPolynomial

theorem p_sq_zero {p : ℕ} : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

/-- first-order Taylor expansion modulo `p²` -/
theorem taylor {p n : ℕ} (f : MvPolynomial (Fin n) (ZMod (p ^ 2))) (x y : Fin n → ZMod (p ^ 2)) :
    eval (x + (p : ZMod (p ^ 2)) • y) f =
      eval x f + (p : ZMod (p ^ 2)) * ∑ j, eval x (pderiv j f) * y j := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
    simp only [map_add, hf, hg, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X f i hf =>
    have hp := (p_sq_zero (p := p))
    simp only [map_mul, eval_X, hf, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add,
      Pi.add_apply, Pi.smul_apply]
    have e1 : ∑ j, eval x f * eval x ((Pi.single j (1 : MvPolynomial (Fin n) (ZMod (p ^ 2))) : Fin n → MvPolynomial (Fin n) (ZMod (p ^ 2))) i) * y j
        = eval x f * y i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · intro h
        exact absurd (Finset.mem_univ i) h
    have e : ∑ j, (eval x f * eval x ((Pi.single j (1 : MvPolynomial (Fin n) (ZMod (p ^ 2))) : Fin n → MvPolynomial (Fin n) (ZMod (p ^ 2))) i)
          + x i * eval x (pderiv j f)) * y j
        = eval x f * y i + x i * ∑ j, eval x (pderiv j f) * y j := by
      rw [← e1, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    linear_combination (∑ j, eval x (pderiv j f) * y j) * y i * hp

theorem main_thm (p : ℕ) (hp : p.Prime) (n k : ℕ)
    (f : Fin k → MvPolynomial (Fin n) (ZMod (p ^ 2)))
    (hdeg : ∑ i, (f i).totalDegree < n) :
    ¬ ∃! x : Fin n → ZMod (p ^ 2), ∀ i, MvPolynomial.eval x (f i) = 0 := by
  have := Fact.mk hp
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rintro ⟨x, hx, huniq⟩
  let S := {i : Fin k // (f i).totalDegree ≠ 0}
  let ψ : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  let φ : (Fin n → ZMod p) →ₗ[ZMod p] (S → ZMod p) :=
    { toFun := fun b i => ∑ j, ψ (eval x (pderiv j (f i.1))) * b j
      map_add' := fun a b => by
        funext i
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r b => by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  have hφ : ∀ b i, φ b i = ∑ j, ψ (eval x (pderiv j (f i.1))) * b j := fun b i => rfl
  have hcard : Fintype.card S < n := by
    rw [Fintype.card_subtype, Finset.card_filter]
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) hdeg
    split_ifs with h <;> omega
  have hker : LinearMap.ker φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact hcard)
  obtain ⟨b, hbker, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker] at hbker
  let y : Fin n → ZMod (p ^ 2) := fun j => ((b j).val : ZMod (p ^ 2))
  have hψy : ∀ j, ψ (y j) = b j := by
    intro j
    simp only [y, map_natCast, ZMod.natCast_zmod_val]
  have key : ∀ z : ZMod (p ^ 2), ψ z = 0 → (p : ZMod (p ^ 2)) * z = 0 := by
    intro z hz
    have h1 : ψ ((z.val : ℕ) : ZMod (p ^ 2)) = 0 := by rwa [ZMod.natCast_zmod_val]
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at h1
    obtain ⟨m, hm⟩ := h1
    rw [← ZMod.natCast_zmod_val z, hm]
    push_cast
    linear_combination (m : ZMod (p ^ 2)) * p_sq_zero (p := p)
  have hsol : ∀ i, eval (x + (p : ZMod (p ^ 2)) • y) (f i) = 0 := by
    intro i
    rw [taylor, hx i, zero_add]
    by_cases hd : (f i).totalDegree = 0
    · rw [totalDegree_eq_zero_iff_eq_C.mp hd]
      simp
    · apply key
      have h := congrFun hbker ⟨i, hd⟩
      rw [hφ] at h
      rw [map_sum]
      simp only [map_mul, hψy]
      exact h
  have hne : x + (p : ZMod (p ^ 2)) • y ≠ x := by
    intro h
    apply hb0
    funext j
    have hj : (p : ZMod (p ^ 2)) * y j = 0 := by
      have := congrFun h j
      simpa using this
    have h2 : ((p * (b j).val : ℕ) : ZMod (p ^ 2)) = 0 := by
      push_cast
      exact hj
    rw [ZMod.natCast_eq_zero_iff, pow_two] at h2
    have h3 := Nat.dvd_of_mul_dvd_mul_left hp.pos h2
    have h4 : (b j).val = 0 := Nat.eq_zero_of_dvd_of_lt h3 (ZMod.val_lt (b j))
    simpa [ZMod.val_eq_zero] using h4
  exact hne (huniq _ hsol)

end CW259173

theorem OMA.solution : type_of% @OMA.S_mo_259173.main := by
  intro p hp n k f hdeg
  exact CW259173.main_thm p hp n k f hdeg
