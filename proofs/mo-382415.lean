import OMAStatements.S_mo_382415
import Mathlib

-- Problem: mo-382415
-- Upstream: https://mathoverflow.net/questions/382415
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open scoped TensorProduct
open OMA.S_mo_382415

namespace OMA.Aux_mo_382415

variable {R : Type} [CommRing R]
variable {P A B C X Y Z : Type}
  [AddCommGroup P] [Module R P] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z]

lemma square :
    (∀ (E : A →ₗ[R] P →ₗ[R] P) (m : A →ₗ[R] A →ₗ[R] A)
       (u : A →ₗ[R] X →ₗ[R] X) (D J : Module.End R P) (S : P →ₗ[R] P ⊗[R] A),
       (∀ a b x, u b (u a x) = u (m a b) x) →
       (∀ x, D (J x) = -J (D x)) →
       (∀ x, S (J x) = -(TensorProduct.map J LinearMap.id) (S x)) →
       (∀ a x, S (E a x) = -(J x ⊗ₜ[R] a)) →
       (∀ x, S x = 0 → S (D x) = 0) →
       (∀ a x, ∃ h, S h = 0 ∧ D (E a x) = E a (D x) + joinLast E m a (S x) + h) →
       (∀ x, J (J x) = x) →
       (∀ a x (l : Module.Dual R X),
         lastTerm S u (E a x ⊗ₜ[R] l) = -(J x ⊗ₜ[R] l.comp (u a))) ∧
       (total D S u).comp (total D S u) =
         TensorProduct.map (D.comp D) (LinearMap.id : Module.End R (Module.Dual R X)) ∧
       (D.comp D = 0 → (total D S u).comp (total D S u) = 0)) := by
  intro E m u D J S hu hD hJ hE hk hd hj
  have he (a : A) (x : P) (l : Module.Dual R X) :
      lastTerm S u (E a x ⊗ₜ[R] l) = -(J x ⊗ₜ[R] l.comp (u a)) := by
    simp only [lastTerm, LinearMap.comp_apply, TensorProduct.map_tmul, hE,
      LinearMap.id_apply, TensorProduct.neg_tmul, map_neg]
    rfl
  have hz (x : P) (hx : S x = 0) (l : Module.Dual R X) :
      lastTerm S u (x ⊗ₜ[R] l) = 0 := by
    simp [lastTerm, hx]
  have hm (a : A) (x : P) (l : Module.Dual R X) :
      lastTerm S u (joinLast E m a (S x) ⊗ₜ[R] l) =
        lastTerm S u (J x ⊗ₜ[R] l.comp (u a)) := by
    conv_rhs =>
      unfold lastTerm
      rw [LinearMap.comp_apply, TensorProduct.map_tmul, hJ, LinearMap.id_apply]
    generalize S x = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t r ht hr =>
      simp only [map_add, TensorProduct.add_tmul, neg_add, ht, hr]
    | tmul y b =>
      change lastTerm S u (E (m b a) y ⊗ₜ[R] l) = _
      rw [he, TensorProduct.map_tmul, TensorProduct.neg_tmul, map_neg]
      have h : (l.comp (u a)).comp (u b) = l.comp (u (m b a)) := by
        ext z
        simp [hu]
      rw [← h]
      rfl
  have hs : (total D S u).comp (total D S u) =
      TensorProduct.map (D.comp D) (LinearMap.id : Module.End R (Module.Dual R X)) := by
    ext x l
    let F := (total D S u).comp (total D S u) -
      TensorProduct.map (D.comp D) (LinearMap.id : Module.End R (Module.Dual R X))
    apply sub_eq_zero.mp
    change F (x ⊗ₜ[R] l) = 0
    have H (t : P ⊗[R] A) : ∃ y, S y = t ∧ F (y ⊗ₜ[R] l) = 0 := by
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | add t r ht hr =>
        obtain ⟨y, hy, fy⟩ := ht
        obtain ⟨z, hz', fz⟩ := hr
        exact ⟨y + z, by simp [hy, hz', TensorProduct.add_tmul, fy, fz]⟩
      | tmul y a =>
        refine ⟨E a (-J y), by simp [hE, hj], ?_⟩
        generalize -J y = z
        obtain ⟨w, hw, hw'⟩ := hd a z
        simp only [F, LinearMap.sub_apply, LinearMap.comp_apply, total, LinearMap.add_apply,
          TensorProduct.map_tmul, LinearMap.id_apply, he, map_add, map_neg, hw',
          TensorProduct.add_tmul, hz w hw, hm, hD, TensorProduct.neg_tmul]
        abel
    obtain ⟨y, hy, fy⟩ := H (S x)
    have hxy : S (x - y) = 0 := by simp [hy]
    have hf : F ((x - y) ⊗ₜ[R] l) = 0 := by
      simp only [F, LinearMap.sub_apply, LinearMap.comp_apply, total, LinearMap.add_apply,
        TensorProduct.map_tmul, LinearMap.id_apply, hz _ hxy, hz _ (hk _ hxy), add_zero,
        sub_self]
    simpa only [TensorProduct.sub_tmul, map_sub, fy, sub_zero] using hf
  exact ⟨he, hs, fun h => by rw [hs, h, TensorProduct.map_zero_left]⟩

end OMA.Aux_mo_382415

theorem OMA.solution : type_of% @OMA.S_mo_382415.main := by
  intro R _ P A B C X Y Z _ _ _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩, OMA.Aux_mo_382415.square, ?_⟩
  · intro p q j i r word hr hq
    have hi : i ≤ q := by omega
    simp [fits, List.sum_append, hi, hq]
    grind
  · intro u f
    refine ⟨TensorProduct.lift (u.flip.comp f), fun _ _ => rfl, ?_, fun _ _ _ => rfl⟩
    apply TensorProduct.ext_threefold
    intros
    rfl
  · intro mul u v w h
    ext x a b l
    change x ⊗ₜ[R] (l.comp (v b)).comp (u a) = x ⊗ₜ[R] l.comp (w (mul a b))
    congr 1
    ext z
    simp [h]
  · intro p q h
    simp [fits, h, show p + 1 ≤ q by omega, show p ≤ q by omega]
  · intro a b x
    simp [act]
    ring
  · intro h
    let l : Module.Dual ℂ ℂ := LinearMap.id
    have e := LinearMap.congr_fun h (((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) ⊗ₜ[ℂ] (1 : ℂ) ⊗ₜ[ℂ] l)
    have he := congrArg (pairing (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) e
    change act 1 (act 1 1) = pairing (LinearMap.id : ℂ →ₗ[ℂ] ℂ) 0 at he
    simp [act] at he
  · intro u x a c
    constructor
    · rintro ⟨L, h⟩
      simpa using (h 0).symm
    · rintro rfl
      exact ⟨(u a).comp (LinearMap.applyₗ x), fun f => by simp⟩
