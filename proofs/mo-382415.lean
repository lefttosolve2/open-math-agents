import OMAStatements.S_mo_382415
import Mathlib

/-!
Every clause is checked on pure tensors. For the square of the total map, the cross terms
vanish on the kernel of S and on the letters E a x; every element y splits as
(y + ψ (S y)) - ψ (S y) with ψ (p ⊗ a) = E a (J p), which lies in that span.
-/

open scoped TensorProduct in
open OMA.S_mo_382415 in
theorem OMA.solution : type_of% @OMA.S_mo_382415.main := by
  intro R _ P A _ _ X Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hface : ∀ (R' : Type) [CommRing R'] (P' A' X' Y' : Type) [AddCommGroup P'] [Module R' P']
      [AddCommGroup A'] [Module R' A'] [AddCommGroup X'] [Module R' X'] [AddCommGroup Y']
      [Module R' Y'] (u : A' →ₗ[R'] X' →ₗ[R'] Y') (x : P') (a : A') (l : Module.Dual R' Y'),
      face P' u ((x ⊗ₜ[R'] a) ⊗ₜ[R'] l) = x ⊗ₜ[R'] l.comp (u a) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q j i r word hr hq
    constructor
    · constructor
      · rintro ⟨h1, _, h3, h4⟩
        rw [List.sum_append, List.sum_singleton] at h4
        exact ⟨h1, by omega, fun t ht => h3 t (List.mem_append_left _ ht), by omega⟩
      · rintro ⟨h1, _, h3, h4⟩
        refine ⟨h1, by omega, fun t ht => ?_, ?_⟩
        · rcases List.mem_append.1 ht with h | h
          · exact h3 t h
          · rw [List.mem_singleton.1 h]
            exact hr
        · rw [List.sum_append, List.sum_singleton]
          omega
    · rintro ⟨⟨_, _, _, h1⟩, ⟨_, _, _, h2⟩⟩
      rw [List.sum_append, List.sum_singleton] at h1
      omega
  · intro u f
    refine ⟨TensorProduct.lift (u.flip ∘ₗ f), fun _ _ => rfl, ?_, fun x a l => hface R P A X Y u x a l⟩
    apply TensorProduct.ext_threefold
    intro x a l
    rw [LinearMap.comp_apply, hface]
    rfl
  · intro mul u v w h
    apply TensorProduct.ext_fourfold
    intro x a b l
    show face P u (face (P ⊗[R] A) v (((x ⊗ₜ[R] a) ⊗ₜ[R] b) ⊗ₜ[R] l)) =
      face P w ((x ⊗ₜ[R] mul a b) ⊗ₜ[R] l)
    rw [hface, hface, hface]
    congr 1
    exact LinearMap.ext fun y => congrArg l (h a b y)
  · refine ⟨fun _ _ h => ⟨⟨le_rfl, h, by simp, rfl⟩, ⟨le_rfl, by omega, by simp, rfl⟩,
      ⟨le_rfl, by omega, by simp, rfl⟩⟩, fun _ _ _ => ?_, ?_⟩
    · simp only [act, LinearMap.mul_apply']
      ring
    · intro h
      have h1 := congrArg (pairing (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
        (LinearMap.congr_fun h ((((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) ⊗ₜ[ℂ] (1 : ℂ)) ⊗ₜ[ℂ]
          (LinearMap.id : Module.Dual ℂ ℂ)))
      rw [LinearMap.comp_apply, hface, hface, LinearMap.zero_apply, map_zero] at h1
      simp [pairing, act] at h1
  · intro E m u D J S hu hDJ hSJ hSE hSD hDE hJJ
    have hTdef : ∀ (z : P) (l : Module.Dual R X),
        lastTerm S u (z ⊗ₜ[R] l) = face P u (S z ⊗ₜ[R] l) := fun _ _ => rfl
    have hT : ∀ a x (l : Module.Dual R X),
        lastTerm S u (E a x ⊗ₜ[R] l) = -(J x ⊗ₜ[R] l.comp (u a)) := by
      intro a x l
      rw [hTdef, hSE, TensorProduct.neg_tmul, map_neg, hface]
    have hT0 : ∀ (z : P) (l : Module.Dual R X), S z = 0 → lastTerm S u (z ⊗ₜ[R] l) = 0 := by
      intro z l hz
      rw [hTdef, hz, TensorProduct.zero_tmul, map_zero]
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : P → Module.Dual R X → P ⊗[R] Module.Dual R X, ∀ y l,
        Φ y l = lastTerm S u (D y ⊗ₜ[R] l) +
          TensorProduct.map D LinearMap.id (lastTerm S u (y ⊗ₜ[R] l)) +
          lastTerm S u (lastTerm S u (y ⊗ₜ[R] l)) := ⟨_, fun _ _ => rfl⟩
    have hadd : ∀ y₁ y₂ l, Φ (y₁ + y₂) l = Φ y₁ l + Φ y₂ l := by
      intro y₁ y₂ l
      simp only [hΦ, map_add, TensorProduct.add_tmul]
      abel
    have hA : ∀ y l, S y = 0 → Φ y l = 0 := by
      intro y l hy
      rw [hΦ, hT0 y l hy, hT0 (D y) l (hSD y hy)]
      simp only [map_zero, add_zero]
    have hK : ∀ a (l : Module.Dual R X) (t : P ⊗[R] A),
        lastTerm S u (joinLast E m a t ⊗ₜ[R] l) +
          face P u (TensorProduct.map J LinearMap.id t ⊗ₜ[R] l.comp (u a)) = 0 := by
      intro a l t
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.zero_tmul, add_zero]
      | tmul p b =>
        have hj : joinLast E m a (p ⊗ₜ[R] b) = E (m b a) p := rfl
        have hc : (l.comp (u a)).comp (u b) = l.comp (u (m b a)) :=
          LinearMap.ext fun y => congrArg l (hu b a y)
        rw [hj, hT, TensorProduct.map_tmul, hface, LinearMap.id_apply, hc, neg_add_cancel]
      | add t₁ t₂ h₁ h₂ =>
        simp only [map_add, TensorProduct.add_tmul]
        rw [add_add_add_comm, h₁, h₂, add_zero]
    have hB : ∀ a x l, Φ (E a x) l = 0 := by
      intro a x l
      obtain ⟨h, hh, hD⟩ := hDE a x
      have e1 : lastTerm S u (D (E a x) ⊗ₜ[R] l) =
          -(J (D x) ⊗ₜ[R] l.comp (u a)) + lastTerm S u (joinLast E m a (S x) ⊗ₜ[R] l) := by
        rw [hD, TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add, hT0 h l hh,
          add_zero, hT]
      have e2 : TensorProduct.map D LinearMap.id (lastTerm S u (E a x ⊗ₜ[R] l)) =
          J (D x) ⊗ₜ[R] l.comp (u a) := by
        rw [hT, map_neg, TensorProduct.map_tmul, hDJ, LinearMap.id_apply, TensorProduct.neg_tmul,
          neg_neg]
      have e3 : lastTerm S u (lastTerm S u (E a x ⊗ₜ[R] l)) =
          face P u (TensorProduct.map J LinearMap.id (S x) ⊗ₜ[R] l.comp (u a)) := by
        rw [hT, map_neg, hTdef, hSJ, TensorProduct.neg_tmul, map_neg, neg_neg]
      rw [hΦ, e1, e2, e3, show ∀ (w y z : P ⊗[R] Module.Dual R X), -w + y + w + z = y + z by
        intro w y z; abel, hK]
    obtain ⟨ψ, hψdef⟩ : ∃ ψ : P ⊗[R] A →ₗ[R] P, ψ = TensorProduct.lift (E.flip ∘ₗ J) :=
      ⟨_, rfl⟩
    have hψ : ∀ t, S (ψ t) = -t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, neg_zero]
      | tmul p a =>
        have hp : ψ (p ⊗ₜ[R] a) = E a (J p) := by rw [hψdef]; rfl
        rw [hp, hSE, hJJ]
      | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, neg_add]
    have hΦψ : ∀ t l, Φ (ψ t) l = 0 := by
      intro t l
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero, hA 0 l (map_zero S)]
      | tmul p a =>
        have hp : ψ (p ⊗ₜ[R] a) = E a (J p) := by rw [hψdef]; rfl
        rw [hp, hB]
      | add t₁ t₂ h₁ h₂ => rw [map_add, hadd, h₁, h₂, add_zero]
    have hmain : ∀ y (l : Module.Dual R X), Φ y l = 0 := by
      intro y l
      have h1 : Φ (y + ψ (S y)) l = 0 := hA _ l (by rw [map_add, hψ, add_neg_cancel])
      rw [hadd, hΦψ (S y) l, add_zero] at h1
      exact h1
    have hsq : (total D S u).comp (total D S u) =
        TensorProduct.map (D.comp D) (LinearMap.id : Module.End R (Module.Dual R X)) := by
      apply TensorProduct.ext'
      intro y l
      have h2 := hmain y l
      rw [hΦ] at h2
      simp only [total, LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
        LinearMap.id_apply, map_add]
      rw [← sub_eq_zero, ← h2]
      abel
    refine ⟨hT, hsq, fun h0 => ?_⟩
    rw [hsq, h0, TensorProduct.map_zero_left]
  · intro u x a c
    constructor
    · rintro ⟨L, hL⟩
      have h0 := hL 0
      simp only [map_zero, LinearMap.zero_apply, zero_sub] at h0
      exact neg_eq_zero.1 h0.symm
    · rintro rfl
      refine ⟨(u a) ∘ₗ LinearMap.applyₗ x, fun f => ?_⟩
      rw [sub_zero]
      rfl
