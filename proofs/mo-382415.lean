-- Upstream: statements/mo-382415.lean (declaration OMA.S_mo_382415.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_382415
import Mathlib

namespace OMA.S_mo_382415
open scoped TensorProduct

variable {R : Type} [CommRing R]
variable {P A B C X Y Z : Type}
  [AddCommGroup P] [Module R P] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z]

theorem sb_face (P : Type) [AddCommGroup P] [Module R P] (u : A →ₗ[R] X →ₗ[R] Y) (x : P) (a : A)
    (l : Module.Dual R Y) : face P u ((x ⊗ₜ[R] a) ⊗ₜ[R] l) = x ⊗ₜ[R] (l.comp (u a)) := by
  simp [face, capMap]
  rfl

theorem sb_merge (P Z : Type) [AddCommGroup P] [Module R P] [AddCommGroup Z] [Module R Z]
    (mul : A →ₗ[R] B →ₗ[R] C) (x : P) (a : A) (b : B) (l : Module.Dual R Z) :
    merge P Z mul (((x ⊗ₜ[R] a) ⊗ₜ[R] b) ⊗ₜ[R] l) = (x ⊗ₜ[R] mul a b) ⊗ₜ[R] l := by
  simp [merge]

theorem sb_main :
    (∀ (p q j i r : ℕ) (word : List ℕ), 0 < r → i + r ≤ q →
      (fits p q j (word ++ [r]) (i+r) ↔ fits p q j word i) ∧
      ¬ (fits p q j (word ++ [r]) i ∧ fits p q j word (i+r))) ∧
    (∀ (u : A →ₗ[R] X →ₗ[R] Y) (f : P →ₗ[R] X),
      ∃ g : P ⊗[R] A →ₗ[R] Y,
        (∀ x a, g (x ⊗ₜ[R] a) = u a (f x)) ∧
        (pairing f).comp (face P u) = pairing g ∧
        (∀ x a (l : Module.Dual R Y),
          face P u ((x ⊗ₜ[R] a) ⊗ₜ[R] l) = x ⊗ₜ[R] (l.comp (u a)))) ∧
    (∀ (mul : A →ₗ[R] B →ₗ[R] C) (u : A →ₗ[R] X →ₗ[R] Y)
       (v : B →ₗ[R] Y →ₗ[R] Z) (w : C →ₗ[R] X →ₗ[R] Z),
       (∀ a b x, v b (u a x) = w (mul a b) x) →
       (face P u).comp (face (P ⊗[R] A) v) = (face P w).comp (merge P Z mul)) ∧
    ((∀ p q : ℕ, p + 2 ≤ q →
        fits p q p [1,1] (p+2) ∧ fits p q p [1] (p+1) ∧ fits p q p [] p) ∧
      (∀ a b x, act b (act a x) = act (act a b) x) ∧
      (face ℂ act).comp (face (ℂ ⊗[ℂ] ℂ) act) ≠ 0) ∧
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
       (D.comp D = 0 → (total D S u).comp (total D S u) = 0)) ∧
    (∀ (u : A →ₗ[R] X →ₗ[R] Y) (x : P) (a : A) (c : Y),
      (∃ L : (P →ₗ[R] X) →ₗ[R] Y, ∀ f, L f = u a (f x) - c) ↔ c = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q j i r word hr hiq
    constructor
    · simp only [fits, List.mem_append, List.mem_singleton, List.sum_append, List.sum_cons,
        List.sum_nil]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h1, by omega, fun t ht => h3 t (Or.inl ht), by omega⟩
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨h1, hiq, ?_, by omega⟩
        rintro t (ht | rfl)
        · exact h3 t ht
        · exact hr
    · simp only [fits, List.sum_append, List.sum_cons, List.sum_nil]
      rintro ⟨⟨_, _, _, h1⟩, ⟨_, _, _, h2⟩⟩
      omega
  · intro u f
    refine ⟨TensorProduct.lift (u.flip ∘ₗ f), fun x a => by simp, ?_, fun x a l => sb_face P u x a l⟩
    apply TensorProduct.ext_threefold
    intro x a l
    simp [pairing, sb_face]
  · intro mul u v w h
    apply TensorProduct.ext_fourfold
    intro x a b l
    simp only [LinearMap.comp_apply, sb_face, sb_merge]
    congr 1
    ext t
    simp [h]
  · refine ⟨fun p q h => ?_, fun a b x => ?_, ?_⟩
    · simp only [fits]
      refine ⟨⟨le_rfl, h, by simp, by simp⟩, ⟨le_rfl, by omega, by simp, by simp⟩,
        ⟨le_rfl, by omega, by simp, by simp⟩⟩
    · simp [act]
      ring
    · intro h0
      have h1 := LinearMap.congr_fun h0 (((1 ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] (LinearMap.id : Module.Dual ℂ ℂ))
      rw [LinearMap.comp_apply, sb_face, sb_face, LinearMap.zero_apply] at h1
      have h2 := congrArg (TensorProduct.lid ℂ (Module.Dual ℂ ℂ)) h1
      rw [TensorProduct.lid_tmul, map_zero, one_smul] at h2
      have h3 := LinearMap.congr_fun h2 1
      simp [act] at h3
  · intro E m u D J S hu hDJ hSJ hSE hker hDE hJJ
    have hLT : ∀ y (l' : Module.Dual R X), lastTerm S u (y ⊗ₜ[R] l') = face P u (S y ⊗ₜ[R] l') := by
      intro y l'
      simp [lastTerm]
    have hL : ∀ a x (l : Module.Dual R X), lastTerm S u (E a x ⊗ₜ[R] l) = -(J x ⊗ₜ[R] l.comp (u a)) := by
      intro a x l
      rw [hLT, hSE, TensorProduct.neg_tmul, map_neg, sb_face]
    have hT : ∀ y (l' : Module.Dual R X), total D S u (y ⊗ₜ[R] l') = D y ⊗ₜ[R] l' + lastTerm S u (y ⊗ₜ[R] l') := by
      intro y l'
      simp [total]
    have key : ∀ (l : Module.Dual R X) (x : P), ((total D S u).comp (total D S u)) (x ⊗ₜ[R] l) =
        TensorProduct.map (D.comp D) LinearMap.id (x ⊗ₜ[R] l) := by
      intro l
      let G : P →ₗ[R] P ⊗[R] Module.Dual R X :=
        ((total D S u).comp (total D S u) - TensorProduct.map (D.comp D) LinearMap.id) ∘ₗ
          (TensorProduct.mk R P (Module.Dual R X)).flip l
      have hG : ∀ x, G x = (total D S u) ((total D S u) (x ⊗ₜ[R] l)) - D (D x) ⊗ₜ[R] l := by
        intro x
        simp [G]
      have hK0 : ∀ x', S x' = 0 → G x' = 0 := by
        intro x' hx
        rw [hG, hT, hLT, hx, TensorProduct.zero_tmul, map_zero, add_zero, hT, hLT, hker x' hx,
          TensorProduct.zero_tmul, map_zero, add_zero, sub_self]
      have hJL : ∀ (a : A) (w : P ⊗[R] A), lastTerm S u (joinLast E m a w ⊗ₜ[R] l) =
          face P u ((-(TensorProduct.map J LinearMap.id w)) ⊗ₜ[R] l.comp (u a)) := by
        intro a w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul y b =>
          have hj : joinLast E m a (y ⊗ₜ[R] b) = E (m b a) y := by simp [joinLast]
          rw [hj, hL, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.neg_tmul, map_neg,
            sb_face]
          congr 2
          ext t
          simp [hu]
        | add w1 w2 h1 h2 =>
          rw [map_add, TensorProduct.add_tmul, map_add, h1, h2, map_add, neg_add,
            TensorProduct.add_tmul, map_add]
      have hKE : ∀ a z, G (E a z) = 0 := by
        intro a z
        obtain ⟨h, hh, hd⟩ := hDE a z
        have hJD : J (D z) = -D (J z) := by rw [hDJ z, neg_neg]
        have e1 : total D S u (E a z ⊗ₜ[R] l) = D (E a z) ⊗ₜ[R] l - J z ⊗ₜ[R] l.comp (u a) := by
          rw [hT, hL, sub_eq_add_neg]
        have e2a : lastTerm S u (D (E a z) ⊗ₜ[R] l) = D (J z) ⊗ₜ[R] l.comp (u a) +
            face P u ((-(TensorProduct.map J LinearMap.id (S z))) ⊗ₜ[R] l.comp (u a)) := by
          rw [hd, TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add, hL, hJL, hLT h,
            hh, TensorProduct.zero_tmul, map_zero, add_zero, hJD, TensorProduct.neg_tmul, neg_neg]
        have e3 : total D S u (J z ⊗ₜ[R] l.comp (u a)) = D (J z) ⊗ₜ[R] l.comp (u a) +
            face P u ((-(TensorProduct.map J LinearMap.id (S z))) ⊗ₜ[R] l.comp (u a)) := by
          rw [hT, hLT, hSJ]
        rw [hG, e1, map_sub, hT, e2a, e3]
        abel
      have hSPhi : ∀ w : P ⊗[R] A, S (TensorProduct.lift (E.flip ∘ₗ J) w) = -w := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul y b => simp [hSE, hJJ]
        | add w1 w2 h1 h2 => rw [map_add, map_add, h1, h2, neg_add]
      have hGPhi : ∀ w : P ⊗[R] A, G (TensorProduct.lift (E.flip ∘ₗ J) w) = 0 := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul y b =>
          have : TensorProduct.lift (E.flip ∘ₗ J) (y ⊗ₜ[R] b) = E b (J y) := by simp
          rw [this, hKE]
        | add w1 w2 h1 h2 => rw [map_add, map_add, h1, h2, add_zero]
      intro x
      have hx : S (x + TensorProduct.lift (E.flip ∘ₗ J) (S x)) = 0 := by
        rw [map_add, hSPhi, add_neg_cancel]
      have h0 := hK0 _ hx
      rw [map_add, hGPhi, add_zero] at h0
      have h0' : G x = 0 := h0
      rw [hG, sub_eq_zero] at h0'
      rw [LinearMap.comp_apply, h0']
      simp
    have hsq : (total D S u).comp (total D S u) =
        TensorProduct.map (D.comp D) (LinearMap.id : Module.End R (Module.Dual R X)) :=
      TensorProduct.ext' fun x l => key l x
    refine ⟨hL, hsq, fun hD => ?_⟩
    rw [hsq, hD]
    apply TensorProduct.ext'
    intro x l
    simp
  · intro u x a c
    constructor
    · rintro ⟨L, hL⟩
      have h := hL 0
      rw [map_zero, LinearMap.zero_apply, map_zero, zero_sub] at h
      exact neg_eq_zero.mp h.symm
    · rintro rfl
      exact ⟨(u a) ∘ₗ (LinearMap.applyₗ x), fun f => by simp⟩


end OMA.S_mo_382415

theorem OMA.solution : type_of% @OMA.S_mo_382415.main := OMA.S_mo_382415.sb_main
