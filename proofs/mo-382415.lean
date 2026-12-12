import OMAStatements.S_mo_382415

open OMA.S_mo_382415
open scoped TensorProduct

namespace OMA.P_mo_382415

variable {R P A X Y : Type} [CommRing R]
  [AddCommGroup P] [Module R P] [AddCommGroup A] [Module R A]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

theorem face_tmul (u : A →ₗ[R] X →ₗ[R] Y) (x : P) (a : A) (l : Module.Dual R Y) :
    face P u ((x ⊗ₜ[R] a) ⊗ₜ[R] l) = x ⊗ₜ[R] l.comp (u a) := rfl

theorem pairing_tmul (f : P →ₗ[R] X) (x : P) (l : Module.Dual R X) :
    pairing f (x ⊗ₜ[R] l) = l (f x) := rfl

theorem signed_square
    (E : A →ₗ[R] P →ₗ[R] P) (m : A →ₗ[R] A →ₗ[R] A)
    (u : A →ₗ[R] X →ₗ[R] X) (D J : Module.End R P) (S : P →ₗ[R] P ⊗[R] A)
    (hu : ∀ a b x, u b (u a x) = u (m a b) x)
    (hDJ : ∀ x, D (J x) = -J (D x))
    (hSJ : ∀ x, S (J x) = -(TensorProduct.map J LinearMap.id) (S x))
    (hSE : ∀ a x, S (E a x) = -(J x ⊗ₜ[R] a))
    (hSD : ∀ x, S x = 0 → S (D x) = 0)
    (hD : ∀ a x, ∃ h, S h = 0 ∧ D (E a x) = E a (D x) + joinLast E m a (S x) + h)
    (hJ : ∀ x, J (J x) = x) :
    (∀ a x (l : Module.Dual R X),
      lastTerm S u (E a x ⊗ₜ[R] l) = -(J x ⊗ₜ[R] l.comp (u a))) ∧
    (total D S u).comp (total D S u) =
      TensorProduct.map (D.comp D) (LinearMap.id : Module.End R (Module.Dual R X)) := by
  let Q : Module.End R (P ⊗[R] A) := TensorProduct.map J LinearMap.id
  let K : P ⊗[R] A →ₗ[R] P := TensorProduct.lift E.flip
  let L := lastTerm S u
  let T := total D S u
  let H (l : Module.Dual R X) :=
    (face P u).comp ((TensorProduct.mk R (P ⊗[R] A) (Module.Dual R X)).flip l)
  have hH (l : Module.Dual R X) (x : P) (a : A) :
      H l (x ⊗ₜ[R] a) = x ⊗ₜ[R] l.comp (u a) := face_tmul u x a l
  have hL (x : P) (l : Module.Dual R X) : L (x ⊗ₜ[R] l) = H l (S x) := rfl
  have hT (x : P) (l : Module.Dual R X) :
      T (x ⊗ₜ[R] l) = D x ⊗ₜ[R] l + L (x ⊗ₜ[R] l) := rfl
  have hE (a : A) (x : P) (l : Module.Dual R X) :
      L (E a x ⊗ₜ[R] l) = -(J x ⊗ₜ[R] l.comp (u a)) := by
    rw [hL, hSE, map_neg, hH]
  refine ⟨hE, TensorProduct.ext' fun x l => ?_⟩
  let F := (T.comp T -
    TensorProduct.map (D.comp D) (LinearMap.id : Module.End R (Module.Dual R X))).comp
      ((TensorProduct.mk R P (Module.Dual R X)).flip l)
  change T.comp T (x ⊗ₜ[R] l) =
    TensorProduct.map (D.comp D) LinearMap.id (x ⊗ₜ[R] l)
  suffices F x = 0 by exact sub_eq_zero.mp this
  have hker (y : P) (hy : S y = 0) : F y = 0 := by
    change T (T (y ⊗ₜ[R] l)) - (D (D y) ⊗ₜ[R] l) = 0
    rw [hT y l, hL, hy, map_zero, add_zero, hT, hL, hSD y hy, map_zero, add_zero, sub_self]
  have hjoin (a : A) (t : P ⊗[R] A) :
      H l (S (joinLast E m a t)) = -H (l.comp (u a)) (Q t) := by
    have heq : (H l).comp (S.comp (joinLast E m a)) = -((H (l.comp (u a))).comp Q) := by
      apply TensorProduct.ext'
      intro y b
      change H l (S (E (m b a) y)) = -H (l.comp (u a)) (J y ⊗ₜ[R] b)
      rw [hSE, map_neg, hH, hH]
      congr 2
      exact LinearMap.ext fun z => congrArg l (hu b a z).symm
    exact DFunLike.congr_fun heq t
  have happend (a : A) (y : P) : F (E a y) = 0 := by
    obtain ⟨k, hk, hDy⟩ := hD a y
    have hc : L (D (E a y) ⊗ₜ[R] l) =
        -(J (D y) ⊗ₜ[R] l.comp (u a)) + L (J y ⊗ₜ[R] l.comp (u a)) := by
      rw [hDy, TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add, hE,
        hL (joinLast E m a (S y)), hjoin, hL k, hk, map_zero, add_zero,
        hL (J y), hSJ, map_neg]
    have hTE : T (E a y ⊗ₜ[R] l) = D (E a y) ⊗ₜ[R] l - J y ⊗ₜ[R] l.comp (u a) := by
      rw [hT, hE, sub_eq_add_neg]
    change T (T (E a y ⊗ₜ[R] l)) - (D (D (E a y)) ⊗ₜ[R] l) = 0
    rw [hTE, map_sub, hT, hT, hc, hDJ, TensorProduct.neg_tmul]
    abel
  have hK (t : P ⊗[R] A) : F (K t) = 0 := by
    have heq : F.comp K = 0 := TensorProduct.ext' fun y a => happend a y
    exact DFunLike.congr_fun heq t
  have hSK (t : P ⊗[R] A) : S (K t) = -Q t := by
    have heq : S.comp K = -Q := TensorProduct.ext' fun y a => hSE a y
    exact DFunLike.congr_fun heq t
  have hQQ (t : P ⊗[R] A) : Q (Q t) = t := by
    have heq : Q.comp Q = LinearMap.id := TensorProduct.ext' fun y a => by
      change J (J y) ⊗ₜ[R] a = y ⊗ₜ[R] a
      rw [hJ]
    exact DFunLike.congr_fun heq t
  have hz : S (x + K (Q (S x))) = 0 := by
    rw [map_add, hSK, hQQ, add_neg_cancel]
  have hf := hker _ hz
  rw [map_add, hK, add_zero] at hf
  exact hf

end OMA.P_mo_382415

open OMA.P_mo_382415

theorem OMA.solution : type_of% @OMA.S_mo_382415.main := by
  intro R _ P A B C X Y Z _ _ _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q j i r word hr hq
    have hp : (∀ t ∈ word ++ [r], 0 < t) ↔ (∀ t ∈ word, 0 < t) := by
      constructor
      · intro h t ht
        exact h t (List.mem_append.mpr (Or.inl ht))
      · intro h t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact h t ht
        · simpa only [List.mem_singleton.mp ht] using hr
    simp only [fits, List.sum_append, List.sum_cons, List.sum_nil, add_zero, hp]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨hj, _, hw, hs⟩
      exact ⟨hj, by omega, hw, by omega⟩
    · rintro ⟨hj, _, hw, hs⟩
      exact ⟨hj, hq, hw, by omega⟩
    · rintro ⟨⟨_, _, _, hs⟩, ⟨_, _, _, ht⟩⟩
      omega
  · intro u f
    let g := TensorProduct.lift (u.flip.comp f)
    refine ⟨g, fun _ _ => rfl, TensorProduct.ext_threefold fun _ _ _ => rfl, face_tmul u⟩
  · intro mul u v w h
    apply TensorProduct.ext_fourfold
    intro x a b l
    change x ⊗ₜ[R] (l.comp (v b)).comp (u a) = x ⊗ₜ[R] l.comp (w (mul a b))
    congr 1
    exact LinearMap.ext fun z => congrArg l (h a b z)
  · refine ⟨?_, ?_, ?_⟩
    · intro p q h
      simp [fits] <;> omega
    · intro a b x
      change b * (a * x) = (a * b) * x
      ring
    · intro h
      let l : Module.Dual ℂ ℂ := LinearMap.id
      have e := congrArg (pairing l) (DFunLike.congr_fun h
        ((((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) ⊗ₜ[ℂ] (1 : ℂ)) ⊗ₜ[ℂ] l))
      simp only [LinearMap.comp_apply, face_tmul, pairing_tmul, LinearMap.zero_apply, map_zero] at e
      change (1 : ℂ) * (1 * 1) = 0 at e
      simpa using e
  · intro E m u D J S hu hDJ hSJ hSE hSD hD hJ
    obtain ⟨hface, hsquare⟩ := signed_square E m u D J S hu hDJ hSJ hSE hSD hD hJ
    refine ⟨hface, hsquare, fun hz => ?_⟩
    rw [hsquare, hz, TensorProduct.map_zero_left]
  · intro u x a c
    constructor
    · rintro ⟨L, hL⟩
      simpa using (hL 0).symm
    · rintro rfl
      exact ⟨(u a).comp (LinearMap.applyₗ (R := R) x), fun f => (sub_zero _).symm⟩
