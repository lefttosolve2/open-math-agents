import OMAStatements.S_mo_311103
import Mathlib

/-!
# Proof of mo-311103: Galois action on geometric points of Spec F₃[T]/(T² + 1)

Constructs the induced action `ρ` of `Gal(K / ZMod 3)` on `H = X → ZMod 2`, characterizes
primitive idempotents as Dirac indicators `delta x`, and exhibits the Frobenius automorphism
`t ↦ t^3` swapping the two square roots of `-1` in `AlgebraicClosure (ZMod 3)`.
-/

namespace OMA.P_mo_311103

open OMA.S_mo_311103

private noncomputable def act (g : K ≃ₐ[ZMod 3] K) (x : X) : X :=
  ⟨g x.val, by rw [← map_pow, x.property]; simp⟩

private lemma act_mul (g h : K ≃ₐ[ZMod 3] K) (x : X) :
    act (g * h) x = act g (act h x) :=
  Subtype.ext rfl

private lemma act_one (x : X) : act 1 x = x :=
  Subtype.ext rfl

private noncomputable def rhoEquiv (g : K ≃ₐ[ZMod 3] K) : H ≃+* H where
  toFun f x := f (act g⁻¹ x)
  invFun f x := f (act g x)
  left_inv f := funext fun x => congrArg f (by rw [← act_mul, inv_mul_cancel, act_one])
  right_inv f := funext fun x => congrArg f (by rw [← act_mul, mul_inv_cancel, act_one])
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private noncomputable def rho : (K ≃ₐ[ZMod 3] K) →* (H ≃+* H) where
  toFun := rhoEquiv
  map_one' := by
    ext f x
    change f (act (1 : K ≃ₐ[ZMod 3] K)⁻¹ x) = f x
    rw [inv_one, act_one]
  map_mul' g h := by
    ext f x
    change f (act (g * h)⁻¹ x) = f (act h⁻¹ (act g⁻¹ x))
    rw [mul_inv_rev, act_mul]

private lemma delta_mul_delta (x : X) : delta x * delta x = delta x := by
  ext y
  dsimp [delta]
  split_ifs <;> simp

private lemma delta_ne_zero (x : X) : delta x ≠ 0 := by
  intro h0
  have hx := congrFun h0 x
  simp [delta] at hx

private lemma primitive_iff (e : H) : Primitive e ↔ ∃! x : X, delta x = e := by
  constructor
  · rintro ⟨-, hne, hprim⟩
    have hex : ∃ x : X, e x ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    obtain ⟨x, hx⟩ := hex
    have hx1 : e x = 1 := by
      have hcases : e x = 0 ∨ e x = 1 := by
        match e x with
        | ⟨0, _⟩ => left; rfl
        | ⟨1, _⟩ => right; rfl
      exact hcases.resolve_left hx
    have hmul : delta x * e = delta x := by
      ext y
      dsimp [delta]
      split_ifs with hy
      · subst hy; simp [hx1]
      · simp
    have hdx : delta x = e :=
      (hprim (delta x) (delta_mul_delta x) hmul).resolve_left (delta_ne_zero x)
    refine ⟨x, hdx, fun y hy => ?_⟩
    have hval := congrFun (hy.trans hdx.symm) y
    simp only [delta, ↓reduceIte] at hval
    by_contra hne_xy
    simp [hne_xy] at hval
  · rintro ⟨x, rfl, -⟩
    refine ⟨delta_mul_delta x, delta_ne_zero x, fun f _ hfe => ?_⟩
    have hf0 : ∀ y : X, y ≠ x → f y = 0 := by
      intro y hy
      have hval := congrFun hfe y
      simp only [Pi.mul_apply, delta, if_neg hy, mul_zero] at hval
      exact hval.symm
    have hx_cases : f x = 0 ∨ f x = 1 := by
      match f x with
      | ⟨0, _⟩ => left; rfl
      | ⟨1, _⟩ => right; rfl
    rcases hx_cases with hx0 | hx1
    · left
      ext y
      by_cases hy : y = x
      · subst hy; exact hx0
      · exact hf0 y hy
    · right
      ext y
      dsimp [delta]
      split_ifs with hy
      · subst hy; exact hx1
      · exact hf0 y hy

private noncomputable def frobHom : K →ₐ[ZMod 3] K where
  toFun t := t ^ 3
  map_one' := one_pow 3
  map_mul' x y := mul_pow x y 3
  map_zero' := zero_pow (by norm_num)
  map_add' x y := by
    have : CharP K 3 := ((algebraMap (ZMod 3) K).charP_iff_charP 3).mp inferInstance
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact add_pow_char x y 3
  commutes' r := by
    rw [← map_pow]
    congr 1
    fin_cases r <;> rfl

theorem proof_main : ∃ ρ : Gal(K/ZMod 3) →* (H ≃+* H),
    (∀ g f (x : X), ρ g f ⟨g x.val, by rw [← map_pow, x.property]; simp⟩ = f x) ∧
    (∀ e : H, Primitive e ↔ ∃! x, delta x = e) ∧
    ∃ (g : Gal(K/ZMod 3)) (x y : X), x ≠ y ∧ (∀ z : X, z = x ∨ z = y) ∧ ρ g (delta x) = delta y := by
  refine ⟨rho, ?_, primitive_iff, ?_⟩
  · intro g f x
    change f (act g⁻¹ (act g x)) = f x
    rw [← act_mul, inv_mul_cancel, act_one]
  · have : CharP K 3 := ((algebraMap (ZMod 3) K).charP_iff_charP 3).mp inferInstance
    have hfrob_surj : Function.Surjective frobHom := by
      intro a
      have hint : IsIntegral (ZMod 3) a := Algebra.IsIntegral.isIntegral a
      let p : Polynomial (ZMod 3) := minpoly (ZMod 3) a
      have hp_ne : p ≠ 0 := minpoly.ne_zero hint
      let S := p.rootSet K
      have : Finite S := (p.rootSet_finite K)
      let fS : S → S := fun s => ⟨frobHom s.1, by
        have hs := s.2
        rw [Polynomial.mem_rootSet] at hs ⊢
        refine ⟨hp_ne, ?_⟩
        rw [Polynomial.aeval_algHom, AlgHom.comp_apply]
        simp [hs.2]⟩
      have hfS_inj : Function.Injective fS := by
        intro s1 s2 hs
        exact Subtype.ext (frobHom.injective (congrArg Subtype.val hs))
      have hfS_surj : Function.Surjective fS := Finite.surjective_of_injective hfS_inj
      have ha_mem : a ∈ S := by
        rw [Polynomial.mem_rootSet]
        exact ⟨hp_ne, minpoly.aeval (ZMod 3) a⟩
      obtain ⟨b, hb⟩ := hfS_surj ⟨a, ha_mem⟩
      exact ⟨b.1, congrArg Subtype.val hb⟩
    let g : K ≃ₐ[ZMod 3] K := AlgEquiv.ofBijective frobHom ⟨frobHom.injective, hfrob_surj⟩
    have hsplit : ∃ x0 : K, x0 ^ 2 + 1 = 0 := by
      have hdeg : (Polynomial.X ^ 2 + (1 : Polynomial K)).degree ≠ 0 := by
        rw [show (1 : Polynomial K) = Polynomial.C 1 from rfl,
          Polynomial.degree_X_pow_add_C (by norm_num) (1 : K)]
        norm_num
      obtain ⟨x0, hx0⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + (1 : Polynomial K)) hdeg
      refine ⟨x0, ?_⟩
      simpa using hx0
    obtain ⟨x0, hx0⟩ := hsplit
    have hx_sq : x0 ^ 2 = -1 := eq_neg_of_add_eq_zero_left hx0
    let x : X := ⟨x0, hx_sq⟩
    let y : X := ⟨-x0, by rw [neg_sq]; exact hx_sq⟩
    have htwo_ne : (2 : K) ≠ 0 := by
      intro h2
      have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
      have h1 : (1 : K) = 0 := by linear_combination h3 - h2
      exact one_ne_zero h1
    have hxy : x ≠ y := by
      intro heq
      have hval : x0 = -x0 := congrArg Subtype.val heq
      have h2x : (2 : K) * x0 = 0 := by linear_combination hval
      have hx00 : x0 = 0 := (mul_eq_zero.mp h2x).resolve_left htwo_ne
      rw [hx00, zero_pow (by norm_num)] at hx_sq
      exact one_ne_zero (neg_eq_zero.mp hx_sq.symm)
    refine ⟨g, x, y, hxy, ?_, ?_⟩
    · intro z
      have hmul0 : (z.1 - x0) * (z.1 + x0) = 0 := by
        calc (z.1 - x0) * (z.1 + x0) = z.1 ^ 2 - x0 ^ 2 := by ring
          _ = -1 - (-1) := by rw [z.2, hx_sq]
          _ = 0 := sub_self _
      rcases mul_eq_zero.mp hmul0 with hz | hz
      · left; exact Subtype.ext (sub_eq_zero.mp hz)
      · right; exact Subtype.ext (eq_neg_of_add_eq_zero_left hz)
    · have hg_x : g x0 = -x0 := by
        change x0 ^ 3 = -x0
        calc x0 ^ 3 = x0 ^ 2 * x0 := by ring
          _ = -1 * x0 := by rw [hx_sq]
          _ = -x0 := by ring
      have hact : act g x = y := Subtype.ext hg_x
      ext z
      dsimp [rho, rhoEquiv, delta]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; rw [← hact, ← h1, ← act_mul, mul_inv_cancel, act_one]
      · exfalso; apply h1; rw [h2, ← hact, ← act_mul, inv_mul_cancel, act_one]
      · rfl

end OMA.P_mo_311103

theorem OMA.solution : type_of% @OMA.S_mo_311103.main := OMA.P_mo_311103.proof_main
