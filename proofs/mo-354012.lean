import OMAStatements.S_mo_354012
import Mathlib
namespace OMA.S_mo_354012

theorem finSumR_eq {R : Type} [CommRing R] : ∀ {n : ℕ} (f : Fin n → R),
    finSumR 0 f = ∑ i, f i
  | 0, f => by simp [finSumR]
  | n + 1, f => by rw [finSumR, finSumR_eq, Fin.sum_univ_castSucc]

theorem sb_eq {R : Type} [CommRing R] (c : Fin 8 → Fin 8 → Fin 8 → Int) (x y : Fin 8 → R)
    (k : Fin 8) : structBracket c x y k = ∑ i, ∑ j, x i * y j * (c i j k : R) := by
  simp only [structBracket, finSumR_eq]

theorem pcJ {R : Type} [CommRing R] (x : Fin 8 → R) :
    pairComplexJ x = ![-x 1, x 0, -x 3, x 2, -x 5, x 4, -x 7, x 6] := by
  funext k; fin_cases k <;> rfl

set_option maxHeartbeats 4000000 in
theorem su3_tab : ∀ i j k, su3Const i j k = (![![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0, 0, 0], ![0, 0, -2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 1, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 0, -2, 0]], ![![0, 0, 0, -2, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0]], ![![0, 0, 2, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![-2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0]], ![![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 0], ![2, 2, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0], ![-2, -2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, -2], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, -2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]]] : Fin 8 → Fin 8 → Fin 8 → ℤ) i j k := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem su3_br {R : Type} [CommRing R] (x y : Fin 8 → R) :
    structBracket su3Const x y = ![(2 * x 2 * y 3 - 2 * x 3 * y 2 + 2 * x 4 * y 5 - 2 * x 5 * y 4), (2 * x 4 * y 5 - 2 * x 5 * y 4 + 2 * x 6 * y 7 - 2 * x 7 * y 6), (-2 * x 0 * y 3 + x 1 * y 3 + 2 * x 3 * y 0 - x 3 * y 1 - x 4 * y 6 - x 5 * y 7 + x 6 * y 4 + x 7 * y 5), (2 * x 0 * y 2 - x 1 * y 2 - 2 * x 2 * y 0 + x 2 * y 1 + x 4 * y 7 - x 5 * y 6 + x 6 * y 5 - x 7 * y 4), (-x 0 * y 5 - x 1 * y 5 + x 2 * y 6 - x 3 * y 7 + x 5 * y 0 + x 5 * y 1 - x 6 * y 2 + x 7 * y 3), (x 0 * y 4 + x 1 * y 4 + x 2 * y 7 + x 3 * y 6 - x 4 * y 0 - x 4 * y 1 - x 6 * y 3 - x 7 * y 2), (x 0 * y 7 - 2 * x 1 * y 7 - x 2 * y 4 - x 3 * y 5 + x 4 * y 2 + x 5 * y 3 - x 7 * y 0 + 2 * x 7 * y 1), (-x 0 * y 6 + 2 * x 1 * y 6 - x 2 * y 5 + x 3 * y 4 - x 4 * y 3 + x 5 * y 2 + x 6 * y 0 - 2 * x 6 * y 1)] := by
  funext k
  rw [sb_eq]
  simp only [su3_tab]
  fin_cases k <;> simp [Fin.sum_univ_eight] <;> ring

set_option maxHeartbeats 4000000 in
theorem su3_all {R : Type} [CommRing R] (x y z : Fin 8 → R) :
      (∀ k, structBracket su3Const x y k + structBracket su3Const y x k = 0) ∧
      (∀ k, structBracket su3Const (structBracket su3Const x y) z k +
        structBracket su3Const (structBracket su3Const y z) x k +
        structBracket su3Const (structBracket su3Const z x) y k = 0) ∧
      (∀ k, pairComplexJ (pairComplexJ x) k = -x k) ∧
      (∀ k, nijenhuis (fun u v i => u i + v i) (fun u v i => u i - v i)
        (structBracket su3Const) pairComplexJ x y k = 0) := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · simp only [su3_br]; fin_cases k <;> simp <;> ring
  · simp only [su3_br]; fin_cases k <;> simp <;> ring
  · simp only [pcJ]; fin_cases k <;> simp
  · simp only [nijenhuis, su3_br, pcJ]; fin_cases k <;> simp <;> ring

set_option maxHeartbeats 4000000 in
theorem sl3_tab : ∀ i j k, sl3RConst i j k = (![![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0, 0, 0], ![0, 0, -2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, -1, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 3, 0, 0, 0], ![0, 0, 0, 0, 0, 3, 0, 0], ![0, 0, 0, 0, 0, 0, -3, 0], ![0, 0, 0, 0, 0, 0, 0, -3]], ![![0, 0, 0, -2, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![-2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]], ![![0, 0, 2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, -1, 0]], ![![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, -3, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0, 0, 0], ![-1, 0, 0, 1, 0, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, -3, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 1, 0, 0, 0, 0], ![0, 1, -1, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 3, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, -1, -1, 0, 0, 0, 0, 0], ![-1, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 3], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 1, 0], ![1, 0, 0, -1, 0, 0, 0, 0], ![0, -1, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]]] : Fin 8 → Fin 8 → Fin 8 → ℤ) i j k := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem sl3_br {R : Type} [CommRing R] (x y : Fin 8 → R) :
    structBracket sl3RConst x y = ![(-2 * x 2 * y 3 + 2 * x 3 * y 2 - x 4 * y 7 + x 5 * y 6 - x 6 * y 5 + x 7 * y 4), (x 4 * y 6 + x 5 * y 7 - x 6 * y 4 - x 7 * y 5), (-2 * x 0 * y 3 + 2 * x 3 * y 0 + x 4 * y 6 - x 5 * y 7 - x 6 * y 4 + x 7 * y 5), (2 * x 0 * y 2 - 2 * x 2 * y 0 + x 4 * y 7 + x 5 * y 6 - x 6 * y 5 - x 7 * y 4), (-x 0 * y 5 + 3 * x 1 * y 4 + x 2 * y 4 + x 3 * y 5 - 3 * x 4 * y 1 - x 4 * y 2 + x 5 * y 0 - x 5 * y 3), (x 0 * y 4 + 3 * x 1 * y 5 - x 2 * y 5 + x 3 * y 4 - x 4 * y 0 - x 4 * y 3 - 3 * x 5 * y 1 + x 5 * y 2), (-x 0 * y 7 - 3 * x 1 * y 6 - x 2 * y 6 - x 3 * y 7 + 3 * x 6 * y 1 + x 6 * y 2 + x 7 * y 0 + x 7 * y 3), (x 0 * y 6 - 3 * x 1 * y 7 + x 2 * y 7 - x 3 * y 6 - x 6 * y 0 + x 6 * y 3 + 3 * x 7 * y 1 - x 7 * y 2)] := by
  funext k
  rw [sb_eq]
  simp only [sl3_tab]
  fin_cases k <;> simp [Fin.sum_univ_eight] <;> ring

set_option maxHeartbeats 4000000 in
theorem sl3_all {R : Type} [CommRing R] (x y z : Fin 8 → R) :
      (∀ k, structBracket sl3RConst x y k + structBracket sl3RConst y x k = 0) ∧
      (∀ k, structBracket sl3RConst (structBracket sl3RConst x y) z k +
        structBracket sl3RConst (structBracket sl3RConst y z) x k +
        structBracket sl3RConst (structBracket sl3RConst z x) y k = 0) ∧
      (∀ k, pairComplexJ (pairComplexJ x) k = -x k) ∧
      (∀ k, nijenhuis (fun u v i => u i + v i) (fun u v i => u i - v i)
        (structBracket sl3RConst) pairComplexJ x y k = 0) := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · simp only [sl3_br]; fin_cases k <;> simp <;> ring
  · simp only [sl3_br]; fin_cases k <;> simp <;> ring
  · simp only [pcJ]; fin_cases k <;> simp
  · simp only [nijenhuis, sl3_br, pcJ]; fin_cases k <;> simp <;> ring

theorem part1 {F : Type} [Field F] (hF : ∀ a b : F, a * a + b * b = 0 → a = 0 ∧ b = 0)
    (d : Nat) (J : (Fin d → F) → (Fin d → F))
    (hadd : ∀ u v, J (fun i => u i + v i) = fun i => J u i + J v i)
    (hsm : ∀ c v, J (fun i => c * v i) = fun i => c * J v i)
    (hJJ : ∀ v, J (J v) = fun i => -v i) : d % 2 = 0 := by
  let Jl : (Fin d → F) →ₗ[F] (Fin d → F) :=
    { toFun := J, map_add' := fun u v => hadd u v, map_smul' := fun c v => hsm c v }
  have hc : Jl ∘ₗ Jl = (-1 : F) • LinearMap.id := by
    apply LinearMap.ext; intro v; funext i
    show J (J v) i = _
    rw [hJJ]; simp
  have hd := congrArg LinearMap.det hc
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun,
    mul_one] at hd
  by_contra hodd
  have ho : Odd d := Nat.odd_iff.2 (by omega)
  rw [ho.neg_one_pow] at hd
  have := (hF (LinearMap.det Jl) 1 (by rw [hd]; ring)).2
  exact one_ne_zero this

theorem dso_step (n : ℕ) : dimSO (n + 4) = dimSO n + (4 * n + 6) := by
  unfold dimSO
  have h : (n + 4) * (n + 4 - 1) = n * (n - 1) + 2 * (4 * n + 6) := by
    rcases n with _ | m
    · rfl
    · simp only [Nat.add_sub_cancel]
      rw [show m + 1 + 4 - 1 = m + 4 by omega]; ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num)]

theorem dso (n : ℕ) : (dimSO n % 2 = 0 ↔ n % 4 = 0 ∨ n % 4 = 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | m + 4 =>
      rw [dso_step]
      have := ih m (by omega)
      omega

end OMA.S_mo_354012

open OMA.S_mo_354012 in
/-- Complex structures force even dimension (det J squared is (-1)^d), dimension parities of sl, so, sp, the Nijenhuis/complex-bracket criterion and integrability of the complexification, and explicit su(3), sl(3,R) brackets with the paired complex structure satisfy antisymmetry, Jacobi and vanishing Nijenhuis tensor. -/
theorem OMA.solution : type_of% @OMA.S_mo_354012.main := by
  refine ⟨fun hF d J h1 h2 h3 => part1 hF d J h1 h2 h3, fun n hn => ?_, dso, fun n => ?_,
    ?_, ?_, fun x y z => su3_all x y z, fun x y z => sl3_all x y z⟩
  · unfold dimSL
    have hm := Nat.mul_mod n n 2
    have hp : 1 ≤ n * n := Nat.one_le_iff_ne_zero.2 (by positivity)
    generalize n * n = m at *
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] at hm <;> norm_num at hm <;> omega
  · unfold dimSp
    have hm := Nat.mul_mod n (2 * n + 1) 2
    rw [show (2 * n + 1) % 2 = 1 by omega, mul_one, Nat.mod_mod] at hm
    rw [hm]
  · intro V zero add sub neg br J a0 a0' ac aa an hs nadd nn Jadd Jneg JJ ba ba' bn bn' x y
    let : Add V := ⟨add⟩
    let : Zero V := ⟨zero⟩
    let : Neg V := ⟨neg⟩
    let : Sub V := ⟨sub⟩
    let G : AddCommGroup V :=
      { add_assoc := aa, zero_add := a0', add_zero := a0, add_comm := ac,
        nsmul := nsmulRec, nsmul_zero := fun _ => rfl, nsmul_succ := fun _ _ => rfl,
        zsmul := zsmulRec, zsmul_zero' := fun _ => rfl, zsmul_succ' := fun _ _ => rfl,
        zsmul_neg' := fun _ _ => rfl,
        neg_add_cancel := fun x => by show add (neg x) x = zero; rw [ac]; exact an x,
        sub_eq_add_neg := hs }
    have Ja : ∀ x y : V, J (x + y) = J x + J y := Jadd
    have Jn : ∀ x : V, J (-x) = -J x := Jneg
    have JJ' : ∀ x : V, J (J x) = -x := JJ
    have b1 : ∀ x y z : V, br (x + y) z = br x z + br y z := ba
    have b2 : ∀ x y z : V, br x (y + z) = br x y + br x z := ba'
    have b3 : ∀ x y : V, br (-x) y = -br x y := bn
    have b4 : ∀ x y : V, br x (-y) = -br x y := bn'
    have Js : ∀ x y : V, J (x - y) = J x - J y := by
      intro x y; rw [sub_eq_add_neg, Ja, Jn, ← sub_eq_add_neg]
    change (br (J x) (J y) - br x y) - J (br (J x) y + br x (J y)) = 0 ↔
      ∃ z : V, (br x y - br (-J x) (-J y), br x (-J y) + br (-J x) y) = (z, -J z)
    rw [b3, b4, b4, b3, neg_neg]
    simp only [Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨_, rfl, ?_⟩
      have h' : br (J x) (J y) - br x y = J (br (J x) y + br x (J y)) := sub_eq_zero.1 h
      have := congrArg J h'
      rw [JJ', Js] at this
      rw [Js, neg_sub, this]; abel
    · rintro ⟨z, rfl, h⟩
      rw [Js] at h
      have h2 := congrArg J h
      simp only [Ja, Jn, Js, JJ'] at h2
      rw [sub_eq_zero, Ja]
      have e1 : J (br (J x) y) + J (br x (J y)) = -(-J (br x (J y)) + -J (br (J x) y)) := by abel
      rw [e1, h2]; abel
  · intro V zero add sub neg br a0 a0' ac aa an hs nadd nn ba ba' bn bn' z w
    let : Add V := ⟨add⟩
    let : Zero V := ⟨zero⟩
    let : Neg V := ⟨neg⟩
    let : Sub V := ⟨sub⟩
    let G : AddCommGroup V :=
      { add_assoc := aa, zero_add := a0', add_zero := a0, add_comm := ac,
        nsmul := nsmulRec, nsmul_zero := fun _ => rfl, nsmul_succ := fun _ _ => rfl,
        zsmul := zsmulRec, zsmul_zero' := fun _ => rfl, zsmul_succ' := fun _ _ => rfl,
        zsmul_neg' := fun _ _ => rfl,
        neg_add_cancel := fun x => by show add (neg x) x = zero; rw [ac]; exact an x,
        sub_eq_add_neg := hs }
    have b1 : ∀ x y z : V, br (x + y) z = br x z + br y z := ba
    have b2 : ∀ x y z : V, br x (y + z) = br x y + br x z := ba'
    have b3 : ∀ x y : V, br (-x) y = -br x y := bn
    have b4 : ∀ x y : V, br x (-y) = -br x y := bn'
    have ea : ∀ x y : V, add x y = x + y := fun _ _ => rfl
    have es : ∀ x y : V, sub x y = x - y := fun _ _ => rfl
    have en : ∀ x : V, neg x = -x := fun _ => rfl
    have ez : zero = (0 : V) := rfl
    obtain ⟨a, b⟩ := z
    obtain ⟨c, d⟩ := w
    simp only [nijenhuis, cplxBracket, cplxI, ea, es, en, ez, b1, b2, b3, b4, Prod.mk.injEq]
    constructor <;> abel
