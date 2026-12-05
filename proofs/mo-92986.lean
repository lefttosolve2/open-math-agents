import OMAStatements.S_mo_92986

/-!
Proof of `OMA.S_mo_92986.main`:
For any prime `p`:
1. `inclusion p x` evaluates on `(x.val : ℤ)` to `(x.val * p : ℕ) : ZMod (p^2)`; since
   `x.val < p` gives `x.val * p < p^2`, its `.val` is `x.val * p`, yielding injectivity.
2. `projection p i y = (i : ZMod p) * ZMod.cast y` kills `inclusion p` (`p ∣ x.val * p`), and any
   `g : ZMod (p^2) →+ D` killing `inclusion p` satisfies `p • g 1 = 0`, so it factors uniquely
   through `projection p i` via `u(1) = ((i⁻¹ : (ZMod p)ˣ) : ZMod p).val • g 1`.
3. Any two projections `projection p i` and `projection p j` are related by the target automorphism
   `e(x) = (j * i⁻¹) * x` on `ZMod p`.
4. Any automorphism `e` of `ZMod (p^2)` fixing `inclusion p` fixes `p = inclusion p 1`, whence
   `(p : ZMod (p^2)) * (e 1 - 1) = 0` and therefore `ZMod.cast (e 1) = 1` in `ZMod p`;
   commutativity `(projection p j) (e 1) = projection p i 1` then forces `j = i`.
-/

namespace OMA.Proof_mo_92986

open OMA.S_mo_92986

private theorem zmod_hom_ext {n : ℕ} [NeZero n] {D : Type*} [AddCommGroup D]
    {f g : ZMod n →+ D} (h : f 1 = g 1) : f = g := by
  ext y
  rw [← ZMod.natCast_zmod_val y, ← mul_one (y.val : ZMod n), ← nsmul_eq_mul,
    map_nsmul, map_nsmul, h]

private theorem inclusion_one (p : ℕ) : inclusion p 1 = (p : ZMod (p ^ 2)) := by
  have h1 : ((1 : ℤ) : ZMod p) = 1 := by simp
  rw [← h1, inclusion, ZMod.lift_coe]
  change (p • Int.castAddHom (ZMod (p ^ 2))) 1 = (p : ZMod (p ^ 2))
  simp [nsmul_eq_mul]

private theorem inclusion_eval (p : ℕ) [NeZero p] (x : ZMod p) :
    inclusion p x = ((x.val * p : ℕ) : ZMod (p ^ 2)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← mul_one (x.val : ZMod p), ← nsmul_eq_mul]
  rw [map_nsmul, inclusion_one, nsmul_eq_mul, Nat.cast_mul]

private theorem projection_apply (p : ℕ) (i : ZMod p) (y : ZMod (p ^ 2)) :
    projection p i y = i * ZMod.castHom (by rw [pow_two]; exact dvd_mul_right p p) (ZMod p) y :=
  rfl

private theorem projection_one (p : ℕ) (i : ZMod p) : projection p i 1 = i := by
  rw [projection_apply, map_one, mul_one]

theorem main : ∀ (p : ℕ) (_ : Fact p.Prime),
    Function.Injective (inclusion p) ∧
    (∀ i : (ZMod p)ˣ, IsCokernel (inclusion p) (projection p i)) ∧
    ∀ i j : (ZMod p)ˣ,
      (∃ e : ZMod p ≃+ ZMod p,
          e.toAddMonoidHom.comp (projection p i) = projection p j) ∧
      ((∃ e : ZMod (p ^ 2) ≃+ ZMod (p ^ 2),
          e.toAddMonoidHom.comp (inclusion p) = inclusion p ∧
          (projection p j).comp e.toAddMonoidHom = projection p i) ↔ i = j) := by
  intro p hp
  have hp_prime : p.Prime := hp.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp_prime.ne_zero⟩
  have hp2_pos : 0 < p ^ 2 := pow_pos hp_prime.pos 2
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    rw [inclusion_eval, inclusion_eval] at hxy
    have hval := congr_arg ZMod.val hxy
    have hx_lt : x.val * p < p ^ 2 := by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt x) hp_prime.pos
    have hy_lt : y.val * p < p ^ 2 := by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt y) hp_prime.pos
    rw [ZMod.val_natCast_of_lt hx_lt, ZMod.val_natCast_of_lt hy_lt] at hval
    exact ZMod.val_injective p (Nat.mul_right_cancel hp_prime.pos hval)
  · intro i
    have hcomp0 : (projection p i).comp (inclusion p) = 0 := by
      apply zmod_hom_ext
      rw [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, inclusion_one, projection_apply,
        map_natCast, ZMod.natCast_self, mul_zero]
    refine ⟨hcomp0, ?_⟩
    intro D _ g hg
    have hpg1 : (p : ℤ) • g 1 = 0 := by
      have hg1 := congr_fun (congr_arg DFunLike.coe hg) 1
      rw [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, inclusion_one,
        ← mul_one (p : ZMod (p ^ 2)), ← nsmul_eq_mul, map_nsmul, ← natCast_zsmul] at hg1
      exact hg1
    let j : ZMod p := ((i⁻¹ : (ZMod p)ˣ) : ZMod p)
    let u₀ : ℤ →+ D :=
      { toFun := fun n => n • (j.val • g 1)
        map_zero' := zero_zsmul _
        map_add' := fun a b => add_zsmul _ a b }
    have hu₀ : u₀ p = 0 := by
      dsimp [u₀]
      rw [← natCast_zsmul (g 1) j.val, zsmul_comm, hpg1, smul_zero]
    let u : ZMod p →+ D := ZMod.lift p ⟨u₀, hu₀⟩
    have hu1 : u 1 = j.val • g 1 := by
      have h1 : ((1 : ℤ) : ZMod p) = 1 := by simp
      rw [← h1]
      exact (ZMod.lift_coe p ⟨u₀, hu₀⟩ 1).trans (one_zsmul _)
    have hinv : ((i : ZMod p).val * j.val : ℕ) • g 1 = g 1 := by
      have hmod : (((i : ZMod p).val * j.val : ℕ) : ZMod p) = 1 := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        exact Units.mul_inv i
      have hdvd : (p : ℤ) ∣ (((i : ZMod p).val * j.val : ℕ) : ℤ) - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, hmod,
          Int.cast_one, sub_self]
      rcases hdvd with ⟨q, hq⟩
      have hsub : ((((i : ZMod p).val * j.val : ℕ) : ℤ) - 1) • g 1 = 0 := by
        rw [hq, mul_comm, mul_smul, hpg1, smul_zero]
      rw [sub_zsmul, one_zsmul, natCast_zsmul] at hsub
      exact (eq_neg_of_add_eq_zero_left hsub).trans (neg_neg _)
    refine ⟨u, ?_, ?_⟩
    · apply zmod_hom_ext
      rw [AddMonoidHom.comp_apply, projection_one, ← ZMod.natCast_zmod_val (i : ZMod p),
        ← mul_one ((i : ZMod p).val : ZMod p), ← nsmul_eq_mul, map_nsmul, hu1,
        ← mul_smul, hinv]
    · intro u' hu'
      apply zmod_hom_ext
      have hu'i : u' (i : ZMod p) = g 1 := by
        have h1 := congr_fun (congr_arg DFunLike.coe hu') 1
        rwa [AddMonoidHom.comp_apply, projection_one] at h1
      have hj_mul : j.val • (i : ZMod p) = 1 := by
        rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
        exact Units.inv_mul i
      calc u' 1 = u' (j.val • (i : ZMod p)) := by rw [hj_mul]
        _ = j.val • u' (i : ZMod p) := map_nsmul u' _ _
        _ = j.val • g 1 := by rw [hu'i]
        _ = u 1 := hu1.symm
  · intro i j
    constructor
    · let c : ZMod p := (j * i⁻¹ : (ZMod p)ˣ)
      let cinv : ZMod p := (i * j⁻¹ : (ZMod p)ˣ)
      have hccinv : c * cinv = 1 := calc
        c * cinv = ↑((j * i⁻¹) * (i * j⁻¹)) := (Units.val_mul _ _).symm
        _ = ↑(1 : (ZMod p)ˣ) := by congr 1; group
        _ = 1 := Units.val_one
      have hcinvc : cinv * c = 1 := calc
        cinv * c = ↑((i * j⁻¹) * (j * i⁻¹)) := (Units.val_mul _ _).symm
        _ = ↑(1 : (ZMod p)ˣ) := by congr 1; group
        _ = 1 := Units.val_one
      let e : ZMod p ≃+ ZMod p :=
        { toFun := fun x => c * x
          invFun := fun x => cinv * x
          left_inv := fun x => by simp [← mul_assoc, hcinvc]
          right_inv := fun x => by simp [← mul_assoc, hccinv]
          map_add' := fun x y => by ring }
      refine ⟨e, ?_⟩
      apply zmod_hom_ext
      rw [AddMonoidHom.comp_apply, projection_one, projection_one]
      change c * (i : ZMod p) = (j : ZMod p)
      calc c * (i : ZMod p) = ↑((j * i⁻¹) * i) := (Units.val_mul _ _).symm
        _ = (j : ZMod p) := by congr 1; group
    · constructor
      · rintro ⟨e, hinc, hproj⟩
        let a : ZMod (p ^ 2) := e 1
        have hep : e (p : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * a := by
          conv_lhs => rw [← mul_one (p : ZMod (p ^ 2)), ← nsmul_eq_mul]
          rw [map_nsmul, nsmul_eq_mul]
        have he_inc : e (p : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) := by
          have h1 := congr_fun (congr_arg DFunLike.coe hinc) 1
          rw [AddMonoidHom.comp_apply, inclusion_one] at h1
          exact h1
        have hpa0 : ((p : ZMod (p ^ 2)) * (a - 1)) = 0 := by
          rw [mul_sub, mul_one, ← hep, he_inc, sub_self]
        have hdvd_p2 : p ^ 2 ∣ p * (a - 1).val := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, hpa0]
        have hdvd_p : p ∣ (a - 1).val := by
          have hdvd_pp : p * p ∣ p * (a - 1).val := by rwa [← pow_two]
          exact (Nat.mul_dvd_mul_iff_left hp_prime.pos).mp hdvd_pp
        have hcast_sub : ZMod.castHom (by rw [pow_two]; exact dvd_mul_right p p) (ZMod p) (a - 1) = 0 := by
          rw [← ZMod.natCast_zmod_val (a - 1), map_natCast, ZMod.natCast_eq_zero_iff]
          exact hdvd_p
        have hcast_a : ZMod.castHom (by rw [pow_two]; exact dvd_mul_right p p) (ZMod p) a = 1 := by
          rw [map_sub, map_one, sub_eq_zero] at hcast_sub
          exact hcast_sub
        have hproj1 := congr_fun (congr_arg DFunLike.coe hproj) 1
        rw [AddMonoidHom.comp_apply, projection_one, projection_apply] at hproj1
        change (j : ZMod p) * ZMod.castHom _ (ZMod p) a = (i : ZMod p) at hproj1
        rw [hcast_a, mul_one] at hproj1
        exact Units.ext hproj1.symm
      · rintro rfl
        exact ⟨AddEquiv.refl _, by ext; simp, by ext; simp⟩

end OMA.Proof_mo_92986

theorem OMA.solution : type_of% @OMA.S_mo_92986.main := OMA.Proof_mo_92986.main
