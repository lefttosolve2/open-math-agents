import OMAStatements.S_mo_342588
import Mathlib.Tactic

namespace OMA.P_mo_342588

open OMA.S_mo_342588

private lemma centralizer_triple {A : Type*} [Mul A] (s : Set A) :
    C (C (C s)) = C s := by
  apply Set.Subset.antisymm
  · intro x hx y hy
    exact hx y (fun z hz => (hz y hy).symm)
  · intro x hx y hy
    exact (hy x hx).symm

private lemma lp_op_ext {G H : Type*} [DecidableEq G] [NormedAddCommGroup H]
    [NormedSpace ℂ H] {T₁ T₂ : Op (K G H)}
    (h : ∀ j v, T₁ (lp.single 2 j v) = T₂ (lp.single 2 j v)) : T₁ = T₂ := by
  ext1 f
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  have hsum : HasSum (fun j => lp.single 2 j (f j)) f :=
    lp.hasSum_single (by norm_num) f
  have h1 : HasSum (fun j => T₁ (lp.single 2 j (f j))) (T₁ f) :=
    hsum.map T₁.toLinearMap.toAddMonoidHom T₁.continuous
  have h2 : HasSum (fun j => T₂ (lp.single 2 j (f j))) (T₂ f) :=
    hsum.map T₂.toLinearMap.toAddMonoidHom T₂.continuous
  have heq : (fun j => T₁ (lp.single 2 j (f j))) = fun j => T₂ (lp.single 2 j (f j)) :=
    funext fun j => h j (f j)
  rw [heq] at h1
  exact h1.unique h2

lemma main_proof : type_of% @OMA.S_mo_342588.main := by
  intro G H _ _ _ _ _ M α d u hd hu
  dsimp only
  have hd_single : ∀ a j v, d a (lp.single 2 j v) =
      lp.single 2 j (((α j⁻¹ a : M.toStarSubalgebra) : Op H) v) := by
    intro a j v
    ext k
    rw [hd a (lp.single 2 j v) k]
    by_cases hkj : k = j
    · subst hkj
      simp [lp.single_apply]
    · simp [lp.single_apply, hkj]
  have hu_single : ∀ h j v, u h (lp.single 2 j v) = lp.single 2 (h * j) v := by
    intro h j v
    ext k
    rw [hu h (lp.single 2 j v) k]
    by_cases hkj : k = h * j
    · subst hkj
      simp [lp.single_apply]
    · have hne : h⁻¹ * k ≠ j := by
        intro heq
        apply hkj
        rw [← heq, mul_inv_cancel_left]
      simp [lp.single_apply, hkj, hne]
  constructor
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hxP⟩
      refine ⟨hxP, fun a i j v => ?_⟩
      have hcomm : d a * x = x * d a := hx (d a) ⟨a, rfl⟩
      have hval := congrArg (fun T : Op (K G H) => T (lp.single 2 j v) i) hcomm
      change d a (x (lp.single 2 j v)) i = x (d a (lp.single 2 j v)) i at hval
      rw [hd, hd_single] at hval
      exact hval
    · rintro ⟨hxP, hentry⟩
      refine ⟨?_, hxP⟩
      rintro _ ⟨a, rfl⟩
      apply lp_op_ext
      intro j v
      ext i
      change d a (x (lp.single 2 j v)) i = x (d a (lp.single 2 j v)) i
      rw [hd, hd_single]
      exact hentry a i j v
  · rw [centralizer_triple]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hxP⟩
      refine ⟨hxP, fun h i j v => ?_⟩
      have hcomm : u h * x = x * u h := hx (u h) ⟨h, rfl⟩
      have hval := congrArg (fun T : Op (K G H) => T (lp.single 2 j v) (h * i)) hcomm
      change u h (x (lp.single 2 j v)) (h * i) = x (u h (lp.single 2 j v)) (h * i) at hval
      rw [hu, hu_single, inv_mul_cancel_left] at hval
      exact hval.symm
    · rintro ⟨hxP, hentry⟩
      refine ⟨?_, hxP⟩
      rintro _ ⟨h, rfl⟩
      apply lp_op_ext
      intro j v
      ext k
      change u h (x (lp.single 2 j v)) k = x (u h (lp.single 2 j v)) k
      rw [hu, hu_single]
      have hk : k = h * (h⁻¹ * k) := (mul_inv_cancel_left h k).symm
      conv_rhs => rw [hk]
      exact (hentry h (h⁻¹ * k) j v).symm

end OMA.P_mo_342588

theorem OMA.solution : type_of% @OMA.S_mo_342588.main :=
  OMA.P_mo_342588.main_proof
