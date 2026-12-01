import OMAStatements.S_mo_490697
import Mathlib

/-!
Yes. Inverse: sigma^-1(Av) = Bv iff sigma(Bv) = Av, so the systems for sigma^-1 are those for sigma
with A and B swapped. Positive powers m = k+1: for a system (A, B) on F^n use the system on
F^(m x n) with A' = apply A to block 0 and B' = rotate the blocks forward, then apply B to the last
block. A solution u satisfies u_(j+1) = sigma(A' u)_j, so sigma^j(A u_0) = (A' u)_j and finally
sigma^m(A u_0) = B u_0. Hence block 0 maps the solution set of (A', B') into that of
(A, B) for sigma^m; it is a surjective linear map, so the spanning property carries over.
-/

namespace OMA.Cool8_490697

open OMA.S_mo_490697

variable {F : Type*} [Field F]

def sl {m : ℕ} {ι : Type} (j : Fin m) : (Fin m × ι → F) →ₗ[F] (ι → F) :=
  LinearMap.funLeft F F (fun i => (j, i))

lemma sl_apply {m : ℕ} {ι : Type} (j : Fin m) (u : Fin m × ι → F) (i : ι) :
    sl j u i = u (j, i) := rfl

noncomputable def blkL {m : ℕ} {ι : Type} (j0 : Fin m) (C : (ι → F) →ₗ[F] (ι → F)) :
    (Fin m × ι → F) →ₗ[F] (Fin m × ι → F) :=
  LinearMap.pi (fun x => if x.1 = j0 then (LinearMap.proj x.2).comp (C.comp (sl j0))
    else LinearMap.proj x)

lemma blkL_apply {m : ℕ} {ι : Type} (j0 : Fin m) (C : (ι → F) →ₗ[F] (ι → F))
    (u : Fin m × ι → F) (x : Fin m × ι) :
    blkL j0 C u x = if x.1 = j0 then C (sl j0 u) x.2 else u x := by
  by_cases h : x.1 = j0 <;> simp [blkL, h]

lemma sl_blkL {m : ℕ} {ι : Type} (j0 : Fin m) (C : (ι → F) →ₗ[F] (ι → F))
    (u : Fin m × ι → F) : sl j0 (blkL j0 C u) = C (sl j0 u) := by
  funext i
  rw [sl_apply, blkL_apply, if_pos rfl]

noncomputable def blk {m : ℕ} {ι : Type} (j0 : Fin m) (C : (ι → F) ≃ₗ[F] (ι → F)) :
    (Fin m × ι → F) ≃ₗ[F] (Fin m × ι → F) :=
  LinearEquiv.ofLinear (blkL j0 C.toLinearMap) (blkL j0 C.symm.toLinearMap)
    (by
      apply LinearMap.ext; intro u; funext x
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
      rw [blkL_apply]
      split_ifs with h
      · rw [sl_blkL]; simp [sl_apply, ← h]
      · rw [blkL_apply, if_neg h])
    (by
      apply LinearMap.ext; intro u; funext x
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
      rw [blkL_apply]
      split_ifs with h
      · rw [sl_blkL]; simp [sl_apply, ← h]
      · rw [blkL_apply, if_neg h])

lemma blk_apply {m : ℕ} {ι : Type} (j0 : Fin m) (C : (ι → F) ≃ₗ[F] (ι → F))
    (u : Fin m × ι → F) (x : Fin m × ι) :
    blk j0 C u x = if x.1 = j0 then C (sl j0 u) x.2 else u x :=
  blkL_apply j0 C.toLinearMap u x

noncomputable def rot (k : ℕ) (ι : Type) : (Fin (k + 1) × ι → F) ≃ₗ[F] (Fin (k + 1) × ι → F) :=
  LinearEquiv.funCongrLeft F F ((finRotate (k + 1)).prodCongr (Equiv.refl ι))

lemma rot_apply (k : ℕ) (ι : Type) (u : Fin (k + 1) × ι → F) (x : Fin (k + 1) × ι) :
    rot k ι u x = u (finRotate (k + 1) x.1, x.2) := rfl

lemma pow_sdc (σ : F ≃+* F) (h : stronglyDifferenceClosed σ) (k : ℕ) :
    stronglyDifferenceClosed (σ ^ (k + 1)) := by
  intro ι _ A B
  let A' := blk (0 : Fin (k + 1)) A
  let B' := (rot k ι).trans (blk (Fin.last k) B)
  have hT := h (Fin (k + 1) × ι) A' B'
  have hsub : (sl (0 : Fin (k + 1))) '' {u | ∀ x, σ (A' u x) = B' u x} ⊆
      {v | ∀ i, (σ ^ (k + 1)) (A v i) = B v i} := by
    rintro _ ⟨u, hu, rfl⟩ i
    have chain : ∀ j (hj : j ≤ k), (σ ^ j) (A (sl 0 u) i) = A' u (⟨j, by omega⟩, i) := by
      intro j hj
      induction j with
      | zero =>
        rw [pow_zero]
        show A (sl 0 u) i = blk 0 A u _
        rw [blk_apply, if_pos (by simp)]
      | succ j ih =>
        rw [pow_succ']
        show σ ((σ ^ j) _) = _
        rw [ih (by omega)]
        have h1 := hu (⟨j, by omega⟩, i)
        rw [h1]
        show blk (Fin.last k) B (rot k ι u) _ = blk 0 A u _
        rw [blk_apply, blk_apply, if_neg, if_neg, rot_apply]
        · congr 2
          apply Fin.ext
          rw [coe_finRotate_of_ne_last]
          intro hl
          have := congrArg Fin.val hl
          simp at this
          omega
        · intro hl
          have := congrArg Fin.val hl
          simp at this
        · intro hl
          have := congrArg Fin.val hl
          simp at this
          omega
    rw [pow_succ']
    show σ ((σ ^ k) _) = _
    rw [chain k le_rfl]
    have h2 := hu (Fin.last k, i)
    rw [show (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k from rfl, h2]
    show blk (Fin.last k) B (rot k ι u) _ = _
    rw [blk_apply, if_pos rfl]
    have hs : sl (Fin.last k) (rot k ι u) = sl 0 u := by
      funext i'
      rw [sl_apply, sl_apply, rot_apply, finRotate_last]
    rw [hs]
  have hspan : Submodule.span F ((sl (0 : Fin (k + 1))) '' {u | ∀ x, σ (A' u x) = B' u x}) = ⊤ := by
    rw [Submodule.span_image, hT, Submodule.map_top, LinearMap.range_eq_top]
    intro v
    exact ⟨fun x => v x.2, rfl⟩
  exact top_le_iff.mp (hspan ▸ Submodule.span_mono hsub)

lemma inv_sdc (σ : F ≃+* F) (h : stronglyDifferenceClosed σ) :
    stronglyDifferenceClosed σ⁻¹ := by
  intro ι _ A B
  have := h ι B A
  convert this using 2
  ext v
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' (fun i => ?_)
  show σ.symm (A v i) = B v i ↔ _
  rw [RingEquiv.symm_apply_eq, eq_comm]

end OMA.Cool8_490697

open OMA.Cool8_490697 in
theorem OMA.solution : type_of% @OMA.S_mo_490697.main := by
  intro F _ σ h d hd
  rcases Int.eq_nat_or_neg d with ⟨k, rfl | rfl⟩
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by rintro rfl; simp at hd)
    rw [zpow_natCast]
    exact pow_sdc σ h k'
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by rintro rfl; simp at hd)
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_sdc σ⁻¹ (inv_sdc σ h) k'
