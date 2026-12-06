import OMAStatements.S_mo_261796
import Mathlib.Tactic.Ring

namespace OMA.S_mo_261796

open Matrix Finset

private def swapSites (m : ℕ) : Sites m ≃ Sites m where
  toFun p := ⟨p.val.swap, p.property.symm⟩
  invFun p := ⟨p.val.swap, p.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem lift_flip {m d : ℕ} (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (p : Sites m) (x y : Fin m → Fin d) :
    lift (flip A) p x y = lift A (swapSites m p) x y := by
  have hc : (∀ k, k ≠ p.val.1 → k ≠ p.val.2 → x k = y k) ↔
      (∀ k, k ≠ p.val.2 → k ≠ p.val.1 → x k = y k) :=
    ⟨fun f k h₂ h₁ => f k h₁ h₂, fun f k h₁ h₂ => f k h₂ h₁⟩
  simp [lift, flip, swapSites, hc]; rfl

private theorem average_sym {m d : ℕ} (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    average (m := m) A = average (sym A) := by
  ext x y
  simp only [average, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  congr 1
  have hs (p : Sites m) : lift (sym A) p x y =
      (2 : ℂ)⁻¹ * (lift A p x y + lift A (swapSites m p) x y) := by
    rw [← lift_flip]
    unfold lift sym
    split <;> simp
  simp_rw [hs, mul_add]
  have hp : (∑ p : Sites m, lift A (swapSites m p) x y) =
      ∑ p : Sites m, lift A p x y :=
    (swapSites m).sum_comp (fun p : Sites m => lift A p x y)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp]
  ring

private theorem row_lift {m d : ℕ} (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (p : Sites m) (x : Fin m → Fin d) :
    ∑ y, ‖lift A p x y‖ ≤ ∑ v, ‖A (x p.val.1, x p.val.2) v‖ := by
  let s : Finset (Fin m → Fin d) :=
    univ.filter fun y => ∀ k, k ≠ p.val.1 → k ≠ p.val.2 → x k = y k
  let f (y : Fin m → Fin d) := (y p.val.1, y p.val.2)
  let g (v : Fin d × Fin d) := ‖A (x p.val.1, x p.val.2) v‖
  have hi : Set.InjOn f ↑s := by
    intro y hy z hz he
    have hy' := (mem_filter.mp hy).2
    have hz' := (mem_filter.mp hz).2
    funext k
    by_cases h₁ : k = p.val.1
    · subst k
      exact congrArg Prod.fst he
    by_cases h₂ : k = p.val.2
    · subst k
      exact congrArg Prod.snd he
    exact (hy' k h₁ h₂).symm.trans (hz' k h₁ h₂)
  calc
    _ = ∑ y ∈ s, g (f y) := by
      simp only [s, sum_filter, lift]
      apply sum_congr rfl
      intro y _
      split <;> simp [f, g, *]
    _ = ∑ v ∈ s.image f, g v := (sum_image hi).symm
    _ ≤ ∑ v, g v := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _)

private theorem average_isHermitian {m d : ℕ} {A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hA : A.IsHermitian) : (average (m := m) A).IsHermitian := by
  unfold Matrix.IsHermitian
  ext x y
  have hxy (p : Sites m) : star (lift A p y x) = lift A p x y := by
    have hc : (∀ k, k ≠ p.val.1 → k ≠ p.val.2 → y k = x k) ↔
        (∀ k, k ≠ p.val.1 → k ≠ p.val.2 → x k = y k) :=
      ⟨fun h k hi hj => (h k hi hj).symm, fun h k hi hj => (h k hi hj).symm⟩
    simp only [lift, hc]
    split
    · exact congrFun (congrFun hA (x p.val.1, x p.val.2)) (y p.val.1, y p.val.2)
    · simp
  simp only [average, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    star_mul, star_inv₀, star_natCast, star_sum, hxy, mul_comm]

private theorem row_average {m d : ℕ} (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hc : 0 < Fintype.card (Sites m)) (R : ℝ) (hR : ∀ i, ∑ j, ‖A i j‖ ≤ R)
    (x : Fin m → Fin d) : ∑ y, ‖average (m := m) A x y‖ ≤ R := by
  have hpos : 0 < (Fintype.card (Sites m) : ℝ) := Nat.cast_pos.mpr hc
  calc
    _ = (Fintype.card (Sites m) : ℝ)⁻¹ * ∑ y, ‖∑ p : Sites m, lift A p x y‖ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      simp only [average, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, norm_mul,
        norm_inv, Complex.norm_natCast]
    _ ≤ (Fintype.card (Sites m) : ℝ)⁻¹ * ∑ y, ∑ p : Sites m, ‖lift A p x y‖ := by
      gcongr with y
      exact norm_sum_le _ _
    _ = (Fintype.card (Sites m) : ℝ)⁻¹ * ∑ p : Sites m, ∑ y, ‖lift A p x y‖ := by
      rw [sum_comm]
    _ ≤ (Fintype.card (Sites m) : ℝ)⁻¹ * ∑ _p : Sites m, R := by
      gcongr with p
      exact (row_lift A p x).trans (hR _)
    _ = R := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

private theorem eig_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) {R : ℝ} (hR : ∀ i, ∑ j, ‖B i j‖ ≤ R)
    (i : ι) : |hB.eigenvalues i| ≤ R := by
  let eig : ℂ := hB.eigenvalues i
  have heig : Module.End.HasEigenvalue B.toLin' eig := by
    apply Module.End.HasEigenvalue.of_mem_spectrum
    rw [Matrix.spectrum_toLin']
    exact spectrum.of_algebraMap_mem ℂ (hB.eigenvalues_mem_spectrum_real i)
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball heig
  rw [mem_closedBall_iff_norm'] at hk
  calc
    |hB.eigenvalues i| = ‖eig‖ := (Complex.norm_real _).symm
    _ = ‖(eig - B k k) + B k k‖ := by rw [sub_add_cancel]
    _ ≤ ‖eig - B k k‖ + ‖B k k‖ := norm_add_le _ _
    _ ≤ ∑ j ∈ univ.erase k, ‖B k j‖ + ‖B k k‖ :=
      add_le_add (by rwa [norm_sub_rev]) le_rfl
    _ = ∑ j, ‖B k j‖ := sum_erase_add _ _ (mem_univ k)
    _ ≤ R := hR k

end OMA.S_mo_261796

open Matrix Finset OMA.S_mo_261796

theorem OMA.solution : type_of% @OMA.S_mo_261796.main := by
  intro m d A hm hd hA htrace
  have p : Sites m := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by intro he; have hval := congrArg Fin.val he; contradiction⟩
  have hc : 0 < Fintype.card (Sites m) := Fintype.card_pos_iff.mpr ⟨p⟩
  have hs := average_sym (m := m) A
  refine ⟨hs, ⟨average_isHermitian hA, ?_⟩, ?_, ?_⟩
  · intro R hR
    have hr x : ∑ y, ‖average (m := m) A x y‖ ≤ R := by
      simp_rw [hs]
      exact row_average (sym A) hc R hR x
    calc
      _ ≤ ∑ _k : Fin m → Fin d, R :=
        sum_le_sum (fun k _ => eig_bound (average_isHermitian hA) hr k)
      _ = _ := by simp [nsmul_eq_mul]
  · intro h
    have hsum : A.trace = ∑ i : Fin d, ∑ k : Fin d, A (i,k) (i,k) := by
      exact Fintype.sum_prod_type _
    have hcast : (d : ℂ) = 0 := by
      rw [hsum] at htrace
      simpa [h] using htrace
    exact (Nat.ne_of_gt hd) (by exact_mod_cast hcast)
  · intro h
    have hsum : A.trace = ∑ i : Fin d, ∑ k : Fin d, A (k,i) (k,i) := by
      rw [sum_comm]
      exact Fintype.sum_prod_type _
    have hcast : (d : ℂ) = 0 := by
      rw [hsum] at htrace
      simpa [h] using htrace
    exact (Nat.ne_of_gt hd) (by exact_mod_cast hcast)
