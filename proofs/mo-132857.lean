import OMAStatements.S_mo_132857
import Mathlib

namespace OMA.Sol132857
open OMA.S_mo_132857

def homC (d : ℕ) (r : Fin (d + 1)) (s : ℤ) (hs : s = (r : ℤ) - d) : Corr d 0 s where
  coeff i _ := if i = r then 1 else 0
  support i j h := if_neg (by rintro rfl; have := j.isLt; omega)

def invC (d : ℕ) (r : Fin (d + 1)) (s : ℤ) (hs : s = (d : ℤ) - r) : Corr 0 d s where
  coeff _ j := if j = r.rev then 1 else 0
  support i j h := if_neg (by
    rintro rfl; have := i.isLt; have : ((r.rev : ℕ) : ℤ) = d - r := by
      rw [Fin.val_rev]; omega
    omega)

theorem rev_eq_iff {d : ℕ} (i j : Fin (d + 1)) : j = i.rev ↔ (i : ℕ) + j = d := by
  rw [Fin.ext_iff, Fin.val_rev]; omega

theorem isoS (d : ℕ) (r : Fin (d + 1)) :
    Nonempty (MotiveIso (summandMotive d r) (pointMotive (-((d : ℤ) - (r : ℤ))))) := by
  refine ⟨⟨⟨homC d r _ (by simp [summandMotive, pointMotive, projSpaceMotive]), ?_, ?_⟩,
    ⟨invC d r _ (by simp [summandMotive, pointMotive, projSpaceMotive]), ?_, ?_⟩, ?_, ?_⟩⟩
  · funext i l
    dsimp only [summandMotive, pointMotive, projSpaceMotive] at i l ⊢
    show ∑ j : Fin 1, _ * (diagCorr 0).coeff j.rev l = _
    simp [homC, diagCorr, Fin.fin_one_eq_zero]
  · funext i l
    dsimp only [summandMotive, pointMotive, projSpaceMotive] at i l ⊢
    show ∑ j : Fin (d + 1), (projCorr d r).coeff i j * _ = _
    rw [Finset.sum_eq_single r.rev]
    · by_cases hi : i = r <;> simp [projCorr, homC, hi, Fin.rev_rev]
    · intro j _ hj; simp [projCorr, hj]
    · simp
  · funext i l
    dsimp only [summandMotive, pointMotive, projSpaceMotive] at i l ⊢
    show ∑ j : Fin (d + 1), _ * (projCorr d r).coeff j.rev l = _
    rw [Finset.sum_eq_single r.rev]
    · by_cases hl : l = r.rev <;> simp [projCorr, invC, hl, Fin.rev_rev]
    · intro j _ hj; simp [invC, hj]
    · simp
  · funext i l
    dsimp only [summandMotive, pointMotive, projSpaceMotive] at i l ⊢
    show ∑ j : Fin 1, (diagCorr 0).coeff i j * _ = _
    simp [invC, diagCorr, Fin.fin_one_eq_zero]
  · funext i l
    dsimp only [summandMotive, pointMotive, projSpaceMotive] at i l ⊢
    show ∑ j : Fin (d + 1), _ * _ = (diagCorr 0).coeff i l
    rw [Finset.sum_eq_single r.rev]
    · simp [invC, homC, diagCorr, Fin.fin_one_eq_zero, Fin.rev_rev]
    · intro j _ hj; simp [invC, hj]
    · simp
  · funext i l
    dsimp only [summandMotive, pointMotive, projSpaceMotive] at i l ⊢
    show ∑ j : Fin 1, _ * _ = (projCorr d r).coeff i l
    by_cases hl : l = r.rev <;> by_cases hi : i = r <;>
      simp [invC, homC, projCorr, Fin.fin_one_eq_zero, hl, hi]

end OMA.Sol132857

/-- Composition of graded correspondences is a matrix product with a reversal, so it is
associative with the diagonal as unit; the projectors `[i = r, j = r̄]` are orthogonal and sum to
the diagonal; each summand is isomorphic to a Lefschetz twist via explicit one-entry
correspondences, and any additive multiplicative class then sends `P^d` to `Σ Lʳ`. -/
theorem OMA.solution : type_of% @OMA.S_mo_132857.main := by
  open OMA.S_mo_132857 OMA.Sol132857 in
  refine ⟨fun γ β α i m => ?_, @fun d₁ d₂ s α i l => ⟨?_, ?_⟩, fun d r s hrs => ?_, fun d i j => ?_,
    by decide, isoS, ?_⟩
  · show ∑ j, α.coeff i j * ∑ k, β.coeff j.rev k * γ.coeff k.rev m =
      ∑ k, (∑ j, α.coeff i j * β.coeff j.rev k) * γ.coeff k.rev m
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  · show ∑ j, α.coeff i j * (diagCorr _).coeff j.rev l = _
    rw [Finset.sum_eq_single l]
    · simp [diagCorr, Fin.val_rev]; omega
    · intro j _ hj
      have := j.isLt
      have := l.isLt
      simp only [diagCorr, Fin.val_rev]
      rw [if_neg (by intro h; apply hj; ext; omega), mul_zero]
    · simp
  · show ∑ j, (diagCorr _).coeff i j * α.coeff j.rev l = _
    rw [Finset.sum_eq_single i.rev]
    · simp [diagCorr, Fin.val_rev]; omega
    · intro j _ hj
      have : ¬ ((i : ℕ) + j = d₁) := by rw [← rev_eq_iff]; exact hj
      simp [diagCorr, this]
    · simp
  · funext i l
    show ∑ j, (projCorr d s).coeff i j * (projCorr d r).coeff j.rev l = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : i = s ∧ j = s.rev
    · obtain ⟨-, rfl⟩ := hj
      simp [projCorr, Fin.rev_rev, Ne.symm hrs]
    · simp [projCorr, hj]
  · show ∑ r, (projCorr d r).coeff i j = (diagCorr d).coeff i j
    rw [Finset.sum_eq_single i]
    · simp only [projCorr, diagCorr, true_and, rev_eq_iff]
    · intro b _ hb; simp [projCorr, Ne.symm hb]
    · simp
  · intro K_var K_mot _ _ cl hiso hdecomp h0 hadd χ L P₁ hP hχ
    have hS : ∀ (d : ℕ) (r : Fin (d + 1)), cl (summandMotive d r) =
        cl (pointMotive (-((d : ℤ) - (r : ℤ)))) := fun d r => hiso (isoS d r)
    have hL : χ L = cl (pointMotive (-1)) := by
      have := hdecomp 1
      rw [Fin.sum_univ_two, hS, hS, ← hχ, hP, map_add, map_one] at this
      have e1 : -(((1 : ℕ) : ℤ) - (((0 : Fin 2) : ℕ) : ℤ)) = -1 := by simp
      have e2 : -(((1 : ℕ) : ℤ) - (((1 : Fin 2) : ℕ) : ℤ)) = 0 := by simp
      rw [e1, e2, h0] at this
      linear_combination this
    have hpow : ∀ d : ℕ, χ (L ^ d) = cl (pointMotive (-(d : ℤ))) := by
      intro d
      induction d with
      | zero => simp [h0]
      | succ n ih =>
        rw [pow_succ, map_mul, ih, hL, ← hadd]
        congr 2; push_cast; ring
    refine ⟨hL, fun d => ⟨hpow d, ?_⟩, ?_⟩
    · rw [hdecomp]
      rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (d + 1)))]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hS, ← map_pow, hpow]
      congr 2
      simp only [Fin.revPerm_apply, Fin.val_rev]
      have := r.isLt
      push_cast [show (r : ℕ) ≤ d by omega, show d + 1 - ((r : ℕ) + 1) ≤ d by omega]
      omega
    · rw [hL, ← hadd]
      norm_num [h0]
