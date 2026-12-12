import OMAStatements.S_mo_132857
import Mathlib

/-!
Composition of correspondences is a finite convolution, so associativity is an exchange
of sums and the diagonal acts as identity because exactly one term survives. The
projector p_{d,r} is isomorphic to the twisted point through the correspondences with
single nonzero coefficient at i = r, resp. j = rev r. The K_0 statements then follow
from additivity, the twist law and a reindexing of the sum by rev.
-/

open OMA.S_mo_132857 in
theorem OMA.solution : type_of% @OMA.S_mo_132857.main := by
  have h3 : ∀ (d : ℕ) (r : Fin (d + 1)),
      Nonempty (MotiveIso (summandMotive d r) (pointMotive (-((d : ℤ) - (r : ℤ))))) := by
    intro d r
    have hsum1 : ∀ F : Fin (0 + 1) → ℤ, ∑ j : Fin (0 + 1), F j = F 0 := by
      intro F
      rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    have hdiag : ∀ a b : Fin (0 + 1), (diagCorr 0).coeff a b = 1 := by
      intro a b
      show (if (a : ℕ) + (b : ℕ) = 0 then (1 : ℤ) else 0) = 1
      have ha := a.isLt
      have hb := b.isLt
      rw [if_pos (by omega)]
    let f : Corr d 0 (-((d : ℤ) - (r : ℤ)) - 0) :=
      { coeff := fun i _ => if i = r then 1 else 0
        support := by
          intro i j h
          have hne : i ≠ r := by
            intro hir
            apply h
            rw [hir]
            have hj := j.isLt
            omega
          exact if_neg hne }
    let g : Corr 0 d (0 - -((d : ℤ) - (r : ℤ))) :=
      { coeff := fun _ j => if j = r.rev then 1 else 0
        support := by
          intro i j h
          have hne : j ≠ r.rev := by
            intro hjr
            apply h
            rw [hjr, Fin.val_rev]
            have hi := i.isLt
            have hr := r.isLt
            omega
          exact if_neg hne }
    refine ⟨{ hom := { cor := f, comp_left := ?_, comp_right := ?_ }
              inv := { cor := g, comp_left := ?_, comp_right := ?_ }
              hom_inv := ?_
              inv_hom := ?_ }⟩
    · funext (i : Fin (d + 1)) (l : Fin (0 + 1))
      show (∑ j : Fin (0 + 1), (if i = r then (1 : ℤ) else 0) * (diagCorr 0).coeff j.rev l)
        = if i = r then (1 : ℤ) else 0
      rw [hsum1, hdiag, mul_one]
    · funext (i : Fin (d + 1)) (l : Fin (0 + 1))
      show (∑ j : Fin (d + 1), (if i = r ∧ j = r.rev then (1 : ℤ) else 0)
          * (if j.rev = r then (1 : ℤ) else 0)) = if i = r then (1 : ℤ) else 0
      rw [Fintype.sum_eq_single r.rev]
      · rw [Fin.rev_rev, if_pos rfl, mul_one]
        by_cases hi : i = r
        · rw [if_pos ⟨hi, rfl⟩, if_pos hi]
        · rw [if_neg (fun h => hi h.1), if_neg hi]
      · intro j hj
        show (if i = r ∧ j = r.rev then (1 : ℤ) else 0) * (if j.rev = r then (1 : ℤ) else 0) = 0
        rw [if_neg (fun h => hj h.2), zero_mul]
    · funext (i : Fin (0 + 1)) (l : Fin (d + 1))
      show (∑ j : Fin (d + 1), (if j = r.rev then (1 : ℤ) else 0)
          * (if j.rev = r ∧ l = r.rev then (1 : ℤ) else 0)) = if l = r.rev then (1 : ℤ) else 0
      rw [Fintype.sum_eq_single r.rev]
      · rw [if_pos rfl, one_mul, Fin.rev_rev]
        by_cases hl : l = r.rev
        · rw [if_pos ⟨rfl, hl⟩, if_pos hl]
        · rw [if_neg (fun h => hl h.2), if_neg hl]
      · intro j hj
        show (if j = r.rev then (1 : ℤ) else 0)
          * (if j.rev = r ∧ l = r.rev then (1 : ℤ) else 0) = 0
        rw [if_neg hj, zero_mul]
    · funext (i : Fin (0 + 1)) (l : Fin (d + 1))
      show (∑ j : Fin (0 + 1), (diagCorr 0).coeff i j * (if l = r.rev then (1 : ℤ) else 0))
        = if l = r.rev then (1 : ℤ) else 0
      rw [hsum1, hdiag, one_mul]
    · funext (i : Fin (0 + 1)) (l : Fin (0 + 1))
      show (∑ j : Fin (d + 1), (if j = r.rev then (1 : ℤ) else 0)
          * (if j.rev = r then (1 : ℤ) else 0)) = (diagCorr 0).coeff i l
      rw [Fintype.sum_eq_single r.rev]
      · rw [Fin.rev_rev, if_pos rfl, if_pos rfl, mul_one, hdiag]
      · intro j hj
        show (if j = r.rev then (1 : ℤ) else 0) * (if j.rev = r then (1 : ℤ) else 0) = 0
        rw [if_neg hj, zero_mul]
    · funext (i : Fin (d + 1)) (l : Fin (d + 1))
      show (∑ _j : Fin (0 + 1), (if i = r then (1 : ℤ) else 0)
          * (if l = r.rev then (1 : ℤ) else 0)) = if i = r ∧ l = r.rev then (1 : ℤ) else 0
      rw [hsum1]
      by_cases hi : i = r
      · by_cases hl : l = r.rev
        · rw [if_pos hi, if_pos hl, if_pos ⟨hi, hl⟩, mul_one]
        · rw [if_neg hl, if_neg (fun h : i = r ∧ l = r.rev => hl h.2), mul_zero]
      · rw [if_neg hi, if_neg (fun h : i = r ∧ l = r.rev => hi h.1), zero_mul]
  refine ⟨?_, ?_, ?_, ?_, by decide, h3, ?_⟩
  · intro d₁ d₂ d₃ d₄ s₁ s₂ s₃ γ β α i m
    show (∑ j : Fin (d₂ + 1), α.coeff i j
          * (∑ k : Fin (d₃ + 1), β.coeff j.rev k * γ.coeff k.rev m))
      = ∑ k : Fin (d₃ + 1), (∑ j : Fin (d₂ + 1), α.coeff i j * β.coeff j.rev k)
          * γ.coeff k.rev m
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  · intro d₁ d₂ s α i l
    constructor
    · show (∑ j : Fin (d₂ + 1), α.coeff i j
          * (if ((j.rev : Fin (d₂ + 1)) : ℕ) + (l : ℕ) = d₂ then (1 : ℤ) else 0)) = α.coeff i l
      have hl := l.isLt
      rw [Fintype.sum_eq_single l]
      · have h1 : ((l.rev : Fin (d₂ + 1)) : ℕ) + (l : ℕ) = d₂ := by
          rw [Fin.val_rev]
          omega
        rw [if_pos h1, mul_one]
      · intro j hj
        show α.coeff i j
          * (if ((j.rev : Fin (d₂ + 1)) : ℕ) + (l : ℕ) = d₂ then (1 : ℤ) else 0) = 0
        have h1 : ¬ (((j.rev : Fin (d₂ + 1)) : ℕ) + (l : ℕ) = d₂) := by
          intro h
          apply hj
          apply Fin.ext
          rw [Fin.val_rev] at h
          have hjl := j.isLt
          omega
        rw [if_neg h1, mul_zero]
    · show (∑ j : Fin (d₁ + 1), (if (i : ℕ) + (j : ℕ) = d₁ then (1 : ℤ) else 0)
          * α.coeff j.rev l) = α.coeff i l
      have hi := i.isLt
      rw [Fintype.sum_eq_single i.rev]
      · have h1 : (i : ℕ) + ((i.rev : Fin (d₁ + 1)) : ℕ) = d₁ := by
          rw [Fin.val_rev]
          omega
        rw [if_pos h1, one_mul, Fin.rev_rev]
      · intro j hj
        show (if (i : ℕ) + (j : ℕ) = d₁ then (1 : ℤ) else 0) * α.coeff j.rev l = 0
        have h1 : ¬ ((i : ℕ) + (j : ℕ) = d₁) := by
          intro h
          apply hj
          apply Fin.ext
          rw [Fin.val_rev]
          omega
        rw [if_neg h1, zero_mul]
  · intro d r s hrs
    funext i l
    show (∑ j : Fin (d + 1), (if i = s ∧ j = s.rev then (1 : ℤ) else 0)
        * (if j.rev = r ∧ l = r.rev then (1 : ℤ) else 0)) = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases h1 : i = s ∧ j = s.rev
    · have h2 : ¬ (j.rev = r ∧ l = r.rev) := by
        rintro ⟨h4, _⟩
        apply hrs
        rw [← h4, h1.2, Fin.rev_rev]
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  · intro d i j
    show (∑ r : Fin (d + 1), (if i = r ∧ j = r.rev then (1 : ℤ) else 0))
      = if (i : ℕ) + (j : ℕ) = d then (1 : ℤ) else 0
    have hi := i.isLt
    rw [Fintype.sum_eq_single i]
    · by_cases h : (i : ℕ) + (j : ℕ) = d
      · have h1 : j = i.rev := by
          apply Fin.ext
          rw [Fin.val_rev]
          omega
        rw [if_pos h, if_pos ⟨rfl, h1⟩]
      · have h1 : ¬ (i = i ∧ j = i.rev) := by
          rintro ⟨_, h2⟩
          apply h
          rw [h2, Fin.val_rev]
          omega
        rw [if_neg h, if_neg h1]
    · intro r hr
      show (if i = r ∧ j = r.rev then (1 : ℤ) else 0) = 0
      rw [if_neg (fun h => hr h.1.symm)]
  · intro K_var K_mot _ _ cl hiso hdecomp h0 hadd χ L P₁ hP hχ
    have hpt : ∀ k : ℕ, cl (pointMotive (-(k : ℤ))) = (cl (pointMotive (-1))) ^ k := by
      intro k
      induction k with
      | zero =>
        have e : (-((0 : ℕ) : ℤ)) = 0 := by norm_num
        rw [e, h0, pow_zero]
      | succ k ih =>
        have e : (-((k + 1 : ℕ) : ℤ)) = -(k : ℤ) + -1 := by
          push_cast
          ring
        rw [e, hadd, ih, pow_succ]
    have hproj : ∀ d : ℕ, cl (projSpaceMotive d)
        = ∑ r : Fin (d + 1), (cl (pointMotive (-1))) ^ (r : ℕ) := by
      intro d
      have hs : ∀ r : Fin (d + 1), cl (summandMotive d r)
          = (cl (pointMotive (-1))) ^ ((r.rev : Fin (d + 1)) : ℕ) := by
        intro r
        have e : (-((d : ℤ) - (r : ℤ))) = -((((r.rev : Fin (d + 1)) : ℕ)) : ℤ) := by
          rw [Fin.val_rev]
          have hr := r.isLt
          omega
        rw [hiso (h3 d r), e, hpt]
      rw [hdecomp d, Finset.sum_congr rfl (fun r _ => hs r)]
      exact Equiv.sum_comp Fin.revPerm (fun r : Fin (d + 1) => (cl (pointMotive (-1))) ^ (r : ℕ))
    have hL : χ L = cl (pointMotive (-1)) := by
      have h1 := hproj 1
      rw [← hχ, hP, map_add, map_one, Fin.sum_univ_two] at h1
      have h2 : (1 : K_mot) + χ L = (cl (pointMotive (-1))) ^ 0 + (cl (pointMotive (-1))) ^ 1 := h1
      rw [pow_zero, pow_one] at h2
      exact add_left_cancel h2
    refine ⟨hL, fun d => ⟨?_, ?_⟩, ?_⟩
    · rw [map_pow, hL, hpt]
    · rw [hL]
      exact hproj d
    · have e : (-1 + 1 : ℤ) = 0 := by norm_num
      rw [hL, ← hadd, e, h0]
