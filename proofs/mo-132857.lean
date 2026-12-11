-- Upstream: statements/mo-132857.lean (declaration OMA.S_mo_132857.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_132857
import Mathlib

open OMA.S_mo_132857

theorem OMA.solution : type_of% @OMA.S_mo_132857.main := by
  have hiso : ∀ (d : ℕ) (r : Fin (d + 1)),
      Nonempty (MotiveIso (summandMotive d r) (pointMotive (-((d : ℤ) - (r : ℤ))))) := by
    intro d r
    have hr : (r.rev : ℕ) = d - r := by simp only [Fin.val_rev]; omega
    let f : Corr d 0 (-((d : ℤ) - (r : ℤ)) - 0) :=
      { coeff := fun i _ => if i = r then 1 else 0
        support := by
          intro i j h
          have hj : (j : ℕ) = 0 := by omega
          by_cases hi : i = r
          · subst hi; exfalso; apply h; rw [hj]; push_cast; ring
          · simp [hi] }
    let g : Corr 0 d (0 - -((d : ℤ) - (r : ℤ))) :=
      { coeff := fun _ j => if j = r.rev then 1 else 0
        support := by
          intro i j h
          have hi : (i : ℕ) = 0 := by omega
          by_cases hj : j = r.rev
          · subst hj; exfalso; apply h; rw [hi, hr]; push_cast
            have : (r : ℕ) ≤ d := by omega
            push_cast [Nat.cast_sub this]; ring
          · simp [hj] }
    have hdim : ∀ m, (pointMotive m).dim = 0 := fun m => rfl
    have hsub : Subsingleton (Fin ((pointMotive (-((d : ℤ) - (r : ℤ)))).dim + 1)) := by
      rw [hdim]; show Subsingleton (Fin 1); infer_instance
    have hcard : (Finset.univ : Finset (Fin ((pointMotive (-((d : ℤ) - (r : ℤ)))).dim + 1))).card = 1 :=
      Finset.card_eq_one.mpr ⟨0, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_univ _, fun x _ => Subsingleton.elim _ _⟩⟩
    refine ⟨⟨⟨f, ?_, ?_⟩, ⟨g, ?_, ?_⟩, ?_, ?_⟩⟩
    · funext i l
      have hl : l = 0 := by
        exact Subsingleton.elim _ _
      subst hl
      simp [corrComp, f, pointMotive, projSpaceMotive, diagCorr]
      split_ifs <;> first | rfl | (simp [hcard]; done) | (exfalso; subst_vars; simp_all [Fin.rev_rev]) | (subst_vars; simp_all [Fin.rev_rev, hcard])
    · funext i l
      have hl : l = 0 := by
        exact Subsingleton.elim _ _
      subst hl
      simp only [corrComp, f, summandMotive, projCorr]
      rw [Finset.sum_eq_single r.rev]
      · simp only [Fin.rev_rev]
        split_ifs <;> first | rfl | (simp [hcard]; done) | (exfalso; subst_vars; simp_all [Fin.rev_rev]) | (subst_vars; simp_all [Fin.rev_rev, hcard])
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · funext i l
      have hi : i = 0 := by
        exact Subsingleton.elim _ _
      subst hi
      simp only [corrComp, g, summandMotive, projCorr]
      rw [Finset.sum_eq_single r.rev]
      · simp only [Fin.rev_rev]
        split_ifs <;> first | rfl | (simp [hcard]; done) | (exfalso; subst_vars; simp_all [Fin.rev_rev]) | (subst_vars; simp_all [Fin.rev_rev, hcard])
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · funext i l
      have hi : i = 0 := by
        exact Subsingleton.elim _ _
      subst hi
      simp [corrComp, g, pointMotive, projSpaceMotive, diagCorr]
      split_ifs <;> first | rfl | (simp [hcard]; done) | (exfalso; subst_vars; simp_all [Fin.rev_rev]) | (subst_vars; simp_all [Fin.rev_rev, hcard])
    · funext i l
      have hi : i = 0 := by
        exact Subsingleton.elim _ _
      have hl : l = 0 := by
        exact Subsingleton.elim _ _
      subst hi hl
      simp only [corrComp, f, g, pointMotive, projSpaceMotive, diagCorr]
      show (∑ x : Fin (d + 1), ((if x = r.rev then (1 : ℤ) else 0) * if x.rev = r then 1 else 0)) = _
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single r.rev]
      · simp
      · intro b _ hb
        simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · funext i l
      simp only [corrComp, f, g, summandMotive, projCorr]
      rw [Fintype.sum_subsingleton _ 0]
      split_ifs <;> first | rfl | (simp [hcard]; done) | (exfalso; subst_vars; simp_all [Fin.rev_rev]) | (subst_vars; simp_all [Fin.rev_rev, hcard])
  refine ⟨?_, ?_, ?_, ?_, ?_, hiso, ?_⟩
  · intro d₁ d₂ d₃ d₄ s₁ s₂ s₃ γ β α i m
    simp only [corrComp, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  · intro d₁ d₂ s α i l
    constructor
    · simp only [corrComp, diagCorr]
      rw [Finset.sum_eq_single l]
      · simp only [Fin.val_rev]
        have := l.isLt
        simp
        intro h; exfalso; omega
      · intro j _ hj
        have := j.isLt
        have := l.isLt
        simp
        intro h; exfalso; apply hj; ext; omega
      · simp
    · simp only [corrComp, diagCorr]
      rw [Finset.sum_eq_single i.rev]
      · simp only [Fin.rev_rev, Fin.val_rev]
        have := i.isLt
        simp
        intro h; exfalso; omega
      · intro j _ hj
        have : ¬ ((i : ℕ) + (j : ℕ) = d₁) := by
          intro h; apply hj; ext; simp only [Fin.val_rev]; omega
        simp [this]
      · simp
  · intro d r s hrs
    funext i l
    simp only [corrComp, projCorr, zeroCorr]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h1 : i = s ∧ j = s.rev
    · obtain ⟨-, rfl⟩ := h1
      have : ¬ (s.rev.rev = r ∧ l = r.rev) := by
        rw [Fin.rev_rev]; rintro ⟨h, -⟩; exact hrs h.symm
      simp only [this, if_false, mul_zero]
    · simp [h1]
  · intro d i j
    simp only [projCorr, diagCorr]
    rw [Finset.sum_eq_single i]
    · simp only [true_and]
      by_cases h : j = i.rev
      · subst h
        have := i.isLt
        simp
        omega
      · have : ¬ ((i : ℕ) + (j : ℕ) = d) := by
          intro e; apply h; ext; simp only [Fin.val_rev]; omega
        simp [h, this]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [addCorr, projCorr, diagCorr] <;> decide
  · intro Kv Km _ _ cl hcl hdecomp h0 hadd χ L P₁ hP hχ
    have key : ∀ (d : ℕ) (r : Fin (d + 1)),
        cl (summandMotive d r) = cl (pointMotive (-((d : ℤ) - (r : ℤ)))) :=
      fun d r => hcl (hiso d r)
    have hpow : ∀ n : ℕ, cl (pointMotive (-(n : ℤ))) = cl (pointMotive (-1)) ^ n := by
      intro n
      induction n with
      | zero => simpa using h0
      | succ n ih =>
        rw [show (-(((n + 1 : ℕ)) : ℤ)) = -(n : ℤ) + -1 by push_cast; ring, hadd, ih, pow_succ]
    have hL : χ L = cl (pointMotive (-1)) := by
      rw [hP, map_add, map_one, hdecomp, Fin.sum_univ_two, key, key] at hχ
      norm_num at hχ
      rw [h0] at hχ
      linear_combination hχ
    refine ⟨hL, ?_, ?_⟩
    · intro d
      refine ⟨by rw [map_pow, hL, hpow], ?_⟩
      rw [hdecomp, ← Equiv.sum_comp Fin.revPerm (fun r : Fin (d + 1) => χ L ^ (r : ℕ))]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [key, Fin.revPerm_apply, Fin.val_rev, hL, ← hpow]
      congr 2
      omega
    · rw [hL, ← hadd]
      norm_num
      exact h0
