import OMAStatements.S_mo_400698

open Matrix OMA.S_mo_400698
open Fin.NatCast

namespace OMA.X_mo_400698

variable (m : ℕ)

def A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := of fun i j => if j = i + 1 then 1 else 0

def B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := of fun i j => if i = 0 ∧ j = 0 then 1 else 0

theorem walk (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (h : ∀ i, 0 < M i (i + 1)) :
    ∀ (k : ℕ) (i : Fin (m + 2)), ∃ p : @Quiver.Path _ (toQuiver M) i (i + (k : Fin (m + 2))),
      @Quiver.Path.length _ (toQuiver M) _ _ p = k := by
  intro k
  induction k with
  | zero => intro i; rw [Nat.cast_zero, add_zero]; exact ⟨@Quiver.Path.nil _ (toQuiver M) i, rfl⟩
  | succ k ih =>
    intro i
    obtain ⟨p, hp⟩ := ih i
    rw [Nat.cast_succ, ← add_assoc]
    exact ⟨@Quiver.Path.cons _ (toQuiver M) _ _ _ p ⟨h _⟩, by
      rw [@Quiver.Path.length_cons _ (toQuiver M), hp]⟩

theorem walk' (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (h : ∀ i, 0 < M i (i + 1))
    (k : ℕ) (i j : Fin (m + 2)) (e : i + (k : Fin (m + 2)) = j) :
    ∃ p : @Quiver.Path _ (toQuiver M) i j, @Quiver.Path.length _ (toQuiver M) _ _ p = k := by
  subst e; exact walk m M h k i

theorem irred (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (h0 : ∀ i j, 0 ≤ M i j)
    (h : ∀ i, 0 < M i (i + 1)) : M.IsIrreducible := by
  refine ⟨h0, fun i j => ?_⟩
  have e : i + (((j - i).val + (m + 2) : ℕ) : Fin (m + 2)) = j := by
    rw [Nat.cast_add, Fin.cast_val_eq_self]
    have : ((m + 2 : ℕ) : Fin (m + 2)) = 0 := Fin.natCast_self (m + 2)
    rw [this, add_zero]; abel
  obtain ⟨p, hp⟩ := walk' m M h _ i j e
  exact ⟨p, by rw [hp]; omega⟩

theorem powP (k : ℕ) : ((A m).map Complex.ofReal) ^ k =
    of fun i j => if j = i + (k : Fin (m + 2)) then (1 : ℂ) else 0 := by
  induction k with
  | zero => ext i j; simp [Matrix.one_apply, eq_comm]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    simp only [Matrix.mul_apply, of_apply, Matrix.map_apply, A, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Nat.cast_succ, ← add_assoc]
    split_ifs <;> simp

theorem radiusA_le : radius (A m) ≤ 1 := by
  set P := (A m).map Complex.ofReal
  have hP : P ^ (m + 2) = 1 := by
    rw [powP]; ext i j
    have : ((m + 2 : ℕ) : Fin (m + 2)) = 0 := Fin.natCast_self (m + 2)
    simp [Matrix.one_apply, eq_comm]
  have hle : spectralRadius ℂ P ≤ 1 := by
    refine iSup₂_le fun μ hμ => ?_
    have h1 := spectrum.pow_mem_pow P (m + 2) hμ
    rw [hP, spectrum.one_eq, Set.mem_singleton_iff] at h1
    have h2 : ‖μ‖ ^ (m + 2) = 1 := by rw [← norm_pow, h1, norm_one]
    have h3 : ‖μ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp h2
    have : ‖μ‖₊ = 1 := by ext; simp [h3]
    rw [this]; simp
  unfold radius
  calc (spectralRadius ℂ P).toReal ≤ (1 : ENNReal).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hle
    _ = 1 := by simp

open scoped Matrix.Norms.L2Operator in
theorem radius_ne_top (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) : spectralRadius ℂ M ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top (spectrum.spectralRadius_le_nnnorm M)

theorem eigen (l : ℝ) (hl : 0 < l) (hroot : l ^ (m + 2) = l ^ (m + 1) + 1) :
    l ≤ radius (A m + B m) := by
  set Q := (A m + B m).map Complex.ofReal
  set v : Fin (m + 2) → ℂ := fun j => if j = 0 then (l : ℂ) ^ (m + 2) else (l : ℂ) ^ (j : ℕ)
  have hroot' : (l : ℂ) ^ (m + 2) = (l : ℂ) ^ (m + 1) + 1 := by exact_mod_cast hroot
  have hQv : Q *ᵥ v = (l : ℂ) • v := by
    funext i
    have hQ : ∀ j, Q i j = (if j = i + 1 then 1 else 0) + (if i = 0 ∧ j = 0 then 1 else 0) := by
      intro j; simp only [Q, Matrix.map_apply, Matrix.add_apply, A, B, of_apply]
      split_ifs <;> simp
    simp only [mulVec, dotProduct, hQ, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul]
    have h01 : (1 : Fin (m + 2)) ≠ 0 := by simp
    by_cases hi : i = 0
    · subst hi
      simp only [zero_add, true_and, Finset.sum_ite_eq', Finset.mem_univ, if_true, v, h01,
        if_false, Fin.val_one, pow_one]
      linear_combination (-(l : ℂ)) * hroot'
    · have hsum : (∑ x : Fin (m + 2), if i = 0 ∧ x = 0 then v x else 0) = 0 := by
        simp [hi]
      rw [hsum, add_zero]
      by_cases hl' : i = Fin.last (m + 1)
      · have : i + 1 = 0 := by rw [hl']; exact Fin.last_add_one (m + 1)
        simp only [v, this, if_true, hi, if_false]
        rw [hl', Fin.val_last, pow_succ, mul_comm]
      · have hv : ((i + 1 : Fin (m + 2)) : ℕ) = (i : ℕ) + 1 := by
          rw [Fin.val_add_one]; simp [hl']
        have hne : i + 1 ≠ 0 := by
          intro h0; have := congrArg Fin.val h0; rw [hv] at this; simp at this
        simp only [v, hne, hi, if_false, hv, pow_succ, mul_comm]
  have hv0 : v ≠ 0 := by
    intro h0; have := congrFun h0 0; simp [v] at this; exact hl.ne' this
  have hmem : (l : ℂ) ∈ spectrum ℂ Q := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v, hv0, ?_⟩
    rw [sub_mulVec, hQv, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_self]
  have hle : (‖(l : ℂ)‖₊ : ENNReal) ≤ spectralRadius ℂ Q :=
    le_iSup₂ (f := fun μ (_ : μ ∈ spectrum ℂ Q) => (‖μ‖₊ : ENNReal)) (l : ℂ) hmem
  unfold radius
  have := ENNReal.toReal_mono (radius_ne_top m Q) hle
  simpa [Complex.norm_real, abs_of_pos hl] using this

theorem root_exists (K : ℝ) (hK : 0 < K) (hm : K * Real.exp K < (m + 2 : ℝ)) :
    ∃ l : ℝ, 1 + K / (m + 2) < l ∧ l ^ (m + 2) = l ^ (m + 1) + 1 := by
  set g : ℝ → ℝ := fun x => x ^ (m + 2) - x ^ (m + 1) - 1 with hg
  have hn : (0 : ℝ) < m + 2 := by positivity
  set δ := K / (m + 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hexp : 1 < Real.exp K := by have := Real.add_one_lt_exp hK.ne'; linarith
  have hδ1 : δ < 1 := by
    rw [hδ, div_lt_one hn]; nlinarith
  have hga : g (1 + δ) < 0 := by
    simp only [hg]
    have h1 : (1 + δ) ^ (m + 1) ≤ Real.exp K := by
      calc (1 + δ) ^ (m + 1) ≤ (1 + δ) ^ (m + 2) :=
            pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ (Real.exp δ) ^ (m + 2) := by
            apply pow_le_pow_left₀ (by linarith)
            linarith [Real.add_one_le_exp δ]
        _ = Real.exp K := by
            rw [← Real.exp_nat_mul]; congr 1; rw [hδ]; push_cast; field_simp
    have h2 : (1 + δ) ^ (m + 2) - (1 + δ) ^ (m + 1) = (1 + δ) ^ (m + 1) * δ := by ring
    have h3 : Real.exp K * δ < 1 := by
      rw [hδ, mul_div_assoc', div_lt_one hn]; linarith [mul_comm K (Real.exp K)]
    have h4 : (1 + δ) ^ (m + 1) * δ ≤ Real.exp K * δ := mul_le_mul_of_nonneg_right h1 hδ0.le
    linarith
  have hgb : 0 < g 2 := by
    simp only [hg]
    have : (2 : ℝ) ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
    have h1 : (1 : ℝ) < 2 ^ (m + 1) := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have hcont : ContinuousOn g (Set.Icc (1 + δ) 2) := by
    simp only [hg]; fun_prop
  obtain ⟨c, hc, hgc⟩ := intermediate_value_Ioo (by linarith) hcont ⟨hga, hgb⟩
  refine ⟨c, hc.1, ?_⟩
  simp only [hg] at hgc
  linarith

theorem binA : ∀ i j, A m i j = 0 ∨ A m i j = 1 := by
  intro i j; simp only [A, of_apply]; split_ifs <;> simp

theorem binB : ∀ i j, B m i j = 0 ∨ B m i j = 1 := by
  intro i j; simp only [B, of_apply]; split_ifs <;> simp

end OMA.X_mo_400698

open OMA.X_mo_400698 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_400698.main) := by
  intro h
  obtain ⟨C, N, hC, hmain⟩ := h 1
  set K := C + 1 with hK
  have hK0 : 0 < K := by linarith
  set m := N + ⌈K * Real.exp K⌉₊ with hm
  have hmK : K * Real.exp K < (m + 2 : ℝ) := by
    have := Nat.le_ceil (K * Real.exp K)
    have : (⌈K * Real.exp K⌉₊ : ℝ) ≤ m := by rw [hm]; push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    linarith
  obtain ⟨l, hl1, hroot⟩ := root_exists m K hK0 hmK
  have hn : (0 : ℝ) < m + 2 := by positivity
  have hl0 : 0 < l := by have : 0 < K / (m + 2) := by positivity
                         linarith
  have e1 := eigen m l hl0 hroot
  have e2 := radiusA_le m
  have hirrA : (A m).IsIrreducible := by
    refine irred m _ (fun i j => ?_) (fun i => ?_)
    · rcases binA m i j with h | h <;> rw [h] <;> norm_num
    · simp [A]
  have hirrAB : (A m + B m).IsIrreducible := by
    refine irred m _ (fun i j => ?_) (fun i => ?_)
    · rw [Matrix.add_apply]
      rcases binA m i j with h | h <;> rcases binB m i j with h' | h' <;> rw [h, h'] <;> norm_num
    · rw [Matrix.add_apply]
      have : A m i (i + 1) = 1 := by simp [A]
      rcases binB m i (i + 1) with h' | h' <;> rw [this, h'] <;> norm_num
  have hdisj : ∀ i j, B m i j = 1 → A m i j = 0 := by
    intro i j hb
    simp only [B, of_apply] at hb
    split_ifs at hb with hij
    · obtain ⟨rfl, rfl⟩ := hij
      simp [A]
    · norm_num at hb
  have hcard : Set.ncard {ij : Fin (m + 2) × Fin (m + 2) | B m ij.1 ij.2 = 1} ≤ 1 := by
    have : {ij : Fin (m + 2) × Fin (m + 2) | B m ij.1 ij.2 = 1} = {((0 : Fin (m + 2)), (0 : Fin (m + 2)))} := by
      ext ⟨i, j⟩; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, B, of_apply, Prod.mk.injEq]
      split_ifs with hij <;> simp [hij]
    rw [this, Set.ncard_singleton]
  have hNm : N ≤ m + 2 := by omega
  have := hmain (m + 2) hNm (A m) (B m) (binA m) (binB m) hirrA hirrAB hdisj hcard
  have h3 := le_abs_self (radius (A m + B m) - radius (A m))
  push_cast at this
  rw [mul_one] at this
  have h4 : C / (m + 2) < K / (m + 2) := by
    apply div_lt_div_of_pos_right _ hn; linarith
  linarith
