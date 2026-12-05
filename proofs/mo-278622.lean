import OMAStatements.S_mo_278622
import Mathlib

namespace OMA.S_mo_278622.Aux
open Polynomial
open scoped BigOperators
open OMA.S_mo_278622

lemma success_pos (b₀ b₁ : ℝ) (u : ℕ) : 0 < success b₀ b₁ u := by
  unfold success
  positivity

lemma success_lt_one (b₀ b₁ : ℝ) (u : ℕ) : success b₀ b₁ u < 1 := by
  unfold success
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-(b₀+b₁*u))]

lemma transition_nonneg (M : ℕ) (b₀ b₁ : ℝ) (u v : ℕ) : 0 ≤ transition M b₀ b₁ u v := by
  unfold transition
  split_ifs
  · have h1 := success_pos b₀ b₁ u
    have h2 := success_lt_one b₀ b₁ u
    have h3 : 0 ≤ 1 - success b₀ b₁ u := by linarith
    positivity
  · exact le_refl _

lemma mass_nonneg (M : ℕ) (b₀ b₁ : ℝ) (t : ℕ) : ∀ v, 0 ≤ mass M b₀ b₁ t v := by
  induction t with
  | zero =>
    intro v
    simp only [mass]
    split_ifs <;> norm_num
  | succ t ih =>
    intro v
    simp only [mass]
    exact Finset.sum_nonneg (fun u _ => mul_nonneg (ih u) (transition_nonneg M b₀ b₁ u v))

lemma transition_row_sum (M : ℕ) (b₀ b₁ : ℝ) (u : ℕ) (hu : u ≤ M) :
    ∑ v ∈ Finset.Ico u (M+1), transition M b₀ b₁ u v = 1 := by
  have h := add_pow (success b₀ b₁ u) (1 - success b₀ b₁ u) (M - u)
  rw [show success b₀ b₁ u + (1 - success b₀ b₁ u) = 1 by ring, one_pow] at h
  rw [h, Finset.sum_Ico_eq_sum_range, show M + 1 - u = M - u + 1 by omega]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  unfold transition
  rw [if_pos (by omega), show u + k - u = k by omega, show M - (u + k) = M - u - k by omega]
  ring

lemma mass_sum (M : ℕ) (b₀ b₁ : ℝ) (t : ℕ) :
    ∑ v ∈ Finset.range (M+1), mass M b₀ b₁ t v = 1 := by
  induction t with
  | zero =>
    simp only [mass]
    simp
  | succ t ih =>
    simp only [mass]
    simp only [Finset.range_eq_Ico]
    rw [← Finset.sum_Ico_Ico_comm 0 (M+1) (fun u v => mass M b₀ b₁ t u * transition M b₀ b₁ u v)]
    have key : ∀ u ∈ Finset.Ico 0 (M+1),
        ∑ v ∈ Finset.Ico u (M+1), mass M b₀ b₁ t u * transition M b₀ b₁ u v
          = mass M b₀ b₁ t u := by
      intro u hu
      rw [Finset.mem_Ico] at hu
      rw [← Finset.mul_sum, transition_row_sum M b₀ b₁ u (by omega), mul_one]
    rw [Finset.sum_congr rfl key, ← Finset.range_eq_Ico]
    exact ih

lemma char_monic (M m : ℕ) (b₀ b₁ : ℝ) : (characteristic M m b₀ b₁).Monic := by
  unfold characteristic
  exact monic_prod_of_monic _ _ (fun u _ => monic_X_sub_C _)

lemma char_natDegree (M m : ℕ) (b₀ b₁ : ℝ) : (characteristic M m b₀ b₁).natDegree = m + 1 := by
  unfold characteristic
  rw [natDegree_prod_of_monic _ _ (fun u _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C]
  simp

lemma char_ne_one (M m : ℕ) (b₀ b₁ : ℝ) : characteristic M m b₀ b₁ ≠ 1 := by
  intro h
  have := char_natDegree M m b₀ b₁
  rw [h, natDegree_one] at this
  omega

lemma binaryRun_zero (P : ℝ[X]) : binaryRun P 0 = (1, 0) := by
  rw [binaryRun]

lemma binaryRun_succ (P : ℝ[X]) (t : ℕ) : binaryRun P (t+1) =
    (((binaryRun P ((t+1)/2)).1^2 * X^((t+1)%2)) %ₘ P, (binaryRun P ((t+1)/2)).2+1) := by
  rw [binaryRun]

lemma binaryRun_snd (P : ℝ[X]) (t : ℕ) :
    (binaryRun P t).2 = if t = 0 then 0 else t.log2 + 1 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero => rw [binaryRun_zero]; simp
    | succ t =>
      rw [binaryRun_succ]
      simp only
      rw [ih ((t+1)/2) (by omega), if_neg (Nat.succ_ne_zero t)]
      by_cases h : t = 0
      · subst h
        have h1 : Nat.log2 1 = 0 := by
          rw [Nat.log2_def]
          simp
        simp [h1]
      · have h3 : (t+1)/2 ≠ 0 := by omega
        have h4 : 2 ≤ t+1 := by omega
        rw [if_neg h3, Nat.log2_def (t+1), if_pos h4]

lemma binaryRun_mod (P : ℝ[X]) (t : ℕ) : ∃ D : ℝ[X], X^t = (binaryRun P t).1 + P * D := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero => exact ⟨0, by rw [binaryRun_zero]; simp⟩
    | succ t =>
      obtain ⟨D, hD⟩ := ih ((t+1)/2) (by omega)
      rw [binaryRun_succ]
      simp only
      generalize (binaryRun P ((t+1)/2)).1 = H at hD ⊢
      refine ⟨(H^2 * X^((t+1)%2)) /ₘ P + D * (2 * H + P * D) * X^((t+1)%2), ?_⟩
      have h1 := modByMonic_add_div (H^2 * X^((t+1)%2)) P
      have h2 : (X : ℝ[X])^(t+1) = (X^((t+1)/2))^2 * X^((t+1)%2) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      rw [h2, hD]
      linear_combination -h1

noncomputable def tmat (M m : ℕ) (b₀ b₁ : ℝ) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  fun u v => transition M b₀ b₁ u v

lemma tmat_upper (M m : ℕ) (b₀ b₁ : ℝ) : (tmat M m b₀ b₁).IsUpperTriangular := by
  intro i j hij
  have h' : (j : ℕ) < (i : ℕ) := hij
  unfold tmat transition
  rw [if_neg (by omega)]

lemma tmat_charpoly (M m : ℕ) (hm : m ≤ M) (b₀ b₁ : ℝ) :
    (tmat M m b₀ b₁).charpoly = characteristic M m b₀ b₁ := by
  rw [Matrix.charpoly_of_isUpperTriangular _ (tmat_upper M m b₀ b₁)]
  unfold characteristic
  apply Finset.prod_congr rfl
  intro u _
  have hu : (u : ℕ) ≤ M := by have := u.isLt; omega
  have : tmat M m b₀ b₁ u u = (1 - success b₀ b₁ u)^(M - u.val) := by
    unfold tmat transition
    rw [if_pos ⟨le_refl _, hu⟩]
    simp
  rw [this]

lemma mass_eq_pow (M m : ℕ) (b₀ b₁ : ℝ) (t : ℕ) : ∀ v : Fin (m+1),
    mass M b₀ b₁ t v = ((tmat M m b₀ b₁)^t) 0 v := by
  induction t with
  | zero =>
    intro v
    simp only [mass, pow_zero, Matrix.one_apply]
    by_cases h : v = 0
    · subst h; simp
    · have h' : (v : ℕ) ≠ 0 := by
        intro h0
        exact h (Fin.ext (by simpa using h0))
      rw [if_neg h', if_neg (Ne.symm h)]
  | succ t ih =>
    intro v
    simp only [mass]
    rw [pow_succ, Matrix.mul_apply]
    have h1 : ∑ u : Fin (m+1), ((tmat M m b₀ b₁)^t) 0 u * tmat M m b₀ b₁ u v
        = ∑ u : Fin (m+1),
            (fun u : ℕ => mass M b₀ b₁ t u * transition M b₀ b₁ u v) (u : ℕ) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← ih u]
      rfl
    rw [h1, Fin.sum_univ_eq_sum_range
      (fun u : ℕ => mass M b₀ b₁ t u * transition M b₀ b₁ u v) (m+1)]
    apply Finset.sum_subset
    · intro u hu
      simp only [Finset.mem_range] at hu ⊢
      have := v.isLt
      omega
    · intro u _ hu
      simp only [Finset.mem_range] at hu
      unfold transition
      rw [if_neg (by omega), mul_zero]

lemma binaryPower_natDegree (M m : ℕ) (b₀ b₁ : ℝ) (t : ℕ) :
    (binaryPower (characteristic M m b₀ b₁) t).natDegree ≤ m := by
  unfold binaryPower
  cases t with
  | zero => rw [binaryRun_zero]; simp
  | succ t =>
    rw [binaryRun_succ]
    simp only
    have := natDegree_modByMonic_lt
      ((binaryRun (characteristic M m b₀ b₁) ((t+1)/2)).1^2 * X^((t+1)%2))
      (char_monic M m b₀ b₁) (char_ne_one M m b₀ b₁)
    rw [char_natDegree] at this
    omega

lemma mass_identity (M m : ℕ) (hm : m ≤ M) (b₀ b₁ : ℝ) (t : ℕ) :
    mass M b₀ b₁ t m = ∑ j ∈ Finset.range (m+1),
      (binaryPower (characteristic M m b₀ b₁) t).coeff j * mass M b₀ b₁ j m := by
  obtain ⟨D, hD⟩ := binaryRun_mod (characteristic M m b₀ b₁) t
  have hdeg : (binaryPower (characteristic M m b₀ b₁) t).natDegree < m + 1 :=
    Nat.lt_succ_of_le (binaryPower_natDegree M m b₀ b₁ t)
  have hCH : aeval (tmat M m b₀ b₁) (characteristic M m b₀ b₁) = 0 := by
    rw [← tmat_charpoly M m hm b₀ b₁]
    exact Matrix.aeval_self_charpoly _
  have h1 : (tmat M m b₀ b₁)^t
      = aeval (tmat M m b₀ b₁) (binaryPower (characteristic M m b₀ b₁) t) := by
    have := congrArg (aeval (tmat M m b₀ b₁)) hD
    rw [map_pow, aeval_X, map_add, map_mul, hCH, zero_mul, add_zero] at this
    exact this
  rw [aeval_eq_sum_range' hdeg] at h1
  have h2 := mass_eq_pow M m b₀ b₁ t (Fin.last m)
  rw [Fin.val_last] at h2
  rw [h2, h1, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.smul_apply, smul_eq_mul, ← mass_eq_pow M m b₀ b₁ j (Fin.last m), Fin.val_last]

end OMA.S_mo_278622.Aux

theorem OMA.solution : type_of% @OMA.S_mo_278622.main := by
  intro M m hm b₀ b₁ t
  refine ⟨OMA.S_mo_278622.Aux.mass_nonneg M b₀ b₁ t, OMA.S_mo_278622.Aux.mass_sum M b₀ b₁ t, ?_⟩
  intro P R
  exact ⟨OMA.S_mo_278622.Aux.binaryPower_natDegree M m b₀ b₁ t,
    OMA.S_mo_278622.Aux.mass_identity M m hm b₀ b₁ t,
    OMA.S_mo_278622.Aux.binaryRun_snd _ t⟩
