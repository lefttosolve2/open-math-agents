import OMAStatements.S_mo_278622
import Mathlib

namespace OMA.X_mo_278622
open OMA.S_mo_278622 Polynomial
open scoped BigOperators


theorem succ_pos' (b₀ b₁ : ℝ) (u : ℕ) : 0 < success b₀ b₁ u := by
  unfold success; positivity

theorem succ_lt (b₀ b₁ : ℝ) (u : ℕ) : success b₀ b₁ u < 1 := by
  unfold success
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-(b₀ + b₁ * u))]

theorem trans_nonneg (M : ℕ) (b₀ b₁ : ℝ) (u v : ℕ) : 0 ≤ transition M b₀ b₁ u v := by
  unfold transition
  split_ifs
  · have h1 := succ_pos' b₀ b₁ u
    have h2 := succ_lt b₀ b₁ u
    have : 0 ≤ 1 - success b₀ b₁ u := by linarith
    positivity
  · exact le_refl _

theorem trans_lt (M : ℕ) (b₀ b₁ : ℝ) (u v : ℕ) (h : v < u) : transition M b₀ b₁ u v = 0 := by
  unfold transition
  rw [if_neg (by omega)]

theorem mass_nonneg (M : ℕ) (b₀ b₁ : ℝ) : ∀ t v, 0 ≤ mass M b₀ b₁ t v := by
  intro t
  induction t with
  | zero => intro v; simp only [mass]; split_ifs <;> norm_num
  | succ t ih =>
    intro v; simp only [mass]
    exact Finset.sum_nonneg fun u _ => mul_nonneg (ih u) (trans_nonneg M b₀ b₁ u v)

theorem row_sum (M : ℕ) (b₀ b₁ : ℝ) (u : ℕ) (hu : u ≤ M) :
    ∑ v ∈ Finset.range (M + 1), transition M b₀ b₁ u v = 1 := by
  rw [← Finset.sum_range_add_sum_Ico _ (show u ≤ M + 1 by omega)]
  rw [Finset.sum_eq_zero (fun v hv => trans_lt M b₀ b₁ u v (Finset.mem_range.1 hv)), zero_add]
  rw [Finset.sum_Ico_eq_sum_range]
  have e : M + 1 - u = (M - u) + 1 := by omega
  rw [e]
  set p := success b₀ b₁ u
  have : ∀ k ∈ Finset.range (M - u + 1), transition M b₀ b₁ u (u + k) =
      p ^ k * (1 - p) ^ (M - u - k) * ((M - u).choose k : ℝ) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    unfold transition
    rw [if_pos (by omega)]
    have h1 : u + k - u = k := by omega
    have h2 : M - (u + k) = M - u - k := by omega
    rw [h1, h2]; ring
  rw [Finset.sum_congr rfl this, ← add_pow]
  simp

theorem mass_sum (M : ℕ) (b₀ b₁ : ℝ) : ∀ t, ∑ v ∈ Finset.range (M + 1), mass M b₀ b₁ t v = 1 := by
  intro t
  induction t with
  | zero =>
    simp only [mass]
    rw [Finset.sum_ite_eq' (Finset.range (M + 1)) 0 (fun _ => (1 : ℝ))]
    simp
  | succ t ih =>
    simp only [mass]
    have : ∀ v ∈ Finset.range (M + 1),
        ∑ u ∈ Finset.range (v + 1), mass M b₀ b₁ t u * transition M b₀ b₁ u v =
        ∑ u ∈ Finset.range (M + 1), mass M b₀ b₁ t u * transition M b₀ b₁ u v := by
      intro v hv
      apply Finset.sum_subset
      · intro x hx; simp only [Finset.mem_range] at hx hv ⊢; omega
      · intro x _ hx
        simp only [Finset.mem_range, not_lt] at hx
        rw [trans_lt M b₀ b₁ x v (by omega), mul_zero]
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    rw [← ih]
    apply Finset.sum_congr rfl
    intro u hu
    rw [← Finset.mul_sum, row_sum M b₀ b₁ u (by simpa [Nat.lt_succ_iff] using hu), mul_one]



noncomputable def A (M m : ℕ) (b₀ b₁ : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun u v => transition M b₀ b₁ u v

theorem mass_eq (M m : ℕ) (b₀ b₁ : ℝ) : ∀ t (v : Fin (m + 1)),
    mass M b₀ b₁ t v = (A M m b₀ b₁ ^ t) 0 v := by
  intro t
  induction t with
  | zero =>
    intro v
    simp only [mass, pow_zero, Matrix.one_apply]
    by_cases hv : v = 0
    · subst hv; simp
    · have h1 : (v : ℕ) ≠ 0 := fun h => hv (Fin.ext h)
      rw [if_neg h1, if_neg (Ne.symm hv)]
  | succ t ih =>
    intro v
    rw [pow_succ, Matrix.mul_apply]
    simp only [mass, A, ih]
    have : ∀ u : Fin (m + 1), (A M m b₀ b₁ ^ t) 0 u * transition M b₀ b₁ u v =
        (fun k : ℕ => if h : k < m + 1 then (A M m b₀ b₁ ^ t) 0 ⟨k, h⟩ * transition M b₀ b₁ k v
          else 0) u := by
      intro u; simp [u.isLt]
    rw [Finset.sum_congr rfl (fun u _ => this u), Fin.sum_univ_eq_sum_range
      (fun k : ℕ => if h : k < m + 1 then (A M m b₀ b₁ ^ t) 0 ⟨k, h⟩ * transition M b₀ b₁ k v
          else 0)]
    apply Finset.sum_subset_zero_on_sdiff
    · intro x hx; simp only [Finset.mem_range] at hx ⊢; omega
    · intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hx
      have hx' : x < m + 1 := hx.1
      rw [dif_pos hx', trans_lt M b₀ b₁ x v (by omega), mul_zero]
    · intro x hx
      simp only [Finset.mem_range] at hx
      have hx' : x < m + 1 := by omega
      rw [dif_pos hx']
      have := ih ⟨x, hx'⟩
      simp only at this
      rw [this]

theorem A_upper (M m : ℕ) (b₀ b₁ : ℝ) : (A M m b₀ b₁).IsUpperTriangular := by
  intro i j hij
  exact trans_lt M b₀ b₁ i j hij

theorem charpoly_eq (M m : ℕ) (hm : m ≤ M) (b₀ b₁ : ℝ) :
    (A M m b₀ b₁).charpoly = characteristic M m b₀ b₁ := by
  rw [Matrix.charpoly_of_isUpperTriangular _ (A_upper M m b₀ b₁), characteristic]
  apply Finset.prod_congr rfl
  intro u _
  congr 2
  simp only [A, transition]
  rw [if_pos ⟨le_refl _, by omega⟩]
  simp

theorem bp_eq (P : Polynomial ℝ) (hP : P.Monic) (hP1 : 0 < P.natDegree) :
    ∀ t, (binaryRun P t).1 = Polynomial.X ^ t %ₘ P := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero =>
      rw [binaryRun, pow_zero]
      symm
      rw [Polynomial.modByMonic_eq_self_iff hP, Polynomial.degree_one]
      exact Polynomial.natDegree_pos_iff_degree_pos.1 hP1
    | succ t =>
      rw [binaryRun]
      simp only
      rw [ih _ (by omega)]
      apply Polynomial.modByMonic_eq_of_dvd_sub hP
      set a := (t + 1) / 2
      set k := (t + 1) % 2
      have hak : t + 1 = 2 * a + k := (Nat.div_add_mod (t + 1) 2).symm
      have hd := Polynomial.modByMonic_add_div (Polynomial.X ^ a) P
      set r := Polynomial.X ^ a %ₘ P
      set q := Polynomial.X ^ a /ₘ P
      refine ⟨-(q * (r + Polynomial.X ^ a) * Polynomial.X ^ k), ?_⟩
      rw [hak]
      linear_combination ((r + Polynomial.X ^ a) * Polynomial.X ^ k) * hd

theorem bp_count (P : Polynomial ℝ) : ∀ t, (binaryRun P t).2 = (if t = 0 then 0 else t.log2 + 1) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero => rw [binaryRun]; rfl
    | succ t =>
      rw [binaryRun]
      simp only
      rw [ih _ (by omega), Nat.log2_def (t + 1)]
      by_cases h : 2 ≤ t + 1
      · rw [if_pos h, if_neg (show (t + 1) / 2 ≠ 0 by omega), if_neg (show t + 1 ≠ 0 by omega)]
      · rw [if_neg h, if_pos (show (t + 1) / 2 = 0 by omega), if_neg (show t + 1 ≠ 0 by omega)]

end OMA.X_mo_278622

open OMA.S_mo_278622 OMA.X_mo_278622 in
theorem OMA.solution : type_of% @OMA.S_mo_278622.main := by
  intro M m hm b₀ b₁ t
  refine ⟨mass_nonneg M b₀ b₁ t, mass_sum M b₀ b₁ t, ?_⟩
  intro P R
  have hP : P.Monic := by
    show (characteristic M m b₀ b₁).Monic
    rw [← charpoly_eq M m hm]; exact Matrix.charpoly_monic _
  have hdeg : P.natDegree = m + 1 := by
    show (characteristic M m b₀ b₁).natDegree = m + 1
    rw [← charpoly_eq M m hm, Matrix.charpoly_natDegree_eq_dim]; simp
  have hP1 : P ≠ 1 := by
    intro h; rw [h, Polynomial.natDegree_one] at hdeg; omega
  have hR : R = Polynomial.X ^ t %ₘ P := bp_eq P hP (by omega) t
  have hRdeg : R.natDegree < m + 1 := by
    rw [hR, ← hdeg]; exact Polynomial.natDegree_modByMonic_lt _ hP hP1
  refine ⟨by omega, ?_, bp_count P t⟩
  have key : (A M m b₀ b₁) ^ t = Polynomial.aeval (A M m b₀ b₁) R := by
    have hd := Polynomial.modByMonic_add_div (Polynomial.X ^ t) P
    have hz : Polynomial.aeval (A M m b₀ b₁) P = 0 := by
      show Polynomial.aeval (A M m b₀ b₁) (characteristic M m b₀ b₁) = 0
      rw [← charpoly_eq M m hm]; exact Matrix.aeval_self_charpoly _
    rw [hR]
    calc (A M m b₀ b₁) ^ t = Polynomial.aeval (A M m b₀ b₁) (Polynomial.X ^ t) := by simp
      _ = Polynomial.aeval (A M m b₀ b₁) (Polynomial.X ^ t %ₘ P + P * (Polynomial.X ^ t /ₘ P)) := by
          rw [hd]
      _ = _ := by rw [map_add, map_mul, hz, zero_mul, add_zero]
  have hm' := mass_eq M m b₀ b₁ t (Fin.last m)
  simp only [Fin.val_last] at hm'
  rw [hm', key, Polynomial.aeval_eq_sum_range' hRdeg, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  have := mass_eq M m b₀ b₁ j (Fin.last m)
  simp only [Fin.val_last] at this
  rw [Matrix.smul_apply, this, smul_eq_mul]
