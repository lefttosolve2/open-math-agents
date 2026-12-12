import OMAStatements.S_mo_314715

open OMA.S_mo_314715
open scoped Matrix BigOperators

namespace OMA.P_mo_314715

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

lemma cast_mul (M : Matrix I J ℤ) (N : Matrix J K ℤ) :
    realEntries (M * N) = realEntries M * realEntries N :=
  Matrix.map_mul

lemma cast_one :
    realEntries (1 : Matrix I I ℤ) = 1 :=
  Matrix.map_one _ (by simp) (by simp)

lemma vec_inclusion (e : J ↪ I) (w : I → ℝ) :
    w ᵥ* realEntries (inclusion e) = w ∘ e := by
  funext j
  rw [Matrix.vecMul_apply_eq_sum]
  simp [realEntries, inclusion, Matrix.map_apply, mul_ite]

lemma inclusion_mul_apply (e : J ↪ I) (M : Matrix J J ℤ) (k j : J) :
    (inclusion e * M) (e k) j = M k j := by
  simp [Matrix.mul_apply, inclusion, e.injective.eq_iff, ite_mul]

end OMA.P_mo_314715

open OMA.P_mo_314715

theorem OMA.solution : type_of% @OMA.S_mo_314715.main := by
  intro I J _ _ _ _ e C D E F hCD hDC hFE
  dsimp only
  let A := D * (inclusion e * E)
  change C * A = inclusion e * E ∧
    (∀ B : Matrix I J ℤ, C * B = inclusion e * E → B = A) ∧
    ((∀ w ∈ chamber C, w ∘ e ∈ chamber E) ↔ ∀ i j, 0 ≤ A i j)
  have hCA : C * A = inclusion e * E := by
    dsimp [A]
    rw [← Matrix.mul_assoc, hCD, Matrix.one_mul]
  refine ⟨hCA, ?_, ?_⟩
  · intro B hB
    calc
      B = (D * C) * B := by rw [hDC, Matrix.one_mul]
      _ = D * (C * B) := by rw [Matrix.mul_assoc]
      _ = A := by rw [hB]
  have hR : realEntries D * realEntries C = 1 := by
    rw [← cast_mul, hDC, cast_one]
  have hRCA : realEntries C * realEntries A =
      realEntries (inclusion e) * realEntries E := by
    rw [← cast_mul, ← cast_mul, hCA]
  have hproj (w : I → ℝ) :
      (w ∘ e) ᵥ* realEntries E =
      (w ᵥ* realEntries C) ᵥ* realEntries A := by
    rw [← vec_inclusion, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hRCA]
  have hnz (j : J) : ∃ i, A i j ≠ 0 := by
    by_contra! hz
    have hE (k : J) : E k j = 0 := by
      rw [← inclusion_mul_apply e E k j, ← hCA, Matrix.mul_apply]
      simp [hz]
    have hh := congrArg (fun M : Matrix J J ℤ => M j j) hFE
    simp [Matrix.mul_apply, hE] at hh
  constructor
  · intro h i j
    by_contra! hn
    have hneg : A i j ≤ -1 := by omega
    let a : ℝ := A i j
    have ha : a ≤ -1 := by dsimp [a]; exact_mod_cast hneg
    let S := ((1 : I → ℝ) ᵥ* realEntries A) j
    let t := |S| + 1
    have ht : 0 < t := by dsimp [t]; positivity
    let x : I → ℝ := 1 + Pi.single i t
    have hx (k : I) : 0 < x k := by
      by_cases hk : k = i
      · subst k
        simp [x, ht.le, add_pos_of_pos_of_nonneg]
      · simp [x, Pi.single_apply, hk]
    let w := x ᵥ* realEntries D
    have hwEq : w ᵥ* realEntries C = x := by
      dsimp [w]
      rw [Matrix.vecMul_vecMul, hR, Matrix.vecMul_one]
    have hw : w ∈ chamber C := by
      change ∀ k, 0 < (w ᵥ* realEntries C) k
      rw [hwEq]
      exact hx
    have hp : 0 < ((w ∘ e) ᵥ* realEntries E) j := h w hw j
    rw [hproj, hwEq] at hp
    have hsum : (x ᵥ* realEntries A) j = S + t * a := by
      simp [x, Matrix.add_vecMul, Matrix.single_vecMul, S, a, realEntries,
        Matrix.row, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum] at hp
    have hle : t * a ≤ t * (-1) := mul_le_mul_of_nonneg_left ha ht.le
    have habs := le_abs_self S
    dsimp [t] at hle
    linarith
  · intro h w hw j
    change 0 < ((w ∘ e) ᵥ* realEntries E) j
    rw [hproj, Matrix.vecMul_apply_eq_sum]
    have hnn (i : I) : 0 ≤ (realEntries A) i j := by
      change 0 ≤ (A i j : ℝ)
      exact_mod_cast h i j
    refine Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (hnn i)) ?_
    obtain ⟨i, hi⟩ := hnz j
    refine ⟨i, Finset.mem_univ _, mul_pos (hw i) ?_⟩
    change 0 < (A i j : ℝ)
    exact_mod_cast lt_of_le_of_ne (h i j) (Ne.symm hi)
