import OMAStatements.S_mo_201867
import Mathlib

open Matrix OMA.S_mo_201867

namespace Aux201867

lemma aux_orth_entry {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ} (h : Orthogonal Q) (i j : Fin k) :
    |Q i j| ≤ 1 := by
  have h1 : (Qᵀ * Q) j j = 1 := by rw [h]; simp
  rw [Matrix.mul_apply] at h1
  simp only [Matrix.transpose_apply] at h1
  have h2 : Q i j * Q i j ≤ ∑ c, Q c j * Q c j :=
    Finset.single_le_sum (f := fun c => Q c j * Q c j) (fun c _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [h1] at h2
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma aux_mul_bound {n k : ℕ} (D : Matrix (Fin n) (Fin k) ℝ) {V : Matrix (Fin k) (Fin k) ℝ}
    (h : Orthogonal V) (i : Fin n) (j : Fin k) :
    |(D * V) i j| ≤ (∑ a, ∑ b, (D a b)^2) + (∑ a, ∑ b, |D a b|) + 1 := by
  have h1 : |(D * V) i j| ≤ ∑ c, |D i c| := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (aux_orth_entry h c j)
  have h2 : ∑ c, |D i c| ≤ ∑ a, ∑ b, |D a b| :=
    Finset.single_le_sum (f := fun a => ∑ b, |D a b|)
      (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ i)
  have h3 : (0:ℝ) ≤ ∑ a, ∑ b, (D a b)^2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  linarith

lemma aux_clamp_sq {B u x : ℝ} (hx : |x| ≤ B) :
    (max (-B) (min B u) - x)^2 ≤ (u - x)^2 := by
  have hx' := abs_le.mp hx
  rw [sq_le_sq]
  rcases le_total u B with h1 | h1
  · rcases le_total (-B) u with h2 | h2
    · rw [min_eq_right h1, max_eq_right h2]
    · rw [min_eq_right h1, max_eq_left h2]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have hB : -B ≤ B := by linarith
    rw [min_eq_left h1, max_eq_right hB]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

lemma aux_clamp_abs {B u : ℝ} (hB : 0 ≤ B) : |max (-B) (min B u)| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma aux_compact (n k : ℕ) (B : ℝ) :
    IsCompact {p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ |
      Toeplitz p.1 ∧ Orthogonal p.2 ∧ ∀ i j, |p.1 i j| ≤ B} := by
  have hbox : IsCompact
      (((Set.pi Set.univ fun (_ : Fin n) => Set.pi Set.univ fun (_ : Fin k) => Set.Icc (-B) B) ×ˢ
      (Set.pi Set.univ fun (_ : Fin k) => Set.pi Set.univ fun (_ : Fin k) =>
        Set.Icc (-1 : ℝ) 1)) : Set (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ)) :=
    IsCompact.prod (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  refine hbox.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ |
        Toeplitz p.1} := by
      simp only [Toeplitz, Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun i' =>
        isClosed_iInter fun j' => isClosed_iInter fun _ => ?_
      exact isClosed_eq (continuous_fst.matrix_elem i j) (continuous_fst.matrix_elem i' j')
    have h2 : IsClosed {p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ |
        Orthogonal p.2} := by
      unfold Orthogonal
      exact isClosed_eq (continuous_snd.matrix_transpose.matrix_mul continuous_snd)
        continuous_const
    have h3 : IsClosed {p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ |
        ∀ i j, |p.1 i j| ≤ B} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
      exact isClosed_le (continuous_abs.comp (continuous_fst.matrix_elem i j)) continuous_const
    exact h1.inter (h2.inter h3)
  · rintro ⟨U, V⟩ ⟨-, hV, hU⟩
    refine ⟨fun i _ j _ => abs_le.mp (hU i j), fun i _ j _ => abs_le.mp (aux_orth_entry hV i j)⟩

lemma aux_cont {n k : ℕ} (D : Matrix (Fin n) (Fin k) ℝ) :
    Continuous (fun p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ =>
      loss D p.1 p.2) := by
  unfold loss
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  refine Continuous.pow (Continuous.sub (continuous_fst.matrix_elem i j) ?_) 2
  exact (continuous_const.matrix_mul continuous_snd).matrix_elem i j

lemma aux_ne {n k : ℕ} (B : ℝ) (hB0 : 0 ≤ B) : {p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ |
      Toeplitz p.1 ∧ Orthogonal p.2 ∧ ∀ i j, |p.1 i j| ≤ B}.Nonempty := by
  refine ⟨(0, 1), ?_, ?_, ?_⟩
  · intro i j i' j' _
    simp
  · show (1 : Matrix (Fin k) (Fin k) ℝ)ᵀ * 1 = 1
    simp
  · intro i j
    simpa using hB0

def clampM {n k : ℕ} (B : ℝ) (U : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  fun i j => max (-B) (min B (U i j))

lemma clampM_apply {n k : ℕ} (B : ℝ) (U : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) (j : Fin k) :
    clampM B U i j = max (-B) (min B (U i j)) := rfl

lemma aux_clamp_toep {n k : ℕ} (B : ℝ) {U : Matrix (Fin n) (Fin k) ℝ} (hU : Toeplitz U) :
    Toeplitz (clampM B U) := by
  intro i j i' j' h
  rw [clampM_apply, clampM_apply, hU i j i' j' h]

lemma aux_clamp_bound {n k : ℕ} {B : ℝ} (hB : 0 ≤ B) (U : Matrix (Fin n) (Fin k) ℝ)
    (i : Fin n) (j : Fin k) : |clampM B U i j| ≤ B := by
  rw [clampM_apply]
  exact aux_clamp_abs hB

lemma aux_clamp_loss {n k : ℕ} (D : Matrix (Fin n) (Fin k) ℝ) (B : ℝ)
    (U : Matrix (Fin n) (Fin k) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (hDV : ∀ i j, |(D * V) i j| ≤ B) :
    loss D (clampM B U) V ≤ loss D U V := by
  unfold loss
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [clampM_apply]
  exact aux_clamp_sq (hDV i j)

lemma aux_clamp_mem {n k : ℕ} {B : ℝ} (hB : 0 ≤ B) {U : Matrix (Fin n) (Fin k) ℝ}
    {V : Matrix (Fin k) (Fin k) ℝ} (hU : Toeplitz U) (hV : Orthogonal V) :
    (clampM B U, V) ∈ {p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ |
        Toeplitz p.1 ∧ Orthogonal p.2 ∧ ∀ i j, |p.1 i j| ≤ B} :=
  ⟨aux_clamp_toep B hU, hV, aux_clamp_bound hB U⟩

lemma aux_main {n k : ℕ} (D : Matrix (Fin n) (Fin k) ℝ) (B : ℝ) (hB0 : 0 ≤ B)
    (hDV : ∀ V : Matrix (Fin k) (Fin k) ℝ, Orthogonal V → ∀ i j, |(D * V) i j| ≤ B) :
    ∃ (T : Matrix (Fin n) (Fin k) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ),
        Toeplitz T ∧ Orthogonal Q ∧ (∀ i j, |T i j| ≤ B) ∧ (∀ i j, |Q i j| ≤ 1) ∧
        ∀ U V, Toeplitz U → Orthogonal V → loss D T Q ≤ loss D U V := by
  have hK := aux_compact n k B
  have hne := aux_ne (n := n) (k := k) B hB0
  obtain ⟨⟨T, Q⟩, hTQ, hmin⟩ := hK.exists_isMinOn hne (aux_cont D).continuousOn
  refine ⟨T, Q, hTQ.1, hTQ.2.1, hTQ.2.2, fun i j => aux_orth_entry hTQ.2.1 i j, ?_⟩
  intro U V hU hV
  have h1 : loss D T Q ≤ loss D (clampM B U) V :=
    isMinOn_iff.mp hmin (clampM B U, V) (aux_clamp_mem hB0 hU hV)
  exact h1.trans (aux_clamp_loss D B U V (hDV V hV))

end Aux201867

open Aux201867

theorem OMA.solution : type_of% @OMA.S_mo_201867.main := by
  intro n k _ D
  refine aux_main D _ ?_ (fun V hV i j => aux_mul_bound D hV i j)
  have h3 : (0:ℝ) ≤ ∑ a, ∑ b, (D a b)^2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have h4 : (0:ℝ) ≤ ∑ a, ∑ b, |D a b| :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  linarith
