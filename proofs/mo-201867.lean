import OMAStatements.S_mo_201867
import Mathlib

open Matrix OMA.S_mo_201867

theorem OMA.solution : type_of% @OMA.S_mo_201867.main := by
  intro n k _ D
  have col : ∀ Q : Matrix (Fin k) (Fin k) ℝ, Qᵀ * Q = 1 → ∀ b j, |Q b j| ≤ 1 := fun Q hQ b j => by
    simpa using entry_norm_bound_of_unitary (U := Q) (mem_unitaryGroup_iff'.2 (by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]; exact hQ)) b j
  have hc : ∀ (m l : ℕ) (c : ℝ), IsCompact (Set.pi Set.univ fun _ : Fin m =>
      Set.pi Set.univ fun _ : Fin l => Set.Icc (-c) c : Set (Matrix (Fin m) (Fin l) ℝ)) :=
    fun m l c => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hS : 0 ≤ ∑ a, ∑ b, (D a b) ^ 2 := by positivity
  let K : Set (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ) :=
    (⋂ i, ⋂ j, ⋂ i', ⋂ j', ⋂ (_ : ((i : Fin n).val : ℤ) - (j : Fin k).val =
        ((i' : Fin n).val : ℤ) - (j' : Fin k).val), {p | p.1 i j = p.1 i' j'}) ∩
      {p | p.2ᵀ * p.2 = 1} ∩ {p | loss D p.1 p.2 ≤ ∑ a, ∑ b, (D a b) ^ 2}
  have hmemK : ∀ p, p ∈ K ↔ Toeplitz p.1 ∧ Orthogonal p.2 ∧
      loss D p.1 p.2 ≤ ∑ a, ∑ b, (D a b) ^ 2 := by
    intro p
    simp only [K, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq, Toeplitz, Orthogonal]
    tauto
  have hcont : Continuous (fun p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ =>
      loss D p.1 p.2) := by
    unfold loss
    simp only [mul_apply]
    fun_prop
  have hclosed : IsClosed K :=
    ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun i' =>
      isClosed_iInter fun j' => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_eq (continuous_snd.matrix_transpose.matrix_mul continuous_snd)
        continuous_const)).inter (isClosed_le hcont continuous_const)
  have bd : ∀ T Q, Qᵀ * Q = 1 → loss D T Q ≤ ∑ a, ∑ b, (D a b) ^ 2 →
      ∀ i j, |T i j| ≤ (∑ a, ∑ b, (D a b) ^ 2) + (∑ a, ∑ b, |D a b|) + 1 := by
    intro T Q hQ hl i j
    have hL : (T i j - (D * Q) i j) ^ 2 ≤ loss D T Q :=
      le_trans (Finset.single_le_sum (f := fun b => (T i b - (D * Q) i b) ^ 2)
        (fun b _ => sq_nonneg _) (Finset.mem_univ j))
        (Finset.single_le_sum (f := fun a => ∑ b, (T a b - (D * Q) a b) ^ 2)
          (fun a _ => by positivity) (Finset.mem_univ i))
    have hx : |(D * Q) i j| ≤ ∑ a, ∑ b, |D a b| := by
      rw [mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ => ?_).trans
        (Finset.single_le_sum (f := fun a => ∑ b, |D a b|) (fun a _ => by positivity)
          (Finset.mem_univ i)))
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (col Q hQ b j)
    nlinarith [sq_abs (T i j - (D * Q) i j), sq_nonneg (|T i j - (D * Q) i j| - 1),
      abs_sub_abs_le_abs_sub (T i j) ((D * Q) i j)]
  have hK : IsCompact K := ((hc n k _).prod (hc k k 1)).of_isClosed_subset hclosed fun p hp => by
    obtain ⟨-, h2, h3⟩ := (hmemK p).1 hp
    exact ⟨fun i _ j _ => abs_le.1 (bd _ _ h2 h3 i j), fun i _ j _ => abs_le.1 (col _ h2 i j)⟩
  obtain ⟨⟨T, Q⟩, hmem, hmin⟩ := hK.exists_isMinOn
    ⟨(0, 1), (hmemK _).2 ⟨fun _ _ _ _ _ => rfl, by simp [Orthogonal], by simp [loss]⟩⟩
    hcont.continuousOn
  obtain ⟨hT, hQ, hl⟩ := (hmemK _).1 hmem
  refine ⟨T, Q, hT, hQ, bd _ _ hQ hl, col _ hQ, fun U V hU hV => ?_⟩
  by_cases h : loss D U V ≤ ∑ a, ∑ b, (D a b) ^ 2
  · exact isMinOn_iff.mp hmin (U, V) ((hmemK _).2 ⟨hU, hV, h⟩)
  · exact hl.trans (not_le.1 h).le
