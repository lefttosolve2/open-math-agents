import OMAStatements.S_mo_436091
open OMA.S_mo_436091
namespace OMAAux_S_mo_436091
lemma aff_contDiff {n : ℕ} (w p : EuclideanSpace ℝ (Fin n)) (N : WithTop ℕ∞) :
    ContDiff ℝ N (fun y => inner ℝ w (y - p)) :=
  contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)

lemma aff_deriv {n : ℕ} (w p : EuclideanSpace ℝ (Fin n)) (j : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ (j+2) (fun y => inner ℝ w (y - p)) z‖ = 0 := by
  have h1 : (fderiv ℝ (fun y => inner ℝ w (y - p))) = fun _ => innerSL ℝ w := by
    funext y
    have e : (fun y => inner ℝ w (y - p)) = fun y => innerSL ℝ w y - inner ℝ w p := by
      funext t; rw [inner_sub_right]; rfl
    rw [e]
    exact ((innerSL ℝ w).hasFDerivAt.sub_const _).fderiv
  rw [show j + 2 = (j+1) + 1 from rfl, ← norm_iteratedFDeriv_fderiv, h1,
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
  simp

lemma prod_deriv {n k : ℕ} (w p : Fin k → EuclideanSpace ℝ (Fin n)) (s : Finset (Fin k)) :
    ∀ m : ℕ, s.card < m → ∀ z : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ m (fun y => ∏ i ∈ s, inner ℝ (w i) (y - p i)) z‖ = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    intro m hm z
    simp only [Finset.prod_empty]
    rw [iteratedFDeriv_const_of_ne (by simp at hm; omega)]
    simp
  | insert a t ha ih =>
    intro m hm z
    rw [Finset.card_insert_of_notMem ha] at hm
    simp only [Finset.prod_insert ha]
    have hg : ContDiff ℝ (m : WithTop ℕ∞) (fun y => inner ℝ (w a) (y - p a)) := aff_contDiff _ _ _
    have hf : ContDiff ℝ (m : WithTop ℕ∞) (fun y => ∏ i ∈ t, inner ℝ (w i) (y - p i)) :=
      contDiff_prod (fun i _ => aff_contDiff _ _ _)
    refine le_antisymm ?_ (norm_nonneg _)
    refine (norm_iteratedFDeriv_mul_le hg hf z le_rfl).trans (le_of_eq (Finset.sum_eq_zero (fun i hi => ?_)))
    rw [Finset.mem_range] at hi
    by_cases h : t.card < m - i
    · rw [ih (m - i) h z, mul_zero]
    · obtain ⟨j, hj⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      have h0 : ‖iteratedFDeriv ℝ i (fun y => inner ℝ (w a) (y - p a)) z‖ = 0 := by
        rw [hj]; exact aff_deriv _ _ _ _
      rw [h0, mul_zero, zero_mul]

lemma nonvanish {n k : ℕ} (w p : Fin k → EuclideanSpace ℝ (Fin n)) (hw : ∀ i, w i ≠ 0) (s : Finset (Fin k)) :
    ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → U.Nonempty →
      ∃ y ∈ U, ∀ i ∈ s, inner ℝ (w i) (y - p i) ≠ (0:ℝ) := by
  induction s using Finset.induction_on with
  | empty =>
    rintro U _ ⟨y, hy⟩
    exact ⟨y, hy, by simp⟩
  | insert a t ha ih =>
    intro U hU ⟨y, hy⟩
    have hopen : IsOpen (U ∩ {y | inner ℝ (w a) (y - p a) ≠ (0:ℝ)}) :=
      hU.inter (isOpen_ne.preimage (aff_contDiff (w a) (p a) 0).continuous)
    have hne : (U ∩ {y | inner ℝ (w a) (y - p a) ≠ (0:ℝ)}).Nonempty := by
      by_cases h : inner ℝ (w a) (y - p a) = (0:ℝ)
      · obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hU y hy
        have hwa : 0 < ‖w a‖ := norm_pos_iff.mpr (hw a)
        have he : 0 < r / (2 * ‖w a‖) := by positivity
        refine ⟨y + (r / (2 * ‖w a‖)) • w a, hb ?_, ?_⟩
        · rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg he.le]
          have : r / (2 * ‖w a‖) * ‖w a‖ = r / 2 := by field_simp
          rw [this]; linarith
        · show inner ℝ (w a) (y + (r / (2 * ‖w a‖)) • w a - p a) ≠ (0:ℝ)
          rw [add_sub_right_comm, inner_add_right, h, zero_add, real_inner_smul_right,
            real_inner_self_eq_norm_sq]
          exact (mul_pos he (pow_pos hwa 2)).ne'
      · exact ⟨y, hy, h⟩
    obtain ⟨z, hz, h⟩ := ih _ hopen hne
    refine ⟨z, hz.1, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hz.2
    · exact h i hi
theorem main_aux : ∀ (n k : ℕ), 2 ≤ n → 2 ≤ k →
    ∀ (x : Fin k → EuclideanSpace ℝ (Fin n)) (K : Set (EuclideanSpace ℝ (Fin n))),
      Convex ℝ K → Bornology.IsBounded K → (interior K).Nonempty → (∀ i, x i ∈ K) →
      ¬ ∃ C : ℝ, ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → (∀ i, f (x i) = 0) →
          ∀ M : ℝ, (∀ z ∈ K, ‖iteratedFDeriv ℝ k f z‖ ≤ M) → ∀ y ∈ K, |f y| ≤ C * M  := by
  rintro n k hn hk x K _ _ hint hx ⟨C, hC⟩
  obtain ⟨i0, hi0⟩ : ∃ i : Fin k, i.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨i1, hi1⟩ : ∃ i : Fin k, i.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have h01 : i0 ≠ i1 := by intro h; rw [h, hi1] at hi0; omega
  have hw0 : ∃ w : EuclideanSpace ℝ (Fin n), w ≠ 0 ∧ inner ℝ w (x i1 - x i0) = (0:ℝ) := by
    have : (ℝ ∙ (x i1 - x i0))ᗮ ≠ ⊥ := by
      intro h
      rw [Submodule.orthogonal_eq_bot_iff] at h
      have h1 := finrank_span_le_card (R := ℝ) ({x i1 - x i0} : Set (EuclideanSpace ℝ (Fin n)))
      rw [h, finrank_top, finrank_euclideanSpace_fin] at h1
      simp at h1
      omega
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp this
    refine ⟨w, hw0, ?_⟩
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
  obtain ⟨w0, hw0ne, hw0⟩ := hw0
  have he : (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1:ℝ)) ≠ 0 := by
    intro h
    have := congrArg norm h
    simp at this
  obtain ⟨w, hw⟩ : ∃ w : Fin k → EuclideanSpace ℝ (Fin n),
      w = fun i => if i = i0 then w0 else EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1:ℝ) := ⟨_, rfl⟩
  have hwne : ∀ i, w i ≠ 0 := by
    intro i
    rw [hw]
    by_cases h : i = i0
    · simp only [if_pos h]; exact hw0ne
    · simp only [if_neg h]; exact he
  have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y => ∏ i ∈ Finset.univ.erase i1, inner ℝ (w i) (y - x i)) :=
    contDiff_prod (fun i _ => aff_contDiff _ _ _)
  have hzero : ∀ j, (∏ i ∈ Finset.univ.erase i1, inner ℝ (w i) (x j - x i)) = (0:ℝ) := by
    intro j
    by_cases h : j = i1
    · refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h01, Finset.mem_univ _⟩) ?_
      rw [h, hw]
      simp only [if_pos]
      exact hw0
    · refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩) ?_
      rw [sub_self, inner_zero_right]
  have hcard : (Finset.univ.erase i1).card < k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have h := hC _ hsmooth hzero 0 (fun z _ => le_of_eq (prod_deriv w x _ k hcard z))
  obtain ⟨y, hy, hne⟩ := nonvanish w x hwne (Finset.univ.erase i1) (interior K) isOpen_interior hint
  have h1 := h y (interior_subset hy)
  rw [mul_zero] at h1
  exact Finset.prod_ne_zero_iff.mpr hne (abs_nonpos_iff.mp h1)
end OMAAux_S_mo_436091

theorem OMA.solution : type_of% @OMA.S_mo_436091.main := by exact @OMAAux_S_mo_436091.main_aux
