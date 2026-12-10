import OMAStatements.S_arxiv_2611_27153

open OMA.S_arxiv_2611_27153
open MeasureTheory TensorProduct

namespace OMA.P_arxiv_2611_27153

theorem norm_vanish (f : ℕ → ℝ) (h : ∀ n : ℕ, (n : ℝ) ≤ |f n|) :
    lorentzQuasiNorm Measure.count (Set.Ioi (0 : ℝ)) 2 1 f = 0 := by
  have hr (t : ℝ) : decreasingRearrangement Measure.count f t = 0 := by
    unfold decreasingRearrangement
    have he : {s : ℝ | 0 ≤ s ∧ Measure.count {x : ℕ | s < |f x|} ≤ ENNReal.ofReal t} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨m, hm⟩ := exists_nat_gt s
      have hi : Set.Infinite {x : ℕ | s < |f x|} :=
        (Set.Ici_infinite m).mono (by
          intro j hj
          have hj' : m ≤ j := hj
          exact hm.trans_le ((Nat.cast_le.mpr hj').trans (h j)))
      have hh := hs.2
      rw [Measure.count_apply_infinite hi] at hh
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hh)
    rw [he, Real.sInf_empty]
  simp [lorentzQuasiNorm, hr]

theorem proj_zero_of_rep {E X : Type} [AddCommGroup E] [Module ℝ E]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] (ν : E → ℝ)
    (hn : ∀ a, 0 ≤ ν a) (n : ℕ) (e : Fin n → E) (x : Fin n → X)
    (he : ∀ i, ν (e i) = 0) :
    projTensorNorm ν (∑ i : Fin n, TensorProduct.tmul ℝ (e i) (x i)) = 0 := by
  unfold projTensorNorm
  have hb : 0 ∈ {r : ℝ | ∃ (m : ℕ) (f : Fin m → E) (y : Fin m → X),
      (∑ i : Fin n, TensorProduct.tmul ℝ (e i) (x i)) =
        ∑ i : Fin m, TensorProduct.tmul ℝ (f i) (y i) ∧
      r = ∑ i : Fin m, ν (f i) * ‖y i‖} := by
    exact ⟨n, e, x, rfl, by simp [he]⟩
  have hl : ∀ r ∈ {r : ℝ | ∃ (m : ℕ) (f : Fin m → E) (y : Fin m → X),
      (∑ i : Fin n, TensorProduct.tmul ℝ (e i) (x i)) =
        ∑ i : Fin m, TensorProduct.tmul ℝ (f i) (y i) ∧
      r = ∑ i : Fin m, ν (f i) * ‖y i‖}, 0 ≤ r := by
    intro r hr
    obtain ⟨m, f, y, _, rfl⟩ := hr
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hn _) (norm_nonneg _))
  exact le_antisymm (csInf_le ⟨0, hl⟩ hb) (le_csInf ⟨0, hb⟩ hl)

theorem seq_proj_zero (n : ℕ) (a : Fin n → ℕ → ℝ) (x : Fin n → ℝ) :
    projTensorNorm (fun f => (lorentzQuasiNorm Measure.count (Set.Ioi (0 : ℝ)) 2 1 f).toReal)
      (∑ i : Fin n, TensorProduct.tmul ℝ (a i) (x i)) = 0 := by
  let b : Fin n → ℕ → ℝ := fun i j => |a i j| + j
  let d : Fin n → ℕ → ℝ := fun i j => a i j - b i j
  have hb (i : Fin n) : ∀ j : ℕ, (j : ℝ) ≤ |b i j| := by
    intro j
    have h := abs_nonneg (a i j)
    have h' := le_abs_self (b i j)
    dsimp [b] at h'
    linarith
  have hd (i : Fin n) : ∀ j : ℕ, (j : ℝ) ≤ |d i j| := by
    intro j
    have h := le_abs_self (a i j)
    have h' := neg_le_abs (d i j)
    dsimp [d, b] at h'
    linarith
  have ha (i : Fin n) : a i = b i + d i := by
    funext j
    simp [b, d]
  have hsum : (∑ i : Fin n, TensorProduct.tmul ℝ (a i) (x i)) =
      ∑ i : Fin (n+n), TensorProduct.tmul ℝ (Fin.append b d i) (Fin.append x x i) := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    simp_rw [ha, TensorProduct.add_tmul, Finset.sum_add_distrib]
  rw [hsum]
  apply proj_zero_of_rep
  · intro a
    exact ENNReal.toReal_nonneg
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [norm_vanish _ (hb j)]
    · rw [Fin.append_right, norm_vanish _ (hd j)]
      simp

end OMA.P_arxiv_2611_27153

open OMA.P_arxiv_2611_27153

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2611_27153.main) := by
  intro h
  have hh := h 2 1 (by norm_num) (by norm_num) (by norm_num) ℝ inferInstance
  apply hh
  refine ⟨0, 1, 1, by norm_num, le_rfl, ?_⟩
  intro n a x ha
  dsimp
  have hzero :
      projTensorNorm (fun f : Set.Ioo (0 : ℝ) 1 → ℝ =>
        (lorentzQuasiNorm (Measure.comap Subtype.val volume) (Set.Ioo (0 : ℝ) 1) 2 1 f).toReal)
        (0 : TensorProduct ℝ (Set.Ioo (0 : ℝ) 1 → ℝ) ℝ) = 0 := by
    simpa using
      (proj_zero_of_rep
        (fun f : Set.Ioo (0 : ℝ) 1 → ℝ =>
          (lorentzQuasiNorm (Measure.comap Subtype.val volume) (Set.Ioo (0 : ℝ) 1) 2 1 f).toReal)
        (fun _ => ENNReal.toReal_nonneg) 0 Fin.elim0 (fun _ => (0 : ℝ))
        (fun i => Fin.elim0 i))
  simp [LinearMap.zero_apply, hzero, seq_proj_zero]
