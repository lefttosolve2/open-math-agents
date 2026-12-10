import OMAStatements.S_mo_16856

open OMA.S_mo_16856

namespace OMA.P_mo_16856

noncomputable def dd : Data 4 := (fun t => (t.val : ℝ), fun t => (t.val : ℝ))

lemma ev {n : ℕ} (d : Data n) (I : Interval) (e : Data n) :
    evidence (PMF.pure (d, I)) e = if e = d then 1 else 0 := by
  unfold evidence
  by_cases h : e = d
  · subst h
    simp only [PMF.pure_apply, Prod.mk.injEq, true_and, if_pos rfl]
    exact tsum_ite_eq I (fun _ => (1 : ENNReal))
  · simp [PMF.pure_apply, Prod.ext_iff, h]

lemma fitsI (a : ℕ) (ha : a + 3 ≤ 4) : Fits dd (a, a + 3) := by
  refine ⟨le_refl _, ha, 1, 0, ?_⟩
  intro t _ _
  simp [dd]

lemma post {n : ℕ} (d : Data n) (I K : Interval) (hK : K ≠ I) :
    posterior (PMF.pure (d, I)) d K < posterior (PMF.pure (d, I)) d I := by
  unfold posterior
  rw [ev]
  simp [PMF.pure_apply, hK]

lemma supp {n : ℕ} (d : Data n) (I : Interval) (hI : Fits d I) :
    ∀ (e : Data n) (K : Interval), PMF.pure (d, I) (e, K) ≠ 0 → Fits e K := by
  intro e K h
  rw [PMF.pure_apply] at h
  by_cases h' : (e, K) = (d, I)
  · simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact hI
  · simp [h'] at h

end OMA.P_mo_16856

open OMA.P_mo_16856 in
theorem OMA.solution : type_of% @OMA.S_mo_16856.main := by
  refine ⟨4, dd, (0, 3), (1, 4), PMF.pure (dd, (0, 3)), PMF.pure (dd, (1, 4)), ?_, ?_,
    fitsI 0 (by norm_num), fitsI 1 (by norm_num), supp _ _ (fitsI 0 (by norm_num)),
    supp _ _ (fitsI 1 (by norm_num)), ?_, ?_, post _ _, post _ _⟩
  · intro a b h
    simp only [dd] at h
    exact Fin.ext (by exact_mod_cast h)
  · simp
  · intro e
    rw [ev, ev]
  · rw [ev]; simp
