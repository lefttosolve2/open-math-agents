import OMAStatements.S_mo_376918

namespace OMA.X_mo_376918

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The coefficient linear in y in the Jordan identity at c + t y. -/
lemma polar (L : E →ₗ[ℝ] E →ₗ[ℝ] E) (sym : ∀ a b, L a b = L b a)
    (jor : ∀ a, Commute (L a) (L (L a a))) (c y v : E) :
    L (L c c) (L y v) + (2 : ℝ) • L (L c y) (L c v) =
    L y (L (L c c) v) + (2 : ℝ) • L c (L (L c y) v) := by
  have J (z : E) : L (L z z) (L z v) = L z (L (L z z) v) :=
    (LinearMap.congr_fun (jor z).eq v).symm
  have hp := J (c + y)
  have hm := J (c - y)
  simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply, sym y c] at hp hm
  linear_combination (norm := module) (1 / 2 : ℝ) • hp - (1 / 2 : ℝ) • hm - J y

lemma weights (L : E →ₗ[ℝ] E →ₗ[ℝ] E) (sym : ∀ a b, L a b = L b a)
    (jor : ∀ a, Commute (L a) (L (L a a))) {c y : E} (hc : L c c = c)
    (hy : y ≠ 0) {t : ℝ} (ht : L c y = t • y) :
    t = 0 ∨ t = 1 / 2 ∨ t = 1 := by
  have h := polar L sym jor c y c
  simp only [hc, sym y c, ht, map_smul, LinearMap.smul_apply,
    smul_smul, ← add_smul] at h
  have eqn := smul_left_injective ℝ hy h
  have roots : t * (t - 1 / 2) * (t - 1) = 0 := by linarith only [eqn]
  rcases mul_eq_zero.mp roots with hab | h
  · rcases mul_eq_zero.mp hab with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h))

end OMA.X_mo_376918

open OMA.S_mo_376918 OMA.X_mo_376918 in
theorem OMA.solution : type_of% @OMA.S_mo_376918.main := by
  classical
  intro E _ _ _ L e sym unit jor self r c frame orth total
  have commuteMaps : Pairwise (fun i j => Commute (L (c i)) (L (c j))) := by
    intro i j hij
    apply LinearMap.ext
    intro v
    change L (c i) (L (c j) v) = L (c j) (L (c i) v)
    have h := polar L sym jor (c i) (c j) v
    simpa only [(frame i).2.1, orth i j hij, map_zero, LinearMap.zero_apply,
      smul_zero, add_zero] using h
  have component {w : Fin r → ℝ} {v : E} (hv : v ∈ joint L c w) (i : Fin r) :
      L (c i) v = w i • v :=
    Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv i)
  refine ⟨LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute
    (fun i => self (c i)) commuteMaps, ?_, ?_, ?_⟩
  · intro w v hwv
    exact (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces
      (fun i => self (c i))).pairwise hwv
  · intro w hw
    obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
    refine ⟨?_, fun i => weights L sym jor (frame i).2.1 hne (component hv i)⟩
    apply smul_left_injective ℝ hne
    change (∑ i, w i) • v = (1 : ℝ) • v
    rw [one_smul, Finset.sum_smul]
    simp_rw [← component hv]
    rw [← LinearMap.sum_apply, ← map_sum, total, unit]
  · intro coeff w v hv
    apply Module.End.mem_eigenspace_iff.mpr
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      component hv, smul_smul, Finset.sum_smul]
