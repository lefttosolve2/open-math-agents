import OMAStatements.S_arxiv_2009_07614

open OMA.S_arxiv_2009_07614

lemma OMA.anticomm {V : Type*} [AddCommGroup V] [Module ℚ V] (a b : V) :
    ExteriorAlgebra.ι ℚ a * ExteriorAlgebra.ι ℚ b = -(ExteriorAlgebra.ι ℚ b * ExteriorAlgebra.ι ℚ a) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := ℚ) (a + b)
  rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero] at h
  rw [eq_neg_iff_add_eq_zero]
  simpa using h

lemma OMA.zero_of_eq_neg {V : Type*} [AddCommGroup V] [Module ℚ V] (S : ExteriorAlgebra ℚ V)
    (h : S = -S) : S = 0 := by
  have h2 : (2:ℚ) • S = 0 := by rw [two_smul]; nth_rewrite 2 [h]; simp
  have := congrArg (fun t => (1/2:ℚ) • t) h2
  simpa [smul_smul] using this

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_07614.main := by
  intro G V _ _ _ _ g hg y z
  set ι := ExteriorAlgebra.ι ℚ (M := V)
  have hsum : ∀ c : G, ∑ x : G, pair g c x = 2 • ∑ t : G, g t := by
    intro c
    simp only [pair, Finset.sum_add_distrib]
    rw [two_smul]
    congr 1
    · exact Equiv.sum_comp (Equiv.addLeft c) g
    · exact Equiv.sum_comp (Equiv.subLeft c) g
  -- four vanishing sums
  have t1 : ∑ x : G, ι (g (z + x)) * ι (g (y + x)) = 0 := by
    apply OMA.zero_of_eq_neg
    have e : Function.Involutive (fun x : G => -x - y - z) := fun x => by dsimp only; abel
    conv_lhs => rw [← Equiv.sum_comp (e.toPerm _)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Function.Involutive.coe_toPerm]
    rw [OMA.anticomm]
    congr 2
    · rw [← hg]; congr 1; abel
    · rw [← hg]; congr 1; abel
  have t2 : ∑ x : G, ι (g (z + x)) * ι (g (y - x)) = 0 := by
    apply OMA.zero_of_eq_neg
    have e : Function.Involutive (fun x : G => y - z - x) := fun x => by dsimp only; abel
    conv_lhs => rw [← Equiv.sum_comp (e.toPerm _)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Function.Involutive.coe_toPerm]
    rw [OMA.anticomm]
    congr 3 <;> abel
  have t3 : ∑ x : G, ι (g (z - x)) * ι (g (y + x)) = 0 := by
    apply OMA.zero_of_eq_neg
    have e : Function.Involutive (fun x : G => z - y - x) := fun x => by dsimp only; abel
    conv_lhs => rw [← Equiv.sum_comp (e.toPerm _)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Function.Involutive.coe_toPerm]
    rw [OMA.anticomm]
    congr 3 <;> abel
  have t4 : ∑ x : G, ι (g (z - x)) * ι (g (y - x)) = 0 := by
    apply OMA.zero_of_eq_neg
    have e : Function.Involutive (fun x : G => y + z - x) := fun x => by dsimp only; abel
    conv_lhs => rw [← Equiv.sum_comp (e.toPerm _)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Function.Involutive.coe_toPerm]
    rw [OMA.anticomm]
    congr 2
    · rw [← hg]; congr 1; abel
    · rw [← hg]; congr 1; abel
  have hAB : ∑ x : G, wedge (pair g z x) (pair g y x) = 0 := by
    simp only [wedge, pair, map_add, add_mul, mul_add, Finset.sum_add_distrib]
    rw [t1, t2, t3, t4]; simp
  simp only [phi, Finset.sum_add_distrib, hAB, zero_add]
  have hB : ∑ x : G, wedge (pair g y x) (pair g z y) = wedge (∑ x : G, pair g y x) (pair g z y) := by
    simp only [wedge, map_sum, Finset.sum_mul]
  have hC : ∑ x : G, wedge (pair g z y) (pair g z x) = wedge (pair g z y) (∑ x : G, pair g z x) := by
    simp only [wedge, map_sum, Finset.mul_sum]
  rw [hB, hC, hsum, hsum, wedge, wedge, OMA.anticomm (pair g z y)]
  simp
