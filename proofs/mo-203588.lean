import OMAStatements.S_mo_203588

open scoped BigOperators

namespace OMA.MarginalDuality

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

def marginals (s : I → J) (t : I → K) :
    (I → ℝ) →ₗ[ℝ] ((J → ℝ) × (K → ℝ)) where
  toFun w := (fun j => ∑ i with s i = j, w i, fun k => ∑ i with t i = k, w i)
  map_add' w z := by
    ext <;> simp [Finset.sum_add_distrib]
  map_smul' r w := by
    ext <;> simp [Finset.mul_sum]

lemma fiber_pairing (s : I → J) (w : I → ℝ) (u : J → ℝ) :
    (∑ j, u j * ∑ i with s i = j, w i) = ∑ i, u (s i) * w i := by
  simp_rw [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp

lemma functional_pi (f : (J → ℝ) →ₗ[ℝ] ℝ) (a : J → ℝ) :
    f a = ∑ j, f (Pi.single j 1) * a j := by
  conv_lhs => rw [pi_eq_sum_univ' a]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

lemma functional_expansion (f : ((J → ℝ) × (K → ℝ)) →ₗ[ℝ] ℝ)
    (a : J → ℝ) (b : K → ℝ) :
    f (a, b) = (∑ j, f (Pi.single j 1, 0) * a j) +
      ∑ k, f (0, Pi.single k 1) * b k := by
  have ha := functional_pi (f.comp (LinearMap.inl ℝ (J → ℝ) (K → ℝ))) a
  have hb := functional_pi (f.comp (LinearMap.inr ℝ (J → ℝ) (K → ℝ))) b
  change f (a, 0) = ∑ j, f (Pi.single j 1, 0) * a j at ha
  change f (0, b) = ∑ k, f (0, Pi.single k 1) * b k at hb
  calc
    f (a, b) = f (a, 0) + f (0, b) := by rw [← map_add]; simp
    _ = _ := by rw [ha, hb]

lemma functional_marginals (f : ((J → ℝ) × (K → ℝ)) →ₗ[ℝ] ℝ)
    (s : I → J) (t : I → K) (w : I → ℝ) :
    f (marginals s t w) = ∑ i,
      (f (Pi.single (s i) 1, 0) + f (0, Pi.single (t i) 1)) * w i := by
  rw [functional_expansion]
  change (∑ j, f (Pi.single j 1, 0) * ∑ i with s i = j, w i) +
    (∑ k, f (0, Pi.single k 1) * ∑ i with t i = k, w i) = _
  rw [fiber_pairing, fiber_pairing, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem image_simplex_dual (s : I → J) (t : I → K) (a : J → ℝ) (b : K → ℝ) :
    (a, b) ∈ (marginals s t) '' stdSimplex ℝ I ↔
      ∀ (u : J → ℝ) (v : K → ℝ) (c : ℝ),
        (∀ i, u (s i) + v (t i) ≤ c) →
          (∑ j, u j * a j) + (∑ k, v k * b k) ≤ c := by
  constructor
  · rintro ⟨w, hw, hwab⟩ u v c hc
    have ha : (fun j => ∑ i with s i = j, w i) = a := congrArg Prod.fst hwab
    have hb : (fun k => ∑ i with t i = k, w i) = b := congrArg Prod.snd hwab
    rw [← ha, ← hb, fiber_pairing, fiber_pairing, ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ i, c * w i := Finset.sum_le_sum fun i _ => by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (hc i) (hw.1 i)
      _ = c := by rw [← Finset.mul_sum, hw.2, mul_one]
  · intro h
    by_contra hn
    obtain ⟨f, c, hf, hab⟩ := geometric_hahn_banach_closed_point
      ((convex_stdSimplex ℝ I).linear_image (marginals s t))
      (((isCompact_stdSimplex ℝ I).image
        (marginals s t).continuous_of_finiteDimensional).isClosed) hn
    have hbound : f (a, b) ≤ c := by
      rw [show f (a, b) = (∑ j, f (Pi.single j 1, 0) * a j) +
        ∑ k, f (0, Pi.single k 1) * b k from
          functional_expansion f.toLinearMap a b]
      apply h
      intro i
      have hi := (hf _ ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, rfl⟩).le
      change f.toLinearMap (marginals s t (Pi.single i 1)) ≤ c at hi
      rw [functional_marginals] at hi
      simpa [Pi.single_apply, mul_ite] using hi
    exact (not_le_of_gt hab) hbound

end OMA.MarginalDuality

theorem OMA.solution : type_of% @OMA.S_mo_203588.main := by
  classical
  intro n a b
  rw [← OMA.MarginalDuality.image_simplex_dual
    OMA.S_mo_203588.anti OMA.S_mo_203588.diag a b]
  constructor
  · rintro ⟨w, hw, hsum, ha, hb⟩
    refine ⟨w, ⟨fun p => (hw p).1, hsum⟩, ?_⟩
    exact Prod.ext (funext ha) (funext hb)
  · rintro ⟨w, hw, hab⟩
    refine ⟨w, (fun p => mem_Icc_of_mem_stdSimplex hw p), hw.2, ?_, ?_⟩
    · exact fun i => congrFun (congrArg Prod.fst hab) i
    · exact fun i => congrFun (congrArg Prod.snd hab) i
