import OMAStatements.S_mo_203588
import Mathlib

open OMA.S_mo_203588

theorem pairing_fiber {n : ℕ} (g : Cell n → Diagonal n) (u : Diagonal n → ℝ) (w : Cell n → ℝ) :
    (∑ i, u i * (∑ p with g p = i, w p)) = ∑ p, w p * u (g p) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun p => {g p})]
  · simp [mul_comm]
  · intro i p; simp [eq_comm]

noncomputable def Lmap (n : ℕ) : (Cell n → ℝ) →ₗ[ℝ] (Diagonal n → ℝ) × (Diagonal n → ℝ) :=
  LinearMap.prod (LinearMap.pi fun i => ∑ p with anti p = i, LinearMap.proj p)
    (LinearMap.pi fun i => ∑ p with diag p = i, LinearMap.proj p)

theorem Lmap_apply (n : ℕ) (w : Cell n → ℝ) :
    Lmap n w = (fun i => ∑ p with anti p = i, w p, fun i => ∑ p with diag p = i, w p) := by
  ext i <;> simp [Lmap, LinearMap.sum_apply]

theorem dual_eval {n : ℕ} (f : StrongDual ℝ ((Diagonal n → ℝ) × (Diagonal n → ℝ)))
    (a b : Diagonal n → ℝ) :
    f (a, b) = (∑ i, f (Pi.single i 1, 0) * a i) + ∑ i, f (0, Pi.single i 1) * b i := by
  have ha : a = ∑ i, a i • (Pi.single i (1 : ℝ) : Diagonal n → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hb : b = ∑ i, b i • (Pi.single i (1 : ℝ) : Diagonal n → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hab : ((a, b) : (Diagonal n → ℝ) × (Diagonal n → ℝ)) =
      (∑ i, a i • ((Pi.single i (1 : ℝ) : Diagonal n → ℝ), (0 : Diagonal n → ℝ))) +
      ∑ i, b i • ((0 : Diagonal n → ℝ), (Pi.single i (1 : ℝ) : Diagonal n → ℝ)) := by
    conv_lhs => rw [ha, hb]
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
  rw [hab, map_add, map_sum, map_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> rw [map_smul, smul_eq_mul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_203588.main := by
  intro n a b
  constructor
  · rintro ⟨w, hw01, hw1, ha, hb⟩ u v c hc
    have e1 := pairing_fiber anti u w
    have e2 := pairing_fiber diag v w
    simp only [ha, hb] at e1 e2
    rw [e1, e2, ← Finset.sum_add_distrib]
    calc ∑ p, (w p * u (anti p) + w p * v (diag p)) ≤ ∑ p, w p * c := by
          apply Finset.sum_le_sum; intro p _
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hc p) (hw01 p).1
      _ = c := by rw [← Finset.sum_mul, hw1, one_mul]
  · intro H
    by_contra hno
    set K := (Lmap n) '' stdSimplex ℝ (Cell n) with hK
    have hKc : IsCompact K :=
      (isCompact_stdSimplex ℝ (Cell n)).image (Lmap n).continuous_of_finiteDimensional
    have hKv : Convex ℝ K := (convex_stdSimplex ℝ (Cell n)).linear_image (Lmap n)
    have hdisj : Disjoint K {(a, b)} := by
      rw [Set.disjoint_singleton_right]
      rintro ⟨w, hw, hwab⟩
      apply hno
      refine ⟨w, fun p => ⟨hw.1 p, ?_⟩, hw.2, ?_, ?_⟩
      · calc w p ≤ ∑ q, w q :=
              Finset.single_le_sum (fun q _ => hw.1 q) (Finset.mem_univ p)
          _ = 1 := hw.2
      · intro i
        have := congrArg (fun z => z.1 i) hwab
        simpa [Lmap_apply] using this
      · intro i
        have := congrArg (fun z => z.2 i) hwab
        simpa [Lmap_apply] using this
    obtain ⟨f, s, t, hs, hst, ht⟩ :=
      geometric_hahn_banach_compact_closed hKv hKc (convex_singleton _) isClosed_singleton hdisj
    have key := H (fun i => f (Pi.single i 1, 0)) (fun i => f (0, Pi.single i 1)) s ?_
    · have h1 := ht (a, b) rfl
      rw [dual_eval] at h1
      linarith
    · intro p
      have hmem : Lmap n (Pi.single p 1) ∈ K := by
        refine ⟨Pi.single p 1, ⟨?_, ?_⟩, rfl⟩
        · intro q; by_cases h : q = p <;> simp [Pi.single_apply, h]
        · simp
      have h2 := hs _ hmem
      rw [Lmap_apply, dual_eval] at h2
      have e1 : ∀ i, (∑ q with anti q = i, (Pi.single p (1 : ℝ) : Cell n → ℝ) q) =
          if anti p = i then 1 else 0 := by
        intro i
        by_cases hpi : anti p = i
        · rw [if_pos hpi, Finset.sum_eq_single p]
          · simp
          · intro q _ hq; simp [hq]
          · intro hp; simp [hpi] at hp
        · rw [if_neg hpi]
          apply Finset.sum_eq_zero
          intro q hq
          simp only [Finset.mem_filter] at hq
          have : q ≠ p := by rintro rfl; exact hpi hq.2
          simp [this]
      have e2 : ∀ i, (∑ q with diag q = i, (Pi.single p (1 : ℝ) : Cell n → ℝ) q) =
          if diag p = i then 1 else 0 := by
        intro i
        by_cases hpi : diag p = i
        · rw [if_pos hpi, Finset.sum_eq_single p]
          · simp
          · intro q _ hq; simp [hq]
          · intro hp; simp [hpi] at hp
        · rw [if_neg hpi]
          apply Finset.sum_eq_zero
          intro q hq
          simp only [Finset.mem_filter] at hq
          have : q ≠ p := by rintro rfl; exact hpi hq.2
          simp [this]
      simp only [e1, e2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        if_true] at h2
      linarith
