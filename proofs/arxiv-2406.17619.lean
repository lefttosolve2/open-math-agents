import OMAStatements.S_arxiv_2406_17619
import Mathlib

namespace PolyaEdge

open OMA.S_arxiv_2406_17619 Set MeasureTheory ProbabilityTheory

lemma tm_ge (ψ : ℕ → ℝ) (T i : ℕ) (h : T ≤ i) : tailMass ψ T i = 1 := by
  unfold tailMass
  rw [Finset.Ioc_eq_empty (by omega), Finset.prod_empty]

lemma tm_step (ψ : ℕ → ℝ) (T i : ℕ) (h : i < T) :
    tailMass ψ T i = (1 - ψ (i + 1)) * tailMass ψ T (i + 1) := by
  unfold tailMass
  have hins : Finset.Ioc i T = insert (i + 1) (Finset.Ioc (i + 1) T) := by
    ext j
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  rw [hins, Finset.prod_insert (by simp)]

lemma tm_pos (ψ : ℕ → ℝ) (T : ℕ) (hψ : ∀ i, 1 < i → i ≤ T → 0 < ψ i ∧ ψ i < 1)
    (i : ℕ) (hi : 1 ≤ i) : 0 < tailMass ψ T i := by
  unfold tailMass
  apply Finset.prod_pos
  intro j hj
  rw [Finset.mem_Ioc] at hj
  have := (hψ j (by omega) hj.2).2
  linarith

lemma tm_zero (ψ : ℕ → ℝ) (T : ℕ) (hT : 2 ≤ T) (h1 : ψ 1 = 1) : tailMass ψ T 0 = 0 := by
  unfold tailMass
  apply Finset.prod_eq_zero (i := 1)
  · rw [Finset.mem_Ioc]
    omega
  · rw [h1]
    ring

lemma tm_lt_succ (ψ : ℕ → ℝ) (T : ℕ) (hT : 2 ≤ T) (h1 : ψ 1 = 1)
    (hψ : ∀ i, 1 < i → i ≤ T → 0 < ψ i ∧ ψ i < 1) (i : ℕ) (hi : i < T) :
    tailMass ψ T i < tailMass ψ T (i + 1) := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [tm_zero ψ T hT h1]
    exact tm_pos ψ T hψ 1 le_rfl
  · rw [tm_step ψ T i hi]
    have hp := tm_pos ψ T hψ (i + 1) (by omega)
    have hq := (hψ (i + 1) (by omega) (by omega)).1
    nlinarith

lemma tm_mono (ψ : ℕ → ℝ) (T : ℕ) (hT : 2 ≤ T) (h1 : ψ 1 = 1)
    (hψ : ∀ i, 1 < i → i ≤ T → 0 < ψ i ∧ ψ i < 1) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ T) :
    tailMass ψ T i ≤ tailMass ψ T j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (ih (by omega)).trans (tm_lt_succ ψ T hT h1 hψ k (by omega)).le

lemma endpoint_eq_iff (ψ : ℕ → ℝ) (T : ℕ) (hT : 2 ≤ T) (h1 : ψ 1 = 1)
    (hψ : ∀ i, 1 < i → i ≤ T → 0 < ψ i ∧ ψ i < 1) (v : ℕ) (hv : 1 ≤ v) (x : ℝ) :
    endpoint (tailMass ψ T) x = v ↔ x ∈ Ico (tailMass ψ T (v - 1)) (tailMass ψ T v) := by
  classical
  unfold endpoint
  constructor
  · intro h
    split_ifs at h with hex
    · have hf : Nat.find hex = v - 1 := by omega
      have hs := Nat.find_spec hex
      rw [hf, Nat.sub_add_cancel hv] at hs
      exact hs
    · omega
  · intro hx
    have hvT : v ≤ T := by
      by_contra hc
      rw [tm_ge ψ T (v - 1) (by omega), tm_ge ψ T v (by omega)] at hx
      exact absurd hx.1 (not_le.mpr hx.2)
    have hex : ∃ i : ℕ, x ∈ Ico (tailMass ψ T i) (tailMass ψ T (i + 1)) :=
      ⟨v - 1, by rw [Nat.sub_add_cancel hv]; exact hx⟩
    rw [dif_pos hex]
    have hfind : Nat.find hex = v - 1 := by
      rw [Nat.find_eq_iff]
      refine ⟨by rw [Nat.sub_add_cancel hv]; exact hx, ?_⟩
      intro i hi hmem
      have hm := tm_mono ψ T hT h1 hψ (i + 1) (v - 1) (by omega) (by omega)
      have h2 := hmem.2
      have h3 := hx.1
      linarith
    omega

lemma endpoint_measurable (ψ : ℕ → ℝ) (T : ℕ) (hT : 2 ≤ T) (h1 : ψ 1 = 1)
    (hψ : ∀ i, 1 < i → i ≤ T → 0 < ψ i ∧ ψ i < 1) :
    Measurable (endpoint (tailMass ψ T)) := by
  classical
  apply measurable_to_countable'
  intro v
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · have hset : endpoint (tailMass ψ T) ⁻¹' {0} =
        (⋃ i : ℕ, Ico (tailMass ψ T i) (tailMass ψ T (i + 1)))ᶜ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion]
      unfold endpoint
      constructor
      · intro h hex
        rw [dif_pos hex] at h
        omega
      · intro h
        rw [dif_neg h]
    rw [hset]
    exact (MeasurableSet.iUnion fun i => measurableSet_Ico).compl
  · have hset : endpoint (tailMass ψ T) ⁻¹' {v} =
        Ico (tailMass ψ T (v - 1)) (tailMass ψ T v) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      exact endpoint_eq_iff ψ T hT h1 hψ v hv x
    rw [hset]
    exact measurableSet_Ico

end PolyaEdge

open OMA.S_arxiv_2406_17619 Set MeasureTheory ProbabilityTheory PolyaEdge

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_17619.main := by
  intro Ω _ P _ T m hT hm ψ h1 hψ U hU hind hlaw
  refine ⟨?_, ?_⟩
  · exact hind.comp (fun _ => endpoint (tailMass ψ T))
      (fun _ => endpoint_measurable ψ T hT h1 hψ)
  · intro e v hv hve
    have heT : e.1.val ≤ T := e.1.2.2
    have hset : (endpoint (tailMass ψ T) ∘ U e) ⁻¹' {v} =
        U e ⁻¹' Ico (tailMass ψ T (v - 1)) (tailMass ψ T v) := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, Function.comp_apply]
      exact endpoint_eq_iff ψ T hT h1 hψ v hv (U e ω)
    rw [hset, ← Measure.map_apply (hU e) measurableSet_Ico, hlaw e,
      cond_apply measurableSet_Ico]
    have hsub : Ico 0 (tailMass ψ T (e.1.val - 1)) ∩
        Ico (tailMass ψ T (v - 1)) (tailMass ψ T v) =
        Ico (tailMass ψ T (v - 1)) (tailMass ψ T v) := by
      apply inter_eq_self_of_subset_right
      apply Ico_subset_Ico
      · rw [← tm_zero ψ T hT h1]
        exact tm_mono ψ T hT h1 hψ 0 (v - 1) (by omega) (by omega)
      · exact tm_mono ψ T hT h1 hψ v (e.1.val - 1) (by omega) (by omega)
    rw [hsub, Real.volume_Ico, Real.volume_Ico, sub_zero]
    have hpos : 0 < tailMass ψ T (e.1.val - 1) := tm_pos ψ T hψ _ (by omega)
    have hstep : tailMass ψ T v - tailMass ψ T (v - 1) = ψ v * tailMass ψ T v := by
      have hs := tm_step ψ T (v - 1) (by omega)
      rw [Nat.sub_add_cancel hv] at hs
      rw [hs]
      ring
    rw [hstep, ENNReal.ofReal_div_of_pos hpos, ENNReal.div_eq_inv_mul]
