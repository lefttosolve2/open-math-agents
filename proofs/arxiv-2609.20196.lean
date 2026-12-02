import OMAStatements.S_arxiv_2609_20196
import Mathlib

namespace OMA.W290C
open OMA.S_arxiv_2609_20196

theorem coord_apply (k n : ℕ) :
    ((coord k : c00) : BoundedContinuousFunction ℕ ℂ) n = if n = k then 1 else 0 := rfl

theorem sum_apply (J : Finset ℕ) (n : ℕ) :
    ((∑ j ∈ J, coord j : c00) : BoundedContinuousFunction ℕ ℂ) n = if n ∈ J then 1 else 0 := by
  rw [Submodule.coe_sum, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
  simp only [coord_apply]
  rw [Finset.sum_ite_eq]

theorem norm_sum_le (J : Finset ℕ) : ‖(∑ j ∈ J, coord j : c00)‖ ≤ 1 := by
  rw [Submodule.coe_norm, BoundedContinuousFunction.norm_le zero_le_one]
  intro n
  rw [sum_apply]
  split_ifs <;> simp

theorem norm_coord_le (k : ℕ) : ‖(coord k : c00)‖ ≤ 1 := by
  rw [show (coord k : c00) = ∑ j ∈ ({k} : Finset ℕ), coord j from (Finset.sum_singleton _ _).symm]
  exact norm_sum_le _

theorem hasDerivAt_line (X : Set (ℕ → ℂ)) (f : (ℕ → ℂ) → ℂ) (D : (ℕ → ℂ) → c00 →L[ℂ] ℂ)
    (x : ℕ → ℂ) (hx : HasFDerivAt (fun h : c00 => f (perturb x h)) (D x) 0) (k : ℕ) :
    HasDerivAt (fun z : ℂ => f (perturb x (z • coord k))) (D x (coord k)) 0 := by
  have h1 : HasDerivAt (fun z : ℂ => z • (coord k : c00)) ((1 : ℂ) • coord k) 0 :=
    (hasDerivAt_id (0 : ℂ)).smul_const (coord k)
  have h2 : HasFDerivAt (fun h : c00 => f (perturb x h)) (D x) ((0 : ℂ) • (coord k : c00)) := by
    rw [zero_smul]; exact hx
  have h3 := h2.comp_hasDerivAt (0 : ℂ) h1
  rw [one_smul] at h3
  convert h3 using 1 <;> rfl

end OMA.W290C

open OMA.S_arxiv_2609_20196 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20196.main := by
  intro X f D hbox hperm hhol x hx c ⟨N, hN⟩ i hi
  have hF := (hhol x hx).2
  obtain ⟨r, hr, hball⟩ := hbox x hx
  have hsame : ∀ j, x j = c → D x (coord j) = D x (coord i) := by
    intro j hj
    by_cases hij : j = i
    · rw [hij]
    have hdi := OMA.W290C.hasDerivAt_line X f D x hF i
    have hdj := OMA.W290C.hasDerivAt_line X f D x hF j
    have heq : (fun z : ℂ => f (perturb x (z • coord i))) =ᶠ[nhds 0]
        (fun z : ℂ => f (perturb x (z • coord j))) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
      have hz' : ‖z‖ < r := by simpa using hz
      have hmem : perturb x (z • coord i) ∈ X := by
        apply hball
        rw [norm_smul]
        calc ‖z‖ * ‖(coord i : c00)‖ ≤ ‖z‖ * 1 :=
              mul_le_mul_of_nonneg_left (OMA.W290C.norm_coord_le i) (norm_nonneg _)
          _ < r := by simpa using hz'
      have hfin : Set.Finite {k | Equiv.swap i j k ≠ k} := by
        apply ((Set.finite_singleton j).insert i).subset
        intro k hk
        simp only [Set.mem_ofPred_eq] at hk
        by_contra hc
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
        exact hk (Equiv.swap_apply_of_ne_of_ne hc.1 hc.2)
      have := (hperm _ hmem (Equiv.swap i j) hfin).2
      rw [← this]
      congr 1
      funext k
      simp only [perturb, Function.comp_apply, Submodule.coe_smul,
        BoundedContinuousFunction.coe_smul, OMA.W290C.coord_apply, smul_eq_mul]
      rw [Equiv.swap_apply_def]
      by_cases hki : k = i
      · subst hki; simp [hij, Ne.symm hij, hi, hj]
      · by_cases hkj : k = j
        · subst hkj; simp [hij, hi, hj]
        · simp [hki, hkj]
    exact hdj.unique (hdi.congr_of_eventuallyEq heq.symm)
  by_contra hne
  have hpos : 0 < ‖D x (coord i)‖ := norm_pos_iff.mpr hne
  obtain ⟨K, hK⟩ := exists_nat_gt (‖D x‖ / ‖D x (coord i)‖)
  have hsum : D x (∑ j ∈ Finset.Ico N (N + K), coord j) = (K : ℂ) * D x (coord i) := by
    rw [map_sum]
    rw [Finset.sum_congr rfl (fun j hj => hsame j (hN j (Finset.mem_Ico.mp hj).1)),
      Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
  have hb := (D x).le_opNorm (∑ j ∈ Finset.Ico N (N + K), coord j)
  rw [hsum, norm_mul] at hb
  have h1 := OMA.W290C.norm_sum_le (Finset.Ico N (N + K))
  have h2 : ‖D x‖ * ‖(∑ j ∈ Finset.Ico N (N + K), coord j : c00)‖ ≤ ‖D x‖ :=
    (mul_le_mul_of_nonneg_left h1 (norm_nonneg (D x))).trans (le_of_eq (mul_one _))
  rw [div_lt_iff₀ hpos] at hK
  simp only [Complex.norm_natCast] at hb
  linarith
