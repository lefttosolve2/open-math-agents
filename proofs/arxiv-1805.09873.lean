import OMAStatements.S_arxiv_1805_09873
import Mathlib

open OMA.S_arxiv_1805_09873

lemma OMA.proj {n : ℕ} (K : Set (Sample n)) (hne : K.Nonempty) (hc : IsClosed K) (hK : Convex ℝ K)
    (y : Sample n) : ∃! r, bestFit y K r := by
  obtain ⟨r, hr, hd⟩ := hc.exists_infDist_eq_dist hne y
  have k : ∀ s ∈ K, ‖y - r‖ ^ 2 / 2 ≤ ‖y - s‖ ^ 2 / 2 := fun s hs => by
    have := Metric.infDist_le_dist_of_mem (x := y) hs
    rw [hd] at this
    simp only [dist_eq_norm] at this
    gcongr
  refine ⟨r, ⟨hr, k⟩, fun a ha => ?_⟩
  have hm := hK ha.1 hr (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  have h1 := ha.2 _ hm
  have h2 := k _ hm
  have e : y - ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • r) = (1 / 2 : ℝ) • ((y - a) + (y - r)) := by module
  have p := parallelogram_law_with_norm ℝ (y - a) (y - r)
  rw [e, norm_smul, show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num] at h1 h2
  rw [show y - a - (y - r) = r - a by abel] at p
  have : ‖r - a‖ ^ 2 ≤ 0 := by nlinarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))))).symm

lemma OMA.closed_cv {n : ℕ} (x : Fin n → ℝ) : IsClosed (concaveValues x) := by
  simp only [concaveValues, Set.setOf_forall]
  repeat refine isClosed_iInter fun _ => ?_
  apply isClosed_le <;> fun_prop

lemma OMA.convex_cv {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) : Convex ℝ (concaveValues x) := by
  intro r hr s hs a b ha hb hab i j k hij hjk
  have e1 : 0 ≤ x k - x j := sub_nonneg.2 (hx hjk).le
  have e2 : 0 ≤ x j - x i := sub_nonneg.2 (hx hij).le
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (hr i j k hij hjk) ha, mul_le_mul_of_nonneg_left (hs i j k hij hjk) hb]

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_09873.main := by
  have z : ∀ {n} (x : Fin n → ℝ), (0 : Sample n) ∈ concaveValues x := by
    intro n x i j k _ _; simp
  refine ⟨fun n x hx y => OMA.proj _ ⟨0, z x⟩ (OMA.closed_cv x) (OMA.convex_cv x hx) y,
    fun n x hx y k => OMA.proj (concaveValues x ∩ {r | r k = 0}) ⟨0, z x, by simp⟩
      ((OMA.closed_cv x).inter ?_) ((OMA.convex_cv x hx).inter ?_) y⟩
  · exact isClosed_eq (by fun_prop) continuous_const
  · intro r hr s hs a b _ _ _
    simp only [Set.mem_setOf_eq] at *
    simp [hr, hs]
