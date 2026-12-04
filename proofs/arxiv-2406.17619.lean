import OMAStatements.S_arxiv_2406_17619
import Mathlib

namespace OMA.S_arxiv_2406_17619

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators

lemma endpoint_eq_iff (S : ℕ → ℝ) (hS : Monotone S) (x : ℝ) (v : ℕ) (hv : 0 < v) :
    endpoint S x = v ↔ x ∈ Ico (S (v - 1)) (S v) := by
  classical
  unfold endpoint
  constructor
  · intro h
    split_ifs at h with hex
    · have hspec := Nat.find_spec hex
      have : Nat.find hex = v - 1 := by omega
      rw [this, show v - 1 + 1 = v by omega] at hspec
      exact hspec
    · omega
  · intro hx
    have hex : ∃ i : ℕ, x ∈ Ico (S i) (S (i + 1)) := ⟨v - 1, by rwa [show v - 1 + 1 = v by omega]⟩
    rw [dif_pos hex]
    have : Nat.find hex = v - 1 := by
      rw [Nat.find_eq_iff]
      refine ⟨by rwa [show v - 1 + 1 = v by omega], fun j hj hjx => ?_⟩
      have : S (j + 1) ≤ S (v - 1) := hS (by omega)
      exact absurd hjx.2 (not_lt.mpr (this.trans hx.1))
    omega

lemma endpoint_zero_iff (S : ℕ → ℝ) (x : ℝ) :
    endpoint S x = 0 ↔ x ∈ (⋃ i : ℕ, Ico (S i) (S (i + 1)))ᶜ := by
  classical
  unfold endpoint
  simp only [mem_compl_iff, mem_iUnion]
  split_ifs with hex
  · exact ⟨fun h => h.elim, fun h => absurd hex h⟩
  · exact ⟨fun _ => hex, fun _ => rfl⟩

lemma endpoint_measurable (S : ℕ → ℝ) (hS : Monotone S) : Measurable (endpoint S) := by
  refine measurable_to_countable' fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : endpoint S ⁻¹' {0} = (⋃ i : ℕ, Ico (S i) (S (i + 1)))ᶜ := by
      ext x; simp only [mem_preimage, mem_singleton_iff]; exact endpoint_zero_iff S x
    rw [this]
    exact (MeasurableSet.iUnion fun i => measurableSet_Ico).compl
  · have : endpoint S ⁻¹' {n} = Ico (S (n - 1)) (S n) := by
      ext x; simp only [mem_preimage, mem_singleton_iff]; exact endpoint_eq_iff S hS x n hn
    rw [this]; exact measurableSet_Ico

lemma tail_mono (ψ : ℕ → ℝ) (T : ℕ) (h01 : ∀ i, 1 ≤ i → i ≤ T → 0 ≤ 1 - ψ i ∧ 1 - ψ i ≤ 1) :
    Monotone (tailMass ψ T) := by
  intro v w hvw
  unfold tailMass
  have hsub : Finset.Ioc w T ⊆ Finset.Ioc v T := Finset.Ioc_subset_Ioc_left hvw
  rw [← Finset.prod_sdiff hsub]
  have hmem : ∀ i ∈ Finset.Ioc v T, 0 ≤ 1 - ψ i ∧ 1 - ψ i ≤ 1 := by
    intro i hi
    rw [Finset.mem_Ioc] at hi
    exact h01 i (by omega) hi.2
  have h1 : ∏ i ∈ Finset.Ioc v T \ Finset.Ioc w T, (1 - ψ i) ≤ 1 :=
    Finset.prod_le_one (fun i hi => (hmem i (Finset.sdiff_subset hi)).1)
      (fun i hi => (hmem i (Finset.sdiff_subset hi)).2)
  have h2 : 0 ≤ ∏ i ∈ Finset.Ioc w T, (1 - ψ i) :=
    Finset.prod_nonneg fun i hi => (hmem i (hsub hi)).1
  nlinarith

lemma tail_step (ψ : ℕ → ℝ) (T v : ℕ) (hv : 1 ≤ v) (hvT : v ≤ T) :
    tailMass ψ T (v - 1) = (1 - ψ v) * tailMass ψ T v := by
  unfold tailMass
  have : Finset.Ioc (v - 1) T = Finset.cons v (Finset.Ioc v T) (by simp) := by
    rw [← Finset.Icc_eq_cons_Ioc hvT]
    ext i; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [this, Finset.prod_cons]

end OMA.S_arxiv_2406_17619

open Set MeasureTheory ProbabilityTheory OMA.S_arxiv_2406_17619 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_17619.main := by
  intro Ω _ P _ T m hT _ ψ hψ1 hψ U hUm hind hlaw
  set S := tailMass ψ T with hSdef
  have h01 : ∀ i, 1 ≤ i → i ≤ T → 0 ≤ 1 - ψ i ∧ 1 - ψ i ≤ 1 := by
    intro i hi hiT
    rcases eq_or_lt_of_le hi with h | h
    · subst h; rw [hψ1]; norm_num
    · have := hψ i h hiT; constructor <;> linarith
  have hmono : Monotone S := tail_mono ψ T h01
  refine ⟨hind.comp (fun _ => endpoint S) (fun _ => endpoint_measurable S hmono), ?_⟩
  intro e v hv hve
  have heT : e.1.val ≤ T := e.1.2.2
  have he2 : 2 ≤ e.1.val := e.1.2.1
  set c := S (e.1.val - 1) with hc
  have hcpos : 0 < c := by
    rw [hc, hSdef]; unfold tailMass
    refine Finset.prod_pos fun i hi => ?_
    rw [Finset.mem_Ioc] at hi
    have := hψ i (by omega) hi.2
    linarith
  have hpre : (endpoint S ∘ U e) ⁻¹' {v} = U e ⁻¹' Ico (S (v - 1)) (S v) := by
    ext ω; simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff]
    exact endpoint_eq_iff S hmono _ v hv
  rw [hpre, ← Measure.map_apply (hUm e) measurableSet_Ico, hlaw e,
    ProbabilityTheory.cond_apply measurableSet_Ico]
  have ha0 : 0 ≤ S (v - 1) := by
    rw [hSdef]; unfold tailMass
    refine Finset.prod_nonneg fun i hi => ?_
    rw [Finset.mem_Ioc] at hi
    exact (h01 i (by omega) hi.2).1
  have hbc : S v ≤ c := hmono (by omega)
  have hab : S (v - 1) ≤ S v := hmono (by omega)
  have hinter : Ico 0 c ∩ Ico (S (v - 1)) (S v) = Ico (S (v - 1)) (S v) := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_Ico]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, h⟩
  have hstep : S v - S (v - 1) = ψ v * S v := by
    rw [hSdef, tail_step ψ T v hv (by omega)]; ring
  rw [hinter, Real.volume_Ico, Real.volume_Ico, sub_zero, hstep,
    ENNReal.ofReal_div_of_pos hcpos, ENNReal.div_eq_inv_mul]
