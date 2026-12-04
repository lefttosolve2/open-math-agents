import OMAStatements.S_arxiv_2007_15160
import Mathlib

-- Proof of pending statement arxiv-2007.15160 (pull request 141505), verified faithful against
-- Mayrand, Senecal, and St-Amant, Asymptotics of sloshing eigenvalues for a triangular prism,
-- Theorem 1.5 (equation 17, section 4.1).

open OMA.S_arxiv_2007_15160 Filter Asymptotics

namespace Arxiv200715160Proof

lemma cornerSine_pos {q m : ℕ} (hm : m < q / 2) : 0 < cornerSine q m := by
  unfold cornerSine
  have hq : 0 < q := by omega
  have h2m : 2 * m + 1 < 2 * q := by omega
  have harg_pos : 0 < (2 * (m : ℝ) + 1) * (Real.pi / (2 * (q : ℝ))) := by
    have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    positivity
  have harg_lt : (2 * (m : ℝ) + 1) * (Real.pi / (2 * (q : ℝ))) < Real.pi := by
    have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have h2m' : (2 * (m : ℝ) + 1) < 2 * (q : ℝ) := by exact_mod_cast h2m
    calc (2 * (m : ℝ) + 1) * (Real.pi / (2 * (q : ℝ)))
        < (2 * (q : ℝ)) * (Real.pi / (2 * (q : ℝ))) :=
          mul_lt_mul_of_pos_right h2m' (by positivity)
      _ = Real.pi := by field_simp
  exact Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt

lemma countFamily_sub_isBigO {a : ℝ} (ha : 0 < a) :
    (fun σ : ℝ => countFamily a σ - σ / a) =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop a] with σ hσ
  have hset : {n : ℕ | 0 < n ∧ (n : ℝ) * a < σ} = ((Finset.Ico 1 ⌈σ / a⌉₊ : Finset ℕ) : Set ℕ) := by
    ext n
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_Ico, Nat.lt_ceil, lt_div_iff₀ ha]
    constructor <;> intro h <;> exact ⟨by omega, h.2⟩
  have hcard : countFamily a σ = ((⌈σ / a⌉₊ - 1 : ℕ) : ℝ) := by
    unfold countFamily
    rw [hset, Set.ncard_coe_finset, Nat.card_Ico]
  have h1le : 1 ≤ ⌈σ / a⌉₊ := by
    have : (1 : ℝ) ≤ σ / a := (one_le_div ha).mpr hσ
    exact Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hle := Nat.le_ceil (σ / a)
      rw [h0, Nat.cast_zero] at hle
      linarith)
  have hcast : ((⌈σ / a⌉₊ - 1 : ℕ) : ℝ) = (⌈σ / a⌉₊ : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) h1le
  have hle : σ / a ≤ (⌈σ / a⌉₊ : ℝ) := Nat.le_ceil (σ / a)
  have hlt : (⌈σ / a⌉₊ : ℝ) < σ / a + 1 := Nat.ceil_lt_add_one (div_nonneg (le_trans ha.le hσ) ha.le)
  rw [hcard, hcast, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_le]
  constructor <;> linarith

lemma sum_isBigO_one {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, f i =O[atTop] (fun _ : ℝ => (1 : ℝ))) :
    (fun σ : ℝ => ∑ i ∈ s, f i σ) =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact Asymptotics.isBigO_zero _ _
  | insert a s ha ih =>
    have hfun : (fun σ : ℝ => ∑ i ∈ insert a s, f i σ) =
        fun σ => f a σ + ∑ i ∈ s, f i σ := by
      ext σ; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Arxiv200715160Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_15160.main := by
  intro q r hq hr hqr M hM
  have hrew : (fun σ : ℝ => edgeCount q r M σ -
      ((((q * r) % 2 : ℕ) : ℝ) * (M * σ / Real.pi) +
        (∑ m ∈ Finset.range (q / 2), M * σ / (Real.pi * cornerSine q m)) +
        ∑ m ∈ Finset.range (r / 2), M * σ / (Real.pi * cornerSine r m))) =
      fun σ =>
        (((q * r) % 2 : ℕ) : ℝ) * (countFamily (Real.pi / M) σ - σ / (Real.pi / M)) +
        (∑ m ∈ Finset.range (q / 2),
          (countFamily (Real.pi * cornerSine q m / M) σ - σ / (Real.pi * cornerSine q m / M))) +
        (∑ m ∈ Finset.range (r / 2),
          (countFamily (Real.pi * cornerSine r m / M) σ - σ / (Real.pi * cornerSine r m / M))) := by
    ext σ
    unfold edgeCount
    have h1 : σ / (Real.pi / M) = M * σ / Real.pi := by field_simp
    have h2 : ∀ m ∈ Finset.range (q / 2),
        σ / (Real.pi * cornerSine q m / M) = M * σ / (Real.pi * cornerSine q m) := by
      intro m hm
      have hpos : 0 < cornerSine q m := Arxiv200715160Proof.cornerSine_pos (Finset.mem_range.mp hm)
      field_simp [hpos.ne', Real.pi_pos.ne', hM.ne']
    have h3 : ∀ m ∈ Finset.range (r / 2),
        σ / (Real.pi * cornerSine r m / M) = M * σ / (Real.pi * cornerSine r m) := by
      intro m hm
      have hpos : 0 < cornerSine r m := Arxiv200715160Proof.cornerSine_pos (Finset.mem_range.mp hm)
      field_simp [hpos.ne', Real.pi_pos.ne', hM.ne']
    rw [h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_congr rfl h2, Finset.sum_congr rfl h3]
    ring
  rw [hrew]
  have hb1 : (fun σ : ℝ => (((q * r) % 2 : ℕ) : ℝ) *
      (countFamily (Real.pi / M) σ - σ / (Real.pi / M))) =O[atTop] (fun _ : ℝ => (1 : ℝ)) :=
    (Arxiv200715160Proof.countFamily_sub_isBigO (div_pos Real.pi_pos hM)).const_mul_left _
  have hb2 : (fun σ : ℝ => ∑ m ∈ Finset.range (q / 2),
      (countFamily (Real.pi * cornerSine q m / M) σ - σ / (Real.pi * cornerSine q m / M))) =O[atTop]
      (fun _ : ℝ => (1 : ℝ)) :=
    Arxiv200715160Proof.sum_isBigO_one _ _ fun m hm =>
      Arxiv200715160Proof.countFamily_sub_isBigO
        (div_pos (mul_pos Real.pi_pos (Arxiv200715160Proof.cornerSine_pos (Finset.mem_range.mp hm))) hM)
  have hb3 : (fun σ : ℝ => ∑ m ∈ Finset.range (r / 2),
      (countFamily (Real.pi * cornerSine r m / M) σ - σ / (Real.pi * cornerSine r m / M))) =O[atTop]
      (fun _ : ℝ => (1 : ℝ)) :=
    Arxiv200715160Proof.sum_isBigO_one _ _ fun m hm =>
      Arxiv200715160Proof.countFamily_sub_isBigO
        (div_pos (mul_pos Real.pi_pos (Arxiv200715160Proof.cornerSine_pos (Finset.mem_range.mp hm))) hM)
  exact (hb1.add hb2).add hb3
