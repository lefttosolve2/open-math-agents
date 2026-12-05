import OMAStatements.S_arxiv_1906_05614
import Mathlib

open OMA.S_arxiv_1906_05614 Filter

-- Degenerate instance: two matrices with no rows and two columns. Then a solution is any
-- pair of distinct elements, the exponent equals -1, and with p = C / n the random set is
-- empty with probability tending to exp (-C), so the probability does not tend to one.

theorem OMA.aux_rank0 {W : Type} [Fintype W] (B : Matrix (Fin 0) W ℤ) : rationalRank B = 0 := by
  unfold rationalRank
  have h := Matrix.rank_le_card_height (B.map fun a => (a : ℚ))
  simpa using h

theorem OMA.aux_projDim (B : Matrix (Fin 0) (Fin 2) ℤ) (W : Finset (Fin 2)) :
    projectedDimension B W = (W.card : ℝ) := by
  unfold projectedDimension
  simp [OMA.aux_rank0]

theorem OMA.aux_card2 (W : Finset (Fin 2)) (hW : 2 ≤ W.card) : W.card = 2 := by
  have h := W.card_le_univ
  simp at h
  omega

theorem OMA.aux_density (B : Matrix (Fin 0) (Fin 2) ℤ) : density B = 1 := by
  unfold density
  have hs : {v : ℝ | ∃ W : Finset (Fin 2), 2 ≤ W.card ∧
      v = ((W.card : ℝ) - 1) / (projectedDimension B W - 1)} = {1} := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, OMA.aux_projDim]
    constructor
    · rintro ⟨W, hW, rfl⟩
      rw [OMA.aux_card2 W hW]; norm_num
    · rintro rfl
      exact ⟨Finset.univ, by simp, by rw [Finset.card_univ, Fintype.card_fin]; norm_num⟩
  rw [hs, csSup_singleton]

theorem OMA.aux_asym (B B' : Matrix (Fin 0) (Fin 2) ℤ) : asymmetricDensity B B' = 1 := by
  unfold asymmetricDensity
  have hs : {v : ℝ | ∃ W : Finset (Fin 2), 2 ≤ W.card ∧
      v = (W.card : ℝ) / (projectedDimension B W - 1 + (density B')⁻¹)} = {1} := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, OMA.aux_projDim, OMA.aux_density]
    constructor
    · rintro ⟨W, hW, rfl⟩
      rw [OMA.aux_card2 W hW]; norm_num
    · rintro rfl
      exact ⟨Finset.univ, by simp, by rw [Finset.card_univ, Fintype.card_fin]; norm_num⟩
  rw [hs, csSup_singleton]

theorem OMA.aux_not_has_empty {r n : ℕ} {rows cols : Fin r → ℕ}
    (A : ∀ i : Fin r, Matrix (Fin (rows i)) (Fin (cols i)) ℤ) (hc : ∀ i, 0 < cols i) :
    ¬ HasAsymmetricRadoProperty A (∅ : Finset (Fin n)) := by
  intro h
  obtain ⟨i, x, -⟩ := h (fun v => absurd v.2 (Finset.notMem_empty _))
  exact absurd (x ⟨0, hc i⟩).2 (Finset.notMem_empty _)

theorem OMA.aux_prob_le {r : ℕ} {rows cols : Fin r → ℕ}
    (A : ∀ i : Fin r, Matrix (Fin (rows i)) (Fin (cols i)) ℤ) (hc : ∀ i, 0 < cols i)
    (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    radoProbability A n p ≤ 1 - (1 - p) ^ n := by
  classical
  have hsum : ∑ X : Finset (Fin n), p ^ X.card * (1 - p) ^ (n - X.card) = 1 := by
    have h := Finset.sum_pow_mul_eq_add_pow p (1 - p) (Finset.univ : Finset (Fin n))
    simpa using h
  have hle : radoProbability A n p ≤ ∑ X : Finset (Fin n),
      (p ^ X.card * (1 - p) ^ (n - X.card) - if X = ∅ then (1 - p) ^ n else 0) := by
    unfold radoProbability
    apply Finset.sum_le_sum
    intro X _
    have hterm : 0 ≤ p ^ X.card * (1 - p) ^ (n - X.card) :=
      mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
    by_cases hX : X = ∅
    · subst hX
      rw [if_neg (OMA.aux_not_has_empty A hc)]
      simp
    · rw [if_neg hX]
      split_ifs <;> linarith
  rw [Finset.sum_sub_distrib, hsum,
    Finset.sum_ite_eq' Finset.univ (∅ : Finset (Fin n)) (fun _ => (1 - p) ^ n)] at hle
  simpa using hle

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1906_05614.main) := by
  intro h
  have hR : ∀ i : Fin (0 + 2), IsRadoMatrix
      ((fun _ => 0 : ∀ i : Fin (0 + 2), Matrix (Fin 0) (Fin 2) ℤ) i) := by
    intro i
    refine ⟨le_rfl, OMA.aux_rank0 _, ⟨fun j => ⟨j.val + 1, Nat.succ_pos _⟩, ?_, ?_⟩, ?_⟩
    · intro a b hab
      have h1 : (a : ℕ) + 1 = (b : ℕ) + 1 := congrArg Subtype.val hab
      exact Fin.ext (by omega)
    · intro i
      exact i.elim0
    · intro q hq color
      exact ⟨color ⟨1, Nat.one_pos⟩, fun _ => ⟨1, Nat.one_pos⟩,
        by intro i; exact i.elim0, fun _ => rfl⟩
  obtain ⟨c, C, hc, hcC, H⟩ := h 0 (fun _ => 0) (fun _ => 2) (fun _ => 0) hR
    (fun i j _ => le_of_eq ((OMA.aux_density _).trans (OMA.aux_density _).symm))
  have hC : 0 < C := hc.trans hcC
  let pf : ℕ → Set.Icc (0 : ℝ) 1 := fun n =>
    ⟨min 1 (C / n), le_min zero_le_one (div_nonneg hC.le (Nat.cast_nonneg n)), min_le_left _ _⟩
  have hpf : ∀ n : ℕ, Nat.ceil C + 1 ≤ n → (pf n).val = C / n ∧ (0 : ℝ) < n := by
    intro n hn
    have h1 : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
    have h2 : ((Nat.ceil C : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by linarith
    exact ⟨min_eq_right ((div_le_one hnpos).2 (by linarith)), hnpos⟩
  have H1 := (H pf).1
  rw [OMA.aux_asym] at H1
  have hev : ∀ᶠ (n : ℕ) in atTop, C * (n : ℝ) ^ (-(1 : ℝ)⁻¹) ≤ (pf n).val := by
    filter_upwards [eventually_ge_atTop (Nat.ceil C + 1)] with n hn
    rw [(hpf n hn).1, inv_one, Real.rpow_neg_one]
    exact le_of_eq (div_eq_mul_inv C n).symm
  have T1 := H1 hev
  have T2 : Tendsto (fun n : ℕ => 1 - (1 + (-C) / (n : ℝ)) ^ n) atTop
      (nhds (1 - Real.exp (-C))) :=
    (Real.tendsto_one_add_div_pow_exp (-C)).const_sub 1
  have hbound : ∀ᶠ (n : ℕ) in atTop, radoProbability
      (fun _ => 0 : ∀ i : Fin (0 + 2), Matrix (Fin 0) (Fin 2) ℤ) n (pf n).val ≤
      1 - (1 + (-C) / (n : ℝ)) ^ n := by
    filter_upwards [eventually_ge_atTop (Nat.ceil C + 1)] with n hn
    have h3 := OMA.aux_prob_le (fun _ => 0 : ∀ i : Fin (0 + 2), Matrix (Fin 0) (Fin 2) ℤ)
      (fun _ => two_pos) n (pf n).val (pf n).2.1 (pf n).2.2
    rw [(hpf n hn).1] at h3 ⊢
    have h4 : (1 : ℝ) - C / n = 1 + (-C) / n := by ring
    rw [← h4]
    exact h3
  have h5 := le_of_tendsto_of_tendsto T1 T2 hbound
  have h6 := Real.exp_pos (-C)
  linarith
