import OMAStatements.S_mo_293674
import Mathlib

namespace W236C
open Finset

lemma fiber_le {n : ℕ} (f : Fin n → Fin n) (j : Fin n) : OMA.S_mo_293674.fiberSize f j ≤ n := by
  unfold OMA.S_mo_293674.fiberSize
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

lemma macc_pt {n : ℕ} (f : Fin n → Fin n) (k : ℕ) :
    OMA.S_mo_293674.macc f ≤ k + n * ∑ j, (OMA.S_mo_293674.fiberSize f j).choose k := by
  by_cases h : OMA.S_mo_293674.macc f < k
  · omega
  push Not at h
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [OMA.S_mo_293674.macc]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ hne (OMA.S_mo_293674.fiberSize f)
  have hm : OMA.S_mo_293674.macc f = OMA.S_mo_293674.fiberSize f j := hj
  have h1 : 1 ≤ (OMA.S_mo_293674.fiberSize f j).choose k := Nat.choose_pos (by omega)
  have h2 : (OMA.S_mo_293674.fiberSize f j).choose k ≤
      ∑ j, (OMA.S_mo_293674.fiberSize f j).choose k :=
    Finset.single_le_sum (f := fun j => (OMA.S_mo_293674.fiberSize f j).choose k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h3 := fiber_le f j
  calc OMA.S_mo_293674.macc f ≤ n := by omega
    _ = n * 1 := by ring
    _ ≤ n * ∑ j, (OMA.S_mo_293674.fiberSize f j).choose k := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := Nat.le_add_left _ _

lemma count_fix {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    (Finset.univ.filter (fun f : Fin n → Fin n => ∀ i ∈ S, f i = j)).card ≤ n ^ (n - S.card) := by
  have hc : Fintype.card (↥(Sᶜ) → Fin n) = n ^ (n - S.card) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  rw [← hc, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun f x => f x) (fun _ _ => Finset.mem_univ _) ?_
  intro f hf g hg hfg
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf hg
  funext i
  by_cases hi : i ∈ S
  · rw [hf i hi, hg i hi]
  · have := congrFun hfg ⟨i, Finset.mem_compl.mpr hi⟩
    simpa using this

lemma sum_choose {n : ℕ} (j : Fin n) (k : ℕ) :
    ∑ f : Fin n → Fin n, (OMA.S_mo_293674.fiberSize f j).choose k ≤ n.choose k * n ^ (n - k) := by
  have e : ∀ f : Fin n → Fin n, (OMA.S_mo_293674.fiberSize f j).choose k =
      ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        if (∀ i ∈ S, f i = j) then 1 else 0 := by
    intro f
    unfold OMA.S_mo_293674.fiberSize
    rw [← Finset.card_powersetCard, ← Finset.card_filter]
    congr 1
    ext S
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun _ _ => trivial, h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h1⟩
      exact ⟨h1, h2⟩
  simp_rw [e]
  rw [Finset.sum_comm]
  calc _ ≤ ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), n ^ (n - k) := by
        apply Finset.sum_le_sum
        intro S hS
        rw [Finset.mem_powersetCard] at hS
        rw [← Finset.card_filter, ← hS.2]
        exact count_fix S j
    _ = _ := by simp

end W236C

namespace W236C
open Finset

lemma nat_sum (n k : ℕ) :
    ∑ f : Fin n → Fin n, OMA.S_mo_293674.macc f ≤ n ^ n * k + n * (n * (n.choose k * n ^ (n - k))) := by
  calc ∑ f : Fin n → Fin n, OMA.S_mo_293674.macc f
      ≤ ∑ f : Fin n → Fin n, (k + n * ∑ j, (OMA.S_mo_293674.fiberSize f j).choose k) :=
        Finset.sum_le_sum (fun f _ => macc_pt f k)
    _ = n ^ n * k + n * ∑ j, ∑ f : Fin n → Fin n, (OMA.S_mo_293674.fiberSize f j).choose k := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
        simp
    _ ≤ n ^ n * k + n * ∑ j : Fin n, (n.choose k * n ^ (n - k)) := by
        gcongr with j
        exact sum_choose j k
    _ = _ := by simp

lemma real_choose (n k : ℕ) : ((n.choose k : ℕ) : ℝ) * (n : ℝ) ^ (n - k) ≤ (n : ℝ) ^ n / k.factorial := by
  rcases le_or_gt k n with h | h
  · have h1 := Nat.choose_le_pow_div (α := ℝ) k n
    have h2 : (n : ℝ) ^ n = (n : ℝ) ^ k * (n : ℝ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' h]
    rw [h2, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · rw [Nat.choose_eq_zero_of_lt h]
    simp only [Nat.cast_zero, zero_mul]
    positivity

lemma exp_le (n k : ℕ) (hn : 1 ≤ n) :
    OMA.S_mo_293674.expected n ≤ k + (n : ℝ) ^ 2 / k.factorial := by
  unfold OMA.S_mo_293674.expected
  have hpos : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  rw [div_le_iff₀ hpos]
  have h1 := nat_sum n k
  have h2 : (∑ f : Fin n → Fin n, (OMA.S_mo_293674.macc f : ℝ)) ≤
      (n : ℝ) ^ n * k + n * (n * ((n.choose k : ℕ) * (n : ℝ) ^ (n - k))) := by
    exact_mod_cast h1
  have h3 := real_choose n k
  have hn0 : (0 : ℝ) ≤ n := by positivity
  calc _ ≤ (n : ℝ) ^ n * k + n * (n * ((n.choose k : ℕ) * (n : ℝ) ^ (n - k))) := h2
    _ ≤ (n : ℝ) ^ n * k + n * (n * ((n : ℝ) ^ n / k.factorial)) := by gcongr
    _ = _ := by ring

lemma exp_le2 (n k : ℕ) (hn : 1 ≤ n) (c : ℝ) (hc : 0 < c) :
    OMA.S_mo_293674.expected n ≤ k + (n : ℝ) ^ 2 * Real.exp c / c ^ k := by
  have h := exp_le n k hn
  have h2 := Real.pow_div_factorial_le_exp c hc.le k
  have hck : 0 < c ^ k := by positivity
  have hf : (0 : ℝ) < k.factorial := by positivity
  have : (n : ℝ) ^ 2 / k.factorial ≤ (n : ℝ) ^ 2 * Real.exp c / c ^ k := by
    rw [div_le_div_iff₀ hf hck]
    rw [div_le_iff₀ hf] at h2
    calc (n : ℝ) ^ 2 * c ^ k ≤ (n : ℝ) ^ 2 * (Real.exp c * k.factorial) := by gcongr
      _ = _ := by ring
  linarith

end W236C

theorem OMA.solution : type_of% @OMA.S_mo_293674.main := by
  rintro ⟨L, hL, hT⟩
  set δ : ℝ := L / 4 with hδ
  have hδp : 0 < δ := by positivity
  set c : ℝ := Real.exp (4 / δ) with hc
  have hc1 : 1 ≤ c := Real.one_le_exp (by positivity)
  have hcp : 0 < c := by positivity
  have hlogc : Real.log c = 4 / δ := Real.log_exp _
  -- eventually the ratio exceeds L/2
  have hev : ∀ᶠ n : ℕ in Filter.atTop, L / 2 < OMA.S_mo_293674.expected n / Real.log n :=
    hT.eventually (lt_mem_nhds (by linarith))
  -- eventually log n is large
  have hlog : ∀ᶠ n : ℕ in Filter.atTop, (1 + Real.exp c) / δ + 1 ≤ Real.log n := by
    have := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact this.eventually (Filter.eventually_ge_atTop _)
  obtain ⟨n, h1, h2, h3⟩ := (hev.and (hlog.and (Filter.eventually_ge_atTop 1))).exists
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast h3
  have hnp : (0 : ℝ) < n := by linarith
  have hln : 0 < Real.log n := by
    have : 0 < (1 + Real.exp c) / δ := by positivity
    linarith
  set k : ℕ := ⌈δ * Real.log n⌉₊ with hk
  have hk1 : δ * Real.log n ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < δ * Real.log n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hE := W236C.exp_le2 n k h3 c hcp
  -- c ^ k ≥ n ^ 4
  have hck : (n : ℝ) ^ 4 ≤ c ^ k := by
    have e1 : (n : ℝ) ^ 4 = Real.exp (Real.log c * (δ * Real.log n)) := by
      rw [hlogc]
      have : 4 / δ * (δ * Real.log n) = 4 * Real.log n := by field_simp
      rw [this, mul_comm, Real.exp_mul, Real.exp_log hnp]
      norm_cast
    have e2 : c ^ k = Real.exp (Real.log c * k) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hcp]
    rw [e1, e2]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left hk1
    rw [hlogc]; positivity
  have hsmall : (n : ℝ) ^ 2 * Real.exp c / c ^ k ≤ Real.exp c := by
    have hck0 : 0 < c ^ k := by positivity
    rw [div_le_iff₀ hck0]
    have : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hnr (by norm_num)
    have hec : 0 < Real.exp c := Real.exp_pos c
    nlinarith
  have hE2 : OMA.S_mo_293674.expected n ≤ δ * Real.log n + 1 + Real.exp c := by linarith
  have hratio : OMA.S_mo_293674.expected n / Real.log n ≤ L / 2 := by
    rw [div_le_iff₀ hln]
    have : (1 + Real.exp c) ≤ δ * Real.log n := by
      have h4 : (1 + Real.exp c) / δ ≤ Real.log n := by linarith
      rw [div_le_iff₀ hδp] at h4
      linarith
    nlinarith
  linarith
