import OMAReductions.R_Erdos711_erdos_711_parts_i_R3

-- Reduction Erdos711.erdos_711.parts.i.R3.H2.R1 of step Erdos711.erdos_711.parts.i.R3.H2

/-!
# Reverse-greedy quadratic matching (`j = 1`) and zero-start closure for Erdős Problem 711(i)

The target step `OMA.R_Erdos711_erdos_711_parts_i_R3.H2` asks that for every `j ≥ 1`, there exists
`N : ℕ` such that for all `n ≥ N` and every `m : ℕ`, there exists `L` with
`Erdos711.HasDivisibleDistinctTuple n m L` and `L ^ j ≤ n ^ (j + 1)`.

Inside this reduction we prove unconditionally:
1. **Interval multiples lower bound** (`multiples_in_Ioo_card_ge`): for every `d > 0`, `m`, and
   `L ≥ 1`, the open interval `(m, m + L)` contains at least `(L - 1) / d` multiples of `d`.
2. **Unconditional closure of `j = 1`** (`reverse_greedy_quadratic_bound`): for every `n ≥ 2` and
   every `m : ℕ`, selecting multiples of `n, n - 1, ..., 1` in decreasing order inside
   `(m, m + n ^ 2)` succeeds greedily because `(r + 1) * (n - r) ≤ n ^ 2 - 1` for all `r < n`.
   Hence `Erdos711.HasDivisibleDistinctTuple n m (n ^ 2)` holds unconditionally with `(n ^ 2) ^ 1 ≤ n ^ 2`.
3. **Unconditional closure of `m = 0` for all `j ≥ 1`** (`zero_start_bound`): for every `j ≥ 1` and
   `n ≥ 2 ^ j`, `a i = i + 1` witnesses `HasDivisibleDistinctTuple n 0 (n + 1)` with
   `(n + 1) ^ j ≤ n ^ (j + 1)`.

This reduces the target cleanly to `2 ≤ j` and `1 ≤ m`, split by start position `m`:
- `H1`: Moderate-start regime (`1 ≤ m ≤ n ^ 2`) for `2 ≤ j`.
- `H2`: Large-start regime (`n ^ 2 < m`) for `2 ≤ j`.
-/

namespace OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1

open Finset

/-- Integer core for `2 ≤ j` in the moderate-start regime `1 ≤ m ≤ n ^ 2`. -/
def H1 : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, 1 ≤ m → m ≤ n ^ 2 →
    ∃ L, Erdos711.HasDivisibleDistinctTuple n m L ∧ L ^ j ≤ n ^ (j + 1)

/-- Integer core for `2 ≤ j` in the large-start regime `n ^ 2 < m`. -/
def H2 : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n ^ 2 < m →
    ∃ L, Erdos711.HasDivisibleDistinctTuple n m L ∧ L ^ j ≤ n ^ (j + 1)

section Proof

private lemma multiples_in_Ioo_card_ge {d m L : ℕ} (hd : 0 < d) (hL : 1 ≤ L) :
    (L - 1) / d ≤ ((Finset.Ioo m (m + L)).filter (fun v => d ∣ v)).card := by
  let f : ℕ → ℕ := fun k => d * (m / d + 1 + k)
  have hsub : (Finset.range ((L - 1) / d)).image f ⊆
      (Finset.Ioo m (m + L)).filter (fun v => d ∣ v) := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    have hk_lt : k < (L - 1) / d := Finset.mem_range.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨?_, ?_⟩, dvd_mul_right d _⟩
    · dsimp only [f]
      have hdiv := Nat.div_add_mod m d
      have hmod := Nat.mod_lt m hd
      have h1 : d * (m / d + 1) ≤ d * (m / d + 1 + k) := Nat.mul_le_mul_left d (by omega)
      rw [Nat.mul_add, mul_one] at h1
      omega
    · dsimp only [f]
      have h1 : d * (1 + k) ≤ L - 1 := by
        calc d * (1 + k) ≤ d * ((L - 1) / d) := Nat.mul_le_mul_left d (by omega)
          _ ≤ L - 1 := Nat.mul_div_le (L - 1) d
      have h2 : d * (m / d) ≤ m := Nat.mul_div_le m d
      have h3 : d * (m / d + 1 + k) = d * (m / d) + d * (1 + k) := by ring
      omega
  have hinj : Set.InjOn f (Finset.range ((L - 1) / d) : Set ℕ) := by
    intro a _ b _ hab
    have h1 : m / d + 1 + a = m / d + 1 + b := Nat.mul_left_cancel hd hab
    omega
  calc (L - 1) / d = (Finset.range ((L - 1) / d)).card := (Finset.card_range _).symm
    _ = ((Finset.range ((L - 1) / d)).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.Ioo m (m + L)).filter (fun v => d ∣ v)).card := Finset.card_le_card hsub

private lemma reverse_greedy_step_bound {n r : ℕ} (hn : 2 ≤ n) (hr : r < n) :
    (r + 1) * (n - r) ≤ n ^ 2 - 1 := by
  zify [show r ≤ n by omega, show 1 ≤ n ^ 2 by nlinarith]
  have hsq : (0 : ℤ) ≤ ((n : ℤ) - 1 - 2 * (r : ℤ)) ^ 2 := sq_nonneg _
  nlinarith

private lemma reverse_greedy_prefix {n m : ℕ} (hn : 2 ≤ n) :
    ∀ r ≤ n, ∃ g : Fin r → ℕ, Function.Injective g ∧
      ∀ i : Fin r, m < g i ∧ g i < m + n ^ 2 ∧ (n - i.val) ∣ g i := by
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro hrn
    obtain ⟨g, hginj, hgprop⟩ := ih (by omega)
    let used : Finset ℕ := Finset.univ.image g
    have hused_card : used.card ≤ r := by
      calc used.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
        _ = r := by simp
    let d := n - r
    have hd_pos : 0 < d := by omega
    let pool : Finset ℕ := (Finset.Ioo m (m + n ^ 2)).filter (fun v => d ∣ v)
    have hpool_ge : r + 1 ≤ pool.card := by
      have h1 : r + 1 ≤ (n ^ 2 - 1) / d := by
        rw [Nat.le_div_iff_mul_le hd_pos]
        exact reverse_greedy_step_bound hn (by omega)
      exact h1.trans (multiples_in_Ioo_card_ge hd_pos (by nlinarith))
    have hne : (pool \ used).Nonempty := by
      rw [← Finset.card_pos]
      have hle : pool.card - used.card ≤ (pool \ used).card := Finset.le_card_sdiff used pool
      omega
    obtain ⟨v, hv⟩ := hne
    have hv_pool : v ∈ pool := (Finset.mem_sdiff.mp hv).1
    have hv_not_used : v ∉ used := (Finset.mem_sdiff.mp hv).2
    have hv_Ioo : m < v ∧ v < m + n ^ 2 := Finset.mem_Ioo.mp (Finset.mem_filter.mp hv_pool).1
    have hv_dvd : d ∣ v := (Finset.mem_filter.mp hv_pool).2
    let g' : Fin (r + 1) → ℕ := fun i =>
      if h : i.val < r then g ⟨i.val, h⟩ else v
    refine ⟨g', ?_, ?_⟩
    · intro i j hij
      by_cases hi : i.val < r <;> by_cases hj : j.val < r
      · simp only [g', dif_pos hi, dif_pos hj] at hij
        have heq := hginj hij
        exact Fin.ext (congrArg (fun x : Fin r => x.val) heq)
      · simp only [g', dif_pos hi, dif_neg hj] at hij
        exfalso
        exact hv_not_used (Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, hij⟩)
      · simp only [g', dif_neg hi, dif_pos hj] at hij
        exfalso
        exact hv_not_used (Finset.mem_image.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, hij.symm⟩)
      · exact Fin.ext (by omega)
    · intro i
      by_cases hi : i.val < r
      · simp only [g', dif_pos hi]
        exact hgprop ⟨i.val, hi⟩
      · simp only [g', dif_neg hi]
        have hir : i.val = r := by omega
        rw [hir]
        exact ⟨hv_Ioo.1, hv_Ioo.2, hv_dvd⟩

private lemma reverse_greedy_quadratic_bound {n m : ℕ} (hn : 2 ≤ n) :
    Erdos711.HasDivisibleDistinctTuple n m (n ^ 2) := by
  obtain ⟨g, hginj, hgprop⟩ := reverse_greedy_prefix (m := m) hn n le_rfl
  let a : Fin n → ℕ := fun i => g ⟨n - 1 - i.val, by omega⟩
  refine ⟨a, ?_, ?_⟩
  · intro i j hij
    have heq := hginj hij
    have hval : n - 1 - i.val = n - 1 - j.val := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro i
    have h := hgprop ⟨n - 1 - i.val, by omega⟩
    have hsub : n - (n - 1 - i.val) = i.val + 1 := by omega
    rw [hsub] at h
    exact h

private lemma zero_start_bound {j n : ℕ} (hn : 2 ^ j ≤ n) :
    Erdos711.HasDivisibleDistinctTuple n 0 (n + 1) ∧ (n + 1) ^ j ≤ n ^ (j + 1) := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun i => i.val + 1, ?_, ?_⟩
    · intro i j hij
      dsimp only at hij
      exact Fin.ext (by omega)
    · intro i
      dsimp only
      exact ⟨by omega, by omega, dvd_refl _⟩
  · have hn1 : 1 ≤ n := by
      have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      omega
    calc (n + 1) ^ j ≤ (2 * n) ^ j := Nat.pow_le_pow_left (by omega) j
      _ = 2 ^ j * n ^ j := Nat.mul_pow 2 n j
      _ ≤ n * n ^ j := Nat.mul_le_mul_right _ hn
      _ = n ^ (j + 1) := by rw [pow_succ']

end Proof

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R3.H2 := by
  intro h1 h2 j hj
  by_cases hj1 : j = 1
  · subst hj1
    refine ⟨2, fun n hn m => ⟨n ^ 2, reverse_greedy_quadratic_bound hn, by simp⟩⟩
  · have hj2 : 2 ≤ j := by omega
    obtain ⟨N₁, hN₁⟩ := h1 j hj2
    obtain ⟨N₂, hN₂⟩ := h2 j hj2
    refine ⟨max (2 ^ j) (max N₁ N₂), fun n hn m => ?_⟩
    have hn_pow : 2 ^ j ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨n + 1, zero_start_bound hn_pow⟩
    · by_cases hm_le : m ≤ n ^ 2
      · exact hN₁ n hn1 m (by omega) hm_le
      · exact hN₂ n hn2 m (lt_of_not_ge hm_le)

end OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1
