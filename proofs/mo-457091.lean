import OMAStatements.S_mo_457091
import Mathlib

def run457 : ℕ → ℚ × List ℕ
  | 0 => (0, [])
  | n + 1 =>
    match run457 n with
    | (s, l) =>
      let m : ℕ := if n + 1 = 1 then 1 else
        max 1 (⌈-((-1 : ℚ) ^ n * s) * ((n + 1 : ℕ) : ℚ)⌉).toNat
      (s + (-1) ^ n * (m : ℚ) / ((n + 1 : ℕ) : ℚ), l ++ [m])

theorem least_457 (c : ℚ) (n : ℕ) (hn : 0 < n) (m : ℕ)
    (h : IsLeast {m : ℕ | 0 < m ∧ 0 ≤ c + (m : ℚ) / (n : ℚ)} m) :
    m = max 1 (⌈-c * (n : ℚ)⌉).toNat := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  apply h.unique
  set M : ℕ := max 1 (⌈-c * (n : ℚ)⌉).toNat with hM
  constructor
  · refine ⟨lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
    have h2 : (⌈-c * (n : ℚ)⌉ : ℤ) ≤ (M : ℤ) := by
      have := Int.self_le_toNat ⌈-c * (n : ℚ)⌉
      have h3 : (⌈-c * (n : ℚ)⌉).toNat ≤ M := le_max_right _ _
      omega
    have h5 : ((⌈-c * (n : ℚ)⌉ : ℤ) : ℚ) ≤ (M : ℚ) := by exact_mod_cast h2
    have h4 : -c * (n : ℚ) ≤ (M : ℚ) := le_trans (Int.le_ceil _) h5
    have h6 : c + (M : ℚ) / (n : ℚ) = (c * n + M) / n := by field_simp
    rw [h6]
    apply div_nonneg _ hnq.le
    linarith
  · rintro k ⟨hk0, hk⟩
    apply max_le hk0
    rw [Int.toNat_le]
    apply Int.ceil_le.mpr
    have h6 : c + (k : ℚ) / (n : ℚ) = (c * n + k) / n := by field_simp
    rw [h6] at hk
    have : 0 ≤ c * n + (k : ℚ) := by
      by_contra hneg
      rw [not_le] at hneg
      have := div_neg_of_neg_of_pos hneg hnq
      linarith
    push_cast
    linarith
theorem link_457 (u : ℕ → ℕ) (h1 : u 1 = 1)
    (hl : ∀ n ≥ 2, IsLeast {m : ℕ | 0 < m ∧ OMA.S_mo_457091.Cond u n m} (u n)) :
    ∀ n, run457 n = (OMA.S_mo_457091.S u (n + 1), (List.range' 1 n).map u) := by
  intro n
  induction n with
  | zero => simp [run457, OMA.S_mo_457091.S]
  | succ n ih =>
    rw [run457, ih]
    have hm : (if n + 1 = 1 then 1 else
        max 1 (⌈-((-1 : ℚ) ^ n * OMA.S_mo_457091.S u (n + 1)) * ((n + 1 : ℕ) : ℚ)⌉).toNat) =
        u (n + 1) := by
      by_cases hn : n = 0
      · subst hn
        simp [h1]
      · rw [if_neg (by omega)]
        symm
        apply least_457 ((-1 : ℚ) ^ n * OMA.S_mo_457091.S u (n + 1)) (n + 1) (by omega)
        have := hl (n + 1) (by omega)
        unfold OMA.S_mo_457091.Cond at this
        rw [Nat.add_sub_cancel] at this
        exact this
    simp only
    rw [hm]
    refine Prod.ext ?_ ?_
    · simp only
      rw [OMA.S_mo_457091.S, OMA.S_mo_457091.S, Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1),
        Nat.add_sub_cancel]
    · simp only
      rw [List.range'_concat, List.map_append, List.map_singleton, one_mul, add_comm 1 n]

theorem OMA.solution : type_of% @OMA.S_mo_457091.main := by
  intro u h1 hl
  refine ⟨[0, 2, 0, 1, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1], by decide, ?_⟩
  have hr := link_457 u h1 hl 200
  have e : (List.range' 51 150).map u = ((List.range' 1 200).map u).drop 50 := by
    have hsplit : List.range' 1 50 ++ List.range' 51 150 = List.range' 1 200 := List.range'_append
    rw [← hsplit, List.map_append, List.drop_left' (by simp)]
  have hr2 : (run457 200).2 = List.map u (List.range' 1 200) := congrArg Prod.snd hr
  rw [e, ← hr2]
  decide +kernel
