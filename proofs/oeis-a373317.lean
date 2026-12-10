import OMAStatements.S_oeis_a373317

open OMA.S_oeis_a373317

namespace OMA.P_oeis_a373317

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma under100_bound (n : ℕ) (hn : n < 100) : (under100 n).sum ≤ 175 := by
  have h : ∀ i : Fin 100, (under100 i.val).sum ≤ 175 := by decide
  exact h ⟨n, hn⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma triple_bound (n : ℕ) (hn : n < 1000) : (triple n).sum ≤ 314 := by
  have h : ∀ i : Fin 10, (ranks (units[i.val]!)).sum ≤ 65 := by decide
  have hu := h ⟨n / 100, by omega⟩
  change (ranks (units[n / 100]!)).sum ≤ 65 at hu
  have ht := under100_bound (n % 100) (by omega)
  unfold triple
  rw [List.sum_append]
  split
  · simp
    omega
  · rw [List.sum_append]
    change (ranks (units[n / 100]!)).sum + 74 + (under100 (n % 100)).sum ≤ 314
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma scale_bound (extra : ℕ → List Char) (he : ∀ i, (ranks (extra i)).sum ≤ 216)
    (i : ℕ) : (scale extra i).sum ≤ 216 := by
  unfold scale
  split
  · rename_i hi
    have h : ∀ j : Fin 22, (ranks (scaleNames[j.val]!)).sum ≤ 216 := by decide
    exact h ⟨i, hi⟩
  · exact he i

lemma scale_zero (extra : ℕ → List Char) : scale extra 0 = [] := by rfl

lemma spell_zero (extra : ℕ → List Char) (f i : ℕ) : spell extra f i 0 = [] := by
  induction f generalizing i with
  | zero => rfl
  | succ f ih => simp [spell, ih]

lemma spell_bound (extra : ℕ → List Char) (he : ∀ i, (ranks (extra i)).sum ≤ 216)
    (f i n : ℕ) : (spell extra f i n).sum ≤ max 530 (n + 60) := by
  induction f generalizing i n with
  | zero => simp [spell]
  | succ f ih =>
    by_cases hn : n < 1000
    · have hq : n / 1000 = 0 := by omega
      rw [spell, hq, spell_zero]
      simp only [List.nil_append]
      split
      · simp
      · rw [List.sum_append]
        have ht := triple_bound (n % 1000) (by omega)
        have hs := scale_bound extra he i
        omega
    · rw [spell, List.sum_append]
      have hq := ih (i + 1) (n / 1000)
      have hq' : max 530 (n / 1000 + 60) + 530 ≤ n + 60 := by
        omega
      split
      · simp
        omega
      · rw [List.sum_append]
        have ht := triple_bound (n % 1000) (by omega)
        have hs := scale_bound extra he i
        omega

lemma large_bound (extra : ℕ → List Char) (he : ∀ i, (ranks (extra i)).sum ≤ 216)
    (f n : ℕ) (hn : 1000 ≤ n) : (spell extra (f+1) 0 n).sum < n := by
  have hq := spell_bound extra he f 1 (n / 1000)
  rw [spell, List.sum_append, scale_zero]
  simp only [Nat.zero_add]
  split
  · simp
    omega
  · rw [List.append_nil]
    have ht := triple_bound (n % 1000) (by omega)
    omega

lemma imbalance_le (n : ℕ) (w : List ℕ) (h : hasImbalance n w) : n ≤ w.sum := by
  obtain ⟨i, hi⟩ := h
  have hs := congrArg List.sum (List.take_append_drop i.val w)
  rw [List.sum_append] at hs
  unfold Nat.dist at hi
  omega

lemma small_spell (extra : ℕ → List Char) (f n : ℕ) (hn : 0 < n) (h : n < 1000) :
    spell extra (f+1) 0 n = triple n := by
  have hq : n / 1000 = 0 := by omega
  have hr : n % 1000 = n := by omega
  simp [spell, hq, hr, spell_zero, scale_zero, Nat.ne_of_gt hn]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma finite_check (n : ℕ) (hn : 0 < n) (hb : n ≤ 314) :
    hasImbalance n (triple n) ↔ n ∈ terms := by
  unfold hasImbalance
  interval_cases n <;> decide


lemma terms_bound (n : ℕ) (h : n ∈ terms) : n ≤ 314 := by
  unfold terms at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

end OMA.P_oeis_a373317

open OMA.P_oeis_a373317

theorem OMA.solution : type_of% @OMA.S_oeis_a373317.main := by
  intro extra he fuel n hn hf
  cases fuel with
  | zero =>
    simp at hf
    omega
  | succ f =>
    by_cases hl : 1000 ≤ n
    · constructor
      · intro h
        have hb := large_bound extra he f n hl
        have hi := imbalance_le n _ h
        omega
      · intro h
        have hh := terms_bound n h
        omega
    · have hsmall : n < 1000 := by omega
      rw [small_spell extra f n hn hsmall]
      by_cases hb : n ≤ 314
      · exact finite_check n hn hb
      · constructor
        · intro h
          have hi := imbalance_le n _ h
          have ht := triple_bound n hsmall
          omega
        · intro h
          have hh := terms_bound n h
          omega
