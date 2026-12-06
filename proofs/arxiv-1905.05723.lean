import OMAStatements.S_arxiv_1905_05723

-- Proof (Doğa Özden and Claude) of Lemma 16 and Corollary 17 of arXiv:1905.05723 (Buch, Wang).
-- Encode λ ⊂ m × k by the m distinct numbers s_i = λ_i + (m - 1 - i) ∈ [0, n). The first Seidel
-- shift maps this multiset to {(s_i + 1) mod n}, so λ↑p has multiset {(s_i + p) mod n}, and
-- |λ↑p| = ∑ ((s_i + p) mod n) - m(m-1)/2. Summing over p, each s_i contributes 0 + ⋯ + (n-1).

namespace OMA.P1905_05723

open OMA.S_arxiv_1905_05723 Finset

def sv (m : ℕ) (lam : ℕ → ℕ) : List ℕ := (List.range m).map fun i => lam i + (m - 1 - i)

lemma shift_part {m k : ℕ} {lam : ℕ → ℕ} (h : IsPartitionIn m k lam) :
    IsPartitionIn m k (seidelShift m k lam) := by
  obtain ⟨ha, h0, hz⟩ := h
  unfold seidelShift
  split_ifs with hk
  · refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      have := ha hij
      simp only
      split_ifs <;> omega
    · simp only; split_ifs <;> omega
    · intro i hi; simp only; split_ifs <;> omega
  · refine ⟨?_, ?_, ?_⟩
    · intro i j hij; exact ha (by omega)
    · have := ha (show 0 ≤ 1 by omega); simp only [zero_add]; omega
    · intro i hi; exact hz _ (by omega)

lemma sv_shift {m k : ℕ} {lam : ℕ → ℕ} (h : IsPartitionIn m k lam) :
    ((sv m (seidelShift m k lam) : List ℕ) : Multiset ℕ) =
      (((sv m lam).map fun s => (s + 1) % (m + k) : List ℕ) : Multiset ℕ) := by
  obtain ⟨ha, h0, hz⟩ := h
  unfold seidelShift sv
  split_ifs with hk
  · congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    have := ha (Nat.zero_le i)
    simp only [Function.comp, if_pos hi]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have hk' : lam 0 = k := by omega
    rcases m with _ | m
    · simp
    · rw [Multiset.coe_eq_coe]
      conv_lhs => rw [List.range_succ]
      conv_rhs => rw [List.range_succ_eq_map]
      simp only [List.map_append, List.map_cons, List.map_map, List.map_nil]
      refine (List.perm_append_singleton _ _).trans (List.Perm.of_eq ?_)
      have e0 : (lam 0 + (m + 1 - 1 - 0) + 1) % (m + 1 + k) = 0 := by
        rw [hk', show k + (m + 1 - 1 - 0) + 1 = m + 1 + k by omega, Nat.mod_self]
      rw [hz (m + 1) le_rfl, e0]
      congr 1
      · omega
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      have := ha (Nat.zero_le (i + 1))
      simp only [Function.comp, Nat.succ_eq_add_one]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega

lemma sv_lt {m k : ℕ} {lam : ℕ → ℕ} (h : IsPartitionIn m k lam) :
    ∀ s ∈ sv m lam, s < m + k := by
  intro s hs
  simp only [sv, List.mem_map, List.mem_range] at hs
  obtain ⟨i, hi, rfl⟩ := hs
  have := h.1 (Nat.zero_le i)
  have := h.2.1
  omega

lemma sv_iter {m k : ℕ} {lam : ℕ → ℕ} (h : IsPartitionIn m k lam) (p : ℕ) :
    IsPartitionIn m k ((seidelShift m k)^[p] lam) ∧
      ((sv m ((seidelShift m k)^[p] lam) : List ℕ) : Multiset ℕ) =
        (((sv m lam).map fun s => (s + p) % (m + k) : List ℕ) : Multiset ℕ) := by
  induction p with
  | zero =>
    refine ⟨h, ?_⟩
    simp only [Function.iterate_zero, id, add_zero]
    congr 1
    conv_lhs => rw [← List.map_id (sv m lam)]
    apply List.map_congr_left
    intro s hs
    rw [Nat.mod_eq_of_lt (sv_lt h s hs)]
    rfl
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨shift_part ih.1, ?_⟩
    rw [sv_shift ih.1, ← Multiset.map_coe, ih.2, Multiset.map_coe, List.map_map]
    congr 2
    funext s
    simp only [Function.comp, Nat.mod_add_mod, add_assoc]

lemma sv_sum (m : ℕ) (g : ℕ → ℕ) (lam : ℕ → ℕ) :
    (((sv m lam).map g : List ℕ) : Multiset ℕ).sum = ∑ i ∈ range m, g (lam i + (m - 1 - i)) := by
  rw [Finset.sum_eq_multiset_sum]
  simp [sv, Finset.range, Multiset.range, List.map_map, Function.comp_def]

lemma rot_sum (n s : ℕ) (hs : s < n) : ∑ p ∈ range n, (s + p) % n = ∑ j ∈ range n, j := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range (fun p => (s + p) % (n + 1)), Finset.sum_range (fun j => j)]
  exact Fintype.sum_equiv (Equiv.addLeft (⟨s, hs⟩ : Fin (n + 1))) _ _ (fun p => by simp [Fin.val_add])

lemma key {m k : ℕ} {lam : ℕ → ℕ} (h : IsPartitionIn m k lam) :
    2 * ∑ p ∈ range (m + k), size m ((seidelShift m k)^[p] lam) = k * m * (m + k) := by
  set n := m + k with hn
  set C := ∑ i ∈ range m, (m - 1 - i) with hC
  set A := ∑ j ∈ range n, j with hA
  have hp : ∀ p, size m ((seidelShift m k)^[p] lam) + C =
      ∑ i ∈ range m, (lam i + (m - 1 - i) + p) % n := by
    intro p
    have e := congrArg Multiset.sum (sv_iter h p).2
    rw [sv_sum m (fun s => (s + p) % n) lam] at e
    rw [← e, ← List.map_id (sv m _), sv_sum m id, size, hC, ← Finset.sum_add_distrib]
    rfl
  have E : ∑ p ∈ range n, size m ((seidelShift m k)^[p] lam) + n * C = m * A := by
    have : ∑ p ∈ range n, (size m ((seidelShift m k)^[p] lam) + C) =
        ∑ p ∈ range n, ∑ i ∈ range m, (lam i + (m - 1 - i) + p) % n :=
      Finset.sum_congr rfl (fun p _ => hp p)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      Finset.sum_comm] at this
    rw [this]
    have : ∀ i ∈ range m, ∑ p ∈ range n, (lam i + (m - 1 - i) + p) % n = A := by
      intro i hi
      rw [Finset.mem_range] at hi
      have := h.1 (Nat.zero_le i)
      have := h.2.1
      exact rot_sum n _ (by omega)
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have H1 : A * 2 = n * (n - 1) := Finset.sum_range_id_mul_two n
  have H2 : C * 2 = m * (m - 1) := by
    rw [hC, Finset.sum_range_reflect (fun i => i) m]
    exact Finset.sum_range_id_mul_two m
  rcases m with _ | a
  · simp [size]
  · have hn1 : n - 1 = a + k := by omega
    rw [hn1] at H1
    have H2' : C * 2 = (a + 1) * a := by rw [H2]; simp
    zify at E H1 H2' ⊢
    push_cast [hn] at E H1 H2' ⊢
    linear_combination 2 * E + ((a : ℤ) + 1) * H1 - ((a : ℤ) + 1 + k) * H2'

end OMA.P1905_05723

open OMA.P1905_05723 OMA.S_arxiv_1905_05723 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_05723.main := by
  intro m k
  refine ⟨fun lam h => ?_, fun lam mu hl hm hlt => ?_⟩
  · have := key h
    have hq : ((2 * ∑ p ∈ range (m + k), size m ((seidelShift m k)^[p] lam) : ℕ) : ℚ) =
        ((k * m * (m + k) : ℕ) : ℚ) := by rw [this]
    push_cast at hq ⊢
    linarith
  · by_contra hne
    push Not at hne
    have hn : 0 < m + k := by
      rcases Nat.eq_zero_or_pos (m + k) with h0 | h0
      · have : m = 0 := by omega
        subst this
        simp [size] at hlt
      · exact h0
    have hlt' : ∑ p ∈ range (m + k), size m ((seidelShift m k)^[p] mu) <
        ∑ p ∈ range (m + k), size m ((seidelShift m k)^[p] lam) :=
      Finset.sum_lt_sum (fun p _ => hne p) ⟨0, Finset.mem_range.2 hn, by simpa using hlt⟩
    have e1 := key hl
    have e2 := key hm
    omega

