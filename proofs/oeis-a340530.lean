import OMAStatements.S_oeis_a340530
import Mathlib

open OMA.S_oeis_a340530

/-- Partitions of `N` with at least `i` parts equal to `j` correspond to partitions of `N - i j`. -/
def OMA.a340530_equiv (N i j : ℕ) (hj : 0 < j) (h : i * j ≤ N) :
    {q : Nat.Partition N // i ≤ q.parts.count j} ≃ Nat.Partition (N - i * j) where
  toFun q := ⟨q.1.parts - Multiset.replicate i j,
    fun {x} hx => q.1.parts_pos (Multiset.mem_of_le tsub_le_self hx), by
      have hle : Multiset.replicate i j ≤ q.1.parts := Multiset.le_count_iff_replicate_le.mp q.2
      have h1 := congrArg Multiset.sum (tsub_add_cancel_of_le hle)
      rw [Multiset.sum_add, Multiset.sum_replicate, q.1.parts_sum, smul_eq_mul] at h1
      omega⟩
  invFun r := ⟨⟨r.parts + Multiset.replicate i j, fun {x} hx => by
      rcases Multiset.mem_add.mp hx with h1 | h1
      · exact r.parts_pos h1
      · rw [Multiset.eq_of_mem_replicate h1]
        exact hj, by
      rw [Multiset.sum_add, Multiset.sum_replicate, r.parts_sum, smul_eq_mul]
      omega⟩, by
      show i ≤ Multiset.count j (r.parts + Multiset.replicate i j)
      rw [Multiset.count_add, Multiset.count_replicate_self]
      omega⟩
  left_inv q := by
    apply Subtype.ext
    apply Nat.Partition.ext
    show q.1.parts - Multiset.replicate i j + Multiset.replicate i j = q.1.parts
    exact tsub_add_cancel_of_le (Multiset.le_count_iff_replicate_le.mp q.2)
  right_inv r := by
    apply Nat.Partition.ext
    show r.parts + Multiset.replicate i j - Multiset.replicate i j = r.parts
    exact add_tsub_cancel_right _ _

theorem OMA.a340530_le (N j : ℕ) (q : Nat.Partition N) : q.parts.count j * j ≤ N := by
  have hle : Multiset.replicate (q.parts.count j) j ≤ q.parts :=
    Multiset.le_count_iff_replicate_le.mp le_rfl
  have h1 := congrArg Multiset.sum (tsub_add_cancel_of_le hle)
  rw [Multiset.sum_add, Multiset.sum_replicate, q.parts_sum, smul_eq_mul] at h1
  omega

/-- The total number of parts equal to `j` among all partitions of `N`. -/
theorem OMA.a340530_cnt (N j : ℕ) (hj : 0 < j) :
    ∑ q : Nat.Partition N, q.parts.count j =
      ∑ i ∈ Finset.Icc 1 N, if i * j ≤ N then p (N - i * j) else 0 := by
  have h1 : ∀ q : Nat.Partition N, q.parts.count j =
      ∑ i ∈ Finset.Icc 1 N, if i ≤ q.parts.count j then 1 else 0 := by
    intro q
    have hc : q.parts.count j ≤ N := by
      have := OMA.a340530_le N j q
      nlinarith
    rw [← Finset.card_filter]
    have e : (Finset.Icc 1 N).filter (fun i => i ≤ q.parts.count j) = Finset.Icc 1 (q.parts.count j) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [e]
    simp
  rw [Finset.sum_congr rfl (fun q _ => h1 q), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.card_filter]
  split_ifs with h
  · rw [← Fintype.card_subtype]
    exact Fintype.card_congr (OMA.a340530_equiv N i j hj h)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q _ hq
    have := OMA.a340530_le N j q
    have := Nat.mul_le_mul_right j hq
    omega

/-- All parts of all partitions of `N`, as a multiset. -/
theorem OMA.a340530_core (N : ℕ) :
    ∑ q : Nat.Partition N, q.parts = ∑ k ∈ Finset.range N, p k • (N - k).divisors.val := by
  ext j
  rw [Multiset.count_sum', Multiset.count_sum']
  have e : ∀ k ∈ Finset.range N, Multiset.count j (p k • (N - k).divisors.val) =
      if j ∣ N - k then p k else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Multiset.count_nsmul, Multiset.count_eq_of_nodup (N - k).divisors.nodup]
    by_cases h : j ∣ N - k
    · rw [if_pos h, if_pos (by
        rw [Finset.mem_val, Nat.mem_divisors]
        exact ⟨h, by omega⟩)]
      simp
    · rw [if_neg h, if_neg (by
        rw [Finset.mem_val, Nat.mem_divisors]
        exact fun h' => h h'.1)]
      simp
  rw [Finset.sum_congr rfl e]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [if_neg]
      intro h
      have := Nat.eq_zero_of_zero_dvd h
      omega
    · intro q _
      exact Multiset.count_eq_zero.mpr (fun h => by
        have := q.parts_pos h
        omega)
  · rw [OMA.a340530_cnt N j hj, ← Finset.sum_filter, ← Finset.sum_filter]
    apply Finset.sum_nbij' (fun i => N - i * j) (fun k => (N - k) / j)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hi ⊢
      have h1 : 1 * j ≤ i * j := Nat.mul_le_mul_right j hi.1.1
      refine ⟨by omega, ?_⟩
      rw [show N - (N - i * j) = i * j from by omega]
      exact Dvd.intro_left i rfl
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hk ⊢
      obtain ⟨c, hc⟩ := hk.2
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · subst h0
          omega
        · exact h0
      have e1 : (N - k) / j = c := by
        rw [hc]
        exact Nat.mul_div_cancel_left c hj
      rw [e1]
      have h2 : c * 1 ≤ c * j := Nat.mul_le_mul_left c hj
      have h3 : c * j = N - k := by
        rw [hc]
        ring
      exact ⟨⟨hc1, by omega⟩, by omega⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Icc] at hi
      show (N - (N - i * j)) / j = i
      rw [show N - (N - i * j) = i * j from by omega]
      exact Nat.mul_div_cancel i hj
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      show N - (N - k) / j * j = k
      rw [Nat.div_mul_cancel hk.2]
      omega
    · intro i hi
      rfl

/-- The right-hand side as a function of `n`. -/
theorem OMA.a340530_all (n : ℕ) :
    allParts n = ∑ k ∈ Finset.range n, p k • divisorsUpTo (n - k) := by
  induction n with
  | zero => simp [allParts]
  | succ n ih =>
    have h1 : allParts (n + 1) = allParts n + ∑ q : Nat.Partition (n + 1), q.parts := by
      unfold allParts
      rw [Finset.sum_Icc_succ_top (by omega)]
    have h2 : ∀ k ∈ Finset.range n, p k • divisorsUpTo (n + 1 - k) =
        p k • divisorsUpTo (n - k) + p k • (n + 1 - k).divisors.val := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [← nsmul_add]
      congr 1
      unfold divisorsUpTo
      rw [show n + 1 - k = (n - k) + 1 from by omega, Finset.sum_Icc_succ_top (by omega)]
    have h3 : divisorsUpTo (n + 1 - n) = (n + 1 - n).divisors.val := by
      rw [show n + 1 - n = 1 from by omega]
      unfold divisorsUpTo
      simp
    rw [h1, ih, OMA.a340530_core (n + 1), Finset.sum_range_succ (fun k => p k • divisorsUpTo (n + 1 - k)),
      Finset.sum_congr rfl h2, Finset.sum_add_distrib, h3,
      Finset.sum_range_succ (fun k => p k • (n + 1 - k).divisors.val)]
    abel

theorem OMA.a340530_list {M : Type} [AddCommMonoid M] (c v : ℕ → ℕ) (f : ℕ → M) (m : ℕ) :
    (((List.range m).flatMap (fun k => List.replicate (c k) (v k))).map f).sum =
      ∑ k ∈ Finset.range m, c k • f (v k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    simp

theorem OMA.a340530_card (r : ℕ) : Multiset.card (divisorsUpTo r) = A006218 r := by
  unfold divisorsUpTo A006218
  rw [Multiset.card_sum]
  rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a340530.main := by
  intro n _
  have hB : ((rowA176206 n).map divisorsUpTo).sum = allParts n := by
    rw [OMA.a340530_all]
    exact OMA.a340530_list p (fun k => n - k) divisorsUpTo n
  refine ⟨?_, hB⟩
  have hA : (row n).sum = ∑ k ∈ Finset.range n, p k • A006218 (n - k) :=
    OMA.a340530_list p (fun k => n - k) A006218 n
  have hC : A284870 n = Multiset.card (allParts n) := by
    unfold A284870 allParts
    rw [Multiset.card_sum]
    apply Finset.sum_congr rfl
    intro N _
    rw [Multiset.card_sum]
  rw [hA, hC, OMA.a340530_all, Multiset.card_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Multiset.card_nsmul, OMA.a340530_card, smul_eq_mul]
