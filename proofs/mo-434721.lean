import OMAStatements.S_mo_434721

open OMA.S_mo_434721

lemma opus54_log_le (n r : ℕ) (h : n < 2 ^ (r + 1)) : Nat.log 2 n ≤ r := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp
  by_contra hc
  push_neg at hc
  have h1 := Nat.pow_log_le_self 2 (ne_of_gt hn)
  have h2 : 2 ^ (r + 1) ≤ 2 ^ (Nat.log 2 n) := Nat.pow_le_pow_right (by norm_num) hc
  omega

lemma opus54_le_log (n m : ℕ) (h : 2 ^ m ≤ n) : m ≤ Nat.log 2 n := by
  by_contra hc
  push_neg at hc
  have hn : n ≠ 0 := by
    intro h0; subst h0; have := Nat.one_le_two_pow (n := m); omega
  have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
  have h2 : 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hc
  omega

lemma opus54_chain_bound (n r : ℕ) (a : ℕ → ℕ) (h : IsAddChain n r a) :
    ∀ i, i ≤ r → a i ≤ 2 ^ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; rw [h.1]; simp
    · obtain ⟨j, k, hkj, hji, he⟩ := h.2.2.2 i hpos hi
      have hj := ih j hji (by omega)
      have hk := ih k (by omega) (by omega)
      have p1 : 2 ^ j ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have p2 : 2 ^ k ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have p3 : 2 ^ i = 2 * 2 ^ (i - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega

lemma opus54_part1 (n r : ℕ) (a : ℕ → ℕ) (h : IsAddChain n r a) : Nat.log 2 n ≤ r := by
  apply opus54_log_le
  have := opus54_chain_bound n r a h r le_rfl
  rw [h.2.1] at this
  have : 2 ^ r < 2 ^ (r + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

lemma opus54_nonempty (n : ℕ) (hn : 1 ≤ n) : {r | ∃ a, IsAddChain n r a}.Nonempty := by
  refine ⟨n - 1, fun i => i + 1, by simp, by simp; omega, fun i _ => by show i + 1 < i + 1 + 1; omega, ?_⟩
  intro i hi _
  exact ⟨i - 1, 0, by omega, by omega, by simp; omega⟩

lemma opus54_pow_chain (e : ℕ) : IsAddChain (2 ^ e) e (fun i => 2 ^ i) := by
  refine ⟨by simp, rfl, fun i _ => Nat.pow_lt_pow_right (by norm_num) (by omega), ?_⟩
  intro i hi _
  refine ⟨i - 1, i - 1, le_rfl, by omega, ?_⟩
  show 2 ^ i = 2 ^ (i - 1) + 2 ^ (i - 1)
  rw [← two_mul, ← pow_succ']; congr 1; omega

lemma opus54_two_chain (e f : ℕ) (hfe : f < e) :
    IsAddChain (2 ^ e + 2 ^ f) (e + 1) (fun i => if i ≤ e then 2 ^ i else 2 ^ e + 2 ^ f) := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro i hi
    by_cases h1 : i + 1 ≤ e
    · have : i ≤ e := by omega
      simp only [this, h1, if_true]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    · have : i = e := by omega
      subst this
      simp only [le_refl, if_true, h1, if_false]
      have := Nat.one_le_two_pow (n := f)
      omega
  · intro i hi1 hi2
    by_cases h1 : i ≤ e
    · refine ⟨i - 1, i - 1, le_rfl, by omega, ?_⟩
      have h2 : i - 1 ≤ e := by omega
      simp only [h1, h2, if_true]
      rw [← two_mul, ← pow_succ']; congr 1; omega
    · refine ⟨e, f, hfe.le, by omega, ?_⟩
      have h3 : f ≤ e := hfe.le
      simp only [h1, le_refl, h3, if_true, if_false]

theorem OMA.solution : type_of% @OMA.S_mo_434721.main := by
  have part2 : ∀ n, 1 ≤ n → (chainLength n = Nat.log 2 n ↔ ∃ e, n = 2 ^ e) := by
    intro n hn
    have hne := opus54_nonempty n hn
    obtain ⟨a, ha⟩ := Nat.sInf_mem hne
    constructor
    · intro hcl
      refine ⟨Nat.log 2 n, ?_⟩
      have hb := opus54_chain_bound n _ a ha _ le_rfl
      rw [ha.2.1] at hb
      have hcl' : sInf {r | ∃ a, IsAddChain n r a} = Nat.log 2 n := hcl
      rw [hcl'] at hb
      have := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
      omega
    · rintro ⟨e, rfl⟩
      apply le_antisymm
      · rw [Nat.log_pow (by norm_num)]
        exact Nat.sInf_le ⟨_, opus54_pow_chain e⟩
      · exact opus54_part1 _ _ a ha
  refine ⟨fun n r a h => opus54_part1 n r a h, part2, ?_⟩
  intro e f hfe
  have hlog : Nat.log 2 (2 ^ e + 2 ^ f) = e := by
    apply le_antisymm
    · apply opus54_log_le
      have : 2 ^ f < 2 ^ e := Nat.pow_lt_pow_right (by norm_num) hfe
      rw [pow_succ]; omega
    · exact opus54_le_log _ _ (Nat.le_add_right _ _)
  rw [hlog]
  have hN : 1 ≤ 2 ^ e + 2 ^ f := le_trans Nat.one_le_two_pow (Nat.le_add_right _ _)
  have hne := opus54_nonempty _ hN
  obtain ⟨a, ha⟩ := Nat.sInf_mem hne
  apply le_antisymm
  · exact Nat.sInf_le ⟨_, opus54_two_chain e f hfe⟩
  · have hge : e ≤ chainLength (2 ^ e + 2 ^ f) := by
      have := opus54_part1 _ _ a ha; rw [hlog] at this; exact this
    by_contra hc
    have heq : chainLength (2 ^ e + 2 ^ f) = Nat.log 2 (2 ^ e + 2 ^ f) := by rw [hlog]; omega
    obtain ⟨k, hk⟩ := (part2 _ hN).mp heq
    have h1 : 2 ^ e < 2 ^ k := by
      have := Nat.one_le_two_pow (n := f); rw [← hk]; omega
    have h2 : 2 ^ k < 2 ^ (e + 1) := by
      have : 2 ^ f < 2 ^ e := Nat.pow_lt_pow_right (by norm_num) hfe
      rw [pow_succ, ← hk]; omega
    have e1 : e < k := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h1
    have e2 : k < e + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2
    omega
