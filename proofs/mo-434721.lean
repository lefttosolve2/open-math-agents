import OMAStatements.S_mo_434721
import Mathlib

open OMA.S_mo_434721

private theorem bound {n r : ℕ} {a : ℕ → ℕ} (h : IsAddChain n r a) :
    ∀ i, i ≤ r → a i ≤ 2 ^ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp [h.1]
    obtain ⟨j, k, hkj, hji, he⟩ := h.2.2.2 i hpos hi
    have h1 := ih j hji (by omega)
    have h2 := ih k (by omega) (by omega)
    have h3 : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hkj
    have h4 : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at h4
    omega

private theorem partA (n r : ℕ) (a : ℕ → ℕ) (h : IsAddChain n r a) : Nat.log 2 n ≤ r := by
  have hn : n ≤ 2 ^ r := h.2.1 ▸ bound h r le_rfl
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  have : Nat.log 2 n < r + 1 :=
    Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt hn (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  omega

private theorem powChain (e : ℕ) : IsAddChain (2 ^ e) e (fun i => 2 ^ i) := by
  refine ⟨by simp, rfl, fun i _ => Nat.pow_lt_pow_right (by norm_num) (by omega), ?_⟩
  intro i hi _
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  exact ⟨m, m, le_rfl, by omega, by show (2 : ℕ) ^ (m + 1) = 2 ^ m + 2 ^ m; ring⟩

private theorem mixChain (d b : ℕ) :
    IsAddChain ((2 ^ d + 1) * 2 ^ b) (d + 1 + b)
      (fun i => if i ≤ d then 2 ^ i else (2 ^ d + 1) * 2 ^ (i - d - 1)) := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [show ¬ d + 1 + b ≤ d by omega, if_false]
    congr 2
    omega
  · intro i hi
    by_cases h1 : i + 1 ≤ d
    · simp only [h1, show i ≤ d by omega, if_true]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    · by_cases h2 : i = d
      · subst h2
        simp
      · simp only [show ¬ i ≤ d by omega, h1, if_false]
        rw [show i + 1 - d - 1 = (i - d - 1) + 1 by omega, pow_succ]
        have : 0 < (2 ^ d + 1) * 2 ^ (i - d - 1) := by positivity
        nlinarith
  · intro i hi _
    by_cases h1 : i ≤ d
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      refine ⟨m, m, le_rfl, by omega, ?_⟩
      simp only [h1, show m ≤ d by omega, if_true]
      rw [pow_succ]; ring
    · by_cases h2 : i = d + 1
      · subst h2
        refine ⟨d, 0, by omega, by omega, ?_⟩
        simp
      · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
        refine ⟨m, m, le_rfl, by omega, ?_⟩
        simp only [h1, show ¬ m ≤ d by omega, if_false]
        rw [show m + 1 - d - 1 = (m - d - 1) + 1 by omega, pow_succ]
        ring

private theorem partB (n : ℕ) (hn : 1 ≤ n) : chainLength n = Nat.log 2 n ↔ ∃ e, n = 2 ^ e := by
  constructor
  · intro h
    by_cases hne : {r | ∃ a, IsAddChain n r a}.Nonempty
    · obtain ⟨a, ha⟩ := Nat.sInf_mem hne
      have h1 := bound ha _ le_rfl
      rw [ha.2.1] at h1
      change n ≤ 2 ^ chainLength n at h1
      rw [h] at h1
      exact ⟨_, le_antisymm h1 (Nat.pow_log_le_self 2 (by omega))⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have h0 : chainLength n = 0 := by
        unfold chainLength
        rw [hne, Nat.sInf_empty]
      rw [h0, eq_comm, Nat.log_eq_zero_iff] at h
      exact ⟨0, by omega⟩
  · rintro ⟨e, rfl⟩
    rw [Nat.log_pow (by norm_num)]
    have hmem : e ∈ {r | ∃ a, IsAddChain (2 ^ e) r a} := ⟨_, powChain e⟩
    apply le_antisymm (Nat.sInf_le hmem)
    obtain ⟨a, ha⟩ := Nat.sInf_mem ⟨e, hmem⟩
    have := partA _ _ _ ha
    rwa [Nat.log_pow (by norm_num)] at this

theorem OMA.solution : type_of% @OMA.S_mo_434721.main := by
  refine ⟨partA, partB, ?_⟩
  intro e f hfe
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 + f := ⟨e - f - 1, by omega⟩
  have hN : 2 ^ (d + 1 + f) + 2 ^ f = (2 ^ (d + 1) + 1) * 2 ^ f := by ring
  have hlt : 2 ^ f < 2 ^ (d + 1 + f) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hlog : Nat.log 2 (2 ^ (d + 1 + f) + 2 ^ f) = d + 1 + f := by
    exact Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _) (by rw [pow_succ]; omega)
  rw [hlog]
  have hmem : d + 1 + 1 + f ∈ {r | ∃ a, IsAddChain (2 ^ (d + 1 + f) + 2 ^ f) r a} :=
    ⟨_, hN ▸ mixChain (d + 1) f⟩
  have hle : chainLength (2 ^ (d + 1 + f) + 2 ^ f) ≤ d + 1 + f + 1 := by
    have := Nat.sInf_le hmem
    unfold chainLength
    omega
  have hge : d + 1 + f ≤ chainLength (2 ^ (d + 1 + f) + 2 ^ f) := by
    obtain ⟨a, ha⟩ := Nat.sInf_mem ⟨_, hmem⟩
    have := partA _ _ _ ha
    rw [hlog] at this
    exact this
  have hne : chainLength (2 ^ (d + 1 + f) + 2 ^ f) ≠ d + 1 + f := by
    intro h
    obtain ⟨c, hc⟩ := (partB _ (le_trans Nat.one_le_two_pow (Nat.le_add_right _ _))).1
      (h.trans hlog.symm)
    have h1 : 2 ^ (d + 1 + f) < 2 ^ c := by rw [← hc]; have := Nat.one_le_two_pow (n := f); omega
    have h2 : 2 ^ c < 2 ^ (d + 1 + f + 1) := by rw [← hc, pow_succ]; omega
    rw [Nat.pow_lt_pow_iff_right (by norm_num)] at h1 h2
    omega
  omega
