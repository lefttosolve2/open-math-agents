import OMAStatements.S_mo_434721
import Mathlib

open OMA.S_mo_434721 in
theorem OMA.mo434721_bound : ∀ n r a, IsAddChain n r a → ∀ i ≤ r, a i ≤ 2 ^ i := by
  intro n r a ⟨h0, _, _, hstep⟩ i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp [h0]
    · obtain ⟨j, k, hkj, hji, heq⟩ := hstep i hpos hi
      have h1 := ih j hji (by omega)
      have h2 := ih k (by omega) (by omega)
      have h3 : 2 ^ j ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : 2 ^ k ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h5 : 2 ^ i = 2 * 2 ^ (i - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega

open OMA.S_mo_434721 in
theorem OMA.mo434721_exists (n : ℕ) (hn : 1 ≤ n) : ∃ a, IsAddChain n (n - 1) a := by
  refine ⟨fun i => i + 1, rfl, by dsimp only; omega, fun i _ => by dsimp only; omega,
    fun i hi _ => ⟨i - 1, 0, by omega, by omega, by dsimp only; omega⟩⟩

open OMA.S_mo_434721 in
theorem OMA.mo434721_mem (n : ℕ) (hn : 1 ≤ n) : ∃ a, IsAddChain n (chainLength n) a :=
  Nat.sInf_mem (s := {r | ∃ a, IsAddChain n r a}) ⟨n - 1, OMA.mo434721_exists n hn⟩

open OMA.S_mo_434721 in
theorem OMA.mo434721_p1 : ∀ n r a, IsAddChain n r a → Nat.log 2 n ≤ r := by
  intro n r a h
  have hb := OMA.mo434721_bound n r a h r le_rfl
  rw [h.2.1] at hb
  calc Nat.log 2 n ≤ Nat.log 2 (2 ^ r) := Nat.log_mono_right hb
    _ = r := Nat.log_pow (by norm_num) r

open OMA.S_mo_434721 in
theorem OMA.mo434721_p2 (n : ℕ) (hn : 1 ≤ n) (h : chainLength n = Nat.log 2 n) :
    ∃ e, n = 2 ^ e := by
  obtain ⟨a, ha⟩ := OMA.mo434721_mem n hn
  have hb := OMA.mo434721_bound n _ a ha _ le_rfl
  rw [ha.2.1, h] at hb
  have := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  exact ⟨Nat.log 2 n, by omega⟩

open OMA.S_mo_434721 in
theorem OMA.solution : type_of% @OMA.S_mo_434721.main := by
  refine ⟨OMA.mo434721_p1, ?_, ?_⟩
  · intro n hn
    refine ⟨OMA.mo434721_p2 n hn, ?_⟩
    rintro ⟨e, rfl⟩
    rw [Nat.log_pow (by norm_num)]
    apply le_antisymm
    · apply Nat.sInf_le
      refine ⟨fun i => 2 ^ i, by simp, rfl, fun i _ => Nat.pow_lt_pow_right (by norm_num) (by omega),
        fun i hi _ => ⟨i - 1, i - 1, le_rfl, by omega, ?_⟩⟩
      show 2 ^ i = 2 ^ (i - 1) + 2 ^ (i - 1)
      rw [← two_mul, ← pow_succ']; congr 1; omega
    · obtain ⟨a, ha⟩ := OMA.mo434721_mem (2 ^ e) (Nat.one_le_two_pow)
      have := OMA.mo434721_p1 _ _ a ha
      rwa [Nat.log_pow (by norm_num)] at this
  · intro e f hfe
    have hlt : 2 ^ f < 2 ^ e := Nat.pow_lt_pow_right (by norm_num) hfe
    have hlog : Nat.log 2 (2 ^ e + 2 ^ f) = e := by
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · exact Nat.le_add_right _ _
      · rw [pow_succ]; omega
    rw [hlog]
    apply le_antisymm
    · apply Nat.sInf_le
      refine ⟨fun i => if i ≤ e then 2 ^ i else 2 ^ e + 2 ^ f, by simp, by simp, ?_, ?_⟩
      · intro i hi
        by_cases h : i + 1 ≤ e
        · simp only [h, show i ≤ e by omega, if_true]
          exact Nat.pow_lt_pow_right (by norm_num) (by omega)
        · have : i = e := by omega
          subst this
          simp only [le_refl, if_true, show ¬ i + 1 ≤ i by omega, if_false]
          have := Nat.one_le_two_pow (n := f)
          omega
      · intro i hi1 hi2
        by_cases h : i ≤ e
        · refine ⟨i - 1, i - 1, le_rfl, by omega, ?_⟩
          simp only [h, show i - 1 ≤ e by omega, if_true]
          rw [← two_mul, ← pow_succ']; congr 1; omega
        · have : i = e + 1 := by omega
          subst this
          refine ⟨e, f, hfe.le, by omega, ?_⟩
          simp only [h, le_refl, hfe.le, if_true, if_false]
    · obtain ⟨a, ha⟩ := OMA.mo434721_mem (2 ^ e + 2 ^ f) (le_add_right Nat.one_le_two_pow)
      have h1 := OMA.mo434721_p1 _ _ a ha
      rw [hlog] at h1
      rcases Nat.lt_or_ge e (chainLength (2 ^ e + 2 ^ f)) with h | h
      · omega
      · exfalso
        have heq : chainLength (2 ^ e + 2 ^ f) = Nat.log 2 (2 ^ e + 2 ^ f) := by rw [hlog]; omega
        obtain ⟨g, hg⟩ := OMA.mo434721_p2 _ (le_add_right Nat.one_le_two_pow) heq
        have hg1 : 2 ^ e < 2 ^ g := by have := Nat.one_le_two_pow (n := f); omega
        have hg2 : 2 ^ g < 2 ^ (e + 1) := by rw [pow_succ]; omega
        rw [Nat.pow_lt_pow_iff_right (by norm_num)] at hg1 hg2
        omega
