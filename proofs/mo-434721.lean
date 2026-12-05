import OMAStatements.S_mo_434721
import Mathlib

-- Credit: @Oceanswave

/-!
# Addition-Chain Lower Bound and Small-Step `s(n) ∈ {0, 1}` Classification

Proves the three parts of `OMA.S_mo_434721.main`:
1. Every addition chain of length `r` for `n` satisfies `a i ≤ 2 ^ i`, hence `Nat.log 2 n ≤ r`.
2. `chainLength n = Nat.log 2 n` iff `n` is a power of `2` (pure-doubling chain witness
   and tight `2 ^ (Nat.log 2 n) ≤ n ≤ 2 ^ r` squeeze).
3. For `f < e`, `chainLength (2 ^ e + 2 ^ f) = Nat.log 2 (2 ^ e + 2 ^ f) + 1`, using the
   explicit chain `[1, 2, ..., 2 ^ e, 2 ^ e + 2 ^ f]` and non-power-of-two strict lower bound.
-/

namespace OMA.Whitepaper_Mo434721

open OMA.S_mo_434721

private lemma addChain_le_two_pow {n r : ℕ} {a : ℕ → ℕ} (ha : IsAddChain n r a) :
    ∀ i ≤ r, a i ≤ 2 ^ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hir
    cases i with
    | zero =>
      rw [ha.1, pow_zero]
    | succ m =>
      obtain ⟨j, k, hkj, hjm, heq⟩ := ha.2.2.2 (m + 1) (Nat.succ_pos m) hir
      have hj_le : a j ≤ 2 ^ j := ih j (Nat.lt_succ_of_le (Nat.le_of_lt_succ hjm)) (by omega)
      have hk_le : a k ≤ 2 ^ k := ih k (by omega) (by omega)
      have h2j : 2 ^ j ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2k : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [heq, pow_succ]
      omega

private lemma part1 : ∀ n r a, IsAddChain n r a → Nat.log 2 n ≤ r := by
  intro n r a ha
  by_cases hn0 : n = 0
  · rw [hn0, Nat.log_zero_right]; exact Nat.zero_le r
  · have hle : n ≤ 2 ^ r := ha.2.1 ▸ addChain_le_two_pow ha r le_rfl
    have hpow : 2 ^ Nat.log 2 n ≤ 2 ^ r := (Nat.pow_log_le_self 2 hn0).trans hle
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow

private lemma exists_addChain_pow2 (e : ℕ) : IsAddChain (2 ^ e) e (fun i => 2 ^ i) := by
  refine ⟨by simp, rfl, ?_, ?_⟩
  · intro i _
    exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self i)
  · intro i hi _
    refine ⟨i - 1, i - 1, le_rfl, by omega, ?_⟩
    dsimp only
    have h1 : i = (i - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ]
    ring

private lemma exists_addChain_pos (n : ℕ) (hn : 1 ≤ n) : ∃ r a, IsAddChain n r a := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst h1
      exact ⟨0, fun _ => 1, rfl, rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim, fun _ h1 h0 => by omega⟩
    · by_cases hev : n % 2 = 0
      · have hm_pos : 1 ≤ n / 2 := by omega
        have hm_lt : n / 2 < n := by omega
        obtain ⟨r, a, ha⟩ := ih (n / 2) hm_lt hm_pos
        let a' : ℕ → ℕ := fun i => if i ≤ r then a i else n
        refine ⟨r + 1, a', ?_, ?_, ?_, ?_⟩
        · simp [a', ha.1]
        · simp [a']
        · intro i hi
          by_cases hir : i < r
          · have h1' : i ≤ r := le_of_lt hir
            have h2' : i + 1 ≤ r := hir
            simp only [a', if_pos h1', if_pos h2']
            exact ha.2.2.1 i hir
          · have hir_eq : i = r := by omega
            subst i
            simp only [a', if_pos le_rfl, if_neg (by omega : ¬ r + 1 ≤ r), ha.2.1]
            omega
        · intro i hi1 hir
          by_cases hir' : i ≤ r
          · obtain ⟨j, k, hkj, hji, heq⟩ := ha.2.2.2 i hi1 hir'
            refine ⟨j, k, hkj, hji, ?_⟩
            simp only [a', if_pos hir', if_pos (by omega : j ≤ r), if_pos (by omega : k ≤ r)]
            exact heq
          · have hieq : i = r + 1 := by omega
            subst i
            refine ⟨r, r, le_rfl, Nat.lt_succ_self r, ?_⟩
            simp only [a', if_neg (by omega : ¬ r + 1 ≤ r), if_pos le_rfl, ha.2.1]
            omega
      · have hm_pos : 1 ≤ n - 1 := by omega
        have hm_lt : n - 1 < n := by omega
        obtain ⟨r, a, ha⟩ := ih (n - 1) hm_lt hm_pos
        let a' : ℕ → ℕ := fun i => if i ≤ r then a i else n
        refine ⟨r + 1, a', ?_, ?_, ?_, ?_⟩
        · simp [a', ha.1]
        · simp [a']
        · intro i hi
          by_cases hir : i < r
          · have h1' : i ≤ r := le_of_lt hir
            have h2' : i + 1 ≤ r := hir
            simp only [a', if_pos h1', if_pos h2']
            exact ha.2.2.1 i hir
          · have hir_eq : i = r := by omega
            subst i
            simp only [a', if_pos le_rfl, if_neg (by omega : ¬ r + 1 ≤ r), ha.2.1]
            omega
        · intro i hi1 hir
          by_cases hir' : i ≤ r
          · obtain ⟨j, k, hkj, hji, heq⟩ := ha.2.2.2 i hi1 hir'
            refine ⟨j, k, hkj, hji, ?_⟩
            simp only [a', if_pos hir', if_pos (by omega : j ≤ r), if_pos (by omega : k ≤ r)]
            exact heq
          · have hieq : i = r + 1 := by omega
            subst i
            refine ⟨r, 0, Nat.zero_le r, Nat.lt_succ_self r, ?_⟩
            simp only [a', if_neg (by omega : ¬ r + 1 ≤ r), if_pos le_rfl,
              if_pos (Nat.zero_le r), ha.2.1, ha.1]
            omega

private lemma log_le_chainLength {n : ℕ} (hn : 1 ≤ n) : Nat.log 2 n ≤ chainLength n := by
  obtain ⟨r, a, ha⟩ := exists_addChain_pos n hn
  have hmem : chainLength n ∈ {r | ∃ a, IsAddChain n r a} := Nat.sInf_mem ⟨r, a, ha⟩
  obtain ⟨a', ha'⟩ := hmem
  exact part1 n (chainLength n) a' ha'

private lemma chainLength_le_of_chain {n r : ℕ} {a : ℕ → ℕ} (ha : IsAddChain n r a) :
    chainLength n ≤ r :=
  Nat.sInf_le ⟨a, ha⟩

private lemma part2 : ∀ n, 1 ≤ n → (chainLength n = Nat.log 2 n ↔ ∃ e, n = 2 ^ e) := by
  intro n hn
  constructor
  · intro heq
    obtain ⟨r0, a0, ha0⟩ := exists_addChain_pos n hn
    obtain ⟨a, ha⟩ := Nat.sInf_mem (s := {r | ∃ a, IsAddChain n r a}) ⟨r0, a0, ha0⟩
    change IsAddChain n (chainLength n) a at ha
    rw [heq] at ha
    have hupper : n ≤ 2 ^ Nat.log 2 n := by
      have h := addChain_le_two_pow ha (Nat.log 2 n) le_rfl
      rwa [ha.2.1] at h
    have hlower : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    exact ⟨Nat.log 2 n, le_antisymm hupper hlower⟩
  · rintro ⟨e, rfl⟩
    have hle : chainLength (2 ^ e) ≤ e := chainLength_le_of_chain (exists_addChain_pow2 e)
    have hge : e ≤ chainLength (2 ^ e) := by
      have := log_le_chainLength (Nat.one_le_pow e 2 (by norm_num))
      rwa [Nat.log_pow (by norm_num)] at this
    rw [Nat.log_pow (by norm_num)]
    exact le_antisymm hle hge

private lemma part3 : ∀ e f, f < e →
    chainLength (2 ^ e + 2 ^ f) = Nat.log 2 (2 ^ e + 2 ^ f) + 1 := by
  intro e f hfe
  have hpow_lt : 2 ^ f < 2 ^ e := Nat.pow_lt_pow_right (by norm_num) hfe
  have hgt : 2 ^ e < 2 ^ e + 2 ^ f := by
    have : 0 < 2 ^ f := Nat.pow_pos (by norm_num)
    omega
  have hlt : 2 ^ e + 2 ^ f < 2 ^ (e + 1) := by
    rw [pow_succ]
    omega
  have hlog : Nat.log 2 (2 ^ e + 2 ^ f) = e :=
    (Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)).mpr ⟨le_of_lt hgt, hlt⟩
  rw [hlog]
  have hnotpow : ¬ ∃ k, 2 ^ e + 2 ^ f = 2 ^ k := by
    rintro ⟨k, hk⟩
    have hke : e < k := by
      by_contra hle
      push Not at hle
      have : 2 ^ k ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) hle
      omega
    have hk_ge : 2 ^ (e + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hke
    omega
  have hne : chainLength (2 ^ e + 2 ^ f) ≠ e := by
    intro hEq
    exact hnotpow ((part2 (2 ^ e + 2 ^ f) (by omega)).mp (by rw [hlog]; exact hEq))
  have hge : e ≤ chainLength (2 ^ e + 2 ^ f) := by
    have := log_le_chainLength (n := 2 ^ e + 2 ^ f) (by omega)
    rwa [hlog] at this
  have hle : chainLength (2 ^ e + 2 ^ f) ≤ e + 1 := by
    let a : ℕ → ℕ := fun i => if i ≤ e then 2 ^ i else 2 ^ e + 2 ^ f
    refine chainLength_le_of_chain (a := a) ⟨?_, ?_, ?_, ?_⟩
    · simp [a]
    · simp [a]
    · intro i hi
      by_cases hie : i < e
      · have h1' : i ≤ e := le_of_lt hie
        have h2' : i + 1 ≤ e := hie
        simp only [a, if_pos h1', if_pos h2']
        exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self i)
      · have hie_eq : i = e := by omega
        subst i
        simp only [a, if_pos le_rfl, if_neg (by omega : ¬ e + 1 ≤ e)]
        exact hgt
    · intro i hi1 hie
      by_cases hie' : i ≤ e
      · refine ⟨i - 1, i - 1, le_rfl, by omega, ?_⟩
        simp only [a, if_pos hie', if_pos (by omega : i - 1 ≤ e)]
        have h1 : i = (i - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ]
        ring
      · have hie_eq : i = e + 1 := by omega
        subst i
        refine ⟨e, f, le_of_lt hfe, Nat.lt_succ_self e, ?_⟩
        simp only [a, if_neg (by omega : ¬ e + 1 ≤ e), if_pos le_rfl, if_pos (le_of_lt hfe)]
  omega

private lemma main_proof : type_of% @OMA.S_mo_434721.main :=
  ⟨part1, part2, part3⟩

end OMA.Whitepaper_Mo434721

theorem OMA.solution : type_of% @OMA.S_mo_434721.main :=
  OMA.Whitepaper_Mo434721.main_proof
