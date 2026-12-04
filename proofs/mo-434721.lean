import OMAStatements.S_mo_434721
import Mathlib

open OMA.S_mo_434721

private lemma bound {n r : ℕ} {a : ℕ → ℕ} (h : IsAddChain n r a) : n ≤ 2^r := by
  have H (i : ℕ) (hi : i ≤ r) : a i ≤ 2^i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      cases i with
      | zero => simp [h.1]
      | succ i =>
        obtain ⟨j,k,hkj,hj,hs⟩ := h.2.2.2 _ (by omega) hi
        have hj' : a j ≤ 2^i := (ih j hj (by omega)).trans (Nat.pow_le_pow_right (by decide) (by omega))
        have hk' : a k ≤ 2^i := (ih k (by omega) (by omega)).trans (Nat.pow_le_pow_right (by decide) (by omega))
        rw [hs, pow_succ]; omega
  simpa [h.2.1] using H r le_rfl

private lemma powers (e : ℕ) : IsAddChain (2^e) e (fun i => 2^i) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro i _; exact Nat.pow_lt_pow_right (by decide) (by omega)
  · intro i hi _; obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact ⟨j,j,le_rfl,by omega, by simp [pow_succ, Nat.mul_two]⟩

private lemma twochain (e f : ℕ) (hf : f < e) : ∃ a, IsAddChain (2^e+2^f) (e+1) a := by
  let a := fun i : ℕ => if i ≤ e then 2^i else 2^e+2^f
  refine ⟨a,by simp [a],by simp [a],?_,?_⟩
  · intro i hi; by_cases h : i < e
    · simpa [a,show i ≤ e by omega,show i+1 ≤ e by omega] using (powers e).2.2.1 i h
    · have : i = e := by omega
      subst i; simp [a]
  · intro i hi hir; by_cases h : i ≤ e
    · obtain ⟨j,k,hk,hj,hs⟩ := (powers e).2.2.2 i hi h
      exact ⟨j,k,hk,hj,by simpa [a,h,show j ≤ e by omega,show k ≤ e by omega] using hs⟩
    · exact ⟨e,f,hf.le,by omega,by simp [a,h,hf.le]⟩

private lemma existsC {n : ℕ} (hn : 1 ≤ n) : ∃ r a, IsAddChain n r a := by
  refine ⟨n-1, fun i => i+1, rfl, by dsimp; omega, by intros; dsimp; omega, ?_⟩
  intro i hi _; exact ⟨i-1,0,by omega,by omega,by dsimp; omega⟩

private lemma shortest {n : ℕ} (hn : 1 ≤ n) : ∃ a, IsAddChain n (chainLength n) a := Nat.sInf_mem (existsC hn)

theorem OMA.solution : type_of% @OMA.S_mo_434721.main := by
  have L : ∀ n r a, IsAddChain n r a → Nat.log 2 n ≤ r := by
    intro n r a h
    simpa using Nat.log_mono_right (b := 2) (bound h)
  refine ⟨L,?_,?_⟩
  · intro n hn; obtain ⟨a,ha⟩ := shortest hn
    constructor
    · intro he; refine ⟨Nat.log 2 n, le_antisymm (he ▸ bound ha) (Nat.pow_log_le_self 2 (by omega))⟩
    · rintro ⟨e,rfl⟩
      apply le_antisymm _ (L _ _ _ ha)
      simpa [chainLength] using (Nat.sInf_le (s := {r | ∃ a, IsAddChain (2^e) r a}) (show ∃ a, IsAddChain (2^e) e a from ⟨_,powers e⟩))
  · intro e f hf
    have H : 2^f < (2:ℕ)^e := Nat.pow_lt_pow_right (by decide) hf
    have P : 0 < (2:ℕ)^f := by positivity
    have T : 2^e+2^f < (2:ℕ)^(e+1) := by rw [pow_succ]; omega
    have G : Nat.log 2 (2^e+2^f) = e := Nat.log_eq_of_pow_le_of_lt_pow (by omega) T
    rw [G]; obtain ⟨a,ha⟩ := shortest (n := 2^e+2^f) (by omega)
    obtain ⟨b,hb⟩ := twochain e f hf
    apply le_antisymm (Nat.sInf_le (s := {r | ∃ a, IsAddChain (2^e+2^f) r a}) ⟨b,hb⟩)
    change e+1 ≤ chainLength (2^e+2^f)
    by_contra! hc
    have := (bound ha).trans (Nat.pow_le_pow_right (by decide) (show chainLength (2^e+2^f) ≤ e by omega)); omega
