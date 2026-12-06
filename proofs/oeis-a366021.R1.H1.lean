import OMAReductions.R_oeis_a366021_R1
import Mathlib

namespace A366021H1

open OMA.S_oeis_a366021

def memBool (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => (x == y) || memBool x ys

lemma memBool_iff (x : ℕ) (l : List ℕ) : memBool x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memBool]
  | cons y ys ih =>
    simp only [memBool, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]

def isAdmBool (l : List ℕ) (m : ℕ) : Bool :=
  decide (0 < m) && !(memBool m l) && decide (1 < Nat.gcd m (l.getLastD 0)) &&
    (if m < l.length + 1 then decide (1 < Nat.gcd m (l.getD (l.length - m) 0)) else true)

lemma isAdmBool_iff (l : List ℕ) (m : ℕ) :
    isAdmBool l m = true ↔
      0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getLastD 0) ∧
        (m < l.length + 1 → 1 < Nat.gcd m (l.getD (l.length - m) 0)) := by
  unfold isAdmBool
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  have hmem : memBool m l = false ↔ m ∉ l := by rw [← memBool_iff]; simp
  by_cases hlt : m < l.length + 1
  · simp [hlt, hmem, and_assoc]
  · simp [hlt, hmem, and_assoc]

def checkStep (l : List ℕ) (v : ℕ) : Bool :=
  isAdmBool l v && (List.range v).all (fun d => !(isAdmBool l d))

lemma next_eq_of_checkStep (l : List ℕ) (v : ℕ) (hne : l ≠ []) (hne1 : l ≠ [1])
    (h : checkStep l v = true) : next l = v := by
  simp only [checkStep, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  have hv_adm : 0 < v ∧ v ∉ l ∧ 1 < Nat.gcd v (l.getLastD 0) ∧
      (v < l.length + 1 → 1 < Nat.gcd v (l.getD (l.length - v) 0)) :=
    (isAdmBool_iff l v).mp h.1
  unfold next
  rw [if_neg hne, if_neg hne1]
  apply le_antisymm
  · exact Nat.sInf_le hv_adm
  · apply le_csInf ⟨v, hv_adm⟩
    intro d hd
    by_contra hlt
    have hd_lt : d < v := Nat.lt_of_not_ge hlt
    have hfalse := h.2 d hd_lt
    have htrue := (isAdmBool_iff l d).mpr hd
    rw [htrue] at hfalse
    exact Bool.false_ne_true hfalse.symm

def checkSteps (acc : List ℕ) : List ℕ → Bool
  | [] => true
  | v :: vs =>
    decide (2 ≤ acc.length) && checkStep acc v && checkSteps (acc ++ [v]) vs

lemma pre_append_of_checkSteps (k : ℕ) (acc rem : List ℕ)
    (hpre : pre k = acc) (h : checkSteps acc rem = true) :
    pre (k + rem.length) = acc ++ rem := by
  induction rem generalizing k acc with
  | nil => simp [hpre]
  | cons v vs ih =>
    simp only [checkSteps, Bool.and_eq_true, decide_eq_true_eq] at h
    have hne : acc ≠ [] := by intro h0; rw [h0] at h; simp at h
    have hne1 : acc ≠ [1] := by intro h0; rw [h0] at h; simp at h
    have hnext : next acc = v := next_eq_of_checkStep acc v hne hne1 h.1.2
    have hpre1 : pre (k + 1) = acc ++ [v] := by
      simp [pre, hpre, hnext]
    have hrec := ih (k + 1) (acc ++ [v]) hpre1 h.2
    rw [List.length_cons]
    rw [show k + (vs.length + 1) = k + 1 + vs.length by omega, hrec]
    simp

def tail51 : List ℕ := [
  4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28,
  26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57,
  60, 55, 65, 70, 49, 56, 58, 62, 64, 66, 63, 7
]

lemma pre2_eq : pre 2 = [1, 2] := by
  simp [pre, next]

private lemma okSteps : checkSteps [1, 2] tail51 = true := by decide +kernel

lemma pre53_eq : pre 53 = [1, 2] ++ tail51 := by
  have hlen : tail51.length = 51 := rfl
  simpa [hlen] using pre_append_of_checkSteps 2 [1, 2] tail51 pre2_eq okSteps

lemma mem_pre_of_mem_list (m : ℕ) (hm : m ∈ ([1, 2] ++ tail51)) :
    ∃ n : ℕ, a n = m := by
  have hm53 : m ∈ pre 53 := pre53_eq.symm ▸ hm
  have haux : ∀ k : ℕ, ∀ m ∈ pre k, ∃ n : ℕ, a n = m := by
    intro k
    induction k with
    | zero => simp [pre]
    | succ k ih =>
      intro x hx
      simp only [pre, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx' | rfl
      · exact ih x hx'
      · exact ⟨k, rfl⟩
  exact haux 53 m hm53

private lemma ok1_10 : (List.range 10).all (fun i => memBool (i + 1) ([1, 2] ++ tail51)) = true := by
  decide +kernel

end A366021H1

open A366021H1 in
theorem OMA.solution : OMA.R_oeis_a366021_R1.H1 := by
  intro m hm0 hm10
  have hmem : memBool m ([1, 2] ++ tail51) = true := by
    have hall := List.all_eq_true.mp ok1_10
    have hm_range : m - 1 ∈ List.range 10 := List.mem_range.mpr (by omega)
    have hm' := hall (m - 1) hm_range
    simpa [show m - 1 + 1 = m by omega] using hm'
  exact mem_pre_of_mem_list m ((memBool_iff m _).mp hmem)
