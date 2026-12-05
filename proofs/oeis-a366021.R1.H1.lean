import OMAReductions.R_oeis_a366021_R1
import Mathlib

-- Step oeis-a366021.R1.H1: the first 53 terms are computed by a bounded search, each least choice certified against sInf, and every m <= 10 occurs among them (checked by the kernel).

namespace OMAHelp_gr
def srch (p : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, s => s
  | f + 1, s => if p s then s else srch p f (s + 1)
lemma srch_spec (p : ℕ → Bool) : ∀ f s, ∀ j, s ≤ j → j < srch p f s → p j = false := by
  intro f
  induction f with
  | zero => intro s j h1 h2; simp [srch] at h2; omega
  | succ f ih =>
    intro s j h1 h2
    simp only [srch] at h2
    by_cases hs : p s = true
    · rw [if_pos hs] at h2; omega
    · rw [if_neg hs] at h2
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · subst h; simpa using hs
      · exact ih (s + 1) j h h2
lemma sInf_of_srch {P : ℕ → Prop} [DecidablePred P] (f : ℕ) (h : decide (P (srch (fun k => decide (P k)) f 0)) = true) :
    sInf {k | P k} = srch (fun k => decide (P k)) f 0 := by
  have hv : P (srch (fun k => decide (P k)) f 0) := of_decide_eq_true h
  apply le_antisymm (Nat.sInf_le hv)
  apply le_csInf ⟨_, hv⟩
  intro j hj
  by_contra hlt0
  have hlt := Nat.lt_of_not_le hlt0
  have := srch_spec (fun k => decide (P k)) f 0 j (Nat.zero_le _) hlt
  simp only [decide_eq_false_iff_not] at this
  exact this hj
end OMAHelp_gr
namespace OMAHelp_gr
open OMA.S_oeis_a366021
def PP (l : List ℕ) (m : ℕ) : Prop := 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getLastD 0) ∧
      (m < l.length + 1 → 1 < Nat.gcd m (l.getD (l.length - m) 0))
instance (l : List ℕ) : DecidablePred (PP l) := fun m => by unfold PP; infer_instance
def nextC (l : List ℕ) : ℕ := if l = [] then 1 else if l = [1] then 2 else srch (fun k => decide (PP l k)) 200 0
def okC (l : List ℕ) : Bool := l = [] || l = [1] || decide (PP l (srch (fun k => decide (PP l k)) 200 0))
lemma next_eq (l : List ℕ) (h : okC l = true) : next l = nextC l := by
  unfold next nextC
  by_cases h1 : l = []
  · simp [h1]
  by_cases h2 : l = [1]
  · simp [h2]
  rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
  simp only [okC, h1, h2, decide_false, Bool.false_or] at h
  exact sInf_of_srch (P := PP l) 200 h
def preC : ℕ → List ℕ
  | 0 => []
  | n + 1 => preC n ++ [nextC (preC n)]
def chk (l : List ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => okC l && chk (l ++ [nextC l]) k
lemma chk_spec : ∀ k n, chk (preC n) k = true → ∀ i, n ≤ i → i < n + k → okC (preC i) = true := by
  intro k
  induction k with
  | zero => intro n _ i h1 h2; omega
  | succ k ih =>
    intro n h i h1 h2
    simp only [chk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e; exact h.1
    · exact ih (n + 1) h.2 i e (by omega)
lemma pre_eq (N : ℕ) (h : chk [] N = true) : ∀ n ≤ N, pre n = preC n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    simp only [pre, preC]
    rw [ih (by omega), next_eq _ (chk_spec N 0 h n (Nat.zero_le _) (by omega))]
lemma mem_pre : ∀ N m, m ∈ pre N → ∃ n, a n = m := by
  intro N
  induction N with
  | zero => intro m h; simp [pre] at h
  | succ N ih =>
    intro m h
    simp only [pre, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact ih m h
    · exact ⟨N, h.symm⟩
end OMAHelp_gr

open OMAHelp_gr OMA.S_oeis_a366021 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a366021_R1.H1 := by
  have hc : chk [] 53 = true := by decide +kernel
  have hm : ∀ m < 11, 0 < m → m ∈ preC 53 := by decide +kernel
  intro m h1 h2
  exact mem_pre 53 m (by rw [pre_eq 53 hc 53 le_rfl]; exact hm m (by omega) h1)
