import OMAReductions.R_oeis_a285797_R1
import Mathlib

namespace PtestCore

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩

end PtestCore

namespace OMAFaddatA285797

open PtestCore OMA.S_oeis_a285797

theorem odpp_prime {p : ℕ} (hp : p.Prime) : IsOddDistinctPrimeProduct p := by
  refine ⟨(Nat.prime_iff.mp hp).squarefree, ?_⟩
  rw [hp.primeFactors]
  simp

theorem odpp3 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (h1 : p < q) (h2 : q < r) :
    IsOddDistinctPrimeProduct (p * q * r) := by
  have cpq : p.Coprime q := (Nat.coprime_primes hp hq).mpr (by omega)
  have cpr : p.Coprime r := (Nat.coprime_primes hp hr).mpr (by omega)
  have cqr : q.Coprime r := (Nat.coprime_primes hq hr).mpr (by omega)
  refine ⟨?_, ?_⟩
  · rw [Nat.squarefree_mul_iff, Nat.squarefree_mul_iff]
    exact ⟨Nat.Coprime.mul cpr cqr, ⟨cpq, (Nat.prime_iff.mp hp).squarefree,
      (Nat.prime_iff.mp hq).squarefree⟩, (Nat.prime_iff.mp hr).squarefree⟩
  · rw [Nat.primeFactors_mul (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero, Nat.primeFactors_mul hp.ne_zero hq.ne_zero,
      hp.primeFactors, hq.primeFactors, hr.primeFactors]
    have : ({p} ∪ {q} ∪ {r} : Finset ℕ) = {p, q, r} := by
      ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]; tauto
    rw [this, Finset.card_eq_three.mpr ⟨p, q, r, by omega, by omega, by omega, rfl⟩]
    decide

def good (n : ℕ) : List ℕ → Bool
  | [p, q, r, b] => ptest b && (if q = 0 then ptest p && (n == p + b) else
      ptest p && ptest q && ptest r && decide (p < q) && decide (q < r) && (n == p * q * r + b))
  | _ => false

theorem good_sound (n : ℕ) (w : List ℕ) (h : good n w = true) :
    ∃ a b : ℕ, IsOddDistinctPrimeProduct a ∧ IsOddDistinctPrimeProduct b ∧ n = a + b := by
  match w, h with
  | [p, q, r, b], h =>
    simp only [good, Bool.and_eq_true] at h
    obtain ⟨hb, h⟩ := h
    have hb' := odpp_prime ((ptest_iff b).mp hb)
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨p, b, odpp_prime ((ptest_iff p).mp h.1), hb', h.2⟩
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hp, hq⟩, hr⟩, h1⟩, h2⟩, he⟩ := h
      exact ⟨p * q * r, b, odpp3 ((ptest_iff p).mp hp) ((ptest_iff q).mp hq) ((ptest_iff r).mp hr)
        h1 h2, hb', he⟩

set_option maxRecDepth 100000 in
def W : List (List ℕ) := [[5,0,0,53], [2,3,5,29], [7,0,0,53], [2,0,0,59], [3,0,0,59], [2,0,0,61], [3,0,0,61], [2,3,7,23], [5,0,0,61], [2,3,5,37], [7,0,0,61], [2,0,0,67], [3,0,0,67], [2,3,5,41], [5,0,0,67], [2,0,0,71], [3,0,0,71], [2,0,0,73], [3,0,0,73], [2,3,5,47], [5,0,0,73], [2,3,7,37], [7,0,0,73], [2,0,0,79], [3,0,0,79], [2,3,5,53], [5,0,0,79], [2,0,0,83], [3,0,0,83], [2,5,7,17], [5,0,0,83], [2,3,5,59], [7,0,0,83], [2,0,0,89], [3,0,0,89], [2,5,7,23], [5,0,0,89], [2,3,7,53], [7,0,0,89], [2,3,5,67], [19,0,0,79], [2,0,0,97], [3,0,0,97], [2,3,5,71], [5,0,0,97], [2,0,0,101], [3,0,0,101], [2,0,0,103], [3,0,0,103], [2,3,11,41], [5,0,0,103], [2,0,0,107], [3,0,0,107], [2,0,0,109], [3,0,0,109], [2,3,5,83], [5,0,0,109], [2,0,0,113], [3,0,0,113], [2,5,7,47], [5,0,0,113], [2,3,5,89], [7,0,0,113], [2,3,7,79], [13,0,0,109], [2,5,7,53], [11,0,0,113], [2,3,7,83], [13,0,0,113], [2,3,5,97], [19,0,0,109], [2,0,0,127], [3,0,0,127], [2,3,5,101], [5,0,0,127], [2,0,0,131], [3,0,0,131], [2,5,13,5], [5,0,0,131], [2,3,5,107], [7,0,0,131], [2,0,0,137], [3,0,0,137], [2,0,0,139], [3,0,0,139], [2,3,5,113], [5,0,0,139], [2,3,7,103], [7,0,0,139], [2,5,11,37], [11,0,0,137], [2,3,7,107], [11,0,0,139], [2,0,0,149], [3,0,0,149], [2,0,0,151], [3,0,0,151], [2,3,7,113], [5,0,0,151], [2,3,5,127], [7,0,0,151], [2,0,0,157], [3,0,0,157], [2,3,5,131], [5,0,0,157], [2,3,11,97], [7,0,0,157], [2,0,0,163], [3,0,0,163], [2,3,5,137], [5,0,0,163], [2,0,0,167], [3,0,0,167], [2,5,7,101], [5,0,0,167], [2,3,7,131], [7,0,0,167], [2,0,0,173], [3,0,0,173], [2,5,7,107], [5,0,0,173], [2,3,5,149], [7,0,0,173], [2,0,0,179], [3,0,0,179], [2,0,0,181], [3,0,0,181], [2,3,13,107], [5,0,0,181], [2,3,5,157], [7,0,0,181], [2,5,11,79], [11,0,0,179], [2,3,7,149], [11,0,0,181], [2,0,0,191], [3,0,0,191], [2,0,0,193], [3,0,0,193], [2,3,5,167], [5,0,0,193], [2,0,0,197], [3,0,0,197], [2,0,0,199], [3,0,0,199], [2,3,5,173], [5,0,0,199], [2,3,7,163], [7,0,0,199], [2,5,7,137], [11,0,0,197], [2,3,5,179], [11,0,0,199], [2,3,5,181], [13,0,0,199], [2,0,0,211], [3,0,0,211], [2,3,7,173], [5,0,0,211], [2,3,11,151], [7,0,0,211], [2,5,7,149], [23,0,0,197], [2,3,5,191], [11,0,0,211], [2,3,5,193], [13,0,0,211], [2,0,0,223], [3,0,0,223], [2,3,5,197], [5,0,0,223], [2,0,0,227], [3,0,0,227], [2,0,0,229], [3,0,0,229], [2,3,7,191], [5,0,0,229], [2,0,0,233], [3,0,0,233], [2,5,7,167], [5,0,0,233], [2,3,7,197], [7,0,0,233], [2,0,0,239], [3,0,0,239], [2,0,0,241], [3,0,0,241], [2,3,11,179], [5,0,0,241], [2,3,11,181], [7,0,0,241], [2,5,7,179], [11,0,0,239], [2,5,7,181], [11,0,0,241], [2,0,0,251], [3,0,0,251], [2,7,11,101], [5,0,0,251], [2,3,5,227], [7,0,0,251], [2,0,0,257], [3,0,0,257], [2,5,7,191], [5,0,0,257], [2,3,5,233], [7,0,0,257], [2,0,0,263], [3,0,0,263], [2,5,7,197], [5,0,0,263], [2,3,5,239], [7,0,0,263], [2,0,0,269], [3,0,0,269], [2,0,0,271], [3,0,0,271], [2,3,7,233], [5,0,0,271], [2,3,11,211], [7,0,0,271], [2,0,0,277], [3,0,0,277], [2,3,5,251], [5,0,0,277], [2,0,0,281], [3,0,0,281], [2,0,0,283], [3,0,0,283], [2,3,5,257], [5,0,0,283], [2,3,11,223], [7,0,0,283], [2,5,11,181], [11,0,0,281], [2,3,5,263], [11,0,0,283], [2,0,0,293], [3,0,0,293], [2,5,7,227], [5,0,0,293], [2,3,5,269], [7,0,0,293]]

def checkList : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | n, x :: xs => good n x && checkList (n + 1) xs

theorem checkList_sound : ∀ (l : List (List ℕ)) (n : ℕ), checkList n l = true →
    ∀ i, i < l.length → ∃ x, good (n + i) x = true := by
  intro l
  induction l with
  | nil => intro n _ i hi; simp at hi
  | cons x xs ih =>
    intro n h i hi
    simp only [checkList, Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨x, by simpa using h.1⟩
    | succ i =>
      obtain ⟨y, hy⟩ := ih (n + 1) h.2 i (by simpa using hi)
      exact ⟨y, by rw [show n + (i + 1) = n + 1 + i by omega]; exact hy⟩

set_option maxRecDepth 100000 in
theorem W_len : W.length = 243 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem W_ok : checkList 58 W = true := by decide +kernel

end OMAFaddatA285797

open OMAFaddatA285797 in
theorem OMA.solution : OMA.R_oeis_a285797_R1.H1 := by
  intro n h1 h2
  obtain ⟨w, hw⟩ := checkList_sound W 58 W_ok (n - 58) (by rw [W_len]; omega)
  rw [show 58 + (n - 58) = n by omega] at hw
  exact good_sound n w hw
