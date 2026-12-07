import OMAStatements.S_mo_293764
import Mathlib

/-!
# Proof of mo-293764

Verifies both odd-odd divisor-sum convolution identities for `1 ≤ n ≤ 60` by
tabulating `σ₁`, `σ₃`, and `σ₅` on `[0..60]` as explicit lists and evaluating the
finite equality over `Finset.Icc 1 60` via `decide +kernel`.
-/

namespace OMA.P_mo_293764

open OMA.S_mo_293764 ArithmeticFunction

private def sig (k n : ℕ) : ℕ :=
  if n = 0 then 0 else ∑ d ∈ Finset.Icc 1 n, if d ∣ n then d ^ k else 0

private lemma sigma_eq_sig (k n : ℕ) : ArithmeticFunction.sigma k n = sig k n := by
  by_cases hn : n = 0
  · subst hn; simp [sig]
  · simp only [sig, hn, ↓reduceIte, ArithmeticFunction.sigma_apply]
    rw [← Finset.sum_filter]
    congr 1

private def sigTable (k : ℕ) : List ℕ :=
  (List.range 61).map (sig k)

private def sigFast (k n : ℕ) : ℕ :=
  (sigTable k).getD n 0

private lemma sig_eq_sigFast (k n : ℕ) (hn : n < 61) : sig k n = sigFast k n := by
  simp only [sigFast, sigTable, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hn, Option.map_some, Option.getD_some]

private lemma sig_1_5_eq (n : ℕ) (hn : n ≤ 60) :
    (ArithmeticFunction.sigma 1 n = sigFast 1 n) ∧
    (ArithmeticFunction.sigma 3 n = sigFast 3 n) ∧
    (ArithmeticFunction.sigma 5 n = sigFast 5 n) := by
  have hlt : n < 61 := Nat.lt_succ_of_le hn
  exact ⟨(sigma_eq_sig 1 n).trans (sig_eq_sigFast 1 n hlt),
         (sigma_eq_sig 3 n).trans (sig_eq_sigFast 3 n hlt),
         (sigma_eq_sig 5 n).trans (sig_eq_sigFast 5 n hlt)⟩

private def convFast (k l n : ℕ) : ℤ :=
  ∑ m ∈ Finset.Ico 1 n, (sigFast k m : ℤ) * (sigFast l (n - m) : ℤ)

private lemma conv_eq_convFast {k l n : ℕ} (hn : n ≤ 60)
    (hk : ∀ m ≤ 60, ArithmeticFunction.sigma k m = sigFast k m)
    (hl : ∀ m ≤ 60, ArithmeticFunction.sigma l m = sigFast l m) :
    conv k l n = convFast k l n := by
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_lt : m < n := (Finset.mem_Ico.mp hm).2
  have hm60 : m ≤ 60 := le_trans hm_lt.le hn
  have hnm60 : n - m ≤ 60 := le_trans (Nat.sub_le n m) hn
  rw [hk m hm60, hl (n - m) hnm60]

private lemma check_fast : ∀ n ∈ Finset.Icc 1 60,
    12 * convFast 1 1 n = 5 * (sigFast 3 n : ℤ) + (1 - 6 * (n : ℤ)) * (sigFast 1 n : ℤ) ∧
    240 * convFast 1 3 n = 21 * (sigFast 5 n : ℤ) - 10 * (3 * (n : ℤ) - 1) * (sigFast 3 n : ℤ)
      - (sigFast 1 n : ℤ) := by
  decide +kernel

theorem main_proof : ∀ n ∈ Finset.Icc 1 60,
    12 * conv 1 1 n = 5 * ((ArithmeticFunction.sigma 3 n : ℕ) : ℤ) + (1 - 6 * (n : ℤ)) * ((ArithmeticFunction.sigma 1 n : ℕ) : ℤ) ∧
    240 * conv 1 3 n = 21 * ((ArithmeticFunction.sigma 5 n : ℕ) : ℤ) - 10 * (3 * (n : ℤ) - 1) * ((ArithmeticFunction.sigma 3 n : ℕ) : ℤ)
      - ((ArithmeticFunction.sigma 1 n : ℕ) : ℤ) := by
  intro n hn
  have hn60 : n ≤ 60 := (Finset.mem_Icc.mp hn).2
  have hs1 : ∀ m ≤ 60, ArithmeticFunction.sigma 1 m = sigFast 1 m := fun m hm => (sig_1_5_eq m hm).1
  have hs3 : ∀ m ≤ 60, ArithmeticFunction.sigma 3 m = sigFast 3 m := fun m hm => (sig_1_5_eq m hm).2.1
  have hs5 : ∀ m ≤ 60, ArithmeticFunction.sigma 5 m = sigFast 5 m := fun m hm => (sig_1_5_eq m hm).2.2
  rw [conv_eq_convFast hn60 hs1 hs1, conv_eq_convFast hn60 hs1 hs3,
    hs1 n hn60, hs3 n hn60, hs5 n hn60]
  exact check_fast n hn

end OMA.P_mo_293764

theorem OMA.solution : type_of% @OMA.S_mo_293764.main := OMA.P_mo_293764.main_proof
