import OMAReductions.R_oeis_a394514_R1
import Mathlib.Tactic

/-!
# Proof of reduction step oeis-a394514.R1.H1

Proves `Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧ Set.InjOn a {n : ℕ | 1 ≤ n}` for
`OMA.S_oeis_a394514.a` by establishing the inductive invariants on `terms k` (`length = k + 2`,
`Nodup`, elements `≥ 1`, head `≥ 2`) and prefix stability of `(terms k).reverse`.
-/

namespace OMA.Proof.oeis_a394514_R1_H1

open OMA.S_oeis_a394514

private lemma next_spec (L : List ℕ) (hq2 : 2 ≤ L.getD 0 0) :
    next L ∉ L ∧ 2 ≤ next L := by
  classical
  rw [next]
  set q := L.getD 0 0
  set p := L.getD 1 0
  set P : ℕ → Prop := fun m => 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m q
  set g := Nat.findGreatest P (p - 1)
  have hgcd_ge2 : ∀ m, 0 < m → 1 < Nat.gcd m q → 2 ≤ m := by
    intro m hm0 hgcd
    by_contra hlt
    have hm1 : m = 1 := by omega
    subst hm1
    simp at hgcd
  by_cases hg : g ≠ 0
  · rw [if_pos hg]
    have hg_prop : P g := (Nat.findGreatest_eq_iff.mp rfl).2.1 hg
    exact ⟨hg_prop.2.1, hgcd_ge2 g hg_prop.1 hg_prop.2.2⟩
  · rw [if_neg hg]
    let m0 := q * (L.sum + p + 1)
    have hm0_p : p < m0 := by
      have : 2 * (L.sum + p + 1) ≤ m0 := Nat.mul_le_mul_right _ hq2
      omega
    have hm0_not_mem : m0 ∉ L := by
      intro hmem
      have hle : m0 ≤ L.sum := List.le_sum_of_mem hmem
      have : 2 * (L.sum + p + 1) ≤ m0 := Nat.mul_le_mul_right _ hq2
      omega
    have hm0_gcd : 1 < Nat.gcd m0 q := by
      have hq_dvd : q ∣ Nat.gcd m0 q := Nat.dvd_gcd (dvd_mul_right q _) dvd_rfl
      have hgcd_pos : 0 < Nat.gcd m0 q := Nat.gcd_pos_of_pos_right m0 (by omega)
      have hle : q ≤ Nat.gcd m0 q := Nat.le_of_dvd hgcd_pos hq_dvd
      omega
    have hne : ({m : ℕ | p < m ∧ m ∉ L ∧ 1 < Nat.gcd m q} : Set ℕ).Nonempty :=
      ⟨m0, hm0_p, hm0_not_mem, hm0_gcd⟩
    have hs : sInf {m : ℕ | p < m ∧ m ∉ L ∧ 1 < Nat.gcd m q} ∈
        {m : ℕ | p < m ∧ m ∉ L ∧ 1 < Nat.gcd m q} := Nat.sInf_mem hne
    exact ⟨hs.2.1, hgcd_ge2 _ (Nat.zero_lt_of_lt hs.1) hs.2.2⟩

private lemma terms_inv (k : ℕ) :
    (terms k).length = k + 2 ∧ (terms k).Nodup ∧ (∀ x ∈ terms k, 1 ≤ x) ∧ 2 ≤ (terms k).getD 0 0 := by
  induction k with
  | zero =>
    simp [terms]
  | succ k ih =>
    rcases ih with ⟨hlen, hnodup, h1, hq2⟩
    obtain ⟨hnotmem, hnext2⟩ := next_spec (terms k) hq2
    rw [terms]
    refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨hnotmem, hnodup⟩, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact h1 x hx'
    · simpa using hnext2

private lemma terms_reverse_getD_mono (n m j : ℕ) (hnm : n ≤ m) (hj : j < n + 2) :
    (terms m).reverse.getD j 0 = (terms n).reverse.getD j 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, terms, List.reverse_cons]
    have hlen : (terms (n + k)).reverse.length = n + k + 2 := by
      rw [List.length_reverse]
      exact (terms_inv (n + k)).1
    have hj_lt : j < (terms (n + k)).reverse.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj_lt, ← List.getD_eq_getElem?_getD]
    exact ih (Nat.le_add_right n k)

private lemma h_main :
    Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧ Set.InjOn a {n : ℕ | 1 ≤ n} := by
  constructor
  · intro n hn
    change 1 ≤ a n
    rw [a]
    have hlen : (terms n).reverse.length = n + 2 := by
      rw [List.length_reverse]
      exact (terms_inv n).1
    have hj : n - 1 < (terms n).reverse.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    have hmem : (terms n).reverse[n - 1] ∈ terms n :=
      List.mem_reverse.mp (List.getElem_mem hj)
    exact (terms_inv n).2.2.1 _ hmem
  · intro i hi j hj hij
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hj hi hij.symm (Ne.symm hne) (by omega)
    have hlen_j : (terms j).reverse.length = j + 2 := by
      rw [List.length_reverse]
      exact (terms_inv j).1
    have hi_lt : i - 1 < (terms j).reverse.length := by omega
    have hj_lt : j - 1 < (terms j).reverse.length := by omega
    have hai : a i = (terms j).reverse[i - 1] := by
      rw [a, ← terms_reverse_getD_mono i j (i - 1) (by omega) (by omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
    have haj : a j = (terms j).reverse[j - 1] := by
      rw [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
    rw [hai, haj] at hij
    have hnodup : (terms j).reverse.Nodup := List.nodup_reverse.mpr (terms_inv j).2.1
    have heq_idx : i - 1 = j - 1 := (List.Nodup.getElem_inj_iff hnodup).mp hij
    have hi1 : 1 ≤ i := hi
    omega

end OMA.Proof.oeis_a394514_R1_H1

theorem OMA.solution : OMA.R_oeis_a394514_R1.H1 := OMA.Proof.oeis_a394514_R1_H1.h_main
