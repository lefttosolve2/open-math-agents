import OMAStatements.S_mo_375366
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

open OMA.S_mo_375366
open scoped BigOperators

namespace OMA.P_mo_375366

def mark {r : ℕ} (j : Fin r) (k : ℤ) (i : Fin r) : ℤ :=
  if i = j then k else 0

lemma sum_mark_mul {r : ℕ} (j : Fin r) (k : ℤ) (b : Fin r → ℤ) :
    (∑ i, mark j k i * b i) = k * b j := by
  rw [Fintype.sum_eq_single j]
  · simp [mark]
  · intro i hi
    simp [mark, hi]

lemma int_sq_add_nonneg (x : ℤ) : 0 ≤ x ^ 2 + x := by
  rcases (show x ≤ -1 ∨ 0 ≤ x by omega) with h | h
  · nlinarith [mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x - 1 by omega)]
  · nlinarith [sq_nonneg x]

lemma coefficient_le {r : ℕ} (hr : r ≤ 8) (j : Fin r) (a : ℤ) (b : Fin r → ℤ)
    (hsq : (∑ i, b i ^ 2) = a ^ 2 + 1) (hs : (∑ i, b i) = 3 * a - 1) :
    b j ≤ a := by
  have hbound := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin r => (1 : ℤ)) b
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hbound
  rw [hsq, hs] at hbound
  have hr' : (r : ℤ) ≤ 8 := by exact_mod_cast hr
  have hc := mul_le_mul_of_nonneg_right hr' (show 0 ≤ a ^ 2 + 1 by positivity)
  have ha1 : -1 ≤ a := by
    by_contra! h
    have hp := mul_pos (show 0 < -a - 1 by omega) (show 0 < 7 - a by omega)
    nlinarith
  have hsum : (∑ i, (b i ^ 2 + b i)) = a ^ 2 + 3 * a := by
    rw [Finset.sum_add_distrib, hsq, hs]
    ring
  have hj : b j ^ 2 + b j ≤ a ^ 2 + 3 * a := by
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ => int_sq_add_nonneg (b i)) (Finset.mem_univ j)
  have ha : 0 ≤ a := by
    by_contra! h
    have he : a = -1 := by omega
    rw [he] at hj
    linarith [int_sq_add_nonneg (b j)]
  by_contra! h
  by_cases hz : a = 0
  · rw [hz] at hj
    nlinarith [sq_nonneg (b j), (show 1 ≤ b j by omega)]
  · have ha' : 1 ≤ a := by omega
    have hsingle : b j ^ 2 ≤ a ^ 2 + 1 := by
      rw [← hsq]
      exact Finset.single_le_sum (fun i _ => sq_nonneg (b i)) (Finset.mem_univ j)
    have hp := mul_nonneg (show 0 ≤ b j - a - 1 by omega) (show 0 ≤ b j + a + 1 by omega)
    nlinarith

lemma no_four : ¬ ∃ D : Pic .P2, inter .P2 (antiCan .P2) D = 4 := by
  rintro ⟨D, h⟩
  exact (show ∀ d : ℤ, 3 * d ≠ 4 by intro d; omega) D h

end OMA.P_mo_375366

open OMA.P_mo_375366

theorem OMA.solution : type_of% @OMA.S_mo_375366.main := by
  refine ⟨?_, ⟨?_, no_four, ?_⟩, ?_⟩
  · intro S
    refine ⟨?_, fun D => ⟨inter S D D, rfl⟩, ?_, ?_⟩
    · cases S <;> simp [inter, antiCan, delPezzoDeg]
    · cases S with
      | P2 => intro D; exact ⟨D, rfl⟩
      | P1xP1 =>
        rintro ⟨a, b⟩
        exact ⟨a + b, by simp [inter, antiCan, antiCanDiv]; ring⟩
      | Bl => intro D; exact one_dvd _
    · cases S with
      | P2 => exact ⟨1, by decide⟩
      | P1xP1 => exact ⟨(1, 0), by decide⟩
      | Bl r hr h8 =>
        let j : Fin r := ⟨0, by omega⟩
        refine ⟨(0, mark j (-1)), ?_⟩
        simpa [inter, antiCan, antiCanDiv, one_mul] using
          congrArg Neg.neg (sum_mark_mul j (-1) (fun _ => 1))
  · intro D
    exact ⟨D, rfl⟩
  · intro D h
    change D * D = 0 at h
    change D = 0
    exact (mul_eq_zero.mp h).elim id id
  · intro S
    cases S with
    | P2 =>
      refine ⟨?_, ?_, ?_⟩
      · simp [antiCanDiv] <;> decide
      · exact iff_of_false (fun h => h rfl) no_four
      · refine iff_of_false (fun h => h rfl) ?_
        rintro ⟨F, _, _, h, _⟩
        exact (show ∀ f : ℤ, 3 * f ≠ 2 by intro f; omega) F h
    | P1xP1 =>
      have hne : DelPezzoSurface.P1xP1 ≠ .P2 := by decide
      refine ⟨iff_of_true hne (by decide), iff_of_true hne ⟨(2, 0), by decide⟩,
        iff_of_true hne ?_⟩
      refine ⟨(1, 0), by decide, by decide, by decide, by decide, by decide, ?_⟩
      rintro ⟨a, b⟩ h _
      change a * b + b * a = -1 at h
      rw [mul_comm b a] at h
      omega
    | Bl r hr h8 =>
      let j : Fin r := ⟨0, by omega⟩
      have hne : DelPezzoSurface.Bl r hr h8 ≠ .P2 := by
        intro h
        cases h
      have hm (k : ℤ) : (∑ i, mark j k i) = k := by
        simpa using sum_mark_mul j k (fun _ => 1)
      refine ⟨iff_of_true hne (one_dvd _), iff_of_true hne ⟨(2, mark j 2), ?_⟩,
        iff_of_true hne ?_⟩
      · simp [inter, antiCan, hm]
      · have hi : inter (.Bl r hr h8) (1, mark j 1) (1, mark j 1) = 0 := by
          simp [inter, sum_mark_mul, mark]
        have hk : inter (.Bl r hr h8) (antiCan (.Bl r hr h8)) (1, mark j 1) = 2 := by
          simp [inter, antiCan, hm]
        refine ⟨(1, mark j 1), ?_, hi, hk, by simp [k3Inter, hi],
          by simp [k3Inter, hk], ?_⟩
        · intro h
          have hz := congrArg Prod.fst h
          change (1 : ℤ) = 0 at hz
          omega
        · rintro ⟨a, b⟩ hsquare hdegree
          have hsq : (∑ i, b i ^ 2) = a ^ 2 + 1 := by
            simp [inter, pow_two] at hsquare ⊢
            omega
          have hs : (∑ i, b i) = 3 * a - 1 := by
            simp [inter, antiCan] at hdegree
            omega
          simpa [inter, sum_mark_mul, sub_nonneg] using coefficient_le h8 j a b hsq hs
