import OMAStatements.S_oeis_a183682
import Mathlib

open OMA.S_oeis_a183682 PowerSeries Finset

namespace A183682

abbrev Row := Fin 3 → Fin 2

def Ok (r s : Row) : Prop :=
  ∀ j : Fin 2, ((r j.castSucc).val : ℤ) * (s j.succ).val -
    ((r j.succ).val : ℤ) * (s j.castSucc).val ≠ 0

instance (r s : Row) : Decidable (Ok r s) := inferInstanceAs (Decidable (∀ _, _))

def c (r s : Row) : ℕ := if Ok r s then 1 else 0

theorem valid_cons {n : ℕ} (g : Grid (n + 1)) :
    IsValid g ↔ Ok (g 0) (Fin.tail g 0) ∧ IsValid (Fin.tail g) := by
  unfold IsValid Ok
  rw [Fin.forall_fin_succ]
  simp only [Fin.tail, Fin.succ_castSucc, Fin.castSucc_zero]

/-- Count valid grids with a prescribed first row. -/
def h (n : ℕ) (r : Row) := (univ.filter (fun g : Grid n => IsValid g ∧ g 0 = r)).card

theorem h_zero (r : Row) : h 0 r = 1 := by
  rw [h, card_eq_one]
  refine ⟨fun _ => r, ?_⟩
  ext g
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨_, h0⟩
    funext i
    rw [Fin.fin_one_eq_zero i, h0]
  · rintro rfl
    exact ⟨fun i => i.elim0, rfl⟩

theorem h_succ (n : ℕ) (r : Row) : h (n + 1) r = ∑ s : Row, c r s * h n s := by
  trans (univ.filter (fun t : Grid n => Ok r (t 0) ∧ IsValid t)).card
  · apply card_nbij' Fin.tail (Fin.cons r)
    · intro g hg
      simp [valid_cons] at hg ⊢
      exact hg.2 ▸ hg.1
    · intro t ht
      simpa [valid_cons] using ht
    · intro g hg
      simp at hg
      rw [← hg.2, Fin.cons_self_tail]
    · exact fun t _ => Fin.tail_cons _ _
  rw [card_eq_sum_card_fiberwise (f := fun t : Grid n => t 0) (t := univ) (by simp)]
  apply sum_congr rfl
  intro s _
  rw [filter_filter, c, h]
  split_ifs with hs
  · rw [one_mul]
    congr 1
    ext t
    simp
    grind
  · rw [zero_mul, card_eq_zero]
    ext t
    simp
    grind

theorem a_succ (n : ℕ) : a (n + 1) = ((∑ r : Row, h (n + 1) r : ℕ) : ℤ) := by
  change ((univ.filter (fun g : Grid (n + 1) => IsValid g)).card : ℤ) = _
  congr 1
  rw [card_eq_sum_card_fiberwise (f := fun t : Grid (n + 1) => t 0) (t := univ) (by simp)]
  simp only [filter_filter, h]

/-- Count one-step and two-step paths ending at a given row. -/
def d (t : Row) := ∑ r : Row, c r t
def e (t : Row) := ∑ r : Row, d r * c r t

theorem weights : ∀ t : Row, (∃ s, Ok t s) → e t = d t + 4 := by decide

/-- Group weighted paths by their second row. -/
theorem transfer (F H : Row → ℕ) :
    ∑ r, F r * ∑ s, c r s * H s = ∑ s, (∑ r, F r * c r s) * H s := by
  simp_rw [mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

theorem rec (k : ℕ) : a (k + 3) = a (k + 2) + 4 * a (k + 1) := by
  have one (n : ℕ) : ∑ r, h (n + 1) r = ∑ s, d s * h n s := by
    simpa [d, h_succ n] using transfer (fun _ => 1) (h n)
  have key (t : Row) : e t * h (k + 1) t = d t * h (k + 1) t + 4 * h (k + 1) t := by
    by_cases ht : ∃ s, Ok t s
    · rw [weights t ht, add_mul]
    · have hz (s : Row) : ¬ Ok t s := fun hs => ht ⟨s, hs⟩
      simp [h_succ, c, hz]
  rw [a_succ, a_succ, a_succ, one (k + 2), one (k + 1)]
  simp_rw [h_succ (k + 1)]
  rw [transfer]
  change ((∑ t, e t * h (k + 1) t : ℕ) : ℤ) = _
  simp_rw [key]
  rw [sum_add_distrib, ← mul_sum]
  push_cast
  ring

theorem a1 : a 1 = 12 := by
  rw [a_succ]
  simp_rw [h_succ 0, h_zero, mul_one]
  decide

theorem a2 : a 2 = 32 := by
  rw [a_succ]
  simp_rw [h_succ 1, h_succ 0, h_zero, mul_one]
  decide

/-- Barker’s expression in terms of the two characteristic roots. -/
noncomputable def psi (n : ℕ) : ℝ :=
  ((1 - Real.sqrt 17) / 2) ^ n * ((-19 + 5 * Real.sqrt 17) / (2 * Real.sqrt 17)) +
  ((1 + Real.sqrt 17) / 2) ^ n * ((19 + 5 * Real.sqrt 17) / (2 * Real.sqrt 17))

theorem sq17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)

theorem psi_rec (n : ℕ) : psi (n + 2) = psi (n + 1) + 4 * psi n := by
  have step (x b : ℝ) (hx : x ^ 2 = x + 4) :
      x ^ (n + 2) * b = x ^ (n + 1) * b + 4 * x ^ n * b := by
    rw [pow_add, hx, pow_succ]; ring
  unfold psi
  rw [step _ _ (by linear_combination (1 / 4 : ℝ) * sq17),
      step _ _ (by linear_combination (1 / 4 : ℝ) * sq17)]
  ring

theorem closed (k : ℕ) : (a (k + 1) : ℝ) = psi (k + 1) ∧ (a (k + 2) : ℝ) = psi (k + 2) := by
  induction k with
  | zero =>
    norm_num [a1, a2, psi]
    constructor <;> field_simp <;> nlinarith [sq17, congrArg (· * Real.sqrt 17) sq17]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [rec k, psi_rec]
    push_cast
    rw [ih.1, ih.2]

end A183682

open A183682

theorem OMA.solution : type_of% @OMA.S_oeis_a183682.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | _ | _ | k) hn <;> first | omega | exact rec k
  · ext k
    have den (A : PowerSeries ℤ) : A * (1 - X - 4 * X ^ 2) =
        A - A * X ^ 1 - C (4 : ℤ) * (A * X ^ 2) := by rw [map_ofNat]; ring
    have num : (4 * X * (3 + 5 * X) : PowerSeries ℤ) =
        C (12 : ℤ) * X ^ 1 + C (20 : ℤ) * X ^ 2 := by simp only [map_ofNat]; ring
    rw [den, num]
    simp only [map_add, map_sub, coeff_mul_X_pow', coeff_C_mul, coeff_C, coeff_mk]
    have a0 : a 0 = 0 := rfl
    rcases k with _ | _ | _ | k <;> simp [a0, a1, a2, rec]
  · rintro (_ | k) hn
    · omega
    rw [(closed k).1]
    generalize k + 1 = n
    rw [psi, zpow_sub₀ two_ne_zero, zpow_neg_one, zpow_natCast, div_pow, div_pow]
    ring

