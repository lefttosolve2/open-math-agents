import OMAStatements.S_mo_280322
import Mathlib

open OMA.S_mo_280322

namespace OMA.P_mo_280322

/-- One-step variance factor `1 - 1 / M ^ 2` for the new total `M`. -/
def g (M : ℤ) : ℚ := 1 - 1 / (M : ℚ) ^ 2

/-- Product of the factors along the totals visited by the schedule. -/
def pF : ℤ → List Bool → ℚ
  | _, [] => 1
  | N, b :: t => g (N + stepSize b) * pF (N + stepSize b) t

theorem g_nonneg (M : ℤ) : 0 ≤ g M := by
  unfold g
  rcases eq_or_ne M 0 with h | h
  · simp [h]
  · have : (1 : ℚ) ≤ (M : ℚ) ^ 2 := by
      have : (1 : ℤ) ≤ M ^ 2 := by nlinarith [sq_nonneg M, Int.one_le_abs h, sq_abs M]
      exact_mod_cast this
    rw [sub_nonneg, div_le_one (by positivity)]
    exact this

theorem pF_nonneg : ∀ (N : ℤ) (l : List Bool), 0 ≤ pF N l
  | _, [] => by simp [pF]
  | N, b :: t => mul_nonneg (g_nonneg _) (pF_nonneg _ t)

theorem g_mono (M M' : ℤ) (h1 : 1 ≤ M) (h : M ≤ M') : g M ≤ g M' := by
  unfold g
  have hM : (1 : ℚ) ≤ M := by exact_mod_cast h1
  have hM' : (M : ℚ) ≤ M' := by exact_mod_cast h
  have : 1 / (M' : ℚ) ^ 2 ≤ 1 / (M : ℚ) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) hM' 2)
  linarith

theorem swap (N : ℤ) (L : List Bool) (hN : 2 ≤ N) :
    pF N (false :: true :: L) ≤ pF N (true :: false :: L) := by
  simp only [pF, stepSize, Bool.false_eq_true, ↓reduceIte]
  rw [show N + -1 + 1 = N by ring, show N + 1 + -1 = N by ring]
  have h1 := g_mono (N + -1) (N + 1) (by omega) (by omega)
  have h2 := mul_nonneg (g_nonneg N) (pF_nonneg N L)
  nlinarith

theorem move_true (r : ℕ) : ∀ (N : ℤ) (X : List Bool), ((r + 1 + X.length : ℕ) : ℤ) < N →
    pF N (List.replicate r false ++ true :: X) ≤ pF N (true :: (List.replicate r false ++ X)) := by
  induction r with
  | zero => intro N X _; simp
  | succ r ih =>
    intro N X hN
    rw [List.replicate_succ, List.cons_append]
    have step1 : pF N (false :: (List.replicate r false ++ true :: X)) ≤
        pF N (false :: true :: (List.replicate r false ++ X)) := by
      simp only [pF]
      exact mul_le_mul_of_nonneg_left (ih _ X (by push_cast at hN ⊢; simp [stepSize]; omega))
        (g_nonneg _)
    refine step1.trans ?_
    exact swap N _ (by push_cast at hN; omega)

theorem RF_cons_false (t : List Bool) : removalsFirst (false :: t) = false :: removalsFirst t := by
  simp [removalsFirst, List.count_cons, List.replicate_succ]

theorem RF_cons_true (t : List Bool) :
    removalsFirst (true :: t) =
      List.replicate (t.count false) false ++ true :: List.replicate (t.count true) true := by
  simp [removalsFirst, List.count_cons, List.replicate_succ]

theorem count_ft : ∀ t : List Bool, t.count false + t.count true = t.length
  | [] => rfl
  | b :: t => by
    have := count_ft t
    cases b <;> simp [List.count_cons] <;> omega

theorem RF_length (t : List Bool) : (removalsFirst t).length = t.length := by
  simp only [removalsFirst, List.length_append, List.length_replicate, count_ft]

theorem pF_RF : ∀ (l : List Bool) (N : ℤ), (l.length : ℤ) < N →
    pF N (removalsFirst l) ≤ pF N l
  | [], N, _ => by simp [removalsFirst, pF]
  | false :: t, N, hN => by
    rw [RF_cons_false]
    simp only [pF]
    exact mul_le_mul_of_nonneg_left (pF_RF t _ (by simp [stepSize] at hN ⊢; omega)) (g_nonneg _)
  | true :: t, N, hN => by
    rw [RF_cons_true]
    have hlen := count_ft t
    refine (move_true _ N _ (by
      simp only [List.length_replicate, List.length_cons] at hN ⊢; push_cast; omega)).trans ?_
    simp only [pF]
    refine mul_le_mul_of_nonneg_left ?_ (g_nonneg _)
    exact pF_RF t _ (by simp [stepSize] at hN ⊢; omega)

theorem average_eq (a : ℚ) : ∀ (l : List Bool) (N C : ℤ), (l.length : ℤ) < N →
    average (fun r => (r - a) ^ 2) N C l =
      (fraction N C - a) ^ 2 + fraction N C * (1 - fraction N C) * (1 - pF N l)
  | [], N, C, _ => by simp [average, pF]
  | b :: t, N, C, hN => by
    simp only [average]
    have hN0 : (N : ℚ) ≠ 0 := by
      have : (0 : ℤ) < N := by simp at hN; omega
      exact_mod_cast this.ne'
    rw [average_eq a t _ _ (by simp [stepSize] at hN ⊢; split_ifs <;> omega),
      average_eq a t _ _ (by simp [stepSize] at hN ⊢; split_ifs <;> omega)]
    simp only [pF, g, fraction]
    cases b
    · have h1 : ((N + stepSize false : ℤ) : ℚ) ≠ 0 := by
        have : (0 : ℤ) < N + stepSize false := by simp [stepSize] at hN ⊢; omega
        exact_mod_cast this.ne'
      simp only [stepSize, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      push_cast at h1 ⊢
      field_simp
      ring
    · have h1 : ((N + stepSize true : ℤ) : ℚ) ≠ 0 := by
        have : (0 : ℤ) < N + stepSize true := by simp [stepSize] at hN ⊢; omega
        exact_mod_cast this.ne'
      simp only [stepSize, ↓reduceIte] at h1 ⊢
      push_cast at h1 ⊢
      field_simp
      ring

end OMA.P_mo_280322

open OMA.P_mo_280322 in
theorem OMA.solution : type_of% @OMA.S_mo_280322.main := by
  intro n c schedule hc hlen
  dsimp only
  have h1 := average_eq (fraction n c) schedule n c (by exact_mod_cast hlen)
  have h2 := average_eq (fraction n c) (removalsFirst schedule) n c
    (by rw [RF_length]; exact_mod_cast hlen)
  rw [h1, h2]
  have hx0 : 0 ≤ fraction n c := by unfold fraction; positivity
  have hx1 : fraction n c ≤ 1 := by
    unfold fraction
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast hc
  have hp := pF_RF schedule n (by exact_mod_cast hlen)
  have := mul_nonneg hx0 (sub_nonneg.mpr hx1)
  nlinarith
