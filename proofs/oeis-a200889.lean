import OMAStatements.S_oeis_a200889
import Mathlib



namespace Mine.S_oeis_a200889

/-- `a n` = number of arrays `x : Fin 6 → Fin (n + 1)` with no three successive positions
`i, j, k` such that `x i < x j` and `x k < x j`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 6 → Fin (n + 1))).filter fun x =>
    ∀ i j k : Fin 6, i.val + 1 = j.val → j.val + 1 = k.val → ¬(x i < x j ∧ x k < x j)).card

/-- The closed form and Colin Barker's conjectures for A200889: the closed form, the linear
recurrence for `n > 7`, and the g.f.
`x*(37 + 33*x + x^2 - 54*x^3 + 21*x^4 - 7*x^5 + x^6) / (1 - x)^7`. -/
def MainProp : Prop :=
    (∀ n : ℕ, 720 * (a n : ℤ) =
      32 * (n : ℤ) ^ 6 + 912 * (n : ℤ) ^ 5 + 4340 * (n : ℤ) ^ 4 + 8520 * (n : ℤ) ^ 3 + 8228 * (n : ℤ) ^ 2 + 3888 * (n : ℤ) + 720) ∧
    (∀ n : ℕ, 7 < n →
      (a n : ℤ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7)) ∧
    (1 - PowerSeries.X) ^ 7 * PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) =
      PowerSeries.X * (37 + 33 * PowerSeries.X + PowerSeries.X ^ 2 - 54 * PowerSeries.X ^ 3 + 21 * PowerSeries.X ^ 4 - 7 * PowerSeries.X ^ 5 + PowerSeries.X ^ 6)


end Mine.S_oeis_a200889


namespace A200889
open Finset
/-- number of surjective arrays onto `Fin k` with the property `Q` -/
def cnt (m : ℕ) (Q : (Fin m → ℕ) → Prop) [DecidablePred Q] (k : ℕ) : ℕ :=
  (univ.filter fun y : Fin m → Fin k => Function.Surjective y ∧ Q (fun i => (y i).val)).card

theorem fib (m N : ℕ) (Q : (Fin m → ℕ) → Prop) [DecidablePred Q]
    (hQ : ∀ x y : Fin m → ℕ, (∀ i j, x i < x j ↔ y i < y j) → (Q x ↔ Q y))
    (S : Finset (Fin N)) :
    cnt m Q S.card =
    ((univ.filter fun x : Fin m → Fin N => Q (fun i => (x i).val)).filter
      fun x => univ.image x = S).card := by
  have hlt : ∀ a b : Fin S.card,
      ((S.orderEmbOfFin rfl a : Fin N).val < (S.orderEmbOfFin rfl b : Fin N).val) ↔
        a.val < b.val := by
    intro a b
    show (S.orderEmbOfFin rfl a) < (S.orderEmbOfFin rfl b) ↔ a < b
    exact OrderEmbedding.lt_iff_lt _
  unfold cnt
  refine Finset.card_bij (fun y _ i => S.orderEmbOfFin rfl (y i)) ?_ ?_ ?_
  · intro y hy
    obtain ⟨-, hsurj, hq⟩ := Finset.mem_filter.1 hy
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact (hQ (fun i => ((S.orderEmbOfFin rfl (y i) : Fin N)).val) (fun i => (y i).val)
        (fun i j => hlt (y i) (y j))).2 hq
    · ext s
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact Finset.orderEmbOfFin_mem S rfl (y i)
      · intro hs
        have h2 : s ∈ Set.range (S.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hs
        obtain ⟨j, rfl⟩ := h2
        obtain ⟨i, rfl⟩ := hsurj j
        exact ⟨i, rfl⟩
  · intro y1 _ y2 _ h
    funext i
    exact (S.orderEmbOfFin rfl).injective (congrFun h i)
  · intro x hx
    obtain ⟨hx1, himg⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, hq⟩ := Finset.mem_filter.1 hx1
    have hmem : ∀ i, ∃ j, S.orderEmbOfFin rfl j = x i := by
      intro i
      have h1 : x i ∈ S := by
        rw [← himg]; exact Finset.mem_image_of_mem x (Finset.mem_univ i)
      have h2 : x i ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact h1
      exact h2
    choose y hy using hmem
    refine ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, funext hy⟩
    · intro j
      have h1 : S.orderEmbOfFin rfl j ∈ univ.image x := by
        rw [himg]; exact Finset.orderEmbOfFin_mem S rfl j
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h1
      exact ⟨i, (S.orderEmbOfFin rfl).injective ((hy i).trans hi)⟩
    · refine (hQ (fun i => (x i).val) (fun i => (y i).val) (fun i j => ?_)).1 hq
      have h3 := hlt (y i) (y j)
      rw [hy i, hy j] at h3
      exact h3

/-- an order-pattern property is counted by a sum of binomials -/
theorem pattern_count (m N : ℕ) (Q : (Fin m → ℕ) → Prop) [DecidablePred Q]
    (hQ : ∀ x y : Fin m → ℕ, (∀ i j, x i < x j ↔ y i < y j) → (Q x ↔ Q y)) :
    (univ.filter fun x : Fin m → Fin N => Q (fun i => (x i).val)).card =
      ∑ k ∈ range (N + 1), N.choose k * cnt m Q k := by
  have h1 := Finset.card_eq_sum_card_fiberwise (f := fun x : Fin m → Fin N => univ.image x)
    (s := univ.filter fun x : Fin m → Fin N => Q (fun i => (x i).val))
    (t := (univ : Finset (Fin N)).powerset)
    (fun x _ => Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.subset_univ _)))
  rw [h1]
  have h2 : ∀ S ∈ (univ : Finset (Fin N)).powerset,
      ((univ.filter fun x : Fin m → Fin N => Q (fun i => (x i).val)).filter
        fun x => univ.image x = S).card = cnt m Q S.card :=
    fun S _ => (fib m N Q hQ S).symm
  rw [Finset.sum_congr rfl h2, Finset.sum_powerset_apply_card]
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem cnt_zero (m : ℕ) (Q : (Fin m → ℕ) → Prop) [DecidablePred Q] (k : ℕ) (hk : m < k) :
    cnt m Q k = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro y - ⟨hs, -⟩
  have h := Fintype.card_le_of_surjective y hs
  simp only [Fintype.card_fin] at h
  omega


/-- the pattern condition, written out -/
def Q (x : Fin 6 → ℕ) : Prop :=
  ¬(x 0 < x 1 ∧ x 2 < x 1) ∧ ¬(x 1 < x 2 ∧ x 3 < x 2) ∧ ¬(x 2 < x 3 ∧ x 4 < x 3) ∧ ¬(x 3 < x 4 ∧ x 5 < x 4)

instance : DecidablePred Q := fun x => by unfold Q; infer_instance

theorem hQ (x y : Fin 6 → ℕ) (h : ∀ i j, x i < x j ↔ y i < y j) : Q x ↔ Q y := by
  unfold Q
  rw [h 0 1, h 2 1, h 1 2, h 3 2, h 2 3, h 4 3, h 3 4, h 5 4]

theorem tri (x : Fin 6 → ℕ) (a b c : Fin 6) (hab : a.val + 1 = b.val)
    (hbc : b.val + 1 = c.val) (i j k : Fin 6) (hi : i.val = a.val) (hij : i.val + 1 = j.val)
    (hjk : j.val + 1 = k.val) (h : ¬(x a < x b ∧ x c < x b)) : ¬(x i < x j ∧ x k < x j) := by
  have ei : i = a := Fin.ext hi
  have ej : j = b := Fin.ext (by omega)
  have ek : k = c := Fin.ext (by omega)
  rw [ei, ej, ek]; exact h

theorem char (n : ℕ) (x : Fin 6 → Fin (n + 1)) :
    (∀ i j k : Fin 6, i.val + 1 = j.val → j.val + 1 = k.val → ¬(x i < x j ∧ x k < x j)) ↔
      Q (fun i => (x i).val) := by
  constructor
  · intro h
    exact ⟨h 0 1 2 rfl rfl, h 1 2 3 rfl rfl, h 2 3 4 rfl rfl, h 3 4 5 rfl rfl⟩
  · rintro ⟨h0, h1, h2, h3⟩ i j k hij hjk
    have hk := k.isLt
    have hi3 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases hi3 with h | h | h | h
    · exact tri (fun i => (x i).val) 0 1 2 rfl rfl i j k h hij hjk h0
    · exact tri (fun i => (x i).val) 1 2 3 rfl rfl i j k h hij hjk h1
    · exact tri (fun i => (x i).val) 2 3 4 rfl rfl i j k h hij hjk h2
    · exact tri (fun i => (x i).val) 3 4 5 rfl rfl i j k h hij hjk h3

theorem c0 : cnt 6 Q 0 = 0 := by decide +kernel
theorem c1 : cnt 6 Q 1 = 1 := by decide +kernel
theorem c2 : cnt 6 Q 2 = 35 := by decide +kernel
theorem c3 : cnt 6 Q 3 = 184 := by decide +kernel
theorem c4 : cnt 6 Q 4 = 318 := by decide +kernel
theorem c5 : cnt 6 Q 5 = 200 := by decide +kernel
theorem c6 : cnt 6 Q 6 = 32 := by decide +kernel

theorem a_sum (n : ℕ) : Mine.S_oeis_a200889.a n =
    (n + 1).choose 1 * 1 + (n + 1).choose 2 * 35 + (n + 1).choose 3 * 184 + (n + 1).choose 4 * 318 + (n + 1).choose 5 * 200 + (n + 1).choose 6 * 32 := by
  have h : Mine.S_oeis_a200889.a n =
      (univ.filter fun x : Fin 6 → Fin (n + 1) => Q (fun i => (x i).val)).card := by
    unfold Mine.S_oeis_a200889.a
    exact congrArg Finset.card (Finset.filter_congr (fun x _ => char n x))
  rw [h, pattern_count 6 (n + 1) Q hQ]
  have e1 : ∑ k ∈ range (n + 1 + 1), (n + 1).choose k * cnt 6 Q k =
      ∑ k ∈ range (n + 9), (n + 1).choose k * cnt 6 Q k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => ?_)
    have hk' : n + 1 < k := by
      have := mt Finset.mem_range.2 hk
      omega
    rw [Nat.choose_eq_zero_of_lt hk', Nat.zero_mul]
  have e2 : ∑ k ∈ range 7, (n + 1).choose k * cnt 6 Q k =
      ∑ k ∈ range (n + 9), (n + 1).choose k * cnt 6 Q k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => ?_)
    have hk' : 6 < k := by
      have := mt Finset.mem_range.2 hk
      omega
    rw [cnt_zero 6 Q k hk', Nat.mul_zero]
  rw [e1, ← e2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6]
  ring

theorem ch1 (N : ℕ) : (1 : ℤ) * (N.choose 1 : ℤ) = N := by
  rw [Nat.choose_one_right, one_mul]

theorem ch2 (N : ℕ) : 2 * (N.choose 2 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 2 = N.choose 1 + N.choose 2 := Nat.choose_succ_succ' N 1
    have h1 := ch1 N
    rw [e]
    push_cast
    linarith

theorem ch3 (N : ℕ) : 6 * (N.choose 3 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 3 = N.choose 2 + N.choose 3 := Nat.choose_succ_succ' N 2
    have h1 := ch2 N
    rw [e]
    push_cast
    linarith

theorem ch4 (N : ℕ) : 24 * (N.choose 4 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 4 = N.choose 3 + N.choose 4 := Nat.choose_succ_succ' N 3
    have h1 := ch3 N
    rw [e]
    push_cast
    linarith

theorem ch5 (N : ℕ) : 120 * (N.choose 5 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) * ((N : ℤ) - 4) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 5 = N.choose 4 + N.choose 5 := Nat.choose_succ_succ' N 4
    have h1 := ch4 N
    rw [e]
    push_cast
    linarith

theorem ch6 (N : ℕ) : 720 * (N.choose 6 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) * ((N : ℤ) - 4) * ((N : ℤ) - 5) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 6 = N.choose 5 + N.choose 6 := Nat.choose_succ_succ' N 5
    have h1 := ch5 N
    rw [e]
    push_cast
    linarith

theorem hF (n : ℕ) : 720 * (Mine.S_oeis_a200889.a n : ℤ) =
    720 * (((n : ℤ) + 1)) + 12600 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1)) + 22080 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2)) + 9540 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3)) + 1200 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4)) + 32 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5)) := by
  have ha : (Mine.S_oeis_a200889.a n : ℤ) =
      ((n + 1).choose 1 : ℤ) * 1 + ((n + 1).choose 2 : ℤ) * 35 + ((n + 1).choose 3 : ℤ) * 184 + ((n + 1).choose 4 : ℤ) * 318 + ((n + 1).choose 5 : ℤ) * 200 + ((n + 1).choose 6 : ℤ) * 32 := by
    rw [a_sum]
    push_cast
    ring
  have h1 : 1 * ((n + 1).choose 1 : ℤ) = ((n : ℤ) + 1) := by
    have := ch1 (n + 1)
    push_cast at this
    linear_combination this
  have h2 : 2 * ((n + 1).choose 2 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) := by
    have := ch2 (n + 1)
    push_cast at this
    linear_combination this
  have h3 : 6 * ((n + 1).choose 3 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) := by
    have := ch3 (n + 1)
    push_cast at this
    linear_combination this
  have h4 : 24 * ((n + 1).choose 4 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) := by
    have := ch4 (n + 1)
    push_cast at this
    linear_combination this
  have h5 : 120 * ((n + 1).choose 5 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) := by
    have := ch5 (n + 1)
    push_cast at this
    linear_combination this
  have h6 : 720 * ((n + 1).choose 6 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) := by
    have := ch6 (n + 1)
    push_cast at this
    linear_combination this
  linear_combination 720 * ha + 720 * h1 + 12600 * h2 + 22080 * h3 + 9540 * h4 + 1200 * h5 + 32 * h6

theorem a_val (n : ℕ) (v : ℤ)
    (h : 720 * (((n : ℤ) + 1)) + 12600 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1)) + 22080 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2)) + 9540 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3)) + 1200 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4)) + 32 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5)) = 720 * v) :
    (Mine.S_oeis_a200889.a n : ℤ) = v := by
  have := hF n
  linarith

/-- the coefficients of the entry's generating function (offset 1) -/
def b (n : ℕ) : ℤ := if n = 0 then (0 : ℤ) else (Mine.S_oeis_a200889.a n : ℤ)

end A200889

theorem Mine.sol : Mine.S_oeis_a200889.MainProp := by
  unfold Mine.S_oeis_a200889.MainProp
  have hrec : ∀ n : ℕ, 7 < n →
      (Mine.S_oeis_a200889.a n : ℤ) = 7 * Mine.S_oeis_a200889.a (n - 1) - 21 * Mine.S_oeis_a200889.a (n - 2) + 35 * Mine.S_oeis_a200889.a (n - 3) - 35 * Mine.S_oeis_a200889.a (n - 4) + 21 * Mine.S_oeis_a200889.a (n - 5) - 7 * Mine.S_oeis_a200889.a (n - 6) + Mine.S_oeis_a200889.a (n - 7) := by
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 8 := ⟨n - 8, by omega⟩
    have e1 : j + 8 - 1 = j + 7 := by omega
    have e2 : j + 8 - 2 = j + 6 := by omega
    have e3 : j + 8 - 3 = j + 5 := by omega
    have e4 : j + 8 - 4 = j + 4 := by omega
    have e5 : j + 8 - 5 = j + 3 := by omega
    have e6 : j + 8 - 6 = j + 2 := by omega
    have e7 : j + 8 - 7 = j + 1 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7]
    have g0 := A200889.hF (j + 8)
    have g1 := A200889.hF (j + 7)
    have g2 := A200889.hF (j + 6)
    have g3 := A200889.hF (j + 5)
    have g4 := A200889.hF (j + 4)
    have g5 := A200889.hF (j + 3)
    have g6 := A200889.hF (j + 2)
    have g7 := A200889.hF (j + 1)
    push_cast at g0 g1 g2 g3 g4 g5 g6 g7
    have keyF : 720 * (Mine.S_oeis_a200889.a (j + 8) : ℤ) =
        720 * (7 * (Mine.S_oeis_a200889.a (j + 7) : ℤ) - 21 * (Mine.S_oeis_a200889.a (j + 6) : ℤ) + 35 * (Mine.S_oeis_a200889.a (j + 5) : ℤ) - 35 * (Mine.S_oeis_a200889.a (j + 4) : ℤ) + 21 * (Mine.S_oeis_a200889.a (j + 3) : ℤ) - 7 * (Mine.S_oeis_a200889.a (j + 2) : ℤ) + (Mine.S_oeis_a200889.a (j + 1) : ℤ)) := by
      linear_combination g0 - 7 * g1 + 21 * g2 - 35 * g3 + 35 * g4 - 21 * g5 + 7 * g6 - g7
    linarith
  have hcf : ∀ n : ℕ, 720 * (Mine.S_oeis_a200889.a n : ℤ) =
      32 * (n : ℤ) ^ 6 + 912 * (n : ℤ) ^ 5 + 4340 * (n : ℤ) ^ 4 + 8520 * (n : ℤ) ^ 3 + 8228 * (n : ℤ) ^ 2 + 3888 * (n : ℤ) + 720 := by
    intro n
    linear_combination A200889.hF n
  refine ⟨hcf, hrec, ?_⟩
  have v1 : (Mine.S_oeis_a200889.a 1 : ℤ) = 37 := A200889.a_val 1 37 (by norm_num)
  have v2 : (Mine.S_oeis_a200889.a 2 : ℤ) = 292 := A200889.a_val 2 292 (by norm_num)
  have v3 : (Mine.S_oeis_a200889.a 3 : ℤ) = 1268 := A200889.a_val 3 1268 (by norm_num)
  have v4 : (Mine.S_oeis_a200889.a 4 : ℤ) = 3985 := A200889.a_val 4 3985 (by norm_num)
  have v5 : (Mine.S_oeis_a200889.a 5 : ℤ) = 10213 := A200889.a_val 5 10213 (by norm_num)
  have v6 : (Mine.S_oeis_a200889.a 6 : ℤ) = 22736 := A200889.a_val 6 22736 (by norm_num)
  have v7 : (Mine.S_oeis_a200889.a 7 : ℤ) = 45648 := A200889.a_val 7 45648 (by norm_num)
  have hb : ∀ m : ℕ, 0 < m → A200889.b m = (Mine.S_oeis_a200889.a m : ℤ) :=
    fun m hm => if_neg (by omega)
  have key : ∀ n : ℕ, A200889.b n
      - 7 * (if 1 ≤ n then A200889.b (n - 1) else 0)
      + 21 * (if 2 ≤ n then A200889.b (n - 2) else 0)
      - 35 * (if 3 ≤ n then A200889.b (n - 3) else 0)
      + 35 * (if 4 ≤ n then A200889.b (n - 4) else 0)
      - 21 * (if 5 ≤ n then A200889.b (n - 5) else 0)
      + 7 * (if 6 ≤ n then A200889.b (n - 6) else 0)
      - (if 7 ≤ n then A200889.b (n - 7) else 0)
      = 37 * (if n = 1 then 1 else 0) + 33 * (if n = 2 then 1 else 0) + (if n = 3 then 1 else 0) - 54 * (if n = 4 then 1 else 0) + 21 * (if n = 5 then 1 else 0) - 7 * (if n = 6 then 1 else 0) + (if n = 7 then 1 else 0) := by
    intro n
    by_cases hn : n < 8
    · interval_cases n <;> simp [A200889.b, v1, v2, v3, v4, v5, v6, v7]
    · have h := hrec n (by omega)
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        hb n (by omega), hb (n - 1) (by omega), hb (n - 2) (by omega), hb (n - 3) (by omega), hb (n - 4) (by omega), hb (n - 5) (by omega), hb (n - 6) (by omega), hb (n - 7) (by omega), h]
      ring
  have k7 : (PowerSeries.C (7 : ℤ)) = 7 := map_ofNat _ 7
  have k21 : (PowerSeries.C (21 : ℤ)) = 21 := map_ofNat _ 21
  have k33 : (PowerSeries.C (33 : ℤ)) = 33 := map_ofNat _ 33
  have k35 : (PowerSeries.C (35 : ℤ)) = 35 := map_ofNat _ 35
  have k37 : (PowerSeries.C (37 : ℤ)) = 37 := map_ofNat _ 37
  have k54 : (PowerSeries.C (54 : ℤ)) = 54 := map_ofNat _ 54
  show (1 - PowerSeries.X) ^ 7 * PowerSeries.mk A200889.b =
      PowerSeries.X * (37 + 33 * PowerSeries.X + PowerSeries.X ^ 2 - 54 * PowerSeries.X ^ 3 + 21 * PowerSeries.X ^ 4 - 7 * PowerSeries.X ^ 5 + PowerSeries.X ^ 6)
  have el : (1 - PowerSeries.X) ^ 7 * PowerSeries.mk A200889.b
      = PowerSeries.mk A200889.b
        - PowerSeries.C (7 : ℤ) * (PowerSeries.mk A200889.b * PowerSeries.X ^ 1)
        + PowerSeries.C (21 : ℤ) * (PowerSeries.mk A200889.b * PowerSeries.X ^ 2)
        - PowerSeries.C (35 : ℤ) * (PowerSeries.mk A200889.b * PowerSeries.X ^ 3)
        + PowerSeries.C (35 : ℤ) * (PowerSeries.mk A200889.b * PowerSeries.X ^ 4)
        - PowerSeries.C (21 : ℤ) * (PowerSeries.mk A200889.b * PowerSeries.X ^ 5)
        + PowerSeries.C (7 : ℤ) * (PowerSeries.mk A200889.b * PowerSeries.X ^ 6)
        - PowerSeries.mk A200889.b * PowerSeries.X ^ 7 := by
    rw [k7, k21, k35]
    ring
  have er : (PowerSeries.X : PowerSeries ℤ) * (37 + 33 * PowerSeries.X + PowerSeries.X ^ 2 - 54 * PowerSeries.X ^ 3 + 21 * PowerSeries.X ^ 4 - 7 * PowerSeries.X ^ 5 + PowerSeries.X ^ 6)
      = PowerSeries.C (37 : ℤ) * PowerSeries.X ^ 1 + PowerSeries.C (33 : ℤ) * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 - PowerSeries.C (54 : ℤ) * PowerSeries.X ^ 4 + PowerSeries.C (21 : ℤ) * PowerSeries.X ^ 5 - PowerSeries.C (7 : ℤ) * PowerSeries.X ^ 6 + PowerSeries.X ^ 7 := by
    rw [k7, k21, k33, k37, k54]
    ring
  rw [el, er]
  ext n
  have hC : ∀ (k : ℕ) (c : ℤ) (m : ℕ),
      (if k ≤ m then (if m - k = 0 then c else 0) else 0) = c * (if m = k then 1 else 0) := by
    intro k c m
    split_ifs <;> omega
  simp only [map_add, map_sub, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, PowerSeries.coeff_C, hC]
  exact key n


theorem Mine.bridge (n : ℕ) (hn : n ≠ 0) : OMA.S_oeis_a200889.a n = Mine.S_oeis_a200889.a n := by
  unfold OMA.S_oeis_a200889.a Mine.S_oeis_a200889.a
  rw [if_neg hn]
  refine Fintype.card_of_subtype _ (fun x => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, OMA.S_oeis_a200889.isValid]
  constructor
  · intro h i
    exact h _ _ _ rfl rfl
  · intro h i j k hij hjk
    have h1 : i.val + 1 < 6 := by omega
    have h2 : i.val + 2 < 6 := by omega
    have ej : j = ⟨i.val + 1, h1⟩ := Fin.ext (by simp only []; omega)
    have ek : k = ⟨i.val + 2, h2⟩ := Fin.ext (by simp only []; omega)
    subst ej
    subst ek
    exact h ⟨i.val, by omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a200889.main := by
  have hm : Mine.S_oeis_a200889.MainProp := Mine.sol
  unfold Mine.S_oeis_a200889.MainProp at hm
  obtain ⟨hcf, hrec, hgf⟩ := hm
  have e : ∀ k : ℕ, k ≠ 0 → (OMA.S_oeis_a200889.a k : ℤ) = (Mine.S_oeis_a200889.a k : ℤ) := fun k hk => by rw [Mine.bridge k hk]
  have hmk : PowerSeries.map (Int.castRingHom ℚ)
      (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (Mine.S_oeis_a200889.a n : ℤ)) =
      PowerSeries.mk fun n => (OMA.S_oeis_a200889.a n : ℚ) := by
    ext n
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    by_cases hn : n = 0
    · subst hn
      simp [OMA.S_oeis_a200889.a]
    · rw [if_neg hn, Mine.bridge n hn]
      simp
  have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hgf
  simp only [map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, PowerSeries.map_X, hmk] at h
  refine ⟨by linear_combination h, ?_⟩
  · intro n hn
    rw [e n (by omega), e (n - 1) (by omega), e (n - 2) (by omega), e (n - 3) (by omega), e (n - 4) (by omega), e (n - 5) (by omega), e (n - 6) (by omega), e (n - 7) (by omega)]
    exact hrec n hn
