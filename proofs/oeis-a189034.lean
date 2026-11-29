import OMAStatements.S_oeis_a189034
import Mathlib.Data.Nat.Fib.Zeckendorf
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Proof of OEIS A189034

We prove that the parity of the number of terms in the Zeckendorf representation of `n - 1`
(`zpar (n - 1)`) satisfies the Wythoff recurrence rules `s 1 = 0`, `s (p k) = s k`, and
`s (q k) = 1 - s k` for all `k ≥ 1`, and is the unique sequence on `ℕ` (for `n ≥ 1`) doing so.

The proof uses the exact Binet error identity `(Nat.fib (i + 1) : ℝ) - φ * (Nat.fib i : ℝ) = ψ ^ i`,
telescoping upper and lower bounds on sums of `ψ ^ i` over strictly increasing indices `≥ 2`,
and the resulting Zeckendorf shift formulas for `p k - 1` and `q k - 1`.
-/

namespace OEISA189034Proof

open OMA.S_oeis_a189034 Real

private lemma fib_shift_sub_mul_goldenRatio (i : ℕ) :
    (Nat.fib (i + 1) : ℝ) - goldenRatio * (Nat.fib i : ℝ) = goldenConj ^ i := by
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.reduceAdd, Nat.fib_two, Nat.fib_one, Nat.cast_one, mul_one, pow_one]
    exact one_sub_goldenConj
  | more n ih0 ih1 =>
    have h1 : (Nat.fib (n + 3) : ℝ) = (Nat.fib (n + 1) : ℝ) + (Nat.fib (n + 2) : ℝ) := by
      exact_mod_cast Nat.fib_add_two (n := n + 1)
    have h2 : (Nat.fib (n + 2) : ℝ) = (Nat.fib n : ℝ) + (Nat.fib (n + 1) : ℝ) := by
      exact_mod_cast Nat.fib_add_two (n := n)
    have hsq : goldenConj ^ 2 = goldenConj + 1 := goldenConj_sq
    calc
      (Nat.fib (n + 3) : ℝ) - goldenRatio * (Nat.fib (n + 2) : ℝ)
          = ((Nat.fib (n + 1) : ℝ) - goldenRatio * (Nat.fib n : ℝ)) +
            ((Nat.fib (n + 2) : ℝ) - goldenRatio * (Nat.fib (n + 1) : ℝ)) := by
              rw [h1, h2]; ring
      _ = goldenConj ^ n + goldenConj ^ (n + 1) := by rw [ih0, ih1]
      _ = goldenConj ^ n * (goldenConj + 1) := by ring
      _ = goldenConj ^ n * goldenConj ^ 2 := by rw [hsq]
      _ = goldenConj ^ (n + 2) := by ring

private lemma goldenConj_pow_pos_of_even {n : ℕ} (hn : Even n) : 0 < goldenConj ^ n := by
  rcases hn with ⟨k, rfl⟩
  rw [← two_mul, pow_mul]
  have hsq : 0 < goldenConj ^ 2 := sq_pos_of_ne_zero goldenConj_ne_zero
  positivity

private lemma goldenConj_pow_neg_of_odd {n : ℕ} (hn : Odd n) : goldenConj ^ n < 0 := by
  rcases hn with ⟨k, rfl⟩
  rw [pow_succ]
  have hpos : 0 < goldenConj ^ (2 * k) := goldenConj_pow_pos_of_even ⟨k, by ring⟩
  exact mul_neg_of_pos_of_neg hpos goldenConj_neg

private lemma goldenConj_sq_lt_one : goldenConj ^ 2 < 1 := by
  have h1 : -1 < goldenConj := neg_one_lt_goldenConj
  have h2 : goldenConj < 0 := goldenConj_neg
  nlinarith

private noncomputable def upperBound (m : ℕ) : ℝ :=
  if Even m then -goldenConj ^ (m - 1) else -goldenConj ^ m

private noncomputable def lowerBound (m : ℕ) : ℝ :=
  if Even m then -goldenConj ^ m else -goldenConj ^ (m - 1)

private lemma upperBound_pos {m : ℕ} (hm : 1 ≤ m) : 0 < upperBound m := by
  unfold upperBound
  split_ifs with he
  · have ho : Odd (m - 1) := by
      rcases he with ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      omega
    linarith [goldenConj_pow_neg_of_odd ho]
  · have ho : Odd m := Nat.not_even_iff_odd.mp he
    linarith [goldenConj_pow_neg_of_odd ho]

private lemma lowerBound_neg {m : ℕ} (hm : 1 ≤ m) : lowerBound m < 0 := by
  unfold lowerBound
  split_ifs with he
  · linarith [goldenConj_pow_pos_of_even he]
  · have he' : Even (m - 1) := by
      have ho : Odd m := Nat.not_even_iff_odd.mp he
      rcases ho with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    linarith [goldenConj_pow_pos_of_even he']

private lemma upperBound_succ_le {m : ℕ} (hm : 1 ≤ m) : upperBound (m + 1) ≤ upperBound m := by
  unfold upperBound
  by_cases he : Even m
  · have hno : ¬ Even (m + 1) := by
      rcases he with ⟨k, hk⟩
      rintro ⟨j, hj⟩
      omega
    rw [if_pos he, if_neg hno]
    have hpow : goldenConj ^ (m + 1) = goldenConj ^ (m - 1) * goldenConj ^ 2 := by
      have : m + 1 = (m - 1) + 2 := by omega
      rw [this, pow_add]
    have hneg : goldenConj ^ (m - 1) < 0 := by
      apply goldenConj_pow_neg_of_odd
      rcases he with ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
    have hsq := goldenConj_sq_lt_one
    rw [hpow]
    nlinarith
  · have he1 : Even (m + 1) := by
      have ho : Odd m := Nat.not_even_iff_odd.mp he
      rcases ho with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    rw [if_neg he, if_pos he1]
    simp

private lemma upperBound_antitone {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    upperBound n ≤ upperBound m := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih => exact (upperBound_succ_le (hm.trans hmk)).trans ih

private lemma lowerBound_le_succ {m : ℕ} (hm : 1 ≤ m) : lowerBound m ≤ lowerBound (m + 1) := by
  unfold lowerBound
  by_cases he : Even m
  · have hno : ¬ Even (m + 1) := by
      rcases he with ⟨k, hk⟩
      rintro ⟨j, hj⟩
      omega
    rw [if_pos he, if_neg hno]
    simp
  · have he1 : Even (m + 1) := by
      have ho : Odd m := Nat.not_even_iff_odd.mp he
      rcases ho with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    rw [if_neg he, if_pos he1]
    have hpow : goldenConj ^ (m + 1) = goldenConj ^ (m - 1) * goldenConj ^ 2 := by
      have : m + 1 = (m - 1) + 2 := by omega
      rw [this, pow_add]
    have hpos : 0 < goldenConj ^ (m - 1) := by
      apply goldenConj_pow_pos_of_even
      have ho : Odd m := Nat.not_even_iff_odd.mp he
      rcases ho with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have hsq := goldenConj_sq_lt_one
    rw [hpow]
    nlinarith

private lemma lowerBound_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    lowerBound m ≤ lowerBound n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih => exact ih.trans (lowerBound_le_succ (hm.trans hmk))

private lemma goldenConj_pow_sub_succ {a : ℕ} (ha : 1 ≤ a) :
    goldenConj ^ a - goldenConj ^ (a + 1) = -goldenConj ^ (a - 1) := by
  have ha' : a = (a - 1) + 1 := by omega
  have hsq : goldenConj ^ 2 = goldenConj + 1 := goldenConj_sq
  conv_lhs => rw [ha']
  calc
    goldenConj ^ (a - 1 + 1) - goldenConj ^ (a - 1 + 1 + 1)
        = goldenConj ^ (a - 1) * (goldenConj - goldenConj ^ 2) := by ring
    _ = goldenConj ^ (a - 1) * (-1) := by rw [hsq]; ring
    _ = -goldenConj ^ (a - 1) := by ring

private lemma sum_goldenConj_pow_lt_upperBound :
    ∀ (l : List ℕ) (m : ℕ), 1 ≤ m → l.Pairwise (· < ·) → (∀ x ∈ l, m ≤ x) →
      (l.map (fun i => goldenConj ^ i)).sum < upperBound m
  | [], m, hm, _, _ => by
    simpa using upperBound_pos hm
  | a :: t, m, hm, hp, hmem => by
    rw [List.pairwise_cons] at hp
    have ha : m ≤ a := hmem a (by simp)
    have ht_mem : ∀ x ∈ t, a + 1 ≤ x := fun x hx => hp.1 x hx
    have ih := sum_goldenConj_pow_lt_upperBound t (a + 1) (by omega) hp.2 ht_mem
    have hstep : goldenConj ^ a + upperBound (a + 1) ≤ upperBound a := by
      unfold upperBound
      by_cases he : Even a
      · have hno : ¬ Even (a + 1) := by
          rcases he with ⟨k, hk⟩
          rintro ⟨j, hj⟩
          omega
        rw [if_neg hno, if_pos he]
        linarith [goldenConj_pow_sub_succ (by omega : 1 ≤ a)]
      · have he1 : Even (a + 1) := by
          have ho : Odd a := Nat.not_even_iff_odd.mp he
          rcases ho with ⟨k, hk⟩
          exact ⟨k + 1, by omega⟩
        rw [if_pos he1, if_neg he]
        simp only [Nat.add_sub_cancel]
        have hpos : 0 < -goldenConj ^ a := by
          linarith [goldenConj_pow_neg_of_odd (Nat.not_even_iff_odd.mp he)]
        linarith
    have hanti : upperBound a ≤ upperBound m := upperBound_antitone hm ha
    simp only [List.map_cons, List.sum_cons]
    linarith

private lemma lowerBound_lt_sum_goldenConj_pow :
    ∀ (l : List ℕ) (m : ℕ), 1 ≤ m → l.Pairwise (· < ·) → (∀ x ∈ l, m ≤ x) →
      lowerBound m < (l.map (fun i => goldenConj ^ i)).sum
  | [], m, hm, _, _ => by
    simpa using lowerBound_neg hm
  | a :: t, m, hm, hp, hmem => by
    rw [List.pairwise_cons] at hp
    have ha : m ≤ a := hmem a (by simp)
    have ht_mem : ∀ x ∈ t, a + 1 ≤ x := fun x hx => hp.1 x hx
    have ih := lowerBound_lt_sum_goldenConj_pow t (a + 1) (by omega) hp.2 ht_mem
    have hstep : lowerBound a ≤ goldenConj ^ a + lowerBound (a + 1) := by
      unfold lowerBound
      by_cases he : Even a
      · have hno : ¬ Even (a + 1) := by
          rcases he with ⟨k, hk⟩
          rintro ⟨j, hj⟩
          omega
        rw [if_neg hno, if_pos he]
        simp only [Nat.add_sub_cancel]
        have hneg : -goldenConj ^ a < 0 := by
          linarith [goldenConj_pow_pos_of_even he]
        linarith
      · have he1 : Even (a + 1) := by
          have ho : Odd a := Nat.not_even_iff_odd.mp he
          rcases ho with ⟨k, hk⟩
          exact ⟨k + 1, by omega⟩
        rw [if_pos he1, if_neg he]
        linarith [goldenConj_pow_sub_succ (by omega : 1 ≤ a)]
    have hmono : lowerBound m ≤ lowerBound a := lowerBound_mono hm ha
    simp only [List.map_cons, List.sum_cons]
    linarith

private lemma isZeckendorfRep_pairwise_gt {l : List ℕ} (hl : l.IsZeckendorfRep) :
    l.Pairwise (fun a b => b + 2 ≤ a) ∧ ∀ x ∈ l, 2 ≤ x := by
  have htrans : IsTrans ℕ (fun a b => b + 2 ≤ a) :=
    ⟨fun _ _ _ h1 h2 => by omega⟩
  have hp : (l ++ [0]).Pairwise (fun a b => b + 2 ≤ a) :=
    List.isChain_iff_pairwise.mp hl
  rw [List.pairwise_append] at hp
  refine ⟨hp.1, fun x hx => ?_⟩
  have := hp.2.2 x hx 0 (by simp)
  omega

private lemma sum_goldenConj_pow_bounds {l : List ℕ} (hl : l.IsZeckendorfRep) :
    -goldenConj ^ 2 < (l.map (fun i => goldenConj ^ i)).sum ∧
      (l.map (fun i => goldenConj ^ i)).sum < -goldenConj := by
  have ⟨hp, hge⟩ := isZeckendorfRep_pairwise_gt hl
  have hrev_p : l.reverse.Pairwise (· < ·) := by
    rw [List.pairwise_reverse]
    exact hp.imp (fun h => by omega)
  have hrev_ge : ∀ x ∈ l.reverse, 2 ≤ x := fun x hx => hge x (List.mem_reverse.mp hx)
  have hsum : (l.reverse.map (fun i => goldenConj ^ i)).sum =
      (l.map (fun i => goldenConj ^ i)).sum := by
    rw [List.map_reverse, List.sum_reverse]
  have hu := sum_goldenConj_pow_lt_upperBound l.reverse 2 (by omega) hrev_p hrev_ge
  have hl' := lowerBound_lt_sum_goldenConj_pow l.reverse 2 (by omega) hrev_p hrev_ge
  rw [hsum] at hu hl'
  have hu2 : upperBound 2 = -goldenConj := by
    simp [upperBound]
  have hl2 : lowerBound 2 = -goldenConj ^ 2 := by
    simp [lowerBound]
  rw [hu2] at hu
  rw [hl2] at hl'
  exact ⟨hl', hu⟩

private lemma p_eq_shift_sum {k : ℕ} (hk : 1 ≤ k) :
    p k = ((Nat.zeckendorf (k - 1)).map (fun i => Nat.fib (i + 1))).sum + 1 := by
  set L := Nat.zeckendorf (k - 1)
  set M := (L.map (fun i => Nat.fib (i + 1))).sum
  have hL : L.IsZeckendorfRep := Nat.isZeckendorfRep_zeckendorf (k - 1)
  have hsum_k : (L.map Nat.fib).sum = k - 1 := Nat.sum_zeckendorf_fib (k - 1)
  have hdiff : (M : ℝ) - goldenRatio * ((k - 1 : ℕ) : ℝ) =
      (L.map (fun i => goldenConj ^ i)).sum := by
    have hM : (M : ℝ) = (L.map (fun i => (Nat.fib (i + 1) : ℝ))).sum := by
      simp [M, Function.comp_def]
    have hK : ((k - 1 : ℕ) : ℝ) = (L.map (fun i => (Nat.fib i : ℝ))).sum := by
      rw [← hsum_k]
      simp [Function.comp_def]
    rw [hM, hK]
    clear hM hK hsum_k hL M
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have hfib := fib_shift_sub_mul_goldenRatio a
      linarith
  have ⟨hlo, hhi⟩ := sum_goldenConj_pow_bounds hL
  rw [← hdiff] at hlo hhi
  have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
    have : k = (k - 1) + 1 := by omega
    exact_mod_cast this
  have hphi_psi : goldenRatio - 1 = -goldenConj := by
    linarith [goldenRatio_add_goldenConj]
  have hpsi_sq : goldenConj ^ 2 = goldenConj + 1 := goldenConj_sq
  have h1 : ((M + 1 : ℕ) : ℝ) ≤ (k : ℝ) * goldenRatio := by
    push_cast
    rw [hk_cast]
    nlinarith
  have h2 : (k : ℝ) * goldenRatio < ((M + 1 : ℕ) : ℝ) + 1 := by
    push_cast
    rw [hk_cast]
    nlinarith
  have hnonneg : 0 ≤ (k : ℝ) * goldenRatio :=
    mul_nonneg (Nat.cast_nonneg k) (le_of_lt goldenRatio_pos)
  exact (Nat.floor_eq_iff hnonneg).mpr ⟨h1, h2⟩

private lemma isZeckendorfRep_map_add_one {l : List ℕ} (hl : l.IsZeckendorfRep) :
    (l.map (· + 1)).IsZeckendorfRep := by
  have ⟨hp, hge⟩ := isZeckendorfRep_pairwise_gt hl
  have htrans : IsTrans ℕ (fun a b => b + 2 ≤ a) :=
    ⟨fun _ _ _ h1 h2 => by omega⟩
  rw [List.IsZeckendorfRep, List.isChain_iff_pairwise, List.pairwise_append]
  refine ⟨?_, by simp, ?_⟩
  · rw [List.pairwise_map]
    exact hp.imp (fun h => by omega)
  · intro x hx y hy
    simp only [List.mem_map] at hx
    simp only [List.mem_singleton] at hy
    rcases hx with ⟨a, ha, rfl⟩
    subst hy
    have := hge a ha
    omega

private lemma isZeckendorfRep_map_add_two_append_two {l : List ℕ} (hl : l.IsZeckendorfRep) :
    (l.map (· + 2) ++ [2]).IsZeckendorfRep := by
  have ⟨hp, hge⟩ := isZeckendorfRep_pairwise_gt hl
  have htrans : IsTrans ℕ (fun a b => b + 2 ≤ a) :=
    ⟨fun _ _ _ h1 h2 => by omega⟩
  rw [List.IsZeckendorfRep, List.isChain_iff_pairwise, List.append_assoc, List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact hp.imp (fun h => by omega)
  · decide
  · intro x hx y hy
    simp only [List.mem_map] at hx
    rcases hx with ⟨a, ha, rfl⟩
    have ha2 := hge a ha
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with rfl | rfl <;> omega

private lemma zeckendorf_p_sub_one {k : ℕ} (hk : 1 ≤ k) :
    Nat.zeckendorf (p k - 1) = (Nat.zeckendorf (k - 1)).map (· + 1) := by
  have hp := p_eq_shift_sum hk
  have hsub : p k - 1 = (((Nat.zeckendorf (k - 1)).map (· + 1)).map Nat.fib).sum := by
    rw [hp, Nat.add_sub_cancel, List.map_map]
    rfl
  rw [hsub]
  exact Nat.zeckendorf_sum_fib (isZeckendorfRep_map_add_one (Nat.isZeckendorfRep_zeckendorf _))

private lemma q_eq_p_add {k : ℕ} : q k = p k + k := by
  unfold q p
  rw [goldenRatio_sq, mul_add, mul_one]
  exact Nat.floor_add_natCast (mul_nonneg (Nat.cast_nonneg k) (le_of_lt goldenRatio_pos)) k

private lemma zeckendorf_q_sub_one {k : ℕ} (hk : 1 ≤ k) :
    Nat.zeckendorf (q k - 1) = (Nat.zeckendorf (k - 1)).map (· + 2) ++ [2] := by
  set L := Nat.zeckendorf (k - 1)
  have hp : p k = (L.map (fun i => Nat.fib (i + 1))).sum + 1 := p_eq_shift_sum hk
  have hsum_k : (L.map Nat.fib).sum = k - 1 := Nat.sum_zeckendorf_fib (k - 1)
  have hsum_add : (L.map (fun i => Nat.fib (i + 2))).sum =
      (L.map (fun i => Nat.fib (i + 1))).sum + (L.map Nat.fib).sum := by
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.fib_add_two]
      omega
  have hsub : q k - 1 = ((L.map (· + 2) ++ [2]).map Nat.fib).sum := by
    rw [q_eq_p_add, hp, List.map_append, List.sum_append, List.map_map]
    simp only [Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.fib_two, add_zero]
    rw [hsum_add, hsum_k]
    omega
  rw [hsub]
  exact Nat.zeckendorf_sum_fib
    (isZeckendorfRep_map_add_two_append_two (Nat.isZeckendorfRep_zeckendorf _))

private lemma zpar_rules : Rules (fun n => zpar (n - 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [zpar]
  · intro k hk
    dsimp only
    unfold zpar
    rw [zeckendorf_p_sub_one hk, List.length_map]
  · intro k hk
    dsimp only
    unfold zpar
    rw [zeckendorf_q_sub_one hk, List.length_append, List.length_map, List.length_singleton]
    omega

private lemma isZeckendorfRep_map_sub_one {l : List ℕ} (hl : l.IsZeckendorfRep)
    (hge3 : ∀ x ∈ l, 3 ≤ x) : (l.map (· - 1)).IsZeckendorfRep := by
  have ⟨hp, _⟩ := isZeckendorfRep_pairwise_gt hl
  have htrans : IsTrans ℕ (fun a b => b + 2 ≤ a) :=
    ⟨fun _ _ _ h1 h2 => by omega⟩
  rw [List.IsZeckendorfRep, List.isChain_iff_pairwise, List.pairwise_append]
  refine ⟨?_, by simp, ?_⟩
  · rw [List.pairwise_map]
    exact hp.imp_of_mem (fun {a b} ha hb hab => by
      have := hge3 a ha
      have := hge3 b hb
      omega)
  · intro x hx y hy
    simp only [List.mem_map] at hx
    simp only [List.mem_singleton] at hy
    rcases hx with ⟨a, ha, rfl⟩
    subst hy
    have := hge3 a ha
    omega

private lemma isZeckendorfRep_map_sub_two {l : List ℕ} (hl : (l ++ [2]).IsZeckendorfRep) :
    (l.map (· - 2)).IsZeckendorfRep ∧ ∀ x ∈ l, 4 ≤ x := by
  have ⟨hp, _⟩ := isZeckendorfRep_pairwise_gt hl
  rw [List.pairwise_append] at hp
  have hge4 : ∀ x ∈ l, 4 ≤ x := fun x hx => by
    have := hp.2.2 x hx 2 (by simp)
    omega
  have htrans : IsTrans ℕ (fun a b => b + 2 ≤ a) :=
    ⟨fun _ _ _ h1 h2 => by omega⟩
  refine ⟨?_, hge4⟩
  rw [List.IsZeckendorfRep, List.isChain_iff_pairwise, List.pairwise_append]
  refine ⟨?_, by simp, ?_⟩
  · rw [List.pairwise_map]
    exact hp.1.imp_of_mem (fun {a b} ha hb hab => by
      have := hge4 a ha
      have := hge4 b hb
      omega)
  · intro x hx y hy
    simp only [List.mem_map] at hx
    simp only [List.mem_singleton] at hy
    rcases hx with ⟨a, ha, rfl⟩
    subst hy
    have := hge4 a ha
    omega

private lemma fib_sub_one_lt {i : ℕ} (hi : 3 ≤ i) : Nat.fib (i - 1) < Nat.fib i := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 3 := ⟨i - 3, by omega⟩
  have h1 : m + 3 - 1 = (m + 1) + 1 := by omega
  have h2 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib ((m + 1) + 1) :=
    Nat.fib_add_two (n := m + 1)
  have hpos : 0 < Nat.fib (m + 1) := Nat.fib_pos.mpr (by omega)
  rw [h1]
  omega

private lemma sum_map_fib_sub_one_lt :
    ∀ {l : List ℕ}, l ≠ [] → (∀ x ∈ l, 3 ≤ x) →
      ((l.map (· - 1)).map Nat.fib).sum < (l.map Nat.fib).sum
  | [], hne, _ => absurd rfl hne
  | [a], _, hge3 => by
    simpa using fib_sub_one_lt (hge3 a (by simp))
  | a :: b :: t, _, hge3 => by
    have ha := fib_sub_one_lt (hge3 a (by simp))
    have ht := sum_map_fib_sub_one_lt (l := b :: t) (by simp) (fun x hx => hge3 x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons] at ht ⊢
    omega

private lemma sum_map_fib_sub_two_le :
    ∀ (l : List ℕ), ((l.map (· - 2)).map Nat.fib).sum ≤ (l.map Nat.fib).sum
  | [] => by simp
  | a :: t => by
    have h1 : Nat.fib (a - 2) ≤ Nat.fib a := Nat.fib_mono (by omega)
    have h2 := sum_map_fib_sub_two_le t
    simp only [List.map_cons, List.sum_cons]
    omega

private lemma rules_unique {s : ℕ → ℕ} (hs : Rules s) :
    ∀ n : ℕ, 1 ≤ n → s n = zpar (n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1
      rw [hs.1]
      simp [zpar]
    · have hn2 : 2 ≤ n := by omega
      set L := Nat.zeckendorf (n - 1) with hL_def
      have hL_rep : L.IsZeckendorfRep := Nat.isZeckendorfRep_zeckendorf (n - 1)
      have hL_sum : (L.map Nat.fib).sum = n - 1 := Nat.sum_zeckendorf_fib (n - 1)
      have hL_ne : L ≠ [] := by
        intro hnil
        rw [hnil] at hL_sum
        simp at hL_sum
        omega
      rcases List.eq_nil_or_concat L with hnil | ⟨init, a, hL_eq⟩
      · exact absurd hnil hL_ne
      · have hL_app : L = init ++ [a] := by simpa using hL_eq
        have ⟨hp, hge⟩ := isZeckendorfRep_pairwise_gt hL_rep
        have ha2 : 2 ≤ a := hge a (by rw [hL_app]; simp)
        by_cases ha_eq : a = 2
        · subst ha_eq
          rw [hL_app] at hL_rep
          have ⟨hinit_rep, hge4⟩ := isZeckendorfRep_map_sub_two hL_rep
          set L0 := init.map (· - 2)
          set k := (L0.map Nat.fib).sum + 1
          have hk1 : 1 ≤ k := by omega
          have hk_lt : k < n := by
            have hle := sum_map_fib_sub_two_le init
            have hinit_sum : (init.map Nat.fib).sum + 1 = n - 1 := by
              rw [hL_app, List.map_append, List.sum_append] at hL_sum
              simpa [Nat.fib_two] using hL_sum
            dsimp only [k, L0]
            omega
          have hzeck_k : Nat.zeckendorf (k - 1) = L0 := by
            simpa [k] using Nat.zeckendorf_sum_fib hinit_rep
          have hqk_zeck : Nat.zeckendorf (q k - 1) = L := by
            rw [zeckendorf_q_sub_one hk1, hzeck_k, hL_app]
            congr 1
            rw [List.map_map]
            simpa [Function.comp_def] using List.map_congr_left (g := id) (l := init)
              (fun x hx => by have := hge4 x hx; dsimp only [id]; omega)
          have hqk_sub : q k - 1 = n - 1 := by
            calc
              q k - 1 = ((Nat.zeckendorf (q k - 1)).map Nat.fib).sum :=
                (Nat.sum_zeckendorf_fib _).symm
              _ = (L.map Nat.fib).sum := by rw [hqk_zeck]
              _ = n - 1 := hL_sum
          have hqk_ge : 1 ≤ q k := by
            rw [q_eq_p_add]
            omega
          have hqk_eq : q k = n := by omega
          have hz : zpar (q k - 1) = 1 - zpar (k - 1) := zpar_rules.2.2 k hk1
          rw [← hqk_eq, hs.2.2 k hk1, ih k hk_lt hk1, hz]
        · have ha3 : 3 ≤ a := by omega
          have hge3 : ∀ x ∈ L, 3 ≤ x := by
            intro x hx
            rw [hL_app] at hx hp
            rw [List.pairwise_append] at hp
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · have := hp.2.2 x hx a (by simp)
              omega
            · exact ha3
          have hL0_rep := isZeckendorfRep_map_sub_one hL_rep hge3
          set L0 := L.map (· - 1)
          set k := (L0.map Nat.fib).sum + 1
          have hk1 : 1 ≤ k := by omega
          have hk_lt : k < n := by
            have hlt := sum_map_fib_sub_one_lt hL_ne hge3
            dsimp only [k, L0]
            omega
          have hzeck_k : Nat.zeckendorf (k - 1) = L0 := by
            simpa [k] using Nat.zeckendorf_sum_fib hL0_rep
          have hpk_zeck : Nat.zeckendorf (p k - 1) = L := by
            rw [zeckendorf_p_sub_one hk1, hzeck_k, List.map_map]
            simpa [Function.comp_def] using List.map_congr_left (g := id) (l := L)
              (fun x hx => by have := hge3 x hx; dsimp only [id]; omega)
          have hpk_sub : p k - 1 = n - 1 := by
            calc
              p k - 1 = ((Nat.zeckendorf (p k - 1)).map Nat.fib).sum :=
                (Nat.sum_zeckendorf_fib _).symm
              _ = (L.map Nat.fib).sum := by rw [hpk_zeck]
              _ = n - 1 := hL_sum
          have hpk_ge : 1 ≤ p k := by
            rw [p_eq_shift_sum hk1]
            omega
          have hpk_eq : p k = n := by omega
          have hz : zpar (p k - 1) = zpar (k - 1) := zpar_rules.2.1 k hk1
          rw [← hpk_eq, hs.2.1 k hk1, ih k hk_lt hk1, hz]

end OEISA189034Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a189034.main :=
  ⟨OEISA189034Proof.zpar_rules, fun _ hs => OEISA189034Proof.rules_unique hs⟩
