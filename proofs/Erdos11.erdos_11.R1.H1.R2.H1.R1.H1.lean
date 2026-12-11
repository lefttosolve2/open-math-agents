import OMAReductions.R_Erdos11_erdos_11_R1_H1_R2_H1_R1

-- Step Erdos11.erdos_11.R1.H1.R2.H1.R1.H1: hypothesis H1 of reduction Erdos11.erdos_11.R1.H1.R2.H1.R1
-- Credit: @manolosake
-- H1 := ∀ L : ℕ, 8 ≤ L → L < 16384 →     5 * (∑ p ∈ (range (L.sqrt + 1)).filter (fun p => p.Prime ∧ p ≠ 2),       ((L - 1) / orderOf (2 : ZMod (p * p)) + 1)) ≤ 2 * L

open Nat Finset

-- We only need a lower bound on the order modulo p. For most primes the
-- first five possible exponents already suffice.
private def shortOrder (p : ℕ) : ℕ :=
  if p = 3 then 2 else if p = 5 then 4 else if p = 7 then 3 else if p = 31 then 5 else 6

private def weight (p : ℕ) : ℕ := 10000 / (p * shortOrder p) + 1

private def budget : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    let b := budget n
    if n.Prime ∧ n ≠ 2 then (b.1 + weight n, b.2 + 1) else b

private lemma budget_eq (n : ℕ) (L : ℕ) :
    ∑ p ∈ (range n).filter (fun p => p.Prime ∧ p ≠ 2), (L * weight p + 10000) =
      L * (budget n).1 + 10000 * (budget n).2 := by
  induction n with
  | zero => simp [budget]
  | succ n ih =>
    rw [sum_filter] at ih ⊢
    rw [sum_range_succ, ih, budget]
    by_cases h : n.Prime ∧ n ≠ 2
    · simp only [if_pos h]
      ring
    · simp [h]

private lemma short_check (p : ℕ) (hp : p.Prime) (hne : p ≠ 2) (lt : p < 128) :
      (¬ p * p ∣ 2 ^ (p-1) - 1) ∧
      ∀ j < shortOrder p, 0 < j → 2 ^ j % p ≠ 1 % p := by
  have cert : (List.range 128).all (fun q => decide (q.Prime ∧ q ≠ 2 →
      (¬ q * q ∣ 2 ^ (q-1) - 1) ∧
      ∀ j < shortOrder q, 0 < j → 2 ^ j % q ≠ 1 % q)) = true := by
    decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp cert p (List.mem_range.mpr lt))) ⟨hp,hne⟩

private lemma budget_check (n : ℕ) (hn : n < 128) :
    5 * (budget (n+1)).1 ≤ 20000 ∧
    5 * (n*n*(budget (n+1)).1 + 10000*(budget (n+1)).2) ≤ 20000*(n*n) := by
  have cert : (List.range 128).all (fun k => decide
      (5 * (budget (k+1)).1 ≤ 20000 ∧
       5 * (k*k*(budget (k+1)).1 + 10000*(budget (k+1)).2) ≤ 20000*(k*k))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp cert n (List.mem_range.mpr hn))

-- Apply the ordinary-order divisibility theorem from the parent reduction.
private lemma contribution (p L : ℕ) (hp : p.Prime) (hne : p ≠ 2) (lt : p < 128) :
    10000 * ((L-1) / orderOf (2 : ZMod (p*p)) + 1) ≤ L * weight p + 10000 := by
  obtain ⟨hw, hs⟩ := short_check p hp hne lt
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p*p) := ⟨Nat.mul_ne_zero hp.ne_zero hp.ne_zero⟩
  have hc := Nat.coprime_two_left.mpr (hp.eq_two_or_odd'.resolve_left hne)
  have hp₁ : 0 < orderOf (2 : ZMod p) :=
    orderOf_pos_iff.mpr (((ZMod.isUnit_iff_coprime 2 p).mpr hc).isOfFinOrder)
  let D := orderOf (2 : ZMod (p*p))
  have hp₂ : 0 < D :=
    orderOf_pos_iff.mpr (((ZMod.isUnit_iff_coprime 2 (p*p)).mpr (hc.mul_right hc)).isOfFinOrder)
  have hlo : shortOrder p ≤ orderOf (2 : ZMod p) := by
    by_contra! small
    apply hs _ small hp₁
    apply (ZMod.natCast_eq_natCast_iff (2 ^ orderOf (2 : ZMod p)) 1 p).mp
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using pow_orderOf_eq_one (2 : ZMod p)
  have hd : p * shortOrder p ≤ D := (Nat.mul_le_mul_left p hlo).trans
    (Nat.le_of_dvd hp₂ (OMA.R_Erdos11_erdos_11_R1_H1_R2_H1_R1.ordinary_order_dvd hp hne hw))
  have hpos : 0 < p * shortOrder p :=
    Nat.mul_pos hp.pos (by unfold shortOrder; split_ifs <;> decide)
  have hweight : 10000 ≤ D * weight p :=
    (Nat.lt_mul_div_succ 10000 hpos).le.trans (Nat.mul_le_mul_right _ hd)
  have hdiv := (Nat.div_mul_le_self (L-1) D).trans (Nat.sub_le L 1)
  rw [Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add_right
    ((Nat.mul_le_mul_right ((L-1)/D) hweight).trans (by
      rw [mul_comm (D * weight p), ← mul_assoc]
      exact Nat.mul_le_mul_right _ hdiv)) _

theorem OMA.solution : OMA.R_Erdos11_erdos_11_R1_H1_R2_H1_R1.H1 := by
  intro L _ hL
  have hn : L.sqrt < 128 := by
    by_contra! h
    have := Nat.le_sqrt.mp h
    omega
  have agg : 10000 * (∑ p ∈ (range (L.sqrt + 1)).filter (fun p => p.Prime ∧ p ≠ 2),
      ((L - 1) / orderOf (2 : ZMod (p * p)) + 1)) ≤
      L * (budget (L.sqrt + 1)).1 + 10000 * (budget (L.sqrt + 1)).2 := by
    rw [← budget_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p h
    obtain ⟨hr,hp,hne⟩ := mem_filter.mp h
    exact contribution p L hp hne (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hr)) hn)
  -- At each square we check the full bound. Between consecutive squares
  -- the set of primes is fixed and the linear upper bound grows slowly enough.
  obtain ⟨hc, hbase⟩ := budget_check _ hn
  obtain ⟨d, heq⟩ := Nat.exists_eq_add_of_le (Nat.sqrt_le L)
  have hg := Nat.mul_le_mul_right d hc
  have hw := congrArg (fun x : ℕ => x * (budget (L.sqrt+1)).1) heq
  nlinarith only [agg, hbase, heq, hg, hw]
