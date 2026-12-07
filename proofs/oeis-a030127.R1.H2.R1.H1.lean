import OMAReductions.R_oeis_a030127_R1_H2_R1

namespace SomosOddRows
open Finset OMA.R_oeis_a030127_R1_H2_R1

private def moment (w : ℤ) (b : ℕ → ℤ) (i : ℕ) : ℤ :=
  Nat.rec 0 (fun j v => b j + w*v) i

private theorem moment_succ (w : ℤ) (b : ℕ → ℤ) (i : ℕ) :
    moment w b (i+1) = b i + w * moment w b i := rfl

private def fastRow (h t : ℕ) (b : ℕ → ℤ) : ℤ :=
  let n := 2*h+1
  moment 1 b (n+t) - moment 1 b (h+1+t) +
    if h+1 ≤ t then ((h:ℤ)-1) *
      (moment 2 b (2*t+1) - 2^(t-h) * moment 2 b (h+1+t)) else 0

private theorem window (b : ℕ → ℤ) (w : ℤ) (i a len : ℕ) (bound : a+len ≤ i) :
    (∑ j ∈ Icc (a+1) (a+len), b (i-j) * w^(j-(a+1))) =
      moment w b (i-a) - w^len * moment w b (i-a-len) := by
  induction len with
  | zero => simp
  | succ len ih =>
    have e : i-a-len = (i-a-(len+1))+1 := by omega
    rw [show a+(len+1) = (a+len)+1 by omega, sum_Icc_succ_top (by omega),
      ih (by omega), e, moment_succ, pow_succ]
    rw [show i-(a+len+1) = i-a-(len+1) by omega,
      show a+len+1-(a+1) = len by omega]
    ring

private theorem plain (b : ℕ → ℤ) (i h : ℕ) (bound : h ≤ i) :
    (∑ j ∈ Icc 1 h, b (i-j)) = moment 1 b i - moment 1 b (i-h) := by
  simpa using window b 1 i 0 h (by omega)

theorem linearRows : H1 := by
  intro h hh b init rec
  let n := 2*h+1
  have normal (t) (ht : t < n) : b (n+t) =
      ∑ j ∈ Icc 1 h, b (n+t-j) * b (t+j) := by
    simpa only [show n+t-(2*h+1)=t by dsimp [n]; omega] using rec (n+t) (by omega) (by omega)
  have early (t) (ht : t ≤ h) :
      b (n+t) = moment 1 b (n+t) - moment 1 b (n+t-h) := by
    rw [normal t (by dsimp [n]; omega), ←plain _ _ _ (by dsimp [n]; omega)]
    apply sum_congr rfl
    intro j hj
    obtain ⟨_, upper⟩ := mem_Icc.mp hj
    rw [init (t+j) (by dsimp [n] at *; omega), mul_one]
  have geom (t) (ht : t ≤ h) : b (n+t) = 1 + ((h:ℤ)-1)*2^t := by
    induction t with
    | zero =>
      rw [normal 0 (by dsimp [n]; omega)]
      have ones : (∑ j ∈ Icc 1 h, b (n+0-j) * b (0+j)) =
          ∑ _j ∈ Icc 1 h, (1:ℤ) := by
        apply sum_congr rfl
        intro j hj
        obtain ⟨lo,hi⟩ := mem_Icc.mp hj
        simp [init _ (show n-j < 2*h+1 by dsimp [n]; omega),
          init _ (show j < 2*h+1 by omega)]
      rw [ones]
      simp [Nat.card_Icc]
    | succ t ih =>
      have prev := early t (by omega)
      have next := early (t+1) ht
      rw [show n+(t+1) = (n+t)+1 by omega,
        show n+t+1-h = (n+t-h)+1 by dsimp [n]; omega, moment_succ, moment_succ,
        init (n+t-h) (by dsimp [n]; omega)] at next
      rw [pow_succ, show n+(t+1) = n+t+1 by omega]
      linarith only [prev,next,ih (by omega)]
  change ∀ t < n, b (n+t) = fastRow h t b
  intro t ht
  by_cases late : h+1 ≤ t
  · let a := n-t-1
    have aeq : a+1 = n-t := by dsimp [a]; omega
    have al : a < h := by dsimp [a,n] at *; omega
    have split (j : ℕ) (hj : j ∈ Icc 1 h) :
        b (n+t-j)*b (t+j) = b (n+t-j) + ((h:ℤ)-1) *
          (if a+1 ≤ j then b (n+t-j)*2^(j-(a+1)) else 0) := by
      obtain ⟨lo,hi⟩ := mem_Icc.mp hj
      split_ifs with yes
      · have e : t+j = n+(j-(a+1)) := by omega
        rw [e, geom _ (by omega)]
        ring
      · have low : t+j < 2*h+1 := by change t+j < n; omega
        rw [init _ low]
        ring
    have filterEq : (Icc 1 h).filter (fun j => a+1 ≤ j) = Icc (a+1) h := by
      ext j
      simp only [mem_filter, mem_Icc]
      omega
    rw [normal t ht, sum_congr rfl split, sum_add_distrib, ←mul_sum,
      ←Finset.sum_filter, filterEq, plain _ _ _ (by dsimp [n]; omega)]
    rw [show Icc (a+1) h = Icc (a+1) (a+(h-a)) by congr 1; omega,
      window _ _ _ _ _ (by dsimp [n]; omega)]
    unfold fastRow
    rw [if_pos late]
    have e1 : n+t-a = 2*t+1 := by omega
    have e2 : n+t-h = h+1+t := by dsimp [n]; omega
    have e3 : h-a = t-h := by dsimp [n,a]; omega
    have e4 : n+t-a-(h-a) = h+1+t := by dsimp [n]; omega
    rw [e4, e1, e2, e3]
  · unfold fastRow
    rw [if_neg late, add_zero]
    rw [early t (by omega), show n+t-h = h+1+t by dsimp [n]; omega]

end SomosOddRows

theorem OMA.solution : OMA.R_oeis_a030127_R1_H2_R1.H1 := SomosOddRows.linearRows
