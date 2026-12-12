import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_R1

-- Reduction Firoozbakht.firoozbakht_conjecture.R1.H2.R2 of step Firoozbakht.firoozbakht_conjecture.R1.H2
-- Credit: @vovakirdan

/-!
# Large gaps and transfer from earlier gaps

Subtract the prime logarithms from the counting function times log x.
The loss is bounded by the sum of log(x/i) over *all* positive integers
up to x. Telescoping costs at most one per increment of x. Chebyshev's
theta bound now gives a squared-log gap test at every prime.

Only gaps exceeding this threshold need attention. Among them distinguish
records from repeats. A later gap at most as large as an earlier gap
inherits the result when their indices and endpoints satisfy the
cross-product test below. No prime number theorem or numerical table
is required. For background on first-occurrence gaps see Kourbatov,
arXiv:1503.01744.
-/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R2

open Finset Real Firoozbakht

lemma log_bounds {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    (y-x)/y ≤ log y - log x ∧ log y - log x < (y-x)/x := by
  have hy := hx.trans hxy
  have lo := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have hi := Real.log_lt_sub_one_of_pos (div_pos hy hx)
    (fun h => hxy.ne' ((div_eq_one_iff_eq hx.ne').mp h))
  rw [Real.log_div hx.ne' hy.ne'] at lo
  rw [Real.log_div hy.ne' hx.ne'] at hi
  constructor
  · rw [sub_div,div_self hy.ne']; linarith
  · rw [sub_div,div_self hx.ne']; exact hi

lemma log_loss (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (log (m : ℝ) - log i) ≤ (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega),sub_self,add_zero]
    by_cases hz : m = 0
    · subst m; simp
    have hm : 0 < (m : ℝ) := by positivity
    have diff := (log_bounds hm (show (m : ℝ) < (↑(m+1 : ℕ) : ℝ) by push_cast; linarith)).2
    rw [lt_div_iff₀ hm] at diff
    have eq : (∑ i ∈ Finset.Icc 1 m, (log (↑(m+1 : ℕ) : ℝ)-log i)) =
        ∑ i ∈ Finset.Icc 1 m, ((log (m : ℝ)-log i)+(log (↑(m+1 : ℕ) : ℝ)-log m)) := by
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [eq, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    linarith

theorem prime_log_bound (m : ℕ) :
    ((Nat.primesLE m).card : ℝ)*log m ≤ (1+log 4)*m := by
  have sub : Nat.primesLE m ⊆ Finset.Icc 1 m := by
    intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨pr.pos,le⟩
  have loss : (∑ p ∈ Nat.primesLE m, (log (m : ℝ)-log p)) ≤ (m : ℝ) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg sub ?_) (log_loss m)
    intro p hp _
    obtain ⟨hl,hh⟩ := mem_Icc.mp hp
    exact sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast hh))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← Chebyshev.theta_eq_sum_primesLE_log] at loss
  linarith only [loss, Chebyshev.theta_le_log4_mul_x (show 0 ≤ (m : ℝ) by positivity)]

lemma nth_bound (n : ℕ) :
    (n+1 : ℝ) * log (Nat.nth Nat.Prime n) ≤ (1+log 4)*(Nat.nth Nat.Prime n : ℝ) := by
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have sub : (Finset.range (n+1)).image (Nat.nth Nat.Prime) ⊆
      Nat.primesLE (Nat.nth Nat.Prime n) := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact Nat.mem_primesLE.mpr ⟨mono.monotone (Nat.le_of_lt_succ (mem_range.mp hi)),
      Nat.prime_nth_prime i⟩
  have count := card_le_card sub
  rw [card_image_of_injective _ mono.injective, card_range] at count
  have hg : 1 ≤ (Nat.nth Nat.Prime n : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime n).pos
  exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast count) (Real.log_nonneg hg))
    (prime_log_bound _)

lemma criterion (n : ℕ) :
    firoozbakhtSeq (n+1) < firoozbakhtSeq n ↔
      (n+1 : ℝ) * (log (Nat.nth Nat.Prime (n+1)) - log (Nat.nth Nat.Prime n)) <
        log (Nat.nth Nat.Prime n) := by
  have h : (Prime : ℕ → Prop) = Nat.Prime := funext fun _ => propext Nat.prime_iff.symm
  have hp : 0 < (Nat.nth Nat.Prime n : ℝ) := by exact_mod_cast (Nat.prime_nth_prime n).pos
  have hq : 0 < (Nat.nth Nat.Prime (n+1) : ℝ) := by exact_mod_cast (Nat.prime_nth_prime _).pos
  unfold firoozbakhtSeq
  rw [h, ← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_rpow hq, Real.log_rpow hp,
    div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul, Nat.cast_add, Nat.cast_one,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro he <;> linarith

lemma nth_step (n : ℕ) :
    (1 : ℝ) < Nat.nth Nat.Prime n ∧
    (Nat.nth Nat.Prime n : ℝ) < Nat.nth Nat.Prime (n+1) := by
  constructor
  · exact_mod_cast (Nat.prime_nth_prime n).one_lt
  · exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n))

lemma slopes (n : ℕ) :
    let p : ℕ → ℝ := fun i => Nat.nth Nat.Prime i
    (n+1:ℝ)*(p (n+1)-p n)/p (n+1) ≤ (n+1:ℝ)*(log (p (n+1))-log (p n)) ∧
    (n+1:ℝ)*(log (p (n+1))-log (p n)) < (n+1:ℝ)*(p (n+1)-p n)/p n := by
  intro p
  have ⟨hl,hu⟩ := nth_step n
  have hpos : 0 < (n+1:ℝ) := by positivity
  have hb := log_bounds (lt_trans zero_lt_one hl) hu
  rw [mul_div_assoc,mul_div_assoc]
  exact ⟨mul_le_mul_of_nonneg_left hb.1 hpos.le,mul_lt_mul_of_pos_left hb.2 hpos⟩

theorem small_gap (n : ℕ)
    (h : (1+log 4)*((Nat.nth Nat.Prime (n+1) : ℝ)-Nat.nth Nat.Prime n)
      ≤ (log (Nat.nth Nat.Prime n))^2) :
    firoozbakhtSeq (n+1) < firoozbakhtSeq n := by
  obtain ⟨hl,hu⟩ := nth_step n
  have hp := lt_trans zero_lt_one hl
  have hlog := Real.log_pos hl
  apply (criterion n).mpr
  apply lt_of_lt_of_le (slopes n).2
  rw [div_le_iff₀ hp]
  apply le_of_mul_le_mul_left _ hlog
  nlinarith only [mul_le_mul_of_nonneg_right (nth_bound n) (sub_nonneg.mpr hu.le),
    mul_le_mul_of_nonneg_left h hp.le]

theorem transfer (i n : ℕ) (hin : i < n)
    (h : (n+1 : ℝ)*((Nat.nth Nat.Prime (n+1) : ℝ)-Nat.nth Nat.Prime n) *
        Nat.nth Nat.Prime (i+1) ≤
      (i+1 : ℝ)*((Nat.nth Nat.Prime (i+1) : ℝ)-Nat.nth Nat.Prime i) *
        Nat.nth Nat.Prime n)
    (earlier : firoozbakhtSeq (i+1) < firoozbakhtSeq i) :
    firoozbakhtSeq (n+1) < firoozbakhtSeq n := by
  have hp := lt_trans zero_lt_one (nth_step n).1
  have hi := lt_trans zero_lt_one (nth_step i).1
  have hq := lt_trans hi (nth_step i).2
  apply (criterion n).mpr
  apply lt_trans (slopes n).2
  apply lt_of_le_of_lt ((div_le_div_iff₀ hp hq).mpr h)
  apply lt_of_le_of_lt (slopes i).1
  exact lt_trans ((criterion i).mp earlier) (Real.log_lt_log hi (by
    exact_mod_cast Nat.nth_strictMono Nat.infinite_setOfPred_prime hin))

/-- Record gaps on the tail, above the all-scale threshold. -/
def H1 : Prop :=
  let p : ℕ → ℝ := fun i => Nat.nth Nat.Prime i
  let g := fun i => p (i+1)-p i
  ∀ n : ℕ, 50 ≤ n → (log (p n))^2 < (1 + log 4)*g n →
    (∀ i : ℕ, 50 ≤ i → i < n → g i < g n) →
    (n+1 : ℝ)*(log (p (n+1))-log (p n)) < log (p n)

/-- Large nonrecords only at indices which cannot use the transfer
test from any earlier gap. -/
def H2 : Prop :=
  let p : ℕ → ℝ := fun i => Nat.nth Nat.Prime i
  let g := fun i => p (i+1)-p i
  ∀ n : ℕ, 50 ≤ n → (log (p n))^2 < (1 + log 4)*g n →
    (∃ i : ℕ, 50 ≤ i ∧ i < n ∧ g n ≤ g i) →
    (∀ i : ℕ, 50 ≤ i → i < n → (i+1 : ℝ)*g i*p n < (n+1 : ℝ)*g n*p (i+1)) →
    (n+1 : ℝ)*(log (p (n+1))-log (p n)) < log (p n)

theorem necessary (h : OMA.R_Firoozbakht_firoozbakht_conjecture_R1.H2) : H1 ∧ H2 :=
  ⟨fun n hn _ _ => (criterion n).mp (h n hn),
   fun n hn _ _ _ => (criterion n).mp (h n hn)⟩

theorem main : H1 → H2 → OMA.R_Firoozbakht_firoozbakht_conjecture_R1.H2 := by
  intro records repeats n
  let p : ℕ → ℝ := fun i => Nat.nth Nat.Prime i
  let g := fun i => p (i+1)-p i
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : (1+log 4)*g n ≤ (log (p n))^2
    · exact small_gap n h
    have big := lt_of_not_ge h
    by_cases hr : ∀ i : ℕ, 50 ≤ i → i < n → g i < g n
    · exact (criterion n).mpr (records n hn big hr)
    push Not at hr
    by_cases fresh : ∀ i : ℕ, 50 ≤ i → i < n →
        (i+1 : ℝ)*g i*p n < (n+1 : ℝ)*g n*p (i+1)
    · exact (criterion n).mpr (repeats n hn big hr fresh)
    push Not at fresh
    obtain ⟨i,hi,hin,hc⟩ := fresh
    exact transfer i n hin hc (ih i hin hi)

end OMA.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R2
