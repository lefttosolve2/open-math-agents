import OMAStatements.S_arxiv_2010_14901

open OMA.S_arxiv_2010_14901 Filter Real
open scoped Topology

def acc (p : Expr) : ℕ → ℚ
  | 0 => 0
  | k+1 => 2 * acc p k + eval [k, acc p k] p

def digit (p : Expr) (k : ℕ) := eval [k, acc p k] p

private def harmExpr (b : Expr) : Expr := .sum b (.div (.num 1) (.add (.var 0) (.num 1)))
private def scaleE : Expr := .powTwo (.add (.var 0) (.num 1))
private def sizeE : Expr := .mul (.num 16) scaleE
private def approxE : Expr := .sub (.mul (.num 2) (harmExpr sizeE)) (harmExpr (.mul sizeE sizeE))
private def residE : Expr := .sub (.mul scaleE approxE) (.var 1)
private def prog : Expr := .branch residE (.num (3/4)) (.num 0)
  (.branch residE (.num (5/4)) (.num 1) (.num 2))

private theorem boundedH (n : ℕ) (hn : n ≠ 0) :
    0 ≤ (harmonic n : ℝ) - log n - eulerMascheroniConstant ∧
    (harmonic n : ℝ) - log n - eulerMascheroniConstant ≤ 1/(n:ℝ) := by
  have upper := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  simp [eulerMascheroniSeq', hn] at upper
  have lower := eulerMascheroniSeq_lt_eulerMascheroniConstant n
  unfold eulerMascheroniSeq at lower
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  have b := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
  rw [log_div (by positivity) (by positivity)] at b
  have frac : ((n:ℝ)+1)/n = 1 + 1/n := by field_simp
  rw [frac] at b
  constructor <;> linarith

private theorem approxBound (n : ℕ) (hn : n ≠ 0) :
    |(2 * (harmonic n : ℝ) - harmonic (n*n)) - eulerMascheroniConstant| ≤ 2/(n:ℝ) := by
  have a := boundedH n hn
  have b := boundedH (n*n) (Nat.mul_ne_zero hn hn)
  simp only [Nat.cast_mul, log_mul (by exact_mod_cast hn : (n:ℝ) ≠ 0)
    (by exact_mod_cast hn : (n:ℝ) ≠ 0)] at b
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  have hrec : 1/((n:ℝ)*n) ≤ 1/(n:ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  rw [abs_le]
  have hpos : 0 ≤ 1/(n:ℝ) := by positivity
  simp only [div_eq_mul_inv, one_mul] at *
  constructor <;> linarith [a.1,a.2,b.1,b.2]

private theorem harmEval {v b} {n : ℕ} (h : eval v b = (n : ℚ)) :
    eval v (harmExpr b) = harmonic n := by
  simp [harmExpr, eval, h, harmonic, one_div]

private def D (k : ℕ) : ℕ := 2^(k+1)
private def M (k : ℕ) : ℕ := 16*D k
private def z (k : ℕ) : ℚ :=
  (D k : ℚ) * (2*harmonic (M k) - harmonic (M k * M k)) - acc prog k

private theorem digit_eq (k : ℕ) : digit prog k =
    if z k ≤ 3/4 then 0 else if z k ≤ 5/4 then 1 else 2 := by
  let v : List ℚ := [k, acc prog k]
  have hd : eval v scaleE = (D k : ℚ) := by
    change (2:ℚ)^⌊(k:ℚ)+1⌋₊ = ((2^(k+1) : ℕ) : ℚ)
    rw [← Nat.cast_add_one, Nat.floor_natCast]
    norm_cast
  have hm : eval v sizeE = (M k : ℚ) := by simp [sizeE, eval, hd, M]
  have hm2 : eval v (.mul sizeE sizeE) = ((M k * M k : ℕ) : ℚ) := by simp [eval, hm]
  have hz : eval v residE = z k := by
    simp only [residE, approxE, eval, hd, harmEval hm, harmEval hm2]
    rfl
  change eval v prog = _
  simp only [prog,eval,hz]

private noncomputable def r (k : ℕ) : ℝ := (D k : ℝ)*eulerMascheroniConstant - (acc prog k : ℝ)

private theorem closeApprox (k : ℕ) : |(z k : ℝ) - r k| ≤ 1/8 := by
  have hd : 0 < (D k : ℝ) := by unfold D; positivity
  have ha := approxBound (M k) (by unfold M D; positivity)
  have hm : (M k : ℝ) = 16*(D k : ℝ) := by simp [M]
  rw [hm] at ha
  have hmul := mul_le_mul_of_nonneg_left ha hd.le
  calc
    |(z k : ℝ) - r k| =
        |(D k : ℝ)*((2*(harmonic (M k):ℝ) - harmonic (M k * M k)) - eulerMascheroniConstant)| := by
          congr 1
          unfold z r
          push_cast
          ring
    _ = (D k : ℝ) * |(2*(harmonic (M k):ℝ) - harmonic (M k * M k)) - eulerMascheroniConstant| := by
          rw [abs_mul, abs_of_pos hd]
    _ ≤ (D k : ℝ)*(2/(16*(D k:ℝ))) := hmul
    _ = 1/8 := by field_simp <;> ring

private theorem coinResidual (k : ℕ) : 0 ≤ r k ∧ r k ≤ 2 := by
  induction k with
  | zero =>
    simp [r,D,acc]
    constructor <;> linarith [one_half_lt_eulerMascheroniConstant,
      eulerMascheroniConstant_lt_two_thirds]
  | succ k ih =>
    have hr : r (k+1) = 2*r k - (digit prog k : ℝ) := by
      simp [r,D,acc,digit,pow_succ]; ring
    rw [hr,digit_eq]
    have hb := abs_le.mp (closeApprox k)
    split_ifs with h1 h2
    · push_cast
      have h : (z k : ℝ) ≤ 3/4 := by
        simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h1
      constructor <;> linarith [ih.1,hb.1]
    · have h : (3/4:ℝ) < z k := by
        simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr (lt_of_not_ge h1)
      have h' : (z k:ℝ) ≤ 5/4 := by
        simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h2
      push_cast
      constructor <;> linarith [hb.1,hb.2]
    · have h : (5/4:ℝ) < z k := by
        simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr (lt_of_not_ge h2)
      push_cast
      constructor <;> linarith [ih.2,hb.2]

private theorem digitSeries : (∀ k, digit prog k = 0 ∨ digit prog k = 1 ∨ digit prog k = 2) ∧
    HasSum (fun k : ℕ => (digit prog k : ℝ) / 2 ^ (k+2)) eulerMascheroniConstant := by
  constructor
  · intro k
    rw [digit_eq]
    split_ifs <;> simp
  · have sums (n : ℕ) : ∑ k ∈ Finset.range n, (digit prog k : ℝ)/2^(k+2) =
        (acc prog n : ℝ)/(D n : ℝ) := by
      induction n with
      | zero => simp [acc,D]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        simp [acc, digit, D, pow_succ]
        ring
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun k => ?_) eulerMascheroniConstant).mpr
    · simp_rw [sums]
      have hd (n : ℕ) : 0 < (D n:ℝ) := by unfold D; positivity
      have hb (n : ℕ) : eulerMascheroniConstant - 2/(D n:ℝ) ≤
          (acc prog n:ℝ)/(D n:ℝ) ∧ (acc prog n:ℝ)/(D n:ℝ) ≤ eulerMascheroniConstant := by
        have h := coinResidual n
        unfold r at h
        constructor
        · apply (le_div_iff₀ (hd n)).mpr
          rw [sub_mul, div_mul_cancel₀ _ (hd n).ne']
          linarith [h.2]
        · apply (div_le_iff₀ (hd n)).mpr
          linarith [h.1]
      have limD : Tendsto (fun n : ℕ => (D n : ℝ)) atTop atTop := by
        simp only [D, Nat.cast_pow, Nat.cast_ofNat, pow_succ, Nat.cast_mul]
        exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const (by norm_num : (0:ℝ) < 2)
      have limFrac := (tendsto_const_nhds (x := (2:ℝ))).div_atTop limD
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds
        (fun n => (hb n).1) (fun n => (hb n).2)
      simpa using (tendsto_const_nhds (x := eulerMascheroniConstant)).sub limFrac
    · rw [digit_eq]
      split_ifs <;> positivity

private def coinMachine : Sampler where
  initial := [0]
  transition b := .branch (.var 2) (.num 0)
    (if b then .next [prog, .num 1] else .next [.add (.mul (.num 2) (.var 1)) prog])
    (.branch (.num (if b then 1 else 2)) (.var 1) (.ret true) (.ret false))

private def weight (test : Bool → Bool) (k : ℕ) : ℝ :=
  (if test (decide ((2:ℚ) ≤ digit prog k)) then 1 else 0) +
  (if test (decide ((1:ℚ) ≤ digit prog k)) then 1 else 0)

private theorem waitStep (test : Bool → Bool) (n k : ℕ) :
    mass coinMachine test (n+2) k [acc prog k] =
      mass coinMachine test (n+1) (k+1) [acc prog (k+1)] / 2 + weight test k / 4 := by
  have finish (v : ℚ) : mass coinMachine test (n+1) (k+1) [v,1] =
      ((if test (decide ((2:ℚ) ≤ v)) then 1 else 0) +
       (if test (decide ((1:ℚ) ≤ v)) then 1 else 0)) / 2 := by
    by_cases h2 : 2 ≤ v <;> by_cases h1 : 1 ≤ v <;>
      norm_num [mass, coinMachine, contribution, eval, h2, h1]
  rw [mass]
  change (mass coinMachine test (n+1) (k+1) [acc prog (k+1)] +
    mass coinMachine test (n+1) (k+1) [digit prog k,1])/2 = _
  rw [finish]
  unfold weight
  ring

private theorem waitSum (test : Bool → Bool) (n k : ℕ) :
    mass coinMachine test (n+1) k [acc prog k] =
      ∑ i ∈ Finset.range n, weight test (k+i)/2^(i+2) := by
  induction n generalizing k with
  | zero => simp [mass, coinMachine, contribution, eval]
  | succ n ih =>
    rw [waitStep, ih, Finset.sum_range_succ']
    rw [Finset.sum_div]
    have step (i : ℕ) : weight test (k+1+i)/2^(i+2)/2 =
        weight test (k+(i+1))/2^(i+1+2) := by
      rw [show k+1+i = k+(i+1) by omega, show i+1+2 = (i+2)+1 by omega, pow_succ]
      ring
    simp_rw [step]
    norm_num

private theorem coinTail (n : ℕ) :
    1 - mass coinMachine (fun _ => true) (n+1) 0 coinMachine.initial = (1/2:ℝ)^n := by
  change 1 - mass coinMachine (fun _ => true) (n+1) 0 [acc prog 0] = _
  rw [waitSum]
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have term : weight (fun _ => true) (0+n)/2^(n+2) = (1/2:ℝ)^n / 2 := by
      simp [weight,pow_succ,div_pow]
      ring
    rw [term, pow_succ (1/2:ℝ)]
    linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_14901.main := by
  refine ⟨coinMachine, ?_, ?_, fun n => (coinTail n).le, ?_⟩
  · have h (k : ℕ) : weight id k = (digit prog k : ℝ) := by
      rcases digitSeries.1 k with h|h|h <;> norm_num [weight,h]
    apply (Filter.tendsto_add_atTop_iff_nat 1).mp
    change Tendsto (fun n : ℕ => mass coinMachine id (n+1) 0 [acc prog 0]) atTop _
    simp_rw [waitSum, Nat.zero_add, h]
    exact digitSeries.2.tendsto_sum_nat
  · apply (Filter.tendsto_add_atTop_iff_nat 1).mp
    change Tendsto (fun n : ℕ => mass coinMachine (fun _ => true) (n+1) 0 [acc prog 0]) atTop _
    simp_rw [waitSum]
    have h (i : ℕ) : weight (fun _ => true) (0+i)/2^(i+2) = (1/2:ℝ)^i * (1/2) := by
      simp [weight, pow_succ, div_pow]
      ring
    simp_rw [h]
    have hg := hasSum_geometric_of_norm_lt_one (ξ := (1/2:ℝ)) (by norm_num)
    convert (hg.mul_right (1/2)).tendsto_sum_nat using 1 <;> norm_num
  · have f (n : ℕ) :
        ∑ i ∈ Finset.range (n+1), (1 - mass coinMachine (fun _ => true) i 0 coinMachine.initial) =
          3 - 2*(1/2:ℝ)^n := by
      induction n with
      | zero => norm_num [mass]
      | succ n ih => rw [Finset.sum_range_succ, ih, coinTail, pow_succ]; ring
    intro m
    cases m with
    | zero => norm_num
    | succ n =>
      rw [f]
      have h : 0 ≤ (1/2:ℝ)^n := by positivity
      linarith
