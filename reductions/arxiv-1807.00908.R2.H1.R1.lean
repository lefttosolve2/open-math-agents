import OMAReductions.R_arxiv_1807_00908_R2

/-!
# Descent for the 7x ± 1 map

Compress the two automatic halvings after an odd step into that step.
The following parts of the argument are unconditional.

* Every 1 < n < 65536 descends. In the requested classes the starting
  points (20*64^t+1)/3 nevertheless give arbitrarily long initial climbs.
* Any return above this cutoff has at least 1032 shortened steps and
  571 odd inputs. The estimates give positive integral coefficients for
  the period in the basis 197, 835.
* Among 4^(20*m) consecutive seeds the fraction above 1 that never
  descend is at most (905/1000)^m. The same bound holds for progressions
  of odd common difference. This is a finite counting statement for every m.

Two obstructions remain. H1 concerns primitive cycles with the allowed
periods. H2 is a prefix frequency test for injective high orbits.
Neither follows just from the counting bound.

Source for the iteration: https://arxiv.org/abs/1807.00908, equation (2).
-/
-- Credit: @winsid96

namespace OMA.R_arxiv_1807_00908_R2_H1_R1
open OMA.S_arxiv_1807_00908 (f)
open Finset

/-- The shortened map combines each odd step with the next two halvings. -/
theorem compressed (g : ℕ → ℕ) (hg : g = (fun x : ℕ => if x % 2 = 0 then x/2 else if x % 4 = 1 then (7*x+1)/4 else (7*x-1)/4))
    (x : ℕ) : (0 < x → 0 < g x) ∧ ∃ r, f^[r] x = g x := by
  rw [hg]
  constructor
  · intro h
    dsimp only
    split_ifs <;> omega
  · by_cases h : x % 2 = 0
    · refine ⟨1, ?_⟩
      rw [Function.iterate_one]
      unfold f
      dsimp only
      split_ifs <;> omega
    · refine ⟨3, ?_⟩
      change f (f (f x)) = _
      unfold f
      dsimp only
      split_ifs <;> omega

theorem iterate_lift (g : ℕ → ℕ) (hg : g = (fun x : ℕ => if x % 2 = 0 then x/2 else if x % 4 = 1 then (7*x+1)/4 else (7*x-1)/4))
    (n t : ℕ) (hn : 0 < n) : 0 < g^[t] n ∧ ∃ r, f^[r] n = g^[t] n := by
  induction t with
  | zero => exact ⟨hn,0,rfl⟩
  | succ t ih =>
    obtain ⟨pos,r,hr⟩ := ih
    obtain ⟨hp,s,hs⟩ := compressed g hg (g^[t] n)
    rw [Function.iterate_succ_apply']
    exact ⟨hp pos,s+r,by rw [Function.iterate_add_apply,hr,hs]⟩

/-- Count odd inputs, excluding the iterate at the right endpoint. -/
theorem count_succ (g : ℕ → ℕ) (x k : ℕ) :
    ((range (k+1)).filter (fun i => g^[i] x % 2 = 1)).card =
    ((range k).filter (fun i => g^[i] x % 2 = 1)).card +
      (if g^[k] x % 2 = 1 then 1 else 0) := by
  rw [range_add_one, filter_insert]
  split <;> simp

/-- Each even move multiplies by 1/2. On the region x ≥ 2^16 the
additional factor for an odd move is between (7 ± 2^(-16))/2. -/
theorem envelope (g : ℕ → ℕ) (hg : g = (fun x : ℕ => if x % 2 = 0 then x/2 else if x % 4 = 1 then (7*x+1)/4 else (7*x-1)/4))
    (x k : ℕ) (big : ∀ t, 65536 ≤ g^[t] x) :
    let j := ((range k).filter (fun i => g^[i] x % 2 = 1)).card
    458751^j * x ≤ 131072^j * (2^k * g^[k] x) ∧
    131072^j * (2^k * g^[k] x) ≤ 458753^j * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    let y := g^[k] x
    let j := ((range k).filter (fun i => g^[i] x % 2 = 1)).card
    let a := if y % 2 = 1 then 1 else 0
    have hy : 65536 ≤ y := big k
    have step : 458751^a * y ≤ 131072^a * (2 * g y) ∧
        131072^a * (2 * g y) ≤ 458753^a * y := by
      rw [hg]
      dsimp only [a]
      split_ifs <;> norm_num <;> omega
    rw [count_succ, Function.iterate_succ_apply']
    change 458751^(j+a)*x ≤ 131072^(j+a)*(2^(k+1)*g y) ∧
      131072^(j+a)*(2^(k+1)*g y) ≤ 458753^(j+a)*x
    have pos : 0 < y := by omega
    constructor
    · apply Nat.le_of_mul_le_mul_right _ pos
      calc
        _ = (458751^j*x)*(458751^a*y) := by ring
        _ ≤ (131072^j*(2^k*y))*(131072^a*(2*g y)) := Nat.mul_le_mul ih.1 step.1
        _ = _ := by ring
    · apply Nat.le_of_mul_le_mul_right _ pos
      calc
        _ = (131072^j*(2^k*y))*(131072^a*(2*g y)) := by ring
        _ ≤ (458753^j*x)*(458753^a*y) := Nat.mul_le_mul ih.2 step.2
        _ = _ := by ring

/-- A non-descending prefix forces a strict excess of odd steps. -/
theorem odd_excess (g : ℕ → ℕ) (hg : g = (fun x : ℕ => if x % 2 = 0 then x/2 else if x % 4 = 1 then (7*x+1)/4 else (7*x-1)/4))
    (x k : ℕ) (big : ∀ t, 65536 ≤ g^[t] x) (hk : 0 < k) (stay : x ≤ g^[k] x) :
    462 * k < 835 * ((range k).filter (fun i => g^[i] x % 2 = 1)).card := by
  let j := ((range k).filter (fun i => g^[i] x % 2 = 1)).card
  have hx : 0 < x := lt_of_lt_of_le (by decide : 0 < 65536) (big 0)
  have h : 131072^j * 2^k ≤ 458753^j := by
    apply Nat.le_of_mul_le_mul_right _ hx
    rw [mul_assoc]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ stay)) (envelope g hg x k big).2
  have hj : 0 < j := by
    by_contra! h0
    rw [show j = 0 by omega, pow_zero, pow_zero, one_mul] at h
    exact (not_lt_of_ge h) (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hk.ne')
  have cert : 458753^462 < 131072^462 * 2^835 := by decide +kernel
  have e : (131072^j * 2^k)^462 < (131072^462 * 2^835)^j :=
    lt_of_le_of_lt (Nat.pow_le_pow_left h 462) (by
      rw [← pow_mul, mul_comm j 462, pow_mul]
      exact Nat.pow_lt_pow_left cert hj.ne')
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      mul_comm j 462, mul_comm k 462] at e
  exact lt_of_not_ge (fun bad => (not_le_of_gt e)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) bad)))

/-- Consecutive Farey bounds 197/109 and 835/462 place the first
possible return at or above their mediant. -/
theorem period_window (g : ℕ → ℕ) (hg : g = (fun x : ℕ => if x % 2 = 0 then x/2 else if x % 4 = 1 then (7*x+1)/4 else (7*x-1)/4))
    (x k : ℕ) (big : ∀ t, 65536 ≤ g^[t] x) (hk : 0 < k) (ret : g^[k] x = x) :
    (1032 ≤ k ∧ 571 ≤ ((range k).filter (fun i => g^[i] x % 2 = 1)).card) ∧
    197 * ((range k).filter (fun i => g^[i] x % 2 = 1)).card < 109 * k := by
  let j := ((range k).filter (fun i => g^[i] x % 2 = 1)).card
  have up : 462 * k < 835 * j := odd_excess g hg x k big hk ret.ge
  have hj : 0 < j := by omega
  have hx : 0 < x := lt_of_lt_of_le (by decide : 0 < 65536) (big 0)
  have h : 458751^j ≤ 131072^j * 2^k := by
    apply Nat.le_of_mul_le_mul_right _ hx
    rw [mul_assoc]
    have ll := (envelope g hg x k big).1
    rw [ret] at ll
    exact ll
  have cert : 131072^109 * 2^197 < 458751^109 := by decide +kernel
  have e : (131072^109 * 2^197)^j < (131072^j * 2^k)^109 :=
    lt_of_lt_of_le (Nat.pow_lt_pow_left cert hj.ne') (by
      rw [← pow_mul, mul_comm 109 j, pow_mul]
      exact Nat.pow_le_pow_left h 109)
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      mul_comm j 109, mul_comm k 109] at e
  have low : 197*j < 109*k := lt_of_not_ge (fun bad => (not_le_of_gt e)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) bad)))
  refine ⟨?_,low⟩
  change 1032 ≤ k ∧ 571 ≤ j
  constructor <;> omega

/-- A successful finite check produces an actual strict drop. -/
theorem drop_check (g : ℕ → ℕ) (n fuel x : ℕ)
    (h : Nat.rec (motive := fun _ => ℕ → Bool)
        (fun y => decide (y < n))
        (fun _ check y => if y < n then true else check (g y)) fuel x = true) :
    ∃ k, g^[k] x < n := by
  induction fuel generalizing x with
  | zero => exact ⟨0, of_decide_eq_true h⟩
  | succ fuel ih =>
    by_cases hl : x < n
    · exact ⟨0,hl⟩
    simp only [if_neg hl] at h
    obtain ⟨k,hk⟩ := ih (g x) h
    exact ⟨k+1, hk⟩

theorem block_drop (g : ℕ → ℕ) (a : ℕ)
    (checked : (List.range 1024).all (fun i =>
      let test := fun n : ℕ => Nat.rec (motive := fun _ => ℕ → Bool)
        (fun x => decide (x < n))
        (fun _ check x => if x < n then true else check (g x)) 560 n
      test (8*(i+a)+3) && test (8*(i+a)+5)) = true) :
    ∀ i : ℕ, a ≤ i → i < a+1024 →
      (∃ k, g^[k] (8*i+3) < 8*i+3) ∧ (∃ k, g^[k] (8*i+5) < 8*i+5) := by
  intro i lo hi
  have h := List.all_eq_true.mp checked (i-a) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at h
  exact ⟨drop_check g _ 560 _ (Bool.and_eq_true_iff.mp h).1,
    drop_check g _ 560 _ (Bool.and_eq_true_iff.mp h).2⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem residue_check (g : ℕ → ℕ) (hg : g = (fun x : ℕ => if x % 2 = 0 then x/2 else if x % 4 = 1 then (7*x+1)/4 else (7*x-1)/4)) (i : ℕ) (hi : i < 8192) :
    (∃ k, g^[k] (8*i+3) < 8*i+3) ∧ (∃ k, g^[k] (8*i+5) < 8*i+5) := by
  subst g
  by_cases h0 : i < 1024
  · exact block_drop _ 0 (by decide +kernel) i (by omega) h0
  by_cases h1 : i < 2048
  · exact block_drop _ 1024 (by decide +kernel) i (by omega) h1
  by_cases h2 : i < 3072
  · exact block_drop _ 2048 (by decide +kernel) i (by omega) h2
  by_cases h3 : i < 4096
  · exact block_drop _ 3072 (by decide +kernel) i (by omega) h3
  by_cases h4 : i < 5120
  · exact block_drop _ 4096 (by decide +kernel) i (by omega) h4
  by_cases h5 : i < 6144
  · exact block_drop _ 5120 (by decide +kernel) i (by omega) h5
  by_cases h6 : i < 7168
  · exact block_drop _ 6144 (by decide +kernel) i (by omega) h6
  exact block_drop _ 7168 (by decide +kernel) i (by omega) hi

/-- For every starting point strictly between 1 and 2^16 there is a
strict drop. Only the residues 3 and 5 modulo 8 need iteration. -/
theorem small_drop (g : ℕ → ℕ) (hg : g = (fun x : ℕ => if x % 2 = 0 then x/2 else if x % 4 = 1 then (7*x+1)/4 else (7*x-1)/4))
    (n : ℕ) (lo : 1 < n) (hi : n < 65536) : ∃ k, g^[k] n < n := by
  by_cases he : n%2 = 0
  · exact ⟨1, by rw [Function.iterate_one, hg]; dsimp only; split_ifs; omega⟩
  obtain ⟨h3,h5⟩ := residue_check g hg (n/8) (by omega)
  by_cases h : n%8 = 3
  · rwa [show n = 8*(n/8)+3 by omega]
  by_cases h' : n%8 = 5
  · rwa [show n = 8*(n/8)+5 by omega]
  refine ⟨2, ?_⟩
  change g (g n) < n
  rw [hg]
  dsimp only
  split_ifs <;> omega

/-- The exceptional residue restrictions still admit arbitrarily long
increasing prefixes. Here 3*n - 1 = 20*64^t, so each of the first
3*t steps replaces 3*x - 1 by 7*(3*x - 1)/4. -/
theorem long_run (g : ℕ → ℕ) (hg : g = (fun x : ℕ => if x % 2 = 0 then x/2 else if x % 4 = 1 then (7*x+1)/4 else (7*x-1)/4))
    (t : ℕ) (ht : 0 < t) :
    ∃ n : ℕ, n%64 = 43 ∧ n%7 = 0 ∧ ∀ i < 3*t, g^[i] n < g^[i+1] n := by
  have grow : ∀ k x : ℕ, 0 < x → 4^k ∣ 3*x-1 →
      ∀ i < k, g^[i] x < g^[i+1] x := by
    intro k
    induction k with
    | zero => intro x hx hd i hi; omega
    | succ k ih =>
      intro x hx hd
      obtain ⟨w,hw⟩ := hd
      rw [pow_succ', mul_assoc] at hw
      have eq : g x = (7*x-1)/4 := by
        rw [hg]
        dsimp only
        split_ifs <;> omega
      have step : 4^k ∣ 3*g x-1 := by
        refine ⟨7*w, ?_⟩
        rw [mul_left_comm (4^k) 7 w]
        omega
      intro i hi
      cases i with
      | zero => change x < g x; omega
      | succ i => exact ih (g x) (by omega) step i (by omega)
  have hc : 64^t%21 = 1 := by
    clear ht
    induction t with
    | zero => decide
    | succ s ih => rw [pow_succ, Nat.mul_mod, ih]
  have hd : 64 ∣ 64^t := dvd_pow_self _ ht.ne'
  let n := (20*64^t+1)/3
  have eq : 3*n=20*64^t+1 := by dsimp [n]; omega
  refine ⟨n, by omega, by omega, grow (3*t) n (by omega) ?_⟩
  refine ⟨20, ?_⟩
  rw [pow_mul, show (4:ℕ)^3=64 by decide]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/CollatzConjecture.collatz_conjecture.R3.H1.R2.H1.lean#L17-L21 (via LTS Wiki)
theorem pair_sum (F : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range (2 * n), F i = ∑ i ∈ range n, (F (2 * i) + F (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]; omega

/-- The even branch consumes one binary digit. Each odd branch consumes two.
All three resulting progressions again have odd common difference. -/
theorem branch_mass (g : ℕ → ℕ) (hg : g = (fun x : ℕ => if x % 2 = 0 then x/2 else if x % 4 = 1 then (7*x+1)/4 else (7*x-1)/4))
    (W : ℕ → ℕ → ℕ) (hw : ∀ k x, W (k+1) x = (if x%2=0 then 9 else 11) * W k (g x))
    (k a d : ℕ) (hd : Odd d)
    (ih : ∀ b e : ℕ, Odd e → ∑ i ∈ range (4^k), W k (b+e*i) = 40^k) :
    ∑ i ∈ range (2*4^k), W (k+1) (a+2*(d*i)) =
      (if a%2=0 then 18 else 22) * 40^k := by
  by_cases ha : a%2=0
  · have e (i : ℕ) : W (k+1) (a+2*(d*i)) = 9*W k (a/2+d*i) := by
      rw [hw, if_pos (by omega), show g (a+2*(d*i)) = a/2+d*i by
        rw [hg]; dsimp only; split_ifs <;> omega]
    simp_rw [e]
    rw [← mul_sum, two_mul, sum_range_add, ih _ _ hd, if_pos ha]
    have sh (i : ℕ) : a/2 + d*(4^k+i) = (a/2+d*4^k)+d*i := by ring
    simp_rw [sh]
    rw [ih _ _ hd]
    ring
  · have part (b : ℕ) (hb : b%2 ≠ 0) :
        ∑ i ∈ range (4^k), W (k+1) (b+4*(d*i)) = 11*40^k := by
      have e (i : ℕ) : W (k+1) (b+4*(d*i)) = 11*W k (g b+7*d*i) := by
        rw [hw, if_neg (by omega), show g (b+4*(d*i)) = g b+7*d*i by
          rw [hg, mul_assoc 7 d i]; dsimp only; split_ifs <;> omega]
      simp_rw [e]
      rw [← mul_sum, ih _ _ ((by decide : Odd 7).mul hd)]
    have he (i : ℕ) : a+2*(d*(2*i)) = a+4*(d*i) := by ring
    have ho (i : ℕ) : a+2*(d*(2*i+1)) = (a+2*d)+4*(d*i) := by ring
    rw [pair_sum, sum_add_distrib, if_neg ha]
    simp_rw [he, ho]
    rw [part a ha, part (a+2*d) (by omega)]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/CollatzConjecture.collatz_conjecture.R3.H1.R2.H1.lean#L45-L58 (via LTS Wiki)
/-- Exact multiplicative mass over an arbitrary progression of odd difference.
The weights 11 and 9 test for an odd frequency of at least 11/20. -/
theorem mass (g : ℕ → ℕ) (hg : g = (fun x : ℕ => if x % 2 = 0 then x/2 else if x % 4 = 1 then (7*x+1)/4 else (7*x-1)/4))
    (W : ℕ → ℕ → ℕ) (hz : ∀ x, W 0 x = 1)
    (hw : ∀ k x, W (k+1) x = (if x%2=0 then 9 else 11) * W k (g x))
    (k b d : ℕ) (hd : Odd d) :
    ∑ i ∈ range (4^k), W k (b+d*i) = 40^k := by
  induction k generalizing b d with
  | zero => simp [hz]
  | succ k ih =>
    rw [show 4^(k+1) = 2*(2*4^k) by ring, pair_sum, sum_add_distrib]
    have he (i : ℕ) : b+d*(2*i) = b+2*(d*i) := by ring
    have ho (i : ℕ) : b+d*(2*i+1) = (b+d)+2*(d*i) := by ring
    simp_rw [he, ho]
    rw [branch_mass g hg W hw k b d hd ih, branch_mass g hg W hw k (b+d) d hd ih, pow_succ]
    obtain ⟨c,hc⟩ := hd
    split_ifs <;> omega

theorem weight_step (g : ℕ → ℕ) (k x : ℕ) :
    let W := fun r y : ℕ =>
      let j := ((range r).filter (fun i => g^[i] y % 2 = 1)).card
      11^j * 9^(r-j)
    W (k+1) x = (if x%2=0 then 9 else 11) * W k (g x) := by
  let j := ((range k).filter (fun i => g^[i] (g x) % 2 = 1)).card
  have hj : j ≤ k := (card_filter_le _ _).trans (card_range k).le
  have e : ((range (k+1)).filter (fun i => g^[i] x % 2 = 1)).card =
      j + (if x % 2 = 1 then 1 else 0) := by
    have count (k y : ℕ) : ((range k).filter (fun i => g^[i] y % 2 = 1)).card =
        ∑ i ∈ range k, if g^[i] y % 2 = 1 then 1 else 0 := by simp
    unfold j
    rw [count, count, sum_range_succ']
    rfl
  dsimp only
  rw [e]
  change _ = _ * (11^j * 9^(k-j))
  by_cases h : x%2=0
  · rw [if_pos h, if_neg (show x%2 ≠ 1 by omega), add_zero,
      show k+1-j = k-j+1 by omega]
    ring
  · rw [if_neg h, if_pos (show x%2 = 1 by omega), show k+1-(j+1) = k-j by omega]
    ring

/-- A uniform exponential bound on the number of high-odd-frequency
prefixes in any progression of odd difference. Relative to the block
size the bound is (10^20 / (11^11 * 9^9))^m, with base below 0.905. -/
theorem sparse (g : ℕ → ℕ) (hg : g = (fun x : ℕ => if x % 2 = 0 then x/2 else if x % 4 = 1 then (7*x+1)/4 else (7*x-1)/4))
    (m b d : ℕ) (hd : Odd d) (s : Finset ℕ) (hs : s ⊆ range (4^(20*m)))
    (hfreq : ∀ i ∈ s, 11*m ≤ ((range (20*m)).filter (fun j => g^[j] (b+d*i) % 2 = 1)).card) :
    s.card * (11^11 * 9^9)^m ≤ 40^(20*m) := by
  let W := fun r y : ℕ =>
    let j := ((range r).filter (fun i => g^[i] y % 2 = 1)).card
    11^j * 9^(r-j)
  have hw := mass g hg W (by intro x; simp [W]) (weight_step g) (20*m) b d hd
  calc
    _ = ∑ _i ∈ s, (11^11 * 9^9)^m := by simp
    _ ≤ ∑ i ∈ s, W (20*m) (b+d*i) := by
      apply sum_le_sum
      intro i hi
      let j := ((range (20*m)).filter (fun k => g^[k] (b+d*i) % 2 = 1)).card
      have high : 11*m ≤ j := hfreq i hi
      have top : j ≤ 20*m := (card_filter_le _ _).trans (card_range _).le
      change (11^11 * 9^9)^m ≤ 11^j * 9^(20*m-j)
      rw [mul_pow, ← pow_mul, ← pow_mul,
        show 9*m = (j-11*m)+(20*m-j) by omega, pow_add, ← mul_assoc]
      apply Nat.mul_le_mul_right
      calc
        _ ≤ 11^(11*m) * 11^(j-11*m) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 9 ≤ 11) _)
        _ = 11^j := by rw [← pow_add, Nat.add_sub_of_le high]
    _ ≤ ∑ i ∈ range (4^(20*m)), W (20*m) (b+d*i) :=
      sum_le_sum_of_subset_of_nonneg hs (by intros; omega)
    _ = _ := hw

theorem prefix_limit (g : ℕ → ℕ) (hg : g = (fun x : ℕ => if x % 2 = 0 then x/2 else if x % 4 = 1 then (7*x+1)/4 else (7*x-1)/4))
    (x : ℕ) (hx : 1 < x) (stay : ∀ i, x ≤ g^[i] x) :
    (∀ i, 65536 ≤ g^[i] x) ∧
    ∀ m : ℕ, 0 < m → 11*m < ((range (20*m)).filter (fun j => g^[j] x % 2 = 1)).card := by
  have bound : 65536 ≤ x := by
    by_contra! h
    obtain ⟨k,hk⟩ := small_drop g hg x hx h
    exact (not_lt_of_ge (stay k)) hk
  have big : ∀ i, 65536 ≤ g^[i] x := fun i => bound.trans (stay i)
  refine ⟨big, ?_⟩
  intro m hm
  have e := odd_excess g hg x (20*m) big (by omega) (stay _)
  omega

/-- In every block of length 4^(20*m) on an odd-step progression the
fraction of starts above 1 which never drop is at most (905/1000)^m. -/
theorem rare (g : ℕ → ℕ) (hg : g = (fun x : ℕ => if x % 2 = 0 then x/2 else if x % 4 = 1 then (7*x+1)/4 else (7*x-1)/4))
    (m b d : ℕ) (hd : Odd d) (s : Finset ℕ) (hs : s ⊆ range (4^(20*m)))
    (h : ∀ i ∈ s, 1 < b+d*i ∧ ∀ k, b+d*i ≤ g^[k] (b+d*i)) :
    1000^m * s.card ≤ 905^m * 4^(20*m) := by
  have hfreq : ∀ i ∈ s, 11*m ≤ ((range (20*m)).filter
      (fun j => g^[j] (b+d*i) % 2 = 1)).card := by
    intro i hi
    obtain ⟨hx,stay⟩ := h i hi
    by_cases hm : 0 < m
    · exact ((prefix_limit g hg _ hx stay).2 m hm).le
    · omega
  have p := sparse g hg m b d hd s hs hfreq
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (11^11*9^9 : ℕ)^m)
  calc
    _ = 1000^m * (s.card * (11^11*9^9)^m) := by rw [mul_assoc]
    _ ≤ 1000^m * 40^(20*m) := Nat.mul_le_mul_left _ p
    _ = (1000*40^20)^m := by rw [mul_pow, pow_mul]
    _ ≤ (905*4^20 * (11^11*9^9))^m := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [mul_pow, mul_pow 905, pow_mul 4]

/-- Exclude long primitive cycles. The only possible lengths are
197*a + 835*b with a,b positive (hence at least 1032). -/
def H1 : Prop :=
  ∀ g : ℕ → ℕ, g = (fun x : ℕ => if x % 2 = 0 then x/2 else if x % 4 = 1 then (7*x+1)/4 else (7*x-1)/4) →
  ∀ x : ℕ, (∀ i, 65536 ≤ g^[i] x) →
  ∀ a b : ℕ, 0 < a → 0 < b → Function.minimalPeriod g x ≠ 197*a+835*b

/-- For an injective high orbit in the specified classes, find a
prefix of length 20*m with odd proportion at most 11/20. -/
def H2 : Prop :=
  ∀ g : ℕ → ℕ, g = (fun x : ℕ => if x % 2 = 0 then x/2 else if x % 4 = 1 then (7*x+1)/4 else (7*x-1)/4) →
  ∀ n : ℕ, n % 8 = 3 → n % 64 ∉ ([5,13,51,59] : List ℕ) →
    n % 343 ∉ ([36,50,111,146,197,232,293,307,4,39,143,157,186,200,304,339] : List ℕ) →
    (n % 7 ≠ 2 ∧ n % 7 ≠ 5 ∧ n % 49 ∉ ([8,20,29,41] : List ℕ)) →
    (∀ i, 65536 ≤ g^[i] n) → Function.Injective (fun i : ℕ => g^[i] n) →
    ∃ m : ℕ, 0 < m ∧ ((range (20*m)).filter (fun i => g^[i] n % 2 = 1)).card ≤ 11*m

theorem distinct (h : H1) (g : ℕ → ℕ) (hg : g = (fun x : ℕ => if x % 2 = 0 then x/2 else if x % 4 = 1 then (7*x+1)/4 else (7*x-1)/4))
    (n : ℕ) (big : ∀ i, 65536 ≤ g^[i] n) :
    Function.Injective (fun i : ℕ => g^[i] n) := by
  have strict (i j : ℕ) (lt : i < j) (eq : g^[i] n = g^[j] n) : False := by
    let x := g^[i] n
    have per : Function.IsPeriodicPt g (j-i) x := by
      change g^[j-i] (g^[i] n) = g^[i] n
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel lt.le, ← eq]
    have bx (k : ℕ) : 65536 ≤ g^[k] x := by
      unfold x
      rw [← Function.iterate_add_apply]
      exact big _
    let p := Function.minimalPeriod g x
    have hp : 0 < p := per.minimalPeriod_pos (by omega)
    have ret : g^[p] x = x := Function.iterate_minimalPeriod
    let r := ((range p).filter (fun k => g^[k] x % 2 = 1)).card
    have left : 462*p < 835*r := odd_excess g hg x p bx hp ret.ge
    have right : 197*r < 109*p := (period_window g hg x p bx hp ret).2
    apply h g hg x bx (835*r-462*p) (109*p-197*r) (by omega) (by omega)
    change p = _
    omega
  intro i j eq
  rcases lt_trichotomy i j with lt | e | gt
  · exact (strict i j lt eq).elim
  · exact e
  · exact (strict j i gt eq.symm).elim

theorem main : H1 → H2 → OMA.R_arxiv_1807_00908_R2.H1 := by
  intro hcyc hfreq n hn h64 h343 h7
  let g := (fun x : ℕ => if x % 2 = 0 then x/2 else if x % 4 = 1 then (7*x+1)/4 else (7*x-1)/4)
  have ge : 1 < n := by omega
  by_contra bad
  have stay (i : ℕ) : n ≤ g^[i] n := by
    obtain ⟨hp,r,hr⟩ := iterate_lift g rfl n i (by omega)
    exact le_of_not_gt (fun hl => bad ⟨g^[i] n,hp,hl,r,0,hr⟩)
  obtain ⟨big,excess⟩ := prefix_limit g rfl n ge stay
  obtain ⟨m,hm,low⟩ := hfreq g rfl n hn h64 h343 h7 big (distinct hcyc g rfl n big)
  exact (excess m hm).not_ge low

end OMA.R_arxiv_1807_00908_R2_H1_R1
