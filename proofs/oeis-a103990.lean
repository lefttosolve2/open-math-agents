import OMAStatements.S_oeis_a103990

/-!
# Evaluation at zero by keeping two pole orders

Sources: https://oeis.org/A103990, https://oeis.org/A103991 and the
cubeDistanceIntegrand notebook by Michael Trott linked by MathWorld.
Conjecture: Gerald McGarvey. Credit: @czm111111.
Related statement proposals: @darad124 (#102323), @science-prince (#273094).

Put E = exp(-x^2), G = sqrt(pi) erf(x)/2, V = E - 1 + 2xG.
The key cancellation V' = 2G survives termwise reduction as long as every
expanded pole still has order at least two. For V^n E^a G^b write d = 2n+b.
We first prove vanishing below d at orders of matching parity, and compute
the value at order d independently of a. At order d+2 and a = 0 the answer
becomes quadratic in n for fixed d. The recurrence verifies that formula
without summing the expanded trinomial or assuming the desired endpoint.
-/

noncomputable section
namespace OMA.Trott

open OMA.S_oeis_a103990

lemma peel (n k a b : ℕ) :
    (n : ℚ) * expand n (k+1) a b =
      (n : ℚ) * (expand (n-1) (k+1) (a+1) b - expand (n-1) (k+1) a b +
        2 * expand (n-1) k a (b+1)) := by
  cases n with
  | zero => simp
  | succ n => rw [expand, Nat.add_sub_cancel, Nat.add_sub_cancel]

/- The termwise integration-by-parts identity in the V basis. -/
set_option maxHeartbeats 600000 in
lemma parts (n k a b : ℕ) (h : n ≤ k) :
    ((k : ℚ)+1) * expand n (k+2) a b =
      b * expand n (k+1) (a+1) (b-1) - 2*a * expand n k a b +
        2*n * expand (n-1) (k+1) a (b+1) := by
  induction n generalizing k a b with
  | zero =>
    simp only [expand, term, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    field_simp
  | succ n ih =>
    obtain _ | k := k
    · omega
    have h' : n ≤ k := by omega
    have h1 := ih (k+1) (a+1) b (by omega)
    have h2 := ih (k+1) a b (by omega)
    have h3 := ih k a (b+1) h'
    have h4 := peel n (k+1) a (b+1)
    simp only [expand]
    simp only [Nat.add_sub_cancel] at h3 ⊢
    cases b <;> push_cast at h1 h2 h3 h4 ⊢ <;>
      linear_combination h1 - h2 + 2 * h3 - 2 * h4

/-- Value at the regular order d = 2n+b. -/
def regular (n d : ℕ) : ℚ :=
  if d = 0 then 1 else (d : ℚ) - 2 * n / ((d : ℚ)-1)

lemma regularStep {n k b : ℕ} (h : 2*n+b = k+2) (hn : n ≤ k) :
    ((k : ℚ)+1) * regular n (k+2) =
      b * regular n (k+1) + 2*n * regular (n-1) (k+1) := by
  obtain _ | k := k
  · have hn' : n = 0 := by omega
    have hb : b = 2 := by omega
    norm_num [hn', hb, regular]
  have hb : (b : ℚ) = (k : ℚ)+1+2-2*n := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show b+2*n = k+1+2 by omega)
  cases n <;> simp only [regular, Nat.succ_ne_zero,
    if_false, Nat.add_sub_cancel] <;> rw [hb] <;> push_cast <;>
    simp only [show (k:ℚ)+1+2-1 = k+2 by ring, add_sub_cancel_right] <;>
    field_simp <;> ring

lemma orderZero (n a b : ℕ) :
    expand n 0 a b = if n = 0 ∧ b = 0 then 1 else 0 := by
  induction n generalizing a b with
  | zero => simp [expand, term]
  | succ n ih => simp [expand, ih]

/- The lower matched-parity orders vanish. At order d the answer is
independent of the extra Gaussian exponent a. -/
set_option maxHeartbeats 900000 in
lemma regularOrZero (k n a b : ℕ) (le : k ≤ 2*n+b) (par : k%2 = b%2) :
    expand n k a b = if k = 2*n+b then regular n k else 0 := by
  induction k using Nat.strong_induction_on generalizing n a b with
  | h k ih =>
    induction n using Nat.strong_induction_on generalizing a b with
    | h n jh =>
      by_cases small : k < n+2
      · by_cases same : k = 2*n+b
        · have cases : (n = 0 ∧ b = 0) ∨ (n = 0 ∧ b = 1) ∨ (n = 1 ∧ b = 0) := by omega
          rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
            subst k <;> norm_num [expand, term, regular]
          ring
        rw [if_neg same]
        obtain _ | k := k
        · rw [orderZero, if_neg (by omega)]
        obtain _ | n := n
        · have h : k = 0 := by omega
          subst k
          rw [expand, term, if_neg (by omega)]
        rw [expand, Nat.add_sub_cancel]
        rw [jh n (by omega) (a+1) b (by omega) par,
          jh n (by omega) a b (by omega) par,
          ih k (by omega) n a (b+1) (by omega) (by omega),
          if_neg (show k ≠ 2*n+(b+1) by omega)]
        ring
      obtain _ | _ | k := k
      · omega
      · omega
      apply mul_left_cancel₀ (show (k : ℚ)+1 ≠ 0 by positivity)
      rw [parts n k a b (by omega), ih k (by omega) n a b (by omega) (by omega),
        if_neg (show k ≠ 2*n+b by omega)]
      have hb : (b : ℚ) * expand n (k+1) (a+1) (b-1) =
          b * (if k+2 = 2*n+b then regular n (k+1) else 0) := by
        by_cases b0 : b = 0
        · simp [b0]
        rw [ih (k+1) (by omega) n (a+1) (b-1) (by omega) (by omega)]
        split_ifs <;> first | rfl | omega
      have hn : 2*(n : ℚ) * expand (n-1) (k+1) a (b+1) =
          2*n * (if k+2 = 2*n+b then regular (n-1) (k+1) else 0) := by
        by_cases n0 : n = 0
        · simp [n0]
        rw [ih (k+1) (by omega) (n-1) a (b+1) (by omega) (by omega)]
        split_ifs <;> first | rfl | omega
      rw [hb, hn, mul_zero, sub_zero]
      split
      · exact (regularStep (by omega) (by omega)).symm
      · ring

lemma atOrder (n b a : ℕ) :
    expand n (2*n+b) a b = regular n (2*n+b) := by
  rw [regularOrZero _ _ _ _ le_rfl (by omega), if_pos rfl]

/-- Order d+2 for a = 0. The value at d = 0 is zero by rational division. -/
def pole (n d : ℕ) : ℚ :=
  let t := (d : ℚ)
  (-2*t^2*(t^2+5) + n*(3*t^3+5*t^2+20*t-8) - (6*t+16)*(n : ℚ)^2) /
    (6*t*(t+1))

set_option maxHeartbeats 900000 in
lemma poleStep (n b d : ℕ) (h : 2*n+b = d) (hd : 1 ≤ d) :
    ((d : ℚ)+1) * pole n d =
    b * (pole n (d-1) + regular (n+1) (d+1) - 2*regular n d) +
      2*n * pole (n-1) (d-1) := by
  by_cases one : d = 1
  · have n0 : n = 0 := by omega
    have b1 : b = 1 := by omega
    norm_num [one, n0, b1, pole, regular]
  have hp : 0 < (d : ℚ)-1 := by
    have h' : (1 : ℚ) < d := by exact_mod_cast (show 1 < d by omega)
    linarith
  have hd' : 0 < (d : ℚ) := by exact_mod_cast hd
  have hb : (b : ℚ) = d - 2*(n : ℚ) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show b+2*n = d by omega)
  rw [hb]
  simp only [pole, regular, if_neg (show d ≠ 0 by omega), if_neg (show d+1 ≠ 0 by omega),
    Nat.cast_sub hd, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, sub_add_cancel]
  cases n <;> simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    mul_zero, zero_mul, sub_zero, add_zero] <;> field_simp <;> ring

/-- Replace the extra Gaussian using E = 1 + V - 2xG. -/
lemma gaussian (n d b : ℕ) (hd : 2*n+b = d) (hb : 0 < b) :
    expand n (d+1) 1 (b-1) = expand n (d+1) 0 (b-1) +
      regular (n+1) (d+1) - 2*regular n d := by
  have h1 : expand (n+1) (d+1) 0 (b-1) = regular (n+1) (d+1) := by
    rw [regularOrZero _ _ _ _ (by omega) (by omega), if_pos (by omega)]
  have h2 : expand n d 0 b = regular n d := by
    rw [← hd, atOrder]
  rw [expand, Nat.add_sub_cancel, Nat.sub_add_cancel hb, h2] at h1
  change expand n (d+1) 1 (b-1) - _ + _ = _ at h1
  linear_combination h1

lemma atPole (d n b : ℕ) (hd : 2*n+b = d) :
    expand n (d+2) 0 b = pole n d := by
  induction d generalizing n b with
  | zero =>
    have n0 : n = 0 := by omega
    have b0 : b = 0 := by omega
    norm_num [n0, b0, expand, term, pole]
  | succ d ih =>
    apply mul_left_cancel₀ (show ((d+1 : ℕ) : ℚ)+1 ≠ 0 by positivity)
    rw [parts _ _ _ _ (by omega), poleStep _ _ _ hd (by omega)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, Nat.add_sub_cancel]
    congr 1
    · by_cases b0 : b = 0
      · simp [b0]
      rw [gaussian n (d+1) b hd (by omega)]
      rw [ih n (b-1) (by omega)]
    · by_cases n0 : n = 0
      · simp [n0]
      rw [ih (n-1) (b+1) (by omega)]

end OMA.Trott

open OMA.S_oeis_a103990 OMA.Trott

theorem OMA.solution : type_of% @OMA.S_oeis_a103990.main := by
  intro n hn
  unfold a b
  rw [Rat.num_div_den, endpoint, atPole (2*n) n 0 (by omega)]
  have hp : (0 : ℚ) < n := by exact_mod_cast hn
  norm_num [term, pole]
  field_simp
  ring

end
