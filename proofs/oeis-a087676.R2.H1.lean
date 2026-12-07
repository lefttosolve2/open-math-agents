import OMAReductions.R_oeis_a087676_R2
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

namespace OMA.A087676GlobalDensity

def orbit (n j : ℕ) : ℕ := (fun x : ℕ => n*x/3)^[j] 1

private theorem orbit_succ (n j : ℕ) : orbit n (j+1) = n*orbit n j/3 :=
  Function.iterate_succ_apply' (fun x : ℕ => n*x/3) j 1

private theorem div_modEq {x y d : ℕ} (h : x ≡ y [MOD 3*d]) :
    x/3 ≡ y/3 [MOD d] := by
  change x % (3*d) = y % (3*d) at h
  change x/3 % d = y/3 % d
  rw [← Nat.mod_mul_right_div_self x 3 d, ← Nat.mod_mul_right_div_self y 3 d, h]

/- The linear-response calculation is also the proof in
`proofs/oeis-a087676.R1.H1.R2.H1.lean` for the upstream lift reduction. -/
private theorem linear_response (n i j t : ℕ) :
    orbit (n+3^(i+1+j)*t) (i+1) ≡ orbit n (i+1) + 3^j*n^i*t [MOD 3^(j+1)] := by
  induction i generalizing j with
  | zero =>
    simp only [Nat.zero_add, orbit, Function.iterate_one, mul_one, pow_zero]
    rw [show 3^(1+j)*t = 3*(3^j*t) by ring, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
  | succ i ih =>
    let m := n+3^(i+1+1+j)*t
    have lift : m = n+3^(i+1+(j+1))*t := by
      dsimp [m]
      rw [show i+1+1+j = i+1+(j+1) by omega]
    have front : m ≡ n [MOD 3^(j+2)] := by
      apply Nat.add_modEq_left_iff.mpr
      exact dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) _
    have prev : orbit m (i+1) ≡ orbit n (i+1) + 3^(j+1)*n^i*t [MOD 3^(j+2)] := by
      rw [lift]
      exact ih (j+1)
    have product := front.mul prev
    rw [show 3^(j+2) = 3*3^(j+1) by ring] at product
    have divided := div_modEq product
    rw [show n*(orbit n (i+1)+3^(j+1)*n^i*t) =
      n*orbit n (i+1)+3*(3^j*n^(i+1)*t) by ring,
      Nat.add_mul_div_left _ _ (by decide : 0 < 3)] at divided
    simpa only [m, Nat.succ_eq_add_one, orbit_succ] using divided

/-- The first test concerns the multiplier; the subsequent tests concern the orbit. -/
def test : ℕ → ℕ → ℕ
  | 0, n => n
  | j+1, n => orbit n (j+1)

def live : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n => if test k n % 3 = 0 then 0 else live k n

def survives (k n : ℕ) : Prop := live k n = 1

instance survivesDecidable (k n : ℕ) : Decidable (survives k n) := by
  unfold survives
  infer_instance

private theorem test_shift (n j k t : ℕ) (hjk : j < k) :
    test j (n+3^k*t) ≡ test j n [MOD 3] := by
  cases j with
  | zero =>
    apply Nat.add_modEq_left_iff.mpr
    exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
  | succ j =>
    let e := k-(j+1)
    have he : j+1+e=k := by dsimp [e]; omega
    have hepos : 0 < e := by dsimp [e]; omega
    have hh := linear_response n j e t
    rw [he] at hh
    exact (hh.of_dvd (dvd_pow_self 3 (by omega))).trans
      (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_pow_self 3 hepos.ne') _) _))

theorem live_shift (n k l t : ℕ) (h : k ≤ l) :
    live k (n+3^l*t) = live k n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (if test k (n+3^l*t)%3=0 then 0 else live k (n+3^l*t)) =
      if test k n%3=0 then 0 else live k n
    have same := test_shift n k l t (by omega)
    change test k (n+3^l*t)%3 = test k n%3 at same
    rw [same, ih (by omega)]

private theorem live_le_one (k n : ℕ) : live k n ≤ 1 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [live]; split <;> omega

theorem survives_iff_tests (k n : ℕ) : survives k n ↔ ∀ j < k, test j n % 3 ≠ 0 := by
  induction k with
  | zero => simp [survives, live]
  | succ k ih =>
    have split : (∀ j < k+1, test j n % 3 ≠ 0) ↔
        (∀ j < k, test j n % 3 ≠ 0) ∧ test k n % 3 ≠ 0 := by
      constructor
      · intro h
        exact ⟨fun j hj => h j (by omega), h k (by omega)⟩
      · rintro ⟨h, hk⟩ j hj
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · exact h j hlt
        · exact hk
    rw [split, ← ih]
    unfold survives
    rw [live]
    by_cases h : test k n%3 = 0 <;> simp [h]

theorem survives_iff_not_dvd {k n : ℕ} (hk : 0 < k) :
    survives k n ↔ (¬ 3 ∣ n) ∧ ∀ j : ℕ, 1 ≤ j → j < k → ¬ 3 ∣ orbit n j := by
  rw [survives_iff_tests]
  constructor
  · intro h
    refine ⟨by simpa only [test, Nat.dvd_iff_mod_eq_zero] using h 0 hk, ?_⟩
    intro j hj hjk
    cases j with
    | zero => omega
    | succ j => simpa only [test, Nat.dvd_iff_mod_eq_zero] using h (j+1) hjk
  · rintro ⟨h0,hs⟩ (j | j) hj
    · simpa only [test, Nat.dvd_iff_mod_eq_zero] using h0
    · simpa only [test, Nat.dvd_iff_mod_eq_zero] using hs (j+1) (by omega) hj

private theorem branch (k n t : ℕ) :
    live (k+2) (n+3^(k+1)*t) =
      if (orbit n (k+1)+n^k*t)%3=0 then 0 else live (k+1) n := by
  have hr := linear_response n k 0 t
  simp only [Nat.add_zero, pow_zero, one_mul] at hr
  change orbit (n+3^(k+1)*t) (k+1)%3 = (orbit n (k+1)+n^k*t)%3 at hr
  change (if orbit (n+3^(k+1)*t) (k+1)%3=0 then 0 else live (k+1) (n+3^(k+1)*t)) = _
  rw [hr, live_shift n (k+1) (k+1) t le_rfl]

private theorem three_residues (a b w : ℕ) (hb : b%3 ≠ 0) :
    (if a%3=0 then 0 else w) + (if (a+b)%3=0 then 0 else w) +
      (if (a+(b+b))%3=0 then 0 else w) = 2*w := by
  let r := a%3
  let s := b%3
  have har : r ≡ a [MOD 3] := Nat.mod_mod _ _
  have hbs : s ≡ b [MOD 3] := Nat.mod_mod _ _
  have h₁ : (r+s)%3 = (a+b)%3 := har.add hbs
  have h₂ : (r+(s+s))%3 = (a+(b+b))%3 := har.add (hbs.add hbs)
  rw [← h₁, ← h₂]
  change (if r=0 then 0 else w) + _ + _ = _
  have hr : r=0 ∨ r=1 ∨ r=2 := by
    have := Nat.mod_lt a (by decide : 0 < 3)
    dsimp [r]
    omega
  have hs : s=1 ∨ s=2 := by
    have := Nat.mod_lt b (by decide : 0 < 3)
    dsimp [s]
    omega
  rcases hr with hr | hr | hr <;> rcases hs with hs | hs <;> simp [hr,hs,two_mul]

private theorem three (k n : ℕ) :
    live (k+1) n + live (k+1) (n+3^k) + live (k+1) (n+(3^k+3^k)) = 2*live k n := by
  cases k with
  | zero => exact three_residues n 1 1 (by decide)
  | succ k =>
    have h0 := branch k n 0
    have h1 := branch k n 1
    have h2 := branch k n 2
    simp only [Nat.mul_zero, add_zero, Nat.mul_one, Nat.mul_two] at h0 h1 h2
    rw [h0,h1,h2]
    by_cases hz : live (k+1) n = 0
    · simp [hz]
    · have h1 : live (k+1) n = 1 := by have := live_le_one (k+1) n; omega
      have hn : n % 3 ≠ 0 := (survives_iff_tests (k+1) n).mp h1 0 (by omega)
      have hpow : n^k % 3 ≠ 0 := fun h => hn (Nat.mod_eq_zero_of_dvd
        (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)))
      exact three_residues (orbit n (k+1)) (n^k) (live (k+1) n) hpow

/-- In a complete modulus, the indicator sum is exactly `2^k`. -/
theorem surviving_residues (k : ℕ) : ∑ n ∈ Finset.range (3^k), live k n = 2^k := by
  induction k with
  | zero => simp [live]
  | succ k ih =>
    have part : 3^(k+1)=(3^k+3^k)+3^k := by ring
    rw [part,Finset.sum_range_add,Finset.sum_range_add,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    simp_rw [show ∀ n : ℕ, 3^k+n=n+3^k from fun n => Nat.add_comm _ _,
      show ∀ n : ℕ, (3^k+3^k)+n=n+(3^k+3^k) from fun n => Nat.add_comm _ _,three]
    rw [← Finset.mul_sum,ih,pow_succ,Nat.mul_comm]

private theorem count_eq_sum (k N : ℕ) :
    ((Finset.range N).filter (survives k)).card = ∑ n ∈ Finset.range N, live k n := by
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases h : live k n = 1
  · simp [survives,h]
  · have h0 : live k n = 0 := by have := live_le_one k n; omega
    simp [survives,h0]

theorem count_surviving_residues (k : ℕ) :
    ((Finset.range (3^k)).filter (survives k)).card = 2^k :=
  (count_eq_sum k _).trans (surviving_residues k)

private theorem whole_blocks (k b : ℕ) : ∑ n ∈ Finset.range (3^k*b), live k n = b*2^k := by
  induction b with
  | zero => simp
  | succ b ih =>
    have shifted (n : ℕ) : live k (3^k*b+n)=live k n := by
      rw [Nat.add_comm]
      exact live_shift n k k b le_rfl
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp_rw [shifted]
    rw [surviving_residues, Nat.succ_mul]

/-- A prefix of length `N` is covered by at most `N/3^k+1` complete periods. -/
theorem count_survivors_bound (k N : ℕ) :
    ((Finset.range N).filter (survives k)).card ≤ (N/3^k+1)*2^k := by
  have room : N ≤ 3^k*(N/3^k+1) := by
    have total := Nat.div_add_mod N (3^k)
    have rem := Nat.mod_lt N (pow_pos (by decide : 0 < (3 : ℕ)) k)
    rw [Nat.mul_succ]
    omega
  rw [count_eq_sum, ← whole_blocks k (N/3^k+1)]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hx => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) room))
    (by intros; omega)

end OMA.A087676GlobalDensity

namespace A087676DensityBridge

open OMA.S_oeis_a087676 (b)

/- This conversion from the rational recurrence to its integer quotients is from R1. -/
lemma floor_third (N : ℕ) : ⌊((N : ℚ) / 3)⌋ = ((N / 3 : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff]
  have h := Nat.div_add_mod N 3
  have hr : N % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hq : ((N : ℕ) : ℚ) = 3 * ((N / 3 : ℕ) : ℚ) + ((N % 3 : ℕ) : ℚ) := by exact_mod_cast h.symm
  have hr' : ((N % 3 : ℕ) : ℚ) < 3 := by exact_mod_cast hr
  have hr0 : (0 : ℚ) ≤ ((N % 3 : ℕ) : ℚ) := by positivity
  rw [Int.cast_natCast]
  constructor
  · rw [hq]; linarith
  · rw [hq]; linarith

lemma b_step (n k c : ℕ) (h : b n k = ((n * c : ℕ) : ℚ) / 3) :
    b n (k + 1) = ((n * (n * c / 3) : ℕ) : ℚ) / 3 := by
  rw [b, h, floor_third]
  simp only [Int.cast_natCast, Nat.cast_mul]
  ring

lemma reach_of_iter (n : ℕ) : ∀ i k c : ℕ, b n k = ((n * c : ℕ) : ℚ) / 3 →
    3 ∣ n * (fun x => n * x / 3)^[i] c → ∃ k' : ℕ, ∃ m : ℤ, b n k' = (m : ℚ) := by
  intro i
  induction i with
  | zero =>
    intro k c hb hd
    obtain ⟨t, ht⟩ := hd
    refine ⟨k, t, ?_⟩
    simp only [Function.iterate_zero, id] at ht
    rw [hb, ht]; push_cast; ring
  | succ i ih =>
    intro k c hb hd
    rw [Function.iterate_succ_apply] at hd
    exact ih (k + 1) (n * c / 3) (b_step n k c hb) hd

private theorem power_growth (k : ℕ) : (k+2)*2^k≤2*3^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,pow_succ]
    nlinarith only [ih,Nat.zero_le (k*2^k)]

theorem noTestDivides {n j : ℕ} (h : ∀ i : ℕ, ∀ z : ℤ, b n i ≠ (z : ℚ)) :
    ¬ 3 ∣ n * (fun x : ℕ => n*x/3)^[j] 1 := by
  intro hd
  obtain ⟨i, m, hm⟩ := reach_of_iter n j 0 1 (by simp [b]) hd
  exact h i m hm

private theorem value (n j : ℕ) :
    b n j = ((n * (fun x : ℕ => n*x/3)^[j] 1 : ℕ) : ℚ) / 3 := by
  induction j with
  | zero => simp [b]
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact b_step n j _ ih

private theorem divides_of_integer {n j : ℕ} (h : ∃ z : ℤ, b n j = (z : ℚ)) :
    3 ∣ n * (fun x : ℕ => n*x/3)^[j] 1 := by
  obtain ⟨z, hz⟩ := h
  rw [value] at hz
  have hQ : ((n * (fun x : ℕ => n*x/3)^[j] 1 : ℕ) : ℚ) = 3 * z := by linarith
  have hZ : ((n * (fun x : ℕ => n*x/3)^[j] 1 : ℕ) : ℤ) = 3 * z := by exact_mod_cast hQ
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
/-- The parameter 1143054251 reaches its first integer at index 55. -/
theorem firstInteger55 : (∃ z : ℤ, b 1143054251 55 = (z : ℚ)) ∧
    ∀ j < 55, ¬ ∃ z : ℤ, b 1143054251 j = (z : ℚ) := by
  constructor
  · have hd : 3 ∣ 1143054251 * (fun x : ℕ => 1143054251*x/3)^[55] 1 := by decide +kernel
    obtain ⟨m, hm⟩ := hd
    refine ⟨m, ?_⟩
    rw [value, hm]
    push_cast
    ring
  · intro j hj h
    have noHit : ∀ i : Fin 55, ¬ 3 ∣ 1143054251 * (fun x : ℕ => 1143054251*x/3)^[i.val] 1 :=
      by decide +kernel
    exact noHit ⟨j, hj⟩ (divides_of_integer h)

/-- The uniform geometric residue estimate implies natural density zero. -/
theorem density_from_bound (count : ℕ → ℕ)
    (bounds : ∀ k N, count N ≤ (N / 3^k + 1) * 2^k) (D : ℕ) :
    ∃ threshold : ℕ, ∀ N ≥ threshold, D * count N ≤ N := by
  let k := 4 * D
  refine ⟨3^k, ?_⟩
  intro N hN
  have growth : 2 * (D * 2^k) ≤ 3^k := by
    have prior := power_growth k
    dsimp [k] at prior ⊢
    nlinarith only [prior, Nat.zero_le (2^(4*D))]
  let blocks := N / 3^k + 1
  have cover : blocks * 3^k ≤ 2*N := by
    dsimp [blocks]
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self N (3^k)
    omega
  have cap : 2 * (D * (blocks * 2^k)) ≤ 2*N := calc
    _ = blocks * (2 * (D * 2^k)) := by ring
    _ ≤ blocks * 3^k := Nat.mul_le_mul_left _ growth
    _ ≤ _ := cover
  have hcount := Nat.mul_le_mul_left D (bounds k N)
  change D * count N ≤ D * (blocks * 2^k) at hcount
  omega

end A087676DensityBridge

namespace A087676Density

open OMA.S_oeis_a087676 (b)
open OMA.A087676GlobalDensity (orbit test survives survives_iff_tests count_survivors_bound)
open A087676DensityBridge (noTestDivides density_from_bound)

private def fails (n : ℕ) : Prop := 6 ≤ n ∧ ∀ j : ℕ, ∀ z : ℤ, b n j ≠ (z : ℚ)

private noncomputable def failureCount (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter fails).card

private theorem failed_survives {k n : ℕ} (h : fails n) : survives k n := by
  apply (survives_iff_tests k n).2
  intro j _ hz
  cases j with
  | zero =>
    have hd : 3 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hz
    exact noTestDivides (j := 0) h.2 (by simpa using hd)
  | succ j =>
    have hd : 3 ∣ orbit n (j+1) := Nat.dvd_iff_mod_eq_zero.mpr hz
    exact noTestDivides (j := j+1) h.2 (dvd_mul_of_dvd_right hd n)

private theorem failure_bound (k N : ℕ) : failureCount N ≤ (N/3^k+1)*2^k := by
  classical
  unfold failureCount
  exact (Finset.card_le_card fun n hn =>
    let h := Finset.mem_filter.mp hn
    Finset.mem_filter.mpr ⟨h.1, failed_survives h.2⟩).trans (count_survivors_bound k N)

theorem density : OMA.R_oeis_a087676_R2.H1 := density_from_bound failureCount failure_bound

end A087676Density

theorem OMA.solution : OMA.R_oeis_a087676_R2.H1 := A087676Density.density
