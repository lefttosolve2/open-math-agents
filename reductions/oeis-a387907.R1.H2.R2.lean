import OMAReductions.R_oeis_a387907_R1
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Multiplicity

-- Reduction oeis-a387907.R1.H2.R2 of step oeis-a387907.R1.H2
-- Credit: @winsid96

/-!
# The 2048 problem via mean square digit sums

If 2^n has only even digits, the digits of 2^(n-1) are all below five.
In every suffix of length L the digit sum of the double is then exactly
twice that of the half. Hence one of the sums departs from 9L/2 by at
least 3L/2. We ask for two average estimates over a much larger set S
selected by just the last t+6 digits of the half, with L = 5^(t+5).

The unconditional estimates in this file explain both the choice of S
and the need to go beyond fixed suffixes.

* In any window of N exponents, at most 5 N^(160/281) exponents n ≥ 12
  survive the short suffix test at the corresponding scale. In particular
  this bounds all exceptions. The exponent is less than 0.5694.
* In any sufficiently late interval of 500*5^k exponents, at least
  (9999/4000)^k / 2 survive k+4 digits even inside class 206 modulo 500.
* Both bounds use one-digit recurrences on residues modulo powers of two.
  Two finite arrays of weights squeeze the growth per digit between
  9999/4000 and 10001/4000. All 2048 transitions for each array are checked
  by the kernel. The exact order of two modulo powers of five converts
  residue counts to counts of exponents in a short interval.

Since (199/100)(10001/4000) < 5, the allowed loss in the two estimates
is compatible with strict exclusion of every exception. The initial range
12 ≤ n < 12500 is checked unconditionally. Both mean square estimates
remain open. See OEIS A387907 and A068994 for the problem.
-/

namespace OMA.R_oeis_a387907_R1_H2_R2

open Finset

/-- A mean square estimate for the sum of the last L digits of the half.
The test for entry into S sees just t+6 digits of the half. -/
def H1 : Prop :=
  ∀ t j : ℕ, 1 ≤ j → j ≤ 4 →
    let L := 5^(t+5)
    let S := (Ico (j*(4*L)) ((j+1)*(4*L))).filter fun n =>
      ∀ i ∈ range (t+6), 2^(n-1) / 10^i % 10 < 5
    let D (n : ℕ) : ℕ := (∑ i ∈ range L, 2^(n-1) / 10^i % 10)
    (100:ℤ)^t * ∑ n ∈ S, (2*(D n : ℤ)-9*L)^2 ≤ 64 * 199^t * L * S.card

/-- A mean square estimate for the sum of the last L digits of the double.
The test for entry into S sees just t+6 digits of the half. -/
def H2 : Prop :=
  ∀ t j : ℕ, 1 ≤ j → j ≤ 4 →
    let L := 5^(t+5)
    let S := (Ico (j*(4*L)) ((j+1)*(4*L))).filter fun n =>
      ∀ i ∈ range (t+6), 2^(n-1) / 10^i % 10 < 5
    let D (n : ℕ) : ℕ := (∑ i ∈ range L, 2^n / 10^i % 10)
    (100:ℤ)^t * ∑ n ∈ S, (2*(D n : ℤ)-9*L)^2 ≤ 64 * 199^t * L * S.card

/-- The order of two modulo five, by direct comparison of the four powers. -/
lemma four_dvd_exponent {m : ℕ} (hm : 2^m ≡ 1 [MOD 5]) : 4 ∣ m := by
  have he : 2^m ≡ 2^(m%4) [MOD 5] := by
    calc
      _ = 2^(m%4+4*(m/4)) := by rw [Nat.mod_add_div]
      _ = 2^(m%4)*(2^4)^(m/4) := by rw [pow_add, pow_mul]
      _ ≡ 2^(m%4)*1^(m/4) [MOD 5] :=
        ((show 2^4 ≡ 1 [MOD 5] by decide).pow _).mul_left _
      _ = _ := by simp
  have h := he.symm.trans hm
  refine Nat.dvd_of_mod_eq_zero ?_
  rcases show m%4=0 ∨ m%4=1 ∨ m%4=2 ∨ m%4=3 by omega with h'|h'|h'|h'
  · exact h'
  all_goals rw [h'] at h
  all_goals contradiction

/-- Lifting from 5 to 5^(k+1) multiplies the order by 5 each time. -/
lemma order_five {m k : ℕ} (hm : 0 < m) (he : 2^m ≡ 1 [MOD 5^(k+1)]) :
    4 * 5^k ∣ m := by
  have h5 := four_dvd_exponent (he.of_dvd (dvd_pow_self 5 (by omega)))
  obtain ⟨t,rfl⟩ := h5
  have ht : 0 < t := by omega
  rw [pow_mul] at he
  have hp : 1 < (2^4:ℕ)^t := one_lt_pow₀ (by decide) ht.ne'
  have hd := (Nat.modEq_iff_dvd' hp.le).mp he.symm
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hv := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hp)).mp hd
  have heq := padicValNat.pow_sub_pow (by decide : Odd 5)
    (by decide : (1:ℕ) < 2^4) (by decide) (by decide) ht.ne'
  have hv₁ : padicValNat 5 (2^4-1) = 1 := by
    have hi : 1 ≤ padicValNat 5 (2^4-1) :=
      (padicValNat_dvd_iff_le (by decide : (2^4-1:ℕ) ≠ 0)).mp (by decide)
    have hlo : ¬ 2 ≤ padicValNat 5 (2^4-1) :=
      mt (padicValNat_dvd_iff_le (by decide : (2^4-1:ℕ) ≠ 0)).mpr (by decide)
    omega
  rw [one_pow, hv₁] at heq
  rw [heq] at hv
  exact Nat.mul_dvd_mul_left 4 ((padicValNat_dvd_iff_le ht.ne').mpr (by omega))

lemma log_injective {i j k : ℕ} (h : i < j) (hs : j-i < 4*5^k) :
    ¬ 2^i ≡ 2^j [MOD 5^(k+1)] := by
  intro he
  have hu : 2^i * 2^(j-i) ≡ 2^i * 1 [MOD 5^(k+1)] := by
    rw [← pow_add, Nat.add_sub_of_le h.le, mul_one]
    exact he.symm
  have hc : Nat.Coprime (5^(k+1)) (2^i) :=
    ((show Nat.Coprime 5 2 by decide).pow_left _).pow_right _
  exact (not_le.mpr hs) (Nat.le_of_dvd (by omega)
    (order_five (by omega) (Nat.ModEq.cancel_left_of_coprime hc hu)))

/-- Halving an all-even decimal integer incurs no carries. A large digit
of the half would create an odd digit one position to its left. -/
lemma half_digits {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ i : ℕ, 2^n / 10^i % 10 % 2 ≠ 1) (j : ℕ) :
    2^(n-1) / 10^j % 10 < 5 := by
  have he : 2^n / 10^(j+1) = 2^(n-1) / 10^j / 5 := by
    rw [show 2^n = 2 * 2^(n-1) by rw [← pow_succ', Nat.sub_add_cancel hn],
      show 10^(j+1) = 2*(10^j*5) by ring, Nat.mul_div_mul_left _ _ (by decide),
      Nat.div_div_eq_div_mul]
  have hh := h (j+1)
  rw [he] at hh
  omega

lemma suffix_injective {k a i j : ℕ}
    (hi : i ∈ Ico a (a+4*5^k)) (hj : j ∈ Ico a (a+4*5^k))
    (hi' : 1 ≤ i) (hj' : 1 ≤ j)
    (he : 2^(i-1) ≡ 2^(j-1) [MOD 10^(k+1)]) : i=j := by
  have h5 : 2^(i-1) ≡ 2^(j-1) [MOD 5^(k+1)] := he.of_dvd (pow_dvd_pow_of_dvd (by decide) _)
  rw [mem_Ico] at hi hj
  rcases lt_trichotomy (i-1) (j-1) with h|h|h
  · exact False.elim (log_injective h (by omega) h5)
  · omega
  · exact False.elim (log_injective h (by omega) h5.symm)

/-- A single digit costs a factor at most 10001/4000 in the weighted count.
Use an inverse of 5 at any precision of at least ten bits. -/
lemma transfer (W : ℕ → ℕ) (hper : ∀ x y, x ≡ y [MOD 1024] → W x = W y)
    (hcert : ∀ r : ℕ, r < 2048 →
      (if r%2 = 0 then
        W (r/2*205) + W ((r+2)/2*205) + W ((r+4)/2*205)
      else W ((r+1)/2*205) + W ((r+3)/2*205)) * 4000 ≤ W r * 10001)
    (r v : ℕ) (hv : 5*v ≡ 1 [MOD 1024]) :
    (∑ d ∈ range 5, if (r+d)%2=0 then W ((r+d)/2*v) else 0) * 4000 ≤ W r * 10001 := by
  have hi : v ≡ 205 [MOD 1024] := Nat.ModEq.cancel_left_of_coprime
    (by decide : Nat.gcd 1024 5 = 1) (hv.trans (by decide))
  let s := r%2048
  have hs : s < 2048 := Nat.mod_lt r (by decide)
  have hw (d : ℕ) : W ((r+d)/2*v) = W ((s+d)/2*205) :=
    hper _ _ (Nat.ModEq.mul (by unfold s Nat.ModEq; omega) hi)
  have hpar (d : ℕ) : (r+d)%2 = (s+d)%2 := by unfold s; omega
  have hw' : W r = W s := hper _ _ (by unfold s Nat.ModEq; omega)
  simp only [sum_range_succ, sum_range_zero, hw, hpar, hw']
  have hh := hcert s hs
  rcases show s%2=0 ∨ s%2=1 by omega with h|h
  · simpa [h, Nat.add_mod] using hh
  · simpa [h, Nat.add_mod] using hh

/-- If the lower digits impose 2^(k+1) ∣ x+r, stripping the units digit
leaves one residue condition modulo 2^k. -/
lemma chop_mod {x r d k v : ℕ} (hx : 2^(k+1) ∣ x+r) (hd : x%10 = d)
    (hv : 5*v ≡ 1 [MOD 2^k]) :
    (r+d)%2 = 0 ∧ 2^k ∣ x/10+(r+d)/2*v := by
  have ht := Nat.div_add_mod x 10
  have h2 : 2 ∣ x+r := (dvd_pow_self 2 (by omega : k+1 ≠ 0)).trans hx
  have he : (r+d)%2 = 0 := by omega
  refine ⟨he, ?_⟩
  rw [pow_succ', show x+r = 2*(5*(x/10)+(r+d)/2) by omega] at hx
  have hh : 2^k ∣ 5*(x/10)+(r+d)/2 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hx
  apply Nat.modEq_zero_iff_dvd.mp
  calc
    x/10+(r+d)/2*v = 1*(x/10)+(r+d)/2*v := by rw [one_mul]
    _ ≡ 5*v*(x/10)+(r+d)/2*v [MOD 2^k] := (hv.symm.mul_right _).add_right _
    _ = (5*(x/10)+(r+d)/2)*v := by ring
    _ ≡ 0 [MOD 2^k] := (dvd_mul_of_dvd_left hh v).modEq_zero_nat

lemma drop_inj {x y k : ℕ} (hd : x%10 = y%10) (he : x/10 ≡ y/10 [MOD 10^k]) :
    x ≡ y [MOD 10^(k+1)] := by
  rw [pow_succ']
  have h := (he.mul_left' 10).add_right (x%10)
  rwa [Nat.div_add_mod, hd, Nat.div_add_mod] at h

/-- Uniform block bound for any set of labels with distinct k-digit suffixes.
The state r records the residue of the already stripped part. -/
lemma block_count (W : ℕ → ℕ) (hper : ∀ x y, x ≡ y [MOD 1024] → W x = W y)
    (hcert : ∀ r : ℕ, r < 2048 →
      (if r%2 = 0 then
        W (r/2*205) + W ((r+2)/2*205) + W ((r+4)/2*205)
      else W ((r+1)/2*205) + W ((r+3)/2*205)) * 4000 ≤ W r * 10001)
    (hmin : ∀ r, 1000000 ≤ W r) (k r : ℕ) (S : Finset ℕ) (f : ℕ → ℕ)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, f i ≡ f j [MOD 10^k] → i=j)
    (hdiv : ∀ i ∈ S, 2^k ∣ f i + r)
    (hdig : ∀ i ∈ S, ∀ j < k, f i / 10^j % 10 < 5) :
    S.card * 1000000 * 4000^k ≤ W r * 10001^k := by
  induction k generalizing r S f with
  | zero =>
    have hs : S.card ≤ 1 :=
      card_le_one.mpr fun i hi j hj => hinj i hi j hj (by simp only [Nat.ModEq, pow_zero, Nat.mod_one])
    simp only [pow_zero, mul_one]
    have := hmin r
    omega
  | succ k ih =>
    have h5 : Nat.Coprime 5 (2^(k+10)) := (show Nat.Coprime 5 2 by decide).pow_right _
    obtain ⟨v,_,hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime h5
      (one_lt_pow₀ (by decide) (by omega))
    have hm : 5*v ≡ 1 [MOD 2^(k+10)] := hv.trans
      (Nat.mod_eq_of_lt (one_lt_pow₀ (by decide) (by omega))).symm
    have hv' : 5*v ≡ 1 [MOD 2^k] := hm.of_dvd (pow_dvd_pow 2 (by omega))
    have hv'' : 5*v ≡ 1 [MOD 1024] := hm.of_dvd (pow_dvd_pow 2 (show 10 ≤ k+10 by omega))
    let T (d : ℕ) := S.filter fun i => f i % 10 = d
    let B (d : ℕ) := if (r+d)%2=0 then W ((r+d)/2*v) else 0
    have ht : ∑ d ∈ range 5, (T d).card = S.card := by
      unfold T
      rw [sum_card_fiberwise_eq_card_filter S (range 5) (fun i => f i%10)]
      congr 1
      exact filter_true_of_mem fun i hi => mem_range.mpr (by simpa using hdig i hi 0 (by omega))
    have hb (d : ℕ) : (T d).card * 1000000 * 4000^k ≤ B d * 10001^k := by
      by_cases hT : (T d).Nonempty
      · obtain ⟨a,ha⟩ := hT
        obtain ⟨has,had⟩ := mem_filter.mp ha
        have he := (chop_mod (hdiv a has) had hv').1
        dsimp only [B]
        rw [if_pos he]
        apply ih _ _ (fun i => f i/10)
        · intro i hi j hj hij
          obtain ⟨hi,hi'⟩ := mem_filter.mp hi
          obtain ⟨hj,hj'⟩ := mem_filter.mp hj
          exact hinj i hi j hj (drop_inj (hi'.trans hj'.symm) hij)
        · intro i hi
          obtain ⟨hi,hi'⟩ := mem_filter.mp hi
          exact (chop_mod (hdiv i hi) hi' hv').2
        · intro i hi j hj
          rw [Nat.div_div_eq_div_mul, ← pow_succ']
          exact hdig i (mem_filter.mp hi).1 _ (by omega)
      · rw [not_nonempty_iff_eq_empty.mp hT, card_empty, zero_mul, zero_mul]
        exact Nat.zero_le _
    calc
      _ = (∑ d ∈ range 5, (T d).card*1000000*4000^k)*4000 := by
        rw [← sum_mul, ← sum_mul, ht, pow_succ, mul_assoc]
        ring
      _ ≤ (∑ d ∈ range 5, B d * 10001^k)*4000 :=
        Nat.mul_le_mul_right _ (sum_le_sum (fun d _ => hb d))
      _ = ((∑ d ∈ range 5, B d)*4000)*10001^k := by rw [← sum_mul]; ring
      _ ≤ (W r*10001)*10001^k :=
        Nat.mul_le_mul_right _ (transfer W hper hcert r v hv'')
      _ = _ := by ring

lemma choose_block {N : ℕ} (hN : 0 < N) :
    ∃ k : ℕ, N ≤ 4*5^k ∧ 4*5^k ≤ 5*N := by
  induction N, hN using Nat.le_induction with
  | base => exact ⟨0, by decide, by decide⟩
  | succ N hN ih =>
    obtain ⟨k,hk,hk'⟩ := ih
    by_cases h : N+1 ≤ 4*5^k
    · exact ⟨k,h,by omega⟩
    · refine ⟨k+1,?_⟩
      rw [pow_succ]
      omega

/-- For a short interval, the exponents below the suffix length contribute
only a small additive term. -/
lemma small_count {S : Finset ℕ} {k : ℕ} (hl : ∀ n ∈ S, 12 ≤ n)
    (hu : ∀ n ∈ S, ¬ k+2 ≤ n) : S.card * 10 * 4000^k ≤ 10001^k := by
  have hs : S ⊆ range (k+2) := fun n hn => mem_range.mpr (by have := hu n hn; omega)
  have hsk := (card_le_card hs).trans_eq (card_range _)
  by_cases h : 11 ≤ k
  · have h2 : (k+2)*10 ≤ 2^k := by
      clear hsk hs hu
      induction k, h using Nat.le_induction with
      | base => decide
      | succ k hk ih => rw [pow_succ]; omega
    calc
      _ ≤ 2^k * 4000^k := Nat.mul_le_mul_right _ (by omega)
      _ = (2*4000)^k := (mul_pow _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_left (by decide) _
  · have h0 : S = ∅ := eq_empty_iff_forall_notMem.mpr fun n hn => by
      have := hl n hn
      have := hu n hn
      omega
    simp [h0]

lemma regroup_powers (a b c d e : ℕ) : a*(b*c)*d = a*b*(d*c) ∧
    a*b*(c*d) = (a*c)*(b*d) ∧ (a*b*c)*(d*e) = a*e*(b*d*c) := by
  constructor
  · ring
  constructor <;> ring

lemma flip_power (a b i k d : ℕ) :
    (a*b^k)^i*d = a^i*(b^i)^k*d := by
  rw [mul_pow, ← pow_mul, mul_comm k i, pow_mul]

set_option maxRecDepth 4000 in
lemma power_bound {k N m : ℕ} (hk : 4*5^k ≤ 5*N)
    (hm : m * 10 * 4000^k ≤ 43*10001^k) :
    m^281 ≤ 5^281*N^160 := by
  have hc : (10001:ℕ)^281 ≤ 4000^281 * 5^160 := by decide +kernel
  have hq : (43:ℕ)^281 * 5^160 ≤ 50^281 * 4^160 := by decide +kernel
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 10^281*(4000^k)^281*4^160 by positivity)
  calc
    _ = (m*10*4000^k)^281*4^160 := by simp only [mul_pow, mul_assoc]
    _ ≤ (43*10001^k)^281*4^160 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm _)
    _ = 43^281*(10001^281)^k*4^160 := flip_power _ _ _ _ _
    _ ≤ 43^281*((4000^281*5^160)^k)*4^160 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _))
    _ = 43^281*((4000^k)^281)*(4*5^k)^160 := by
      rw [mul_pow _ _ k, ← pow_mul, ← pow_mul, mul_comm 281 k, mul_comm 160 k,
        pow_mul, pow_mul 5, mul_pow 4]
      exact (regroup_powers _ _ _ _ 0).1
    _ ≤ 43^281*((4000^k)^281)*(5*N)^160 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _)
    _ = (43^281*5^160)*((4000^k)^281*N^160) := by
      rw [mul_pow 5 N]
      exact (regroup_powers _ _ _ _ 0).2.1
    _ ≤ (50^281*4^160)*((4000^k)^281*N^160) := Nat.mul_le_mul_right _ hq
    _ = _ := by
      rw [show (50:ℕ)=5*10 by decide, mul_pow 5 10]
      exact (regroup_powers _ _ _ _ _).2.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
/-- A positive supersolution of the one-digit recurrence on dyadic residues.
The entries, packed in 21-bit fields starting with index 0 at the low end,
were found by iterating both lifts and keeping the larger sum. Only the
inequalities below are used. They can be checked by integer arithmetic. -/
lemma digit_certificate :
    ∃ W : ℕ → ℕ, W 0 = 1669677 ∧ (∀ r, 1000000 ≤ W r) ∧
    (∀ x y, x ≡ y [MOD 1024] → W x = W y) ∧
    ∀ r : ℕ, r < 2048 →
      (if r%2 = 0 then
        W (r/2*205) + W ((r+2)/2*205) + W ((r+4)/2*205)
      else W ((r+1)/2*205) + W ((r+3)/2*205)) * 4000 ≤ W r * 10001 := by
  let data : ℕ := 0x868ffdc896e1054d9c5027c95cd722a5eeecd9d1a084887dd2d3e22a2fa21857e385da0921f8f51a23c888b90dd3ff6128f19d5707bd76d73711f2a4f9c935843925c9f861a8b197eae7a5cd579875e8bd19b7d9886d3dca31211b059ed837bd5ad69c6df196d9db4983e465d57d22527f9e9bc7cccad9f82df49a39f99c89cb05dd2e6121b59e3f47c79756ada1ee0199d6d8841355c7236202459b79a7a8fed7a779e9fc599b3c8718edc8ed2117e39c9537bf5f56bbb9edcaf9b9b983de2dd393a23bf1a1b2f7e7b95a6c81f9281a1da6890be5d35f21039f9c7dc7b906d6be61f07299cb7f84359dc9bea1d1e3996917a6fbd7b9d9e9b239ac9487f8edc7cee0feb59d0777b92c5693b5f09e19e2d98483cddb3a22741d9fe097d0e8d9db9df34559eb398935f5d588e1010f9d7457c2ced69961eeef59eb1084acf5ccf62226979bdbe7a4575789ade883b9826e86c9b5ca2c611cd39d1317c93ad7243def2479d036846c85d3ed2232d7a1a3c7e22dda15cdf86a1a1bda88cd1dd3c9611bb39d0a67bcded725d9f279b9d2cf847b8dcabb61b3f7983737a267578e5de91299bdca88a85dcd48a12c299eeb37bc3856a095f108d9da4184147dd6582253719ee1b7cdcad9e625f44a7a019389df2ddc222127c99e6e17c465d6a5d1eeb359d676840c2dc8e7a205eb9b07c7a86457ca4dea0f399bba8769ddcaf3a114559d26a7c38dd6d131eeb739cc598424edd46de249b5a23df7e60fda81f5fa6c5a206e891875d505e0fe0d9bef07b879d6cacdf020d9ccb6846fadc9fde1cc2199fdc7aa18d7bac5ea9359bd8b881b2dc813210bc19da457b93dd6b891f22699e8308494ddde53a278fd9fd9a7d3c75a08b9f39a59ed1489611dd65fa0fc659e0527c767d6a7adefa7b9f1a684850dcb3c6223439bd6b7a416d7aa19e9af7981d586b3e5cac16112d19cc5a7cc30d747c5efaaf9dbf084bde5d537e23779a283a7e56cda1825f912fa253c88beadd39d6125d99d7167bd5e57331df2d019c8f2842a55c96b61a7cf97e487a549d7a72de93339bca8889e25cc77e1247d9f5c27c0cfd6bd71f22339e531841235d708225d179f0f17cebf5a0631f4f3b9fcce89c64ddccee11f459e1c17c73ed6a945edeab9d48b840855c67e21fb279b45e7a82057a9bdea37199c5a872dcdc9e0e11aa99cd847c0fd56c92dee1039bfe5840b15d4dfa245dfa239b7e9645a7ee9f989da1f8a890085d3746103a59c5c87b95cd6c1edf04899c8178418fdc88021c9699918f7a692d7b001e9a039ab9b87ebadc732a0fa8b9cfec7b925d69ad1f10139e74684a33ddc9da27b29a038b7d18ed9e7b9f39919ec97893fe5d63ba1040f9d8d17c3de569af1eeb079e6d2848085cae9a219db9b5fa7a270d7759de848197db5869c45c87ba113b99ca747c81357212def49f9d3cf848d2dd4d8623679a1d377e24b5a1945f892da1d3788d9e5d4d861234b9d3cf7bd27d7212df204d9ca74844ee5c87ba1a71197db57a12057759de89c39b5fa88676dcae9a120219e6d27bac1d69af1f0f799d8d184103dd63ba24ff99ec977ce6459e7b9f463ba038b89eca5dc9da128cf9e7467c404d69ad1ee4979cfec83ea2dc732a1faeb9ab9b7a680d7b001e9a4b9918f8725a5c88021063f9c8177c12256c1edee5739c5c8840e95d374624021a1f8a7e6275a7ee9fa591a239b89177dd4dfa102c59bfe57b840d6c92df03f59cd84846aa5c9e0e1cb7399c5a7a8dc57a9bdea0819b45e87ec9dc67e2102159d48b7b7aad6a945f1cfb9e1c1847d15dccee271939fcce7d3ceda0631f3afd9f0f189745dd70821048d9e5317c88cd6bd71f033f9f5c28491f5cc77e227899bca87a4ccd7a72de952797e48869f3dc96b610a959c8f27cb4057331def5799d716849765d39d622faba253c7e44bda1825f95b3a283a88dde5d537e12f799dbf07beabd747c5f30c39cc5a844b45cac161acf9981d57a6bdd7aa19e905b9bd6b888d0dcb3c6121439f1a67be9ed6a7adf1d9f9e05283f195d65fa258479ed147ce695a08b9f4f1d9fd9a89e3f5de53a125379e8307c89a56b891ee4f79da45842f05c8132206cb9bd8b7aa4d57bac5ea86399fdc873085c9fde11beb9ccb67c08356cacdee1e79bef083f835d505e2461da206e7e9b15a81f5f983fa23df8926d5d46de1093b9cc597badcd6d131f0e379d26a845155caf3a1da7799bba7a83cd7ca4dea1919b07c8817adc8e7a1030b9d6767bacd56a5d1f11979e6e1849f25dc222277cba01937d129d9e625f372b9ee1b894dc5d65821051f9da417c42356a095ef0e19eeb384b0a5cd48a22a179bdca7a44a578e5de899d9837386cfddcabb611ee39d2cf7c9e6d725d9ef37b9d0a6846ecdd3c9623347a1bda7e1a85a15cdf88b7a1a3c88cb5dd3ed211b219d0367bc91d7243df24eb9d13184734dca2c61b26d9826e7a20ed789ade915d9bdbe889a5dccf6212b3d9eb107bbbd569961f0b3b9d74584043dd588e24d7d9eb397cd1559db9df43a39fe0989d075db3a2120f39e2d97c2785693b5ee4b19d07783fad5c7cee1fe3b9ac947a6c8d7b9d9e9bef9969187478dc9bea10d679cb7f7c1ca56be61ee41b9c7dc840e7dd35f2242f9a1da67e4a05a6c81f9ee5a1b2f88efc5d393a0f78b9b9b97b72bd6bbb9efd7d9c953845f8dc8ed21c63b99b3c7a7f157a779ea3fb9b79a880915c7236104d59d6d87b80656ada1f1e5d9e3f48486d5dd2e6272c19f99c7d268d9f82df332b9e9bc8949fdd57d20f9199db497c65b569c6def56b9ed83846c15ca31221b4f9b7d97a2f4579875e973597eae86a2c5c9f8610e499c9357ca93d73711ef5db9d57084a3c5d3ff622e43a23c87e3d45a0921f8e17a218588a8bdd2d3e1221f9d1a07bbb35722a5f25739c502841535c896e1a3ff97a2d7a4bcd79b7de8ec79bbe8888f55cbcae1238b9f2937bf6456b3d9f1f6b9e21784080dd6c3225ae59f12b7cef95a0595f4e2d9fb9089c80ddca1e11e299e2c27c69a56a7d9ee0359d47f841195c6d921fceb9b6137a897d7aebdea45599d678731e5ca3ba11c4b9cee07c1f8d6d2e9ee4119c38a841265d59ea24aa7a25af7ea7cda8809f9c63a22ea8913fdd45221075f9caa17ba68d6cf6df0b9b9cb45842b45c97ae1cdc3995357a76bd7bd9de9dc99af2188072dc83ea100d79d58b7bab2d6a9b9f16019ed1284b5addd756282afa06ee7d30859f831f3d919f2b7895bddd784a10d079dded7c5c756aa6deeeef9eb5a849c15cbe962212f9bcf27a475578b65e8d6f9835186bf65c99ae119219d1147c981d731d1efbbb9d81284aacdd631e23eb3a23b97e4235a3275f908da23b988facdd631e12ab39d8127beeed731d1f26079d114846485c99ae1afd9983517a35bd78b65e91d59bcf28884bdcbe96127059eb5a7bbbbd6aa6df171d9dded84341dd784a256f79f2b77cf6459f831f4c21a06ee8a0abddd75612d6b9ed127c58056a9b9eeacb9d58b84035dc83ea201cb9af217a77257bd9de9daf9953587370dc97ae10ad19cb457c2e6d6cf6dee9a39caa1841d7dd4522244ffa22ea7e718da8809fa9f3a25af892a9dd59ea104999c38a7b90456d2e9f07e39cee084712dca3ba1cc7999d677a91557aebdea25f9b61387f3adc6d92104659d47f7b80d56a7d9f1a699e2c28478a5dca1e272039fb907d38b5a0595f3be59f12b896b95d6c32102039e2177c7dad6b3d9efd919f293848e2dcbcae223d59bbe87a3b1d79b7de92f397a2d
  let W (r : ℕ) := (data >>> (21*(r%1024))) % 2097152
  let check (r : ℕ) := decide (1000000 ≤ W r ∧
    (if r%2 = 0 then
      W (r/2*205) + W ((r+2)/2*205) + W ((r+4)/2*205)
    else W ((r+1)/2*205) + W ((r+3)/2*205)) * 4000 ≤ W r * 10001)
  have hc : (List.range 2048).all check = true := by
    unfold check W data
    decide +kernel
  have hl (r : ℕ) (hr : r < 2048) := of_decide_eq_true (List.all_eq_true.mp hc r (List.mem_range.mpr hr))
  have per (x y : ℕ) (h : x ≡ y [MOD 1024]) : W x = W y := by
    unfold W
    rw [show x%1024 = y%1024 from h]
  refine ⟨W, ?_, ?_, per, fun r hr => (hl r hr).2⟩
  · unfold W data
    decide +kernel
  · intro r
    rw [per r (r%1024) (by unfold Nat.ModEq; omega)]
    exact (hl _ (by omega)).1

lemma large_count {k a : ℕ} {S : Finset ℕ} (hs : S ⊆ Ico a (a+4*5^k))
    (hl : ∀ n ∈ S, k+2 ≤ n)
    (hd : ∀ n ∈ S, ∀ j < k+1, 2^(n-1) / 10^j % 10 < 5) :
    S.card * 10 * 4000^k ≤ 42 * 10001^k := by
  obtain ⟨W, hw, hmin, hper, hcert⟩ := digit_certificate
  have hi : ∀ i ∈ S, ∀ j ∈ S, 2^(i-1) ≡ 2^(j-1) [MOD 10^(k+1)] → i = j := by
    intro i h j hj he
    exact suffix_injective (hs h) (hs hj) (by have := hl i h; omega)
      (by have := hl j hj; omega) he
  have hv (n : ℕ) (hn : n ∈ S) : 2^(k+1) ∣ 2^(n-1)+0 :=
    pow_dvd_pow 2 (by have := hl n hn; omega)
  have hb := block_count W hper hcert hmin (k+1) 0 S (fun n => 2^(n-1)) hi hv hd
  rw [hw, pow_succ, pow_succ] at hb
  linarith only [hb, Nat.zero_le (10001^k)]

/-- In ANY interval of N consecutive exponents, the number of surviving
exponents n ≥ 12 is at most 5 N^(160/281), with 160/281 < 0.5694.
Only the first k+1 digits from the right of the half need to be tested. -/
theorem window_sparse {a N k : ℕ} {S : Finset ℕ}
    (hk : N ≤ 4*5^k) (hk' : 4*5^k ≤ 5*N)
    (hs : S ⊆ Ico a (a+N)) (hl : ∀ n ∈ S, 12 ≤ n)
    (hd : ∀ n ∈ S, ∀ j < k+1, 2^(n-1) / 10^j % 10 < 5) :
    S.card^281 ≤ 5^281 * N^160 := by
  let T := S.filter fun n => k+2 ≤ n
  let U := S.filter fun n => ¬ k+2 ≤ n
  have hh : T ⊆ Ico a (a+4*5^k) := by
    intro n hn
    obtain ⟨hl',hu⟩ := mem_Ico.mp (hs (mem_filter.mp hn).1)
    exact mem_Ico.mpr ⟨hl',by omega⟩
  have ht := large_count hh (fun _ hn => (mem_filter.mp hn).2) (fun n hn => hd n (mem_filter.mp hn).1)
  have hu := small_count (S := U) (k := k) (fun n hn => hl n (mem_filter.mp hn).1)
    (fun _ hn => (mem_filter.mp hn).2)
  have he : T.card+U.card = S.card := card_filter_add_card_filter_not _
  apply power_bound hk'
  rw [← he, add_mul, add_mul]
  exact (Nat.add_le_add ht hu).trans_eq (by ring)

/-- Exponents with no odd digit are a subset of the short suffix survivors. -/
theorem exception_bound {a N : ℕ} (hN : 0 < N) (S : Finset ℕ)
    (hs : S ⊆ Ico a (a+N)) (hl : ∀ n ∈ S, 12 ≤ n)
    (hd : ∀ n ∈ S, ¬ ∃ d ∈ Nat.digits 10 (2^n), Odd d) :
    S.card^281 ≤ 5^281*N^160 := by
  obtain ⟨k,hk,hk'⟩ := choose_block hN
  refine window_sparse hk hk' hs hl ?_
  intro n hn j _
  have := hl n hn
  exact half_digits (by omega : 1 ≤ n)
    (fun i hi => hd n hn (OMA.R_oeis_a387907_R1.odd_digit i (2^n) hi)) j

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
/-- A positive subsolution of the one-digit recurrence on dyadic residues.
The entries, packed in 21-bit fields starting with index 0 at the low end,
were found by iterating both lifts and keeping the smaller sum. Only the
inequalities below are used. They can be checked by integer arithmetic. -/
lemma lower_certificate :
    ∃ W : ℕ → ℕ, W 0 = 1669677 ∧ (∀ r, 1000000 ≤ W r ∧ W r ≤ 2000000) ∧
    (∀ x y, x ≡ y [MOD 1024] → W x = W y) ∧
    ∀ r : ℕ, r < 2048 →
      (if r%2 = 0 then
        W (r/2*205) + W ((r+2)/2*205) + W ((r+4)/2*205)
      else W ((r+1)/2*205) + W ((r+3)/2*205)) * 4000 ≥ W r * 9999 := by
  let data : ℕ := 0x868455c8792104f79c3787c9305720f5eee359d142847e4dd2a0a2283fa209c7e30fda082df8e89a219188b56dd3cb61259b9d5607bcc6573739f2a6f9c74c8432bdc9d7e1a63d97d9c7a558d79911e8a779b72f88650dca20a119c59ebc27bd49569d11f17139db0b83d8e5d556e251539e7be7ccaa59f729f47179f88d89c525dd0a211f659e30b7c72f56ab79edf879d5b784143dc72f21ffed9b7c57a872d7a7cde9f7d9989a870f5dc8bb6113bd9c7ed7bf00d6bb61edbab9b8e183da0dd370223ad7a19f27e764da6aedf90cda1cf388ff05d347a102599c5a97b8ddd6c041f05a39cb85842f95c9c5e1d185995ff7a6d9d7b759e9b3f9abbb87f73dc7c4e0fbf79d08e7b8ce5693f1f09cb9e130847fdddb2ae273159fe527d04d59db51f33919eab589336dd57aa1000f9d5cb7c2ccd6985deec859eb2684a40dccc4a2252b9bbf27a423578869e86b59820986c155ca0a611c259d02a7c8e0d722d9ef1659ce7184688dd3be222f4ba1a167e1ad5a1509f8659a196888c325d399e1187d9cfa07bc535724f1f26739d110846fedca7921b257982317a215d78c45e8f639bcca8897a5cd18612af79ec097bbfe56a075f0d619d96b8406edd60ba2517b9ece97cdbed9e0cdf445da009f89d63ddbd56124739e6457c3d0d6a5f5ee9df9d3b18404f5c8bd2202319affd7a7d8d7ca01ea05399a5d876465cabe2113099d1597c36456d0c1ee8cf9cba8841a6dd43ba2473da21627e5e7da815dfa499a1fd48909f5d4b420fc939be187b862d6c8c9f01c39cc48846955c9c061ca0d99ef77a99d57ba81ea8a19bba48815d5c7e2a108479d9d87b8cdd6b95df230f9e74c8495e5de1be278299fd1d7d3555a0775f37939ec8f895925d62e20fb0d9de937c750d6a821ef8e99f19c847c1dcb30a222e19bc9f7a417d7a941e9b3d981db86b015cac4a111839cc847cc1bd748edefb019d9ff84b6c5d510a233d3a27867e4bc5a1679f9137a23a788b995d37be125239d6097bd2dd73251f2aa79c8da84258dc97ba1a76b97ce67a537d7a719e91139bcd188938dcc67e1247f9f41d7c08656bcf1f21279e410840c05d6e26259ab9f0e97ce875a0511f4f5d9fad089c0f5dcc9611c539e1a77c67456a7a9edea39d32084053dc663a1fa9b9b42d7a7abd7a8e1ea1c999b76872305c9cba1189b9caff7c0bfd6c795ede2f9bf9683fd8dd4b92244ffa22847e978da7a8df9899a1f1a88f7d5d36aa1015d9c5a27b92dd6c299f041d9c6548415cdc857a1c5d79916d7a61cd7b035e9a679aa1f87e6fdc70ee0f8919cf467b8e3d69a09f0e4d9e6ab849f3ddc87227979a01bf7d19c59e7b5f37719ec53892fbdd5f8a102f39d7057c3bbd69ab9eea359e62a847b55caada217cd9b5957a265d774e5e848197ca5869805c851e111359ca3d7c783d720ddef3e19d1c884884dd4a1a23525a1cdf7e1cf5a1961f873da1cdf88d495d4a1a122139d1c87bcf85720ddf1e0f9ca3d8444d5c851e1a60197ca57a1205774e5e89979b595885f35caada11ed59e62a7ba8d569ab9f0eef9d705840bcdd5f8a24bef9ec537cddc59e7b5f4671a01bf89e5e5dc872127cf9e6ab7c393569a09ee38f9cf4683e245c70ee1f9bf9aa1f7a699d7b035e98739916d87175dc857a105739c6547c10756c299ee4b79c5a2840575d36aa23df5a1f1a7e6265a7a8dfa5e3a22848913fdd4b920ff639bf967b78bd6c795f02ff9caff84626dc9cba1c8c199b767a87257a8e1e9eaf9b42d87ea6dc663a1014f9d3207b7a8d6a7a9f19d19e1a784714ddcc962703d9fad07d3d75a0511f3a1d9f0e98966add6e26103019e4107c849d6bcf1f02199f41d8491fdcc67e224e39bcd17a444d7a719e94df97ce6869dadc97ba109639c8da7caa9d73251ef4b79d60984948dd37be22e65a23a77e44dda1679f92f1a278688cf4dd510a12db19d9ff7bec05748edf306f9cc8484460dcac4a1ac05981db7a6cf57a941e905f9bc9f888b85cb30a11f079f19c7be3a56a821f1d439de9383ec35d62e2256499ec8f7cde4da0775f4d559fd1d89e0a5de1be125799e74c7c8c3d6b95dee3379d9d884211dc7e2a205759bba47aa2857ba81ea67599ef7872835c9c0611a559cc487c070d6c8c9ee18b9be1883f24dd4b422427da1fd47e9265a815df979fa2162891cf5d43ba1069b9cba87ba33d6d0c1f0d919d159844c25cabe21d91999a5d7a814d7ca01e9f639affd8808c5c8bd21013d9d3b17ba77d6a5f5f0f439e6458491cddbd562758fa009f7d11759e0cdf36fb9ece98945edd60ba101bb9d96b7c35856a075eeff99ec0984abddcd186225e99bcca7a3d8d78c45e88579823186c95dca79211bfb9d1107c99cd724f1ef14d9cfa08461f5d399e230c9a19687e1965a1509f86b5a1a1688bd2dd3be211a239ce717bc595722d9f23839d02a847095ca0a61b055982097a1ad578869e908d9bbf28894adccc4a129039eb267bb2156985df0b339d5cb84003dd57aa24cdb9eab57cce459db51f41359fe5289cc55db2ae11ff79e1307c272d693f1ee3399d08e83efddc7c4e1fdcf9abbb7a6cfd7b759e9b67995ff874615c9c5e10be59cb857c168d6c041ee3779c5a9840965d347a23fc1a1cf37e4335a6aedf9d93a19f288eb5dd37020f6839b8e17b6ead6bb61efc039c7ed844ef5c8bb61c3d79989a7a7df57a7cdea1cb9b7c587ffb5c72f21050f9d5b77b7e1d6ab79f1cbd9e30b847d95dd0a2271499f88d7d1c5d9f729f32a99e7be89454dd556e0f6399db0b7c5c4d69d11ef5259ebc2846715ca20a219439b72f7a29dd79911e956397d9c8698f5c9d7e10caf9c74c7ca9bd73739ef3199d56084966dd3cb622d5ba21917e3a25a082df8c3fa209c88a0fdd2a0a11f939d1427bb8d5720f5f24c19c3788413ddc87921a11597a2d7a3ff579aa9e8e859b977888715cb86a1203d9f1947bed056b225f1e179e0b9840045d69ce258a59ef2d7cee6da041df4ba99fabb89b865dc4e211c819e0d47c69056a70dedecf9d3f4840945c6a8e1fafb9b5307a855d7ade5ea37d99c27872bd5c9fca119c39ce447c185d6d30dee3f19c143840b75d57062473da24527ea27da8629f9a6fa2222890c3dd40e6105ad9c8ae7ba4556cf31f0a339cb21841f0dc95a61cce7993777a74657bdade9c1f9aea78800bdc806a0ff8d9d4527ba3656a9e1f14ed9eb5184b2bddd4e627f13a067c7d24ed9f765f3e3d9f0c1895835d77ba10ac99dd697c4fc56a8adeee799e9f684930dcbe4a21f779bb567a467d78ba9e8ab99834086b48dc9872118a59cf5c7c97d573151efa039d810849bc5d628e23e35a22057e3f3da3201f8fcfa220588f8d5d628e126f19d8107be80d73151f25f59cf5c846295c98721ad23983407a2ae578ba9e919f9bb56887dddcbe4a124c39e9f67bb9e56a8adf13f19dd69842b25d77ba2560d9f0c17cf8f59f765f493ba067c89fc4ddd4e612caf9eb517c53b56a9e1ee8d99d45283fe35c806a2002f9aea77a707d7bdade9d199937787339dc95a6107c39cb217c28cd6cf31ee9159c8ae8416b5d40e62430fa22227e69bda8629fa89fa2452891cf5d5706102dd9c1437b8fc56d30df06179ce4484670dc9fca1caf599c277a8df57ade5ea1579b53087ebedc6a8e102519d3f47b7b3d6a70df1a419e0d4847205dc4e226e199fabb7d2ea5a041df3b9b9ef2d896295d69ce100119e0b97c785d6b225efb419f1948480f5cb86a221c59b9777a3a1579aa9e8ffd97a2d
  let W (r : ℕ) := (data >>> (21*(r%1024))) % 2097152
  let check (r : ℕ) := decide (1000000 ≤ W r ∧ W r ≤ 2000000 ∧
    (if r%2 = 0 then
      W (r/2*205) + W ((r+2)/2*205) + W ((r+4)/2*205)
    else W ((r+1)/2*205) + W ((r+3)/2*205)) * 4000 ≥ W r * 9999)
  have hc : (List.range 2048).all check = true := by
    unfold check W data
    decide +kernel
  have hl (r : ℕ) (hr : r < 2048) := of_decide_eq_true (List.all_eq_true.mp hc r (List.mem_range.mpr hr))
  have per (x y : ℕ) (h : x ≡ y [MOD 1024]) : W x = W y := by
    unfold W
    rw [show x%1024 = y%1024 from h]
  refine ⟨W, ?_, ?_, per, fun r hr => (hl r hr).2.2⟩
  · unfold W data
    decide +kernel
  · intro r
    rw [per r (r%1024) (by unfold Nat.ModEq; omega)]
    exact ⟨(hl _ (by omega)).1,(hl _ (by omega)).2.1⟩

/-- The reverse estimate, for full suffix trees. -/
lemma lower_transfer (W : ℕ → ℕ) (hper : ∀ x y, x ≡ y [MOD 1024] → W x = W y)
    (hcert : ∀ r : ℕ, r < 2048 →
      (if r%2 = 0 then
        W (r/2*205) + W ((r+2)/2*205) + W ((r+4)/2*205)
      else W ((r+1)/2*205) + W ((r+3)/2*205)) * 4000 ≥ W r * 9999)
    (r v : ℕ) (hv : 5*v ≡ 1 [MOD 1024]) :
    (∑ d ∈ range 5, if (r+d)%2=0 then W ((r+d)/2*v) else 0) * 4000 ≥ W r * 9999 := by
  have hi : v ≡ 205 [MOD 1024] := Nat.ModEq.cancel_left_of_coprime
    (by decide : Nat.gcd 1024 5 = 1) (hv.trans (by decide))
  let s := r%2048
  have hs : s < 2048 := Nat.mod_lt r (by decide)
  have hw (d : ℕ) : W ((r+d)/2*v) = W ((s+d)/2*205) :=
    hper _ _ (Nat.ModEq.mul (by unfold s Nat.ModEq; omega) hi)
  have hpar (d : ℕ) : (r+d)%2 = (s+d)%2 := by unfold s; omega
  have hw' : W r = W s := hper _ _ (by unfold s Nat.ModEq; omega)
  simp only [sum_range_succ, sum_range_zero, hw, hpar, hw']
  have hh := hcert s hs
  rcases show s%2=0 ∨ s%2=1 by omega with h|h
  · simpa [h, Nat.add_mod] using hh
  · simpa [h, Nat.add_mod] using hh

lemma extend_div {k v y z : ℕ} (hv : 5*v ≡ 1 [MOD 2^k])
    (hy : 2^k ∣ y + z*v) : 2^k ∣ 5*y+z := by
  apply Nat.modEq_zero_iff_dvd.mp
  calc
    5*y+z = 5*y+1*z := by rw [one_mul]
    _ ≡ 5*y+5*v*z [MOD 2^k] := (hv.symm.mul_right _).add_left _
    _ = 5*(y+z*v) := by ring
    _ ≡ 0 [MOD 2^k] := (dvd_mul_of_dvd_right hy 5).modEq_zero_nat

lemma extend_word {k v y r d : ℕ} (hv : 5*v ≡ 1 [MOD 2^k])
    (hp : (r+d)%2=0) (hd : d < 5) (hy : y < 10^k)
    (hdiv : 2^k ∣ y + (r+d)/2*v)
    (hl : ∀ j < k, y/10^j%10 < 5) :
    10*y+d < 10^(k+1) ∧ 2^(k+1) ∣ 10*y+d+r ∧
    (∀ j < k+1, (10*y+d)/10^j%10 < 5) := by
  refine ⟨by rw [pow_succ']; omega, ?_, ?_⟩
  · rw [pow_succ',show 10*y+d+r=2*(5*y+(r+d)/2) by omega]
    exact Nat.mul_dvd_mul_left _ (extend_div hv hdiv)
  · intro j hj
    cases j with
    | zero => simp only [pow_zero,Nat.div_one,Nat.mul_add_mod]; omega
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by decide : 0 < 10),
        Nat.div_eq_of_lt (by omega : d < 10), add_zero]
      exact hl j (by omega)

lemma extract_word {x y d k : ℕ} (hd : d < 10)
    (he : x ≡ 10*y+d [MOD 10^(k+1)]) : x%10 = d ∧ x/10 ≡ y [MOD 10^k] := by
  constructor
  · have h := he.of_dvd (dvd_pow_self 10 (by omega : k+1 ≠ 0))
    unfold Nat.ModEq at h
    rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt hd] at h
  · unfold Nat.ModEq at *
    rw [pow_succ'] at he
    have h := congrArg (fun z : ℕ => z/10) he
    simpa only [Nat.mod_mul_right_div_self, Nat.mul_add_div (by decide : 0 < 10),
      Nat.div_eq_of_lt hd, add_zero] using h

/-- On a complete period in a sufficiently late interval the suffixes
of the halves cover all multiples of 2^(k+1) coprime to five. -/
lemma complete_period {a k x : ℕ} (ha : k+2 ≤ a)
    (hx : 2^(k+1) ∣ x) (h5 : ¬ 5 ∣ x) :
    ∃ n ∈ Ico a (a+4*5^k), 2^(n-1) ≡ x [MOD 10^(k+1)] := by
  let m := 5^(k+1)
  let I := Ico a (a+4*5^k)
  let f (n : ℕ) := 2^(n-1)%m
  let U := (range m).filter (fun x => m.Coprime x)
  have hm : 0 < m := by unfold m; positivity
  have cop (y : ℕ) (h : m.Coprime y) : m.Coprime (y%m) := by
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
    exact h
  have hs : I.image f ⊆ U := by
    intro r hr
    obtain ⟨n,_,rfl⟩ := mem_image.mp hr
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),
      cop _ (((show Nat.Coprime 5 2 by decide).pow_left _).pow_right _)⟩
  have hinj : Set.InjOn f I := by
    intro i hi j hj he
    have hi' := (mem_Ico.mp hi).1
    have hj' := (mem_Ico.mp hj).1
    rcases lt_trichotomy (i-1) (j-1) with h|h|h
    · exact False.elim (log_injective (k:=k) h (by have := (mem_Ico.mp hj).2; omega) he)
    · omega
    · exact False.elim (log_injective (k:=k) h (by have := (mem_Ico.mp hi).2; omega) he.symm)
  have hc : I.image f = U := by
    apply eq_of_subset_of_card_le hs
    unfold U I m
    rw [card_image_of_injOn hinj, Nat.card_Ico, ← Nat.totient_eq_card_coprime,
      Nat.totient_prime_pow_succ (by decide : Nat.Prime 5)]
    omega
  have hu : x%m ∈ U := mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),
    cop x (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5).pow_left _)⟩
  rw [← hc] at hu
  obtain ⟨n,hn,he⟩ := mem_image.mp hu
  refine ⟨n,hn,?_⟩
  have h2 : 2^(k+1) ∣ 2^(n-1) := pow_dvd_pow 2 (by have := (mem_Ico.mp hn).1; omega)
  rw [show (10:ℕ)=2*5 by rfl,mul_pow]
  exact (Nat.modEq_and_modEq_iff_modEq_mul
    (((show Nat.Coprime 2 5 by decide).pow_left _).pow_right _)).mp
      ⟨h2.modEq_zero_nat.trans hx.zero_modEq_nat,he⟩

lemma block_lower (W : ℕ → ℕ) (hper : ∀ x y, x ≡ y [MOD 1024] → W x = W y)
    (hcert : ∀ r : ℕ, r < 2048 →
      (if r%2 = 0 then
        W (r/2*205) + W ((r+2)/2*205) + W ((r+4)/2*205)
      else W ((r+1)/2*205) + W ((r+3)/2*205)) * 4000 ≥ W r * 9999)
    (hw : ∀ r, 1000000 ≤ W r ∧ W r ≤ 2000000)
    (k r : ℕ) (S : Finset ℕ) (f : ℕ → ℕ)
    (hcover : ∀ x < 10^k, 2^k ∣ x+r → (∀ j < k, x/10^j%10 < 5) →
      ∃ i ∈ S, f i ≡ x [MOD 10^k]) :
    W r * 9999^k ≤ S.card * 2000000 * 4000^k := by
  induction k generalizing r S f with
  | zero =>
    obtain ⟨i,hi,_⟩ := hcover 0 (by decide) (by simp) (by simp)
    have := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
    have := (hw r).2
    simp only [pow_zero,mul_one]
    omega
  | succ k ih =>
    have h5 : Nat.Coprime 5 (2^(k+10)) := (show Nat.Coprime 5 2 by decide).pow_right _
    obtain ⟨v,_,hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime h5
      (one_lt_pow₀ (by decide) (by omega))
    have hm : 5*v ≡ 1 [MOD 2^(k+10)] := hv.trans
      (Nat.mod_eq_of_lt (one_lt_pow₀ (by decide) (by omega))).symm
    have hv' : 5*v ≡ 1 [MOD 2^k] := hm.of_dvd (pow_dvd_pow 2 (by omega))
    have hv'' : 5*v ≡ 1 [MOD 1024] := hm.of_dvd (pow_dvd_pow 2 (show 10 ≤ k+10 by omega))
    let T (d : ℕ) := S.filter fun i => f i % 10 = d
    let B (d : ℕ) := if (r+d)%2=0 then W ((r+d)/2*v) else 0
    have ht : ∑ d ∈ range 5, (T d).card ≤ S.card := by
      unfold T
      rw [sum_card_fiberwise_eq_card_filter S (range 5) (fun i => f i%10)]
      exact card_filter_le _ _
    have hb (d : ℕ) (hd : d ∈ range 5) :
        B d * 9999^k ≤ (T d).card * 2000000 * 4000^k := by
      unfold B
      split
      · rename_i hp
        apply ih _ _ (fun i => f i/10)
        intro y hy hdv hlow
        obtain ⟨h1,h2,h3⟩ := extend_word hv' hp (mem_range.mp hd) hy hdv hlow
        obtain ⟨i,hi,he⟩ := hcover (10*y+d) h1 h2 h3
        obtain ⟨hd',he'⟩ := extract_word (by have := mem_range.mp hd; omega) he
        exact ⟨i,mem_filter.mpr ⟨hi,hd'⟩, he'⟩
      · simp
    calc
      _ = W r*9999*9999^k := by ring
      _ ≤ ((∑ d ∈ range 5, B d)*4000)*9999^k :=
        Nat.mul_le_mul_right _ (lower_transfer W hper hcert r v hv'')
      _ = (∑ d ∈ range 5, B d*9999^k)*4000 := by rw [← sum_mul]; ring
      _ ≤ (∑ d ∈ range 5, (T d).card*2000000*4000^k)*4000 :=
        Nat.mul_le_mul_right _ (sum_le_sum hb)
      _ = (∑ d ∈ range 5, (T d).card)*2000000*4000^(k+1) := by rw [← sum_mul, ← sum_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)

lemma read_digit {x y i k : ℕ} (he : x ≡ y [MOD 10^k]) (hi : i < k) :
    x/10^i%10 = y/10^i%10 := by
  have h := he.of_dvd (pow_dvd_pow 10 (show i+1 ≤ k from hi))
  unfold Nat.ModEq at h
  rw [pow_succ] at h
  rw [← Nat.mod_mul_right_div_self, h, Nat.mod_mul_right_div_self]

/-- The admissible four-digit suffix 4032 fixes the original exponent
to the class 206 modulo 500. -/
lemma class_206 {n : ℕ} (hn : 206 ≤ n) (he : 2^(n-1) ≡ 4032 [MOD 10^4]) :
    n%500 = 206 := by
  have h5 : 2^(n-1) ≡ 2^205 [MOD 5^4] :=
    (he.of_dvd (by decide : 5^4 ∣ 10^4)).trans (by decide +kernel)
  by_cases heq : n=206
  · omega
  have hu : 2^205 * 2^(n-206) ≡ 2^205 * 1 [MOD 5^4] := by
    rw [← pow_add, show 205+(n-206)=n-1 by omega,mul_one]
    exact h5
  have hc : Nat.Coprime (5^4) (2^205) :=
    ((show Nat.Coprime 5 2 by decide).pow_left _).pow_right _
  have hv : 500 ∣ n-206 := order_five (k := 3) (by omega)
    (Nat.ModEq.cancel_left_of_coprime hc hu)
  omega

lemma realize_suffix {a k y : ℕ} (ha : k+5 ≤ a) (ha' : 206 ≤ a)
    (hdiv : 2^k ∣ 625*y+252) (hd : ∀ j < k, y/10^j%10 < 5) :
    ∃ n ∈ Ico a (a+4*5^(k+3)), n%500 = 206 ∧
      (∀ j < k+4, 2^(n-1)/10^j%10 < 5) ∧ 2^(n-1)/10000 ≡ y [MOD 10^k] := by
  have hv : 2^(k+4) ∣ 10000*y+4032 := by
    rw [show k+4=4+k by omega, pow_add, show 10000*y+4032=2^4*(625*y+252) by ring]
    exact Nat.mul_dvd_mul_left _ hdiv
  obtain ⟨n,hn,he⟩ := complete_period (k:=k+3) ha hv (by omega)
  have he' : 2^(n-1) ≡ 4032 [MOD 10^4] := by
    have h := he.of_dvd (pow_dvd_pow 10 (show 4 ≤ k+3+1 by omega))
    exact h.trans (by change (10000*y+4032)%10000=4032%10000; rw [Nat.mul_add_mod])
  have hy : 2^(n-1)/10000 ≡ y [MOD 10^k] := by
    unfold Nat.ModEq at he ⊢
    rw [show k+3+1=4+k by omega,pow_add] at he
    have h := congrArg (fun m : ℕ => m/10000) he
    change 2^(n-1)%(10000*10^k)/10000 = (10000*y+4032)%(10000*10^k)/10000 at h
    simpa only [Nat.mod_mul_right_div_self, Nat.mul_add_div (by decide : 0 < 10000),
      Nat.div_eq_of_lt (by decide : 4032 < 10000),add_zero] using h
  refine ⟨n,hn,class_206 (ha'.trans (mem_Ico.mp hn).1) he',?_,hy⟩
  intro j hj
  by_cases h : j < 4
  · rw [read_digit he' h]
    rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega with rfl|rfl|rfl|rfl <;> decide
  · have hx : j-4 < k := by omega
    rw [show 10^j=10000*10^(j-4) by
          change 10^j=10^4*10^(j-4)
          rw [← pow_add,Nat.add_sub_of_le (by omega)],
        ← Nat.div_div_eq_div_mul,read_digit hy hx]
    exact hd _ hx

/-- A matching lower bound for the suffix test alone, inside just one
of the fifteen classes. Every complete period of length 500*5^k, starting
at a ≥ max 206 (k+5), has at least (9999/4000)^k / 2 exponents in class
206 whose halves have all of their last k+4 digits below five. This does
not say that any of these powers pass the test at all higher digits. -/
theorem many_survive (a k : ℕ) (ha : k+5 ≤ a) (ha' : 206 ≤ a) :
    let S := (Ico a (a+4*5^(k+3))).filter fun n =>
      n%500=206 ∧ ∀ j ∈ range (k+4), 2^(n-1)/10^j%10 < 5
    9999^k ≤ 2*S.card*4000^k := by
  intro S
  obtain ⟨W,_,hw,hper,hcert⟩ := lower_certificate
  have hc : Nat.Coprime 625 (2^(k+1)) := (show Nat.Coprime 625 2 by decide).pow_right _
  obtain ⟨v,_,hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc (one_lt_pow₀ (by decide) (by omega))
  have hm : 625*v ≡ 1 [MOD 2^(k+1)] :=
    hv.trans (Nat.mod_eq_of_lt (one_lt_pow₀ (by decide) (by omega))).symm
  have hm' : 625*v ≡ 1 [MOD 2^k] := hm.of_dvd (pow_dvd_pow 2 (by omega))
  have hcover (y : ℕ) (_ : y < 10^k) (hd : 2^k ∣ y+252*v) (hl : ∀ j < k, y/10^j%10 < 5) :
      ∃ n ∈ S, 2^(n-1)/10000 ≡ y [MOD 10^k] := by
    have hx : 2^k ∣ 625*y+252 := by
      apply Nat.modEq_zero_iff_dvd.mp
      calc
        625*y+252 = 625*y+1*252 := by ring
        _ ≡ 625*y+625*v*252 [MOD 2^k] := (hm'.symm.mul_right _).add_left _
        _ = 625*(y+252*v) := by ring
        _ ≡ 0 [MOD 2^k] := (dvd_mul_of_dvd_right hd 625).modEq_zero_nat
    obtain ⟨n,hn,he,hlo,hz⟩ := realize_suffix ha ha' hx hl
    exact ⟨n, mem_filter.mpr ⟨hn,he,fun i hi => hlo i (mem_range.mp hi)⟩,hz⟩
  have hb := block_lower W hper hcert hw k (252*v) S (fun n => 2^(n-1)/10000) hcover
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 1000000 by decide)
  exact (Nat.mul_le_mul_right _ (hw _).1).trans (hb.trans_eq (by ring))

/-- The power saving in the count absorbs a loss of 1.99 per scale
in both mean square estimates. -/
lemma sparse_budget {t m : ℕ}
    (hm : m*10*4000^(t+5) ≤ 42*10001^(t+5)) :
    64*199^t*m < 9*100^t*5^(t+5) := by
  have hc : 64*42*10001^5 < 9*5^5*10*4000^5 := by decide
  have hp : (199*10001)^t ≤ (100*5*4000)^t := Nat.pow_le_pow_left (by decide) _
  apply Nat.lt_of_mul_lt_mul_right (a := 10*4000^(t+5))
  calc
    _ = 64*199^t*(m*10*4000^(t+5)) := by ring
    _ ≤ 64*199^t*(42*10001^(t+5)) := Nat.mul_le_mul_left _ hm
    _ = (64*42*10001^5)*(199*10001)^t := by rw [mul_pow]; ring
    _ < (9*5^5*10*4000^5)*(100*5*4000)^t :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc (by positivity)) (Nat.mul_le_mul_left _ hp)
    _ = _ := by rw [mul_pow, mul_pow]; ring

lemma choose_window {n : ℕ} (hn : 12500 ≤ n) :
    ∃ t j : ℕ, 1 ≤ j ∧ j ≤ 4 ∧
      n ∈ Ico (j*(4*5^(t+5))) ((j+1)*(4*5^(t+5))) := by
  have hx : ∃ t : ℕ, 4*5^(t+5) ≤ n ∧ n < 5*(4*5^(t+5)) := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨0, by decide⟩
    | succ n hn ih =>
      obtain ⟨t,ht,ht'⟩ := ih
      by_cases h : n+1 < 5*(4*5^(t+5))
      · exact ⟨t,by omega,h⟩
      · refine ⟨t+1,?_⟩
        rw [show t+1+5=t+5+1 by omega, pow_succ]
        omega
  obtain ⟨t,hl,hu⟩ := hx
  let B := 4*5^(t+5)
  have hB : 0 < B := by positivity
  refine ⟨t,n/B,(Nat.le_div_iff_mul_le hB).mpr (by rwa [one_mul]),?_,mem_Ico.mpr ?_⟩
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hB).mpr hu)
  · exact ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul hB).mp (by omega)⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
/-- The finite initial range needs only the last seventeen digits of the half. -/
lemma finite_check {n : ℕ} (hn : 12 ≤ n) (hn' : n < 12500) :
    ∃ i : ℕ, 5 ≤ 2^(n-1)/10^i%10 := by
  let found (m : ℕ) := (List.range 17).any fun i => decide (5 ≤ 2^(m-1)/10^i%10)
  have hall : (List.range 125).all (fun a => (List.range 100).all fun b =>
      decide (100*a+b < 12) || found (100*a+b)) = true := by
    unfold found
    decide +kernel
  have hrow := List.all_eq_true.mp hall (n/100) (List.mem_range.mpr (by omega))
  have hx := List.all_eq_true.mp hrow (n%100) (List.mem_range.mpr (by omega))
  rw [Nat.div_add_mod, Bool.or_eq_true, decide_eq_true_eq] at hx
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp (hx.resolve_left (by omega))
  exact ⟨i,of_decide_eq_true hi⟩

/-- If no digit of the double is odd, each of its digits equals twice
the corresponding digit of the half, without a carry from below. -/
lemma double_digit {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ i : ℕ, 2^n / 10^i % 10 % 2 ≠ 1) (i : ℕ) :
    2^n / 10^i % 10 = 2*(2^(n-1) / 10^i % 10) := by
  have he : 2^n / 10^i / 2 = 2^(n-1) / 10^i := by
    rw [Nat.div_div_eq_div_mul, mul_comm (10^i),
      show 2^n = 2*2^(n-1) by rw [← pow_succ', Nat.sub_add_cancel hn],
      Nat.mul_div_mul_left _ _ (by decide)]
  have hh := half_digits hn h i
  have hi := h i
  omega

lemma one_bound {L t n : ℕ} {S : Finset ℕ} (hL : 0 < L) (hn : n ∈ S)
    (hsize : 64*199^t*S.card < 9*100^t*L) (D : ℕ → ℕ)
    (hm : (100:ℤ)^t * ∑ m ∈ S, (2*(D m : ℤ)-9*L)^2 ≤ 64 * 199^t * L * S.card) :
    3*L < D n ∧ D n < 6*L := by
  have he : (64:ℤ)*199^t*S.card < 9*100^t*L := by exact_mod_cast hsize
  have hsum : (2*(D n : ℤ)-9*L)^2 ≤ ∑ m ∈ S, (2*(D m : ℤ)-9*L)^2 :=
    single_le_sum (f := fun m => (2*(D m : ℤ)-9*L)^2) (fun _ _ => sq_nonneg _) hn
  have hs : (2*(D n : ℤ)-9*L)^2 < (3*(L:ℤ))^2 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (100:ℤ)^t by positivity)
    calc
      _ ≤ _ := (mul_le_mul_of_nonneg_left hsum (by positivity)).trans hm
      _ = 64 * 199^t * (S.card:ℤ) * L := by ring
      _ < 9 * 100^t * (L:ℤ) * L := mul_lt_mul_of_pos_right he (by positivity)
      _ = _ := by ring
  have hh : 3*(L:ℤ) < D n ∧ (D n:ℤ) < 6*L := by
    constructor
    · by_contra! h
      have hx : 3*(L:ℤ) ≤ -(2*(D n:ℤ)-9*L) := by linarith
      have hy := pow_le_pow_left₀ (by positivity) hx 2
      rw [neg_sq] at hy
      exact (not_le.mpr hs) hy
    · by_contra! h
      have hx : 3*(L:ℤ) ≤ 2*(D n:ℤ)-9*L := by linarith
      exact (not_le.mpr hs) (pow_le_pow_left₀ (by positivity) hx 2)
  exact_mod_cast hh

set_option maxHeartbeats 450000 in
/-- The moment hypotheses suffice even without restricting n modulo 500. -/
lemma exclude (h₁ : H1) (h₂ : H2) {n : ℕ} (hn : 12 ≤ n)
    (h : ∀ i : ℕ, 2^n / 10^i % 10 % 2 ≠ 1) : False := by
  have hh := half_digits (by omega : 1 ≤ n) h
  by_cases hsmall : n < 12500
  · obtain ⟨i,hi⟩ := finite_check hn hsmall
    exact (not_le.mpr (hh i)) hi
  obtain ⟨t,j,hj,hj',hmem⟩ := choose_window (show 12500 ≤ n by omega)
  let L : ℕ := 5^(t+5)
  let S := (Ico (j*(4*L)) ((j+1)*(4*L))).filter fun n =>
    ∀ i ∈ range (t+6), 2^(n-1) / 10^i % 10 < 5
  have hnS : n ∈ S := mem_filter.mpr ⟨hmem, fun i _ => hh i⟩
  have hs : S ⊆ Ico (j*(4*L)) (j*(4*L)+4*5^(t+5)) := by
    rw [show j*(4*L)+4*5^(t+5)=(j+1)*(4*L) by unfold L; ring]
    exact filter_subset _ _
  have hl (a : ℕ) (ha : a ∈ S) : t+5+2 ≤ a := by
    have hpow : t+5+1 ≤ L := Nat.lt_pow_self (by decide : 1 < 5)
    have hj0 : 4*L ≤ j*(4*L) := Nat.le_mul_of_pos_left _ hj
    have := (mem_Ico.mp (hs ha)).1
    omega
  have hd (a : ℕ) (ha : a ∈ S) (i : ℕ) (hi : i < t+5+1) :
      2^(a-1)/10^i%10 < 5 := (mem_filter.mp ha).2 i (mem_range.mpr hi)
  have hsize := sparse_budget (large_count hs hl hd)
  let D (m : ℕ) : ℕ := ∑ i ∈ range L, 2^(m-1)/10^i%10
  let E (m : ℕ) : ℕ := ∑ i ∈ range L, 2^m/10^i%10
  have hL : 0 < L := by unfold L; positivity
  have hlo := (one_bound hL hnS hsize D (h₁ t j hj hj')).1
  have hhi := (one_bound hL hnS hsize E (h₂ t j hj hj')).2
  have he : E n = 2*D n := by
    unfold D E
    rw [mul_sum]
    exact sum_congr rfl fun i _ => double_digit (by omega) h i
  omega

/-- Both average bounds together settle the full sequence, hence the step. -/
theorem all_classes (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 12 ≤ n) :
    ∃ d ∈ Nat.digits 10 (2^n), Odd d := by
  by_contra h
  exact exclude h₁ h₂ hn fun i hi => h (OMA.R_oeis_a387907_R1.odd_digit i (2^n) hi)

theorem main : H1 → H2 → OMA.R_oeis_a387907_R1.H2 := by
  intro h₁ h₂ n hn _
  exact all_classes h₁ h₂ n hn

end OMA.R_oeis_a387907_R1_H2_R2
