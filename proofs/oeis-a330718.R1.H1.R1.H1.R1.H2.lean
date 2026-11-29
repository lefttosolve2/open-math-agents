import OMAReductions.R_oeis_a330718_R1_H1_R1_H1_R1
import Mathlib

-- Step oeis-a330718.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a330718.R1.H1.R1.H1.R1 (Z.-H. Sun's congruence)

/-!
Z.-H. Sun's congruence (J. Number Theory 128 (2008), Thm 4.1(i)), step `oeis-a330718.R1.H1.R1.H1.R1.H2`:
for a prime `p ≥ 5`, `∑_{k=1}^{p-1} 2^k/k ≡ -2 q_p(2) - 7 p^2 B_{p-3}/12 (mod p^3)`.

Elementary proof (no Kummer congruence):
* `sn_id` (exact): `G1 + 2q - H = p K`, `K = ∑_{k<p} C(p-1,k-1)/k^2`, from `∑_{k≤N} C(N,k)/k = ∑_{k≤N} (2^k-1)/k`.
* `sn_K`: `K ≡ A1 - p A2 (mod p^2)`, `A1 = ∑ (-1)^(k-1)/k^2`, `A2 = ∑ (-1)^(k-1) H_{k-1}/k^2`.
* `sn_A1`: `A1 ≡ -p B_{p-3}/2 (mod p^2)`;  `sn_A2`: `A2 ≡ -B_{p-3}/4 (mod p)` (reflection `k ↦ p-k`).
* Glaisher's `H ≡ -p^2 B_{p-3}/3 (mod p^3)` (`gl_main`, the proof of step H1, inlined) and
  `G1 + 2q + 7p^2B/12 = (H + p^2B/3) + p(K - A1 + pA2) + p(A1 + pB/2) - p^2(A2 + B/4)`.
-/

namespace OMA.GlaisherA330718

open OMA.R_oeis_a330718_R1_H1_R1_H1_R1

theorem gl_sum {p : ℕ} [Fact p.Prime] {m : ℤ} (s : Finset ℕ) (g : ℕ → ℚ)
    (h : ∀ i ∈ s, g i = 0 ∨ m ≤ padicValRat p (g i)) :
    ∑ i ∈ s, g i = 0 ∨ m ≤ padicValRat p (∑ i ∈ s, g i) := by
  apply Finset.sum_induction g (fun x => x = 0 ∨ m ≤ padicValRat p x) _ (Or.inl rfl) h
  intro a b ha hb; exact cg_add ha hb

theorem gl_int {p : ℕ} [hp : Fact p.Prime] (N : ℤ) (d : ℕ) (hd : ¬ p ∣ d) :
    (N : ℚ) / d = 0 ∨ 0 ≤ padicValRat p ((N : ℚ) / d) := by
  by_cases hN : N = 0
  · left; simp [hN]
  have hd0 : d ≠ 0 := by rintro rfl; exact hd (dvd_zero p)
  right
  rw [padicValRat.div (by exact_mod_cast hN) (by exact_mod_cast hd0), padicValRat.of_int,
    padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hd]
  simp

theorem gl_pz {p : ℕ} [hp : Fact p.Prime] (k : ℕ) (N : ℤ) (d : ℕ) (hd : ¬ p ∣ d) :
    (p : ℚ) ^ k * ((N : ℚ) / d) = 0 ∨ (k : ℤ) ≤ padicValRat p ((p : ℚ) ^ k * ((N : ℚ) / d)) := by
  have := cg_mul (cg_ppow' (p := p) k) (gl_int N d hd)
  simpa using this

theorem gl_ndvd {p : ℕ} (hp : p.Prime) {r : ℕ} (h1 : 1 ≤ r) (h2 : r < p) : ¬ p ∣ r := by
  intro h; have := Nat.le_of_dvd (by omega) h; omega

theorem gl_ndvd_mul {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) : ¬ p ∣ a * b := by
  intro h; rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · exact ha h
  · exact hb h

theorem gl_refl (p : ℕ) (f : ℕ → ℚ) :
    ∑ r ∈ Finset.Icc 1 (p - 1), f r = ∑ r ∈ Finset.Icc 1 (p - 1), f (p - r) := by
  apply Finset.sum_nbij' (fun r => p - r) (fun r => p - r)
  · intro r hr; simp only [Finset.mem_coe, Finset.mem_Icc] at hr ⊢; omega
  · intro r hr; simp only [Finset.mem_coe, Finset.mem_Icc] at hr ⊢; omega
  · intro r hr; simp only [Finset.mem_coe, Finset.mem_Icc] at hr; omega
  · intro r hr; simp only [Finset.mem_coe, Finset.mem_Icc] at hr; omega
  · intro r hr; simp only [Finset.mem_Icc] at hr
    congr 1; omega

/-- `∑ 1/r^3 ≡ 0 (mod p)`. -/
theorem gl_half {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) :
    ((1 : ℚ) / 2) = 0 ∨ 0 ≤ padicValRat p ((1 : ℚ) / 2) := by
  have := gl_int (p := p) 1 2 (by intro h; have := Nat.le_of_dvd (by norm_num) h; omega)
  simpa using this

theorem gl_H3 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (r : ℚ) ^ 3 = 0 ∨
    1 ≤ padicValRat p (∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (r : ℚ) ^ 3) := by
  haveI := Fact.mk hp
  have e : ∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (r : ℚ) ^ 3 =
      (∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (r : ℚ) ^ 3 + ∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((p - r : ℕ) : ℚ) ^ 3) / 2 := by
    rw [← gl_refl p (fun r => (1 : ℚ) / (r : ℚ) ^ 3)]; ring
  rw [e, ← Finset.sum_add_distrib]
  have hs : ∀ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (r : ℚ) ^ 3 + 1 / ((p - r : ℕ) : ℚ) ^ 3 =
      (p : ℚ) ^ 1 * ((((p : ℤ) ^ 2 - 3 * p * r + 3 * r ^ 2 : ℤ) : ℚ) / ((r ^ 3 * (p - r) ^ 3 : ℕ) : ℚ)) := by
    intro r hr; rw [Finset.mem_Icc] at hr
    have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    have hpr : ((p - r : ℕ) : ℚ) = (p : ℚ) - r := by rw [Nat.cast_sub (by omega)]
    have hpr0 : (p : ℚ) - r ≠ 0 := by rw [← hpr]; exact_mod_cast (show p - r ≠ 0 by omega)
    push_cast; rw [hpr]; field_simp; ring
  rw [Finset.sum_congr rfl hs, div_eq_mul_one_div]
  have hsum := gl_sum (p := p) (m := 1) (Finset.Icc 1 (p - 1)) _ (fun r hr => by
    rw [Finset.mem_Icc] at hr
    have := gl_pz (p := p) 1 ((p : ℤ) ^ 2 - 3 * p * r + 3 * r ^ 2) (r ^ 3 * (p - r) ^ 3)
      (gl_ndvd_mul hp (fun h => gl_ndvd hp (r := r) (by omega) (by omega) (hp.dvd_of_dvd_pow h))
        (fun h => gl_ndvd hp (r := p - r) (by omega) (by omega) (hp.dvd_of_dvd_pow h)))
    push_cast at this ⊢; exact this)
  have := cg_mul hsum (gl_half h5)
  simpa using this

/-- `2 H + p H_2 ≡ 0 (mod p^3)`. -/
theorem gl_a (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    2 * (∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / r) + p * (∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (r : ℚ) ^ 2) = 0 ∨
    3 ≤ padicValRat p (2 * (∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / r) + p * (∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (r : ℚ) ^ 2)) := by
  haveI := Fact.mk hp
  have e : 2 * (∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / r) + p * (∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (r : ℚ) ^ 2) =
      (∑ r ∈ Finset.Icc 1 (p - 1), ((1 : ℚ) / r + 1 / ((p - r : ℕ) : ℚ) + p * (1 / (r : ℚ) ^ 2) + (p : ℚ) ^ 2 * (1 / (r : ℚ) ^ 3)))
      - (p : ℚ) ^ 2 * (∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (r : ℚ) ^ 3) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← gl_refl p (fun r => (1 : ℚ) / r)]
    ring
  rw [e]
  have hs : ∀ r ∈ Finset.Icc 1 (p - 1), ((1 : ℚ) / r + 1 / ((p - r : ℕ) : ℚ) + p * (1 / (r : ℚ) ^ 2) + (p : ℚ) ^ 2 * (1 / (r : ℚ) ^ 3)) =
      (p : ℚ) ^ 3 * (((1 : ℤ) : ℚ) / ((r ^ 3 * (p - r) : ℕ) : ℚ)) := by
    intro r hr; rw [Finset.mem_Icc] at hr
    have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    have hpr : ((p - r : ℕ) : ℚ) = (p : ℚ) - r := by rw [Nat.cast_sub (by omega)]
    have hpr0 : (p : ℚ) - r ≠ 0 := by rw [← hpr]; exact_mod_cast (show p - r ≠ 0 by omega)
    push_cast; rw [hpr]; field_simp; ring
  rw [Finset.sum_congr rfl hs]
  have hsum := gl_sum (p := p) (m := 3) (Finset.Icc 1 (p - 1))
    (fun r => (p : ℚ) ^ 3 * (((1 : ℤ) : ℚ) / ((r ^ 3 * (p - r) : ℕ) : ℚ))) (fun r hr => by
    rw [Finset.mem_Icc] at hr
    have := gl_pz (p := p) 3 1 (r ^ 3 * (p - r))
      (gl_ndvd_mul hp (fun h => gl_ndvd hp (r := r) (by omega) (by omega) (hp.dvd_of_dvd_pow h))
        (gl_ndvd hp (r := p - r) (by omega) (by omega)))
    exact this)
  have h2 := cg_mul (cg_ppow' (p := p) 2) (gl_H3 p hp h5)
  push_cast at h2
  exact cg_sub hsum (by simpa using h2)

theorem gl_split1 (n : ℕ) (f : ℕ → ℚ) :
    ∑ r ∈ Finset.Icc 1 (2 * n), f r = ∑ i ∈ Finset.Icc 1 n, (f (2 * i) + f (2 * i - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega)]
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, show 2 * n + 1 + 1 - 1 = 2 * n + 1 by omega]
    ring

theorem gl_split2 (n : ℕ) (f : ℕ → ℚ) :
    ∑ r ∈ Finset.Icc 1 (2 * n), f r = ∑ i ∈ Finset.Icc 1 n, (f i + f (n + i)) := by
  rw [Finset.sum_add_distrib]
  have h1 : Finset.Icc 1 (2 * n) = Finset.Icc 1 n ∪ Finset.Icc (n + 1) (2 * n) := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hd : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) (2 * n)) := by
    rw [Finset.disjoint_left]; intro x hx hx'; simp only [Finset.mem_Icc] at hx hx'; omega
  rw [h1, Finset.sum_union hd]
  congr 1
  apply Finset.sum_nbij' (fun r => r - n) (fun i => n + i)
  · intro r hr; simp only [Finset.mem_coe, Finset.mem_Icc] at hr ⊢; omega
  · intro r hr; simp only [Finset.mem_coe, Finset.mem_Icc] at hr ⊢; omega
  · intro r hr; simp only [Finset.mem_coe, Finset.mem_Icc] at hr; omega
  · intro r hr; simp only [Finset.mem_coe, Finset.mem_Icc] at hr; omega
  · intro r hr; simp only [Finset.mem_Icc] at hr; congr 1; omega

/-- doubling: `3 H_2 ≡ p ∑_{i ≤ n} 1/(n+i)^3 (mod p^2)`, `p = 2n+1`. -/
theorem gl_b (n : ℕ) (hp : (2 * n + 1).Prime) (h5 : 5 ≤ 2 * n + 1) :
    3 * (∑ r ∈ Finset.Icc 1 (2 * n), (1 : ℚ) / (r : ℚ) ^ 2)
      - ((2 * n + 1 : ℕ) : ℚ) * (∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / ((n + i : ℕ) : ℚ) ^ 3) = 0 ∨
    2 ≤ padicValRat (2 * n + 1) (3 * (∑ r ∈ Finset.Icc 1 (2 * n), (1 : ℚ) / (r : ℚ) ^ 2)
      - ((2 * n + 1 : ℕ) : ℚ) * (∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / ((n + i : ℕ) : ℚ) ^ 3)) := by
  haveI := Fact.mk hp
  set p := 2 * n + 1 with hpd
  have e : 3 * (∑ r ∈ Finset.Icc 1 (2 * n), (1 : ℚ) / (r : ℚ) ^ 2)
      - (p : ℚ) * (∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / ((n + i : ℕ) : ℚ) ^ 3) =
      4 * (∑ r ∈ Finset.Icc 1 (2 * n), (1 : ℚ) / (r : ℚ) ^ 2) - (∑ r ∈ Finset.Icc 1 (2 * n), (1 : ℚ) / (r : ℚ) ^ 2)
      - (p : ℚ) * (∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / ((n + i : ℕ) : ℚ) ^ 3) := by ring
  rw [e]
  have k1 := gl_split1 n (fun r => (1 : ℚ) / (r : ℚ) ^ 2)
  have k2 := gl_split2 n (fun r => (1 : ℚ) / (r : ℚ) ^ 2)

  have e2 : 4 * (∑ r ∈ Finset.Icc 1 (2 * n), (1 : ℚ) / (r : ℚ) ^ 2) - (∑ r ∈ Finset.Icc 1 (2 * n), (1 : ℚ) / (r : ℚ) ^ 2)
      - (p : ℚ) * (∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / ((n + i : ℕ) : ℚ) ^ 3) =
      ∑ i ∈ Finset.Icc 1 n, (4 * ((1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ 2 + 1 / ((2 * i - 1 : ℕ) : ℚ) ^ 2)
        - ((1 : ℚ) / (i : ℚ) ^ 2 + 1 / ((n + i : ℕ) : ℚ) ^ 2)
        - (p : ℚ) * (1 / ((n + i : ℕ) : ℚ) ^ 3)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← k2]
    congr 2
    rw [k1]
  rw [e2]
  have hs : ∀ i ∈ Finset.Icc 1 n,
      4 * ((1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ 2 + 1 / ((2 * i - 1 : ℕ) : ℚ) ^ 2)
        - ((1 : ℚ) / (i : ℚ) ^ 2 + 1 / ((n + i : ℕ) : ℚ) ^ 2)
        - (p : ℚ) * (1 / ((n + i : ℕ) : ℚ) ^ 3) =
      (p : ℚ) ^ 2 * ((((4 * (3 * (2 * (n + i)) - 2 * p) : ℤ)) : ℚ) / ((8 * (n + i) ^ 3 * (2 * i - 1) ^ 2 : ℕ) : ℚ)) := by
    intro i hi; rw [Finset.mem_Icc] at hi
    have h1 : ((2 * i - 1 : ℕ) : ℚ) = 2 * (i : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hi0 : (i : ℚ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
    have hni : (n : ℚ) + i ≠ 0 := by exact_mod_cast (show n + i ≠ 0 by omega)
    have h2i : 2 * (i : ℚ) - 1 ≠ 0 := by rw [← h1]; exact_mod_cast (show 2 * i - 1 ≠ 0 by omega)
    have hd : ((8 * (n + i) ^ 3 * (2 * i - 1) ^ 2 : ℕ) : ℚ) = 8 * ((n : ℚ) + i) ^ 3 * (2 * (i : ℚ) - 1) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, h1]; push_cast; ring
    rw [hd, h1, hpd]; push_cast
    field_simp; ring
  rw [Finset.sum_congr rfl hs]
  apply gl_sum (p := p)
  intro i hi; rw [Finset.mem_Icc] at hi
  apply gl_pz
  refine gl_ndvd_mul hp (gl_ndvd_mul hp ?_ ?_) ?_
  · exact fun h => by
      have h' : p ∣ 2 ^ 3 := by norm_num; exact h
      have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h'); omega
  · exact fun h => gl_ndvd hp (r := n + i) (by omega) (by omega) (hp.dvd_of_dvd_pow h)
  · exact fun h => gl_ndvd hp (r := 2 * i - 1) (by omega) (by omega) (hp.dvd_of_dvd_pow h)



theorem l1_sum (p : ℕ) [Fact p.Prime] (e : ℤ) (s : Finset ℕ) (g : ℕ → ℚ)
    (h : ∀ i ∈ s, g i = 0 ∨ e ≤ padicValRat p (g i)) :
    ∑ i ∈ s, g i = 0 ∨ e ≤ padicValRat p (∑ i ∈ s, g i) :=
  Finset.sum_induction g (fun x => x = 0 ∨ e ≤ padicValRat p x) (fun _ _ ha hb => cg_add ha hb)
    (Or.inl rfl) h

theorem l1_even (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : 2 * k + 2 ≤ p) :
    bernoulli (2 * k) = 0 ∨ 0 ≤ padicValRat p (bernoulli (2 * k)) := by
  have := Fact.mk hp
  obtain ⟨n, hn⟩ := Bernoulli.vonStaudt_clausen k
  set T := ∑ q ∈ Finset.range (2 * k + 2) with q.Prime ∧ (q - 1) ∣ 2 * k, (1 : ℚ) / q
  have hB : bernoulli (2 * k) = (n : ℚ) - T := by rw [hn]; ring
  have hT : T = 0 ∨ 0 ≤ padicValRat p T := by
    apply mi_sum0
    intro q hq
    rw [Finset.mem_filter, Finset.mem_range] at hq
    right
    have hqp : q ≠ p := by omega
    rw [cg_inv q]
    intro hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq.2.1).mp hd).symm
  have hN : (n : ℚ) = 0 ∨ 0 ≤ padicValRat p (n : ℚ) := by
    right; rw [padicValRat.of_int]; positivity
  rw [hB]; exact cg_sub hN hT

theorem l1_bern (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (i : ℕ) (hi : i + 2 ≤ p) :
    bernoulli i = 0 ∨ 0 ≤ padicValRat p (bernoulli i) := by
  have := Fact.mk hp
  rcases Nat.even_or_odd i with ⟨k, hk⟩ | hodd
  · rw [show i = 2 * k by omega]; exact l1_even p hp k (by omega)
  · by_cases h1 : i = 1
    · subst h1; rw [bernoulli_one]; right
      rw [show (-1 : ℚ) / 2 = -(1 / 2) by ring, padicValRat.neg, show (1 : ℚ) / 2 = 1 / ((2 : ℕ) : ℚ) by norm_num, cg_inv 2]
      intro hd; have := Nat.le_of_dvd (by norm_num) hd; omega
    · left; exact bernoulli_eq_zero_of_odd hodd (by obtain ⟨r, hr⟩ := hodd; omega)

theorem gl_L1 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (∑ j ∈ Finset.range p, (j : ℚ) ^ (p - 3)) - p * bernoulli (p - 3) = 0 ∨
    2 ≤ padicValRat p ((∑ j ∈ Finset.range p, (j : ℚ) ^ (p - 3)) - p * bernoulli (p - 3)) := by
  have := Fact.mk hp
  obtain ⟨m, hm⟩ : ∃ m, p - 3 = m := ⟨_, rfl⟩
  rw [hm, sum_range_pow, Finset.sum_range_succ]
  have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  have hlast : bernoulli m * ((m + 1).choose m : ℕ) * (p : ℚ) ^ (m + 1 - m) / ((m : ℚ) + 1)
      = p * bernoulli m := by
    rw [Nat.choose_succ_self_right, show m + 1 - m = 1 by omega]
    push_cast; field_simp
  rw [hlast, add_sub_cancel_right]
  apply l1_sum
  intro i hi
  rw [Finset.mem_range] at hi
  have hinv : (1 : ℚ) / ((m + 1 : ℕ) : ℚ) = 0 ∨ 0 ≤ padicValRat p ((1 : ℚ) / ((m + 1 : ℕ) : ℚ)) := by
    right; rw [cg_inv]
    intro hd
    have := Nat.le_of_dvd (by omega) hd; omega
  have h1 := cg_mul (cg_mul (cg_mul (l1_bern p hp h5 i (by omega)) (cg_nat ((m + 1).choose i)))
    (cg_ppow' (p := p) (m + 1 - i))) hinv
  have e : bernoulli i * (((m + 1).choose i : ℕ) : ℚ) * (p : ℚ) ^ (m + 1 - i) / ((m : ℚ) + 1)
      = bernoulli i * (((m + 1).choose i : ℕ) : ℚ) * (p : ℚ) ^ (m + 1 - i) * ((1 : ℚ) / ((m + 1 : ℕ) : ℚ)) := by
    push_cast; ring
  rw [e]
  refine cg_mono h1 ?_
  push_cast
  omega




theorem vc_sum {p : ℕ} [Fact p.Prime] {m : ℤ} (s : Finset ℕ) (g : ℕ → ℚ)
    (h : ∀ i ∈ s, g i = 0 ∨ m ≤ padicValRat p (g i)) :
    ∑ i ∈ s, g i = 0 ∨ m ≤ padicValRat p (∑ i ∈ s, g i) := by
  apply Finset.sum_induction g (fun x => x = 0 ∨ m ≤ padicValRat p x) _ (Or.inl rfl) h
  intro a b ha hb; exact cg_add ha hb

theorem vc_split1 {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ r ∈ Finset.Icc 1 (2 * n), f r = ∑ i ∈ Finset.Icc 1 n, (f (2 * i) + f (2 * i - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega)]
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, show 2 * n + 1 + 1 - 1 = 2 * n + 1 by omega]
    abel

theorem vc_split2 {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ r ∈ Finset.Icc 1 (2 * n), f r = ∑ i ∈ Finset.Icc 1 n, (f i + f (n + i)) := by
  rw [Finset.sum_add_distrib]
  have h1 : Finset.Icc 1 (2 * n) = Finset.Icc 1 n ∪ Finset.Icc (n + 1) (2 * n) := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hd : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) (2 * n)) := by
    rw [Finset.disjoint_left]; intro x hx hx'; simp only [Finset.mem_Icc] at hx hx'; omega
  rw [h1, Finset.sum_union hd]
  congr 1
  apply Finset.sum_nbij' (fun r => r - n) (fun i => n + i)
  · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
  · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
  · intro r hr; simp only [Finset.mem_Icc] at hr; omega
  · intro r hr; simp only [Finset.mem_Icc] at hr; omega
  · intro r hr; simp only [Finset.mem_Icc] at hr; congr 1; omega

theorem vc_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ r ∈ Finset.range (n + 1), f r = f 0 + ∑ r ∈ Finset.Icc 1 n, f r := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  congr 1

theorem vc_binom (x p : ℤ) (k : ℕ) :
    p ^ 2 ∣ (x - p) ^ (k + 1) - x ^ (k + 1) + (k + 1) * x ^ k * p := by
  induction k with
  | zero => exact ⟨0, by ring⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨(x - p) * c + (k + 1) * x ^ k, ?_⟩
    push_cast
    linear_combination (x - p) * hc

theorem vc_int (n k : ℕ) :
    ((2 * n + 1 : ℕ) : ℤ) ^ 2 ∣ (2 ^ (k + 1) - 1) * (∑ r ∈ Finset.Icc 1 (2 * n), (r : ℤ) ^ (k + 1))
      - (k + 1) * 2 ^ k * ((2 * n + 1 : ℕ) : ℤ) * (∑ i ∈ Finset.Icc 1 n, ((n + i : ℕ) : ℤ) ^ k) := by
  have e : (2 ^ (k + 1) - 1) * (∑ r ∈ Finset.Icc 1 (2 * n), (r : ℤ) ^ (k + 1))
      - (k + 1) * 2 ^ k * ((2 * n + 1 : ℕ) : ℤ) * (∑ i ∈ Finset.Icc 1 n, ((n + i : ℕ) : ℤ) ^ k) =
      2 ^ (k + 1) * (∑ r ∈ Finset.Icc 1 (2 * n), (r : ℤ) ^ (k + 1)) - (∑ r ∈ Finset.Icc 1 (2 * n), (r : ℤ) ^ (k + 1))
      - (k + 1) * 2 ^ k * ((2 * n + 1 : ℕ) : ℤ) * (∑ i ∈ Finset.Icc 1 n, ((n + i : ℕ) : ℤ) ^ k) := by ring
  rw [e]
  nth_rewrite 1 [vc_split2 n (fun r => (r : ℤ) ^ (k + 1))]
  rw [vc_split1 n (fun r => (r : ℤ) ^ (k + 1)), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i hi; rw [Finset.mem_Icc] at hi
  have h1 : ((2 * i - 1 : ℕ) : ℤ) = 2 * ((n + i : ℕ) : ℤ) - ((2 * n + 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [h1]
  have := vc_binom (2 * ((n + i : ℕ) : ℤ)) ((2 * n + 1 : ℕ) : ℤ) k
  have e2 : (2 : ℤ) ^ (k + 1) * (((i : ℕ) : ℤ) ^ (k + 1) + ((n + i : ℕ) : ℤ) ^ (k + 1)) -
      (((2 * i : ℕ) : ℤ) ^ (k + 1) + (2 * ((n + i : ℕ) : ℤ) - ((2 * n + 1 : ℕ) : ℤ)) ^ (k + 1)) -
      (k + 1) * 2 ^ k * ((2 * n + 1 : ℕ) : ℤ) * ((n + i : ℕ) : ℤ) ^ k =
      -((2 * ((n + i : ℕ) : ℤ) - ((2 * n + 1 : ℕ) : ℤ)) ^ (k + 1) - (2 * ((n + i : ℕ) : ℤ)) ^ (k + 1)
        + (k + 1) * (2 * ((n + i : ℕ) : ℤ)) ^ k * ((2 * n + 1 : ℕ) : ℤ)) := by
    push_cast; simp only [mul_pow]; ring
  rw [e2]; exact (dvd_neg).mpr this

theorem vc_zint {p : ℕ} [Fact p.Prime] (z : ℤ) : (z : ℚ) = 0 ∨ 0 ≤ padicValRat p (z : ℚ) := by
  right; rw [padicValRat.of_int]; positivity

theorem vc_dvd {p : ℕ} [Fact p.Prime] (z : ℤ) (h : (p : ℤ) ∣ z) :
    (z : ℚ) = 0 ∨ 1 ≤ padicValRat p (z : ℚ) := by
  obtain ⟨c, rfl⟩ := h
  have := cg_mul (cg_ppow' (p := p) 1) (vc_zint (p := p) c)
  push_cast; simpa using this

theorem vc_ferm (p : ℕ) (hp : p.Prime) (a : ℕ) (ha : ¬ p ∣ a) : (p : ℤ) ∣ (a : ℤ) ^ (p - 1) - 1 := by
  have hc : IsCoprime (a : ℤ) (p : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    exact ((Nat.Prime.coprime_iff_not_dvd hp).2 ha).symm
  exact (Int.ModEq.pow_card_sub_one_eq_one hp hc).symm.dvd

theorem gl_c (n : ℕ) (hp : (2 * n + 1).Prime) (h5 : 5 ≤ 2 * n + 1)
    (hL1 : (∑ j ∈ Finset.range (2 * n + 1), (j : ℚ) ^ (2 * n + 1 - 3)) - ((2 * n + 1 : ℕ) : ℚ) * bernoulli (2 * n + 1 - 3) = 0 ∨
      2 ≤ padicValRat (2 * n + 1) ((∑ j ∈ Finset.range (2 * n + 1), (j : ℚ) ^ (2 * n + 1 - 3)) - ((2 * n + 1 : ℕ) : ℚ) * bernoulli (2 * n + 1 - 3))) :
    (∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / ((n + i : ℕ) : ℚ) ^ 3) - 2 * bernoulli (2 * n + 1 - 3) = 0 ∨
    1 ≤ padicValRat (2 * n + 1) ((∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / ((n + i : ℕ) : ℚ) ^ 3) - 2 * bernoulli (2 * n + 1 - 3)) := by
  have := Fact.mk hp
  have hvs := bc_vs (2 * n + 1) hp h5
  obtain ⟨k, hk⟩ : ∃ k, 2 * n + 1 - 3 = k + 1 := ⟨2 * n - 3, by omega⟩
  rw [hk] at hL1 hvs ⊢
  have hpk : 2 * n + 1 - 1 = k + 3 := by omega
  rw [vc_range (2 * n)] at hL1
  simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero k), zero_add] at hL1
  obtain ⟨R, hR⟩ := vc_int n k
  set p := 2 * n + 1 with hpd
  set B := bernoulli (k + 1) with hB
  set Wz := ∑ r ∈ Finset.Icc 1 (2 * n), (r : ℤ) ^ (k + 1) with hWz
  set Uz := ∑ i ∈ Finset.Icc 1 n, ((n + i : ℕ) : ℤ) ^ k with hUz
  have hW : ∑ r ∈ Finset.Icc 1 (2 * n), (r : ℚ) ^ (k + 1) = (Wz : ℚ) := by rw [hWz]; push_cast; rfl
  rw [hW] at hL1
  have hRq : (2 ^ (k + 1) - 1) * (Wz : ℚ) - (k + 1) * 2 ^ k * (p : ℚ) * (Uz : ℚ) = (p : ℚ) ^ 2 * (R : ℚ) := by
    have := congrArg (fun z : ℤ => (z : ℚ)) hR
    push_cast at this; exact this
  set X := (2 ^ (k + 1) - 1) * B - (k + 1) * 2 ^ k * (Uz : ℚ) with hX
  have hpX : (p : ℚ) * X = -((2 ^ (k + 1) - 1) * ((Wz : ℚ) - p * B)) + (p : ℚ) ^ 2 * (R : ℚ) := by
    rw [hX]; linear_combination hRq
  have h2int : ((2 : ℚ) ^ (k + 1) - 1) = 0 ∨ 0 ≤ padicValRat p ((2 : ℚ) ^ (k + 1) - 1) := by
    have := vc_zint (p := p) (2 ^ (k + 1) - 1); push_cast at this; exact this
  have hpX2 : (p : ℚ) * X = 0 ∨ 2 ≤ padicValRat p ((p : ℚ) * X) := by
    rw [hpX]
    have a1 := cg_neg (cg_mul h2int hL1)
    have a2 := cg_mul (cg_ppow' (p := p) 2) (vc_zint (p := p) R)
    simp only [zero_add] at a1
    exact cg_add a1 (by simpa using a2)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hX1 : X = 0 ∨ 1 ≤ padicValRat p X := by
    have := cg_divp (p := p) 1 hpX2
    rw [pow_one, mul_div_cancel_left₀ _ hp0] at this
    simpa using this
  -- Fermat facts
  have hf2 : (p : ℤ) ∣ (2 : ℤ) ^ (k + 3) - 1 := by
    have := vc_ferm p hp 2 (by intro h; have := Nat.le_of_dvd (by norm_num) h; omega)
    rw [hpk] at this; exact_mod_cast this
  have hA : (8 * (2 : ℚ) ^ (k + 1) - 2) * B = 0 ∨ 1 ≤ padicValRat p ((8 * (2 : ℚ) ^ (k + 1) - 2) * B) := by
    have := vc_dvd (p := p) (2 * ((2 : ℤ) ^ (k + 3) - 1)) (dvd_mul_of_dvd_right hf2 _)
    have e : (((2 * ((2 : ℤ) ^ (k + 3) - 1)) : ℤ) : ℚ) = 8 * (2 : ℚ) ^ (k + 1) - 2 := by push_cast; ring
    rw [e] at this
    have := cg_mul this hvs
    simpa using this
  have hC : ((k : ℚ) + 1) * (8 * (2 : ℚ) ^ k - 1) * (Uz : ℚ) = 0 ∨
      1 ≤ padicValRat p (((k : ℚ) + 1) * (8 * (2 : ℚ) ^ k - 1) * (Uz : ℚ)) := by
    have h1 := vc_dvd (p := p) ((2 : ℤ) ^ (k + 3) - 1) hf2
    have e : ((((2 : ℤ) ^ (k + 3) - 1) : ℤ) : ℚ) = 8 * (2 : ℚ) ^ k - 1 := by push_cast; ring
    rw [e] at h1
    have h0 := cg_nat (p := p) (k + 1)
    push_cast at h0
    have := cg_mul (cg_mul h0 h1) (vc_zint (p := p) Uz)
    simpa using this
  have hD : (p : ℚ) * (Uz : ℚ) = 0 ∨ 1 ≤ padicValRat p ((p : ℚ) * (Uz : ℚ)) := by
    have := cg_mul (cg_ppow' (p := p) 1) (vc_zint (p := p) Uz)
    simpa using this
  set T := ∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / ((n + i : ℕ) : ℚ) ^ 3 with hT
  have hE : (Uz : ℚ) - T = 0 ∨ 1 ≤ padicValRat p ((Uz : ℚ) - T) := by
    have eU : (Uz : ℚ) = ∑ i ∈ Finset.Icc 1 n, ((n + i : ℕ) : ℚ) ^ k := by rw [hUz]; push_cast; rfl
    rw [eU, hT, ← Finset.sum_sub_distrib]
    apply vc_sum
    intro i hi; rw [Finset.mem_Icc] at hi
    have hnd : ¬ p ∣ (n + i) := by intro h; have := Nat.le_of_dvd (by omega) h; omega
    have hf := vc_ferm p hp (n + i) hnd
    rw [hpk] at hf
    have h1 := vc_dvd (p := p) _ hf
    have h3 : ¬ p ∣ (n + i) ^ 3 := fun h => hnd (hp.dvd_of_dvd_pow h)
    have hinv := cg_inv (p := p) ((n + i) ^ 3) h3
    have h4 : (1 : ℚ) / (((n + i) ^ 3 : ℕ) : ℚ) = 0 ∨ 0 ≤ padicValRat p ((1 : ℚ) / (((n + i) ^ 3 : ℕ) : ℚ)) :=
      Or.inr (by rw [hinv])
    have := cg_mul h1 h4
    have hni : ((n + i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show n + i ≠ 0 by omega)
    have e : ((((n + i : ℕ) : ℤ) ^ (k + 3) - 1 : ℤ) : ℚ) * (1 / (((n + i) ^ 3 : ℕ) : ℚ)) =
        ((n + i : ℕ) : ℚ) ^ k - 1 / ((n + i : ℕ) : ℚ) ^ 3 := by
      push_cast
      push_cast at hni
      field_simp; ring
    rw [e] at this; simpa using this
  -- assemble
  have key : 3 * (T - 2 * B) = 8 * X - (8 * (2 : ℚ) ^ (k + 1) - 2) * B
      + ((k : ℚ) + 1) * (8 * (2 : ℚ) ^ k - 1) * (Uz : ℚ) + (p : ℚ) * (Uz : ℚ) - 3 * ((Uz : ℚ) - T) := by
    have hkq : (p : ℚ) = (k : ℚ) + 4 := by
      have : p = k + 4 := by omega
      rw [this]; push_cast; ring
    rw [hX, hkq]; ring
  have h8X : 8 * X = 0 ∨ 1 ≤ padicValRat p (8 * X) := by
    have := cg_mul (cg_nat (p := p) 8) hX1; push_cast at this; simpa using this
  have h3 : 3 * ((Uz : ℚ) - T) = 0 ∨ 1 ≤ padicValRat p (3 * ((Uz : ℚ) - T)) := by
    have := cg_mul (cg_nat (p := p) 3) hE; push_cast at this; simpa using this
  have hY : 3 * (T - 2 * B) = 0 ∨ 1 ≤ padicValRat p (3 * (T - 2 * B)) := by
    rw [key]; exact cg_sub (cg_add (cg_add (cg_sub h8X hA) hC) hD) h3
  have hthird : ((1 : ℚ) / 3) = 0 ∨ 0 ≤ padicValRat p ((1 : ℚ) / 3) := by
    right
    have := cg_inv (p := p) 3 (by intro h; have := Nat.le_of_dvd (by norm_num) h; omega)
    push_cast at this; rw [this]
  have := cg_mul hthird hY
  have e : (1 : ℚ) / 3 * (3 * (T - 2 * B)) = T - 2 * B := by ring
  rw [e] at this; simpa using this



theorem gl_main : OMA.R_oeis_a330718_R1_H1_R1_H1_R1.H1 := by
  intro p hp h5
  haveI := Fact.mk hp
  obtain ⟨n, hn⟩ : ∃ n, p = 2 * n + 1 := by
    rcases hp.eq_two_or_odd' with h | ⟨m, hm⟩
    · omega
    · exact ⟨m, hm⟩
  have ha := gl_a p hp h5
  have hb := gl_b n (hn ▸ hp) (hn ▸ h5)
  have hc := gl_c n (hn ▸ hp) (hn ▸ h5) (hn ▸ gl_L1 p hp h5)
  subst hn
  rw [show 2 * n + 1 - 1 = 2 * n by omega] at ha ⊢
  set p := 2 * n + 1 with hpd
  set H := ∑ r ∈ Finset.Icc 1 (2 * n), (1 : ℚ) / r
  set H2 := ∑ r ∈ Finset.Icc 1 (2 * n), (1 : ℚ) / (r : ℚ) ^ 2
  set T3 := ∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / ((n + i : ℕ) : ℚ) ^ 3
  set B := bernoulli (p - 3)
  have e : H + (p : ℚ) ^ 2 * B / 3 =
      ((((3 : ℕ) : ℚ) * (2 * H + p * H2) - (p : ℚ) ^ 1 * (3 * H2 - p * T3) - (p : ℚ) ^ 2 * (T3 - 2 * B))) * (((1 : ℤ) : ℚ) / ((6 : ℕ) : ℚ)) := by
    push_cast; ring
  rw [e]
  have h6 : ¬ p ∣ 6 := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp (show p ∣ 2 * 3 by norm_num; exact h) with h | h
    · have := Nat.le_of_dvd (by norm_num) h; omega
    · have := Nat.le_of_dvd (by norm_num) h; omega
  have t1 := cg_mul (cg_nat (p := p) 3) ha
  have t2 := cg_mul (cg_ppow' (p := p) 1) hb
  have t3 := cg_mul (cg_ppow' (p := p) 2) hc
  have := cg_mul (cg_sub (cg_sub (cg_mono (n := 3) t1 (by norm_num)) (cg_mono (n := 3) t2 (by norm_num))) (cg_mono (n := 3) t3 (by norm_num)))
    (gl_int (p := p) 1 6 h6)
  simpa using this
end OMA.GlaisherA330718

namespace OMA.SunA330718

open OMA.R_oeis_a330718_R1_H1_R1_H1_R1 OMA.GlaisherA330718


theorem sk_icc (N : ℕ) (f : ℕ → ℚ) :
    ∑ k ∈ Finset.Icc 1 N, f k = ∑ j ∈ Finset.range N, f (j + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem sk_half (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), ((N.choose j : ℕ) : ℚ) / ((j : ℚ) + 1) =
      ((2 : ℚ) ^ (N + 1) - 1) / ((N : ℚ) + 1) := by
  have e : ∀ j ∈ Finset.range (N + 1), ((N.choose j : ℕ) : ℚ) / ((j : ℚ) + 1) =
      (((N + 1).choose (j + 1) : ℕ) : ℚ) / ((N : ℚ) + 1) := by
    intro j _
    have h := Nat.add_one_mul_choose_eq N j
    have h' : ((N : ℚ) + 1) * (N.choose j : ℚ) = ((N + 1).choose (j + 1) : ℚ) * ((j : ℚ) + 1) := by
      exact_mod_cast h
    rw [div_eq_div_iff (by positivity) (by positivity)]; linarith
  rw [Finset.sum_congr rfl e, ← Finset.sum_div]
  congr 1
  have h2 := Nat.sum_range_choose (N + 1)
  rw [Finset.sum_range_succ'] at h2
  have h3 : (∑ j ∈ Finset.range (N + 1), (((N + 1).choose (j + 1) : ℕ) : ℚ)) + 1 = 2 ^ (N + 1) := by
    exact_mod_cast h2
  linarith

theorem sk_class (N : ℕ) :
    ∑ j ∈ Finset.range N, ((N.choose (j + 1) : ℕ) : ℚ) / ((j : ℚ) + 1) =
      ∑ j ∈ Finset.range N, ((2 : ℚ) ^ (j + 1) - 1) / ((j : ℚ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : ∀ j ∈ Finset.range (N + 1), (((N + 1).choose (j + 1) : ℕ) : ℚ) / ((j : ℚ) + 1) =
        ((N.choose (j + 1) : ℕ) : ℚ) / ((j : ℚ) + 1) + ((N.choose j : ℕ) : ℚ) / ((j : ℚ) + 1) := by
      intro j _; rw [Nat.choose_succ_succ']; push_cast; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, sk_half, Finset.sum_range_succ,
      Nat.choose_succ_self, ih, Finset.sum_range_succ (fun j => ((2 : ℚ) ^ (j + 1) - 1) / ((j : ℚ) + 1))]
    simp

/-- exact: `G1 + 2q - H = p K`, `K = ∑_{k<p} C(p-1,k-1)/k^2`. -/
theorem sn_id (p : ℕ) (hp : p.Prime) :
    (∑ r ∈ Finset.Icc 1 (p - 1), (2 : ℚ) ^ r / r) + 2 * (((2 : ℚ) ^ (p - 1) - 1) / p)
      - (∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / r) =
    (p : ℚ) * ∑ k ∈ Finset.Icc 1 (p - 1), (((p - 1).choose (k - 1) : ℕ) : ℚ) / (k : ℚ) ^ 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.one_lt; omega⟩
  simp only [Nat.add_sub_cancel]
  rw [sk_icc, sk_icc, sk_icc]
  simp only [Nat.add_sub_cancel]
  have hc := sk_class (n + 1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j => ((2 : ℚ) ^ (j + 1) - 1) / ((j : ℚ) + 1)),
    Nat.choose_self] at hc
  have e : ∀ j ∈ Finset.range n, (((n + 1).choose (j + 1) : ℕ) : ℚ) / ((j : ℚ) + 1) =
      ((n : ℚ) + 1) * (((n.choose j : ℕ) : ℚ) / ((j : ℚ) + 1) ^ 2) := by
    intro j _
    have h := Nat.add_one_mul_choose_eq n j
    have h' : ((n : ℚ) + 1) * (n.choose j : ℚ) = ((n + 1).choose (j + 1) : ℚ) * ((j : ℚ) + 1) := by
      exact_mod_cast h
    field_simp; linarith
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum] at hc
  have e2 : ∑ j ∈ Finset.range n, ((2 : ℚ) ^ (j + 1) - 1) / ((j : ℚ) + 1) =
      ∑ j ∈ Finset.range n, (2 : ℚ) ^ (j + 1) / ((j : ℚ) + 1) - ∑ j ∈ Finset.range n, (1 : ℚ) / ((j : ℚ) + 1) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
  rw [e2] at hc
  push_cast
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  have : ((2 : ℚ) ^ (n + 1) - 1) / ((n : ℚ) + 1) - ((1 : ℕ) : ℚ) / ((n : ℚ) + 1) =
      2 * (((2 : ℚ) ^ n - 1) / ((n : ℚ) + 1)) := by
    field_simp; ring
  push_cast at hc this
  linarith

theorem sk_D (p : ℕ) [hp : Fact p.Prime] (j : ℕ) (hj : j < p) :
    (((p - 1).choose j : ℕ) : ℚ) - (-1 : ℚ) ^ j * (1 - p * ∑ i ∈ Finset.Icc 1 j, (1 : ℚ) / i) = 0 ∨
    2 ≤ padicValRat p ((((p - 1).choose j : ℕ) : ℚ) - (-1 : ℚ) ^ j * (1 - p * ∑ i ∈ Finset.Icc 1 j, (1 : ℚ) / i)) := by
  induction j with
  | zero => left; simp
  | succ j ih =>
    have IH := ih (by omega)
    have hc : (((p - 1).choose (j + 1) : ℕ) : ℚ) * ((j : ℚ) + 1) =
        ((p - 1).choose j : ℚ) * (((p - 1 - j : ℕ) : ℚ)) := by
      exact_mod_cast Nat.choose_succ_right_eq (p - 1) j
    have hs : (((p - 1 - j : ℕ) : ℚ)) = (p : ℚ) - ((j : ℚ) + 1) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hs] at hc
    have hj0 : (j : ℚ) + 1 ≠ 0 := by positivity
    have hC : (((p - 1).choose (j + 1) : ℕ) : ℚ) =
        ((p - 1).choose j : ℚ) * ((p : ℚ) - ((j : ℚ) + 1)) / ((j : ℚ) + 1) := by
      rw [eq_div_iff hj0]; exact hc
    have hH : ∑ i ∈ Finset.Icc 1 (j + 1), (1 : ℚ) / i = ∑ i ∈ Finset.Icc 1 j, (1 : ℚ) / i + 1 / ((j : ℚ) + 1) := by
      rw [Finset.sum_Icc_succ_top (by omega)]; push_cast; ring
    have key : (((p - 1).choose (j + 1) : ℕ) : ℚ) - (-1 : ℚ) ^ (j + 1) * (1 - p * ∑ i ∈ Finset.Icc 1 (j + 1), (1 : ℚ) / i) =
        ((((p - 1).choose j : ℕ) : ℚ) - (-1 : ℚ) ^ j * (1 - p * ∑ i ∈ Finset.Icc 1 j, (1 : ℚ) / i)) *
          ((((p : ℤ) - ((j + 1 : ℕ) : ℤ) : ℤ) : ℚ) / ((j + 1 : ℕ) : ℚ)) +
        (p : ℚ) ^ 2 * ∑ i ∈ Finset.Icc 1 j, (((-1 : ℤ) ^ (j + 1) : ℤ) : ℚ) / ((i * (j + 1) : ℕ) : ℚ) := by
      rw [hC, hH]
      have hsum : (p : ℚ) ^ 2 * ∑ i ∈ Finset.Icc 1 j, (((-1 : ℤ) ^ (j + 1) : ℤ) : ℚ) / ((i * (j + 1) : ℕ) : ℚ) =
          (-1 : ℚ) ^ (j + 1) * (p : ℚ) ^ 2 / ((j : ℚ) + 1) * ∑ i ∈ Finset.Icc 1 j, (1 : ℚ) / i := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hi0 : (i : ℚ) ≠ 0 := by
          have := (Finset.mem_Icc.mp hi).1; exact_mod_cast (show i ≠ 0 by omega)
        push_cast; field_simp
      rw [hsum]
      push_cast
      field_simp
      ring
    rw [key]
    have hnd : ¬ p ∣ (j + 1) := gl_ndvd hp.out (by omega) (by omega)
    apply cg_add
    · have := cg_mul IH (gl_int (p := p) ((p : ℤ) - ((j + 1 : ℕ) : ℤ)) (j + 1) hnd)
      rwa [add_zero] at this
    · have := cg_mul (cg_ppow' (p := p) 2)
        (gl_sum (m := 0) (Finset.Icc 1 j) (fun i => (((-1 : ℤ) ^ (j + 1) : ℤ) : ℚ) / ((i * (j + 1) : ℕ) : ℚ))
          (fun i hi => gl_int _ _ (gl_ndvd_mul hp.out
            (gl_ndvd hp.out (Finset.mem_Icc.mp hi).1 (by have := (Finset.mem_Icc.mp hi).2; omega)) hnd)))
      simpa using this

/-- `K ≡ A1 - p A2 (mod p^2)`, `A1 = ∑ (-1)^(k-1)/k^2`, `A2 = ∑ (-1)^(k-1) H_{k-1}/k^2`. -/
theorem sn_K (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (∑ k ∈ Finset.Icc 1 (p - 1), (((p - 1).choose (k - 1) : ℕ) : ℚ) / (k : ℚ) ^ 2)
      - (∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ (k - 1) / (k : ℚ) ^ 2)
      + p * (∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ (k - 1) * (∑ i ∈ Finset.Icc 1 (k - 1), (1 : ℚ) / i) / (k : ℚ) ^ 2) = 0 ∨
    2 ≤ padicValRat p ((∑ k ∈ Finset.Icc 1 (p - 1), (((p - 1).choose (k - 1) : ℕ) : ℚ) / (k : ℚ) ^ 2)
      - (∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ (k - 1) / (k : ℚ) ^ 2)
      + p * (∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ (k - 1) * (∑ i ∈ Finset.Icc 1 (k - 1), (1 : ℚ) / i) / (k : ℚ) ^ 2)) := by
  have := Fact.mk hp
  have e : (∑ k ∈ Finset.Icc 1 (p - 1), (((p - 1).choose (k - 1) : ℕ) : ℚ) / (k : ℚ) ^ 2)
      - (∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ (k - 1) / (k : ℚ) ^ 2)
      + p * (∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ (k - 1) * (∑ i ∈ Finset.Icc 1 (k - 1), (1 : ℚ) / i) / (k : ℚ) ^ 2) =
      ∑ k ∈ Finset.Icc 1 (p - 1), ((((p - 1).choose (k - 1) : ℕ) : ℚ) -
        (-1 : ℚ) ^ (k - 1) * (1 - p * ∑ i ∈ Finset.Icc 1 (k - 1), (1 : ℚ) / i)) * ((1 : ℚ) / (k : ℚ) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [e]
  apply gl_sum
  intro k hk
  have hk' := Finset.mem_Icc.mp hk
  have hnd : ¬ p ∣ k ^ 2 := fun h => gl_ndvd hp hk'.1 (by omega) (hp.dvd_of_dvd_pow h)
  have h2 : (1 : ℚ) / (k : ℚ) ^ 2 = 0 ∨ 0 ≤ padicValRat p ((1 : ℚ) / (k : ℚ) ^ 2) := by
    have := gl_int (p := p) 1 (k ^ 2) hnd; push_cast at this; exact this
  have := cg_mul (sk_D p (k - 1) (by omega)) h2
  rwa [add_zero] at this



theorem sa_refl (n : ℕ) (f : ℕ → ℚ) :
    ∑ i ∈ Finset.Icc 1 n, f i = ∑ i ∈ Finset.Icc 1 n, f (n + 1 - i) := by
  apply Finset.sum_nbij' (fun i => n + 1 - i) (fun i => n + 1 - i)
  · intro r hr; simp only [Finset.mem_coe, Finset.mem_Icc] at hr ⊢; omega
  · intro r hr; simp only [Finset.mem_coe, Finset.mem_Icc] at hr ⊢; omega
  · intro r hr; simp only [Finset.mem_coe, Finset.mem_Icc] at hr; omega
  · intro r hr; simp only [Finset.mem_coe, Finset.mem_Icc] at hr; omega
  · intro r hr; simp only [Finset.mem_Icc] at hr; congr 1; omega

theorem sa_pow (i : ℕ) (hi : 1 ≤ i) :
    (-1 : ℚ) ^ (2 * i - 1) = -1 ∧ (-1 : ℚ) ^ (2 * i - 1 - 1) = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * j + 1 - 1 = 2 * j by omega]
  simp [pow_succ, pow_mul]

/-- `A1 ≡ -p B_{p-3}/2 (mod p^2)`. -/
theorem sn_A1 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ (k - 1) / (k : ℚ) ^ 2) + p * bernoulli (p - 3) / 2 = 0 ∨
    2 ≤ padicValRat p ((∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ (k - 1) / (k : ℚ) ^ 2) + p * bernoulli (p - 3) / 2) := by
  haveI := Fact.mk hp
  obtain ⟨n, hn⟩ : ∃ n, p = 2 * n + 1 := by
    rcases hp.eq_two_or_odd' with h | ⟨m, hm⟩
    · omega
    · exact ⟨m, hm⟩
  have hb := gl_b n (hn ▸ hp) (hn ▸ h5)
  have hc := gl_c n (hn ▸ hp) (hn ▸ h5) (hn ▸ gl_L1 p hp h5)
  subst hn
  rw [show 2 * n + 1 - 1 = 2 * n by omega]
  set p := 2 * n + 1 with hpd
  set A1 := ∑ k ∈ Finset.Icc 1 (2 * n), (-1 : ℚ) ^ (k - 1) / (k : ℚ) ^ 2 with hA1
  set H2 := ∑ r ∈ Finset.Icc 1 (2 * n), (1 : ℚ) / (r : ℚ) ^ 2 with hH2
  set T := ∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / ((n + i : ℕ) : ℚ) ^ 3 with hT
  set B := bernoulli (p - 3)
  -- A1 - H2 = -2 Σ 1/(2i)^2
  have eAH : A1 - H2 = ∑ i ∈ Finset.Icc 1 n, (-2 : ℚ) / ((2 * i : ℕ) : ℚ) ^ 2 := by
    rw [hA1, hH2, gl_split1 n, gl_split1 n, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi; rw [Finset.mem_Icc] at hi
    obtain ⟨q1, q2⟩ := sa_pow i hi.1
    rw [q1, q2]; ring
  have eH : H2 = ∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / (i : ℚ) ^ 2 + ∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / ((n + i : ℕ) : ℚ) ^ 2 := by
    rw [hH2, gl_split2 n, Finset.sum_add_distrib]
  have eE : ∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ 2 = (1 / 4) * ∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / (i : ℚ) ^ 2 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi
    rw [Finset.mem_Icc] at hi
    have hi0 : (i : ℚ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
    push_cast; field_simp; ring
  have eR := sa_refl n (fun i => (1 : ℚ) / (i : ℚ) ^ 2)
  have key : 4 * A1 - 3 * H2 + 2 * (p : ℚ) * T =
      ∑ i ∈ Finset.Icc 1 n, ((1 : ℚ) / ((n + i : ℕ) : ℚ) ^ 2 - 1 / ((n + 1 - i : ℕ) : ℚ) ^ 2
        + 2 * (p : ℚ) * (1 / ((n + i : ℕ) : ℚ) ^ 3)) := by
    have e1 : 4 * A1 - 3 * H2 + 2 * (p : ℚ) * T = 4 * (A1 - H2) + H2 + 2 * (p : ℚ) * T := by ring
    rw [e1, eAH, eH]
    have e2 : ∑ i ∈ Finset.Icc 1 n, (-2 : ℚ) / ((2 * i : ℕ) : ℚ) ^ 2 =
        -2 * ∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / ((2 * i : ℕ) : ℚ) ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [e2, eE, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hT]
    rw [eR]; ring
  have hs : ∀ i ∈ Finset.Icc 1 n,
      ((1 : ℚ) / ((n + i : ℕ) : ℚ) ^ 2 - 1 / ((n + 1 - i : ℕ) : ℚ) ^ 2
        + 2 * (p : ℚ) * (1 / ((n + i : ℕ) : ℚ) ^ 3)) =
      (p : ℚ) ^ 2 * ((((2 * p - 3 * (n + i) : ℤ)) : ℚ) / (((n + i) ^ 3 * (n + 1 - i) ^ 2 : ℕ) : ℚ)) := by
    intro i hi; rw [Finset.mem_Icc] at hi
    have h1 : ((n + 1 - i : ℕ) : ℚ) = (n : ℚ) + 1 - i := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hni : (n : ℚ) + i ≠ 0 := by exact_mod_cast (show n + i ≠ 0 by omega)
    have hj : (n : ℚ) + 1 - i ≠ 0 := by rw [← h1]; exact_mod_cast (show n + 1 - i ≠ 0 by omega)
    have hd : (((n + i) ^ 3 * (n + 1 - i) ^ 2 : ℕ) : ℚ) = ((n : ℚ) + i) ^ 3 * ((n : ℚ) + 1 - i) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, h1]; push_cast; ring
    rw [hd, h1, hpd]; push_cast
    field_simp; ring
  have hS : ∑ i ∈ Finset.Icc 1 n, ((1 : ℚ) / ((n + i : ℕ) : ℚ) ^ 2 - 1 / ((n + 1 - i : ℕ) : ℚ) ^ 2
        + 2 * (p : ℚ) * (1 / ((n + i : ℕ) : ℚ) ^ 3)) = 0 ∨
      ((2 : ℕ) : ℤ) ≤ padicValRat p (∑ i ∈ Finset.Icc 1 n, ((1 : ℚ) / ((n + i : ℕ) : ℚ) ^ 2 - 1 / ((n + 1 - i : ℕ) : ℚ) ^ 2
        + 2 * (p : ℚ) * (1 / ((n + i : ℕ) : ℚ) ^ 3))) := by
    rw [Finset.sum_congr rfl hs]
    apply gl_sum (p := p)
    intro i hi; rw [Finset.mem_Icc] at hi
    apply gl_pz
    refine gl_ndvd_mul hp ?_ ?_
    · exact fun h => gl_ndvd hp (r := n + i) (by omega) (by omega) (hp.dvd_of_dvd_pow h)
    · exact fun h => gl_ndvd hp (r := n + 1 - i) (by omega) (by omega) (hp.dvd_of_dvd_pow h)
  rw [← key] at hS
  have e : A1 + (p : ℚ) * B / 2 =
      ((4 * A1 - 3 * H2 + 2 * (p : ℚ) * T) + (3 * H2 - (p : ℚ) * T) - (p : ℚ) ^ 1 * (T - 2 * B))
        * (((1 : ℤ) : ℚ) / ((4 : ℕ) : ℚ)) := by
    push_cast; ring
  rw [e]
  have h4 : ¬ p ∣ 4 := by
    intro h; have := Nat.le_of_dvd (by norm_num) h; omega
  have t3 := cg_mul (cg_ppow' (p := p) 1) hc
  have := cg_mul (cg_sub (cg_add (cg_mono (n := 2) hS (by norm_num)) hb) (cg_mono (n := 2) t3 (by norm_num)))
    (gl_int (p := p) 1 4 h4)
  simpa using this



theorem sb_m1 {p : ℕ} [Fact p.Prime] (k : ℕ) :
    (-1 : ℚ) ^ k = 0 ∨ 0 ≤ padicValRat p ((-1 : ℚ) ^ k) := by
  right
  rcases neg_one_pow_eq_or ℚ k with h | h <;> rw [h] <;> simp [padicValRat.neg]

theorem sb_Hp (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (r : ℚ) = 0 ∨
    1 ≤ padicValRat p (∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (r : ℚ)) := by
  have := Fact.mk hp
  have e : ∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (r : ℚ) =
      (∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (r : ℚ) + ∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((p - r : ℕ) : ℚ)) / 2 := by
    rw [← gl_refl p (fun r => (1 : ℚ) / (r : ℚ))]; ring
  rw [e, ← Finset.sum_add_distrib]
  have hs : ∀ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (r : ℚ) + 1 / ((p - r : ℕ) : ℚ) =
      (p : ℚ) ^ 1 * (((1 : ℤ) : ℚ) / ((r * (p - r) : ℕ) : ℚ)) := by
    intro r hr; rw [Finset.mem_Icc] at hr
    have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    have hpr : ((p - r : ℕ) : ℚ) = (p : ℚ) - r := by rw [Nat.cast_sub (by omega)]
    have hpr0 : (p : ℚ) - r ≠ 0 := by rw [← hpr]; exact_mod_cast (show p - r ≠ 0 by omega)
    push_cast; rw [hpr]; field_simp; ring
  rw [Finset.sum_congr rfl hs, div_eq_mul_one_div]
  have hsum := gl_sum (p := p) (m := 1) (Finset.Icc 1 (p - 1)) _ (fun r hr => by
    rw [Finset.mem_Icc] at hr
    have := gl_pz (p := p) 1 1 (r * (p - r))
      (gl_ndvd_mul hp (gl_ndvd hp (r := r) (by omega) (by omega))
        (gl_ndvd hp (r := p - r) (by omega) (by omega)))
    exact this)
  have := cg_mul hsum (gl_half h5)
  simpa using this

theorem sb_Hint (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : k ≤ p - 1) :
    ∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / (i : ℚ) = 0 ∨
    0 ≤ padicValRat p (∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / (i : ℚ)) := by
  have := Fact.mk hp
  apply gl_sum
  intro i hi; rw [Finset.mem_Icc] at hi
  have := gl_int (p := p) 1 i (gl_ndvd hp (by omega) (by omega))
  simpa using this

theorem sb_Hrefl (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ p - 1) :
    (∑ i ∈ Finset.Icc 1 (p - k - 1), (1 : ℚ) / (i : ℚ)) - ∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / (i : ℚ) = 0 ∨
    1 ≤ padicValRat p ((∑ i ∈ Finset.Icc 1 (p - k - 1), (1 : ℚ) / (i : ℚ)) - ∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / (i : ℚ)) := by
  have := Fact.mk hp
  have e1 : ∑ i ∈ Finset.Icc 1 (p - k - 1), (1 : ℚ) / (i : ℚ) =
      ∑ j ∈ Finset.Icc (k + 1) (p - 1), (1 : ℚ) / ((p - j : ℕ) : ℚ) := by
    apply Finset.sum_nbij' (fun i => p - i) (fun j => p - j)
    · intro r hr; simp only [Finset.mem_coe, Finset.mem_Icc] at hr ⊢; omega
    · intro r hr; simp only [Finset.mem_coe, Finset.mem_Icc] at hr ⊢; omega
    · intro r hr; simp only [Finset.mem_coe, Finset.mem_Icc] at hr; omega
    · intro r hr; simp only [Finset.mem_coe, Finset.mem_Icc] at hr; omega
    · intro r hr; simp only [Finset.mem_Icc] at hr
      congr 2; omega
  have h1 : Finset.Icc 1 (p - 1) = Finset.Icc 1 k ∪ Finset.Icc (k + 1) (p - 1) := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hd : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) (p - 1)) := by
    rw [Finset.disjoint_left]; intro x hx hx'; simp only [Finset.mem_Icc] at hx hx'; omega
  have e2 : ∑ i ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (i : ℚ) =
      ∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / (i : ℚ) + ∑ i ∈ Finset.Icc (k + 1) (p - 1), (1 : ℚ) / (i : ℚ) := by
    rw [h1, Finset.sum_union hd]
  have e : (∑ i ∈ Finset.Icc 1 (p - k - 1), (1 : ℚ) / (i : ℚ)) - ∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / (i : ℚ) =
      (∑ j ∈ Finset.Icc (k + 1) (p - 1), ((1 : ℚ) / ((p - j : ℕ) : ℚ) + 1 / (j : ℚ)))
        - ∑ i ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (i : ℚ) := by
    rw [e1, e2, Finset.sum_add_distrib]; ring
  rw [e]
  apply cg_sub _ (sb_Hp p hp h5)
  have hs : ∀ j ∈ Finset.Icc (k + 1) (p - 1), (1 : ℚ) / ((p - j : ℕ) : ℚ) + 1 / (j : ℚ) =
      (p : ℚ) ^ 1 * (((1 : ℤ) : ℚ) / ((j * (p - j) : ℕ) : ℚ)) := by
    intro r hr; rw [Finset.mem_Icc] at hr
    have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    have hpr : ((p - r : ℕ) : ℚ) = (p : ℚ) - r := by rw [Nat.cast_sub (by omega)]
    have hpr0 : (p : ℚ) - r ≠ 0 := by rw [← hpr]; exact_mod_cast (show p - r ≠ 0 by omega)
    push_cast; rw [hpr]; field_simp; ring
  rw [Finset.sum_congr rfl hs]
  apply gl_sum
  intro r hr; rw [Finset.mem_Icc] at hr
  have := gl_pz (p := p) 1 1 (r * (p - r))
    (gl_ndvd_mul hp (gl_ndvd hp (r := r) (by omega) (by omega))
      (gl_ndvd hp (r := p - r) (by omega) (by omega)))
  simpa using this

theorem sb_term (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (n : ℕ) (hn : p = 2 * n + 1) (k : ℕ)
    (hk1 : 1 ≤ k) (hk : k ≤ p - 1) :
    (-1 : ℚ) ^ (p - k - 1) * (∑ i ∈ Finset.Icc 1 (p - k - 1), (1 : ℚ) / (i : ℚ)) / ((p - k : ℕ) : ℚ) ^ 2
      - (-1 : ℚ) ^ k * ((∑ i ∈ Finset.Icc 1 (k - 1), (1 : ℚ) / (i : ℚ)) + 1 / (k : ℚ)) / (k : ℚ) ^ 2 = 0 ∨
    1 ≤ padicValRat p ((-1 : ℚ) ^ (p - k - 1) * (∑ i ∈ Finset.Icc 1 (p - k - 1), (1 : ℚ) / (i : ℚ)) / ((p - k : ℕ) : ℚ) ^ 2
      - (-1 : ℚ) ^ k * ((∑ i ∈ Finset.Icc 1 (k - 1), (1 : ℚ) / (i : ℚ)) + 1 / (k : ℚ)) / (k : ℚ) ^ 2) := by
  have := Fact.mk hp
  have hs : (-1 : ℚ) ^ (p - k - 1) = (-1 : ℚ) ^ k := by
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [Even.neg_one_pow ⟨n - m, by omega⟩, Even.neg_one_pow ⟨m, hm⟩]
    · rw [Odd.neg_one_pow ⟨n - m - 1, by omega⟩, Odd.neg_one_pow ⟨m, hm⟩]
  have hH : (∑ i ∈ Finset.Icc 1 (k - 1), (1 : ℚ) / (i : ℚ)) + 1 / (k : ℚ) =
      ∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / (i : ℚ) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_Icc_succ_top (by omega)]; simp
  rw [hs, hH]
  have hYi := sb_Hint p hp k hk
  have hX := sb_Hrefl p hp h5 k hk1 hk
  set X := ∑ i ∈ Finset.Icc 1 (p - k - 1), (1 : ℚ) / (i : ℚ)
  set Y := ∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / (i : ℚ)
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hpr : ((p - k : ℕ) : ℚ) = (p : ℚ) - k := by rw [Nat.cast_sub (by omega)]
  have hpr0 : (p : ℚ) - k ≠ 0 := by rw [← hpr]; exact_mod_cast (show p - k ≠ 0 by omega)
  have e : (-1 : ℚ) ^ k * X / ((p - k : ℕ) : ℚ) ^ 2 - (-1 : ℚ) ^ k * Y / (k : ℚ) ^ 2 =
      (-1 : ℚ) ^ k * ((X - Y) * (((1 : ℤ) : ℚ) / (((p - k) ^ 2 : ℕ) : ℚ))
        + Y * ((p : ℚ) ^ 1 * ((((2 * k - p : ℤ)) : ℚ) / ((k ^ 2 * (p - k) ^ 2 : ℕ) : ℚ)))) := by
    push_cast; rw [hpr]; field_simp; ring
  rw [e]
  have hpk : ¬ p ∣ (p - k) := gl_ndvd hp (r := p - k) (by omega) (by omega)
  have hkk : ¬ p ∣ k := gl_ndvd hp (r := k) (by omega) (by omega)
  have a1 := cg_mul hX (gl_int (p := p) 1 ((p - k) ^ 2) (fun h => hpk (hp.dvd_of_dvd_pow h)))
  have a2 := cg_mul hYi (gl_pz (p := p) 1 (2 * k - p) (k ^ 2 * (p - k) ^ 2)
    (gl_ndvd_mul hp (fun h => hkk (hp.dvd_of_dvd_pow h)) (fun h => hpk (hp.dvd_of_dvd_pow h))))
  have a3 := cg_mul (sb_m1 (p := p) k) (cg_add (cg_mono (n := 1) a1 (by norm_num)) (cg_mono (n := 1) a2 (by norm_num)))
  exact cg_mono (n := 1) a3 (by norm_num)

theorem sb_step1 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (n : ℕ) (hn : p = 2 * n + 1) :
    2 * (∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ (k - 1) * (∑ i ∈ Finset.Icc 1 (k - 1), (1 : ℚ) / i) / (k : ℚ) ^ 2)
      - ∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ k / (k : ℚ) ^ 3 = 0 ∨
    1 ≤ padicValRat p (2 * (∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ (k - 1) * (∑ i ∈ Finset.Icc 1 (k - 1), (1 : ℚ) / i) / (k : ℚ) ^ 2)
      - ∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ k / (k : ℚ) ^ 3) := by
  have := Fact.mk hp
  set A := ∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ (k - 1) * (∑ i ∈ Finset.Icc 1 (k - 1), (1 : ℚ) / i) / (k : ℚ) ^ 2 with hA
  set S := ∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ k * ((∑ i ∈ Finset.Icc 1 (k - 1), (1 : ℚ) / (i : ℚ)) + 1 / (k : ℚ)) / (k : ℚ) ^ 2 with hS
  have eS : S = -A + ∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ k / (k : ℚ) ^ 3 := by
    rw [hS, hA, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk; rw [Finset.mem_Icc] at hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hk0 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp; ring
  have e : 2 * A - ∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ k / (k : ℚ) ^ 3 = A - S := by rw [eS]; ring
  rw [e]
  have eA : A = ∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ (p - k - 1) * (∑ i ∈ Finset.Icc 1 (p - k - 1), (1 : ℚ) / (i : ℚ)) / ((p - k : ℕ) : ℚ) ^ 2 := by
    rw [hA, gl_refl p (fun k => (-1 : ℚ) ^ (k - 1) * (∑ i ∈ Finset.Icc 1 (k - 1), (1 : ℚ) / i) / (k : ℚ) ^ 2)]
  rw [eA, hS, ← Finset.sum_sub_distrib]
  apply gl_sum
  intro k hk; rw [Finset.mem_Icc] at hk
  exact sb_term p hp h5 n hn k hk.1 hk.2

theorem sb_ndvd8 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : ¬ p ∣ 8 := by
  intro h
  have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 by simpa using h))
  omega

/-- `A2 ≡ -B_{p-3}/4 (mod p)`. -/
theorem sn_A2 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ (k - 1) * (∑ i ∈ Finset.Icc 1 (k - 1), (1 : ℚ) / i) / (k : ℚ) ^ 2)
      + bernoulli (p - 3) / 4 = 0 ∨
    1 ≤ padicValRat p ((∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ (k - 1) * (∑ i ∈ Finset.Icc 1 (k - 1), (1 : ℚ) / i) / (k : ℚ) ^ 2)
      + bernoulli (p - 3) / 4) := by
  have := Fact.mk hp
  obtain ⟨n, hn⟩ := hp.odd_of_ne_two (by omega)
  have h1 := sb_step1 p hp h5 n hn
  have h4 := gl_H3 p hp h5
  have hp' : (2 * n + 1).Prime := hn ▸ hp
  have hc := gl_c n hp' (by omega) (gl_L1 _ hp' (by omega))
  have h8 := sb_ndvd8 p hp h5
  subst hn
  have hpm : 2 * n + 1 - 1 = 2 * n := by omega
  rw [hpm] at h1 h4 ⊢
  set A := ∑ k ∈ Finset.Icc 1 (2 * n), (-1 : ℚ) ^ (k - 1) * (∑ i ∈ Finset.Icc 1 (k - 1), (1 : ℚ) / i) / (k : ℚ) ^ 2
  set C := ∑ k ∈ Finset.Icc 1 (2 * n), (-1 : ℚ) ^ k / (k : ℚ) ^ 3 with hC
  set H := ∑ r ∈ Finset.Icc 1 (2 * n), (1 : ℚ) / (r : ℚ) ^ 3 with hH
  set T := ∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / ((n + i : ℕ) : ℚ) ^ 3 with hT
  set B := bernoulli (2 * n + 1 - 3)
  set U := ∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / (i : ℚ) ^ 3 with hU
  have e2 : C + H = U / 4 := by
    rw [hC, hH, hU, gl_split1 n, gl_split1 n, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi; rw [Finset.mem_Icc] at hi
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    have h0 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h0' : ((2 * m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    simp only [pow_succ, pow_mul]
    push_cast
    field_simp
    ring
  have e3 : H = U + T := by
    rw [hH, hU, hT, gl_split2 n, Finset.sum_add_distrib]
  have key : A + B / 4 = (1 / 2 : ℚ) * (2 * A - C) - ((3 : ℤ) : ℚ) / ((8 : ℕ) : ℚ) * H
      - ((1 : ℤ) : ℚ) / ((8 : ℕ) : ℚ) * (T - 2 * B) := by
    push_cast
    linear_combination (1 / 2 : ℚ) * e2 - (1 / 8 : ℚ) * e3
  rw [key]
  have g1 := cg_mul (gl_half (p := 2 * n + 1) h5) h1
  have g2 := cg_mul (gl_int (p := 2 * n + 1) 3 8 h8) h4
  have g3 := cg_mul (gl_int (p := 2 * n + 1) 1 8 h8) hc
  exact cg_sub (cg_sub (cg_mono (n := 1) g1 (by norm_num)) (cg_mono (n := 1) g2 (by norm_num))) (cg_mono (n := 1) g3 (by norm_num))


theorem sn_main : OMA.R_oeis_a330718_R1_H1_R1_H1_R1.H2 := by
  intro p hp h5
  haveI := Fact.mk hp
  have hid := sn_id p hp
  have hK := sn_K p hp h5
  have h1 := sn_A1 p hp h5
  have h2 := sn_A2 p hp h5
  have hG := OMA.GlaisherA330718.gl_main p hp h5
  set G1 := ∑ r ∈ Finset.Icc 1 (p - 1), (2 : ℚ) ^ r / r
  set q := ((2 : ℚ) ^ (p - 1) - 1) / p
  set H := ∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / r
  set K := ∑ k ∈ Finset.Icc 1 (p - 1), (((p - 1).choose (k - 1) : ℕ) : ℚ) / (k : ℚ) ^ 2
  set A1 := ∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ (k - 1) / (k : ℚ) ^ 2
  set A2 := ∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ (k - 1) * (∑ i ∈ Finset.Icc 1 (k - 1), (1 : ℚ) / i) / (k : ℚ) ^ 2
  set B := bernoulli (p - 3)
  have e : G1 + 2 * q + 7 * (p : ℚ) ^ 2 * B / 12 =
      (H + (p : ℚ) ^ 2 * B / 3) + (p : ℚ) ^ 1 * (K - A1 + p * A2)
        + (p : ℚ) ^ 1 * (A1 + p * B / 2) - (p : ℚ) ^ 2 * (A2 + B / 4) := by
    have : G1 + 2 * q = H + p * K := by linarith [hid]
    rw [this]; ring
  rw [e]
  have t2 := cg_mul (cg_ppow' (p := p) 1) hK
  have t3 := cg_mul (cg_ppow' (p := p) 1) h1
  have t4 := cg_mul (cg_ppow' (p := p) 2) h2
  exact cg_sub (cg_add (cg_add hG (cg_mono (n := 3) t2 (by norm_num))) (cg_mono (n := 3) t3 (by norm_num)))
    (cg_mono (n := 3) t4 (by norm_num))

end OMA.SunA330718

theorem OMA.solution : OMA.R_oeis_a330718_R1_H1_R1_H1_R1.H2 := by
  exact OMA.SunA330718.sn_main
