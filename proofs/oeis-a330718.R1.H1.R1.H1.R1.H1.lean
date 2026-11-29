import OMAReductions.R_oeis_a330718_R1_H1_R1_H1_R1
import Mathlib

-- Step oeis-a330718.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a330718.R1.H1.R1.H1.R1 (Glaisher's congruence)

/-!
Glaisher's congruence (step `oeis-a330718.R1.H1.R1.H1.R1.H1`):
for a prime `p ≥ 5`, `H_{p-1} = ∑_{r<p} 1/r ≡ -p^2 B_{p-3}/3 (mod p^3)`
(J. W. L. Glaisher, Quart. J. Pure Appl. Math. 31 (1900)).

Proof, avoiding Kummer's congruence:
* `gl_a` (pairing `r ↔ p - r`): `2H + p H_2 ≡ 0 (mod p^3)`, using `∑ 1/r^3 ≡ 0 (mod p)` (`gl_H3`).
* `gl_b` (doubling `j ↦ 2j mod p`, `p = 2n+1`): `3 H_2 ≡ p ∑_{i=1}^{n} 1/(n+i)^3 (mod p^2)`.
* `gl_L1` (Faulhaber `sum_range_pow` + von Staudt–Clausen): `∑_{j<p} j^(p-3) ≡ p B_{p-3} (mod p^2)`.
* `gl_c` (Voronoi's congruence for `a = 2`, `m = p - 3`): `∑_{i=1}^{n} 1/(n+i)^3 ≡ 2 B_{p-3} (mod p)`.
* `gl_main`: `6(H + p^2 B/3) = 3(2H + pH_2) - p(3H_2 - pT) - p^2(T - 2B)`.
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

theorem OMA.solution : OMA.R_oeis_a330718_R1_H1_R1_H1_R1.H1 := by
  exact OMA.GlaisherA330718.gl_main
