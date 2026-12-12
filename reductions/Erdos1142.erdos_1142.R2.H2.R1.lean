import OMAReductions.R_Erdos1142_erdos_1142_R2

/-!
Write n = 2^m + q with the top difference q prime. For the lower shifts
we first sieve only by primes p with p² < 2^m. For m ≥ 5 the sieve forces 15 ∣ n.
This rules out square differences, and any remaining composite must be a
product of two distinct primes in a short interval.

H2 asks for unbounded survival at this smaller cutoff. H3 is a covering
problem restricted to translates of such prime products. For example,
495 = 256 + 239 survives the first sieve but 495 - 2 = 17 * 29, so a
covering theorem must allow exceptions at small scales.
-/

namespace OMA.R_Erdos1142_erdos_1142_R2_H2_R1

/-- Factorization of a composite surviving the smaller sieve. -/
def H1 : Prop := ∀ X d k : ℕ, 1 < d → d < 2 * X → 15 ∣ d + 2^k →
    (∀ p : ℕ, p.Prime → p ∣ d → X ≤ p^2) → ¬ d.Prime →
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ X ≤ a^2 ∧ a < b ∧ b < 2*a ∧ d = a*b

/-- The residue of −2^k modulo 15 is never a square. -/
theorem nonsquare (a k : ℕ) : ¬ 15 ∣ a*a + 2^k := by
  have per : 2^k ≡ 2^(k%4) [MOD 15] := by
    calc
      2^k = 2^(k%4) * (2^4)^(k/4) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ 2^(k%4) [MOD 15] := by
        simpa only [one_pow, mul_one] using
          ((show 2^4 ≡ 1 [MOD 15] by decide).pow (k/4)).mul_left (2^(k%4))
  have tab : ∀ x : Fin 15, ∀ i : Fin 4, ¬ 15 ∣ x.val*x.val + 2^i.val := by decide
  intro h
  have r := Nat.mod_modEq a 15
  exact tab ⟨a%15, Nat.mod_lt _ (by decide)⟩ ⟨k%4, Nat.mod_lt _ (by decide)⟩
    (Nat.modEq_zero_iff_dvd.mp (((r.mul r).add per.symm).trans (Nat.modEq_zero_iff_dvd.mpr h)))

theorem factorization : H1 := by
  intro X d k hd upper mult rough comp
  let a := d.minFac
  let b := d / a
  have pa : a.Prime := Nat.minFac_prime hd.ne'
  have ha := pa.two_le
  have ax : X ≤ a^2 := rough a pa (Nat.minFac_dvd d)
  have ab : a ≤ b := Nat.minFac_le_div (by omega) comp
  have eq : d = a*b := (Nat.mul_div_cancel' (Nat.minFac_dvd d)).symm
  have close : b < 2*a := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le a)
    calc
      a*b = d := eq.symm
      _ < 2*X := upper
      _ ≤ 2*a^2 := Nat.mul_le_mul_left 2 ax
      _ = a*(2*a) := by ring
  have pb : b.Prime := by
    by_contra bad
    have fac : b.minFac ∣ d := (Nat.minFac_dvd b).trans (by rw [eq]; exact dvd_mul_left b a)
    have le : a ≤ b.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : b ≠ 1)).two_le fac
    have sq := Nat.minFac_sq_le_self (by omega : 0 < b) bad
    have low := Nat.mul_le_mul (ha.trans le) le
    rw [pow_two] at sq
    omega
  have ne : a ≠ b := by
    intro e
    rw [eq, ← e] at mult
    exact nonsquare a k mult
  exact ⟨a, b, pa, pb, ax, lt_of_le_of_ne ab ne, close, eq⟩

/-- The prime top difference and all the small-prime avoidance conditions
can be attained simultaneously in arbitrarily large dyadic blocks. -/
def H2 : Prop := ∀ L : ℕ, ∃ m ≥ L, ∃ q < 2^m, Nat.Prime q ∧
    ∀ j p : ℕ, 0 < j → j < m → p.Prime → p^2 < 2^m → ¬ (2^m + q ≡ 2^j [MOD p])

/-- For large blocks, every translate of a balanced prime product with
prime top difference and the forced residue modulo 15 is covered by a
small prime at some other lower shift. -/
def H3 : Prop := ∃ M : ℕ, ∀ m ≥ M, ∀ k a b : ℕ, 0 < k → k < m →
    a.Prime → b.Prime → 2^m ≤ a^2 → a < b → b < 2*a →
    15 ∣ a*b + 2^k → a*b + 2^k < 2^(m+1) → (a*b + 2^k - 2^m).Prime →
    ∃ j p : ℕ, 0 < j ∧ j < m ∧ j ≠ k ∧ p.Prime ∧ p^2 < 2^m ∧
      a*b + 2^k ≡ 2^j [MOD p]

/-- Every infinite family of solutions satisfies the smaller sieve condition.
Taking the logarithm of n − 1 keeps the top power strictly below n. -/
theorem survival_necessary (inf : Infinite {n : ℕ | Erdos1142.Erdos1142Prop n}) : H2 := by
  intro L
  obtain ⟨n, hn, large⟩ := Set.infinite_iff_exists_gt.mp (Set.infinite_coe_iff.mp inf)
    (2^(L+2))
  let m := Nat.log 2 (n-1)
  have hm : L+2 ≤ m := Nat.le_log_of_pow_le (by decide) (by omega)
  have pos : 0 < (2:ℕ)^(L+2) := by positivity
  have lower : (2:ℕ)^m ≤ n-1 := Nat.pow_log_le_self 2 (by omega)
  have upper : n-1 < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at upper
  let q := n-2^m
  have eq : 2^m + q = n := Nat.add_sub_of_le (by omega)
  have pq : q.Prime := hn.2 m (by omega) (by omega)
  have qm : q < 2^m := by
    by_contra! h
    have div : 2 ∣ q := by rw [show q = 2^m by omega]; exact dvd_pow_self _ (by omega)
    have two := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pq).mp div
    have big : (2:ℕ)^2 ≤ 2^m := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨m, by omega, q, qm, pq, ?_⟩
  intro j p hj jm pp ps hit
  rw [eq] at hit
  have half : (2:ℕ)^(j+1) ≤ 2^m := Nat.pow_le_pow_right (by decide) jm
  rw [pow_succ] at half
  have hp := Nat.mul_le_mul_right p pp.two_le
  rw [pow_two] at ps
  have lt : 2^j < n := by omega
  have dvd := (Nat.modEq_iff_dvd' lt.le).mp hit.symm
  have same := (Nat.prime_dvd_prime_iff_eq pp (hn.2 j hj lt)).mp dvd
  omega

/-- At scale 8 the two sieve stages genuinely differ. -/
theorem survives_495 : Nat.Prime 239 ∧ ¬ Nat.Prime (495 - 2^1) ∧
    ∀ j p : ℕ, 0 < j → j < 8 → p.Prime → p^2 < 2^8 → ¬ (495 ≡ 2^j [MOD p]) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have checked : ∀ j : Fin 8, ∀ p : Fin 16, 0 < j.val → p.val.Prime →
      ¬ (495 ≡ 2^j.val [MOD p.val]) := by decide
  intro j p hj jm hp ps
  have small : p < 16 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  exact checked ⟨j, jm⟩ ⟨p, small⟩ hj hp

theorem forced_fifteen (n m : ℕ) (hm : 5 ≤ m)
    (avoid : ∀ j p : ℕ, 0 < j → j < m → p.Prime → p^2 < 2^m → ¬ (n ≡ 2^j [MOD p])) :
    15 ∣ n := by
  have size : (2:ℕ)^5 ≤ 2^m := Nat.pow_le_pow_right (by decide) hm
  have forced (p : ℕ) (hp : p.Prime) (small : p ≤ 5)
      (table : ∀ r : Fin p, r.val ≠ 0 → ∃ i : Fin 4, r.val = 2^(i.val+1)%p) :
      p ∣ n := by
    by_contra h
    obtain ⟨i, hi⟩ := table ⟨n%p, Nat.mod_lt _ hp.pos⟩ (fun e => h (Nat.dvd_of_mod_eq_zero e))
    have ps := Nat.pow_le_pow_left small 2
    exact avoid (i.val+1) p (by omega) (by omega) hp (by omega) hi
  exact (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd
    (forced 3 (by decide) (by decide) (by decide))
    (forced 5 (by decide) (by decide) (by decide))

theorem infinite_of_cover : H1 → H2 → H3 → Infinite {n : ℕ | Erdos1142.Erdos1142Prop n} := by
  intro factor survive cover
  obtain ⟨M, cover⟩ := cover
  apply Set.infinite_coe_iff.mpr
  apply Set.infinite_of_forall_exists_gt
  intro L
  obtain ⟨m, hm, q, qm, pq, avoid⟩ := survive (M+L+5)
  have mult := forced_fifteen (2^m+q) m (by omega) avoid
  have high : m < 2^m := Nat.lt_two_pow_self
  have upper : 2^m+q < 2^(m+1) := by rw [pow_succ]; omega
  refine ⟨2^m+q, ⟨by omega, ?_⟩, by omega⟩
  intro k hk ht
  have km : k ≤ m := by
    by_contra! h
    exact (Nat.not_le.mpr (ht.trans upper)) (Nat.pow_le_pow_right (by decide) h)
  rcases km.eq_or_lt with rfl | h
  · simpa using pq
  have less : (2:ℕ)^k < 2^m := Nat.pow_lt_pow_right (by decide) h
  have two := pq.two_le
  have rough (p : ℕ) (hp : p.Prime) (dvd : p ∣ 2^m+q-2^k) : 2^m ≤ p^2 :=
    le_of_not_gt fun e => avoid k p hk h hp e ((Nat.modEq_iff_dvd' ht.le).mpr dvd).symm
  by_contra bad
  obtain ⟨a,b,pa,pb,ax,ab,close,eq⟩ := factor (2^m) (2^m+q-2^k) k
    (by omega) ((Nat.sub_le _ _).trans_lt (by omega))
    (by rwa [Nat.sub_add_cancel ht.le]) rough bad
  have rep : a*b + 2^k = 2^m+q := by rw [← eq, Nat.sub_add_cancel ht.le]
  obtain ⟨j,p,hj,jm,_,hp,ps,hit⟩ := cover m (by omega) k a b hk h pa pb ax ab close
    (by rwa [rep]) (by rwa [rep]) (by simpa [rep] using pq)
  rw [rep] at hit
  exact avoid j p hj jm hp ps hit

theorem main : H1 → H2 → H3 → OMA.R_Erdos1142_erdos_1142_R2.H2 := by
  intro factor survive cover
  exact OMA.R_Erdos1142_erdos_1142_R2.boundedness_necessary
    (infinite_of_cover factor survive cover)

end OMA.R_Erdos1142_erdos_1142_R2_H2_R1
