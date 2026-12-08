import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

/-!
# A quadratic obstruction for every positive solution of A327468 at a fixed base

Multiplying the defining congruence by the base gives a square modulo every
divisor of a solution. Jacobi reciprocity then excludes every divisor in the
class `−1 mod 4k(k−1)`, including composite divisors.
-/

namespace A327468

private lemma fixed_odd {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m)
    (h : m ∣ k^m+k-1) : Odd m := by
  by_contra! hn
  have h2 := (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hn)).trans h
  rcases Nat.even_or_odd k with he | ho
  · have he' := he.pow_of_ne_zero hm.ne'
    obtain ⟨i, hi⟩ := he
    obtain ⟨j, hj⟩ := he'
    omega
  · have ho' : Odd (k^m) := ho.pow
    obtain ⟨i, hi⟩ := ho
    obtain ⟨j, hj⟩ := ho'
    omega

/-- Every solution is coprime to both `k` and `k−1`. -/
theorem fixed_base_coprime {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m)
    (h : m ∣ k^m+k-1) : m.Coprime (k*(k-1)) := by
  have rewrite : k^m+k-1 = k^m+(k-1) := by omega
  rw [rewrite] at h
  have adjacent : k.Coprime (k-1) := by
    simpa only [show k-1+1 = k by omega] using (Nat.coprime_self_add_left (m:=k-1) (n:=1)).mpr (Nat.coprime_one_left _)
  apply Nat.coprime_mul_iff_right.mpr
  constructor
  · apply Nat.Coprime.of_dvd_left h
    rw [Nat.add_coprime_iff_right (dvd_pow_self k hm.ne')]
    exact adjacent.symm
  · apply Nat.Coprime.of_dvd_left h
    rw [Nat.add_coprime_iff_left (dvd_refl _)]
    exact adjacent.pow_left m

/-- The same explicit root works modulo every divisor of a solution. -/
theorem fixed_base_square_root {k m d : ℕ} (hk : 2 ≤ k) (hm : 0 < m)
    (h : m ∣ k^m+k-1) (hd : d ∣ m) :
    ((k : ZMod d)^((m+1)/2))^2 = -(k*(k-1:ℕ) : ℕ) := by
  have odd := fixed_odd hk hm h
  have hex : (m+1)/2*2 = m+1 := by obtain ⟨j,hj⟩ := odd; omega
  have dz := (ZMod.natCast_eq_zero_iff _ d).mpr (hd.trans h)
  rw [show k^m+k-1=k^m+(k-1) by omega, Nat.cast_add, Nat.cast_pow] at dz
  rw [← pow_mul, hex, pow_succ, Nat.cast_mul]
  linear_combination (k:ZMod d)*dz

/-- Every divisor has Jacobi symbol `+1` against the negative discriminant. -/
theorem fixed_divisor_jacobi {k m d : ℕ} (hk : 2 ≤ k) (hm : 0 < m)
    (h : m ∣ k^m+k-1) (hd : d ∣ m) : jacobiSym (-(k*(k-1) : ℕ) : ℤ) d = 1 := by
  have root := fixed_base_square_root hk hm h hd
  let r := k^((m+1)/2)
  have cast : ((r:ℤ)^2 : ZMod d) = ((-(k*(k-1) : ℕ) : ℤ) : ZMod d) := by
    push_cast
    simpa [r, Nat.cast_mul] using root
  have residue : (r:ℤ)^2 ≡ -(k*(k-1) : ℕ) [ZMOD (d:ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using cast)
  rw [← jacobiSym.mod_left' residue]
  apply jacobiSym.sq_one'
  rw [Int.gcd_natCast_natCast]
  have cop := (Nat.coprime_mul_iff_right.mp (fixed_base_coprime hk hm h)).1
  exact (cop.symm.coprime_dvd_right hd).pow_left _

private lemma negative_last (D : ℕ) (hD : 0 < D) :
    jacobiSym (-(D:ℤ)) (4*D-1) = -1 := by
  let t := 4*D-1
  have ho : Odd t := by apply Nat.odd_iff.mpr; dsimp [t]; omega
  have h4 := jacobiSym.at_four ho
  have eq : (-1:ℤ) ≡ 4*(-(D:ℤ)) [ZMOD (t:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-1,?_⟩
    dsimp [t]
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  have mul := jacobiSym.mod_left' eq
  rw [jacobiSym.mul_left, h4, one_mul, jacobiSym.at_neg_one ho] at mul
  have ht : t%4=3 := by dsimp [t]; omega
  simpa [ZMod.χ₄_nat_mod_four t, ht] using mul.symm

/-- No divisor, prime or composite, can be `−1` modulo `4 k (k−1)`. -/
theorem fixed_divisor_avoid_last {k m d : ℕ} (hk : 2 ≤ k) (hm : 0 < m)
    (h : m ∣ k^m+k-1) (hd : d ∣ m) :
    d % (4*(k*(k-1))) ≠ 4*(k*(k-1))-1 := by
  intro heq
  let D := k*(k-1)
  have hD : 0 < D := Nat.mul_pos (by omega) (by omega)
  have ho := (fixed_odd hk hm h).of_dvd_nat hd
  have per := jacobiSym.mod_right (-(D:ℤ)) ho
  simp only [Int.natAbs_neg, Int.natAbs_natCast] at per
  change d % (4*D) = 4*D-1 at heq
  rw [heq, negative_last D hD] at per
  have pos := fixed_divisor_jacobi hk hm h hd
  change jacobiSym (-(D:ℤ)) d = 1 at pos
  omega

/-- For each fixed base, unboundedly many primes divide no positive solution. -/
theorem arbitrarily_large_forbidden_primes (k B : ℕ) (hk : 2 ≤ k) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ∀ m : ℕ, 0 < m → m ∣ k^m+k-1 → ¬p ∣ m := by
  let Q := 4*(k*(k-1))
  have hQ : 1 < Q := by dsimp [Q]; have := Nat.mul_pos (show 0<k by omega) (show 0<k-1 by omega); omega
  have cop : (Q-1).Coprime Q := by
    simpa [show Q-1+1 = Q by omega] using (Nat.coprime_self_add_right (m:=Q-1) (n:=1)).mpr (Nat.coprime_one_right _)
  obtain ⟨p,hpB,hp,hpQ⟩ := Nat.forall_exists_prime_gt_and_modEq B (by omega : Q ≠ 0) cop
  refine ⟨p,hpB,hp,fun m hm h hd => fixed_divisor_avoid_last hk hm h hd ?_⟩
  change p % Q = Q-1
  exact Eq.trans hpQ (Nat.mod_eq_of_lt (by omega))

/-- For every length, whole blocks of that length avoid the solutions periodically. -/
theorem fixed_base_periodic_gaps (k L : ℕ) (hk : 2 ≤ k) :
    ∃ s P : ℕ, 0 < P ∧ ∀ n, n ≡ s [MOD P] → ∀ i < L, 0 < n+i →
      ¬ n+i ∣ k^(n+i)+k-1 := by
  induction L with
  | zero => exact ⟨0, 1, by decide, fun _ _ _ hi => by omega⟩
  | succ L ih =>
    obtain ⟨s,P,hP,prev⟩ := ih
    obtain ⟨p,hpB,hp,avoid⟩ := arbitrarily_large_forbidden_primes k (P+L) hk
    have cop : P.Coprime p := (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hP (by omega))).symm
    let r := Nat.chineseRemainder cop s (p-L)
    refine ⟨r, P*p, Nat.mul_pos hP hp.pos, ?_⟩
    intro n hn i hi hpos
    by_cases he : i=L
    · subst i
      have eqp := (hn.of_dvd (dvd_mul_left p P)).trans r.property.2
      have hi := eqp.add_right L
      rw [Nat.sub_add_cancel (by omega : L ≤ p)] at hi
      have hpdiv := Nat.modEq_zero_iff_dvd.mp (hi.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)))
      exact fun h => avoid _ hpos h hpdiv
    · exact prev n ((hn.of_dvd (dvd_mul_right P p)).trans r.property.1) i (by omega) hpos

end A327468
