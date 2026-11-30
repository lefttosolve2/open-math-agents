import A24

namespace Erdos1052.Fifth73.PrivateFactor

/-- Twenty successive squarings avoid constructing the unreduced power. -/
def squareIter (m a : ℕ) : ℕ → ℕ
  | 0 => a % m
  | k+1 => let x := squareIter m a k; x*x % m

theorem squareIter_correct (m a k : ℕ) : squareIter m a k = a^(2^k) % m := by
  induction k with
  | zero => simp [squareIter]
  | succ k ih => rw [squareIter,ih,pow_succ,pow_mul,sq,← Nat.mul_mod]

/-- A nonzero residue produces a prime divisor outside the forbidden product. -/
theorem fresh_prime {m bad k : ℕ} (hm : m ≠ 0) (hb : bad ≠ 0)
    (size : m < 2^(2^k)) (test : squareIter m bad k ≠ 0) :
    ∃ q ∈ m.primeFactors, ¬q ∣ bad := by
  by_contra! none
  apply test
  rw [squareIter_correct, ← Nat.dvd_iff_mod_eq_zero]
  apply (Nat.factorization_le_iff_dvd hm (pow_ne_zero _ hb)).mp
  intro q
  by_cases mem : q ∈ m.primeFactors
  · have prime := Nat.prime_of_mem_primeFactors mem
    have lower : 1 ≤ bad.factorization q := by
      have hq := Nat.mem_primeFactors.mpr ⟨prime,none q mem,hb⟩
      rw [← Nat.support_factorization,Finsupp.mem_support_iff] at hq
      omega
    have power : q^m.factorization q ≤ m :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.ordProj_dvd _ _)
    have upper : m.factorization q < 2^k := by
      by_contra! big
      exact (not_le_of_gt size) ((Nat.pow_le_pow_right (by decide : 0<2) big).trans
        ((Nat.pow_le_pow_left prime.two_le _).trans power))
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact upper.le.trans (Nat.le_mul_of_pos_right _ (by omega))
  · rw [← Nat.support_factorization,Finsupp.mem_support_iff,not_not] at mem
    simp [mem]

def wheel : ℕ := ((List.range 15625).map (fun i => 1+64*(i+1))).prod

def forbidden (i : Fin 5) : ℕ :=
  wheel * labels.prod * (((List.finRange 5).filter (· != i)).map (fun t => seed t^131072-1)).prod

def dyadicPart (i : Fin 5) (j : ℕ) : ℕ := (seed i^(2^j)+1)/2

theorem wheel_dvd {q : ℕ} (hq : 1 < q) (small : q ≤ 1000000) (res : q%64=1) : q ∣ wheel := by
  apply List.dvd_prod
  apply List.mem_map.mpr
  exact ⟨q/64-1,List.mem_range.mpr (by omega),by omega⟩

end Erdos1052.Fifth73.PrivateFactor
