import OMAReductions.R_oeis_a339709_R1

-- Reduction oeis-a339709.R1.H2.R1 of step oeis-a339709.R1.H2
-- Credit: @bravehon8690

namespace OMA.R_oeis_a339709_R1_H2_R1

open OMA.S_oeis_a339709 ArithmeticFunction Finset
open scoped Classical

/-!
For m = N-p, sieve out the m having a divisor d > 1 with d^3 <= m.
The survivors m > 1 are primes or products q*r of two primes with
q <= r < q^2. Thus the survivor count R minus the ordered Goldbach
count G is an exact subcount of dec, with a nonnegative remainder.
The two outstanding estimates are sufficient, not asserted theorems.
-/

theorem trial_cut {m : ℕ} (hm : 1 < m) :
    m < m.minFac ^ 3 ↔ ∀ d : ℕ, 2 ≤ d → d ^ 3 ≤ m → ¬ d ∣ m := by
  constructor
  · intro h d hd ht hdv
    have hlo := Nat.minFac_le_of_dvd hd hdv
    exact (not_le.mpr h) ((Nat.pow_le_pow_left hlo 3).trans ht)
  · intro h
    exact lt_of_not_ge (fun he => h m.minFac (Nat.minFac_prime (by omega : m ≠ 1)).two_le
      he (Nat.minFac_dvd m))

theorem cut_composite {m : ℕ} (hm : 1 < m) (hc : m < m.minFac ^ 3)
    (hn : ¬ m.Prime) :
    ∃ r, r.Prime ∧ m.minFac ≤ r ∧ r < m.minFac ^ 2 ∧ m = m.minFac * r := by
  have hq := Nat.minFac_prime (by omega : m ≠ 1)
  obtain ⟨r,hr⟩ := Nat.minFac_dvd m
  have hr0 : r ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hr
    omega
  have hr1 : r ≠ 1 := by
    intro hz
    rw [hz,mul_one] at hr
    exact hn (hr.symm ▸ hq : Nat.Prime m)
  have hlt : r < m.minFac ^ 2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le m.minFac)
    calc
      m.minFac * r = m := hr.symm
      _ < m.minFac ^ 3 := hc
      _ = m.minFac * m.minFac ^ 2 := by ring
  have hd : r ∣ m := ⟨m.minFac,by rw [mul_comm r]; exact hr⟩
  have hle := Nat.minFac_le_of_dvd (by omega : 2 ≤ r) hd
  refine ⟨r,?_,hle,hlt,hr⟩
  by_contra hnp
  have hw : m.minFac ≤ r.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime hr1).two_le ((Nat.minFac_dvd r).trans hd)
  have hu := Nat.minFac_le_div (by omega : 0 < r) hnp
  exact (not_le.mpr hlt) (calc
    m.minFac ^ 2 = m.minFac * m.minFac := sq _
    _ ≤ r.minFac * (r / r.minFac) := Nat.mul_le_mul hw (hw.trans hu)
    _ = r := Nat.mul_div_cancel' (Nat.minFac_dvd r))

theorem survivor {m : ℕ} (hm : 1 < m) (hc : m < m.minFac ^ 3) :
    m.Prime ∨ cardFactors m = 2 := by
  by_cases h : m.Prime
  · exact Or.inl h
  obtain ⟨r,hr,_,_,he⟩ := cut_composite hm hc h
  have hq := Nat.minFac_prime (show m ≠ 1 by omega)
  right
  calc
    cardFactors m = cardFactors (m.minFac * r) := congrArg _ he
    _ = 2 := by rw [cardFactors_mul hq.ne_zero hr.ne_zero,cardFactors_apply_prime hq,
      cardFactors_apply_prime hr]

/-- Exact count with the discarded semiprime contribution retained. -/
theorem rough_identity (N : ℕ) :
    let A := (range N).filter fun p => p.Prime ∧ p ≠ 2
    let R := A.filter fun p => 1 < N-p ∧ N-p < (N-p).minFac ^ 3
    let G := A.filter fun p => (N-p).Prime
    let D := A.filter fun p => cardFactors (N-p) = 2
    R.card + (D \ R).card = G.card + dec N := by
  intro A R G D
  have hD : D.card = dec N := by
    simp [D,A,dec,filter_filter,and_assoc]
  have hG : G ⊆ R := by
    intro p hp
    obtain ⟨hp,hq⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hp,hq.one_lt,?_⟩
    rw [Nat.Prime.minFac_eq hq]
    have h2 : 1 < (N-p)^2 := one_lt_pow₀ hq.one_lt (by decide)
    rw [pow_succ]
    exact (lt_mul_of_one_lt_left hq.pos h2)
  have union : R ∪ D = G ∪ D := by
    apply Subset.antisymm
    · intro p hp
      rcases mem_union.mp hp with h|h
      · obtain ⟨ha,hm,hc⟩ := mem_filter.mp h
        rcases survivor hm hc with h|h
        · exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨ha,h⟩)
      exact mem_union_right _ h
    · exact union_subset_union hG (Subset.refl _)
  have dis : Disjoint G D := by
    rw [disjoint_left]
    intro p hg hd
    have h1 := cardFactors_apply_prime (mem_filter.mp hg).2
    have h2 := (mem_filter.mp hd).2
    omega
  have left : R ∪ (D \ R) = R ∪ D := by ext; simp
  have sep : Disjoint R (D \ R) := by
    exact disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 h)
  rw [← card_union_of_disjoint sep,left,union,card_union_of_disjoint dis,hD]

/-- Sieve lower bound. The cut only tests divisibility through the cube root. -/
def H1 : Prop :=
  ∀ k : ℕ, 5000 < k →
    121 ≤ (((range (2*k)).filter fun p => p.Prime ∧ p ≠ 2).filter fun p =>
      1 < 2*k-p ∧ ∀ d : ℕ, 2 ≤ d → d^3 ≤ 2*k-p → ¬ d ∣ 2*k-p).card

/-- Parity estimate. At most nine tenths of the survivors are Goldbach pairs. -/
def H2 : Prop :=
  ∀ k : ℕ, 5000 < k →
    let A := (range (2*k)).filter fun p => p.Prime ∧ p ≠ 2
    10 * (A.filter fun p => (2*k-p).Prime).card ≤
      9 * (A.filter fun p => 1 < 2*k-p ∧ 2*k-p < (2*k-p).minFac ^ 3).card

theorem main : H1 → H2 → OMA.R_oeis_a339709_R1.H2 := by
  intro sieve parity k hk
  let A := (range (2*k)).filter fun p => p.Prime ∧ p ≠ 2
  have he : (A.filter fun p => 1 < 2*k-p ∧ ∀ d : ℕ, 2 ≤ d → d^3 ≤ 2*k-p → ¬ d ∣ 2*k-p) =
      (A.filter fun p => 1 < 2*k-p ∧ 2*k-p < (2*k-p).minFac ^ 3) := by
    apply filter_congr
    intro p _
    exact and_congr_right (fun hm => (trial_cut hm).symm)
  have hlo := sieve k hk
  rw [show ((range (2*k)).filter fun p => p.Prime ∧ p ≠ 2) = A from rfl,he] at hlo
  have hup := parity k hk
  have hi := rough_identity (2*k)
  dsimp only at hup hi
  unfold A at hlo
  omega

end OMA.R_oeis_a339709_R1_H2_R1
