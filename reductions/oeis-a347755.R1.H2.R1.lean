import OMAReductions.R_oeis_a347755_R1

-- Reduction oeis-a347755.R1.H2.R1 of step oeis-a347755.R1.H2
-- Credit: @Genbox

/- The even terms have odd successors, so only cofactors at least three
matter for them. The odd terms are treated collectively. Under failure
the product of all remaining candidate primes divides the product of
the successors in the odd tail. This allows one odd term to account for
several different primes and requires no pointwise growth estimate.

Both estimates were tested for all 40408 odd composites from 9 to 100000
in the prefix immediately before the first appearance of each composite.
The prime set is fixed for each c and both left sides are nondecreasing. -/

namespace OMA.R_oeis_a347755_R1_H2_R1

open OMA.S_oeis_a347755

/-- At most half the primes are hit with odd cofactor at least three. -/
def H1 : Prop := ∀ c n : ℕ, 9 ≤ c → ¬ c.Prime → Odd c → c ∉ terms n →
  let P := (Finset.range c).filter fun q => Nat.Prime q ∧ c < 2*q
  2 * (P.filter fun q => ∃ v ∈ terms n, Even v ∧ 3*q ≤ v+1 ∧ q ∣ v+1).card ≤ P.card

/-- Aggregate size bound for the odd tail. -/
def H2 : Prop := ∀ c n : ℕ, 9 ≤ c → ¬ c.Prime → Odd c → c ∉ terms n →
  let P := (Finset.range c).filter fun q => Nat.Prime q ∧ c < 2*q
  let O := (terms n).toFinset.filter fun v => c < v ∧ Odd v
  (∏ v ∈ O, (v+1)) < (c/2+1)^((P.card+1)/2)

lemma odd_cofactor {v q : ℕ} (he : Even v) (hl : 2*q ≤ v+1) (hd : q ∣ v+1) :
    3*q ≤ v+1 := by
  obtain ⟨k, hk⟩ := hd
  obtain ⟨a, ha⟩ := he
  have pos : 0 < q := Nat.pos_of_mul_pos_right (show 0 < q*k by omega)
  have hk3 : 3 ≤ k := by
    by_contra! h
    interval_cases k <;> simp only [mul_zero, mul_one, mul_two] at hk <;> omega
  rw [hk, mul_comm 3]
  exact Nat.mul_le_mul_left q hk3

theorem main : H1 → H2 → OMA.R_oeis_a347755_R1.H2 := by
  intro evenHits tail c n hc composite ho miss
  let P := (Finset.range c).filter fun q => Nat.Prime q ∧ c < 2*q
  let E := P.filter fun q => ∃ v ∈ terms n, Even v ∧ 3*q ≤ v+1 ∧ q ∣ v+1
  let O := (terms n).toFinset.filter fun v => c < v ∧ Odd v
  let M := ∏ v ∈ O, (v+1)
  have pos : 0 < M := Finset.prod_pos fun _ _ => Nat.succ_pos _
  have smallE : 2 * E.card ≤ P.card := evenHits c n hc composite ho miss
  have smallM : M < (c/2+1)^((P.card+1)/2) := tail c n hc composite ho miss
  have info {q : ℕ} (h : q ∈ P \ E) : q < c ∧ Nat.Prime q ∧ c < 2*q := by
    obtain ⟨lt, rest⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1
    exact ⟨Finset.mem_range.mp lt, rest⟩
  by_contra! bad
  have charge : ∀ q ∈ P \ E, ∃ v ∈ O, q ∣ v+1 := by
    intro q hq
    obtain ⟨lt, prime, big⟩ := info hq
    obtain ⟨v,hv,lo,dv⟩ := bad q prime big lt
    have odd : Odd v := by
      by_contra ev
      have hv2 := Nat.not_odd_iff_even.mp ev
      exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hq).1, v, hv, hv2, odd_cofactor hv2 lo dv, dv⟩)
    have ne : v ≠ c := fun eq => miss (eq ▸ hv)
    exact ⟨v, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv, by omega, odd⟩, dv⟩
  have included : P \ E ⊆ M.primeFactors := by
    intro q hq
    obtain ⟨v,hv,dv⟩ := charge q hq
    have d : v+1 ∣ M := Finset.dvd_prod_of_mem (fun a : ℕ => a+1) hv
    exact Nat.mem_primeFactors.mpr ⟨(info hq).2.1,dv.trans d,pos.ne'⟩
  have divides : (∏ q ∈ P \ E, q) ∣ M :=
    (Finset.prod_dvd_prod_of_subset _ _ _ included).trans (Nat.prod_primeFactors_dvd M)
  have sub : E ⊆ P := Finset.filter_subset _ _
  have count := Finset.card_sdiff_add_card_eq_card sub
  apply (not_le_of_gt smallM)
  calc
    (c/2+1)^((P.card+1)/2) ≤ (c/2+1)^(P \ E).card :=
      Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ ∏ q ∈ P \ E, q := by
      apply Finset.pow_card_le_prod
      intro q hq
      have := (info hq).2.2
      omega
    _ ≤ M := Nat.le_of_dvd pos divides

end OMA.R_oeis_a347755_R1_H2_R1