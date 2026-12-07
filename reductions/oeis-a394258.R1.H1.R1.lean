import OMAReductions.R_oeis_a394258_R1

-- Reduction oeis-a394258.R1.H1.R1 of step oeis-a394258.R1.H1
-- Credit: @xstreck1

namespace OMA.R_oeis_a394258_R1_H1_R1

/-!
In a prime gap of width w, choose the least t with primorial t ≥ w. A
prime-complete integer with any prime divisor ≥ t must be divisible by that
primorial. There is only one possible such multiple in the gap, computable
from the left endpoint. This leaves an enumeration of integers supported on
primes strictly below t and a single explicit candidate. The short gaps
(w ≤ 6) are discharged using Bertrand's postulate.

Source: https://oeis.org/A394258
-/
open OMA.S_oeis_a394258

theorem fiber_bounds {q m r : ℕ} (hm : m ∈ fiber q) (hr : r.Prime) (hqr : q < r) :
    q < m ∧ m ≤ r := by
  obtain ⟨hm2, _, hprev⟩ := hm
  let S : Set ℕ := {p | p.Prime ∧ p < m}
  have eq : sSup S = q := hprev
  have bounded : BddAbove S := ⟨m, fun p hp => hp.2.le⟩
  have nonempty : S.Nonempty := ⟨2, Nat.prime_two,hm2⟩
  have lower : q ≤ m - 1 := eq ▸ csSup_le nonempty (fun p hp => by
    have := hp.2
    omega)
  refine ⟨by omega, ?_⟩
  by_contra! h
  have hh : r ≤ sSup S := le_csSup bounded (show r ∈ S from ⟨hr,h⟩)
  omega

theorem incomparable {q x y : ℕ} (hq : q.Prime) (hx : x ∈ fiber q)
    (hy : y ∈ fiber q) (hxy : x < y) : ¬ x ∣ y := by
  obtain ⟨r, hr, hqr, hrq⟩ := Nat.exists_prime_lt_and_le_two_mul q hq.ne_zero
  have ⟨hqx, _⟩ := fiber_bounds hx hr hqr
  have ⟨_, hyr⟩ := fiber_bounds hy hr hqr
  rintro ⟨k, rfl⟩
  have : 1 < k := by
    by_contra! hk
    have := Nat.mul_le_mul_left x hk
    omega
  have := Nat.mul_le_mul_left x (show 2 ≤ k by omega)
  omega

theorem power_two_or_six {m : ℕ} (hm : PrimeComplete m) :
    (∃ k : ℕ, m = 2 ^ k) ∨ 6 ∣ m := by
  obtain ⟨hm1, hc⟩ := hm
  have h2 := hc m.minFac 2 (Nat.minFac_prime (by omega)) Nat.prime_two
    (Nat.minFac_prime (by omega : m ≠ 1)).two_le (Nat.minFac_dvd m)
  by_cases h3 : 3 ∣ m
  · exact Or.inr ((by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3)
  left
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro p hp hd
  have := hp.two_le
  by_contra hne
  exact h3 (hc p 3 hp Nat.prime_three (by omega) hd)

theorem powers_unique {q x y : ℕ} (hq : q.Prime) (hx : x ∈ fiber q)
    (hy : y ∈ fiber q) (hxp : ∃ k : ℕ, x = 2 ^ k) (hyp : ∃ k : ℕ, y = 2 ^ k) :
    x = y := by
  obtain ⟨i,rfl⟩ := hxp
  obtain ⟨j,rfl⟩ := hyp
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact False.elim (incomparable hq hx hy (Nat.pow_lt_pow_right (by decide) hij)
      (pow_dvd_pow _ hij.le))
  · rfl
  · exact False.elim (incomparable hq hy hx (Nat.pow_lt_pow_right (by decide) hji)
      (pow_dvd_pow _ hji.le))

theorem at_most_two_of_unique_six {q : ℕ} (hq : q.Prime)
    (hs : ∀ x ∈ fiber q, ∀ y ∈ fiber q, 6 ∣ x → 6 ∣ y → x = y) :
    (fiber q).ncard ≤ 2 := by
  obtain ⟨r, hr, hqr, _⟩ := Nat.exists_prime_lt_and_le_two_mul q hq.ne_zero
  have fin : (fiber q).Finite := (Set.finite_Iic r).subset fun x hx => (fiber_bounds hx hr hqr).2
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := (Set.two_lt_ncard_iff fin).mp h
  rcases power_two_or_six ha.2.1 with hpa|hsa <;>
    rcases power_two_or_six hb.2.1 with hpb|hsb <;>
    rcases power_two_or_six hc.2.1 with hpc|hsc <;>
    first
    | exact hab (powers_unique hq ha hb hpa hpb)
    | exact hac (powers_unique hq ha hc hpa hpc)
    | exact hbc (powers_unique hq hb hc hpb hpc)
    | exact hab (hs a ha b hb hsa hsb)
    | exact hac (hs a ha c hc hsa hsc)
    | exact hbc (hs b hb c hc hsb hsc)

theorem short_gap {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q < r)
    (hgap : r ≤ q + 6) : (fiber q).ncard ≤ 2 := by
  apply at_most_two_of_unique_six hq
  intro x hx y hy sx sy
  obtain ⟨lx, ux⟩ := fiber_bounds hx hr hqr
  obtain ⟨ly, uy⟩ := fiber_bounds hy hr hqr
  omega


/-- At most two prime-complete smooth numbers occupy a long prime gap. -/
def H1 : Prop := ∀ q r : ℕ, q.Prime → r.Prime → q + 6 < r →
  (∀ p : ℕ, q < p → p < r → ¬ p.Prime) →
  let t := Nat.find (show ∃ k : ℕ, r-q ≤ primorial k from ⟨r-q, le_primorial_self⟩)
  let smooth : Set ℕ := {m | q < m ∧ m ≤ r ∧ PrimeComplete m ∧
    ∀ p : ℕ, p.Prime → p ∣ m → p < t}
  smooth.ncard ≤ 2

/-- If the explicit multiple is prime-complete and inside the gap,
at most one smooth number can accompany it. -/
def H2 : Prop := ∀ q r : ℕ, q.Prime → r.Prime → q + 6 < r →
  (∀ p : ℕ, q < p → p < r → ¬ p.Prime) →
  let t := Nat.find (show ∃ k : ℕ, r-q ≤ primorial k from ⟨r-q, le_primorial_self⟩)
  let smooth : Set ℕ := {m | q < m ∧ m ≤ r ∧ PrimeComplete m ∧
    ∀ p : ℕ, p.Prime → p ∣ m → p < t}
  let candidate := (q / primorial t + 1) * primorial t
  candidate ≤ r → PrimeComplete candidate → smooth.ncard ≤ 1

theorem primorial_dvd_of_large_factor {m p t : ℕ} (hm : PrimeComplete m)
    (hp : p.Prime) (hd : p ∣ m) (ht : t ≤ p) : primorial t ∣ m := by
  rw [← Nat.prod_primeFactors_of_squarefree (squarefree_primorial t)]
  apply (Nat.prod_primeFactors_dvd_iff (by have := hm.1; omega)).mpr
  rw [primeFactors_primorial]
  intro a ha
  obtain ⟨hat, hap⟩ := Nat.mem_primesLE.mp ha
  exact Nat.mem_primeFactors.mpr ⟨hap, hm.2 p a hp hap (hat.trans ht) hd, by have := hm.1; omega⟩

private theorem eq_of_near_multiples {d q x y : ℕ} (hqx : q < x) (hqx' : x ≤ q+d)
    (hqy : q < y) (hqy' : y ≤ q+d) (hx : d ∣ x) (hy : d ∣ y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · have := Nat.le_of_dvd (by omega : 0 < y-x) (Nat.dvd_sub hy hx)
    omega
  · exact h
  · have := Nat.le_of_dvd (by omega : 0 < x-y) (Nat.dvd_sub hx hy)
    omega

theorem smooth_or_candidate {q r t m : ℕ} (hm : m ∈ fiber q) (hr : r.Prime)
    (hqr : q < r) (width : r-q ≤ primorial t) :
    (q < m ∧ m ≤ r ∧ PrimeComplete m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p < t) ∨
    m = (q / primorial t + 1) * primorial t := by
  obtain ⟨lo,hi⟩ := fiber_bounds hm hr hqr
  by_cases sm : ∀ p : ℕ, p.Prime → p ∣ m → p < t
  · exact Or.inl ⟨lo,hi,hm.2.1,sm⟩
  push_neg at sm
  obtain ⟨p,hp,hd,ht⟩ := sm
  have div := primorial_dvd_of_large_factor hm.2.1 hp hd ht
  let d := primorial t
  have pos : 0 < d := primorial_pos _
  have modlt := Nat.mod_lt q pos
  have dm := Nat.mod_add_div q d
  change r-q ≤ d at width
  right
  change m = (q/d+1)*d
  apply eq_of_near_multiples (q := q) lo (by omega) _ _ div (dvd_mul_left _ _)
  all_goals rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (q/d) d]; omega

theorem main : H1 → H2 → OMA.R_oeis_a394258_R1.H1 := by
  intro small mixed q hq
  let r := Nat.find (Nat.exists_infinite_primes (q + 1))
  obtain ⟨hqr,hr⟩ : q < r ∧ r.Prime := Nat.find_spec (Nat.exists_infinite_primes (q+1))
  by_cases short : r ≤ q + 6
  · exact short_gap hq hr hqr short
  have long : q+6 < r := by omega
  have gap (p : ℕ) (lo : q < p) (hi : p < r) (hp : p.Prime) : False :=
    (Nat.find_min (Nat.exists_infinite_primes (q+1)) hi) ⟨lo,hp⟩
  let ex : ∃ k : ℕ, r-q ≤ primorial k := ⟨r-q,le_primorial_self⟩
  let t := Nat.find ex
  let smooth : Set ℕ := {m | q < m ∧ m ≤ r ∧ PrimeComplete m ∧
    ∀ p : ℕ, p.Prime → p ∣ m → p < t}
  let c := (q / primorial t + 1) * primorial t
  have cover {m : ℕ} (hm : m ∈ fiber q) : m ∈ smooth ∨ m = c :=
    smooth_or_candidate hm hr hqr (Nat.find_spec ex)
  have fin : smooth.Finite := (Set.finite_Iic r).subset fun _ h => h.2.1
  by_cases hc : c ∈ fiber q
  · have one : smooth.ncard ≤ 1 := mixed q r hq hr long gap (fiber_bounds hc hr hqr).2 hc.2.1
    have sub : fiber q ⊆ insert c smooth :=
      fun x hx => (cover hx).elim (fun h => Or.inr h) (fun h => Or.inl h)
    exact (Set.ncard_le_ncard sub (fin.insert _)).trans
      ((Set.ncard_insert_le _ _).trans (by omega))
  · have sub : fiber q ⊆ smooth := by
      intro x hx
      rcases cover hx with hs | he
      · exact hs
      · exact (hc (he ▸ hx)).elim
    exact (Set.ncard_le_ncard sub fin).trans (small q r hq hr long gap)

end OMA.R_oeis_a394258_R1_H1_R1
