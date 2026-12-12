import OMAReductions.R_oeis_a247838_R1_H2_R2

/-!
An even local exponent is governed by Ljunggren's square-repunit theorem.
Nagell's theorem handles the cubic lengths. Small primes face an independent
finite congruence test, with no bound on the input or its exponents.
-/
-- Credit: @magnusbjorklof
open ArithmeticFunction Finset
namespace OMA.R_oeis_a247838_R1_H2_R2_H1_R1

private theorem product_eq {k : ℕ} (hk : 0 < k) :
    sigma 1 k = ∏ r ∈ k.primeFactors, ∑ i ∈ range (k.factorization r+1), r^i := by
  simpa only [mul_one] using sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (k := 1) hk.ne'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/493316ba28312baa16eecbb141fc121011c74a8c/reductions/oeis-a247838.R1.H2.R2.lean#L154-L169 (via LTS Wiki)
private theorem atomic {k q e r : ℕ} (hk : 0 < k) (hq : q.Prime)
    (hs : sigma 1 k = q^e) (hr : r ∈ k.primeFactors) :
    ∃ b, 0 < b ∧ (∑ j ∈ range (k.factorization r+1), r^j) = q^b := by
  have dv : (∑ j ∈ range (k.factorization r+1), r^j) ∣ q^e := by
    rw [← hs,product_eq hk]
    exact dvd_prod_of_mem _ hr
  obtain ⟨b,_,h⟩ := (Nat.dvd_prime_pow hq).mp dv
  have he := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization k ▸ hr))
  have hrp := (Nat.prime_of_mem_primeFactors hr).two_le
  have hlarge := single_le_sum (f := fun j => r^j) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (show 1 < k.factorization r+1 by omega))
  rw [pow_one] at hlarge
  refine ⟨b,?_,h⟩
  by_contra! hz
  simp [Nat.eq_zero_of_le_zero hz] at h
  omega

private theorem odd_factor {k r : ℕ} (ho : Odd k) (hr : r ∈ k.primeFactors) : Odd r :=
  (Nat.prime_of_mem_primeFactors hr).eq_two_or_odd'.resolve_left fun h =>
    ho.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hr)

private theorem fifth (r : ℕ) : (∑ j ∈ range 5, r^j) = r^4+r^3+r^2+r+1 := by
  simp [sum_range_succ]; ring

private theorem third (r : ℕ) : (∑ j ∈ range 3, r^j) = r^2+r+1 := by
  simp [sum_range_succ]; ring

private theorem fifth_square {r y : ℕ} (hr : Odd r) (h : r^4+r^3+r^2+r+1=y^2)
    (hr3 : 3 ≤ r) : r = 3 := by
  obtain ⟨u,rfl⟩ := hr
  by_contra! ne
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ u by omega)
  let r := 2*(2+z)+1
  let low := r^2+(2+z)
  change r^4+r^3+r^2+r+1 = y^2 at h
  have between1 : low^2 < r^4+r^3+r^2+r+1 := by dsimp [low,r]; ring_nf; omega
  have between2 : r^4+r^3+r^2+r+1 < (low+1)^2 := by dsimp [low,r]; ring_nf; omega
  by_cases le : y ≤ low
  · have := Nat.pow_le_pow_left le 2; omega
  · have := Nat.pow_le_pow_left (show low+1 ≤ y by omega) 2; omega

private theorem odd_power_mod {q b : ℕ} (hq : 1 < q) (hb : Odd b) :
    q^b ≡ q [MOD q^2-1] := by
  obtain ⟨u,rfl⟩ := hb
  have h : q^2 ≡ 1 [MOD q^2-1] :=
    (Nat.modEq_iff_dvd' (show 1 ≤ q^2 from Nat.one_le_pow _ _ hq.le)).mpr (dvd_refl _) |>.symm
  calc
    q^(2*u+1) = (q^2)^u*q := by rw [pow_succ q (2*u),pow_mul]
    _ ≡ 1^u*q [MOD q^2-1] := (h.pow u).mul_right q
    _ = q := by simp

private theorem eleven_local {r b : ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    (eq : (∑ j ∈ range 5, r^j) = 11^b) : r = 3 := by
  rw [fifth] at eq
  rcases Nat.even_or_odd b with ⟨u,hu⟩ | odd
  · refine fifth_square (y := 11^u) hr ?_ hr3
    rw [eq,hu,pow_add,pow_two]
  · have cong := odd_power_mod (q := 11) (by decide) odd
    have mod4 : 11^b ≡ 11 [MOD 4] := cong.of_dvd (by decide)
    obtain ⟨t,rt⟩ := hr
    have phi : r^4+r^3+r^2+r+1 ≡ 1 [MOD 4] := by
      rw [rt]
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      exact (by decide : ∀ a : ZMod 4, (2*a+1)^4+(2*a+1)^3+(2*a+1)^2+(2*a+1)+1=1) _
    rw [eq] at phi
    exact (by decide : ¬ (1 ≡ 11 [MOD 4])) (phi.symm.trans mod4) |>.elim

theorem eleven {k e : ℕ} (hk : 0 < k) (ho : Odd k) (he : 2 ≤ e)
    (hs : sigma 1 k = 11^e)
    (lens : ∀ r ∈ k.primeFactors, let d := k.factorization r+1
      d.Prime ∧ Odd d ∧ d ∣ 10) : ¬ (sigma 1 (11^e)).Prime := by
  have k2 : 2 ≤ k := by
    by_contra! h
    have eq : k = 1 := by omega
    have := one_lt_pow₀ (by decide : 1 < 11) (by omega : e ≠ 0)
    simp [eq] at hs
    omega
  have every (r : ℕ) (hr : r ∈ k.primeFactors) : r = 3 ∧ k.factorization r+1 = 5 := by
    obtain ⟨hp,odd,dv⟩ := lens r hr
    let d := k.factorization r+1
    change d.Prime at hp
    change Odd d at odd
    change d ∣ 10 at dv
    have eqd : d = 5 := by
      have le := Nat.le_of_dvd (by decide : 0 < 10) dv
      interval_cases d <;> norm_num at *
    obtain ⟨b,_,eq⟩ := atomic hk (by decide : Nat.Prime 11) hs hr
    change (∑ j ∈ range d, r^j) = 11^b at eq
    rw [eqd] at eq
    have oddr := odd_factor ho hr
    have := (Nat.prime_of_mem_primeFactors hr).two_le
    exact ⟨eleven_local oddr (by obtain ⟨t,rt⟩ := oddr; omega) eq,eqd⟩
  obtain ⟨r,hr⟩ := Nat.nonempty_primeFactors.mpr k2
  have three : 3 ∈ k.primeFactors := (every r hr).1 ▸ hr
  have setEq : k.primeFactors = {3} := by
    ext x; exact ⟨fun h => mem_singleton.mpr (every x h).1,fun h => mem_singleton.mp h ▸ three⟩
  have eq := (product_eq hk).symm.trans hs
  rw [setEq,prod_singleton,(every 3 three).2] at eq
  have exp : e = 2 := Nat.pow_right_injective (by decide : 2 ≤ 11)
    (eq.symm.trans (by decide))
  rw [exp,sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]
  decide


/-- Restricted form of Ljunggren's theorem on square repunits. -/
def H1 : Prop := ∀ r d q b : ℕ, r.Prime → Odd r → d.Prime → Odd d → q.Prime →
    0 < b → Even b → (∑ j ∈ range d, r^j) = q^b → q = 11

/-- Nagell's theorem on x²+x+1, restricted to odd prime x. -/
def H2 : Prop := ∀ r q b : ℕ, r.Prime → Odd r → q.Prime → 2 ≤ b → r^2+r+1 ≠ q^b

/-- Effective modular exclusion at every prime q ≤ 100 for noncubic lengths. -/
def H3 : Prop := ∀ q d r b : ℕ, q.Prime → q ≤ 100 → d.Prime → 5 ≤ d → d ∣ q-1 →
    Odd r → Odd b → (∑ j ∈ range d, r^j) = q^b →
    (q=43 ∧ d=7) ∨ (q=61 ∧ d=5)

/-- The residual must have multiple bases, a noncubic length and odd local exponents. -/
def H4 : Prop := ∀ k q e : ℕ, 0 < k → Odd k → q.Prime → Odd q → 2 ≤ e → sigma 1 k = q^e →
    (e+1).Prime → Nat.Coprime (e+1) (q-1) → ¬ q ∣ k → q ≠ 11 → 2 ≤ k.primeFactors.card →
    (∃ r ∈ k.primeFactors, 5 ≤ k.factorization r+1) →
    ∀ b : ℕ → ℕ, (∑ r ∈ k.primeFactors, b r) = e →
    (∀ r ∈ k.primeFactors, let d := k.factorization r+1
      d.Prime ∧ Odd d ∧ d = orderOf (r : ZMod q) ∧ d ∣ q-1 ∧ Odd (b r) ∧
      (∑ j ∈ range d, r^j) = q^(b r) ∧ (∑ j ∈ range d, r^j) ≡ q [MOD q^2-1] ∧
      (d=3 → b r=1) ∧ (q≤100 → 5≤d → (q=43 ∧ d=7) ∨ (q=61 ∧ d=5))) →
    ¬ (sigma 1 (q^e)).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a247838_R1_H2_R2.H1 := by
  intro square cubic small residual k q e hk ho hq hqo he hs ep cop orders _ skip
  classical
  by_cases q11 : q = 11
  · subst q
    apply eleven hk ho he hs
    intro r hr
    obtain ⟨p,_,dv,o⟩ := orders r hr
    exact ⟨p,o (by rintro rfl; exact ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hr)),dv⟩
  let b (r : ℕ) := if h : r ∈ k.primeFactors then (atomic hk hq hs h).choose else 0
  have B (r : ℕ) (hr : r ∈ k.primeFactors) :
      0 < b r ∧ (∑ j ∈ range (k.factorization r+1), r^j) = q^(b r) := by
    simpa only [b,dif_pos hr] using (atomic hk hq hs hr).choose_spec
  have data' (r : ℕ) (hr : r ∈ k.primeFactors) :
      let d := k.factorization r+1
      d.Prime ∧ Odd d ∧ d = orderOf (r : ZMod q) ∧ d ∣ q-1 ∧ Odd (b r) ∧
      (∑ j ∈ range d, r^j) = q^(b r) ∧ (∑ j ∈ range d, r^j) ≡ q [MOD q^2-1] ∧
      (d=3 → b r=1) ∧ (q≤100 → 5≤d → (q=43 ∧ d=7) ∨ (q=61 ∧ d=5)) := by
    obtain ⟨p,ord,dv,o⟩ := orders r hr
    have ro := odd_factor ho hr
    have rp := Nat.prime_of_mem_primeFactors hr
    have od := o (by rintro rfl; exact ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hr))
    obtain ⟨pos,eq⟩ := B r hr
    have ob : Odd (b r) := (Nat.even_or_odd _).resolve_left fun even =>
      q11 (square _ _ _ _ rp ro p od hq pos even eq)
    refine ⟨p,od,ord,dv,ob,eq,eq ▸ odd_power_mod hq.one_lt ob,?_,?_⟩
    · intro d3
      rw [d3,third] at eq
      by_contra! h
      exact cubic r q _ rp ro hq (by omega) eq
    · intro bound d5
      exact small _ _ _ _ hq bound p d5 dv ro ob eq
  have total : (∑ r ∈ k.primeFactors, b r) = e := by
    apply Nat.pow_right_injective hq.two_le
    change q ^ (∑ r ∈ k.primeFactors, b r) = q ^ e
    rw [← prod_pow_eq_pow_sum,← hs,product_eq hk]
    exact prod_congr rfl fun r hr => (B r hr).2.symm
  have card : 2 ≤ k.primeFactors.card := by
    by_contra! few
    rcases k.primeFactors.eq_empty_or_nonempty with empty | nonempty
    · rw [empty,sum_empty] at total; omega
    · have cardOne : k.primeFactors.card = 1 := by have := card_pos.mpr nonempty; omega
      obtain ⟨r,er⟩ := card_eq_one.mp cardOne
      have hr : r ∈ k.primeFactors := er ▸ mem_singleton_self r
      rw [er,sum_singleton] at total
      have ⟨j,hj⟩ := (data' r hr).2.2.2.2.1
      have ⟨t,ht⟩ := ep.eq_two_or_odd'.resolve_left (by omega)
      omega
  have large : ∃ r ∈ k.primeFactors, 5 ≤ k.factorization r+1 := by
    by_contra! short
    have one (r : ℕ) (hr : r ∈ k.primeFactors) : r^2+r+1 = q := by
      obtain ⟨p,odd,_,_,_,eq,_,three,_⟩ := data' r hr
      have pd := p.two_le
      have ⟨t,ht⟩ := odd
      have d3 : k.factorization r+1 = 3 := by have := short r hr; omega
      rw [d3,third,three d3,pow_one] at eq
      exact eq
    have sub : k.primeFactors.card ≤ 1 := card_le_one.mpr (by
      intro x hx y hy
      have eq := (one x hx).trans (one y hy).symm
      rcases lt_trichotomy x y with h | h | h
      · nlinarith [Nat.pow_le_pow_left h.le 2]
      · exact h
      · nlinarith [Nat.pow_le_pow_left h.le 2])
    omega
  exact residual k q e hk ho hq hqo he hs ep cop skip q11 card large b total data'

end OMA.R_oeis_a247838_R1_H2_R2_H1_R1
