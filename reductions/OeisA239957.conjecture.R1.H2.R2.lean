import OMAReductions.R_OeisA239957_conjecture_R1

/-!
# From small prime nonresidues to primitive roots of the form k²+1
Credit: @billylubanski

Minimize the nonsquare divisor m of some x²+1 subject to m²+12 ≤ 4p.
A centered root k of −1 modulo m has 2k ≤ m. The complementary divisor
(k²+1)/m is smaller than m, hence a square modulo p by minimality.
Thus k²+1 is a nonsquare strictly below p−1. For a safe prime p this
is already a primitive root. The residual safe primes lie in a single
progression modulo 120.
-/

namespace OMA.R_OeisA239957_conjecture_R1_H2_R2

open OeisA239957

private lemma centered {m : ℕ} (hm : 1 < m) (h : ∃ x : ℕ, m ∣ x^2+1) :
    ∃ k : ℕ, 2*k ≤ m ∧ m ∣ k^2+1 := by
  obtain ⟨x,hx⟩ := h
  have : NeZero m := ⟨by omega⟩
  let y : ZMod m := x
  have hy : y^2+1 = 0 := by
    simpa [y] using (ZMod.natCast_eq_zero_iff _ _).mpr hx
  have hlt := y.val_lt
  by_cases he : 2*y.val ≤ m
  · refine ⟨y.val,he,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
    simpa using hy
  · refine ⟨m-y.val, by omega, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_sub hlt.le,ZMod.natCast_zmod_val]
    simpa using hy

private lemma descend {p : ℕ} (hp : p.Prime)
    (h : ∃ l : ℕ, l.Prime ∧ l%4 ≠ 3 ∧ l^2+12 ≤ 4*p ∧ ¬ IsSquare (l : ZMod p)) :
    ∃ k : ℕ, k^2+3 ≤ p ∧ ¬ IsSquare ((k : ZMod p)^2+1) := by
  classical
  have := Fact.mk hp
  have ex : ∃ m : ℕ, (∃ x : ℕ, m ∣ x^2+1) ∧ m^2+12 ≤ 4*p ∧ ¬ IsSquare (m : ZMod p) := by
    obtain ⟨l,hl,hr,hsize,hns⟩ := h
    have := Fact.mk hl
    obtain ⟨x,hx⟩ := (ZMod.exists_sq_eq_neg_one_iff (p:=l)).mpr hr
    refine ⟨l,⟨x.val,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩,hsize,hns⟩
    simp [sq,←hx]
  let m := Nat.find ex
  obtain ⟨hd,hsize,hns⟩ := Nat.find_spec ex
  change ¬ IsSquare (m : ZMod p) at hns
  change m^2+12 ≤ 4*p at hsize
  have hm : 1 < m := by
    by_contra! h
    rcases (by omega : m=0 ∨ m=1) with h0|h0 <;> simp [h0] at hns
  obtain ⟨k,hk,dk⟩ := centered hm hd
  have hk2 : k^2+3 ≤ p := by nlinarith
  obtain ⟨c,he⟩ := dk
  have hc : c < m := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left m h]
  have csq : IsSquare (c : ZMod p) := by
    by_contra hn
    exact Nat.find_min ex hc ⟨⟨k,⟨m,by rw [he,Nat.mul_comm]⟩⟩,by nlinarith,hn⟩
  have cp : c < p := by nlinarith
  have c0 : (c : ZMod p) ≠ 0 := by
    intro h
    have h' := (ZMod.natCast_eq_zero_iff _ _).mp h
    have hpos : 0 < c := by
      by_contra! hh
      have : c = 0 := by omega
      simp [this] at he
    exact cp.not_ge (Nat.le_of_dvd hpos h')
  refine ⟨k,hk2,?_⟩
  intro hh
  obtain ⟨a,ha⟩ := hh
  obtain ⟨b,hb⟩ := csq
  have hmc : (m:ZMod p) * c = a*a := by
    rw [← Nat.cast_mul,← he]
    simpa using ha
  apply hns
  refine ⟨a/b,?_⟩
  rw [div_mul_div_comm,← hb,← hmc,mul_div_cancel_right₀ _ c0]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/OeisA239957.conjecture.R1.H1.lean#L12-L25 (via LTS Wiki)
private theorem order_of_nonsquare {q : ℕ} (hq : q.Prime) (hP : (2 * q + 1).Prime) (g : ZMod (2 * q + 1))
    (hns : ¬ IsSquare g) (h2 : g ^ 2 ≠ 1) : orderOf g = 2 * q + 1 - 1 := by
  have := Fact.mk hP
  have hg0 : g ≠ 0 := by rintro rfl; exact hns ⟨0, by simp⟩
  have h1 : g ^ (2 * q) = 1 := by simpa using ZMod.pow_card_sub_one_eq_one hg0
  have hqne : g ^ q ≠ 1 := fun h => hns <| (ZMod.euler_criterion _ hg0).2 <| by
    simpa [show (2 * q + 1) / 2 = q by omega] using h
  obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp (orderOf_dvd_of_pow_eq_one h1)
  rcases (Nat.dvd_prime Nat.prime_two).1 ha with rfl | rfl <;>
    rcases (Nat.dvd_prime hq).1 hb with rfl | rfl
  all_goals first
    | (rw [← hab]; omega)
    | exact absurd (by have := pow_orderOf_eq_one g; rwa [← hab, mul_one] at this) h2
    | exact absurd (orderOf_dvd_iff_pow_eq_one.1 (by rw [← hab]; simp)) hqne

private lemma progression {q : ℕ} (hq : q.Prime) (h2 : 2 < q)
    (hp : (2*q+1).Prime) (hm : ¬ ((2*q+1)%8=3 ∨ (2*q+1)%5=2 ∨ (2*q+1)%5=3)) :
    (2*q+1)%120 = 119 := by
  have hq2 : ¬ 2 ∣ q := by intro h; have := (Nat.dvd_prime hq).mp h; omega
  have hq3 : ¬ 3 ∣ q := by intro h; have := (Nat.dvd_prime hq).mp h; omega
  have hq5 : ¬ 5 ∣ q := by intro h; have := (Nat.dvd_prime hq).mp h; omega
  have hp3 : ¬ 3 ∣ 2*q+1 := by intro h; have := (Nat.dvd_prime hp).mp h; omega
  have hp5 : ¬ 5 ∣ 2*q+1 := by intro h; have := (Nat.dvd_prime hp).mp h; omega
  have e3 : (2*q+1)%3=2 := by
    have q3 : q%3=2 := by
      have : q%3=1 ∨ q%3=2 := by omega
      rcases this with h|h <;> omega
    omega
  have e5 : (2*q+1)%5=4 := by omega
  have e8 : (2*q+1)%8=7 := by omega
  have e40 : (2*q+1)%40=39 := by omega
  omega

def H1 : Prop := ∀ p : ℕ, p.Prime → p%120 = 119 →
  ∃ l : ℕ, l.Prime ∧ l%4 ≠ 3 ∧ l^2+12 ≤ 4*p ∧ ¬ IsSquare (l : ZMod p)

def H2 : Prop := ∀ p : ℕ, p.Prime →
  (∀ q : ℕ, q.Prime → 2 < q → p ≠ 2*q+1) → A p

theorem main : H1 → H2 → OMA.R_OeisA239957_conjecture_R1.H2 := by
  intro small other p hp hexcluded
  by_cases safe : ∃ q : ℕ, q.Prime ∧ 2 < q ∧ p = 2*q+1
  · obtain ⟨q,hq,h2,rfl⟩ := safe
    have := Fact.mk hp
    have hr := progression hq h2 hp (hexcluded q hq h2 rfl)
    obtain ⟨k,hk,hns⟩ := descend hp (small _ hp hr)
    refine ⟨(k:ℤ),by exact_mod_cast (show k^2+1 < 2*q+1 by omega),?_⟩
    rw [Int.cast_natCast]
    apply order_of_nonsquare hq hp _ hns
    intro he
    rcases sq_eq_one_iff.mp he with he | he
    · exact hns ⟨1,by simpa using he⟩
    · have hz : ((k^2+2:ℕ) : ZMod (2*q+1)) = 0 := by
        push_cast
        linear_combination he
      have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
      have := Nat.le_of_dvd (by omega : 0 < k^2+2) hd
      omega
  · exact other p hp fun q hq h2 he => safe ⟨q,hq,h2,he⟩

end OMA.R_OeisA239957_conjecture_R1_H2_R2
