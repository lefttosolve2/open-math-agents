import Mathlib

/-!
# Local factors for the prime-value sieve for OEIS A283450

Modulo p, zero is always excluded as an input to the pair X, n(Xⁿ−1)+1.
The theorems below count the remaining excluded residue classes, all of
which are units. The count uses the kernel and image of the n-th power map
on the cyclic group of units of the prime field.
-/
namespace PrimePolynomialLocalFactors

private theorem card_roots {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : d ∣ p - 1) :
    Nat.card (rootsOfUnity d (ZMod p)) = d := by
  have hm : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  have hpos := Nat.pos_of_dvd_of_pos hd hm
  let : NeZero d := ⟨hpos.ne'⟩
  have hU : Nat.card (ZMod p)ˣ = p - 1 := by simp [Nat.totient_prime (Fact.out : p.Prime)]
  obtain ⟨z, hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have hprim : IsPrimitiveRoot z (p-1) := by
    rw [← hU, ← hz]
    exact IsPrimitiveRoot.orderOf z
  have hprim' := hprim.pow_of_dvd (p := (p-1)/d)
    (Nat.div_pos (Nat.le_of_dvd hm hd) hpos).ne' (Nat.div_dvd_of_dvd hd)
  rw [Nat.div_div_self hd hm.ne'] at hprim'
  exact hprim'.card_rootsOfUnity'

private theorem card_fiber {p : ℕ} [Fact p.Prime] (n : ℕ) (a : (ZMod p)ˣ) :
    Nat.card {x : (ZMod p)ˣ // x ^ n = a} =
      if a ^ ((p-1) / n.gcd (p-1)) = 1 then n.gcd (p-1) else 0 := by
  classical
  let m := p - 1
  let g := n.gcd m
  let t := m / g
  let f : (ZMod p)ˣ →* (ZMod p)ˣ := powMonoidHom n
  have hm : 0 < m := by dsimp [m]; have := (Fact.out : p.Prime).two_le; omega
  have hU : Nat.card (ZMod p)ˣ = m := by simp [m, Nat.totient_prime (Fact.out : p.Prime)]
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n hm
  have hgn : g ∣ n := Nat.gcd_dvd_left ..
  have hgm : g ∣ m := Nat.gcd_dvd_right ..
  have hker : f.ker = rootsOfUnity g (ZMod p) := by
    ext z
    change z ^ n = 1 ↔ z ^ g = 1
    rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨h,hU ▸ orderOf_dvd_natCard z⟩, And.left⟩
  have hkerCard : Nat.card f.ker = g := hker ▸ card_roots hgm
  have htdiv : t ∣ m := Nat.div_dvd_of_dvd hgm
  have hcard : Nat.card f.range = t := by
    have h := f.ker.index_mul_card
    rw [Subgroup.index_ker, hkerCard, hU] at h
    exact Nat.eq_div_of_mul_eq_left hg.ne' h
  have hle : f.range ≤ rootsOfUnity t (ZMod p) := by
    rintro _ ⟨x,rfl⟩
    change (x ^ n) ^ t = 1
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one]
    obtain ⟨k,heq⟩ := hgn
    refine (hU ▸ orderOf_dvd_natCard x).trans ⟨k, ?_⟩
    calc
      n * t = (m / g * g) * k := by rw [heq]; dsimp [t]; ring
      _ = m * k := by rw [Nat.div_mul_cancel hgm]
  have hrange : f.range = rootsOfUnity t (ZMod p) := by
    apply Subgroup.eq_of_le_of_card_ge hle
    rw [card_roots htdiv, hcard]
  by_cases ha : a ^ t = 1
  · rw [if_pos ha]
    have hamem : a ∈ f.range := hrange ▸ (show a ∈ rootsOfUnity t (ZMod p) from ha)
    obtain ⟨x,hx⟩ := hamem
    change x ^ n = a at hx
    let e : {y : (ZMod p)ˣ // y ^ n = a} ≃ f.ker :=
      { toFun := fun y => ⟨y.1 / x, by change (y.1 / x) ^ n = 1; simp [div_pow,y.2,hx]⟩
        invFun := fun u => ⟨u.1 * x, by
          have hu : u.1 ^ n = 1 := u.2
          rw [mul_pow, hu, hx, one_mul]⟩
        left_inv := fun y => by ext; simp
        right_inv := fun u => by ext; simp }
    exact (Nat.card_congr e).trans hkerCard
  · rw [if_neg ha]
    have : IsEmpty {x : (ZMod p)ˣ // x ^ n = a} := ⟨by
      rintro ⟨x, hx⟩
      have hmem : a ∈ f.range := ⟨x, hx⟩
      rw [hrange] at hmem
      exact ha hmem⟩
    exact Nat.card_of_isEmpty

/-- The nonzero residues excluded by the output polynomial at a prime modulus. -/
def excluded (p : ℕ) [Fact p.Prime] (n : ℕ) :=
  {u : (ZMod p)ˣ // (n : ZMod p) * ((u : ZMod p) ^ n - 1) + 1 = 0}

/-- A prime dividing n or n−1 excludes no nonzero input residues. -/
theorem degenerate (p n : ℕ) [Fact p.Prime]
    (hn : (n : ZMod p) = 0 ∨ (n : ZMod p) = 1) : Nat.card (excluded p n) = 0 := by
  have : IsEmpty (excluded p n) := ⟨by
    rintro ⟨u, hu⟩
    rcases hn with h0 | h1
    · simp [h0] at hu
    · simp [h1] at hu⟩
  exact Nat.card_of_isEmpty

/-- For all remaining primes the excluded nonzero classes have cardinality either
zero or gcd(n,p−1). One modular exponentiation distinguishes the two cases. -/
theorem count (p n : ℕ) [Fact p.Prime] (h0 : (n : ZMod p) ≠ 0) (h1 : (n : ZMod p) ≠ 1) :
    Nat.card (excluded p n) =
      if (((n : ZMod p) - 1) / n) ^ ((p-1) / n.gcd (p-1)) = 1 then n.gcd (p-1) else 0 := by
  classical
  let a := Units.mk0 (((n : ZMod p)-1)/n) (div_ne_zero (sub_ne_zero.mpr h1) h0)
  have eqv (u : (ZMod p)ˣ) :
      (n : ZMod p) * ((u : ZMod p)^n - 1) + 1 = 0 ↔ u^n = a := by
    rw [← Units.val_inj]
    change _ ↔ (u : ZMod p)^n = ((n : ZMod p)-1)/n
    rw [eq_div_iff h0]
    constructor <;> intro h <;> linear_combination h
  have e : excluded p n ≃ {u : (ZMod p)ˣ // u^n = a} := Equiv.subtypeEquivRight eqv
  rw [Nat.card_congr e, card_fiber]
  have htest : a ^ ((p-1)/n.gcd (p-1)) = 1 ↔
      (((n : ZMod p)-1)/n) ^ ((p-1)/n.gcd (p-1)) = 1 := by
    rw [← Units.val_inj]
    rfl
  simp only [htest]

end PrimePolynomialLocalFactors

#print axioms PrimePolynomialLocalFactors.degenerate
#print axioms PrimePolynomialLocalFactors.count
