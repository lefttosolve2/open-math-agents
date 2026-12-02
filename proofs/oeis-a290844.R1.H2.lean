import OMAReductions.R_oeis_a290844_R1
import Mathlib

/-!
The classical Erdős–Moser parity obstruction rules out even right-hand-side bases.
Moree, te Riele and Urbanowicz give the stronger congruence x ≡ 3 (mod 8) in
“Divisibility properties of integers x and k satisfying 1ᵏ + … + (x−1)ᵏ = xᵏ”.
Here the even-base case follows by halving the summation interval:
for even m and k, (x+m)^k and x^k agree modulo 2m.
-/
open Finset
namespace MoserEven

theorem shift (x m k : ℕ) (hm : Even m) (hk : Even k) :
    (x+m)^k ≡ x^k [MOD 2*m] := by
  obtain ⟨b,rfl⟩ := hm
  obtain ⟨j,rfl⟩ := hk
  have h : (x+(b+b))^2 ≡ x^2 [MOD 2*(b+b)] := by
    apply Nat.modEq_iff_dvd.mpr
    push_cast
    exact ⟨-((x:ℤ)+b),by ring⟩
  simpa only [← pow_mul, two_mul] using h.pow j

theorem parity (m k : ℕ) (hk : 0 < k) :
    (∑ i ∈ range (2*m), i^k) ≡ m [MOD 2] := by
  induction m with
  | zero => simp [Nat.ModEq]
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_assoc (2*m) 1 1 |>.symm]
    simp only [sum_range_succ]
    have h0 : (2*m)^k ≡ 0 [MOD 2] := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 2 m)).pow k |>.trans (by simp [Nat.ne_of_gt hk, Nat.ModEq])
    have h1 : (2*m+1)^k ≡ 1 [MOD 2] := ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 2 m)).add_right 1).pow k |>.trans (by simp [Nat.ModEq])
    exact (ih.add h0 |>.add h1)

theorem nondiv (m k : ℕ) (hm : 0 < m) (he : Even m) (hk : 0 < k) (hke : Even k) :
    ¬ m ∣ ∑ i ∈ range m, i^k := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨b,hb⟩ := he
    have hbpos : 0 < b := by omega
    have hbsmall : b < m := by omega
    have heq : m = 2*b := by omega
    intro hd
    by_cases hbEven : Even b
    · have hshift : (∑ i ∈ range b, (b+i)^k) ≡ ∑ i ∈ range b,i^k [MOD 2*b] := by
        induction (range b) using Finset.induction_on with
        | empty => simp [Nat.ModEq]
        | insert x s hx ih => simpa only [sum_insert hx] using (show (b+x)^k ≡ x^k [MOD 2*b] from add_comm b x ▸ shift x b k hbEven hke).add ih
      have hsum : (∑ i ∈ range m,i^k) ≡ 2*(∑ i ∈ range b,i^k) [MOD m] := by
        rw [heq, two_mul b, sum_range_add, two_mul]
        exact (Nat.ModEq.refl _).add (by simpa only [two_mul] using hshift)
      have hmul := hsum.symm.trans hd.modEq_zero_nat
      rw [heq] at hmul
      apply ih b hbsmall hbpos hbEven
      apply Nat.modEq_zero_iff_dvd.mp
      apply Nat.ModEq.mul_left_cancel' (c:=2) (by decide)
      simpa using hmul
    · rw [heq] at hd
      have h2 : 2 ∣ ∑ i ∈ range (2*b),i^k := (dvd_mul_right 2 b).trans hd
      have h := (parity b k hk).symm.trans h2.modEq_zero_nat
      exact hbEven (even_iff_two_dvd.mpr (Nat.modEq_zero_iff_dvd.mp h))

theorem step (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k) (he : Even k) (ho : Odd n)
    (h : ∑ i ∈ Icc 1 n, i^k = (n+1)^k) : False := by
  have hn' : Even (n+1) := by obtain ⟨b,hb⟩ := ho; exact ⟨b+1,by omega⟩
  apply nondiv (n+1) k (by omega) hn' (by omega) he
  have hsets : range (n+1) = insert 0 (Icc 1 n) := by ext x; simp; omega
  rw [hsets, sum_insert (by simp), zero_pow (by omega : k ≠ 0), zero_add, h]
  exact dvd_pow_self _ (by omega)
end MoserEven

theorem OMA.solution : OMA.R_oeis_a290844_R1.H2 := MoserEven.step
