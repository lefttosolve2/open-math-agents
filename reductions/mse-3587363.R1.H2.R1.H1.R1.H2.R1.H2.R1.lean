import OMAReductions.R_mse_3587363_R1_H2_R1_H1_R1_H2_R1

-- Reduction mse-3587363.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @neurofoo

/-!
In the setting n! + p = a^e with p < n < 2p, improve 2e ≤ n to 4e < n.
Write M = p² − 1 and a = pk. The factors on either side of p give
p M² ∣ n!, and hence (1 + M)^((e−1)/2) k^e ≡ 1 modulo M².

Unless e divides the totient of a neighbor, k ≡ 1 modulo each neighbor.
The two congruences imply k² ≡ 1 modulo their product, so k ≡ 1 modulo M
because e is odd. Writing k = 1 + Mt gives M ∣ (e−1)/2 + et and t > p.
Consequently a > p⁴. In the exceptional branch the neighbor is itself > 4e.
-/

namespace OMA.R_mse_3587363_R1_H2_R1_H1_R1_H2_R1_H2_R1
open OMA.R_mse_3587363_R1_H2_R1_H1_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a306238.R1.H1.lean#L5-L17 (via LTS Wiki)
private theorem prod_positive_factors_dvd_factorial (n : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Finset.Icc 1 n) : (∏ i ∈ s, i) ∣ n.factorial := by
  have hfactorial : (∏ i ∈ Finset.Icc 1 n, i) = n.factorial := by
    clear hs
    induction n with
    | zero =>
      rw [Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0), Finset.prod_empty,
        Nat.factorial_zero]
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), ih,
        Nat.factorial_succ, Nat.mul_comm]
  rw [← hfactorial]
  exact Finset.prod_dvd_prod_of_subset s (Finset.Icc 1 n) (fun i => i) hs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a092878.R1.lean#L24-L36 (via LTS Wiki)
theorem even_totient_half (k : ℕ) (he : Even k) : 2 * k.totient ≤ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨m, rfl⟩ := he.two_dvd
    by_cases z : m = 0
    · simp [z]
    rcases Nat.even_or_odd m with hm | hm
    · have h := ih m (by omega) hm
      rw [Nat.totient_two_mul_of_even hm]
      omega
    · rw [Nat.totient_two_mul_of_odd hm]
      have := Nat.totient_le m
      omega

private theorem exceptional {m e : ℕ} (hm : 2 < m) (em : Even m)
    (ep : e.Prime) (ge : 5 ≤ e) (dv : e ∣ m.totient) : 4 * e < m := by
  have hpos := Nat.totient_pos.mpr (show 0 < m by omega)
  have hpar := (Nat.totient_even hm).two_dvd
  have co : Nat.Coprime 2 e :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (ep.odd_of_ne_two (by omega)).not_two_dvd_nat
  have twice := Nat.le_of_dvd hpos (co.mul_dvd_of_dvd_of_dvd hpar dv)
  have half := even_totient_half m em
  by_cases eq : m = 4 * e
  · have c : Nat.Coprime 4 e := co.pow_left 2
    rw [eq, Nat.totient_mul c, Nat.totient_prime ep,
      show Nat.totient 4 = 2 by decide] at twice
    omega
  omega

/-- The four factors h, h+1, 2h, 2h+2 and the factor 4 supply M². -/
private theorem neighbours {p n : ℕ} (hp : p.Prime) (lo : 5 < p)
    (small : p < n) (ten : 10 ≤ n) : p * ((p-1)*(p+1))^2 ∣ n.factorial := by
  by_cases tiny : p ≤ 10
  · have eq : p = 7 := by interval_cases p <;> first | rfl | norm_num at hp
    subst p
    exact dvd_trans (by decide : 7 * ((7-1)*(7+1))^2 ∣ Nat.factorial 10)
      (Nat.factorial_dvd_factorial ten)
  obtain ⟨h, rfl⟩ := hp.odd_of_ne_two (by omega)
  have hi : 5 ≤ h := by omega
  let S : Finset ℕ := {4, h, h+1, 2*h, 2*h+1, 2*h+2}
  have hs : S ⊆ Finset.Icc 1 n := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  have eq : (2*h+1) * ((2*h+1-1)*(2*h+1+1))^2 = ∏ i ∈ S, i := by
    unfold S
    rw [Finset.prod_insert (by simp <;> omega), Finset.prod_insert (by simp <;> omega),
        Finset.prod_insert (by simp <;> omega), Finset.prod_insert (by simp <;> omega),
        Finset.prod_insert (by simp <;> omega), Finset.prod_singleton, Nat.add_sub_cancel]
    ring
  rw [eq]
  exact prod_positive_factors_dvd_factorial n S hs

private theorem root_unique {s e k : ℕ} (ep : e.Prime) (good : ¬ e ∣ s.totient)
    (root : (k : ZMod s)^e = 1) : (k : ZMod s) = 1 := by
  have modular : Nat.ModEq s (k^e) 1 :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact root)
  have co := (Nat.coprime_pow_left_iff ep.pos k s).mp
    (show (k^e).Coprime s from modular.gcd_eq.trans (Nat.gcd_one_left _))
  have euler : (k : ZMod s)^s.totient = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient co)
    push_cast at h
    exact h
  rcases (Nat.dvd_prime ep).mp (orderOf_dvd_of_pow_eq_one root) with one|full
  · exact orderOf_eq_one_iff.mp one
  · have h := orderOf_dvd_of_pow_eq_one euler
    rw [full] at h
    exact (good h).elim

private theorem one_neighbour {M e u v l s : ℕ} (ep : e.Prime)
    (eq : (1+M)^l * (u+1)^e = 1 + M^2*v) (ds : s ∣ M)
    (good : ¬ e ∣ s.totient) : s ∣ u := by
  have z := (ZMod.natCast_eq_zero_iff M s).mpr ds
  have h := congrArg (fun x : ℕ => (x : ZMod s)) eq
  push_cast at h
  have root : ((u+1 : ℕ) : ZMod s)^e = 1 := by
    push_cast
    simpa [z] using h
  have one := root_unique ep good root
  rw [Nat.cast_add, Nat.cast_one] at one
  exact (ZMod.natCast_eq_zero_iff u s).mp (by linear_combination one)

private theorem lift_neighbours {p M e u v l : ℕ} (ep : e.Prime)
    (pl : 1 ≤ p) (hm : M = (p-1)*(p+1)) (he : e = 2*l+1)
    (eq : (1+M)^l * (u+1)^e = 1 + M^2*v)
    (left : ¬ e ∣ (p-1).totient) (right : ¬ e ∣ (p+1).totient) : M ∣ u := by
  have low := one_neighbour ep eq (show p-1 ∣ M by rw [hm]; exact dvd_mul_right _ _) left
  have high := one_neighbour ep eq (show p+1 ∣ M by rw [hm]; exact dvd_mul_left _ _) right
  have sq : M ∣ u*u := by rw [hm]; exact Nat.mul_dvd_mul low high
  have twice : M ∣ 2*u := by
    have a : M ∣ (p-1)*u := by rw [hm]; exact Nat.mul_dvd_mul_left _ high
    have b : M ∣ (p+1)*u := by rw [hm, Nat.mul_comm (p-1)]; exact Nat.mul_dvd_mul_left _ low
    apply (Nat.dvd_add_iff_left a).mp
    rw [← Nat.add_mul, show 2+(p-1) = p+1 by omega]
    exact b
  have z := (ZMod.natCast_eq_zero_iff M M).mpr (dvd_refl _)
  have h := congrArg (fun x : ℕ => (x : ZMod M)) eq
  push_cast at h
  have root : ((u : ZMod M) + 1)^e = 1 := by simpa [z] using h
  have hsq := (ZMod.natCast_eq_zero_iff _ _).mpr sq
  have htwo := (ZMod.natCast_eq_zero_iff _ _).mpr twice
  push_cast at hsq htwo
  have unit : ((u : ZMod M)+1)^2 = 1 := by linear_combination hsq + htwo
  rw [he, pow_succ, pow_mul, unit, one_pow, one_mul] at root
  exact (ZMod.natCast_eq_zero_iff u M).mp (by linear_combination root)

private theorem lifted_digit {M e t v l : ℕ} (pos : 0 < M)
    (eq : (1+M)^l * (M*t+1)^e = 1 + M^2*v) : M ∣ l + e*t := by
  have z : (M : ZMod (M^2))^2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  have zt : ((M : ZMod (M^2))*t)^2 = 0 := by rw [mul_pow, z, zero_mul]
  have h := congrArg (fun x : ℕ => (x : ZMod (M^2))) eq
  push_cast at h
  rw [nil_square_pow _ z l, add_comm ((M : ZMod (M^2))*t) 1,
      nil_square_pow _ zt e, z, zero_mul, add_zero] at h
  have kill : ((l : ZMod (M^2)) + e*t)*M = 0 := by
    linear_combination h - (l : ZMod (M^2)) * e * t * z
  have dv := (ZMod.natCast_eq_zero_iff ((l + e*t)*M) (M^2)).mp (by
    push_cast
    exact kill)
  exact Nat.dvd_of_mul_dvd_mul_right pos (by simpa [pow_two] using dv)

private theorem regular_bound {p n a e : ℕ} (hp : p.Prime) (ep : e.Prime)
    (h5 : 5 ≤ e) (lo : p < n) (hi : n < 2*p) (twice : 2*e ≤ n)
    (left : ¬ e ∣ (p-1).totient) (right : ¬ e ∣ (p+1).totient)
    (eq : n.factorial + p = a^e) :
    4*e < n ∧ ∃ t : ℕ, p < t ∧ a = p * (1 + ((p-1)*(p+1))*t) ∧
      (p-1)*(p+1) ∣ e/2 + e*t := by
  let M := (p-1)*(p+1)
  have hm : M = (p-1)*(p+1) := rfl
  have pl : 5 < p := by omega
  have Mpos : 0 < M := Nat.mul_pos (by omega : 0 < p-1) (by omega : 0 < p+1)
  have Mp : 1+M = p^2 := by
    rw [hm, Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, pow_two]
    have h := Nat.mul_le_mul (by omega : 1 ≤ p) (by omega : 1 ≤ p)
    omega
  obtain ⟨v, hv⟩ := neighbours hp pl lo (by omega)
  change n.factorial = p * M^2 * v at hv
  have pa : p ∣ a := by
    have da : p ∣ a^e := by
      rw [← eq]
      exact dvd_add (Nat.dvd_factorial hp.pos lo.le) (dvd_refl _)
    exact hp.dvd_of_dvd_pow da
  obtain ⟨k, hk⟩ := pa
  have kn : k ≠ 0 := by
    intro zero
    rw [hk, zero, mul_zero, zero_pow (by omega : e ≠ 0)] at eq
    omega
  obtain ⟨u, rfl⟩ : ∃ u, k = u + 1 := ⟨k-1, by omega⟩
  obtain ⟨l, el⟩ := ep.odd_of_ne_two (by omega)
  have core : (1+M)^l * (u+1)^e = 1 + M^2*v := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      _ = p^(2*l+1) * (u+1)^e := by rw [Mp, pow_succ p (2*l), pow_mul p 2 l]; ring
      _ = a^e := by rw [← el, hk, mul_pow]
      _ = p * (1+M^2*v) := by rw [← eq, hv]; ring
  obtain ⟨t, ht⟩ := lift_neighbours ep (by omega : 1 ≤ p) hm el core left right
  rw [ht] at core hk
  have d := lifted_digit Mpos core
  have high : p < t := by
    have le := Nat.le_of_dvd (by omega : 0 < l + e*t) d
    by_contra! bad
    have bound := Nat.mul_le_mul (by omega : e ≤ p-1) bad
    rw [Nat.sub_mul, Nat.one_mul] at bound
    rw [pow_two] at Mp
    omega
  have big : p^4 < a := by
    rw [hk]
    have h := Nat.mul_le_mul_left M (show p+1 ≤ t from high)
    have above : p < M := by
      have b := Nat.mul_le_mul (by omega : 2 ≤ p-1) (by omega : p ≤ p+1)
      rw [← hm] at b
      omega
    have bound : p^3 < M*t+1 := by
      rw [pow_succ, ← Mp, add_mul, one_mul]
      rw [Nat.mul_add, Nat.mul_one] at h
      omega
    rw [pow_succ' p 3]
    exact Nat.mul_lt_mul_of_pos_left bound hp.pos
  have width : 4*e < n := by
    have strict := Nat.pow_lt_pow_left big ep.ne_zero
    rw [← pow_mul, ← eq] at strict
    have le := offset_bound hp (by omega) lo hi
    by_contra! bad
    exact (not_lt_of_ge (le.trans (Nat.pow_le_pow_right hp.pos bad))) strict
  refine ⟨width, t, high, ?_, ?_⟩
  · rw [hk, add_comm (M*t) 1]
  · rw [show e/2 = l by omega]
    exact d

/-- Exceptional orders. A neighbor has totient divisible by e. -/
def H1 : Prop :=
  ∀ p j a e : ℕ, p.Prime → 3 < p → 0 < j → j < p → (j.factorial : ZMod p) = 1 →
    e.Prime → 5 ≤ e → 4 * e < p + j →
    p ^ e ∣ (p + j).factorial + p → Nat.ModEq (e ^ 2) (p ^ (e - 1)) 1 →
    (∀ m : ℕ, m ∣ (p + j).factorial → p.Coprime m →
      e ∣ m.totient → Nat.ModEq m (p ^ (m.totient / e)) 1) →
    (e ∣ (p-1).totient ∨ e ∣ (p+1).totient) →
    (p+j).factorial + p ≠ a^e

/-- Regular orders. The base lies in a much thinner residue class. -/
def H2 : Prop :=
  ∀ p j a e : ℕ, p.Prime → 3 < p → 0 < j → j < p → (j.factorial : ZMod p) = 1 →
    e.Prime → 5 ≤ e → 4 * e < p + j →
    p ^ e ∣ (p + j).factorial + p → Nat.ModEq (e ^ 2) (p ^ (e - 1)) 1 →
    (∀ m : ℕ, m ∣ (p + j).factorial → p.Coprime m →
      e ∣ m.totient → Nat.ModEq m (p ^ (m.totient / e)) 1) →
    (¬ e ∣ (p-1).totient) → (¬ e ∣ (p+1).totient) →
    (∃ t : ℕ, p < t ∧ a = p * (1 + ((p-1)*(p+1))*t) ∧
      (p-1)*(p+1) ∣ e/2 + e*t) →
    (p+j).factorial + p ≠ a^e

theorem main : H1 → H2 → OMA.R_mse_3587363_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 p j a e hp large pos lt jf ep ge two dv wieferich sieve eq
  have oddP : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  by_cases left : e ∣ (p-1).totient
  · have low := exceptional (by omega : 2 < p-1) ⟨(p-1)/2, by omega⟩ ep ge left
    exact h1 p j a e hp large pos lt jf ep ge (by omega) dv wieferich sieve (Or.inl left) eq
  by_cases right : e ∣ (p+1).totient
  · have low := exceptional (by omega : 2 < p+1) ⟨(p+1)/2, by omega⟩ ep ge right
    exact h1 p j a e hp large pos lt jf ep ge (by omega) dv wieferich sieve (Or.inr right) eq
  obtain ⟨low, form⟩ := regular_bound hp ep ge (by omega) (by omega) two left right eq
  exact h2 p j a e hp large pos lt jf ep ge low dv wieferich sieve left right form eq

end OMA.R_mse_3587363_R1_H2_R1_H1_R1_H2_R1_H2_R1
