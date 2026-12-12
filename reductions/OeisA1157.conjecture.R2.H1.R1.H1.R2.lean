import OMAReductions.R_OeisA1157_conjecture_R2_H1_R1

-- Reduction of the two-prime collision to the Goormaghtigh equation.
-- Credit: @billylubanski

/-
After adding one to both sides, the equation is equality of two ratios
of powers minus one. Dividing out each gcd turns both the numerator and
the denominator into integer repunits in a common base on each side.
Equality of the reduced numerators alone is enough. This works even when
the original geometric sums have common factors.

The two classical collisions, 31 and 8191, both use a base of 2. Our bases
are powers of distinct primes, each with exponent at least two.
-/
namespace OMA.R_OeisA1157_conjecture_R2_H1_R1_H1_R2

open Finset

/-- Goormaghtigh exclusion for bases that are squares of prime powers. -/
def H1 : Prop :=
  ∀ p q g h m n : ℕ, p.Prime → q.Prime → p ≠ q → 0 < g → 0 < h →
    3 ≤ m → 3 ≤ n →
    (∑ i ∈ range m, (p ^ (2*g)) ^ i) ≠ ∑ i ∈ range n, (q ^ (2*h)) ^ i

/-- Goormaghtigh exclusion for bases with a common odd prime exponent. -/
def H2 : Prop :=
  ∀ r p q g h m n : ℕ, r.Prime → 2 < r → p.Prime → q.Prime → p ≠ q →
    0 < g → 0 < h → 3 ≤ m → 3 ≤ n →
    (∑ i ∈ range m, (p ^ (r*g)) ^ i) ≠ ∑ i ∈ range n, (q ^ (r*h)) ^ i

lemma reduced_top {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (he : a*d = c*b) : a / Nat.gcd a b = c / Nat.gcd c d := by
  have hg : Nat.gcd a b * d = Nat.gcd c d * b := by
    rw [← Nat.gcd_mul_right, ← Nat.gcd_mul_right, he, mul_comm b d]
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.gcd_pos_of_pos_right a hb) hd)
  calc
    _ = a*d := by rw [← mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left a b)]
    _ = c*b := he
    _ = _ := by rw [hg, ← mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left c d)]

lemma to_repunit {p r u g : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hg : 0 < g) (hu : g ∣ u) :
    ((p^r)^u-1) / ((p^r)^g-1) = ∑ i ∈ range (u/g), (p^(r*g))^i := by
  rw [pow_mul]
  have hi : 1 < (p^r)^g :=
    Nat.one_lt_pow hg.ne' (Nat.one_lt_pow hr.ne' hp.one_lt)
  apply Nat.div_eq_of_eq_mul_left (Nat.sub_pos_of_lt hi)
  rw [geom_sum_mul_of_one_le hi.le, ← pow_mul (p^r) g, Nat.mul_div_cancel' hu]

/-- Both reduced terms are repunits. The denominator lengths may be one. -/
lemma simultaneous {p q r u v s t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hsu : s < u) (htv : t < v)
    (he : ((p^r)^u-1)*((q^r)^t-1) = ((q^r)^v-1)*((p^r)^s-1)) :
    let g := Nat.gcd u s
    let h := Nat.gcd v t
    (∑ i ∈ range (u/g), (p^(r*g))^i) = (∑ i ∈ range (v/h), (q^(r*h))^i) ∧
    (∑ i ∈ range (s/g), (p^(r*g))^i) = (∑ i ∈ range (t/h), (q^(r*h))^i) := by
  have px := Nat.one_lt_pow hr.ne' hp.one_lt
  have qx := Nat.one_lt_pow hr.ne' hq.one_lt
  have h1 := reduced_top (Nat.sub_pos_of_lt (Nat.one_lt_pow hs.ne' px))
    (Nat.sub_pos_of_lt (Nat.one_lt_pow ht.ne' qx)) he
  have h2 := reduced_top (Nat.sub_pos_of_lt (Nat.one_lt_pow (hs.trans hsu).ne' px))
    (Nat.sub_pos_of_lt (Nat.one_lt_pow (ht.trans htv).ne' qx))
    (show ((p^r)^s-1)*((q^r)^v-1) = ((q^r)^t-1)*((p^r)^u-1) by
      rw [mul_comm, ← he, mul_comm])
  have hg := Nat.gcd_pos_of_pos_right u hs
  have hh := Nat.gcd_pos_of_pos_right v ht
  dsimp only
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.pow_sub_one_gcd_pow_sub_one,
    to_repunit hp hr hg (Nat.gcd_dvd_left u s),
    to_repunit hq hr hh (Nat.gcd_dvd_left v t)] at h1
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.pow_sub_one_gcd_pow_sub_one,
    Nat.gcd_comm s u, Nat.gcd_comm t v, to_repunit hp hr hg (Nat.gcd_dvd_right u s),
    to_repunit hq hr hh (Nat.gcd_dvd_right v t)] at h2
  exact ⟨h1,h2⟩

lemma length_gt_two {p q a b m n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hb : 0 < b) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (he : (∑ i ∈ range m, (p^a)^i) = ∑ i ∈ range n, (q^b)^i) : 3 ≤ m := by
  by_contra! h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [show m = 2 by omega, geom_sum_two, geom_sum_succ] at he
  have hd : q ∣ p^a := by
    rw [Nat.add_right_cancel he]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ hb.ne') _
  exact hne ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hd) |>.resolve_left hq.ne_one).symm

lemma length_ge_two {u s : ℕ} (hs : 0 < s) (hu : s < u) :
    2 ≤ u / Nat.gcd u s := by
  have hg := Nat.gcd_pos_of_pos_right u hs
  have hle := Nat.le_of_dvd hs (Nat.gcd_dvd_right u s)
  have he := Nat.mul_div_cancel' (Nat.gcd_dvd_left u s)
  by_contra! h
  have hm := Nat.mul_le_mul_left (Nat.gcd u s) (by omega : u / Nat.gcd u s ≤ 1)
  rw [he, mul_one] at hm
  omega

lemma turn_cross {X Y P Q : ℕ} (hx : 1 < X) (hy : 1 < Y) (hp : 1 < P) (hq : 1 < Q)
    (he : Y*(X-1)*(Q-1) = X*(Y-1)*(P-1)) :
    (X*P-1)*(Y-1) = (Y*Q-1)*(X-1) := by
  have hxp : 1 ≤ X*P := Nat.mul_pos (by omega) (by omega)
  have hyq : 1 ≤ Y*Q := Nat.mul_pos (by omega) (by omega)
  zify [hx.le, hy.le, hp.le, hq.le, hxp, hyq] at he ⊢
  linear_combination -he

theorem main : H1 → H2 → OMA.R_OeisA1157_conjecture_R2_H1_R1.H1 := by
  intro h1 h2 r p q a b c d hr hp hq hpq _ hac _ hdb _ _ _ _ _ he
  have hs : 0 < c-a := by omega
  have ht : 0 < b-d := by omega
  have hsu : c-a < c-a+(a+1) := by omega
  have htv : b-d < b-d+(d+1) := by omega
  have hcross := turn_cross
    (Nat.one_lt_pow (Nat.mul_pos hr.pos hs).ne' hp.one_lt)
    (Nat.one_lt_pow (Nat.mul_pos hr.pos ht).ne' hq.one_lt)
    (Nat.one_lt_pow (Nat.mul_pos hr.pos (Nat.succ_pos a)).ne' hp.one_lt)
    (Nat.one_lt_pow (Nat.mul_pos hr.pos (Nat.succ_pos d)).ne' hq.one_lt) he
  simp only [pow_mul, ← pow_add] at hcross
  have hn := (simultaneous hp hq hr.pos hs ht hsu htv hcross).1
  have hg := Nat.gcd_pos_of_pos_right (c-a+(a+1)) hs
  have hh := Nat.gcd_pos_of_pos_right (b-d+(d+1)) ht
  have hm := length_ge_two hs hsu
  have hl := length_ge_two ht htv
  have h3 := length_gt_two hp hq hpq (Nat.mul_pos hr.pos hh) hm hl hn
  have h4 := length_gt_two hq hp hpq.symm (Nat.mul_pos hr.pos hg) hl hm hn.symm
  rcases hr.two_le.eq_or_lt with rfl | hr2
  · exact h1 p q _ _ _ _ hp hq hpq hg hh h3 h4 hn
  · exact h2 r p q _ _ _ _ hr hr2 hp hq hpq hg hh h3 h4 hn

end OMA.R_OeisA1157_conjecture_R2_H1_R1_H1_R2
