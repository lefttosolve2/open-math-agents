import OMAReductions.R_oeis_a220951_R1

namespace OMA.R_oeis_a220951_R1_H2_R4

/-- Visits just below 1/12 by the normalized modular powers. -/
def H1 : Prop :=
  {k : ℕ | let u : ℕ := 2^(k-1)
           let M : ℕ := (2^k)^2 - 9
           let y := (2^(u%k)*3^(u/k))%M
           12*y < M ∧ k^2*(M-12*y) ≤ M}.Finite

/-- Visits just below 1/4 by the same sequence. -/
def H2 : Prop :=
  {k : ℕ | let u : ℕ := 2^(k-1)
           let M : ℕ := (2^k)^2 - 9
           let y := (2^(u%k)*3^(u/k))%M
           4*y < M ∧ k^2*(M-4*y) ≤ M}.Finite

lemma nonres (p : ℕ) (hp : p.Prime) (hm : p % 8 = 3 ∨ p % 8 = 5) :
    (2 : ZMod p)^(p/2) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  have e := legendreSym.eq_pow p 2
  rw [legendreSym.at_two (by omega : p ≠ 2), ZMod.χ₈_nat_eq_if_mod_eight] at e
  have h : p % 2 ≠ 0 := by omega
  rcases hm with hm|hm <;> norm_num [h, hm] at e <;> exact e.symm

lemma window {a Y c M k : ℕ} (hc : 0 < c) (hlt : c < M)
    (hd : a ∣ M-c) (hcop : M.Coprime a) (hz : M ∣ a*Y+c) (hs : k^2*c ≤ M) :
    a*(Y%M) < M ∧ k^2*(M-a*(Y%M)) ≤ M := by
  let W := (M-c)/a
  have hw : a*W+c = M := by
    unfold W
    rw [Nat.mul_div_cancel' hd, Nat.sub_add_cancel hlt.le]
  have he : a*Y+c ≡ a*W+c [MOD M] := by
    rw [hw]
    exact (Nat.modEq_zero_iff_dvd.mpr hz).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl M)).symm
  have hy : Y%M = W%M := Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_right_cancel' c he)
  have hl : W < M := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  rw [hy, Nat.mod_eq_of_lt hl, show M-a*W = c by omega]
  exact ⟨by omega, hs⟩

lemma growth (k : ℕ) (hk : 12 ≤ k) : 16*k^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ 2]; nlinarith

lemma hit (k : ℕ) (hk : 12 ≤ k) (he : k % 12 = 0 ∨ k % 12 = 6)
    (hp : (2^k-3).Prime) (hq : (2^k+3).Prime) :
    let u : ℕ := 2^(k-1)
    let M : ℕ := (2^k)^2 - 9
    let y := (2^(u%k)*3^(u/k))%M
    (12*y < M ∧ k^2*(M-12*y) ≤ M) ∨ (4*y < M ∧ k^2*(M-4*y) ≤ M) := by
  let t : ℕ := 2^k
  let p := t-3
  let q := t+3
  let u : ℕ := 2^(k-1)
  let M := t^2-9
  let b := u/k
  let r := u%k
  let Y : ℕ := 2^r * 3^b
  have ht : 4096 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hu : t = 2*u := by
    unfold t u
    nth_rw 1 [show k = k-1+1 by omega]
    rw [pow_succ, mul_comm]
  have h8 : t % 8 = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega : 3 ≤ k))
  have h12 : t % 12 = 4 := by
    obtain ⟨j,hj⟩ : ∃ j : ℕ, k = 2*(j+1) := ⟨k/2-1,by omega⟩
    unfold t
    rw [hj,pow_mul]
    clear * - j
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; decide
  have hsq : t^2 % 12 = 4 := by rw [sq, Nat.mul_mod, h12]
  have hM : M = p*q := by
    unfold p q M
    rw [Nat.sub_mul]
    have : t*(t+3) = t^2 + 3*t := by ring
    rw [this, Nat.mul_add]
    omega
  have hs : k^2 * (8*t) ≤ M := by
    have hg : 16*k^2 ≤ t := growth k hk
    unfold M
    have ht2 : 18 ≤ t^2 := by nlinarith
    have ha : 2*(k^2*(8*t)) ≤ t^2 := by nlinarith only [Nat.mul_le_mul_right t hg]
    omega
  have hn : 8*t < M := by
    unfold M
    have : 8*t+9 < t^2 := by nlinarith
    omega
  have cop (a : ℕ) (ha : 0 < a) (ha' : a ≤ 12) : M.Coprime a := by
    rw [hM]
    exact Nat.Coprime.mul_left (hp.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd ha h; change p ≤ a at this; omega)
      (hq.coprime_iff_not_dvd.mpr fun h => by
        have := Nat.le_of_dvd ha h; change q ≤ a at this; omega)
  have htp : (t : ZMod p) = 3 := by
    rw [show t = p+3 by omega, Nat.cast_add, ZMod.natCast_self]
    norm_num
  have htq : (t : ZMod q) = -3 := by
    have e : (t : ZMod q) + 3 = 0 := by
      norm_cast
      exact ZMod.natCast_self q
    exact eq_neg_of_add_eq_zero_left e
  have cast (m : ℕ) : (2 : ZMod m)^u = 2^r * (t : ZMod m)^b := by
    nth_rw 1 [show u = k*b+r from (Nat.div_add_mod u k).symm]
    unfold t
    push_cast
    rw [pow_add,pow_mul,mul_comm]
  have py : (Y : ZMod p) = -4 := by
    have e := nonres p hp (by omega)
    have hx := cast p
    rw [htp,show u = p/2+2 by omega,pow_add,e] at hx
    unfold Y
    push_cast
    rw [← hx]
    ring
  have qy : (-1 : ZMod q)^b * 2 * Y = -1 := by
    have e := nonres q hq (by omega)
    rw [show q/2 = u+1 by omega,pow_succ,cast q,htq,neg_eq_neg_one_mul (3 : ZMod q),mul_pow] at e
    unfold Y
    push_cast
    linear_combination e
  have crt := (Nat.coprime_primes hp hq).mpr (by change p ≠ q; omega)
  rcases Nat.even_or_odd b with hb|hb
  · left
    rw [hb.neg_one_pow] at qy
    apply window (a:=12) (Y:=Y) (c:=7*t+27) (M:=M) (by omega) (by omega) (by omega)
      (cop 12 (by decide) (by decide)) _ ((Nat.mul_le_mul_left _ (by omega : 7*t+27 ≤ 8*t)).trans hs)
    rw [hM]
    apply crt.mul_dvd_of_dvd_of_dvd
    · apply (ZMod.natCast_eq_zero_iff _ p).mp
      push_cast
      rw [htp, py]
      ring
    · apply (ZMod.natCast_eq_zero_iff _ q).mp
      push_cast
      rw [htq]
      linear_combination 6*qy
  · right
    rw [hb.neg_one_pow] at qy
    apply window (a:=4) (Y:=Y) (c:=3*t+7) (M:=M) (by omega) (by omega) (by omega)
      (cop 4 (by decide) (by decide)) _ ((Nat.mul_le_mul_left _ (by omega : 3*t+7 ≤ 8*t)).trans hs)
    rw [hM]
    apply crt.mul_dvd_of_dvd_of_dvd
    · apply (ZMod.natCast_eq_zero_iff _ p).mp
      push_cast
      rw [htp, py]
      ring
    · apply (ZMod.natCast_eq_zero_iff _ q).mp
      push_cast
      rw [htq]
      linear_combination -2*qy

theorem main : H1 → H2 → OMA.R_oeis_a220951_R1.H2 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  apply ((Set.finite_Iio (12 : ℕ)).union (h1.union h2)).subset
  rintro k ⟨he,hp,hq⟩
  rcases lt_or_ge k 12 with hk|hk
  · exact Or.inl hk
  · exact Or.inr (hit k hk he hp hq)

end OMA.R_oeis_a220951_R1_H2_R4
