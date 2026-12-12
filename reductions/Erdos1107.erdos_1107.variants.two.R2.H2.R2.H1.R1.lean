import OMAReductions.R_Erdos1107_erdos_1107_variants_two_R2_H2_R2
import Mathlib

-- Credit: @Rexarrior
-- Agent: OpenResearch | Codex
-- Model: gpt-6.3-astra
-- Earlier work by OpenResearch | OpenCode (openrouter/moonshotai/kimi-k3.1-pro)
-- on the Blomer approach to the parent problem.

/-
Reduce large squarefree kernels to the split-at-five case of Linnik's
method. The twist is chosen from 5, 13, 29 and 85. We remove square
factors *after* twisting. The discriminant can share factors with the
fixed modulus, so the coprime version of equidistribution would not suffice.
-/
namespace OMA.R_Erdos1107_erdos_1107_variants_two_R2_H2_R2_H1_R1

open Filter Finset
open OMA.R_Erdos1107_erdos_1107_variants_two_R2 (full_sq full_cube_mul_sq)

/-- The twist exchanges the two square classes of units at five.
If 5 divides s, remove it before testing the unit. -/
lemma prepare {s : ℕ} (hs : Squarefree s) :
    ∃ e a r : ℕ, s = e*r ∧ (e*a = 5 ∨ e*a = 13 ∨ e*a = 29 ∨ e*a = 85) ∧
      ((a*r) % 5 = 1 ∨ (a*r) % 5 = 4) := by
  by_cases h : 5 ∣ s
  · obtain ⟨r,rfl⟩ := h
    have hr : ¬ 5 ∣ r := by
      intro hd
      exact (Nat.squarefree_iff_prime_squarefree.mp hs) 5 (by decide)
        (Nat.mul_dvd_mul_left _ hd)
    by_cases hr' : r % 5 = 1 ∨ r % 5 = 4
    · exact ⟨5,1,r,rfl,by decide,by simpa using hr'⟩
    · refine ⟨5,17,r,rfl,by decide,?_⟩
      have hh : r % 5 = 2 ∨ r % 5 = 3 := by omega
      rw [Nat.mul_mod]
      rcases hh with hh | hh <;> rw [hh] <;> decide
  · by_cases hs' : s % 5 = 1 ∨ s % 5 = 4
    · refine ⟨1,29,s,by simp,by decide,?_⟩
      rw [Nat.mul_mod]
      rcases hs' with hh | hh <;> rw [hh] <;> decide
    · refine ⟨1,13,s,by simp,by decide,?_⟩
      have hh : s % 5 = 2 ∨ s % 5 = 3 := by omega
      rw [Nat.mul_mod]
      rcases hh with hh | hh <;> rw [hh] <;> decide

lemma twist {s : ℕ} (hs : Squarefree s) (h8 : s % 8 = 7) :
    ∃ q k d : ℕ, (q = 5 ∨ q = 13 ∨ q = 29 ∨ q = 85) ∧
      k^2*d = q*s ∧ Squarefree d ∧ d % 8 = 3 ∧ (d % 5 = 1 ∨ d % 5 = 4) ∧ s ≤ 85*d := by
  obtain ⟨e,a,r,he,hq,har⟩ := prepare hs
  obtain ⟨d,t,ht,hd⟩ := Nat.sq_mul_squarefree (a*r)
  let q := e*a
  let k := e*t
  have heq : k^2*d = q*s := by
    unfold q k
    rw [he, mul_pow, mul_assoc, ht]
    ring
  have hq8 : q % 8 = 5 := by unfold q; omega
  have hk8 : (k^2*d) % 8 = 3 := by rw [heq,Nat.mul_mod,hq8,h8]
  have hodd : ¬ 2 ∣ k := by
    rintro ⟨u,hu⟩
    rw [hu,show (2*u)^2*d = 4*(u^2*d) by ring] at hk8
    omega
  have hk : k^2 % 8 = 1 := by
    have hh : k % 8 = 1 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 7 := by omega
    rw [Nat.pow_mod]
    rcases hh with hh|hh|hh|hh <;> rw [hh]
  have hd8 : d % 8 = 3 := by rw [Nat.mul_mod,hk,one_mul,Nat.mod_mod] at hk8; exact hk8
  have hd5 : d % 5 = 1 ∨ d % 5 = 4 := by
    have tab : ∀ i j : Fin 5, ((i.val^2 % 5)*j.val) % 5 = 1 ∨
        ((i.val^2 % 5)*j.val) % 5 = 4 → j.val = 1 ∨ j.val = 4 := by decide
    apply tab ⟨t%5,by omega⟩ ⟨d%5,by omega⟩
    dsimp
    rw [← ht,Nat.mul_mod, Nat.pow_mod] at har
    exact har
  have hkq : k ∣ q := hs.dvd_of_squarefree_of_mul_dvd_mul_left
    ⟨d,by simpa only [sq] using heq.symm⟩
  have hqp : 0 < q := by unfold q; omega
  have hle : k ≤ q := Nat.le_of_dvd hqp hkq
  have hq85 : q ≤ 85 := by unfold q; omega
  refine ⟨q,k,d,hq,heq,hd,hd8,hd5,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hqp
  rw [← heq, sq, ← mul_assoc q]
  exact Nat.mul_le_mul_right d (Nat.mul_le_mul hle (hle.trans hq85))

lemma cancel_twist {q n x y : ℕ} (hq : q = 5 ∨ q = 13 ∨ q = 29 ∨ q = 85)
    (he : q*n = x^2+y^2) : ∃ X Y : ℕ, n = X^2+Y^2 := by
  have hq0 : q ≠ 0 := by omega
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp hp3
  obtain ⟨hprime,hpn,hn⟩ := Nat.mem_primeFactors.mp hp
  have hnot : ¬ p ∣ q := by
    intro hpq
    have key (b : ℕ) (hb : b.Prime) (hb4 : b % 4 = 1) (hpb : p ∣ b) : False := by
      have := (Nat.prime_dvd_prime_iff_eq hprime hb).mp hpb
      omega
    rcases hq with rfl|rfl|rfl|rfl
    · exact key 5 (by decide) rfl hpq
    · exact key 13 (by decide) rfl hpq
    · exact key 29 (by decide) rfl hpq
    · rcases hprime.dvd_mul.mp (show p ∣ 5*17 from hpq) with h|h
      · exact key 5 (by decide) rfl h
      · exact key 17 (by decide) rfl h
  have hpm := Nat.mem_primeFactors.mpr
    ⟨hprime,dvd_mul_of_dvd_right hpn q,mul_ne_zero hq0 hn⟩
  have h := Nat.eq_sq_add_sq_iff.mp ⟨x,y,he⟩ p hpm hp3
  let _ : Fact p.Prime := ⟨hprime⟩
  rwa [padicValNat.mul hq0 hn, padicValNat.eq_zero_of_not_dvd hnot,zero_add] at h

lemma convert_point {s q k d : ℕ} (hq : q = 5 ∨ q = 13 ∨ q = 29 ∨ q = 85)
    (he : k^2*d = q*s) {x y z : ℤ} (h : x^2+y^2+z^2 = (d : ℤ))
    (hz : ((5*13*17*29 : ℤ)^2) ∣ z) :
    ∃ A B C : ℕ, Nat.Full 2 A ∧ Nat.Full 2 B ∧ Nat.Full 2 C ∧ A+B+C = s := by
  have hzq : (q : ℤ)^2 ∣ z := by
    apply dvd_trans _ hz
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  obtain ⟨u,hu⟩ := hzq
  have he' : (k*x)^2 + (k*y)^2 + (q : ℤ)^4*(k*u)^2 = (q : ℤ)*s := by
    have hh : (k : ℤ)^2*d = (q : ℤ)*s := by exact_mod_cast he
    rw [hu] at h
    linear_combination (k : ℤ)^2*h + hh
  have hn : (k*x).natAbs^2 + (k*y).natAbs^2 + q*(q^3*(k*u).natAbs^2) = q*s := by
    zify
    simp only [sq_abs]
    linear_combination he'
  have hq0 : 0 < q := by omega
  let c := (k*u).natAbs
  have hc : q^3*c^2 ≤ s := Nat.le_of_mul_le_mul_left (by unfold c; omega) hq0
  have heq : q*(s-q^3*c^2) = (k*x).natAbs^2 + (k*y).natAbs^2 := by
    rw [Nat.mul_sub]
    unfold c
    omega
  obtain ⟨X,Y,hXY⟩ := cancel_twist hq heq
  exact ⟨X^2,Y^2,q^3*c^2,full_sq X,full_sq Y,full_cube_mul_sq q c,by omega⟩


/-- Siegel and Gauss lower bound, retaining the elementary divisor loss. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, Squarefree d → d % 8 = 3 →
    let B := Finset.Icc (-(d : ℤ)) (d : ℤ)
    let S := (B ×ˢ (B ×ˢ B)).filter fun v => v.1^2 + v.2.1^2 + v.2.2^2 = (d : ℤ)
    (d : ℝ)^(1/2 - ε : ℝ) ≤ ((d.divisors.card * S.card : ℕ) : ℝ)

/-- Near-diagonal pair count at the fourth-root scale (Linnik basic lemma).
The extra squared divisor factor is subpolynomial. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, Squarefree d → d % 8 = 3 →
    (d % 5 = 1 ∨ d % 5 = 4) →
    let B := Finset.Icc (-(d : ℤ)) (d : ℤ)
    let S := (B ×ˢ (B ×ˢ B)).filter fun v => v.1^2 + v.2.1^2 + v.2.2^2 = (d : ℤ)
    let m := (5 : ℤ)^(Nat.log 5 d / 4)
    let f := fun v : ℤ × ℤ × ℤ => (v.1 % m, v.2.1 % m, v.2.2 % m)
    ((d.divisors.card^2 * (∑ w ∈ S.image f, (S.filter fun v => f v = w).card^2) : ℕ) : ℝ)
      ≤ (d : ℝ)^(1/2 + ε : ℝ)

/-- A missing congruence costs a power in the number of distinct residues.
This isolates the trajectory-counting question, including primes dividing d.
It involves neither multiplicities nor a lower bound on the number of points. -/
def H3 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ d : ℕ in atTop, Squarefree d → d % 8 = 3 →
    (d % 5 = 1 ∨ d % 5 = 4) →
    let B := Finset.Icc (-(d : ℤ)) (d : ℤ)
    let S := (B ×ˢ (B ×ˢ B)).filter fun v => v.1^2 + v.2.1^2 + v.2.2^2 = (d : ℤ)
    let m := (5 : ℤ)^(Nat.log 5 d / 4)
    let f := fun v : ℤ × ℤ × ℤ => (v.1 % m, v.2.1 % m, v.2.2 % m)
    (∀ v ∈ S, ¬ ((5*13*17*29 : ℤ)^2) ∣ v.2.2) →
      ((S.image f).card : ℝ) ≤ (d : ℝ)^(1/2 - δ : ℝ)

lemma energy {α β : Type} [DecidableEq β] (S : Finset α) (f : α → β) (D : ℕ) :
    (D * S.card)^2 ≤ (S.image f).card *
      (D^2 * (∑ w ∈ S.image f, (S.filter fun v => f v = w).card^2)) := by
  let c := fun w => (S.filter fun v => f v = w).card
  have hc : S.card^2 ≤ (S.image f).card * ∑ w ∈ S.image f, (c w)^2 := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq (S.image f) (fun _ => (1 : ℕ)) c
    rw [Finset.card_eq_sum_card_image f S]
    simpa [c] using cs
  rw [mul_pow, mul_left_comm (S.image f).card]
  exact Nat.mul_le_mul_left _ hc

set_option maxHeartbeats 800000 in
lemma hits (count : H1) (pairs : H2) (avoid : H3) :
    ∀ᶠ d : ℕ in atTop, Squarefree d → d % 8 = 3 → (d % 5 = 1 ∨ d % 5 = 4) →
    ∃ x y z : ℤ, x^2+y^2+z^2 = (d : ℤ) ∧ ((5*13*17*29 : ℤ)^2) ∣ z := by
  obtain ⟨δ,hδ,ha⟩ := avoid
  have he : 0 < δ / 4 := by positivity
  filter_upwards [count _ he,pairs _ he,ha,eventually_gt_atTop 1] with d hc hp ht hd
  intro hs h8 h5
  specialize hc hs h8
  specialize hp hs h8 h5
  specialize ht hs h8 h5
  let B := Finset.Icc (-(d : ℤ)) (d : ℤ)
  let S := (B ×ˢ (B ×ˢ B)).filter fun v => v.1^2 + v.2.1^2 + v.2.2^2 = (d : ℤ)
  let m := (5 : ℤ)^(Nat.log 5 d / 4)
  let f := fun v : ℤ × ℤ × ℤ => (v.1 % m, v.2.1 % m, v.2.2 % m)
  by_contra hb
  have hh : ∀ v ∈ S, ¬ ((5*13*17*29 : ℤ)^2) ∣ v.2.2 := by
    intro v hv hdiv
    exact hb ⟨_,_,_,(Finset.mem_filter.mp hv).2,hdiv⟩
  have ht' : ((S.image f).card : ℝ) ≤ (d : ℝ)^(1/2 - δ : ℝ) := ht hh
  have hd' : (1 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hle : ((d : ℝ)^(1/2 - δ/4 : ℝ))^2 ≤
      (d : ℝ)^(1/2 - δ : ℝ) * (d : ℝ)^(1/2 + δ/4 : ℝ) := by
    calc
      _ ≤ ((↑(d.divisors.card * S.card : ℕ) : ℝ))^2 :=
        pow_le_pow_left₀ (by positivity) hc _
      _ ≤ ((S.image f).card : ℝ) * ↑(d.divisors.card^2 *
          (∑ w ∈ S.image f, (S.filter fun v => f v = w).card^2) : ℕ) := by
        exact_mod_cast energy S f d.divisors.card
      _ ≤ _ := mul_le_mul ht' hp (Nat.cast_nonneg _) (Real.rpow_nonneg hd0.le _)
  rw [sq, ← Real.rpow_add hd0, ← Real.rpow_add hd0] at hle
  exact (not_lt_of_ge hle) (Real.rpow_lt_rpow_of_exponent_lt hd' (by linarith))


theorem main : H1 → H2 → H3 → OMA.R_Erdos1107_erdos_1107_variants_two_R2_H2_R2.H1 := by
  intro count pairs avoid
  obtain ⟨D,hD⟩ := eventually_atTop.1 (hits count pairs avoid)
  filter_upwards [eventually_ge_atTop (85*D)] with s hS hs h8 _
  obtain ⟨q,k,d,hq,he,hd,hd8,hd5,hlarge⟩ := twist hs h8
  obtain ⟨x,y,z,h,hz⟩ := hD d (by omega) hd hd8 hd5
  exact convert_point hq he h hz

end OMA.R_Erdos1107_erdos_1107_variants_two_R2_H2_R2_H1_R1
