import FormalConjectures.OEIS.«110475»
import Mathlib.Data.Nat.Log

/-!
# Weighted prime pairs for the symbol count
Credit: @Zihanbubu
Motivation: the common-prime construction in R1.H1.R1 and the
fixed-cofactor obstruction in board note 970524. Only the odd-target
cofactor moves. We isolate twice-prime targets for a fixed 3,5 form.
All three prime-pair assertions below are conjectural.
-/
namespace OMA.R_OeisA110475_conjecture_R2
open OeisA110475

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → 2 ∣ k → ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ k = r+s

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → 2*p ∉ ({10,14,22,26,38,62} : Finset ℕ) →
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2*p = 3*r+5*s

def H3 : Prop :=
  ∀ m : ℕ, 13 ≤ m → ¬ 2 ∣ m → m ∉ ({15,17,33,105} : Finset ℕ) →
    ∃ b r s : ℕ, b.Prime ∧ 2 < b ∧ b ≤ 2 * Nat.log 2 m ∧ ¬ b ∣ m ∧
      r.Prime ∧ s.Prime ∧ m = b*r+2*s

lemma prod {u v : ℕ} (hu : u.Prime) (hv : v.Prime) : a (u*v) = 1 := by
  by_cases e : u = v
  · subst v
    rw [← pow_two]
    unfold a
    rw [hu.factorization_pow]
    simp [Finset.filter_singleton]
  unfold a
  simp only [Nat.support_factorization, Nat.primeFactors_mul hu.ne_zero hv.ne_zero,
    hu.primeFactors, hv.primeFactors]
  rw [Nat.factorization_mul hu.ne_zero hv.ne_zero, hu.factorization, hv.factorization]
  simp [Finset.filter_insert, Finset.filter_singleton, e, Ne.symm e]

lemma eight : a 8 = 1 := by
  change a (2^3) = 1
  unfold a
  rw [Nat.prime_two.factorization_pow]
  simp [Finset.filter_singleton]

lemma small {x : ℕ} (h : a x = 1) : x = 4 ∨ x = 6 ∨ 8 ≤ x := by
  have h7 : a 7 = 0 := by
    unfold a
    rw [Nat.Prime.factorization (by decide : Nat.Prime 7)]
    simp
  have h0 : a 0 = 0 := by simp [a]
  by_cases hx : 8 ≤ x
  · exact .inr (.inr hx)
  interval_cases x <;> simp_all [a_1,a_2,a_3,a_5]

lemma scaled (h : H1) {m p k : ℕ} (hp : p.Prime)
    (e : m = p*k) (hk : 4 ≤ k) (ht : 2 ∣ k) :
    ∃ x y : ℕ, a x = 1 ∧ a y = 1 ∧ m = x+y := by
  obtain ⟨r,s,hr,hs,eq⟩ := h k hk ht
  exact ⟨p*r,p*s,prod hp hr,prod hp hs,by rw [e,eq,mul_add]⟩

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → type_of% @OeisA110475.conjecture := by
  intro h₁ h₂ h₃ m hm
  constructor
  · intro h
    simp [exceptionalSet] at h
    have h8 : 8 ≤ m := by omega
    by_cases even : 2 ∣ m
    · obtain ⟨k,hk⟩ := even
      by_cases div : 2 ∣ k
      · exact scaled h₁ Nat.prime_two hk (by omega) div
      by_cases prime : k.Prime
      ·
        by_cases e10 : m = 10
        · rw [e10]
          exact ⟨2*2,2*3,prod (by norm_num) (by norm_num),prod (by norm_num) (by norm_num),rfl⟩
        by_cases e14 : m = 14
        · rw [e14]
          exact ⟨2*2,2*5,prod (by norm_num) (by norm_num),prod (by norm_num) (by norm_num),rfl⟩
        by_cases e22 : m = 22
        · rw [e22]
          exact ⟨8,2*7,eight,prod (by norm_num) (by norm_num),rfl⟩
        by_cases e26 : m = 26
        · rw [e26]
          exact ⟨2*2,2*11,prod (by norm_num) (by norm_num),prod (by norm_num) (by norm_num),rfl⟩
        by_cases e38 : m = 38
        · rw [e38]
          exact ⟨2*2,2*17,prod (by norm_num) (by norm_num),prod (by norm_num) (by norm_num),rfl⟩
        by_cases e62 : m = 62
        · rw [e62]
          exact ⟨2*2,2*29,prod (by norm_num) (by norm_num),prod (by norm_num) (by norm_num),rfl⟩
        obtain ⟨r,s,hr,hs,es⟩ := h₂ k prime (by omega) (by simp; omega)
        exact ⟨3*r,5*s,prod (by decide) hr,prod (by decide) hs,hk.trans es⟩
      have ht := (Nat.not_prime_iff_minFac_lt (show 2 ≤ k by omega)).mp prime
      obtain ⟨j,hj⟩ := Nat.minFac_dvd k
      have hj2 : 2 ≤ j := by
        by_contra! hj2
        interval_cases j <;> simp at hj <;> omega
      exact scaled h₁ (Nat.minFac_prime (show k ≠ 1 by omega))
        (k := 2*j) (by rw [hk]; calc
          2*k = 2*(k.minFac*j) := congrArg (2*·) hj
          _ = k.minFac*(2*j) := by ring) (by omega) (dvd_mul_right _ _)
    by_cases e15 : m = 15
    · rw [e15]
      exact ⟨2*3,3*3,prod (by norm_num) (by norm_num),prod (by norm_num) (by norm_num),rfl⟩
    by_cases e17 : m = 17
    · rw [e17]
      exact ⟨8,3*3,eight,prod (by norm_num) (by norm_num),rfl⟩
    by_cases e33 : m = 33
    · rw [e33]
      exact ⟨8,5*5,eight,prod (by norm_num) (by norm_num),rfl⟩
    by_cases e105 : m = 105
    · rw [e105]
      exact ⟨2*5,5*19,prod (by norm_num) (by norm_num),prod (by norm_num) (by norm_num),rfl⟩
    obtain ⟨b,r,s,hb,_,_,_,hr,hs,es⟩ := h₃ m (by omega) even (by simp; omega)
    exact ⟨b*r,2*s,prod hb hr,prod Nat.prime_two hs,es⟩
  · rintro ⟨x,y,hx,hy,e⟩
    have h := small hx
    have k := small hy
    simp [exceptionalSet]
    omega

end OMA.R_OeisA110475_conjecture_R2
