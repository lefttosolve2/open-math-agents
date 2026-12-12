import FormalConjectures.OEIS.«219023»

-- Reduction OeisA219023.conjecture_3.R2 of Primes $p < n$ with $n^2 - n + p$ and $n^2 + n - p$ prime — conjecture 3
-- Credit: @vovakirdan

/-!
# A one-sided sieve criterion for Sun's third conjecture

Keep primes p below n-1 whose two shifted values have no prime
factor at most floor(3(n+1)/4). For each remaining divisor d up to n
count the two sides *separately*, using only divisibility and size.
On a surviving row entry each composite side has just one divisor
in the tested band up to its square root, since three factors would
exceed the size bound.

The resulting sufficient first-moment test charges a joint failure
twice. The exact counting identity below shows the extra margin:
true witnesses must outnumber the simultaneous composite entries.
This is a sufficient criterion, not a claim that the margin is necessary.
-/

namespace OMA.R_OeisA219023_conjecture_3_R2
open Finset Nat

lemma rough_factors (x B : ℕ) (hx : 2 ≤ x) (hi : x < (B+1)^3)
    (hr : B < x.minFac) (hc : ¬ x.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ B < a ∧ a ≤ b ∧ x = a*b := by
  let a := x.minFac
  let b := x/a
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have he : a*b = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hab : a ≤ b := Nat.minFac_le_div (by omega) hc
  refine ⟨a,b,ha,?_,hr,hab,he.symm⟩
  by_contra hn
  have hb2 := ha.two_le.trans hab
  have hf := Nat.minFac_sq_le_self (show 0 < b by omega) hn
  have hd : b.minFac ∣ x :=
    (Nat.minFac_dvd b).trans (show b ∣ x from ⟨a,he.symm.trans (mul_comm a b)⟩)
  have hle : a ≤ b.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : b ≠ 1)).two_le hd
  have hba : B+1 ≤ a := hr
  have hs := (Nat.pow_le_pow_left (hba.trans hle) 2).trans hf
  have hh := Nat.mul_le_mul hs hba
  rw [← pow_succ, mul_comm b, he] at hh
  exact (not_le_of_gt hi) hh

lemma shell_card (x B n : ℕ) (hb : 1 ≤ B) (hx : 2 ≤ x)
    (hi : x < (B+1)^3) (hu : x < (n+1)^2) (hr : B < x.minFac) :
    ((Ioc B n).filter fun d => d^2 ≤ x ∧ d ∣ x).card = if x.Prime then 0 else 1 := by
  by_cases hp : x.Prime
  · rw [if_pos hp,Finset.card_eq_zero,eq_empty_iff_forall_notMem]
    intro d hd
    obtain ⟨h,hq,hdiv⟩ := mem_filter.mp hd
    obtain ⟨hl,_⟩ := mem_Ioc.mp h
    rcases (Nat.dvd_prime hp).mp hdiv with h1|heq
    · omega
    · subst d; nlinarith
  · rw [if_neg hp,card_eq_one]
    obtain ⟨a,b,ha,hb',hba,hab,he⟩ := rough_factors x B hx hi hr hp
    have hs : a^2 ≤ x := by rw [he,sq]; exact Nat.mul_le_mul_left _ hab
    have han : a ≤ n := by
      by_contra hn
      have hh := Nat.pow_le_pow_left (show n+1 ≤ a by omega) 2
      omega
    refine ⟨a,?_⟩
    ext d
    rw [mem_singleton,mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨hl,_⟩,hd,hdiv⟩
      obtain ⟨z,hz⟩ := hdiv
      have hz1 : 0 < z := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hz; omega)
      have hd' : d ≤ z := by
        rw [sq,hz] at hd
        exact Nat.le_of_mul_le_mul_left hd (by omega)
      have hax : a ∣ x := ⟨b,he⟩
      rw [hz] at hax
      rcases ha.dvd_mul.mp hax with had|haz
      · obtain ⟨k,hk⟩ := had
        have hkb := Nat.eq_of_mul_eq_mul_left ha.pos
          (show a*(k*z)=a*b by rw [← mul_assoc, ← hk, ← hz, he])
        have hdv : z ∣ b := ⟨k,hkb.symm.trans (mul_comm _ _)⟩
        rcases (Nat.dvd_prime hb').mp hdv with h1|hzb
        · omega
        · exact Nat.eq_of_mul_eq_mul_right hb'.pos (by rw [← he, hz, hzb])
      · obtain ⟨k,hk⟩ := haz
        have hdb : d ∣ b := by
          refine ⟨k,Nat.eq_of_mul_eq_mul_left ha.pos ?_⟩
          rw [← he,hz,hk]
          ring
        rcases (Nat.dvd_prime hb').mp hdb with h1|hdb'
        · omega
        · subst d
          have h := Nat.eq_of_mul_eq_mul_right hb'.pos
            (show z*b=a*b from (mul_comm _ _).trans (hz.symm.trans he))
          omega
    · rintro rfl
      exact ⟨⟨hba,han⟩,hs,⟨b,he⟩⟩

lemma sizes (n p : ℕ) (hn : 1828 < n) (hp : p < n) :
    let B := 3*(n+1)/4
    1 ≤ B ∧ 2 ≤ n^2-n-p ∧ n^2-n-p < (n+1)^2 ∧
    2 ≤ n^2+n+p ∧ n^2+n+p < (n+1)^2 ∧ (n+1)^2 < (B+1)^3 := by
  intro B
  have hs : 2*n+2 ≤ n^2 := by nlinarith
  have hu : (n+1)^2 = n^2+2*n+1 := by ring
  have h₁ : n+1 ≤ 2*(B+1) := by unfold B; omega
  have h₂ : 4 < B+1 := by unfold B; omega
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
  have hh := Nat.pow_le_pow_left h₁ 2
  have ht := Nat.mul_lt_mul_of_pos_right h₂ (show 0 < (B+1)^2 by positivity)
  nlinarith only [hh,ht]

lemma balance (n B : ℕ) (C : Finset ℕ) (L R : ℕ → ℕ)
    (hb : 1 ≤ B)
    (hs : ∀ p ∈ C, ∀ x ∈ ({L p,R p} : Finset ℕ),
      2 ≤ x ∧ x < (B+1)^3 ∧ x < (n+1)^2 ∧ B < x.minFac) :
    (∑ d ∈ Ioc B n, (((C.filter (fun p => d^2 ≤ L p ∧ d ∣ L p)).card) +
        ((C.filter (fun p => d^2 ≤ R p ∧ d ∣ R p)).card))) +
      (C.filter (fun p => (L p).Prime ∧ (R p).Prime)).card =
    C.card + (C.filter (fun p => ¬(L p).Prime ∧ ¬(R p).Prime)).card := by
  have key (p : ℕ) (hp : p ∈ C) (x : ℕ) (hx : x ∈ ({L p,R p} : Finset ℕ)) :
      (∑ d ∈ Ioc B n, if d^2 ≤ x ∧ d ∣ x then (1:ℕ) else 0) = if x.Prime then 0 else 1 := by
    obtain ⟨hl,hi,hu,hr⟩ := hs p hp x hx
    rw [← Finset.card_filter]
    exact shell_card x B n hb hl hi hu hr
  simp only [Finset.card_filter, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Ioc B n) (t := C),
      Finset.sum_comm (s := Ioc B n) (t := C),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hone : C.card = ∑ _p ∈ C, (1 : ℕ) := by simp
  conv_rhs => lhs; rw [hone]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [key p hp (L p) (by simp),key p hp (R p) (by simp)]
  by_cases hl : (L p).Prime <;> by_cases hr : (R p).Prime <;> simp [hl,hr]

/-- At least one prime shift survives the joint small-divisor sieve. -/
def H1 : Prop :=
  ∀ n : ℕ, 1828 < n →
    let B := 3*(n+1)/4
    ∃ p : ℕ, p.Prime ∧ p+1 < n ∧ B < (n^2-n-p).minFac ∧ B < (n^2+n+p).minFac

/-- The two separate sums over the remaining divisor band, with no
simultaneous primality test on the endpoints. -/
def H2 : Prop :=
  ∀ n : ℕ, 1828 < n →
    let B := 3*(n+1)/4
    let L := fun p : ℕ => n^2-n-p
    let R := fun p : ℕ => n^2+n+p
    let C := (range n).filter (fun p => p.Prime ∧ p+1 < n ∧ B < (L p).minFac ∧ B < (R p).minFac)
    C.Nonempty →
    (∑ d ∈ Ioc B n, ((C.filter (fun p => d^2 ≤ L p ∧ d ∣ L p)).card +
      (C.filter (fun p => d^2 ≤ R p ∧ d ∣ R p)).card)) < C.card

theorem main : H1 → H2 → type_of% @OeisA219023.conjecture_3 := by
  intro small mass n hn
  let B := 3*(n+1)/4
  let L := fun p : ℕ => n^2-n-p
  let R := fun p : ℕ => n^2+n+p
  let C := (range n).filter (fun p => p.Prime ∧ p+1 < n ∧ B < (L p).minFac ∧ B < (R p).minFac)
  have hc : C.Nonempty := by
    obtain ⟨p,hp,hle,hs⟩ := small n hn
    exact ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hle,hs⟩⟩
  have hm := mass n hn hc
  have hb : 1 ≤ B := by unfold B; omega
  have hs : ∀ p ∈ C, ∀ x ∈ ({L p,R p} : Finset ℕ),
      2 ≤ x ∧ x < (B+1)^3 ∧ x < (n+1)^2 ∧ B < x.minFac := by
    intro p hp x hx
    obtain ⟨hp',_,_,hl,hr⟩ := mem_filter.mp hp
    obtain ⟨_,ha,ha',hc,hc',hband⟩ := sizes n p hn (mem_range.mp hp')
    rcases (show x=L p ∨ x=R p by simpa using hx) with rfl|rfl
    · exact ⟨ha,lt_trans ha' hband,ha',hl⟩
    · exact ⟨hc,lt_trans hc' hband,hc',hr⟩
  have h := balance n B C L R hb hs
  have hpos : 0 < (C.filter (fun p => (L p).Prime ∧ (R p).Prime)).card := by
    change (∑ d ∈ Ioc B n, ((C.filter (fun p => d^2 ≤ L p ∧ d ∣ L p)).card +
      (C.filter (fun p => d^2 ≤ R p ∧ d ∣ R p)).card)) < C.card at hm
    omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hpos
  obtain ⟨hpc,hl,hr⟩ := mem_filter.mp hp
  obtain ⟨hrange,hprime,_⟩ := mem_filter.mp hpc
  exact ⟨p,hprime,mem_range.mp hrange,hl,hr⟩

end OMA.R_OeisA219023_conjecture_3_R2
