import OMAReductions.R_mo_439892_R1

-- Credit: @billylubanski
namespace OMA.R_mo_439892_R1_H2_R2
open Finset

/-- A lower sieve estimate. Count primes q with complement at least 2
that has no prime factor up to the cube root of N. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 6 = 5 → ¬ (p-4).Prime → 3000 < p →
    let N := p+1
    Nat.primeCounting N ^ 2 ≤
      ((range (N-1)).filter fun q => q.Prime ∧ N < (N-q).minFac^3).card * N.totient

/-- A bilinear upper estimate with the same normalization. Both factors
of the product are prime, ordered so that squares are counted only once. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 6 = 5 → ¬ (p-4).Prime → 3000 < p →
    let N := p+1
    (((range (N.sqrt+1)) ×ˢ (range N)).filter fun ab =>
      ab.1.Prime ∧ ab.2.Prime ∧ ab.1 ≤ ab.2 ∧ N < ab.1^3 ∧
      ab.1*ab.2 ≤ N-2 ∧ (N-ab.1*ab.2).Prime).card * N.totient <
      Nat.primeCounting N ^ 2

section

-- Adapted from the rough-number lemma below, retaining the canonical factors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a127329.R1.H1.R1.lean#L61-L82 (via LTS Wiki)
theorem quotient_prime {r : ℕ} (hr : 2 ≤ r) (hc : ¬ r.Prime) (hu : r < r.minFac^3) :
    (r / r.minFac).Prime := by
  let a := r.minFac
  let b := r / a
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have hab : a*b = r := Nat.mul_div_cancel' (Nat.minFac_dvd r)
  have hb : 2 ≤ b := ha.two_le.trans (Nat.minFac_le_div (by omega) hc)
  change b.Prime
  by_contra h
  have hbr : b ∣ r := ⟨a, hab.symm.trans (Nat.mul_comm _ _)⟩
  have hbp := Nat.minFac_prime (by omega : b ≠ 1)
  have ham : a ≤ b.minFac := Nat.minFac_le_of_dvd hbp.two_le ((Nat.minFac_dvd b).trans hbr)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < b) h
  have le : a^3 ≤ r := calc
    a^3 = a * a^2 := by ring
    _ ≤ a * b := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left ham 2).trans hs)
    _ = r := hab
  exact hu.not_ge le

theorem first_factor {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hle : a ≤ b) :
    (a*b).minFac = a := by
  have hp := Nat.minFac_prime (show a*b ≠ 1 by
    have := ha.two_le; have := hb.two_le; nlinarith)
  apply le_antisymm (Nat.minFac_le_of_dvd ha.two_le (dvd_mul_right _ _))
  rcases hp.dvd_mul.mp (Nat.minFac_dvd (a*b)) with h | h
  · exact ((ha.eq_one_or_self_of_dvd _ h).resolve_left hp.ne_one).ge
  · exact hle.trans ((hb.eq_one_or_self_of_dvd _ h).resolve_left hp.ne_one).ge

/-- Exact identity. The difference between the two counts is the number
of true prime pairs remaining in the sifted set. No asymptotic argument,
Goldbach assumption or residue restriction is used for this step. -/
theorem sifted_identity (N : ℕ) (hN : 2 ≤ N) :
    let S := (range (N-1)).filter fun q => q.Prime ∧ N < (N-q).minFac^3
    let T := ((range (N.sqrt+1)) ×ˢ (range N)).filter fun ab =>
      ab.1.Prime ∧ ab.2.Prime ∧ ab.1 ≤ ab.2 ∧ N < ab.1^3 ∧
      ab.1*ab.2 ≤ N-2 ∧ (N-ab.1*ab.2).Prime
    (S.filter fun q => (N-q).Prime).card + T.card = S.card := by
  intro S T
  have hbij : (S.filter fun q => ¬ (N-q).Prime).card = T.card := by
    apply card_nbij' (fun q => ((N-q).minFac,(N-q)/(N-q).minFac))
      (fun ab => N-ab.1*ab.2)
    · intro q hq
      simp only [S, mem_coe, mem_filter, mem_range] at hq
      obtain ⟨⟨hr, hq, hu⟩, hc⟩ := hq
      have hl : 2 ≤ N-q := by omega
      have ha := Nat.minFac_prime (by omega : N-q ≠ 1)
      have he := Nat.mul_div_cancel' (Nat.minFac_dvd (N-q))
      have hab := Nat.minFac_le_div (by omega : 0 < N-q) hc
      have hb := quotient_prime hl hc ((Nat.sub_le _ _).trans_lt hu)
      have hs : (N-q).minFac ≤ N.sqrt := Nat.le_sqrt.mpr
        ((Nat.mul_le_mul_left _ hab).trans (he.le.trans (Nat.sub_le _ _)))
      have hb' := (Nat.div_le_self (N-q) (N-q).minFac).trans_lt
        (show N-q < N by have := hq.two_le; omega)
      have hqq : N - (N-q) = q := by omega
      simp only [T, mem_coe, mem_filter, mem_product, mem_range]
      refine ⟨⟨by omega,hb'⟩, ha,hb,hab,hu,?_,?_⟩
      · have := hq.two_le; omega
      · rwa [he, hqq]
    · rintro ⟨a,b⟩ h
      simp only [T, mem_coe, mem_filter, mem_product, mem_range] at h
      obtain ⟨_,ha,hb,hle,hu,hn,hp⟩ := h
      have hab : 2 ≤ a*b := by have := ha.two_le; have := hb.two_le; nlinarith
      have hsub : N-(N-a*b) = a*b := by omega
      simp only [S, mem_coe, mem_filter, mem_range, hsub, first_factor ha hb hle]
      exact ⟨⟨by omega,hp,hu⟩, Nat.not_prime_mul ha.ne_one hb.ne_one⟩
    · intro q hq
      simp only [S, mem_coe, mem_filter, mem_range] at hq
      change N - (N-q).minFac * ((N-q)/(N-q).minFac) = q
      rw [Nat.mul_div_cancel' (Nat.minFac_dvd (N-q))]
      omega
    · rintro ⟨a,b⟩ h
      simp only [T, mem_coe, mem_filter, mem_product, mem_range] at h
      obtain ⟨_,ha,hb,hle,_,hn,_⟩ := h
      have hsub : N-(N-a*b) = a*b := by omega
      change ((N-(N-a*b)).minFac,(N-(N-a*b)) / (N-(N-a*b)).minFac) = (a,b)
      rw [hsub, first_factor ha hb hle, Nat.mul_div_right _ ha.pos]
  rw [← hbij, card_filter_add_card_filter_not]

/-- All multiples of six through 3000 have a representation with one
prime summand at most 41. The finite cases require no weak premise. -/
theorem small : ∀ j : Fin 500, ∃ q : Fin 42,
    q.val.Prime ∧ q.val < 6*(j.val+1) ∧ (6*(j.val+1)-q.val).Prime := by
  simp_rw [Nat.prime_def_minFac]
  decide +kernel

end

theorem main : H1 → H2 → OMA.R_mo_439892_R1.H2 := by
  intro lo hi _ p hp hm hc
  by_cases hs : p ≤ 3000
  · let j : Fin 500 := ⟨p/6, by omega⟩
    obtain ⟨q, hq, hlt, hr⟩ := small j
    have he : 6*(j.val+1) = p+1 := by change 6*(p/6+1) = p+1; omega
    rw [he] at hlt hr
    exact ⟨q.val,p+1-q.val,hq,hr,by omega⟩
  have hlt := (hi p hp hm hc (by omega)).trans_le (lo p hp hm hc (by omega))
  have hcard := Nat.lt_of_mul_lt_mul_right hlt
  have he := sifted_identity (p+1) (by omega)
  have pos {a b c : ℕ} (hlt : b < c) (eq : a+b = c) : 0 < a := by omega
  obtain ⟨q,hq⟩ := card_pos.mp (pos hcard he)
  obtain ⟨hS, hr⟩ := mem_filter.mp hq
  obtain ⟨hmem, hprime, _⟩ := mem_filter.mp hS
  have := mem_range.mp hmem
  exact ⟨q,p+1-q,hprime,hr,by omega⟩

end OMA.R_mo_439892_R1_H2_R2
