import OMAStatements.S_oeis_a293652
import Mathlib

/-!
# Bounded cofactor tests for the prime partition problem
-/
namespace OMA.R_oeis_a293652_R1

open OMA.S_oeis_a293652

private def weight (b : ℕ) : ℕ := b.primeFactorsList.sum

private theorem sum_le_product (l : List ℕ) (h : ∀ x ∈ l, 2 ≤ x) : l.sum ≤ l.prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    cases xs with
    | nil => simp
    | cons y ys =>
      have hy := h y (by simp)
      simp only [List.sum_cons, List.prod_cons] at ht ⊢
      have hsum : 2 ≤ y + ys.sum := by omega
      nlinarith [Nat.mul_le_mul_left x ht,
        Nat.zero_le ((x-2)*(y+ys.sum-2)), Nat.sub_add_cancel hx,
        Nat.sub_add_cancel hsum, Nat.mul_le_mul hx hsum]

-- Split at the first prefix reaching d. Its sum overshoots by less than M.
private theorem small_prefix (l : List ℕ) (d M : ℕ) (hd : 0 < d) (hn : d ≤ l.sum)
    (hl : ∀ x ∈ l, x < M) :
    ∃ u v : List ℕ, l = u ++ v ∧ d ≤ u.sum ∧ u.sum < d + M := by
  induction l generalizing d with
  | nil => simp at hn; omega
  | cons x xs ih =>
    have hx := hl x (by simp)
    by_cases hdx : d ≤ x
    · exact ⟨[x], xs, rfl, by simpa, by simp; omega⟩
    · have hn' : d-x ≤ xs.sum := by simp at hn; omega
      obtain ⟨u,v,huv,hu,hmu⟩ := ih (d-x) (by omega) hn' (fun y hy => hl y (by simp [hy]))
      exact ⟨x::u,v,by simp [huv],by simp; omega,by simp; omega⟩

private theorem bounded_product (l : List ℕ) (d : ℕ) (hd : 0 < d)
    (h3 : 3*d ≤ l.sum) (hl : ∀ x ∈ l, 2 ≤ x ∧ x ≤ l.sum-d) :
    d * (l.sum-d) ≤ l.prod := by
  suffices h : ∃ u v : List ℕ, u.sum+v.sum = l.sum ∧ u.prod*v.prod = l.prod ∧
      d ≤ u.sum ∧ d ≤ v.sum ∧ (∀ x ∈ u, 2 ≤ x) ∧ (∀ x ∈ v, 2 ≤ x) by
    obtain ⟨u,v,hs,hp,hu,hv,tu,tv⟩ := h
    have ha := Nat.sub_add_cancel hu
    have hb := Nat.sub_add_cancel hv
    have hdiff : l.sum-d = (u.sum-d) + (v.sum-d) + d := by omega
    rw [← hp, hdiff]
    apply le_trans _ (Nat.mul_le_mul (sum_le_product u tu) (sum_le_product v tv))
    nlinarith [Nat.zero_le ((u.sum-d)*(v.sum-d)),
      congrArg (fun n => n*((v.sum-d)+d)) ha,
      congrArg (fun n => u.sum*n) hb]
  by_cases h : ∃ x ∈ l, d ≤ x
  · obtain ⟨x,hx,hdx⟩ := h
    have hs := List.sum_erase hx
    have hp := List.prod_erase hx
    have hx' := hl x hx
    exact ⟨[x],l.erase x,by simpa using hs,by simpa using hp,by simpa,
      by omega,by simpa using hx'.1,fun y hy => (hl y (List.mem_of_mem_erase hy)).1⟩
  · push Not at h
    obtain ⟨u,v,rfl,hu,hu'⟩ := small_prefix l d d hd (by omega) h
    simp only [List.sum_append, List.prod_append] at h3 hl ⊢
    exact ⟨u,v,rfl,rfl,hu,by omega,fun x hx => (hl x (by simp [hx])).1,
      fun x hx => (hl x (by simp [hx])).1⟩

private theorem pair_sum {r b : ℕ} (hr : r.Prime) (hb : 1 < b) :
    weight (r*b) = r + weight b := by
  simpa [weight, Nat.primeFactorsList_prime hr] using
    (Nat.perm_primeFactorsList_mul hr.ne_zero (by omega : b ≠ 0)).sum_eq

private theorem candidate {r b p : ℕ} (hr : r.Prime) (hb : 1 < b)
    (hs : r + weight b = p) :
    1 < r*b ∧ ¬ (r*b).Prime ∧ (r*b).primeFactorsList.sum = p := by
  exact ⟨by nlinarith [hr.two_le], Nat.not_prime_mul hr.ne_one (by omega),
    (pair_sum hr hb).trans hs⟩

private theorem largest_pair {p m : ℕ} (hm : IsLeastComposite p m) :
    let r := m.primeFactors.sup id
    r.Prime ∧ ∃ b, 1 < b ∧ m = r*b ∧ r + weight b = p := by
  obtain ⟨hgt,hnp,hs⟩ := hm.1
  have hmem : m.primeFactors.sup id ∈ m.primeFactors := by
    obtain ⟨x,hx,ex⟩ := Finset.sup_mem_of_nonempty (f := id) (Nat.nonempty_primeFactors.mpr hgt)
    exact ex ▸ hx
  obtain ⟨hr,⟨b,he⟩,_⟩ := Nat.mem_primeFactors.mp hmem
  have hb : 1 < b := by
    by_contra! hb
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with h | h
    · rw [h, Nat.mul_zero] at he
      omega
    · rw [h,Nat.mul_one] at he
      exact hnp (he ▸ hr)
  exact ⟨hr,b,hb,he,by rw [← pair_sum hr hb, ← he]; exact hs⟩

-- If an admissible product lies below the stopping bound, some prime factor
-- of the least product must lie strictly inside the cutoff.
private theorem near {p m d v : ℕ} (hm : IsLeastComposite p m) (hd : 0 < d)
    (h3 : 3*d ≤ p) (hmv : m ≤ v) (hv : v < d*(p-d)) :
    p-d < m.primeFactors.sup id := by
  by_contra! h
  obtain ⟨hm1,_,hs⟩ := hm.1
  have aux := bounded_product m.primeFactorsList d hd (hs ▸ h3) (by
    intro x hx
    exact ⟨(Nat.prime_of_mem_primeFactorsList hx).two_le, by
      rw [hs]
      exact le_trans (Finset.le_sup (f := id) (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hx)) h⟩)
  rw [hs,Nat.prod_primeFactorsList (by omega)] at aux
  omega

-- Count the primes only in the short interval from the leading factor to p.
private def rank (p b : ℕ) : ℕ :=
  Nat.count (fun i => (p-weight b+i).Prime) (weight b)

private theorem rank_eq {p m b : ℕ} (h : m.primeFactors.sup id + weight b = p) :
    primeType p m = rank p b := by
  unfold primeType rank
  rw [← h, Nat.add_sub_cancel, Nat.count_add]
  omega

/-- Small inputs: a candidate, a stopping cutoff, and a bounded cofactor scan. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ 110419 →
  ∃ k d : ℕ, 1 < k ∧ weight k < p ∧ (p-weight k).Prime ∧
    (d = p ∨ (0 < d ∧ 3*d ≤ p ∧ (p-weight k)*k < d*(p-d))) ∧
    ∀ b : ℕ, 1 < b → b ≤ (p-weight k)*k / max 2 (p-d) →
      (p-weight b).Prime → (∀ q ∈ b.primeFactors, q ≤ p-weight b) →
      (p-weight b)*b ≤ (p-weight k)*k → rank p b ≤ 22

/-- Large inputs: scan cofactors in increasing order until a prime translate.
Only this first hit and the primes in its short interval need be tested. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 110419 < p → p ≤ 14000000000 →
  ∃ k : ℕ, 1 < k ∧ k ≤ 1835 ∧ (k+1)^2 < p ∧ weight k < p ∧ (p-weight k).Prime ∧
    (∀ j : ℕ, 1 < j → j < k → ¬ (p-weight j).Prime) ∧ rank p k ≤ 22

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a293652.main := by
  intro small large p m hp hp5 hm ht
  by_contra! hcap
  obtain ⟨hr,b,hb,hmul,hs⟩ := largest_pair hm
  let r := m.primeFactors.sup id
  have he : p-weight b = r := by dsimp [r]; omega
  have htype := rank_eq hs
  by_cases hsmall : p ≤ 110419
  · obtain ⟨k,d,hk,hw,hq,hd,hlocal⟩ := small p hp hp5 hsmall
    let v := (p-weight k)*k
    have hv : m ≤ v := hm.2 (candidate hq hk (by omega))
    have hbound : max 2 (p-d) ≤ r := by
      apply max_le hr.two_le
      rcases hd with rfl | ⟨hpos,h3,hcut⟩
      · omega
      · exact (near hm hpos h3 hv hcut).le
    have hdiv : b ≤ v / max 2 (p-d) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < max 2 (p-d))).mpr
      calc b * max 2 (p-d) ≤ r*b := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left b hbound
           _ = m := hmul.symm
           _ ≤ v := hv
    have hmax : ∀ q ∈ b.primeFactors, q ≤ p-weight b := by
      rw [he]
      intro q hq'
      have hdvd : b ∣ m := hmul ▸ dvd_mul_left b _
      have hgt := hm.1.1
      exact Finset.le_sup (f := id) (Nat.primeFactors_mono hdvd (by omega) hq')
    have := hlocal b hb hdiv (he ▸ hr) hmax (by rw [he]; exact hmul ▸ hv)
    omega
  · obtain ⟨k,hk,_,hsq,hw,hq,hfirst,hgood⟩ := large p hp (by omega) hcap
    have hv := hm.2 (candidate hq hk (by omega : p-weight k + weight k = p))
    have h3 : 3*(k+1) ≤ p := by nlinarith [Nat.zero_le ((k-2)^2)]
    have hsub := Nat.sub_add_cancel (show k+1 ≤ p by omega)
    have hcut : (p-weight k)*k < (k+1)*(p-(k+1)) := by
      have hh := congrArg (fun n => (k+1)*n) hsub
      have hu := Nat.mul_le_mul_right k (Nat.sub_le p (weight k))
      nlinarith
    have hnear := near hm (Nat.succ_pos k) h3 hv hcut
    have hbk : b ≤ k := by
      by_contra! hg
      have hh := Nat.mul_le_mul (show p-(k+1) ≤ r from hnear.le) hg
      rw [Nat.mul_comm (p-(k+1))] at hh
      change _ ≤ r*b at hh
      rw [← hmul] at hh
      exact (not_lt_of_ge (hh.trans hv)) hcut
    have hbk' : b = k := by
      by_contra h
      exact hfirst b hb (by omega) (he ▸ hr)
    subst k
    omega

end OMA.R_oeis_a293652_R1
