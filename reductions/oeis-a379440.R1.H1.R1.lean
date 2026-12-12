import OMAReductions.R_oeis_a379440_R1

/-!
A term with prescribed valuations at two distinct primes can certify that
a much smaller number has already appeared. For exponents at least two,
both primes divide the preceding term. Deleting every other prime factor
therefore preserves admissibility. The greedy choice forces the divisor
to have appeared no later than the original term.

The remaining case has a prime of exponent one. Its supply of eligible
predecessors comes from the interior case by varying an auxiliary prime.
-/
namespace OMA.R_oeis_a379440_R1_H1_R1
open OMA.S_oeis_a379440

/-- The two prescribed valuations occur together. All other primes are unrestricted. -/
def H1 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
  ∀ e f : ℕ, 2 ≤ e → 2 ≤ f → ∃ k : ℕ,
    (a (k+3)).factorization p = e ∧ (a (k+3)).factorization q = f

/-- Varying the auxiliary prime in known predecessors forces a target with exponent one. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ e : ℕ, 1 ≤ e →
  (∀ r : ℕ, r.Prime → r ≠ p → r ≠ q → ∃ n, 1 ≤ n ∧ a n = p^(e+1)*r^2) →
  ∃ n, 1 ≤ n ∧ a n = p^e*q

lemma pair_fac {p q e f : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p^e*q^f).factorization = Finsupp.single p e + Finsupp.single q f := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    hp.factorization_pow,hq.factorization_pow]

lemma pair_adm {p q e f h : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (he : 0 < e) (hf : 0 < f) (hd : p ∣ h)
    (ep : ((e : ℤ)-h.factorization p).natAbs = 1)
    (eq : ((f : ℤ)-h.factorization q).natAbs = 1) : Adm h (p^e*q^f) := by
  refine ⟨Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _),?_,?_⟩
  · have d := Nat.dvd_gcd ((dvd_pow_self p he.ne').trans (dvd_mul_right (p^e) (q^f))) hd
    exact fun bad => hp.ne_one (Nat.dvd_one.mp (bad ▸ d))
  · intro z hz
    rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
      Nat.primeFactors_pow p he.ne',Nat.primeFactors_pow q hf.ne',hp.primeFactors,
      hq.primeFactors,Finset.mem_union,Finset.mem_singleton,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · simpa [pair_fac hp hq,hne,hne.symm] using ep
    · simpa [pair_fac hp hq,hne,hne.symm] using eq

/-- The auxiliary prime can always be chosen larger than the finite history. -/
private lemma least_list (L : List ℕ) (hh : 1 < L.headD 0) :
    IsLeast {x : ℕ | x ∉ L ∧ Adm (L.headD 0) x} (next L) := by
  let h := L.headD 0
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show h ≠ 1 by exact hh.ne')
  obtain ⟨q,hb,hq⟩ := Nat.exists_infinite_primes (L.sum+h+1)
  have hpos : 0 < h := by dsimp [h]; omega
  have pq : p ≠ q := by have := Nat.le_of_dvd hpos hd; omega
  have hqnd : ¬q ∣ h := fun h' => by have := Nat.le_of_dvd hpos h'; omega
  let e := h.factorization p+1
  have ad := pair_adm (e := e) (f := 1) hp hq pq (by omega) (by decide) hd
    (by simp [e]) (by simp [Nat.factorization_eq_zero_of_not_dvd hqnd])
  have fresh : p^e*q^1 ∉ L := by
    intro hm
    have small := List.single_le_sum (fun _ _ => Nat.zero_le _) _ hm
    have big := Nat.le_mul_of_pos_left q (pow_pos hp.pos e)
    simp only [pow_one] at small
    omega
  exact ⟨Nat.sInf_mem (show {x : ℕ | x ∉ L ∧ Adm (L.headD 0) x}.Nonempty from
    ⟨_,fresh,ad⟩), fun _ h => Nat.sInf_le h⟩

lemma least (k : ℕ) : IsLeast {x : ℕ | x ∉ terms k ∧ Adm ((terms k).headD 0) x}
    (next (terms k)) := by
  apply least_list
  induction k with
  | zero => decide
  | succ k ih =>
    have h := (least_list _ ih).1.2
    change 1 < next (terms k)
    by_contra! small
    have one : next (terms k)=1 := by have := h.1; omega
    exact h.2.1 (by rw [one]; simp)

lemma term_head (k : ℕ) : a (k+2) = (terms k).headD 0 := by
  cases k with
  | zero => rfl
  | succ k => simp [a]

lemma term_next (k : ℕ) : a (k+3) = next (terms k) := by
  exact term_head (k+1)

lemma occurred {m k : ℕ} (h : m ∈ terms k) : ∃ n, 1 ≤ n ∧ a n=m := by
  induction k with
  | zero =>
    rcases (show m=2 ∨ m=1 by simpa [terms] using h) with rfl|rfl
    · exact ⟨2,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
  | succ k ih =>
    rw [terms,List.mem_cons] at h
    rcases h with he|hm
    · exact ⟨k+3,by omega,(term_next k).trans he.symm⟩
    · exact ih hm

private lemma interior (h₁ : H1) {p q e f : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (he : 2 ≤ e) (hf : 2 ≤ f) : ∃ n, 1 ≤ n ∧ a n=p^e*q^f := by
  obtain ⟨k,ep,eq⟩ := h₁ p q hp hq hne e f he hf
  rw [term_next] at ep eq
  let x := next (terms k)
  let h := (terms k).headD 0
  have lx := least k
  have ax : Adm h x := lx.1.2
  have px : p^e ∣ x := (hp.pow_dvd_iff_le_factorization ax.1.ne').2 ep.ge
  have qx : q^f ∣ x := (hq.pow_dvd_iff_le_factorization ax.1.ne').2 eq.ge
  have pm := Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self p (by omega : e ≠ 0)).trans px,ax.1.ne'⟩
  have qm := Nat.mem_primeFactors.mpr ⟨hq,(dvd_pow_self q (by omega : f ≠ 0)).trans qx,ax.1.ne'⟩
  have dp := ax.2.2 p pm
  have dq := ax.2.2 q qm
  change x.factorization p = e at ep
  change x.factorization q = f at eq
  rw [ep] at dp
  rw [eq] at dq
  have hd : p ∣ h := by
    by_contra hnd
    rw [Nat.factorization_eq_zero_of_not_dvd hnd] at dp
    omega
  have adm := pair_adm hp hq hne (by omega : 0<e) (by omega : 0<f) hd dp dq
  by_cases hist : p^e*q^f ∈ terms k
  · exact occurred hist
  · have lower := Nat.le_of_dvd ax.1
        ((((Nat.coprime_primes hp hq).2 hne).pow_left e |>.pow_right f).mul_dvd_of_dvd_of_dvd px qx)
    exact ⟨k+3,by omega,(term_next k).trans (le_antisymm (lx.2 ⟨hist,adm⟩) lower)⟩

theorem main : H1 → H2 → OMA.R_oeis_a379440_R1.H1 := by
  intro h₁ h₂ m hm
  obtain ⟨p,q,hne,hpq⟩ := Finset.card_eq_two.mp hm
  have pm : p ∈ m.primeFactors := by simp [hpq]
  have qm : q ∈ m.primeFactors := by simp [hpq]
  obtain ⟨hp,pd,m0⟩ := Nat.mem_primeFactors.mp pm
  obtain ⟨hq,qd,_⟩ := Nat.mem_primeFactors.mp qm
  have ep := (hp.dvd_iff_one_le_factorization m0).1 pd
  have eq := (hq.dvd_iff_one_le_factorization m0).1 qd
  have fac := Nat.prod_primeFactors_pow_factorization m0
  rw [hpq,Finset.prod_insert (by simpa using hne),Finset.prod_singleton] at fac
  have boundary {s t : ℕ} (hs : s.Prime) (ht : t.Prime) (hne' : s ≠ t) (i : ℕ) (hi : 1 ≤ i) :
      ∃ n, 1 ≤ n ∧ a n=s^i*t :=
    h₂ s t hs ht hne' i hi (fun r hr hnr _ =>
      interior h₁ hs hr hnr.symm (by omega) (by decide))
  by_cases hq1 : m.factorization q = 1
  · rw [hq1,pow_one] at fac
    simpa only [← fac] using boundary hp hq hne _ ep
  by_cases hp1 : m.factorization p = 1
  · rw [hp1,pow_one] at fac
    rw [mul_comm] at fac
    simpa only [← fac] using boundary hq hp hne.symm _ eq
  exact fac ▸ interior h₁ hp hq hne (by omega) (by omega)

end OMA.R_oeis_a379440_R1_H1_R1
