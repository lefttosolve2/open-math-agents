import OMAReductions.R_oeis_a339883_R1_H2_R2


open Finset
namespace TotientNineCertificate

open FourEqualTotients

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8690e791f79bbe0383c1ed9409c1a44fc93ba806/reductions/oeis-a339883.R2.H2.R1.lean#L37-L43 (via LTS Wiki)
private theorem three_dvd_totient_of_one_mod_three {n p : ℕ}
    (hp : p.Prime) (hmod : p % 3 = 1) (hd : p ∣ n) : 3 ∣ Nat.totient n := by
  have hpt : 3 ∣ Nat.totient p := by
    rw [Nat.totient_prime hp]
    have : 2 ≤ p := hp.two_le
    omega
  exact hpt.trans (Nat.totient_dvd_of_dvd hd)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8690e791f79bbe0383c1ed9409c1a44fc93ba806/reductions/oeis-a339883.R2.H2.R1.lean#L45-L58 (via LTS Wiki)
private theorem primes_two_mod_three_of_not_three_totient {n : ℕ} (h3 : ¬ 3 ∣ n)
    (ht : ¬ 3 ∣ Nat.totient n) :
    ¬ 3 ∣ n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p % 3 = 2 := by
  refine ⟨h3, fun p hp hpn => ?_⟩
  have hne3 : p ≠ 3 := fun he => h3 (he ▸ hpn)
  have hnz : p % 3 ≠ 0 := by
    intro hz
    have : 3 ∣ p := Nat.dvd_of_mod_eq_zero hz
    have : p = 3 := ((hp.eq_one_or_self_of_dvd 3 this).resolve_left (by decide)).symm
    exact hne3 this
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hmod with hmod | hmod
  · exact (ht (three_dvd_totient_of_one_mod_three hp hmod hpn)).elim
  · exact hmod

lemma factor_mod_nine {p : ℕ} (h : p%3=2) : p-1 ≡ 7*p^2 [MOD 9] := by
  calc
    p-1 ≡ p%9-1 [MOD 9] := by change _%9=_%9; omega
    _ ≡ 7*(p%9)^2 [MOD 9] := by
      have hh : p%9=2 ∨ p%9=5 ∨ p%9=8 := by omega
      rcases hh with hh | hh | hh <;> rw [hh] <;> decide
    _ ≡ 7*p^2 [MOD 9] := (Nat.ModEq.refl 7).mul ((Nat.mod_modEq p 9).pow 2)

lemma factor_products (s : Finset ℕ) (h : ∀ p ∈ s, p%3=2) :
    (∏ p ∈ s, p) ≡ 2^s.card [MOD 3] ∧
    (∏ p ∈ s, (p-1)) ≡ 7^s.card*(∏ p ∈ s, p)^2 [MOD 9] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a s ha ih =>
    have H := h a (mem_insert_self _ _)
    have ih' := ih (fun p hp => h p (mem_insert_of_mem hp))
    rw [prod_insert ha,prod_insert ha,card_insert_of_notMem ha,pow_succ',pow_succ',mul_pow]
    constructor
    · exact (show a ≡ 2 [MOD 3] from H).mul ih'.1
    · convert (factor_mod_nine H).mul ih'.2 using 1
      ring

/-- The factor left after dividing by the radical is retained, allowing repeated primes. -/
theorem cofactor_mod_nine {n : ℕ} (hn : ¬3∣n) (ht : ¬3∣n.totient) :
    let r := ∏ p ∈ n.primeFactors, p
    n.totient*(n/r) ≡ 7^n.primeFactors.card*n^2 [MOD 9] := by
  intro r
  have H := factor_products n.primeFactors fun p hp =>
    (primes_two_mod_three_of_not_three_totient hn ht).2 p
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have he : n/r*r=n := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n)
  have eqn : n.totient = (n/r) * ∏ p ∈ n.primeFactors, (p-1) := Nat.totient_eq_div_primeFactors_mul n
  rw [eqn]
  calc
    _ ≡ ((n/r) * (7^n.primeFactors.card*r^2))*(n/r) [MOD 9] :=
      ((Nat.ModEq.refl _).mul H.2).mul (Nat.ModEq.refl _)
    _ = 7^n.primeFactors.card*(n/r*r)^2 := by ring
    _ = _ := by rw [he]

lemma squarefree_mod_nine {n : ℕ} (hn : ¬3∣n) (ht : ¬3∣n.totient) (hs : Squarefree n) :
    n ≡ 2^n.primeFactors.card [MOD 3] ∧
    n.totient ≡ 7^n.primeFactors.card*n^2 [MOD 9] := by
  have H := factor_products n.primeFactors fun p hp =>
    (primes_two_mod_three_of_not_three_totient hn ht).2 p
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have h9 := cofactor_mod_nine hn ht
  dsimp only at h9
  rw [Nat.prod_primeFactors_of_squarefree hs] at H h9
  simpa [Nat.div_self (show 0<n by by_contra! h; exact hn (by omega))] using And.intro H.1 h9

lemma two_factors {n : ℕ} (hn : 1<n) (hc : ¬n.Prime) (hs : Squarefree n) :
    2 ≤ n.primeFactors.card := by
  have h := Nat.prod_primeFactors_of_squarefree hs
  by_contra! hk
  by_cases h0 : n.primeFactors.card=0
  · rw [card_eq_zero.mp h0] at h
    simp at h
    omega
  · obtain ⟨p,hp⟩ := card_eq_one.mp (show n.primeFactors.card=1 by omega)
    have hh : p ∈ n.primeFactors := hp ▸ mem_singleton_self _
    rw [hp,prod_singleton] at h
    exact hc (h ▸ Nat.prime_of_mem_primeFactors hh)

private theorem small_table : ∀ r v : Fin 9, r.val%3≠0 →
    ∃ j : Fin 3, ∀ k : Fin 7, 2≤k.val → (k.val<6 ∨ r.val%3=2) →
    ¬ ((r.val+6*j.val)%3=2^k.val%3 ∧
       v.val=(7^k.val*(r.val+6*j.val)^2)%9) := by decide

/-- If three consecutive arguments are squarefree, absence of the factor 3
forces at least six prime divisors in one argument (seven in residue class 2). -/
theorem many_factors {x V : ℕ} (hx : 1<x) (hn : ¬3∣x)
    (ht : ¬3∣V) (he : ∀ j : Fin 3, (x+6*j.val).totient=V)
    (hc : ∀ j : Fin 3, ¬(x+6*j.val).Prime)
    (hs : ∀ j : Fin 3, Squarefree (x+6*j.val)) :
    ∃ j : Fin 3, 6 ≤ (x+6*j.val).primeFactors.card ∧
      (x%3=2 → 7 ≤ (x+6*j.val).primeFactors.card) := by
  obtain ⟨j,hj⟩ := small_table ⟨x%9,by omega⟩ ⟨V%9,by omega⟩ (by dsimp; omega)
  refine ⟨j,?_⟩
  let n := x+6*j.val
  let k := n.primeFactors.card
  change 6 ≤ k ∧ (x%3=2 → 7≤k)
  by_contra! h
  have hk : k<7 := by omega
  have h2 : 2≤k := two_factors (by dsimp [n]; omega) (hc j) (hs j)
  have H := squarefree_mod_nine (n:=n) (by dsimp [n]; omega) (by rwa [he]) (hs j)
  apply hj ⟨k,hk⟩ h2 (by dsimp; omega)
  constructor
  · change (x%9+6*j.val)%3=2^k%3
    have hh : (x+6*j.val)%3=2^k%3 := H.1
    omega
  · change V%9=(7^k*(x%9+6*j.val)^2)%9
    have hh : n ≡ x%9+6*j.val [MOD 9] :=
      (Nat.mod_modEq x 9).symm.add (Nat.ModEq.refl _)
    have eq9 := H.2.trans ((Nat.ModEq.refl (7^k)).mul (hh.pow 2))
    rwa [show n.totient=V from he j] at eq9

end TotientNineCertificate

open TotientNineCertificate FourEqualTotients in
theorem OMA.solution : OMA.R_oeis_a339883_R1_H2_R2.H2 := by
  intro x h hn ht
  have hlarge := one_lt_start h
  constructor
  · intro j
    dsimp only
    refine ⟨composite_at h j,?_⟩
    rw [← totient_at h j]
    exact cofactor_mod_nine (by omega) (by rwa [totient_at h j])
  · intro b hs
    have shift (j : Fin 3) : x+6*b.val+6*j.val = x+6*(b.val+j.val) := by omega
    let index (j : Fin 3) : Fin 4 := ⟨b.val+j.val,by omega⟩
    have he (j : Fin 3) : (x+6*b.val+6*j.val).totient=x.totient := by
      rw [shift]
      exact totient_at h (index j)
    have hc (j : Fin 3) : ¬(x+6*b.val+6*j.val).Prime := by
      rw [shift]
      exact composite_at h (index j)
    obtain ⟨j,h6,h7⟩ := many_factors (by omega) (by omega) ht he hc hs
    exact ⟨j,h6,fun hh => h7 (by omega)⟩
