import OMAStatements.S_oeis_a327295

/-!
Ordowski's two questions in OEIS A327295 use different moduli.
For the Carmichael modulus defining the sequence we prove the
structural observation about the maximal exponent and the odd part,
and show that only exponents 2 and 4 occur. For the Euler modulus
of the formal problem every nonsquarefree case above 4 is excluded.
The remaining problem is Lehmer's. The branch divisible by 3 forces
a much more specific form of the multiplier and of all other primes.

See the OEIS entry and notes #545857, #792348 for the earlier work
on the Euler modulus. Credit: @tibbar213.
-/

namespace OMA.R_oeis_a327295_R1

open OMA.S_oeis_a327295 ArithmeticFunction Finset

/-- The branch with no prime factor below 5. -/
def H1 : Prop := ∀ n k : ℕ, 4 < n → Squarefree n → n.Coprime 6 →
  (∀ p ∈ n.primeFactors, n.Coprime (p-1)) → 2 ≤ k → k*n.totient + 1 ≠ n

/-- After stripping the factor 3, every other prime is 2 modulo 3,
and the multiplier of Euler's function is 1 modulo 3. -/
def H2 : Prop := ∀ u t : ℕ, 1 < u → Squarefree u → Odd u →
  (∀ p ∈ u.primeFactors, p%3 = 2) → 0 < t → (3*t+1)*(2*u.totient) + 1 ≠ 3*u

lemma exponent_pos {m p : ℕ} (h : p ∈ m.primeFactors) : 0 < m.factorization p := by
  obtain ⟨hp,hd,hm⟩ := Nat.mem_primeFactors.mp h
  exact Nat.pos_of_ne_zero (by simp [Nat.factorization_eq_zero_iff,hp,hd,hm])

lemma maximum {m : ℕ} (hm : 1 < m) :
    ∃ p ∈ m.primeFactors, e m = m.factorization p :=
  exists_mem_eq_sup _ (Nat.nonempty_primeFactors.mpr hm) _

lemma largest_eq_one {m : ℕ} (hm : 1 < m) : e m = 1 ↔ Squarefree m := by
  obtain ⟨p,hp,he⟩ := maximum hm
  have ht := exponent_pos hp
  rw [Nat.squarefree_iff_factorization_le_one (by omega : m ≠ 0)]
  constructor
  · intro h q
    by_cases hq : q ∈ m.primeFactors
    · exact (le_sup (f:=m.factorization) hq).trans h.le
    have hz : m.factorization q = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      simp only [Nat.mem_primeFactors] at hq
      tauto
    omega
  · intro h
    have := h p
    omega

lemma growOdd (p a : ℕ) (hp : 3 ≤ p) (h : 2 ≤ a) : a < p^(a-1) := by
  induction a, h using Nat.le_induction with
  | base => simpa
  | succ a ha ih =>
    rw [show a+1-1 = a-1+1 by omega,pow_succ]
    nlinarith

lemma growTwo (a : ℕ) (h : 5 ≤ a) : a < 2^(a-2) := by
  induction a, h using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [show a+1-2 = a-2+1 by omega,pow_succ]
    omega

/-- For odd p the p-part of the Carmichael modulus already supplies
the full power p^(a-1). -/
lemma repeated {m p a : ℕ} (h : m ≡ e m [MOD carmichael m])
    (hp : p.Prime) (h2 : p ≠ 2) (ha : 0 < a) (hd : p^a ∣ m) :
    p^(a-1) ∣ e m := by
  have hc := carmichael_dvd hd
  rw [carmichael_pow_of_prime_ne_two a hp h2,Nat.totient_prime_pow hp ha] at hc
  exact (h.dvd_iff ((dvd_mul_right _ _).trans hc)).mp
    ((pow_dvd_pow p (by omega : a-1 ≤ a)).trans hd)

lemma atTwo {m : ℕ} (hm : 1 < m) (he : 1 < e m)
    (h : m ≡ e m [MOD carmichael m]) :
    e m = m.factorization 2 ∧ (e m = 2 ∨ e m = 4) := by
  obtain ⟨p,hp,ha⟩ := maximum hm
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hd : p^(e m) ∣ m := by rw [ha]; exact Nat.ordProj_dvd _ _
  have h2 : p = 2 := by
    by_contra hf
    have hl := Nat.le_of_dvd (by omega : 0 < e m) (repeated h hpp hf (by omega) hd)
    exact (not_le.mpr (growOdd p (e m) (by have := hpp.two_le; omega) he)) hl
  subst p
  refine ⟨ha,?_⟩
  by_cases eq : e m = 2
  · exact .inl eq
  have hc := carmichael_dvd hd
  rw [carmichael_two_pow_of_ne_two eq] at hc
  have hv := (h.dvd_iff hc).mp ((pow_dvd_pow 2 (by omega : e m - 2 ≤ e m)).trans hd)
  have hl : e m < 5 := by
    by_contra! ht
    exact (not_le.mpr (growTwo _ ht)) (Nat.le_of_dvd (by omega) hv)
  by_cases hf : e m = 3
  · rw [hf] at hv; norm_num at hv
  omega

/-- The structural conjecture on nonsquarefree terms of A327295. -/
theorem knodel {m : ℕ} (hm : 1 < m) (he : 1 < e m)
    (h : m ≡ e m [MOD carmichael m]) :
    e m = m.factorization 2 ∧ (e m = 2 ∨ e m = 4) ∧
      Squarefree (m / 2^(e m)) ∧ Odd (m / 2^(e m)) := by
  obtain ⟨ha,ht⟩ := atTwo hm he h
  refine ⟨ha,ht,?_⟩
  rw [ha]
  have hn : m ≠ 0 := by omega
  have hx := Nat.ordCompl_pos 2 hn
  constructor
  · rw [Nat.squarefree_iff_factorization_le_one hx.ne']
    intro p
    rw [Nat.factorization_ordCompl]
    by_cases h2 : p = 2
    · subst p; simp
    rw [Finsupp.erase_ne h2]
    by_contra! hw
    have hp : p.Prime := by
      by_contra he
      have := (Nat.factorization_eq_zero_iff m p).mpr (.inl he)
      omega
    have hd := repeated h hp h2 (by omega : 0 < m.factorization p) (Nat.ordProj_dvd m p)
    have hv : p ∣ e m := (dvd_pow_self p (by omega : m.factorization p - 1 ≠ 0)).trans hd
    have hu : p ∣ 2^2 := by rcases ht with t|t <;> rw [t] at hv <;> first | exact hv | exact hv.trans (by decide)
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hu))
  · rw [← Nat.coprime_two_left,Nat.prime_two.coprime_iff_not_dvd]
    intro hd
    have hl := (Nat.prime_two.pow_dvd_iff_le_factorization (n:=m / 2^m.factorization 2)
      hx.ne' (k:=1)).mp (by simpa)
    simp [Nat.factorization_ordCompl] at hl


/-- A Korselt-style characterization for the actual sequence. In
particular this is also a sufficient test: no lambda evaluation is
needed after factoring m. -/
theorem lambda_iff {m : ℕ} (hm : 1 < m) (he : 1 < e m) :
    m ≡ e m [MOD carmichael m] ↔
      e m = m.factorization 2 ∧ (e m = 2 ∨ e m = 4) ∧
      Squarefree (m / 2^(e m)) ∧
      ∀ p ∈ m.primeFactors, p ≠ 2 → m ≡ e m [MOD p-1] := by
  constructor
  · intro h
    obtain ⟨ha,ht,hs,_⟩ := knodel hm he h
    refine ⟨ha,ht,hs,fun p hp h2 => ?_⟩
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd : carmichael (p^1) ∣ carmichael m :=
      carmichael_dvd (by rw [pow_one]; exact Nat.dvd_of_mem_primeFactors hp)
    rw [carmichael_pow_of_prime_ne_two 1 hpr h2,pow_one,Nat.totient_prime hpr] at hd
    exact h.of_dvd hd
  rintro ⟨ha,ht,hs,hp⟩
  have : NeZero m := ⟨by omega⟩
  have hd : 2^(e m) ∣ m := by rw [ha]; exact Nat.ordProj_dvd _ _
  have hl := (Nat.lt_two_pow_self (n:=e m)).le.trans (Nat.le_of_dvd (by omega : 0 < m) hd)
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' hl,carmichael_factorization]
  apply Finset.lcm_dvd
  intro p hpr
  by_cases h2 : p = 2
  · subst p
    rw [← ha]
    rcases ht with ht|ht
    · rw [ht] at hd ⊢
      rw [carmichael_two_pow_of_le_two (by decide)]
      exact Nat.dvd_sub (dvd_trans (by decide) hd) (by decide)
    · rw [ht] at hd ⊢
      rw [carmichael_two_pow_of_ne_two (by decide)]
      exact Nat.dvd_sub (dvd_trans (by decide) hd) (by decide)
  have hf := hs.natFactorization_le_one p
  rw [ha,Nat.factorization_ordCompl,Finsupp.erase_ne h2] at hf
  have hi := exponent_pos hpr
  have hq := Nat.prime_of_mem_primeFactors hpr
  rw [show m.factorization p = 1 by omega,carmichael_pow_of_prime_ne_two 1 hq h2,
    pow_one,Nat.totient_prime hq]
  exact (Nat.modEq_iff_dvd' hl).mp (hp p hpr h2).symm

/-- When the top exponent is 2 no odd divisor prime can be 1 mod 4.
For exponent 4 the analogous forbidden class is 1 mod 8. -/
theorem oddRestriction {m : ℕ} (hm : 1 < m) (he : 1 < e m)
    (h : m ≡ e m [MOD carmichael m]) {p : ℕ} (hp : p ∈ m.primeFactors) (hn : p ≠ 2) :
    (e m = 2 → p%4 = 3) ∧ (e m = 4 → p%8 ≠ 1) := by
  obtain ⟨ha,ht,_,hpr⟩ := (lambda_iff hm he).mp h
  have hc := hpr p hp hn
  have ho := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hn)
  have hd : 2^(e m) ∣ m := by rw [ha]; exact Nat.ordProj_dvd _ _
  constructor
  · intro h₂
    rw [h₂] at hc hd
    by_contra hw
    have h4 := (hc.dvd_iff (by omega : 4 ∣ p-1)).mp (show 4 ∣ m from hd)
    omega
  · intro h₄ hw
    rw [h₄] at hc hd
    have h8 := (hc.dvd_iff (by omega : 8 ∣ p-1)).mp (dvd_trans (by decide : 8 ∣ 2^4) hd)
    omega

/-- Replacing lambda by phi rules out every nonsquarefree solution above 4. -/
theorem euler {m : ℕ} (hm : 4 < m) (h : m ≡ e m [MOD m.totient]) : e m = 1 := by
  by_contra hn
  obtain ⟨p,hp,hmax⟩ := maximum (show 1 < m by omega)
  have hv := exponent_pos hp
  obtain ⟨ha,ht,_,ho⟩ := knodel (by omega : 1 < m) (by omega)
    (h.of_dvd (carmichael_dvd_totient m))
  have hd : 2^(e m) ∣ m := by rw [ha]; exact Nat.ordProj_dvd _ _
  rcases ht with he|he
  · rw [he] at hd ho h
    let u := m / 4
    have hm' : m = 4*u := (Nat.mul_div_cancel' (show 4 ∣ m from hd)).symm
    have hu : 2 < u := by change Odd u at ho; rw [Nat.odd_iff] at ho; omega
    have hco : Nat.Coprime 4 u := (Nat.coprime_two_left.mpr ho).pow_left 2
    have h4 : 4 ∣ m.totient := by
      rw [hm',Nat.totient_mul hco,show Nat.totient 4 = 2 by decide]
      exact Nat.mul_dvd_mul_left 2 (even_iff_two_dvd.mp (Nat.totient_even hu))
    have hbad : 4 ∣ 2 := (h.dvd_iff h4).mp hd
    omega
  · rw [he] at hd h
    have hv := Nat.totient_dvd_of_dvd hd
    rw [Nat.totient_prime_pow Nat.prime_two (by decide : 0 < 4)] at hv
    have hbad : 8 ∣ 4 := (h.dvd_iff (show 8 ∣ m.totient from hv)).mp
      (dvd_trans (by decide : 8 ∣ 2^4) hd)
    omega

lemma coprime_tot {m : ℕ} (hm : 0 < m) (h : m ≡ 1 [MOD m.totient]) :
    m.Coprime m.totient := by
  have hd := (Nat.modEq_iff_dvd' hm).mp h.symm
  exact Nat.Coprime.of_dvd_right hd ((Nat.coprime_self_sub_right hm).mpr (by simp))

/-- A square of a prime dividing m also makes that prime divide phi(m). -/
lemma lehmer_sq {m : ℕ} (hm : 0 < m) (h : m ≡ 1 [MOD m.totient]) : Squarefree m := by
  apply (Nat.squarefree_iff_factorization_le_one hm.ne').mpr
  intro p
  by_contra! he
  have hp : p.Prime := by
    by_contra hn
    have := (Nat.factorization_eq_zero_iff m p).mpr (.inl hn)
    omega
  have hd := (hp.pow_dvd_iff_le_factorization hm.ne' (k:=2)).mpr he
  have ht := Nat.totient_dvd_of_dvd hd
  rw [Nat.totient_prime_pow_succ hp 1,pow_one] at ht
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt
    ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd)
    ((dvd_mul_right _ _).trans ht) (coprime_tot hm h)

theorem equivalence {m : ℕ} (hm : 4 < m) :
    m ≡ e m [MOD m.totient] ↔ m ≡ 1 [MOD m.totient] := by
  constructor
  · intro h; rwa [euler hm h] at h
  · intro h
    rwa [(largest_eq_one (by omega : 1 < m)).mpr (lehmer_sq (by omega) h)]

lemma phi_mod_three {u : ℕ} (hu : 1 < u) (hs : Squarefree u)
    (h : ∀ p ∈ u.primeFactors, p%3 = 2) : u.totient ≡ 1 [MOD 3] := by
  have hh : u.totient = ∏ p ∈ u.primeFactors, (p-1) := by
    have e := Nat.totient_mul_prod_primeFactors u
    rw [Nat.prod_primeFactors_of_squarefree hs,mul_comm u] at e
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < u) e
  rw [hh]
  have e : ∀ p ∈ u.primeFactors, p-1 ≡ 1 [MOD 3] := by
    intro p hp
    have := h p hp
    unfold Nat.ModEq; omega
  simpa using Nat.ModEq.prod (g:=fun _ => 1) e

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a327295.main := by
  intro h₁ h₂ m hm hnp h
  have h' := (equivalence hm).mp h
  have hs := lehmer_sq (by omega) h'
  have hc := coprime_tot (by omega) h'
  have ho := hc.of_dvd_right (even_iff_two_dvd.mp (Nat.totient_even (by omega : 2 < m)))
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (by omega : 1 ≤ m)).mp h'.symm
  have hk2 : 2 ≤ k := by
    by_contra! hsmall
    interval_cases k
    · simp at hk; omega
    · apply hnp; apply (Nat.totient_eq_iff_prime (by omega)).mp
      simpa using hk.symm
  have hgap (p : ℕ) (hp : p.Prime) (hd : p ∣ m) : m.Coprime (p-1) := by
    rw [← Nat.totient_prime hp]
    exact hc.of_dvd_right (Nat.totient_dvd_of_dvd hd)
  have he : k * m.totient + 1 = m := by rw [mul_comm]; omega
  by_cases ht : 3 ∣ m
  · obtain ⟨u,rfl⟩ := ht
    have h3 : 3 ∣ 3*u := dvd_mul_right _ _
    have hu : 1 < u := by omega
    have du : u ∣ 3*u := dvd_mul_left _ _
    have su := Squarefree.squarefree_of_dvd du hs
    have cu : Nat.Coprime 3 u := by
      rw [Nat.prime_three.coprime_iff_not_dvd]
      intro hd
      have h9 : 3^2 ∣ 3*u := by rw [sq]; exact Nat.mul_dvd_mul_left 3 hd
      have := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : 3*u ≠ 0)).mp h9
      have := hs.natFactorization_le_one 3
      omega
    have hr : ∀ p ∈ u.primeFactors, p%3 = 2 := by
      intro p hp
      obtain ⟨hpr,hp',_⟩ := Nat.mem_primeFactors.mp hp
      have hn : ¬ 3 ∣ p := fun hd => (Nat.prime_three.coprime_iff_not_dvd.mp cu) (hd.trans hp')
      have hj : ¬ 3 ∣ p-1 := fun hd =>
        Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) h3 hd (hgap p hpr (hp'.trans du))
      omega
    have hv := phi_mod_three hu su hr
    rw [Nat.totient_mul cu,Nat.totient_prime Nat.prime_three] at he
    have hw := (Nat.ModEq.refl (k:ℕ) (n:=3)).mul ((Nat.ModEq.refl 2 (n:=3)).mul hv)
    have ht : k%3 = 1 := by unfold Nat.ModEq at hw; norm_num at he; omega
    exact h₂ u (k/3) hu su (Nat.coprime_two_right.mp (ho.of_dvd_left du)) hr
      (by omega) (by rw [show 3*(k/3)+1=k by omega]; exact he)
  · have h6 : m.Coprime 6 := ho.mul_right (Nat.prime_three.coprime_iff_not_dvd.mpr ht).symm
    exact h₁ m k hm hs h6 (fun p hp => hgap p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)) hk2 he

end OMA.R_oeis_a327295_R1
