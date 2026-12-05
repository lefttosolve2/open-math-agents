import OMAReductions.R_oeis_a361534_R1_H2_R1

-- Credit: @eltociear
/-! At the first term containing a prime divisor q, any smaller prime r
must already have occurred as a divisor: otherwise the chosen prime times r
would be a smaller unused multiple. At the next step q has frequency one
and is the greatest visible prime, so the next term is q itself. -/
namespace A361534Order

open OMA.S_oeis_a361534

private def Rule (a : ℕ → ℕ) : Prop := ∀ n : ℕ, ∃ p : ℕ,
  IsChosenPrime (a n) (a (n+1)) (a (n+2)) p ∧
  IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < n+3, a j ≠ v} (a (n+3))

private lemma divides_window {x y z p : ℕ} (h : 0 < divisibilityCount x y z p) :
    p ∣ x ∨ p ∣ y ∨ p ∣ z := by
  by_contra! hn
  simp [divisibilityCount, hn.1, hn.2.1, hn.2.2] at h

private lemma prime_of_dvd_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ∣ q) :
    p = q := ((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one

private lemma first_factor {a : ℕ → ℕ} (hrule : Rule a) {q n : ℕ} (hq : q.Prime)
    (hd : q ∣ a (n+3)) (hfresh : ∀ i < n+3, ¬ q ∣ a i) :
    ∃ p : ℕ, p.Prime ∧ (∃ i < n+3, p ∣ a i) ∧ a (n+3) = p*q ∧
      ∀ r : ℕ, r.Prime → r < q → ∃ i < n+3, r ∣ a i := by
  obtain ⟨p,hp,hmin⟩ := hrule n
  obtain ⟨hpprime,hpfreq,_⟩ := hp
  have before : ∃ i < n+3, p ∣ a i := by
    rcases divides_window hpfreq with h | h | h
    · exact ⟨n,by omega,h⟩
    · exact ⟨n+1,by omega,h⟩
    · exact ⟨n+2,by omega,h⟩
  have fresh_ne {r : ℕ} (hrf : ∀ i < n+3, ¬ r ∣ a i) : p ≠ r := by
    intro heq
    obtain ⟨i,hi,hdp⟩ := before
    exact hrf i hi (heq ▸ hdp)
  have candidate {r : ℕ} (hr : r.Prime) (hrf : ∀ i < n+3, ¬ r ∣ a i) :
      p*r ∈ {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < n+3, a j ≠ v} :=
    ⟨Nat.mul_pos hpprime.pos hr.pos, dvd_mul_right p r,
      fun j hj heq => hrf j hj (heq ▸ dvd_mul_left r p)⟩
  have hcop := (Nat.coprime_primes hpprime hq).mpr (fresh_ne hfresh)
  have hpq := hcop.mul_dvd_of_dvd_of_dvd hmin.1.2.1 hd
  have heq := le_antisymm (hmin.2 (candidate hq hfresh)) (Nat.le_of_dvd hmin.1.1 hpq)
  refine ⟨p,hpprime,before,heq,?_⟩
  intro r hr hrq
  by_contra! hn
  have hle := hmin.2 (candidate hr hn)
  rw [heq] at hle
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hrq hpprime.pos)) hle

private lemma first_index {a : ℕ → ℕ} {q j : ℕ} (h : q ∣ a j) :
    ∃ i ≤ j, q ∣ a i ∧ ∀ k < i, ¬q ∣ a k := by
  let hex : ∃ i, q ∣ a i := ⟨j,h⟩
  exact ⟨Nat.find hex, Nat.find_min' hex h, Nat.find_spec hex, fun _ => Nat.find_min hex⟩

private lemma smaller_seen {a : ℕ → ℕ} (h0 : a 0 = 1) (h1 : a 1 = 2) (h2 : a 2 = 3)
    (hrule : Rule a) {q p j : ℕ} (hq : q.Prime) (hp : p.Prime) (hpq : p < q)
    (hd : q ∣ a j) : ∃ i ≤ j, p ∣ a i := by
  obtain ⟨i,hij,hdiv,hfresh⟩ := first_index hd
  by_cases hsmall : i < 3
  · interval_cases i
    · exact (hq.not_dvd_one (h0 ▸ hdiv)).elim
    · have eq := prime_of_dvd_prime hq Nat.prime_two (h1 ▸ hdiv)
      have := hp.two_le
      omega
    · have eq := prime_of_dvd_prime hq Nat.prime_three (h2 ▸ hdiv)
      have : p = 2 := by have := hp.two_le; omega
      exact ⟨1,by omega,by simp [h1,this]⟩
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show 3 ≤ i by omega)
    have he : i = n+3 := by omega
    clear hn
    subst i
    obtain ⟨r,hr,hrq,hm,hs⟩ := first_factor hrule hq hdiv hfresh
    obtain ⟨k,hk,hdp⟩ := hs p hp hpq
    exact ⟨k,by omega,hdp⟩

private lemma first_then_prime {a : ℕ → ℕ} (h0 : a 0 = 1) (h1 : a 1 = 2) (h2 : a 2 = 3)
    (hrule : Rule a) {q n : ℕ} (hq : q.Prime) (hd : q ∣ a (n+3))
    (hfresh : ∀ i < n+3, ¬ q ∣ a i) : a (n+4) = q := by
  obtain ⟨p,hp,⟨i,hi,hpi⟩,heq,_⟩ := first_factor hrule hq hd hfresh
  have max_old {r i : ℕ} (hr : r.Prime) (hi : i < n+3) (hdi : r ∣ a i) : r < q := by
    by_contra! hn
    rcases hn.eq_or_lt with e | e
    · exact hfresh i hi (e ▸ hdi)
    · obtain ⟨j,hj,hjd⟩ := smaller_seen h0 h1 h2 hrule hr hq e hdi
      exact hfresh j (by omega) hjd
  have countQ : divisibilityCount (a (n+1)) (a (n+1+1)) (a (n+1+2)) q = 1 := by
    simp [divisibilityCount, hfresh (n+1) (by omega), hfresh (n+2) (by omega), hd]
  obtain ⟨r,hr,hmin⟩ := hrule (n+1)
  obtain ⟨hrp,hrpos,hrule'⟩ := hr
  have hrle : r ≤ q := by
    rcases divides_window hrpos with h | h | h
    · exact (max_old hrp (by omega) h).le
    · exact (max_old hrp (by omega) h).le
    · change r ∣ a (n+3) at h
      rw [heq] at h
      rcases hrp.dvd_mul.mp h with h | h
      · rw [prime_of_dvd_prime hrp hp h]
        exact (max_old hp hi hpi).le
      · exact (prime_of_dvd_prime hrp hq h).le
  have hqr : q ≤ r := by
    rcases hrule' q hq (by rw [countQ]; decide) with hlt | ⟨_,hle⟩
    · omega
    · exact hle
  have er := le_antisymm hrle hqr
  subst r
  have unused : ∀ i < n+4, a i ≠ q := by
    intro i hi e
    by_cases hk : i = n+3
    · subst i
      rw [heq] at e
      have := Nat.mul_lt_mul_of_pos_right hp.one_lt hq.pos
      omega
    · exact hfresh i (by omega) (e ▸ dvd_refl q)
  exact le_antisymm (hmin.2 ⟨hq.pos,dvd_refl _,unused⟩) (Nat.le_of_dvd hmin.1.1 hmin.1.2.1)

private lemma occurs_by {a : ℕ → ℕ} (h0 : a 0 = 1) (h1 : a 1 = 2) (h2 : a 2 = 3)
    (hrule : Rule a) {p j : ℕ} (hp : p.Prime) (hd : p ∣ a j) :
    ∃ i ≤ j+1, a i = p := by
  obtain ⟨i,hi,hdiv,hfresh⟩ := first_index hd
  by_cases hsmall : i < 3
  · interval_cases i
    · exact (hp.not_dvd_one (h0 ▸ hdiv)).elim
    · exact ⟨1,by omega,h1.trans (prime_of_dvd_prime hp Nat.prime_two (h1 ▸ hdiv)).symm⟩
    · exact ⟨2,by omega,h2.trans (prime_of_dvd_prime hp Nat.prime_three (h2 ▸ hdiv)).symm⟩
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show 3 ≤ i by omega)
    have he : i = n+3 := by omega
    clear hn
    subst i
    exact ⟨n+4,by omega,first_then_prime h0 h1 h2 hrule hp hdiv hfresh⟩

theorem increasing {a : ℕ → ℕ} (h0 : a 0 = 1) (h1 : a 1 = 2) (h2 : a 2 = 3)
    (hrule : Rule a) : ∀ i j : ℕ, i < j → (a i).Prime → (a j).Prime → a i < a j := by
  have distinct {i j : ℕ} (hij : i < j) : a i ≠ a j := by
    by_cases hj : j < 3
    · interval_cases j <;> interval_cases i <;> simp_all
    · obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 3 ≤ j by omega)
      have he : j = n+3 := by omega
      clear hn
      subst j
      obtain ⟨_,_,hs⟩ := hrule n
      exact hs.1.2.2 i hij
  have inj : Function.Injective a := fun i j h => by
    rcases lt_trichotomy i j with hlt | he | hlt
    · exact (distinct hlt h).elim
    · exact he
    · exact (distinct hlt h.symm).elim
  intro i j hij hp hq
  by_contra! hn
  have hlt : a j < a i := lt_of_le_of_ne hn (distinct hij).symm
  obtain ⟨k,hk,hd,hfresh⟩ := first_index (dvd_refl (a i))
  by_cases hsmall : k < 3
  · interval_cases k
    · exact hp.not_dvd_one (h0 ▸ hd)
    · have he := prime_of_dvd_prime hp Nat.prime_two (h1 ▸ hd)
      have := hq.two_le
      omega
    · have he := prime_of_dvd_prime hp Nat.prime_three (h2 ▸ hd)
      have hi : i = 2 := inj (he.trans h2.symm)
      have ej : a j = 2 := by have := hq.two_le; omega
      have : j = 1 := inj (ej.trans h1.symm)
      omega
  · obtain ⟨n,hn'⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k by omega)
    have he : k = n+3 := by omega
    clear hn'
    subst k
    obtain ⟨p,_,_,_,hs⟩ := first_factor hrule hp hd hfresh
    obtain ⟨k,hk,hdiv⟩ := hs (a j) hq hlt
    obtain ⟨v,hv,ev⟩ := occurs_by h0 h1 h2 hrule hq hdiv
    have e1 := inj (first_then_prime h0 h1 h2 hrule hp hd hfresh)
    have e2 := inj ev
    omega

end A361534Order

theorem OMA.solution : OMA.R_oeis_a361534_R1_H2_R1.H2 := by
  intro a h0 h1 h2 h
  exact A361534Order.increasing h0 h1 h2 h
