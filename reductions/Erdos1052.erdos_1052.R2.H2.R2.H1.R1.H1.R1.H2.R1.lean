import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H2
-- Credit: @joshuadc11
-- uses note #217739
-- uses note #227223

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ c : ℕ, 1 < c → Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K D : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let F := 2 ^ (2 ^ padicValNat 2 a) + 1
      let Q := (2 ^ a + 1) / F
      5 ≤ a → 4 ≤ S.card → K < S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      1 < Nat.divMaxPow a 2 → ¬ (Nat.divMaxPow a 2).Prime →
      (D + 1) ^ 2 ≤ Q →
      (∀ q ∈ S, q ∣ 2 ^ a + 1 → ¬ q ∣ a ∧ ¬ q ^ 2 ∣ 2 ^ a + 1) →
      (S.filter (fun q => D < q ∧ q ∣ Q ∧ ¬ q ∣ F)).card ≤ 1

def H2 : Prop :=
  ∀ c : ℕ, 1 < c → Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K D : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let F := 2 ^ (2 ^ padicValNat 2 a) + 1
      let Q := (2 ^ a + 1) / F
      5 ≤ a → 4 ≤ S.card → K < S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      (Nat.divMaxPow a 2).Prime → (D + 1) ^ 2 ≤ Q →
      ∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ →
        D < q₁ → D < q₂ → q₁ ∣ Q → q₂ ∣ Q → ¬ q₁ ∣ F → ¬ q₂ ∣ F →
        2 * a ∣ q₁ - 1 → 2 * a ∣ q₂ - 1 →
        ¬ q₁ ∣ a → ¬ q₂ ∣ a → ¬ q₁ ^ 2 ∣ Q → ¬ q₂ ^ 2 ∣ Q → q₁ * q₂ ∣ Q →
        False

-- Section 1. Telescoping and Mersenne leaf bounds for c = 1.

lemma B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

lemma B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

lemma tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2 * q + 1 ≤ q') →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (2 * q + 1) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) * ((((2 * q + 1 : ℕ) : ℚ) + 1) / (((2 * q + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((q : ℚ) + 1) / ((q : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

lemma mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

lemma two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

lemma exists_child_empty : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ p + 1) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → g p ≤ c) := by
  have key : ∀ p : ℕ, ∃ x : ℕ, x ∣ p + 1 ∧
      (x = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ p + 1) ∧
      (x ≠ 1 → x.Prime ∧ x ≠ 2) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → x ≤ c) := by
    intro p
    by_cases h : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∣ p + 1
    · classical
      refine ⟨Nat.find h, (Nat.find_spec h).2.2, fun h1 => ?_,
        fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1⟩,
        fun c hc hc2 hcd => Nat.find_min' h ⟨hc, hc2, hcd⟩⟩
      exact absurd (h1 ▸ (Nat.find_spec h).1) Nat.not_prime_one
    · refine ⟨1, one_dvd _, fun _ c hc hc2 hcd => h ⟨c, hc, hc2, hcd⟩,
        fun h1 => absurd rfl h1, fun c hc hc2 hcd => absurd ⟨c, hc, hc2, hcd⟩ h⟩
  exact ⟨fun p => (key p).choose, fun p => (key p).choose_spec⟩

lemma mersenne_bound (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q ≤ 2048 / 2047 := by
    have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 8191), q ∈ L ∧ 8191 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨h1, by omega⟩
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 8191), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 8191 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  rw [← hsplit]
  refine mul_le_mul hsmall htail ?_ ?_
  · exact Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  · obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity

-- Section 2. Empty-kernel balance equation and master inequality (c = 1).

lemma S_mem_one {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ (2 ^ m + 1) * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

lemma S_sq_one {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) :
    ¬ c * c ∣ (2 ^ m + 1) * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem_one hP E hc hc2 ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

lemma facts_one {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ P, ¬ c * c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 p hp hd
    exact S_mem_one hP E hc hc2
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hd
    exact S_mem_one hP E hc hc2 (hd.mul_right _)
  · intro c hc hc2 p hp p' hp' hd hd'
    by_contra hne
    apply S_sq_one hP E hc hc2
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hd p hp hd'
    apply S_sq_one hP E hc hc2
    exact mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))
  · intro c hc hc2 hd
    exact S_sq_one hP E hc hc2 (hd.mul_right _)
  · intro c hc hc2 p hp hd
    exact S_sq_one hP E hc hc2
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)

lemma S_abund_one {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * ∏ p ∈ P, p)
    {A : Finset ℕ} (hA : A ⊆ P) : ∏ p ∈ A, (p + 1) < 2 * ∏ p ∈ A, p := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  rw [← Finset.prod_sdiff hA, ← Finset.prod_sdiff hA (f := fun p => p)] at E
  have hle : ∏ p ∈ P \ A, p ≤ ∏ p ∈ P \ A, (p + 1) :=
    Finset.prod_le_prod' fun p _ => Nat.le_succ p
  have hYD : 0 < ∏ p ∈ P \ A, p :=
    Finset.prod_pos fun p hp => hpos p (Finset.mem_sdiff.mp hp).1
  by_contra hcon
  rw [not_lt] at hcon
  have hXA : 0 < ∏ p ∈ A, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have h1 : 2 ^ (m + 1) * ((∏ p ∈ P \ A, p) * ∏ p ∈ A, p) ≤
      2 ^ m * ((∏ p ∈ P \ A, (p + 1)) * ∏ p ∈ A, (p + 1)) := by
    rw [pow_succ]
    calc 2 ^ m * 2 * ((∏ p ∈ P \ A, p) * ∏ p ∈ A, p)
        = 2 ^ m * ((∏ p ∈ P \ A, p) * (2 * ∏ p ∈ A, p)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ A, (p + 1)) * ∏ p ∈ A, (p + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hle hcon)
  have h2 : 2 ^ m * ((∏ p ∈ P \ A, (p + 1)) * ∏ p ∈ A, (p + 1)) <
      (2 ^ m + 1) * ((∏ p ∈ P \ A, (p + 1)) * ∏ p ∈ A, (p + 1)) :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _)
      (Nat.mul_pos (lt_of_lt_of_le hYD hle) hXA)
  omega

lemma master_one {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * ∏ p ∈ P, p) (hm : 10 ≤ m)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hfin : 1025 / 1024 * (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -⟩ := facts_one hP E
  obtain ⟨g, hg⟩ := exists_child_empty
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ q + 1 := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hmleaves : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hP q (hLP q hq)).1) (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q hq), (hB q (hLP q hq)).2⟩) h1
    have hqP := hP q (hLP q hq)
    have hno := hleaf q hq
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    have hodd : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := by
      by_contra hne
      have hminp := Nat.minFac_prime hne
      have hmind := (Nat.minFac_dvd _).trans (Nat.ordCompl_dvd (q + 1) 2)
      have hmin2 : ((q + 1) / 2 ^ (q + 1).factorization 2).minFac ≠ 2 := by
        intro he
        have hmd := Nat.minFac_dvd ((q + 1) / 2 ^ (q + 1).factorization 2)
        rw [he] at hmd
        exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : q + 1 ≠ 0) hmd
      exact hno _ hminp hmin2 hmind
    rw [hodd, mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1025 / 1024 := by
    have h2 : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 10 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hC := mul_le_mul hT (hpath.trans hmleaves)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  linarith

-- Section 3. Cases for m ≥ 10 when c = 1.

lemma child_cases {N c : ℕ} (hN0 : N ≠ 0) (hN : 2 ∣ N) (hc : c.Prime) (hc2 : c ≠ 2)
    (hcN : c ∣ N) (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ N → c ≤ c') :
    (∃ i, N = c * 2 ^ i) ∨ 2 * c * c ≤ N := by
  obtain ⟨k, rfl⟩ := hcN
  have hk0 : k ≠ 0 := by rintro rfl; simp at hN0
  have hmul := Nat.ordProj_mul_ordCompl_eq_self k 2
  by_cases ho1 : k / 2 ^ k.factorization 2 = 1
  · left
    refine ⟨k.factorization 2, ?_⟩
    rw [ho1, mul_one] at hmul
    rw [hmul]
  · right
    have hq := Nat.minFac_prime ho1
    have hqo : (k / 2 ^ k.factorization 2).minFac ∣ k / 2 ^ k.factorization 2 := Nat.minFac_dvd _
    have hodd : ¬ 2 ∣ k / 2 ^ k.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hk0
    have hq2 : (k / 2 ^ k.factorization 2).minFac ≠ 2 := fun h => by
      have h' := hqo
      rw [h] at h'
      exact hodd h'
    have hok : k / 2 ^ k.factorization 2 ∣ k := Dvd.intro_left _ hmul
    have hopos : 0 < k / 2 ^ k.factorization 2 :=
      Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; exact hk0 hmul.symm
    have hcq : c ≤ (k / 2 ^ k.factorization 2).minFac :=
      hmin _ hq hq2 ((hqo.trans hok).mul_left c)
    have hco : c ≤ k / 2 ^ k.factorization 2 := hcq.trans (Nat.minFac_le hopos)
    have hcop2c : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
    have h2k : 2 ∣ k := (Nat.Coprime.dvd_mul_left hcop2c).mp hN
    have hcop : Nat.Coprime 2 (k / 2 ^ k.factorization 2) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h2o : 2 * (k / 2 ^ k.factorization 2) ≤ k :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2k hok)
    calc 2 * c * c = c * (2 * c) := by ring
      _ ≤ c * (2 * (k / 2 ^ k.factorization 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hco)
      _ ≤ c * k := Nat.mul_le_mul_left _ h2o

lemma R127 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → 127 ≤ c') : 32257 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  rcases child_cases (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 8 := by
      by_contra hcon
      have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

lemma R103 {p : ℕ} (hp : p.Prime) (hd : 103 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → 103 ≤ c') : 823 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  rcases child_cases (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 3 := by
      by_contra hcon
      have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

lemma R7 {p : ℕ} (hp : p.Prime) (h7 : 7 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1)
    (h13 : ¬ 13 ∣ p + 1) (h49 : ¬ 7 * 7 ∣ p + 1) (hne : p ≠ 13) : 223 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have h14 : 14 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := h14
  have hj16 : j < 16 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 14 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

lemma R13 {p : ℕ} (hp : p.Prime) (h13 : 13 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1)
    (h7 : ¬ 7 ∣ p + 1) (h11 : ¬ 11 ∣ p + 1) (h17 : ¬ 17 ∣ p + 1) (h43 : ¬ 43 ∣ p + 1)
    (h169 : ¬ 13 * 13 ∣ p + 1) (hne : p ≠ 103) : 1663 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have h26 : 26 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := h26
  have hj64 : j < 64 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 26 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

lemma exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

lemma not_dvd_fourth_11 (x : ℕ) : ¬ 11 ∣ x ^ 4 + 1 := by
  intro h
  have h' := (ZMod.natCast_eq_zero_iff (x ^ 4 + 1) 11).mpr h
  push_cast at h'
  exact (by decide : ∀ y : ZMod 11, y ^ 4 + 1 ≠ 0) _ h'

lemma not_dvd_fourth_23 (x : ℕ) : ¬ 23 ∣ x ^ 4 + 1 := by
  intro h
  have h' := (ZMod.natCast_eq_zero_iff (x ^ 4 + 1) 23).mpr h
  push_cast at h'
  exact (by decide : ∀ y : ZMod 23, y ^ 4 + 1 ≠ 0) _ h'

lemma not_dvd_fourth_5 (x : ℕ) : ¬ 5 ∣ x ^ 4 + 1 := by
  intro h
  have h' := (ZMod.natCast_eq_zero_iff (x ^ 4 + 1) 5).mpr h
  push_cast at h'
  exact (by decide : ∀ y : ZMod 5, y ^ 4 + 1 ≠ 0) _ h'

lemma step_ge {c t p : ℕ} {x y : ℚ} (ht : 2 ≤ t) (hpt : t ≤ p)
    (hx : x ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hy : (1 + 1 / (c : ℚ)) * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ≤ y) :
    (1 + 1 / (c : ℚ)) * x ≤ y :=
  (mul_le_mul_of_nonneg_left (hx.trans (B_anti ht hpt)) (by positivity)).trans hy

lemma case_top3_one {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (h3 : ∀ p ∈ P, ¬ 3 ∣ p + 1) : False := by
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 4 / 3 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 := by rw [hβ]; norm_num
  have b7 : β 7 = 4 / 3 := by rw [hβ]; norm_num
  have b31 : β 31 = 16 / 15 := by rw [hβ]; norm_num
  have b127 : β 127 = 64 / 63 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := fun c e3 => by
    rw [hβ, if_neg e3]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    rw [bd p e3]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_one hP E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3; exact absurd hd (h3 p hp)
    exact absurd (bd c e3) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

lemma case_odd_one {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (hodd : m % 2 = 1) : False := by
  obtain ⟨-, -, -, S3, -, -⟩ := facts_one hP E
  have h3d : 3 ∣ 2 ^ m + 1 := by
    have h := Odd.nat_add_dvd_pow_add_pow 2 1 (Nat.odd_iff.mpr hodd)
    simpa using h
  exact case_top3_one hP E hm (S3 3 (by norm_num) (by norm_num) h3d)

lemma case_zero_mod_four_one {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (h4 : m % 4 = 0) : False := by
  obtain ⟨S1, S5, S2, S3, -, S4b⟩ := facts_one hP E
  obtain ⟨k, rfl⟩ : ∃ k, m = k * 4 := ⟨m / 4, by omega⟩
  have hmod : (2 ^ (k * 4) + 1) % 3 = 2 := by
    rw [mul_comm, pow_mul, Nat.add_mod, Nat.pow_mod]; norm_num
  obtain ⟨p0, hp0, hp0d, hp03⟩ := exists_prime_mod3 _ hmod
  have hx : 2 ^ (k * 4) + 1 = (2 ^ k) ^ 4 + 1 := by rw [pow_mul]
  have hp02 : p0 ≠ 2 := by
    rintro rfl
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right (dvd_pow_self 2 (by omega))).mp hp0d
    omega
  have hp0P : p0 ∈ P := S5 p0 hp0 hp02 hp0d
  have h3d : 3 ∣ p0 + 1 := by omega
  have h3P : 3 ∈ P := S1 3 (by norm_num) (by norm_num) p0 hp0P h3d
  have hp029 : 29 ≤ p0 := by
    by_contra hlt
    have hlt' : p0 < 29 := by omega
    have h2le := hp0.two_le
    rw [hx] at hp0d
    interval_cases p0 <;> first
      | omega
      | (norm_num at hp0; done)
      | exact not_dvd_fourth_5 _ hp0d
      | exact not_dvd_fourth_11 _ hp0d
      | exact not_dvd_fourth_23 _ hp0d
      | exact S4b 3 (by norm_num) (by norm_num) 17 hp0P (by norm_num)
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 4 / 3 * (1 + 1 / (p0 : ℚ)) else
      if p = p0 then 1 + 1 / (p0 : ℚ) else ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hp0q : (29 : ℚ) ≤ p0 := by exact_mod_cast hp029
  have hinv0 : 0 < 1 / (p0 : ℚ) := by positivity
  have hinv : 1 / (p0 : ℚ) ≤ 1 / 29 := one_div_le_one_div_of_le (by norm_num) hp0q
  have hp0ne3 : p0 ≠ 3 := by omega
  have b3 : β 3 = 4 / 3 * (1 + 1 / (p0 : ℚ)) := by rw [hβ, if_pos rfl]
  have bp0 : β p0 = 1 + 1 / (p0 : ℚ) := by rw [hβ, if_neg hp0ne3, if_pos rfl]
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ p0 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := fun c e3 e0 => by
    rw [hβ, if_neg e3, if_neg e0]
  have b7 : β 7 = 4 / 3 := by rw [bd 7 (by norm_num) (by omega)]; norm_num
  have b31 : β 31 = 16 / 15 := by rw [bd 31 (by norm_num) (by omega)]; norm_num
  have b127 : β 127 = 64 / 63 := by rw [bd 127 (by norm_num) (by omega)]; norm_num
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3
      rw [b3]
      have e1 : (1 : ℚ) + 1 / ((3 : ℕ) : ℚ) = 4 / 3 := by norm_num
      have e2 : (((3 : ℕ) : ℚ) + 1) / (((3 : ℕ) : ℚ) - 1) = 2 := by norm_num
      rw [e1, e2]
      constructor <;> linarith
    by_cases e0 : p = p0
    · subst e0; rw [bp0]; exact ⟨le_refl _, one_add_le_B hp0.two_le⟩
    rw [bd p e3 e0]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_one hP E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = p0 := S2 3 (by norm_num) (by norm_num) p hp p0 hp0P hd h3d
      rw [b3, bp0]; norm_num
    by_cases e0 : c = p0
    · subst e0; exact absurd hd (S3 c hp0 hp02 hp0d p hp)
    exact absurd (bd c e3 e0) hne
  · rw [b3, b7, b31, b127]
    refine ⟨by linarith, by norm_num, by norm_num, by norm_num⟩
  · rw [b3, b7, b31, b127]
    linarith

lemma case3_pre_one {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * ∏ p ∈ P, p) (h4 : m % 4 = 2) :
    5 ∈ P ∧ 3 ∈ P ∧ (∀ p ∈ P, 3 ∣ p + 1 → p = 5) ∧ (∀ p ∈ P, ¬ 5 ∣ p + 1) := by
  obtain ⟨S1, S5, S2, S3, -, -⟩ := facts_one hP E
  have h5d : 5 ∣ 2 ^ m + 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k + 2 := ⟨m / 4, by omega⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]; norm_num
  have h5 : 5 ∈ P := S5 5 (by norm_num) (by norm_num) h5d
  have h3 : 3 ∈ P := S1 3 (by norm_num) (by norm_num) 5 h5 (by norm_num)
  exact ⟨h5, h3, fun p hp hd => S2 3 (by norm_num) (by norm_num) p hp 5 h5 hd (by norm_num),
    fun p hp => S3 5 (by norm_num) (by norm_num) h5d p hp⟩

lemma case3_ii_one {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (h4 : m % 4 = 2) (h13 : 13 ∉ P) : False := by
  obtain ⟨h5, h3, T3, T5⟩ := case3_pre_one hP E h4
  obtain ⟨S1, -, -, -, -, S4b⟩ := facts_one hP E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
      if p = 7 then 8 / 7 * (224 / 222) else if p = 127 then 128 / 127 * (32258 / 32256) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 222) := by rw [hβ]; norm_num
  have b31 : β 31 = 16 / 15 := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 127 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e127 => by rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    rw [bd p e3 e5 e7 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_one hP E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : c = 7
    · subst e7
      have hge : 223 ≤ p := R7 (hP p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) h; omega)
        (fun h => h13 (S1 13 (by norm_num) (by norm_num) p hp h))
        (S4b 7 (by norm_num) (by norm_num) p hp)
        (fun h => h13 (h ▸ hp))
      rw [b7]
      exact step_ge (t := 223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ p := R127 (hP p hp).1 hd (fun c' h1 h2 h3 => hmin c' h1 h2 h3)
      rw [b127]
      exact step_ge (t := 32257) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

lemma case3_iii_one {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (h4 : m % 4 = 2) (h7 : 7 ∈ P) (h13 : 13 ∈ P)
    (h103 : 103 ∉ P) : False := by
  obtain ⟨h5, h3, T3, T5⟩ := case3_pre_one hP E h4
  obtain ⟨S1, -, S2, -, -, S4b⟩ := facts_one hP E
  have h31 : 31 ∉ P := by
    intro h31
    have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h5
      · exact h7
      · exact h13
      · exact h31
    have h := S_abund_one hP E hsub
    revert h
    decide
  have h11 : 11 ∉ P := fun h => by
    have := T3 11 h (by norm_num)
    omega
  have h17 : 17 ∉ P := fun h => by
    have := T3 17 h (by norm_num)
    omega
  have h43 : 43 ∉ P := fun h => h11 (S1 11 (by norm_num) (by norm_num) 43 h (by norm_num))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
      if p = 7 then 8 / 7 * (14 / 13 * (1664 / 1662)) else
      if p = 13 then 14 / 13 * (1664 / 1662) else if p = 31 then 1 else
      if p = 127 then 128 / 127 * (32258 / 32256) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (1664 / 1662)) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (1664 / 1662) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 31 → c ≠ 127 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e13 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e31, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    rw [bd p e3 e5 e7 e13 e31 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_one hP E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) p hp 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      have hge : 1663 ≤ p := R13 (hP p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) h; omega)
        (fun h => by have := hmin 7 (by norm_num) (by norm_num) h; omega)
        (fun h => by have := hmin 11 (by norm_num) (by norm_num) h; omega)
        (fun h => h17 (S1 17 (by norm_num) (by norm_num) p hp h))
        (fun h => h43 (S1 43 (by norm_num) (by norm_num) p hp h))
        (S4b 13 (by norm_num) (by norm_num) p hp)
        (fun h => h103 (h ▸ hp))
      rw [b13]
      exact step_ge (t := 1663) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31; exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ p := R127 (hP p hp).1 hd (fun c' h1 h2 h3 => hmin c' h1 h2 h3)
      rw [b127]
      exact step_ge (t := 32257) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e13 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

lemma case3_iv_one {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (h4 : m % 4 = 2) (h7 : 7 ∈ P) (h13 : 13 ∈ P)
    (h103 : 103 ∈ P) : False := by
  obtain ⟨h5, h3, T3, T5⟩ := case3_pre_one hP E h4
  obtain ⟨-, -, S2, -, -, -⟩ := facts_one hP E
  have h31 : 31 ∉ P := by
    intro h31
    have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h5
      · exact h7
      · exact h13
      · exact h31
    have h := S_abund_one hP E hsub
    revert h
    decide
  have h127 : 127 ∉ P := by
    intro h127
    have hsub : ({3, 5, 7, 13, 103, 127} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h5
      · exact h7
      · exact h13
      · exact h103
      · exact h127
    have h := S_abund_one hP E hsub
    revert h
    decide
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
      if p = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (824 / 822))) else
      if p = 13 then 14 / 13 * (104 / 103 * (824 / 822)) else
      if p = 103 then 104 / 103 * (824 / 822) else if p = 31 then 1 else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (824 / 822))) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (104 / 103 * (824 / 822)) := by rw [hβ]; norm_num
  have b103 : β 103 = 104 / 103 * (824 / 822) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 103 → c ≠ 31 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e13 e103 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e31, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e103 : p = 103
    · subst e103; rw [b103]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e7 e13 e103 e31 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_one hP E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) p hp 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      obtain rfl : p = 103 := S2 13 (by norm_num) (by norm_num) p hp 103 h103 hd (by norm_num)
      rw [b13, b103]; norm_num
    by_cases e103 : c = 103
    · subst e103
      have hge : 823 ≤ p := R103 (hP p hp).1 hd (fun c' h1 h2 h3 => hmin c' h1 h2 h3)
      rw [b103]
      exact step_ge (t := 823) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31; exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127; exact absurd hc h127
    exact absurd (bd c e3 e5 e7 e13 e103 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

lemma big_one {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * ∏ p ∈ P, p)
    (hm : 10 ≤ m) : False := by
  have h : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases h with h | h | h | h
  · exact case_zero_mod_four_one hP E hm h
  · exact case_odd_one hP E hm (by omega)
  · by_cases h13 : 13 ∈ P
    · have h7 : 7 ∈ P := (facts_one hP E).1 7 (by norm_num) (by norm_num) 13 h13 (by norm_num)
      by_cases h103 : 103 ∈ P
      · exact case3_iv_one hP E hm h h7 h13 h103
      · exact case3_iii_one hP E hm h h7 h13 h103
    · exact case3_ii_one hP E hm h h13
  · exact case_odd_one hP E hm (by omega)

lemma c_eq_one_a_le_nine {a : ℕ} {S : Finset ℕ} (_ha : 5 ≤ a)
    (hprimes : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * 1)
    (hbal : (∏ q ∈ (2 ^ a * 1).primeFactors, (1 + q ^ (2 ^ a * 1).factorization q)) *
      (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * 1) * (∏ q ∈ S, q)) :
    a ≤ 9 := by
  by_contra hlt
  have ha10 : 10 ≤ a := by omega
  have hP : ∀ q ∈ S, q.Prime ∧ q ≠ 2 := by
    intro q hq
    refine ⟨(hprimes q hq).1, ?_⟩
    rintro rfl
    exact (hprimes 2 hq).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) 1)
  have hsplit := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1.split_core_sum (by omega : 0 < a) odd_one
  simp only [Nat.primeFactors_one, Finset.prod_empty, mul_one] at hsplit
  simp only [mul_one] at hbal
  rw [hsplit] at hbal
  have E : (2 ^ a + 1) * ∏ q ∈ S, (q + 1) = 2 ^ (a + 1) * ∏ q ∈ S, q := by
    have h1 : (1 + 2 ^ a) = 2 ^ a + 1 := Nat.add_comm _ _
    have h2 : ∏ q ∈ S, (1 + q) = ∏ q ∈ S, (q + 1) :=
      Finset.prod_congr rfl fun q _ => Nat.add_comm _ _
    have h3 : 2 * 2 ^ a = 2 ^ (a + 1) := by rw [pow_succ, mul_comm]
    rw [h1, h2, h3] at hbal
    exact hbal
  exact big_one hP E ha10

-- Section 4. Cofactor threshold (note #217739), SeedIndexGcd (note #227223), and order mod q.

lemma cofactorThreshold {S : Finset ℕ} {D m : ℕ} {P : ℕ → Prop}
    [DecidablePred P] (prime : ∀ q ∈ S, Nat.Prime q)
    (pos : 0 < m) (small : m < (D + 1) ^ 2) :
    (S.filter (fun q => D < q ∧ q ∣ m ∧ P q)).card ≤ 1 := by
  by_contra! two
  obtain ⟨p, hp, q, hq, ne⟩ := Finset.one_lt_card.mp two
  obtain ⟨ps, dp, pm, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨qs, dq, qm, _⟩ := Finset.mem_filter.mp hq
  have h := Nat.le_of_dvd pos
    (((Nat.coprime_primes (prime p ps) (prime q qs)).mpr ne).mul_dvd_of_dvd_of_dvd pm qm)
  have h' := Nat.mul_le_mul (Nat.succ_le_of_lt dp) (Nat.succ_le_of_lt dq)
  rw [pow_two] at small
  exact (not_lt_of_ge (h'.trans h)) small

lemma square_of_common_prime {a p : ℕ} (hp : p.Prime) (ha : 0 < a)
    (pa : p ∣ a) (ps : p ∣ 2 ^ a + 1) : p ^ 2 ∣ 2 ^ a + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have p2 := ((even_two.pow_of_ne_zero ha.ne').add_one).ne_two_of_dvd_nat ps
  have oddp := hp.odd_of_ne_two p2
  obtain ⟨b, ab⟩ := pa
  let x := 2 ^ b
  have pw : 2 ^ a = x ^ p := by dsimp [x]; rw [← pow_mul, ab, mul_comm p b]
  rw [pw] at ps ⊢
  have base : p ∣ x + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr ps
    push_cast at h ⊢
    rwa [ZMod.pow_card] at h
  have unit : ¬ p ∣ x := by
    intro hx
    exact hp.not_dvd_one (by simpa using Nat.dvd_sub base hx)
  have vl := padicValNat.pow_add_pow (p := p) (x := x) (y := 1) oddp base unit oddp
  rw [one_pow] at vl
  apply (padicValNat_dvd_iff_le (by positivity : x ^ p + 1 ≠ 0)).mpr
  have := one_le_padicValNat_of_dvd (by positivity : x + 1 ≠ 0) base
  have := one_le_padicValNat_of_dvd hp.ne_zero (dvd_refl p)
  omega

lemma gcd_dvd_core (m : ℕ) {a c : ℕ} {S : Finset ℕ} (ha : 0 < a)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ c) (seed : 2 ^ a + 1 ∣ c * (∏ p ∈ S, p)) :
    (2 ^ a + 1).gcd (a ^ m) ∣ c := by
  have free : ((2 ^ a + 1).gcd (a ^ m)).Coprime (∏ p ∈ S, p) := by
    apply Nat.Coprime.prod_right
    intro p mem
    obtain ⟨hp, pc⟩ := hs p mem
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    have both := Nat.dvd_gcd_iff.mp hd
    have dd := (square_of_common_prime hp ha (hp.dvd_of_dvd_pow both.2) both.1).trans seed
    have dp := ((hp.coprime_iff_not_dvd.mpr pc).pow_left 2).dvd_of_dvd_mul_left dd
    rw [← Finset.mul_prod_erase S (fun n : ℕ => n) mem, pow_two] at dp
    have d : p ∣ ∏ q ∈ S.erase p, q := Nat.dvd_of_mul_dvd_mul_left hp.pos dp
    obtain ⟨r, rm, pr⟩ := hp.prime.exists_mem_finset_dvd d
    obtain ⟨ne, rs⟩ := Finset.mem_erase.mp rm
    exact ne (((Nat.dvd_prime (hs r rs).1).mp pr).resolve_left hp.ne_one).symm
  exact free.dvd_of_dvd_mul_right ((Nat.gcd_dvd_left _ _).trans seed)

lemma not_dvd_a_and_not_sq_dvd {a c : ℕ} {S : Finset ℕ} (ha : 0 < a)
    (hs : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ c) (seed : 2 ^ a + 1 ∣ c * ∏ q ∈ S, q) :
    ∀ q ∈ S, q ∣ 2 ^ a + 1 → ¬ q ∣ a ∧ ¬ q ^ 2 ∣ 2 ^ a + 1 := by
  intro q hq hqd
  obtain ⟨hqp, hqc⟩ := hs q hq
  have not_sq : ¬ q ^ 2 ∣ 2 ^ a + 1 := by
    intro hsq
    have dd := hsq.trans seed
    have dp := ((hqp.coprime_iff_not_dvd.mpr hqc).pow_left 2).dvd_of_dvd_mul_left dd
    rw [← Finset.mul_prod_erase S (fun n : ℕ => n) hq, pow_two] at dp
    have d : q ∣ ∏ r ∈ S.erase q, r := Nat.dvd_of_mul_dvd_mul_left hqp.pos dp
    obtain ⟨r, rm, pr⟩ := hqp.prime.exists_mem_finset_dvd d
    obtain ⟨hne, rs⟩ := Finset.mem_erase.mp rm
    exact hne (((Nat.dvd_prime (hs r rs).1).mp pr).resolve_left hqp.ne_one).symm
  refine ⟨fun hqa => not_sq (square_of_common_prime hqp ha hqa hqd), not_sq⟩

lemma two_mul_a_dvd_sub_one {a q : ℕ} (ha : 0 < a) (ht : (Nat.divMaxPow a 2).Prime)
    (hq : q.Prime) (hqQ : q ∣ (2 ^ a + 1) / (2 ^ (2 ^ padicValNat 2 a) + 1))
    (hqF : ¬ q ∣ 2 ^ (2 ^ padicValNat 2 a) + 1) : 2 * a ∣ q - 1 := by
  let k := padicValNat 2 a
  let t := Nat.divMaxPow a 2
  have hat : 2 ^ k * t = a := Nat.pow_padicValNat_mul_divMaxPow 2 a
  have htodd : Odd t := by
    apply Nat.not_even_iff_odd.mp
    intro hev
    exact Nat.not_dvd_divMaxPow (by decide : 1 < 2) ha.ne' (even_iff_two_dvd.mp hev)
  have htne2 : t ≠ 2 := fun he => by rw [he] at htodd; revert htodd; decide
  have hQ_dvd : (2 ^ a + 1) / (2 ^ (2 ^ k) + 1) ∣ 2 ^ a + 1 :=
    ⟨2 ^ (2 ^ k) + 1, (Nat.div_mul_cancel (OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1.base_seed_dvd ha)).symm⟩
  have hqs : q ∣ 2 ^ a + 1 := hqQ.trans hQ_dvd
  have hq2 : q ≠ 2 := ((even_two.pow_of_ne_zero ha.ne').add_one).ne_two_of_dvd_nat hqs
  let : Fact q.Prime := ⟨hq⟩
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h2q : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    exact hq2 ((Nat.dvd_prime Nat.prime_two).mp h2q |>.resolve_left hq.ne_one)
  have hxa : (2 : ZMod q) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqs
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hx2a : (2 : ZMod q) ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, hxa]
    norm_num
  have hneg1 : (-1 : ZMod q) ≠ 1 := by
    intro heq
    have h20 : (2 : ZMod q) = 0 := by
      calc (2 : ZMod q) = 1 - (-1) := by norm_num
        _ = 1 - 1 := by rw [heq]
        _ = 0 := sub_self 1
    exact h2ne0 h20
  let d := orderOf (2 : ZMod q)
  have hd_dvd_2a : d ∣ 2 * a := orderOf_dvd_iff_pow_eq_one.mpr hx2a
  have hd_ndvd_a : ¬ d ∣ a := by
    intro hdvd
    have h1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
    rw [hxa] at h1
    exact hneg1 h1
  have htdvd : t ∣ d := by
    by_contra hnt
    have hcop_dt : Nat.Coprime d t := (ht.coprime_iff_not_dvd.mpr hnt).symm
    have hd_dvd_pow : d ∣ 2 ^ (k + 1) := by
      have h' : d ∣ t * 2 ^ (k + 1) := by
        calc d ∣ 2 * a := hd_dvd_2a
          _ = 2 * (2 ^ k * t) := by rw [hat]
          _ = t * 2 ^ (k + 1) := by rw [pow_succ]; ring
      exact hcop_dt.dvd_of_dvd_mul_left h'
    obtain ⟨j, hjle, hdj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd_dvd_pow
    have hj_eq : j = k + 1 := by
      by_contra hjne
      have hjlek : j ≤ k := by omega
      have hd_dvd_2k : d ∣ 2 ^ k := by
        rw [hdj]
        exact Nat.pow_dvd_pow 2 hjlek
      exact hd_ndvd_a (hd_dvd_2k.trans ⟨t, hat.symm⟩)
    have hd_eq : d = 2 ^ (k + 1) := hdj.trans (congrArg (2 ^ ·) hj_eq)
    have hsq : ((2 : ZMod q) ^ (2 ^ k)) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_succ, ← hd_eq]
      exact pow_orderOf_eq_one _
    rcases sq_eq_one_iff.mp hsq with hpos1 | hneg
    · have hdvd2k : d ∣ 2 ^ k := orderOf_dvd_iff_pow_eq_one.mpr hpos1
      have hle := Nat.le_of_dvd (Nat.two_pow_pos k) hdvd2k
      rw [hd_eq, pow_succ] at hle
      have : 0 < 2 ^ k := Nat.two_pow_pos k
      omega
    · have hFq : q ∣ 2 ^ (2 ^ k) + 1 := by
        apply (ZMod.natCast_eq_zero_iff (2 ^ (2 ^ k) + 1) q).mp
        push_cast
        rw [hneg]
        norm_num
      exact hqF hFq
  obtain ⟨m, hdm⟩ := htdvd
  have hm_dvd : m ∣ 2 ^ (k + 1) := by
    have h1 : t * m ∣ t * 2 ^ (k + 1) := by
      calc t * m = d := hdm.symm
        _ ∣ 2 * a := hd_dvd_2a
        _ = 2 * (2 ^ k * t) := by rw [hat]
        _ = t * 2 ^ (k + 1) := by rw [pow_succ]; ring
    exact Nat.dvd_of_mul_dvd_mul_left ht.pos h1
  have hm_ndvd : ¬ m ∣ 2 ^ k := by
    intro hm2k
    apply hd_ndvd_a
    rw [hdm, ← hat, mul_comm (2 ^ k) t]
    exact mul_dvd_mul_left t hm2k
  obtain ⟨j, hjle, hmj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hm_dvd
  have hj_eq : j = k + 1 := by
    by_contra hjne
    have hjlek : j ≤ k := by omega
    exact hm_ndvd (hmj ▸ Nat.pow_dvd_pow 2 hjlek)
  have hd_eq : d = 2 * a := by
    rw [hdm, hmj, hj_eq, ← hat, pow_succ]
    ring
  rw [← hd_eq]
  exact orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one h2ne0)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1.H2 := by
  intro h₁ h₂ c hc hpow
  by_cases hc1 : c = 1
  · subst hc1
    refine ⟨0, 513, ?_⟩
    intro a S b u ha _ _ _ hprimes hbal
    have ha9 : a ≤ 9 := c_eq_one_a_le_nine ha hprimes hbal
    let F := 2 ^ (2 ^ padicValNat 2 a) + 1
    let Q := (2 ^ a + 1) / F
    have hQpos : 0 < Q := Nat.div_pos
      (Nat.le_of_dvd (by positivity) (OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1.base_seed_dvd (by omega)))
      (by dsimp [F]; positivity)
    have hQle : Q ≤ 513 := by
      have h1 : Q ≤ 2 ^ a + 1 := Nat.div_le_self _ _
      have h2 : 2 ^ a ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) ha9
      norm_num at h2
      omega
    have hEmpty : S.filter (fun q => 513 < q ∧ q ∣ Q ∧ ¬ q ∣ F) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q _ hcond
      have hle := Nat.le_of_dvd hQpos hcond.2.1
      omega
    rw [hEmpty, Finset.card_empty]
    exact Nat.zero_le 1
  · have hcgt : 1 < c := by have := hc.pos; omega
    obtain ⟨K₁, D₁, h₁c⟩ := h₁ c hcgt hc hpow
    obtain ⟨K₂, D₂, h₂c⟩ := h₂ c hcgt hc hpow
    refine ⟨max K₁ K₂, max D₁ D₂, ?_⟩
    intro a S b u ha h4 hK hsub hprimes hbal
    let F := 2 ^ (2 ^ padicValNat 2 a) + 1
    let Q := (2 ^ a + 1) / F
    have hQpos : 0 < Q := Nat.div_pos
      (Nat.le_of_dvd (by positivity) (OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1.base_seed_dvd (by omega)))
      (by dsimp [F]; positivity)
    by_cases hsmall : Q < (max D₁ D₂ + 1) ^ 2
    · exact cofactorThreshold (fun q hq => (hprimes q hq).1) hQpos hsmall
    · have hQbig : (max D₁ D₂ + 1) ^ 2 ≤ Q := Nat.le_of_not_lt hsmall
      have hs_c : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ c := fun q hq =>
        ⟨(hprimes q hq).1, fun hqc => (hprimes q hq).2 (dvd_mul_of_dvd_right hqc _)⟩
      have hseed : 2 ^ a + 1 ∣ c * ∏ q ∈ S, q := by
        dsimp only [b, u] at hbal
        have hsd := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega) hc S hbal
        exact (dvd_mul_right _ _).trans hsd
      have hnot_da := not_dvd_a_and_not_sq_dvd (by omega) hs_c hseed
      have hQ_dvd : Q ∣ 2 ^ a + 1 :=
        ⟨F, (Nat.div_mul_cancel (OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1.base_seed_dvd (by omega))).symm⟩
      let t := Nat.divMaxPow a 2
      have htpos : 0 < t := Nat.pos_of_ne_zero fun ht0 => by
        have hmul := Nat.pow_padicValNat_mul_divMaxPow 2 a
        dsimp [t] at ht0
        rw [ht0, mul_zero] at hmul
        omega
      by_cases ht1 : t = 1
      · have ha_eq : 2 ^ padicValNat 2 a = a := by
          have := Nat.pow_padicValNat_mul_divMaxPow 2 a
          dsimp [t] at ht1
          rw [ht1, mul_one] at this
          exact this
        have hQ1 : Q = 1 := by
          dsimp [Q, F]
          rw [ha_eq, Nat.div_self (by positivity)]
        have hEmpty : S.filter (fun q => max D₁ D₂ < q ∧ q ∣ Q ∧ ¬ q ∣ F) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro q hq hcond
          rw [hQ1] at hcond
          exact (hprimes q hq).1.ne_one (Nat.dvd_one.mp hcond.2.1)
        rw [hEmpty, Finset.card_empty]
        exact Nat.zero_le 1
      · have htgt : 1 < t := by omega
        by_cases htP : t.Prime
        · by_contra hgt1
          have h1lt : 1 < (S.filter (fun q => max D₁ D₂ < q ∧ q ∣ Q ∧ ¬ q ∣ F)).card :=
            Nat.lt_of_not_ge hgt1
          obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp h1lt
          obtain ⟨hq₁S, hq₁D, hq₁Q, hq₁F⟩ := Finset.mem_filter.mp hq₁
          obtain ⟨hq₂S, hq₂D, hq₂Q, hq₂F⟩ := Finset.mem_filter.mp hq₂
          have hD₂ : (D₂ + 1) ^ 2 ≤ Q :=
            le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right (le_max_right D₁ D₂) 1) 2) hQbig
          have hq₁p := (hprimes q₁ hq₁S).1
          have hq₂p := (hprimes q₂ hq₂S).1
          have hq₁2a := two_mul_a_dvd_sub_one (by omega) htP hq₁p hq₁Q hq₁F
          have hq₂2a := two_mul_a_dvd_sub_one (by omega) htP hq₂p hq₂Q hq₂F
          have hq₁n := hnot_da q₁ hq₁S (hq₁Q.trans hQ_dvd)
          have hq₂n := hnot_da q₂ hq₂S (hq₂Q.trans hQ_dvd)
          have hq₁nsq : ¬ q₁ ^ 2 ∣ Q := fun h => hq₁n.2 (h.trans hQ_dvd)
          have hq₂nsq : ¬ q₂ ^ 2 ∣ Q := fun h => hq₂n.2 (h.trans hQ_dvd)
          have hmulQ : q₁ * q₂ ∣ Q :=
            ((Nat.coprime_primes hq₁p hq₂p).mpr hne).mul_dvd_of_dvd_of_dvd hq₁Q hq₂Q
          exact h₂c a S ha h4 (lt_of_le_of_lt (le_max_right K₁ K₂) hK) hsub hprimes hbal
            htP hD₂ q₁ hq₁S q₂ hq₂S hne
            (lt_of_le_of_lt (le_max_right D₁ D₂) hq₁D)
            (lt_of_le_of_lt (le_max_right D₁ D₂) hq₂D)
            hq₁Q hq₂Q hq₁F hq₂F hq₁2a hq₂2a hq₁n.1 hq₂n.1 hq₁nsq hq₂nsq hmulQ
        · have hD₁ : (D₁ + 1) ^ 2 ≤ Q :=
            le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right (le_max_left D₁ D₂) 1) 2) hQbig
          have hc1 := h₁c a S ha h4 (lt_of_le_of_lt (le_max_left K₁ K₂) hK) hsub hprimes hbal
            htgt htP hD₁ hnot_da
          have hsubF : S.filter (fun q => max D₁ D₂ < q ∧ q ∣ Q ∧ ¬ q ∣ F) ⊆
              S.filter (fun q => D₁ < q ∧ q ∣ Q ∧ ¬ q ∣ F) := by
            intro q hq
            obtain ⟨hqS, hqD, hqQ, hqF⟩ := Finset.mem_filter.mp hq
            exact Finset.mem_filter.mpr ⟨hqS, lt_of_le_of_lt (le_max_left D₁ D₂) hqD, hqQ, hqF⟩
          exact (Finset.card_le_card hsubF).trans hc1

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R1
