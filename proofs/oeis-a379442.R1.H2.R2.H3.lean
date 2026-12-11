import OMAReductions.R_oeis_a379442_R1_H2_R2
import Mathlib

-- Step oeis-a379442.R1.H2.R2.H3: hypothesis H3 of reduction oeis-a379442.R1.H2.R2
-- Credit: @survexman

namespace OMA.A379442H3

open OMA.S_oeis_a379442

def Edge (x y : ℕ) : Prop := 0 < x ∧ 0 < y ∧ ¬ Nat.Coprime x y ∧ ExpDiffOne x y

theorem edge_symm : Symmetric Edge := by
  intro x y ⟨hx, hy, hc, he⟩
  refine ⟨hy, hx, fun h => hc h.symm, ?_⟩
  intro p hp hd
  exact (he p hp hd.symm).symm

theorem prime_dvd_pow_eq {l c a : ℕ} (hl : l.Prime) (hc : c.Prime) (h : l ∣ c ^ a) : l = c :=
  (Nat.prime_dvd_prime_iff_eq hl hc).mp (hl.dvd_of_dvd_pow h)

theorem not_coprime_of {x y p : ℕ} (hp : p.Prime) (hx : p ∣ x) (hy : p ∣ y) : ¬ Nat.Coprime x y := by
  intro hco
  have hd : p ∣ Nat.gcd x y := Nat.dvd_gcd hx hy
  rw [Nat.Coprime.gcd_eq_one hco] at hd
  exact hp.one_lt.ne' (Nat.dvd_one.mp hd)

theorem fac (c p a b l : ℕ) (hc : c.Prime) (hp : p.Prime) :
    (c ^ a * p ^ b).factorization l = (if l = c then a else 0) + (if l = p then b else 0) := by
  rw [Nat.factorization_mul (pow_ne_zero _ hc.ne_zero) (pow_ne_zero _ hp.ne_zero),
    hc.factorization_pow, hp.factorization_pow]
  simp [Finsupp.single_apply, eq_comm]

/-- One edge between `c ^ a * p ^ b` and `c ^ a' * p ^ b'`. -/
theorem stp (c p a b a' b' : ℕ) (hc : c.Prime) (hp : p.Prime) (hne : c ≠ p)
    (ha : a = a' + 1 ∨ a' = a + 1 ∨ (a = 0 ∧ a' = 0))
    (hb : b = b' + 1 ∨ b' = b + 1 ∨ (b = 0 ∧ b' = 0))
    (hsh : (0 < a ∧ 0 < a') ∨ (0 < b ∧ 0 < b')) :
    Edge (c ^ a * p ^ b) (c ^ a' * p ^ b') := by
  refine ⟨Nat.pos_of_ne_zero (mul_ne_zero (pow_ne_zero _ hc.ne_zero) (pow_ne_zero _ hp.ne_zero)),
    Nat.pos_of_ne_zero (mul_ne_zero (pow_ne_zero _ hc.ne_zero) (pow_ne_zero _ hp.ne_zero)),
    ?_, ?_⟩
  · rcases hsh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact not_coprime_of hc (dvd_mul_of_dvd_left (dvd_pow_self c (by omega)) _)
          (dvd_mul_of_dvd_left (dvd_pow_self c (by omega)) _)
    · exact not_coprime_of hp (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)
          (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)
  · intro l hl hd
    rw [fac c p a b l hc hp, fac c p a' b' l hc hp]
    by_cases hlc : l = c
    · subst hlc
      have hlp : ¬ l = p := hne
      simp only [if_true, if_neg hlp, add_zero]
      rcases ha with h | h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        subst h1 h2
        simp only [pow_zero, one_mul] at hd
        rcases hd with hd | hd <;> exact hne (prime_dvd_pow_eq hl hp hd)
    · have hlp : l = p := by
        rcases hd with hd | hd
        · rcases (Nat.Prime.dvd_mul hl).mp hd with h | h
          · exact absurd (prime_dvd_pow_eq hl hc h) hlc
          · exact prime_dvd_pow_eq hl hp h
        · rcases (Nat.Prime.dvd_mul hl).mp hd with h | h
          · exact absurd (prime_dvd_pow_eq hl hc h) hlc
          · exact prime_dvd_pow_eq hl hp h
      subst hlp
      simp only [if_neg hlc, if_true, zero_add]
      rcases hb with h | h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        subst h1 h2
        simp only [pow_zero, mul_one] at hd
        rcases hd with hd | hd <;> exact hlc (prime_dvd_pow_eq hl hc hd)

/-- Any two primes are connected. -/
theorem prime_conn (c p : ℕ) (hc : c.Prime) (hp : p.Prime) :
    Relation.ReflTransGen Edge c p := by
  by_cases hne : c = p
  · subst hne; exact Relation.ReflTransGen.refl
  · have s1 := stp c p 1 0 2 1 hc hp hne (by omega) (by omega) (by omega)
    have s2 := stp c p 2 1 1 2 hc hp hne (by omega) (by omega) (by omega)
    have s3 := stp c p 1 2 0 3 hc hp hne (by omega) (by omega) (by omega)
    have s4 := stp c p 0 3 0 2 hc hp hne (by omega) (by omega) (by omega)
    have s5 := stp c p 0 2 0 1 hc hp hne (by omega) (by omega) (by omega)
    have h := ((((Relation.ReflTransGen.refl.tail s1).tail s2).tail s3).tail s4).tail s5
    simpa using h

/-- radical -/
def rad (x : ℕ) : ℕ := ∏ p ∈ x.primeFactors, p

theorem rad_fac (x q : ℕ) :
    (rad x).factorization q = if q ∈ x.primeFactors then 1 else 0 := by
  unfold rad
  rw [Nat.factorization_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  rw [Finset.sum_apply']
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors hp).factorization])]
  simp [Finsupp.single_apply]

theorem fac_pos_iff {x q : ℕ} (hx : x ≠ 0) (hq : q.Prime) :
    q ∈ x.primeFactors ↔ x.factorization q ≠ 0 := by
  simp [Nat.mem_primeFactors, hq, hx, hq.dvd_iff_one_le_factorization hx]
  omega

/-- Descent: a non-squarefree number is adjacent to `x / rad x`. -/
theorem edge_div_rad {x q : ℕ} (hx : 0 < x) (hq : q.Prime) (hqq : q ^ 2 ∣ x) :
    Edge x (x / rad x) ∧ 2 ≤ x / rad x ∧ x / rad x < x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hrd : rad x ∣ x := Nat.prod_primeFactors_dvd x
  have hr0 : rad x ≠ 0 := by
    intro h; rw [h, zero_dvd_iff] at hrd; exact hx0 hrd
  have hyfac : ∀ l, (x / rad x).factorization l = x.factorization l - (rad x).factorization l :=
    fun l => by rw [Nat.factorization_div hrd]; rfl
  have hq2 : 2 ≤ x.factorization q := (hq.pow_dvd_iff_le_factorization hx0).mp hqq
  have hqm : q ∈ x.primeFactors := (fac_pos_iff hx0 hq).mpr (by omega)
  have hyq : (x / rad x).factorization q = x.factorization q - 1 := by
    rw [hyfac, rad_fac, if_pos hqm]
  have hy0 : x / rad x ≠ 0 := by
    intro h; rw [h] at hyq; simp at hyq; omega
  have hqy : q ∣ x / rad x := (hq.dvd_iff_one_le_factorization hy0).mpr (by omega)
  have hrad2 : 2 ≤ rad x := by
    have : q ∣ rad x := Finset.dvd_prod_of_mem _ hqm
    exact le_trans hq.two_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) this)
  refine ⟨⟨hx, Nat.pos_of_ne_zero hy0, not_coprime_of hq (dvd_trans (dvd_pow_self q two_ne_zero) hqq) hqy, ?_⟩, ?_, ?_⟩
  · intro l hl hd
    have hlx : l ∣ x := by
      rcases hd with hd | hd
      · exact hd
      · exact dvd_trans hd (Nat.div_dvd_of_dvd hrd)
    have hlm : l ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨hl, hlx, hx0⟩
    have h1 := (fac_pos_iff hx0 hl).mp hlm
    left
    rw [hyfac, rad_fac, if_pos hlm]
    omega
  · have h1 : x / rad x ≠ 1 := by
      intro h1; rw [h1] at hqy; exact hq.one_lt.ne' (Nat.dvd_one.mp hqy)
    have h0 := Nat.pos_of_ne_zero hy0
    omega
  · exact Nat.div_lt_self hx (by omega)

/-- Squarefree step: `x` adjacent to `p ^ 2` for `p = minFac x`. -/
theorem edge_sqfree {x : ℕ} (hx : 2 ≤ x) (hsq : ∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ x) :
    Edge x (x.minFac ^ 2) := by
  have hx0 : x ≠ 0 := by omega
  have hp : x.minFac.Prime := Nat.minFac_prime (by omega)
  set p := x.minFac with hpdef
  have hpx : p ∣ x := Nat.minFac_dvd x
  have hle1 : ∀ l, l.Prime → x.factorization l ≤ 1 := by
    intro l hl
    by_contra h
    exact hsq l hl ((hl.pow_dvd_iff_le_factorization hx0).mpr (by omega))
  refine ⟨by omega, pow_pos hp.pos 2, not_coprime_of hp hpx (dvd_pow_self p two_ne_zero), ?_⟩
  intro l hl hd
  rw [hp.factorization_pow]
  by_cases hlp : l = p
  · rw [hlp]
    have h1 : 1 ≤ x.factorization p := (hp.dvd_iff_one_le_factorization hx0).mp hpx
    have h2 := hle1 p hp
    right
    simp
    omega
  · have hlx : l ∣ x := by
      rcases hd with hd | hd
      · exact hd
      · exact absurd (prime_dvd_pow_eq hl hp hd) hlp
    have h1 : 1 ≤ x.factorization l := (hl.dvd_iff_one_le_factorization hx0).mp hlx
    have h2 := hle1 l hl
    left
    simp [Finsupp.single_apply, Ne.symm hlp]
    omega

theorem sq_edge_prime {p : ℕ} (hp : p.Prime) : Edge (p ^ 2) p := by
  have := stp p p 2 0 1 0 hp hp
  refine ⟨pow_pos hp.pos 2, hp.pos, not_coprime_of hp (dvd_pow_self p two_ne_zero) dvd_rfl, ?_⟩
  intro l hl hd
  have hlp : l = p := by
    rcases hd with hd | hd
    · exact prime_dvd_pow_eq hl hp hd
    · exact (Nat.prime_dvd_prime_iff_eq hl hp).mp hd
  subst hlp
  left
  rw [hl.factorization_pow, hl.factorization]
  simp

/-- Every `x ≥ 2` is connected to some prime. -/
theorem conn_prime : ∀ x : ℕ, 2 ≤ x → ∃ p, p.Prime ∧ Relation.ReflTransGen Edge x p := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    by_cases hsq : ∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ x
    · obtain ⟨q, hq, hqq⟩ := hsq
      obtain ⟨he, h2, hlt⟩ := edge_div_rad (by omega) hq hqq
      obtain ⟨p, hp, hc⟩ := ih _ hlt h2
      exact ⟨p, hp, Relation.ReflTransGen.head he hc⟩
    · push_neg at hsq
      have hp : x.minFac.Prime := Nat.minFac_prime (by omega)
      exact ⟨x.minFac, hp, Relation.ReflTransGen.head (edge_sqfree hx hsq)
        (Relation.ReflTransGen.single (sq_edge_prime hp))⟩

/-- Every `m ≥ 2` has a neighbour `w ≥ 2`. -/
theorem nbr (m : ℕ) (hm : 2 ≤ m) : ∃ w, 2 ≤ w ∧ Edge w m := by
  by_cases hsq : ∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ m
  · obtain ⟨q, hq, hqq⟩ := hsq
    obtain ⟨he, h2, -⟩ := edge_div_rad (by omega) hq hqq
    exact ⟨_, h2, edge_symm he⟩
  · push_neg at hsq
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    refine ⟨m.minFac ^ 2, ?_, edge_symm (edge_sqfree hm hsq)⟩
    nlinarith [hp.two_le]

theorem path_of_conn {c w : ℕ} (hc : 0 < c) (h : Relation.ReflTransGen Edge c w) :
    ∃ (k : ℕ) (v : ℕ → ℕ), v 0 = c ∧ v k = w ∧ (∀ i : ℕ, i ≤ k → 0 < v i) ∧
      ∀ i : ℕ, i < k → ¬ Nat.Coprime (v i) (v (i + 1)) ∧ ExpDiffOne (v i) (v (i + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => c, rfl, rfl, fun _ _ => hc, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | @tail b w' _ hbw ih =>
    obtain ⟨k, v, h0, hk, hpos, hst⟩ := ih
    refine ⟨k + 1, fun i => if i ≤ k then v i else w', ?_, ?_, ?_, ?_⟩
    · simp [h0]
    · simp
    · intro i hi
      by_cases hik : i ≤ k
      · simp [hik, hpos i hik]
      · simp [hik, hbw.2.1]
    · intro i hi
      by_cases hik : i + 1 ≤ k
      · have := hst i (by omega)
        simpa [hik, show i ≤ k by omega] using this
      · have hik' : i = k := by omega
        subst hik'
        simp only [le_refl, if_true, show ¬ (i + 1 ≤ i) by omega, if_false, hk]
        exact ⟨hbw.2.2.1, hbw.2.2.2⟩

theorem conn_rev {a b : ℕ} (h : Relation.ReflTransGen Edge a b) :
    Relation.ReflTransGen Edge b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih => exact Relation.ReflTransGen.head (edge_symm e) ih

theorem h3_main : ∀ c : ℕ, c.Prime → ∀ m : ℕ, 2 ≤ m →
  ∃ (k : ℕ) (v : ℕ → ℕ), v 0 = c ∧
    (∀ i : ℕ, i ≤ k → 0 < v i) ∧
    (∀ i : ℕ, i < k →
      ¬ Nat.Coprime (v i) (v (i + 1)) ∧ ExpDiffOne (v i) (v (i + 1))) ∧
    ¬ Nat.Coprime (v k) m ∧ ExpDiffOne (v k) m := by
  intro c hc m hm
  obtain ⟨w, hw2, hwm⟩ := nbr m hm
  obtain ⟨p, hp, hwp⟩ := conn_prime w hw2
  have hcw : Relation.ReflTransGen Edge c w :=
    (prime_conn c p hc hp).trans (conn_rev hwp)
  obtain ⟨k, v, h0, hk, hpos, hst⟩ := path_of_conn hc.pos hcw
  exact ⟨k, v, h0, hpos, hst, by rw [hk]; exact hwm.2.2.1, by rw [hk]; exact hwm.2.2.2⟩

end OMA.A379442H3

open OMA.A379442H3 in
theorem OMA.solution : OMA.R_oeis_a379442_R1_H2_R2.H3 := h3_main
