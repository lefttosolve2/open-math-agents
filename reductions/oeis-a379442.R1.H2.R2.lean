import OMAReductions.R_oeis_a379442_R1

/-!
# Reduction oeis-a379442.R1.H2.R2: composite moduli from one recurrent semiprime family

Write `F z` for: terms `z * t` occur for unbounded primes `t`. The transfer argument of
reduction oeis-a379442.R1.H1.R2 shows that `F` propagates along compatible edges
(`x → y` with `¬ Coprime y x` and `ExpDiffOne x y`). From one prime `c` with `F c` (H1) and the
paths `c ⇝ p ^ 2` (H2) we get `F (p ^ 2)` for every prime `p`. Then `F w` holds for every
`w ≥ 2` by strong induction: a squarefree `w` is one edge away from `q ^ 2` (`q ∣ w`), and a
non-squarefree `w` is one edge away from the smaller `w / rad w`. Finally `F z` for
`z = m * rad m` gives late terms `z * r` compatible with `m`.

H1 and H2 are the hypotheses of oeis-a379442.R1.H1.R2, so with this reduction the whole
problem rests on the single seed statement H1.
-/

-- Reduction oeis-a379442.R1.H2.R2 of step oeis-a379442.R1.H2
-- Credit: @survexman
-- transfer lemmas copied from reductions/oeis-a379442.R1.H1.R2.lean (Credit: @mrcoven94)

namespace OMA.R_oeis_a379442_R1_H2_R2

open OMA.S_oeis_a379442

private theorem successor_grows {a : ℕ → ℕ} (ha : IsA379442 a) (b : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, b < a (n+1) := by
  have distinct {i j : ℕ} (hij : i < j) : a (i+1) ≠ a (j+1) := by
    by_cases hj : 3 ≤ j+1
    · exact (ha.2.2 (j+1) hj).1.2.1 (i+1) (by omega) (by omega)
    · have : i = 0 := by omega
      have : j = 1 := by omega
      subst_vars
      simp [ha.1, ha.2.1]
  have hi : Function.Injective (fun n : ℕ => a (n+1)) := by
    intro i j heq
    rcases lt_trichotomy i j with h | h | h
    · exact (distinct h heq).elim
    · exact h
    · exact (distinct h heq.symm).elim
  exact Filter.tendsto_atTop_atTop.mp hi.nat_tendsto_atTop (b+1)

private theorem lift_diff {x y t r : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : ExpDiffOne x y) (ht : t.Prime) (hr : r.Prime)
    (hxr : x < r) (hyr : y < r) (hrt : r < t) :
    ExpDiffOne (x*t) (y*r) := by
  intro q hq hd
  rw [Nat.factorization_mul hx.ne' ht.ne_zero, Nat.factorization_mul hy.ne' hr.ne_zero,
    Finsupp.add_apply, Finsupp.add_apply]
  by_cases hqt : q = t
  · subst q
    simp [Nat.factorization_eq_zero_of_lt (hxr.trans hrt),
      Nat.factorization_eq_zero_of_lt (hyr.trans hrt), Nat.factorization_eq_zero_of_lt hrt,
      ht.factorization_self]
  by_cases hqr : q = r
  · subst q
    have hnd : ¬ r ∣ t := fun d => hqt ((Nat.prime_dvd_prime_iff_eq hr ht).mp d)
    simp [Nat.factorization_eq_zero_of_not_dvd hnd, Nat.factorization_eq_zero_of_lt hxr,
      Nat.factorization_eq_zero_of_lt hyr, hr.factorization_self]
  have hnt : ¬ q ∣ t := fun d => hqt ((Nat.prime_dvd_prime_iff_eq hq ht).mp d)
  have hnr : ¬ q ∣ r := fun d => hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp d)
  simp only [hq.dvd_mul, hnt, hnr, or_false] at hd
  simpa [Nat.factorization_eq_zero_of_not_dvd hnt, Nat.factorization_eq_zero_of_not_dvd hnr]
    using h q hq hd

private theorem late_index {a : ℕ → ℕ} {x t n K : ℕ} (hx : 0 < x)
    (hbound : (Finset.range K).sup a < t) (hval : a n = x*t) : K ≤ n := by
  by_contra! hn
  have h := Finset.le_sup (f := a) (Finset.mem_range.mpr hn)
  have ht : t ≤ x*t := Nat.le_mul_of_pos_left t hx
  omega

private theorem transfer {a : ℕ → ℕ} (ha : IsA379442 a) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hc : ¬ Nat.Coprime y x) (hd : ExpDiffOne x y)
    (hs : ∀ B : ℕ, ∃ t n : ℕ, B < t ∧ t.Prime ∧ 1 ≤ n ∧ a n = x*t)
    (B : ℕ) : ∃ r n : ℕ, B < r ∧ r.Prime ∧ 1 ≤ n ∧ a n = y*r := by
  obtain ⟨r, hrb, hr⟩ := Nat.exists_infinite_primes (B+x+y+1)
  suffices occ : ∃ n, 1 ≤ n ∧ a n = y*r by
    obtain ⟨n, hn, hv⟩ := occ
    exact ⟨r, n, by omega, hr, hn, hv⟩
  by_contra! hmiss
  obtain ⟨N, hN⟩ := successor_grows ha (y*r)
  obtain ⟨t, n, htbig, ht, _, hn⟩ := hs ((Finset.range (N+3)).sup a + r)
  have hnlate : N+3 ≤ n := late_index hx (by omega) hn
  have hstep := (ha.2.2 (n+1) (by omega)).2
  have hle : a (n+1) ≤ y*r := by
    apply hstep
    refine ⟨Nat.mul_pos hy hr.pos, fun j hj _ => hmiss j hj, ?_, ?_⟩
    · simp only [Nat.add_sub_cancel, hn]
      exact fun hco => hc (Nat.Coprime.of_dvd (dvd_mul_right y r) (dvd_mul_right x t) hco)
    · simp only [Nat.add_sub_cancel, hn]
      exact lift_diff hx hy hd ht hr (by omega) (by omega) (by omega)
  exact (Nat.not_lt_of_ge hle) (hN n (by omega))

/-- A number with a prescribed prime factorization. -/
private theorem build (f : ℕ →₀ ℕ) (hf : ∀ p ∈ f.support, p.Prime) :
    ∃ y : ℕ, 0 < y ∧ y.factorization = f := by
  refine ⟨f.prod (· ^ ·), ?_, Nat.prod_pow_factorization_eq_self hf⟩
  rcases Nat.eq_zero_or_pos (f.prod (· ^ ·)) with h | h
  · have h1 := Nat.prod_pow_factorization_eq_self hf
    rw [h, Nat.factorization_zero] at h1
    rw [← h1] at h
    simp at h
  · exact h

private theorem dvd_iff_fact {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    p ∣ n ↔ 1 ≤ n.factorization p :=
  hp.dvd_iff_one_le_factorization hn.ne'

/-- Edge from `q ^ 2` to a squarefree multiple `w` of the prime `q`. -/
private theorem edge_sq {q w : ℕ} (hq : q.Prime) (hw : 0 < w) (hqw : q ∣ w)
    (hsf : Squarefree w) :
    ¬ Nat.Coprime w (q ^ 2) ∧ ExpDiffOne (q ^ 2) w := by
  have hle := (Nat.squarefree_iff_factorization_le_one hw.ne').1 hsf
  constructor
  · intro hco
    exact (hq.coprime_iff_not_dvd.1 (Nat.Coprime.coprime_dvd_left hqw hco))
      (dvd_pow_self q two_ne_zero)
  · intro p hp hd
    rw [hq.factorization_pow]
    by_cases hpq : p = q
    · subst hpq
      have h1 := (dvd_iff_fact hp hw).1 hqw
      have h2 := hle p
      left
      rw [Finsupp.single_eq_same]
      omega
    · have hpw : p ∣ w := by
        rcases hd with hd | hd
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow hd)) hpq
        · exact hd
      have h1 := (dvd_iff_fact hp hw).1 hpw
      have h2 := hle p
      right
      simp [Ne.symm hpq]
      omega

/-- A non-squarefree `w` has a smaller neighbour `y ≥ 2` (namely `w / rad w`). -/
private theorem edge_down {w : ℕ} (hw : 0 < w) (hsf : ¬ Squarefree w) :
    ∃ y, 2 ≤ y ∧ y < w ∧ ¬ Nat.Coprime w y ∧ ExpDiffOne y w := by
  obtain ⟨q, hq2⟩ : ∃ q, 2 ≤ w.factorization q := by
    by_contra! h
    exact hsf ((Nat.squarefree_iff_factorization_le_one hw.ne').2 fun p => by
      have := h p; omega)
  have hqp : q.Prime := by
    apply Nat.prime_of_mem_primeFactors
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.2 (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hq2))
  obtain ⟨y, hy0, hyf⟩ := build (Finsupp.mapRange (fun e => e - 1) (by simp) w.factorization)
    (fun p hp => by
      have : p ∈ w.factorization.support := Finsupp.support_mapRange hp
      exact Nat.prime_of_mem_primeFactors (by simpa using this))
  have hyfa : ∀ p, y.factorization p = w.factorization p - 1 := fun p => by
    rw [hyf, Finsupp.mapRange_apply]
  have hqy : q ∣ y := (dvd_iff_fact hqp hy0).2 (by rw [hyfa]; omega)
  have hqw : q ∣ w := (dvd_iff_fact hqp hw).2 (by omega)
  have hydvd : y ∣ w := by
    rw [← Nat.factorization_le_iff_dvd hy0.ne' hw.ne']
    intro p
    rw [hyfa]
    omega
  have hyne : y ≠ w := by
    intro h
    have := hyfa q
    rw [h] at this
    omega
  refine ⟨y, ?_, lt_of_le_of_ne (Nat.le_of_dvd hw hydvd) hyne, ?_, ?_⟩
  · exact le_trans hqp.two_le (Nat.le_of_dvd hy0 hqy)
  · intro hco
    exact (hqp.coprime_iff_not_dvd.1 (Nat.Coprime.coprime_dvd_left hqw hco)) hqy
  · intro p hp hd
    have hpw : p ∣ w := by
      rcases hd with hd | hd
      · exact hd.trans hydvd
      · exact hd
    have h1 := (dvd_iff_fact hp hw).1 hpw
    rw [hyfa]
    right
    omega

/-- One prime base has unbounded prime cofactors among sequence values. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA379442 a → ∃ c : ℕ, c.Prime ∧
    ∀ B : ℕ, ∃ t n : ℕ, B < t ∧ t.Prime ∧ 1 ≤ n ∧ a n = c * t

/-- Prime squares can be reached from prime bases in the compatibility graph. -/
def H2 : Prop :=
  ∀ c p : ℕ, c.Prime → p.Prime →
    Relation.ReflTransGen
      (fun x y : ℕ => 0 < x ∧ 0 < y ∧ ¬ Nat.Coprime y x ∧ ExpDiffOne x y)
      c (p ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a379442_R1.H2 := by
  intro hseed hpaths a ha m hm _ K
  obtain ⟨c, hc, hstart⟩ := hseed a ha
  let C := fun x : ℕ => ∀ B : ℕ, ∃ t n : ℕ, B < t ∧ t.Prime ∧ 1 ≤ n ∧ a n = x*t
  have along {z : ℕ} (path : Relation.ReflTransGen
      (fun x y : ℕ => 0 < x ∧ 0 < y ∧ ¬ Nat.Coprime y x ∧ ExpDiffOne x y) c z) : C z := by
    induction path with
    | refl => exact hstart
    | tail _ edge ih => exact transfer ha edge.1 edge.2.1 edge.2.2.1 edge.2.2.2 ih
  have hsq : ∀ p : ℕ, p.Prime → C (p ^ 2) := fun p hp => along (hpaths c p hc hp)
  have hall : ∀ w : ℕ, 2 ≤ w → C w := by
    intro w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro hw2
      have hw : 0 < w := by omega
      by_cases hsf : Squarefree w
      · obtain ⟨q, hq, hqw⟩ := Nat.exists_prime_and_dvd (show w ≠ 1 by omega)
        obtain ⟨h1, h2⟩ := edge_sq hq hw hqw hsf
        exact transfer ha (pow_pos hq.pos 2) hw h1 h2 (hsq q hq)
      · obtain ⟨y, hy2, hyw, h1, h2⟩ := edge_down hw hsf
        exact transfer ha (by omega) hw h1 h2 (ih y hyw hy2)
  -- the neighbour z = m * rad m of m
  have hm0 : 0 < m := by omega
  obtain ⟨z, hz0, hzf⟩ := build (Finsupp.mapRange (fun e => if e = 0 then 0 else e + 1)
      (by simp) m.factorization)
    (fun p hp => by
      have : p ∈ m.factorization.support := Finsupp.support_mapRange hp
      exact Nat.prime_of_mem_primeFactors (by simpa using this))
  have hzfa : ∀ p, z.factorization p = if m.factorization p = 0 then 0 else
      m.factorization p + 1 := fun p => by
    rw [hzf, Finsupp.mapRange_apply]
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hqm1 := (dvd_iff_fact hq hm0).1 hqm
  have hqz : q ∣ z := (dvd_iff_fact hq hz0).2 (by rw [hzfa]; split_ifs <;> omega)
  have hz2 : 2 ≤ z := by
    exact le_trans hq.two_le (Nat.le_of_dvd hz0 hqz)
  obtain ⟨r, n, hrB, hr, _, hn⟩ := hall z hz2 ((Finset.range K).sup a + m + z)
  refine ⟨n, late_index hz0 (by omega) hn, ?_, ?_⟩
  · rw [hn]
    intro hco
    have h1 : q ∣ z * r := hqz.trans (dvd_mul_right z r)
    exact (hq.coprime_iff_not_dvd.1 (Nat.Coprime.coprime_dvd_left hqm hco)) h1
  · rw [hn]
    intro p hp hd
    rw [Nat.factorization_mul hz0.ne' hr.ne_zero, Finsupp.add_apply, hzfa,
      hr.factorization, Finsupp.single_apply]
    by_cases hpr : r = p
    · subst hpr
      have hmr : m.factorization r = 0 := Nat.factorization_eq_zero_of_lt (by omega)
      simp [hmr]
    · simp only [hpr, if_false, add_zero]
      have hpm : p ∣ m := by
        rcases hd with hd | hd
        · rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
          · by_contra hpm
            have h0 : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpm
            have := (dvd_iff_fact hp hz0).1 hd
            rw [hzfa, h0] at this
            simp at this
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hr).1 hd).symm hpr
        · exact hd
      have h1 := (dvd_iff_fact hp hm0).1 hpm
      have h0 : m.factorization p ≠ 0 := by omega
      simp [h0]

end OMA.R_oeis_a379442_R1_H2_R2
