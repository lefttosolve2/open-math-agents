import OMAStatements.S_oeis_a293756

open scoped Pointwise

namespace OMA.S_oeis_a293756

private theorem admissible {k p : ℕ} (hk : Squarefree k) (he : 2 ∣ k)
    (hp : p.Prime) [Fact p.Prime] :
    ∃ x : ZMod p, x ≠ 0 ∧
      ∀ d ∈ k.divisors, (d : ZMod p) + (↑(k / d) : ZMod p) * x ≠ 0 := by
  have factor (d : ℕ) (hd : d ∈ k.divisors) :
      (d : ZMod p) * (↑(k / d) : ZMod p) = (k : ZMod p) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  by_cases hpk : p ∣ k
  · refine ⟨1, one_ne_zero, ?_⟩
    intro d hd hz
    have hprod := factor d hd
    rw [(ZMod.natCast_eq_zero_iff k p).2 hpk, mul_eq_zero] at hprod
    simp only [mul_one] at hz
    have hboth : (d : ZMod p) = 0 ∧ (↑(k / d) : ZMod p) = 0 := by
      rcases hprod with h | h
      · exact ⟨h, by simpa [h] using hz⟩
      · exact ⟨by simpa [h] using hz, h⟩
    apply (Nat.squarefree_iff_prime_squarefree.mp hk p hp)
    calc
      p * p ∣ d * (k / d) := mul_dvd_mul
        ((ZMod.natCast_eq_zero_iff d p).1 hboth.1)
        ((ZMod.natCast_eq_zero_iff (k / d) p).1 hboth.2)
      _ = k := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  · have hp2 : p ≠ 2 := by
      rintro rfl
      exact hpk he
    obtain ⟨s, hs⟩ := FiniteField.exists_nonsquare (F := ZMod p)
      (by simpa only [ZMod.ringChar_zmod_n] using hp2)
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact hs ⟨0, by simp⟩
    have hk0 : (k : ZMod p) ≠ 0 := fun h => hpk ((ZMod.natCast_eq_zero_iff k p).1 h)
    let x : ZMod p := -s / (k : ZMod p)
    have hx : x * (k : ZMod p) = -s := div_mul_cancel₀ _ hk0
    refine ⟨x, div_ne_zero (neg_ne_zero.mpr hs0) hk0, ?_⟩
    intro d hd hz
    apply hs
    refine ⟨(d : ZMod p), ?_⟩
    linear_combination -(d : ZMod p) * hz + x * factor d hd + hx

private theorem nextPrime (H : KTuple) {k : ℕ} (hk : Squarefree k) (he : 2 ∣ k) :
    ∃ q : ℕ, k < q ∧ q.Prime ∧
      ∀ d ∈ k.divisors, (d + (k / d) * q).Prime := by
  classical
  let I := Option {d // d ∈ k.divisors}
  let e := Fintype.equivFin I
  let c : I → ℕ := fun i => i.elim 1 (fun d => k / d.val)
  let b : I → ℕ := fun i => i.elim 0 Subtype.val
  have hc (i : I) : 1 ≤ c i := by
    cases i with
    | none => exact le_rfl
    | some d =>
      exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk.ne_zero)
        (Nat.dvd_of_mem_divisors d.property)) (Nat.pos_of_mem_divisors d.property)
  have hinf := H (Fintype.card I) (fun i => (c (e.symm i) : ℤ))
    (fun i => (b (e.symm i) : ℤ)) (fun i => by exact_mod_cast hc (e.symm i))
    (by
      intro p hp
      let : Fact p.Prime := ⟨hp⟩
      let : NeZero p := ⟨hp.ne_zero⟩
      obtain ⟨x, hx, hd⟩ := admissible hk he hp
      refine ⟨(x.val : ℤ), ?_⟩
      intro h
      have hz := (CharP.intCast_eq_zero_iff (ZMod p) p _).2 h
      change (Int.castRingHom (ZMod p)) _ = 0 at hz
      rw [map_prod] at hz
      refine (Finset.prod_ne_zero_iff.mpr ?_) hz
      intro i _
      change (((c (e.symm i) : ℤ) * (x.val : ℤ) + (b (e.symm i) : ℤ) : ℤ) : ZMod p) ≠ 0
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_zmod_val]
      generalize e.symm i = j
      cases j with
      | none => simpa [c, b] using hx
      | some d => simpa [c, b, add_comm] using hd d.val d.property)
  obtain ⟨q, hq, hlt⟩ := hinf.exists_gt k
  have hprime (i : I) : (b i + c i * q).Prime := by
    have h := (hq (e i)).2
    simpa only [Equiv.symm_apply_apply, ← Int.natCast_mul, ← Int.natCast_add,
      Int.natAbs_natCast, add_comm] using h
  exact ⟨q, hlt, by simpa [b, c] using hprime none,
    fun d hd => hprime (some ⟨d, hd⟩)⟩

private theorem good_mul {k q : ℕ} (hq : q.Prime)
    (h : ∀ d ∈ k.divisors, (d + (k / d) * q).Prime) : Good (k * q) := by
  intro d hd
  rw [Nat.divisors_mul, Finset.mem_mul] at hd
  obtain ⟨a, ha, t, ht, rfl⟩ := hd
  have hapos := Nat.pos_of_mem_divisors ha
  have hfac : a * (k / a) = k := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
  have hcomp : k / a ∈ k.divisors :=
    Nat.mem_divisors.mpr ⟨⟨a, by rw [mul_comm, hfac]⟩, (Nat.mem_divisors.mp ha).2⟩
  rw [hq.divisors, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with ht | ht <;> subst t
  · have hprod : k * q = a * ((k / a) * q) := by rw [← mul_assoc, hfac]
    rw [mul_one, hprod, Nat.mul_div_cancel_left _ hapos]
    exact h a ha
  · have hprod : k * q = (a * q) * (k / a) := by
      calc
        k * q = (a * (k / a)) * q := by rw [hfac]
        _ = (a * q) * (k / a) := by ac_rfl
    rw [hprod, Nat.mul_div_cancel_left _ (Nat.mul_pos hapos hq.pos), add_comm]
    have hdiv : k / (k / a) = a := by
      nth_rw 1 [← hfac]
      exact Nat.mul_div_cancel _ (Nat.pos_of_mem_divisors hcomp)
    simpa only [hdiv] using h (k / a) hcomp

private theorem positive_cases (H : KTuple) (n : ℕ) :
    ∃ k : ℕ, k.primeFactors.card = n + 1 ∧ Squarefree k ∧ 2 ∣ k ∧ Good k := by
  induction n with
  | zero =>
    refine ⟨2, by simp [Nat.prime_two], (Nat.prime_iff.mp Nat.prime_two).squarefree,
      dvd_rfl, ?_⟩
    intro d hd
    rw [Nat.prime_two.divisors, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> decide
  | succ n ih =>
    obtain ⟨k, hcard, hk, he, _⟩ := ih
    obtain ⟨q, hlt, hq, hforms⟩ := nextPrime H hk he
    have hnd : ¬ q ∣ k := fun hd =>
      (not_le_of_gt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hk.ne_zero) hd)
    have hc := (hq.coprime_iff_not_dvd.mpr hnd).symm
    refine ⟨k * q, ?_, (Nat.squarefree_mul hc).2
      ⟨hk, (Nat.prime_iff.mp hq).squarefree⟩, dvd_mul_of_dvd_left he q, good_mul hq hforms⟩
    rw [hc.primeFactors_mul, hq.primeFactors, Finset.union_comm, Finset.singleton_union,
      Finset.card_insert_of_notMem (fun hm => hnd (Nat.dvd_of_mem_primeFactors hm)), hcard]

end OMA.S_oeis_a293756

open OMA.S_oeis_a293756 in
theorem OMA.solution : type_of% @OMA.S_oeis_a293756.main := by
  intro H n
  cases n with
  | zero =>
    refine ⟨1, by simp, ?_⟩
    intro d hd
    simp at hd
    subst d
    decide
  | succ n =>
    obtain ⟨k, hc, _, _, hg⟩ := positive_cases H n
    exact ⟨k, hc, hg⟩
