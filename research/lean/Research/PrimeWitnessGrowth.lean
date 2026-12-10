import Research.BoundedBaseObstruction

/-! An exponential bound on the first A283450 exponent defeating bounded prime bases. -/
namespace PrimeWitnessGrowth

open Finset BoundedBaseObstruction

private def primePeriod (B : ℕ) := ∏ p ∈ Nat.primesLE B, divisor p * (divisor p).totient

private theorem factors (B p : ℕ) (hp : p.Prime) (hpB : p ≤ B) :
    divisor p * (divisor p).totient ∣ primePeriod B :=
  Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

private theorem periodPositive (B : ℕ) : 0 < primePeriod B :=
  Finset.prod_pos fun _ _ => Nat.mul_pos (Nat.succ_pos _) (Nat.totient_pos.mpr (Nat.succ_pos _))

private theorem divisorBounds {p : ℕ} (hp : p.Prime) : p ≤ divisor p ∧ divisor p ≤ 2*p^2 := by
  have h := Nat.le_self_pow (by decide : 2 ≠ 0) p
  have := hp.two_le
  unfold divisor
  omega

private theorem periodBound (B : ℕ) : primePeriod B ≤ 1024^B := by
  let S := Nat.primesLE B
  have hsub : S ⊆ Icc 1 B := by
    intro p hp
    obtain ⟨hr,hp⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨hp.pos, by have := mem_range.mp hr; omega⟩
  have hc : S.card ≤ B := by simpa [Nat.card_Icc] using card_le_card hsub
  have hprod : ∏ p ∈ S, p = primorial B := rfl
  calc
    primePeriod B ≤ ∏ p ∈ S, (4*p^4) := by
      apply Finset.prod_le_prod'
      intro p hp
      have hb := (divisorBounds (mem_filter.mp hp).2).2
      calc
        _ ≤ (2*p^2)*(2*p^2) := Nat.mul_le_mul hb ((Nat.totient_le _).trans hb)
        _ = _ := by ring
    _ = 4^S.card * (primorial B)^4 := by rw [prod_mul_distrib, prod_const, prod_pow, hprod]
    _ ≤ 4^B * (4^B)^4 := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hc)
      (Nat.pow_le_pow_left (primorial_le_four_pow B) 4)
    _ = 1024^B := by rw [← pow_mul, Nat.mul_comm B 4, pow_mul, ← mul_pow]; norm_num

private theorem primeTooSmall {p B : ℕ} (hp : p.Prime) (hpB : p ≤ B) :
    let n := 2 + primePeriod B
    ¬ (n*(p^n-1)+1).Prime := by
  dsimp only
  intro hv
  let T := primePeriod B
  have hpos : 0 < T := periodPositive B
  have hd := factors B p hp hpB
  have hr : divisor p + 1 = 2*p^2 := by
    have h := Nat.le_self_pow (by decide : 2 ≠ 0) p
    have := hp.pos
    unfold divisor
    omega
  have hc : p.Coprime (divisor p) := by
    apply Nat.coprime_of_mul_modEq_one (2*p)
    have hmod : divisor p + 1 ≡ 1 [MOD divisor p] := by simp [Nat.ModEq]
    rwa [hr, show 2*p^2 = p*(2*p) by ring] at hmod
  have hdiv := anchor_divides (h:=2) hp.pos hc (dvd_refl (divisor p))
    ((dvd_mul_right _ _).trans hd) ((dvd_mul_left _ _).trans hd)
  have hlt : divisor p < (2+T)*(p^(2+T)-1)+1 :=
    value_strict_exp hp.two_le (by decide) (by omega)
  have hlarge := (divisorBounds hp).1
  have := hp.two_le
  rcases (Nat.dvd_prime hv).mp hdiv with eh | eh
  · omega
  · exact (Nat.ne_of_lt hlt) eh

/-- An exponent no larger than two plus 1024 to the base cutoff excludes all
prime witnesses at or below that cutoff. -/
theorem exponential_obstruction (B : ℕ) :
    ∃ n : ℕ, 2 < n ∧ n ≤ 2+1024^B ∧
      ∀ p : ℕ, p.Prime → (n*(p^n-1)+1).Prime → B < p := by
  refine ⟨2+primePeriod B, by have := periodPositive B; omega, Nat.add_le_add_left (periodBound B) 2, ?_⟩
  intro p hp hv
  exact lt_of_not_ge (fun h => primeTooSmall hp h hv)

/-- If every positive exponent has a prime witness, every choice of witnesses,
including the least, has logarithmic lower growth along an unbounded subsequence. -/
theorem logarithmic_lower_growth (f : ℕ → ℕ)
    (hf : ∀ n ≥ 1, (f n).Prime ∧ (n*((f n)^n-1)+1).Prime) (L : ℕ) :
    ∃ n > L, L < f n ∧ Nat.log 1024 (n-2) < f n ∧ n ≤ 2+1024^(f n-1) := by
  obtain ⟨p,hpL,hp⟩ := Nat.exists_infinite_primes (L+1)
  let n := 2+primePeriod p
  have hdiv : divisor p ∣ primePeriod p := (dvd_mul_right _ _).trans (factors p p hp le_rfl)
  have hnp := (divisorBounds hp).1.trans (Nat.le_of_dvd (periodPositive p) hdiv)
  have hn : L < n := by dsimp [n]; omega
  have ⟨hq,hv⟩ := hf n (by omega)
  have hw : p < f n := lt_of_not_ge (fun h => primeTooSmall hq h hv)
  have hbd : n-2 ≤ 1024^p := by simpa [n] using periodBound p
  have hl : Nat.log 1024 (n-2) ≤ p := by
    simpa only [Nat.log_pow (by decide : 1 < 1024)] using Nat.log_mono_right (b := 1024) hbd
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 1024) (show p ≤ f n-1 by omega)
  exact ⟨n,hn,by omega,lt_of_le_of_lt hl hw, by omega⟩

end PrimeWitnessGrowth
