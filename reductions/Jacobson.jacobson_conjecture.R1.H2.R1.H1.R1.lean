import OMAReductions.R_Jacobson_jacobson_conjecture_R1_H2_R1

-- Reduction Jacobson.jacobson_conjecture.R1.H2.R1.H1.R1 of step Jacobson.jacobson_conjecture.R1.H2.R1.H1
-- Credit: @para1lel

namespace OMA.R_Jacobson_jacobson_conjecture_R1_H2_R1_H1_R1

private theorem central_layer_separated {S : Type*} [Ring S] (c t : S)
    (hc : ∀ r : S, Commute c r) (ht : t ≠ 0) (htc : t * c = 0)
    (hquot : ∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ →
      Jacobson.JacobsonConjectureFor (S ⧸ I))
    {x : S} (hx : ∀ n : ℕ, ∃ y ∈ Ring.jacobson S ^ n, y * c = x) : x = 0 := by
  let A : Ideal S := LinearMap.ker (LinearMap.mulRight S c)
  let _ : A.IsTwoSided := ⟨fun {y} r hy => by
    change y * c = 0 at hy
    change y * r * c = 0
    rw [mul_assoc, ← (hc r).eq, ← mul_assoc, hy, zero_mul]⟩
  have hA : A ≠ ⊥ := fun h => ht (Ideal.mem_bot.mp (h ▸ (show t ∈ A from htc)))
  let q := Ideal.Quotient.mk A
  let _ : RingHomSurjective q := ⟨Ideal.Quotient.mk_surjective⟩
  have hpow (n : ℕ) : Ring.jacobson S ^ n ≤ Ideal.comap q (Ring.jacobson (S ⧸ A) ^ n) := by
    induction n with
    | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
    | succ n ih =>
      rw [Submodule.pow_succ, Submodule.pow_succ]
      apply Ideal.mul_le.mpr
      intro a ha b hb
      change q (a * b) ∈ Ring.jacobson (S ⧸ A) ^ n * Ring.jacobson (S ⧸ A)
      rw [map_mul]
      exact Ideal.mul_mem_mul (ih ha) (Ring.le_comap_jacobson q hb)
  obtain ⟨y, _, hy⟩ := hx 0
  have hyq : q y ∈ ⨅ n : ℕ, Ring.jacobson (S ⧸ A) ^ n := by
    apply Ideal.mem_iInf.mpr
    intro n
    obtain ⟨z, hz, hzmul⟩ := hx n
    have hyz : y - z ∈ A := by
      change (y - z) * c = 0
      rw [sub_mul, hy, hzmul, sub_self]
    have hyzq : q y = q z := by
      have hzero := Ideal.Quotient.eq_zero_iff_mem.mpr hyz
      change q (y - z) = 0 at hzero
      simpa only [map_sub, sub_eq_zero] using hzero
    rw [hyzq]
    exact hpow n hz
  have hzero : (⨅ n : ℕ, Ring.jacobson (S ⧸ A) ^ n) = ⊥ := hquot A hA
  rw [hzero] at hyq
  have hyA : y ∈ A := Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp hyq)
  exact hy.symm.trans hyA

private theorem monolith_in_central_layer {S : Type*} [Ring S] (M : Ideal S)
    (hmin : ∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → M ≤ I)
    (p k : ℕ) (hp : p.Prime) (hchar : ringChar S = p ^ (k + 2)) :
    M ≤ Ideal.span ({(p : S) ^ (k + 1)} : Set S) := by
  let c : S := (p : S) ^ (k + 1)
  let I : Ideal S := Ideal.span ({c} : Set S)
  let _ : I.IsTwoSided := ⟨fun {y} r hy => by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact Ideal.mem_span_singleton'.mpr ⟨a * r, by
      have hcr : Commute c r := (Nat.cast_commute p r).pow_left (k + 1)
      rw [mul_assoc, ← hcr.eq, ← mul_assoc]⟩⟩
  apply hmin I
  intro hz
  have hc : c = 0 := Ideal.span_singleton_eq_bot.mp hz
  have hd : p ^ (k + 2) ∣ p ^ (k + 1) := by
    rw [← hchar]
    exact ringChar.dvd (by simpa only [Nat.cast_pow] using hc)
  exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right hp.one_lt (by omega)))
    (Nat.le_of_dvd (pow_pos hp.pos _) hd)

/-- Prime characteristic, where the whole ring is an algebra over the prime field. -/
def H1 : Prop :=
  ∀ (S : Type) [Ring S] [IsNoetherianRing S] [IsRightNoetherianRing S],
  ∀ (M : Ideal S) [M.IsTwoSided], M ≠ ⊥ →
    (∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → M ≤ I) →
    M ^ 2 = 0 → Ring.jacobson S * M = 0 → M * Ring.jacobson S = 0 →
    (∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → Jacobson.JacobsonConjectureFor (S ⧸ I)) →
    (¬ ∃ sectionMap : S ⧸ M →+* S, ∀ q, Ideal.Quotient.mk M (sectionMap q) = q) →
    ∀ p : ℕ, p.Prime → ringChar S = p → IsNilpotent (Ring.jacobson S)

/-- In characteristic `p^(k+2)`, lift a monolith element lying in every radical power
through multiplication by `p^(k+1)`, with a lift in each prescribed radical power. -/
def H2 : Prop :=
  ∀ (S : Type) [Ring S] [IsNoetherianRing S] [IsRightNoetherianRing S],
  ∀ (M : Ideal S) [M.IsTwoSided], M ≠ ⊥ →
    (∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → M ≤ I) →
    M ^ 2 = 0 → Ring.jacobson S * M = 0 → M * Ring.jacobson S = 0 →
    (∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → Jacobson.JacobsonConjectureFor (S ⧸ I)) →
    (¬ ∃ sectionMap : S ⧸ M →+* S, ∀ q, Ideal.Quotient.mk M (sectionMap q) = q) →
    ∀ p k : ℕ, p.Prime → ringChar S = p ^ (k + 2) → (∀ x ∈ M, (p : S) * x = 0) →
    M ≤ Ideal.span ({(p : S) ^ (k + 1)} : Set S) →
    ∀ x ∈ M, (∀ n : ℕ, x ∈ Ring.jacobson S ^ n) →
      ∀ n : ℕ, ∃ y ∈ Ring.jacobson S ^ n, y * (p : S) ^ (k + 1) = x

theorem main : H1 → H2 → OMA.R_Jacobson_jacobson_conjecture_R1_H2_R1.H1 := by
  intro primeChar lift S _ _ _ M _ hne hmin hsq hleft hright hquot hsplit p e hp he hchar hkill
  by_cases hprime : e = 1
  · exact primeChar S M hne hmin hsq hleft hright hquot hsplit p hp (by simpa [hprime] using hchar)
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, e = k + 2 := ⟨e - 2, by omega⟩
  by_contra hn
  have hpow (n : ℕ) : M ≤ Ring.jacobson S ^ n := hmin _ (fun h => hn ⟨n, h⟩)
  have hlayer := monolith_in_central_layer M hmin p k hp hchar
  have hpS : (p : S) ≠ 0 := by
    intro hzero
    have hd := ringChar.dvd hzero
    rw [hchar] at hd
    have hlt : p < p ^ (k + 2) := by
      simpa only [pow_one] using Nat.pow_lt_pow_right hp.one_lt (show 1 < k + 2 by omega)
    exact hlt.not_ge (Nat.le_of_dvd hp.pos hd)
  have hc : (p : S) * (p : S) ^ (k + 1) = 0 := by
    rw [← pow_succ', ← Nat.cast_pow, ← hchar, ringChar.Nat.cast_ringChar]
  apply hne (le_antisymm ?_ bot_le)
  intro x hx
  exact Ideal.mem_bot.mpr (central_layer_separated _ (p : S)
    (fun r => (Nat.cast_commute p r).pow_left (k + 1)) hpS hc hquot
    (lift S M hne hmin hsq hleft hright hquot hsplit p k hp hchar hkill hlayer x hx
      (fun n => hpow n hx)))

end OMA.R_Jacobson_jacobson_conjecture_R1_H2_R1_H1_R1
