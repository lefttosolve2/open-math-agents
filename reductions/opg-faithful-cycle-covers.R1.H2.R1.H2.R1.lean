import OMAReductions.R_opg_faithful_cycle_covers_R1_H2_R1

/-!
# Primitive half-demands for faithful cycle covers

Dividing a common factor out of the half-demands preserves admissibility:
cut parity follows from evenness of the resulting demands, and every cut
inequality cancels the same positive factor. A faithful cover of the divided
weighting can be repeated to recover the original multiplicities. Descent on
the total half-demand therefore reduces to primitive weightings. We also
reuse @shc261392's even-threshold case from the parent reduction.
-/

open private OMA.R_opg_faithful_cycle_covers_R1_H2_R1.level_even_faithful_cover from
  OMAReductions.R_opg_faithful_cycle_covers_R1_H2_R1

namespace OMA.R_opg_faithful_cycle_covers_R1_H2_R1_H2_R1

open Finset OMA.S_opg_faithful_cycle_covers

private def weight {E : Type} (q : E → ℕ) (e : E) : ℤ := 2 * (q e : ℤ)

private def Cover {V E : Type} [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (p : E → ℤ) : Prop :=
  ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
    ∀ e, ((L.filter fun C => e ∈ C).card : ℤ) = p e

private def OddLevel {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (p : E → ℤ) : Prop :=
  ¬ (∀ t : ℕ, IsEven ends (univ.filter fun e => 2 * ((t : ℤ) + 1) ≤ p e))

/-- The small-demand case with at least one demand exactly two. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (ends : E → Sym2 V),
    3 ≤ Fintype.card V → (∀ e, ¬ (ends e).IsDiag) →
    ∀ q : E → ℕ, Admissible ends (weight q) → OddLevel ends (weight q) →
    (∀ e, q e ≤ 2) → (∃ e, q e = 1) → Cover ends (weight q)

/-- The large-demand case with no common divisor greater than one in the half-demands. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (ends : E → Sym2 V),
    3 ≤ Fintype.card V → (∀ e, ¬ (ends e).IsDiag) →
    ∀ q : E → ℕ, Admissible ends (weight q) → OddLevel ends (weight q) →
    (∃ e, 3 ≤ q e) → (∀ k : ℕ, 1 < k → ∃ e, ¬ k ∣ q e) → Cover ends (weight q)

section

variable {V E : Type}

private theorem weight_even (q : E → ℕ) (e : E) : Even (weight q e) := by
  exact ⟨q e, by simp [weight, two_mul]⟩

private theorem divide_admissible [Fintype E] (ends : E → Sym2 V) (p : E → ℤ)
    (q : E → ℕ) (k : ℕ)
    (hk : 0 < k) (heq : ∀ e, p e = (k : ℤ) * weight q e) (ha : Admissible ends p) :
    Admissible ends (weight q) := by
  refine ⟨fun e => by simp [weight], ?_, ?_⟩
  · intro X
    rw [show (∑ e ∈ cut ends X, weight q e) = 2 * ∑ e ∈ cut ends X, (q e : ℤ) by
      simp only [weight, Finset.mul_sum]]
    exact even_two.mul_right _
  · intro X e he
    have hs : (∑ f ∈ cut ends X, p f) = (k : ℤ) * ∑ f ∈ cut ends X, weight q f := by
      simp only [heq, Finset.mul_sum]
    have h := ha.2.2 X e he
    rw [heq e, hs, mul_left_comm] at h
    exact le_of_mul_le_mul_left h (show (0 : ℤ) < k by exact_mod_cast hk)

variable [DecidableEq V] [DecidableEq E]

private theorem repeat_cover (ends : E → Sym2 V) (p : E → ℤ) (q : E → ℕ) (k : ℕ)
    (heq : ∀ e, p e = (k : ℤ) * weight q e) : Cover ends (weight q) → Cover ends p := by
  rintro ⟨L, hL, cnt⟩
  refine ⟨k • L, fun C hC => hL C (Multiset.mem_of_mem_nsmul hC), ?_⟩
  intro e
  rw [Multiset.filter_nsmul, Multiset.card_nsmul, Nat.cast_mul, cnt, heq]

private theorem cover_after_descent [Fintype V] [Fintype E] (h1 : H1) (h2 : H2) (ends : E → Sym2 V)
    (hV : 3 ≤ Fintype.card V) (hdiag : ∀ e, ¬ (ends e).IsDiag) :
    ∀ (n : ℕ) (q : E → ℕ), (∑ e, q e) = n → Admissible ends (weight q) →
      Cover ends (weight q) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q hsum ha
    by_cases hn : n = 0
    · have hzero : ∀ e, q e = 0 := by
        intro e
        have hle := single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (mem_univ e)
        omega
      exact ⟨0, by simp, by simp [weight, hzero]⟩
    by_cases hlevel : OddLevel ends (weight q)
    swap
    · exact OMA.R_opg_faithful_cycle_covers_R1_H2_R1.level_even_faithful_cover ends _ ha
        (weight_even q) (not_not.mp hlevel)
    by_cases hp : ∀ k : ℕ, 1 < k → ∃ e, ¬ k ∣ q e
    · by_cases hlarge : ∃ e, 3 ≤ q e
      · exact h2 V E ends hV hdiag q ha hlevel hlarge hp
      · have hsmall (e : E) : q e ≤ 2 := by
          have he : ¬ 3 ≤ q e := fun h => hlarge ⟨e, h⟩
          omega
        obtain ⟨e, he⟩ := hp 2 (by decide)
        have he1 : q e = 1 := by
          have hle := hsmall e
          omega
        exact h1 V E ends hV hdiag q ha hlevel hsmall ⟨e, he1⟩
    push Not at hp
    obtain ⟨k, hk, hdiv⟩ := hp
    choose r hr using hdiv
    have hscale (e : E) : weight q e = (k : ℤ) * weight r e := by
      simp only [weight, hr, Nat.cast_mul]
      ring
    have htotal : n = k * ∑ e, r e := by
      rw [← hsum]
      simp only [hr, Finset.mul_sum]
    have hlt : (∑ e, r e) < n := by
      have hpos : 0 < ∑ e, r e := by
        by_contra! h
        rw [Nat.eq_zero_of_le_zero h, mul_zero] at htotal
        exact hn htotal
      calc
        (∑ e, r e) = 1 * ∑ e, r e := by simp
        _ < k * ∑ e, r e := Nat.mul_lt_mul_of_pos_right hk hpos
        _ = n := htotal.symm
    exact repeat_cover ends _ r k hscale <|
      ih _ hlt r rfl (divide_admissible ends _ r k (by omega) hscale ha)

end

theorem main : H1 → H2 → OMA.R_opg_faithful_cycle_covers_R1_H2_R1.H2 := by
  intro h1 h2 V E _ _ _ _ ends hV hdiag p ha heven _ _ _
  have hex (e : E) : ∃ q : ℕ, p e = 2 * (q : ℤ) := by
    obtain ⟨k, hk⟩ := heven e
    have hnonneg := ha.1 e
    exact ⟨k.toNat, by omega⟩
  choose q hq using hex
  have heq : p = weight q := funext hq
  subst p
  exact cover_after_descent h1 h2 ends hV hdiag _ q rfl ha

end OMA.R_opg_faithful_cycle_covers_R1_H2_R1_H2_R1
