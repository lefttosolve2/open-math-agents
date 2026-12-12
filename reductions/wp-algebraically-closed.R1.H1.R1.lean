import OMAReductions.R_wp_algebraically_closed_R1

/-!
# Power maps and the remaining irreducible degrees in the symmetric minimal-field case

Every positive power map on an infinite minimal field is surjective. Its image is
first-order definable and infinite because each fiber is the root set of a nonzero
polynomial. If the cofinite image omitted a nonzero element, its multiplicative
translate by that element would be infinite and disjoint from it.

In characteristic zero the quadratic formula then provides roots in degree two.
The remaining steps concern odd degrees at least three and even degrees at least
four, both with surjectivity of every positive power map available.
-/

namespace OMA.R_wp_algebraically_closed_R1_H1_R1

open FirstOrder FirstOrder.Language Filter Polynomial
open OMA.S_wp_algebraically_closed (IsMinimalField)

section Powers

variable {K : Type} [Field K] [Ring.CompatibleRing K]

private def powerTerm {α : Type} (x : ring.Term α) : ℕ → ring.Term α
  | 0 => 1
  | n + 1 => powerTerm x n * x

private theorem realize_powerTerm {α : Type} (v : α → K) (x : ring.Term α) (n : ℕ) :
    (powerTerm x n).realize v = x.realize v ^ n := by
  induction n with
  | zero => simp [powerTerm, Ring.realize_one]
  | succ n ih => simp only [powerTerm, Ring.realize_mul, ih, pow_succ]

private theorem definable_range_pow (n : ℕ) :
    (Set.univ : Set K).Definable₁ ring (Set.range fun x : K => x ^ n) := by
  let α := Fin 1 ⊕ Unit
  have h0 : (∅ : Set K).Definable ring
      {v : α → K | (v (.inr ())) ^ n = v (.inl 0)} := by
    rw [Set.empty_definable_iff]
    refine ⟨(powerTerm (Term.var (.inr ())) n).equal (Term.var (.inl 0)), ?_⟩
    ext v
    simp [Formula.realize_equal, realize_powerTerm]
  have h := h0.mono (Set.empty_subset (Set.univ : Set K))
  have he := h.exists_of_finite
  change (Set.univ : Set K).Definable ring {v : Fin 1 → K | v 0 ∈ Set.range fun x : K => x ^ n}
  convert he using 1
  ext v
  exact ⟨fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩, fun ⟨u, hu⟩ => ⟨u (), hu⟩⟩

/-- Multiplicative divisibility is an unconditional consequence of infinite minimality. -/
theorem surjective_pow_of_minimal [Infinite K] (hm : IsMinimalField K) {n : ℕ} (hn : 0 < n) :
    Function.Surjective (fun x : K => x ^ n) := by
  let S : Set K := Set.range fun x : K => x ^ n
  have hs : S.Infinite := by
    intro hfin
    apply Set.infinite_univ (α := K)
    apply Set.Finite.of_finite_fibers (s := (Set.univ : Set K)) (fun x => x ^ n)
      (by simpa [S] using hfin)
    intro y _
    have hne : (X ^ n - C y : K[X]) ≠ 0 := by
      intro e
      have hcoeff := congrArg (fun p : K[X] => p.coeff n) e
      simpa [Polynomial.coeff_X_pow, Polynomial.coeff_C_of_ne_zero hn.ne'] using hcoeff
    have hf := Polynomial.finite_setOfPred_isRoot hne
    convert hf using 1
    ext x
    simp [Polynomial.IsRoot, sub_eq_zero]
  have hco : Sᶜ.Finite := (hm S (definable_range_pow n)).resolve_left hs
  intro a
  by_contra ha
  have ha' : a ≠ 0 := by
    intro e
    exact ha ⟨0, by simpa [hn.ne'] using e.symm⟩
  have hdisjoint : (fun x => a * x) '' (S \ {0}) ⊆ Sᶜ := by
    rintro _ ⟨_, ⟨⟨x, rfl⟩, hx⟩, rfl⟩ hy
    obtain ⟨z, hz⟩ := hy
    have hx' : x ^ n ≠ 0 := hx
    apply ha
    refine ⟨z / x, ?_⟩
    change z ^ n = a * x ^ n at hz
    change (z / x) ^ n = a
    rw [div_pow, hz, mul_div_cancel_right₀ _ hx']
  have hnonzero : (S \ {0}).Infinite := hs.sdiff (Set.finite_singleton 0)
  have himage : ((fun x => a * x) '' (S \ {0})).Infinite :=
    hnonzero.image (mul_right_injective₀ ha').injOn
  exact himage (hco.subset hdisjoint)

end Powers

private theorem root_of_monic_quadratic {K : Type} [Field K] [CharZero K]
    (hs : Function.Surjective (fun x : K => x ^ 2)) (p : K[X])
    (hm : p.Monic) (hd : p.natDegree = 2) : ∃ x, p.eval x = 0 := by
  have hf : p = C 1 * X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
    have h2 : p.coeff 2 = 1 := by
      change p.leadingCoeff = 1 at hm
      simpa [Polynomial.leadingCoeff, hd] using hm
    calc
      p = ∑ i ∈ Finset.range 3, C (p.coeff i) * X ^ i :=
        p.as_sum_range_C_mul_X_pow' (by omega)
      _ = _ := by simp [Finset.sum_range_succ, h2]; ring
  obtain ⟨s, hs'⟩ := hs (discrim 1 (p.coeff 1) (p.coeff 0))
  obtain ⟨x, hx⟩ := exists_quadratic_eq_zero (one_ne_zero : (1 : K) ≠ 0)
    ⟨s, by simpa [pow_two] using hs'.symm⟩
  refine ⟨x, ?_⟩
  conv_lhs => rw [hf]
  simpa [pow_two] using hx

/-- Odd irreducible degrees beyond the linear case. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Ring.CompatibleRing K] [CharZero K] [Infinite K],
    IsMinimalField K →
    (∀ r : K → K → Prop, (Set.univ : Set K).Definable₂ ring {p | r p.1 p.2} →
      ((∀ᶠ x in cofinite, ∀ᶠ y in cofinite, r x y) ↔
        (∀ᶠ y in cofinite, ∀ᶠ x in cofinite, r x y))) →
    (∀ n : ℕ, 0 < n → Function.Surjective fun x : K => x ^ n) →
    ∀ p : K[X], p.Monic → Irreducible p → 3 ≤ p.natDegree → Odd p.natDegree →
      ∃ x, p.eval x = 0

/-- Even irreducible degrees beyond the quadratic case. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Ring.CompatibleRing K] [CharZero K] [Infinite K],
    IsMinimalField K →
    (∀ r : K → K → Prop, (Set.univ : Set K).Definable₂ ring {p | r p.1 p.2} →
      ((∀ᶠ x in cofinite, ∀ᶠ y in cofinite, r x y) ↔
        (∀ᶠ y in cofinite, ∀ᶠ x in cofinite, r x y))) →
    (∀ n : ℕ, 0 < n → Function.Surjective fun x : K => x ^ n) →
    ∀ p : K[X], p.Monic → Irreducible p → 4 ≤ p.natDegree → Even p.natDegree →
      ∃ x, p.eval x = 0

theorem main : H1 → H2 → OMA.R_wp_algebraically_closed_R1.H1 := by
  intro oddRoots evenRoots K _ _ _ _ hm hsym
  have hpowers (n : ℕ) (hn : 0 < n) := surjective_pow_of_minimal hm hn
  apply IsAlgClosed.of_exists_root K
  intro p hmonic hirred
  have hpos := hirred.natDegree_pos
  by_cases hlinear : p.natDegree = 1
  · apply Polynomial.exists_root_of_degree_eq_one
    rw [Polynomial.degree_eq_natDegree hirred.ne_zero, hlinear]
    rfl
  by_cases hquad : p.natDegree = 2
  · exact root_of_monic_quadratic (hpowers 2 (by decide)) p hmonic hquad
  rcases Nat.even_or_odd p.natDegree with heven | hodd
  · exact evenRoots K hm hsym hpowers p hmonic hirred (by grind [Even]) heven
  · exact oddRoots K hm hsym hpowers p hmonic hirred (by omega) hodd

end OMA.R_wp_algebraically_closed_R1_H1_R1
