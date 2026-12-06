import OMAStatements.S_mo_423860
import Mathlib

namespace M423860F
open Mo423860

def p {d : ℕ} (u : Exponents d) (i : ℕ) : ℕ := if u.a ≤ i then u.c.choose (i - u.a) else 0

theorem p_eq_coeff {d : ℕ} (u : Exponents d) (i : ℕ) :
    p u i = ((Polynomial.X : Polynomial ℕ) ^ u.a * (1 + Polynomial.X) ^ u.c).coeff i := by
  rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_one_add_X_pow]; rfl

theorem q_coeff {d : ℕ} (v : Exponents d) (i : ℕ) (hi : i ≤ d) :
    ((Polynomial.X : Polynomial ℕ) ^ v.b * (1 + Polynomial.X) ^ v.c).coeff (d - i) = p v i := by
  have ht := v.total
  rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_one_add_X_pow]
  unfold p
  by_cases h1 : v.a ≤ i <;> by_cases h2 : v.b ≤ d - i
  · rw [if_pos h1, if_pos h2]; exact Nat.choose_symm_of_eq_add (by omega)
  · rw [if_pos h1, if_neg h2, Nat.choose_eq_zero_of_lt (by omega)]
  · rw [if_neg h1, if_pos h2, Nat.choose_eq_zero_of_lt (by omega)]; simp
  · rw [if_neg h1, if_neg h2]

theorem dc_eq {d : ℕ} (u v : Exponents d) :
    decorationCount u v = ∑ i ∈ Finset.range (d + 1), p u i * p v i := by
  have key : ((Polynomial.X : Polynomial ℕ) ^ u.a * (1 + Polynomial.X) ^ u.c) *
      ((Polynomial.X : Polynomial ℕ) ^ v.b * (1 + Polynomial.X) ^ v.c) =
      Polynomial.X ^ (u.a + v.b) * (1 + Polynomial.X) ^ (u.c + v.c) := by ring
  have h1 := congrArg (fun q => Polynomial.coeff q d) key
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Polynomial.coeff_X_pow_mul', Polynomial.coeff_one_add_X_pow] at h1
  simp only [Nat.cast_id, Nat.succ_eq_add_one] at h1
  unfold decorationCount
  rw [← h1]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ d := by simp at hi; omega
  rw [q_coeff v i hi', ← p_eq_coeff]

noncomputable def mono (d i : ℕ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (d - i)

theorem binary_eq {d : ℕ} (u : Exponents d) :
    binary u = ∑ i : Fin (d + 1), ((p u i : ℕ) : ℂ) • mono d i := by
  have ht := u.total
  rw [Fin.sum_univ_eq_sum_range (fun i => ((p u i : ℕ) : ℂ) • mono d i) (d + 1)]
  have hd : d + 1 = u.a + ((u.c + 1) + u.b) := by omega
  rw [hd, Finset.sum_range_add, Finset.sum_range_add]
  have z1 : ∑ x ∈ Finset.range u.a, ((p u x : ℕ) : ℂ) • mono d x = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have : ¬ u.a ≤ i := by simp at hi; omega
    simp [p, this]
  have z3 : ∑ x ∈ Finset.range u.b, ((p u (u.a + (u.c + 1 + x)) : ℕ) : ℂ) •
      mono d (u.a + (u.c + 1 + x)) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have : p u (u.a + (u.c + 1 + i)) = 0 := by
      unfold p
      rw [if_pos (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp [this]
  rw [z1, z3, zero_add, add_zero]
  unfold binary
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ u.c := by simp at hk; omega
  have hp : p u (u.a + k) = u.c.choose k := by
    unfold p; rw [if_pos (by omega), Nat.add_sub_cancel_left]
  have hm : d - (u.a + k) = u.b + (u.c - k) := by omega
  rw [hp, mono, hm, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  ring

noncomputable def w {d : ℕ} (u : Exponents d) : EuclideanSpace ℂ (Fin (d + 1)) :=
  WithLp.toLp 2 (fun i : Fin (d + 1) => ((p u i : ℕ) : ℂ))

theorem inner_w {d : ℕ} (u v : Exponents d) :
    inner ℂ (w u) (w v) = ((decorationCount u v : ℕ) : ℂ) := by
  rw [dc_eq, ← Fin.sum_univ_eq_sum_range (fun i => p u i * p v i) (d + 1)]
  simp [w, PiLp.inner_apply, mul_comm]

noncomputable def phi (d : ℕ) : EuclideanSpace ℂ (Fin (d + 1)) →ₗ[ℂ] MvPolynomial (Fin 2) ℂ :=
  (Fintype.linearCombination ℂ (fun i : Fin (d + 1) => mono d i)).comp
    (WithLp.linearEquiv 2 ℂ (Fin (d + 1) → ℂ)).toLinearMap

theorem phi_w {d : ℕ} (u : Exponents d) : phi d (w u) = binary u := by
  rw [binary_eq]
  simp [phi, w, Fintype.linearCombination_apply]

theorem mono_li (d : ℕ) : LinearIndependent ℂ (fun i : Fin (d + 1) => mono d i) := by
  let g : Fin (d + 1) → (Fin 2 →₀ ℕ) := fun i =>
    Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (d - i)
  have hg : Function.Injective g := by
    intro i j hij
    have := congrArg (fun f => f 0) hij
    simp [g] at this
    exact Fin.ext this
  have h := (MvPolynomial.basisMonomials (Fin 2) ℂ).linearIndependent.comp g hg
  have e : (fun i : Fin (d + 1) => mono d i) = (MvPolynomial.basisMonomials (Fin 2) ℂ) ∘ g := by
    funext i
    simp [mono, g, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul]
  rw [e]; exact h

theorem phi_inj (d : ℕ) : Function.Injective (phi d) := by
  unfold phi
  rw [LinearMap.coe_comp]
  exact (mono_li d).fintypeLinearCombination_injective.comp
    (WithLp.linearEquiv 2 ℂ (Fin (d + 1) → ℂ)).injective

theorem balance_ne_zero_iff {d : ℕ} (t : Finset (Exponents d)) :
    matchingBalance t ≠ 0 ↔ LinearIndependent ℂ (fun u : t => binary u.1) := by
  classical
  have hdet : matchingBalance t =
      (Matrix.of fun i j : t => (decorationCount i.1 j.1 : ℤ)).det := by
    simp [matchingBalance, Matrix.det_apply, Units.smul_def]
  have hcast : ((matchingBalance t : ℤ) : ℂ) = (Matrix.gram ℂ (fun u : t => w u.1)).det := by
    rw [hdet]
    change (Int.castRingHom ℂ) _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.gram_apply, inner_w]
  have e1 : matchingBalance t ≠ 0 ↔ (Matrix.gram ℂ (fun u : t => w u.1)).det ≠ 0 := by
    rw [← hcast]; exact_mod_cast Iff.rfl
  rw [e1, Matrix.det_gram_ne_zero_iff_linearIndependent]
  have e : (phi d ∘ fun u : t => w u.1) = fun u : t => binary u.1 := by
    funext u; simp [phi_w]
  constructor
  · intro h
    have := h.map' (phi d) (LinearMap.ker_eq_bot.2 (phi_inj d))
    rw [e] at this; exact this
  · intro h
    apply LinearIndependent.of_comp (phi d)
    rw [e]; exact h

theorem card_eq_finrank {d : ℕ} (t : Finset (Exponents d))
    (h : LinearIndependent ℂ (fun u : t => binary u.1)) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (fun u : t => binary u.1))) = t.card := by
  rw [finrank_span_eq_card h, Fintype.card_coe]

end M423860F

open Mo423860 M423860F in
theorem OMA.solution : type_of% @OMA.S_mo_423860.main := by
  intro d s
  classical
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (binary '' (s : Set (Exponents d)))) :=
    FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image _)
  apply le_antisymm
  · obtain ⟨b, hbs, -, hspan, hli⟩ := exists_linearIndepOn_extension (K := ℂ) (v := binary)
      (s := (∅ : Set (Exponents d))) (t := (s : Set (Exponents d))) (linearIndepOn_empty ℂ binary)
      (Set.empty_subset _)
    let t := s.filter (· ∈ b)
    have ht : (t : Set (Exponents d)) = b := by
      ext x
      simp only [t, Finset.coe_filter, Set.mem_ofPred_eq]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨hbs h, h⟩
    have hli' : LinearIndependent ℂ (fun u : t => binary u.1) := by
      have : LinearIndepOn ℂ binary (t : Set (Exponents d)) := by rw [ht]; exact hli
      exact this
    have hsp : Submodule.span ℂ (binary '' (s : Set (Exponents d))) =
        Submodule.span ℂ (Set.range (fun u : t => binary u.1)) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        refine hspan.trans (Submodule.span_mono ?_)
        rintro _ ⟨x, hx, rfl⟩
        rw [← ht] at hx
        exact ⟨⟨x, hx⟩, rfl⟩
      · apply Submodule.span_mono
        rintro _ ⟨u, rfl⟩
        exact ⟨u.1, Finset.mem_coe.2 (Finset.filter_subset _ _ u.2), rfl⟩
    rw [hsp, card_eq_finrank t hli']
    apply Finset.le_sup_of_le (b := t) (Finset.mem_powerset.2 (Finset.filter_subset _ _))
    rw [if_neg ((balance_ne_zero_iff t).2 hli')]
  · apply Finset.sup_le
    intro t ht
    split_ifs with h0
    · exact Nat.zero_le _
    · have hli := (balance_ne_zero_iff t).1 h0
      rw [← card_eq_finrank t hli]
      apply Submodule.finrank_mono
      apply Submodule.span_mono
      rintro _ ⟨u, rfl⟩
      exact ⟨u.1, Finset.mem_powerset.1 ht u.2, rfl⟩
