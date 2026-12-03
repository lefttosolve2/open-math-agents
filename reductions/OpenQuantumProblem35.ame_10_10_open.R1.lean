import FormalConjectures.OpenQuantumProblems.«35»

-- Credit: @ChihweiLHBird

/-!
# AME(10,10) from a signed orthogonal array of index two

A compatible set of signs makes each balanced flattening a direct sum of scaled Hadamard
blocks of order two. Only the support and its rectangle incidences enter the design hypothesis.
-/

open scoped BigOperators
open OpenQuantumProblem35

namespace OMA.R_OpenQuantumProblem35_ame_10_10_open_R1

private theorem sum_on_pair {ι α : Type} [Fintype ι] [AddCommMonoid α] (f : ι → α)
    {a b : ι} (hab : a ≠ b) (h : ∀ t, t ≠ a → t ≠ b → f t = 0) :
    (∑ t, f t) = f a + f b := by
  classical
  calc
    (∑ t, f t) = ∑ t ∈ ({a, b} : Finset ι), f t := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro t _ ht
      exact h t (fun e => ht (by simp [e])) (fun e => ht (by simp [e]))
    _ = f a + f b := by simp [hab]

private theorem sign_cancel (a b c d : ℂ) (ha : a * a = 1) (hc : c * c = 1)
    (h : a * b * c * d = -1) : a * c + b * d = 0 := by
  have hprod : (a * c) * (b * d) = -1 := by
    rw [← h]
    ring
  have hsq : (a * c) * (a * c) = 1 := calc
    (a * c) * (a * c) = (a * a) * (c * c) := by ring
    _ = 1 := by rw [ha, hc, one_mul]
  have hb : b * d = -(a * c) := calc
    b * d = ((a * c) * (a * c)) * (b * d) := by rw [hsq, one_mul]
    _ = (a * c) * ((a * c) * (b * d)) := mul_assoc _ _ _
    _ = -(a * c) := by rw [hprod, mul_neg_one]
  rw [hb, add_neg_cancel]

/-- An index-two support with rectangular balanced flattenings and no odd dependence among its rectangle incidences. Rectangles are represented by their four ordered corners. -/
def H1 : Prop :=
  let word (π : Equiv.Perm (Fin 10)) (x z : Config 5 10) : Config 10 10 :=
    permuteConfig π (combineFirst 5 (by decide) x z)
  ∃ (support : Finset (Config 10 10))
    (rectangles : Finset (Config 10 10 × Config 10 10 × Config 10 10 × Config 10 10)),
    support.card = 200000 ∧
    (∀ π x, ∃ z z', z ≠ z' ∧ ∀ t, word π x t ∈ support ↔ t = z ∨ t = z') ∧
    (∀ π x y, x ≠ y →
      (∀ t, ¬ (word π x t ∈ support ∧ word π y t ∈ support)) ∨
      ∃ z z', z ≠ z' ∧
        (∀ t, (word π x t ∈ support ∧ word π y t ∈ support) ↔ t = z ∨ t = z') ∧
        (word π x z, word π x z', word π y z, word π y z') ∈ rectangles) ∧
    (∀ selected ⊆ rectangles,
      (∀ w, Even (∑ r ∈ selected,
        ((if r.1 = w then 1 else 0) + (if r.2.1 = w then 1 else 0) +
          (if r.2.2.1 = w then 1 else 0) + (if r.2.2.2 = w then 1 else 0)))) →
      Even selected.card)

/-- A finite parity extension statement. Even incidence of every element in a selection of quadruples must force an even number of selected quadruples. Under this condition there is a sign at each element whose product on each quadruple is negative. -/
def H2 : Prop :=
  ∀ (α : Type) [DecidableEq α] (rectangles : Finset (α × α × α × α)),
    (∀ selected ⊆ rectangles,
      (∀ w, Even (∑ r ∈ selected,
        ((if r.1 = w then 1 else 0) + (if r.2.1 = w then 1 else 0) +
          (if r.2.2.1 = w then 1 else 0) + (if r.2.2.2 = w then 1 else 0)))) →
      Even selected.card) →
    ∃ sign : α → ℂ, (∀ w, sign w = 1 ∨ sign w = -1) ∧
      ∀ r ∈ rectangles, sign r.1 * sign r.2.1 * sign r.2.2.1 * sign r.2.2.2 = -1

theorem main : H1 → H2 → type_of% @OpenQuantumProblem35.ame_10_10_open := by
  classical
  intro hsupport hsign
  obtain ⟨support, rectangles, hcard, hrow, hoverlap, hparity⟩ := hsupport
  obtain ⟨sign, hsign_value, hsign_rect⟩ := hsign (Config 10 10) rectangles hparity
  let word (π : Equiv.Perm (Fin 10)) (x z : Config 5 10) : Config 10 10 :=
    permuteConfig π (combineFirst 5 (by decide) x z)
  let c : ℂ := uniformCoeff 200000
  let ψ : StateVector 10 10 := mkStateVector fun w => if w ∈ support then c * sign w else 0
  have hsign_star (w : Config 10 10) : star (sign w) = sign w := by
    rcases hsign_value w with h | h <;> simp [h]
  have hsign_sq (w : Config 10 10) : sign w * sign w = 1 := by
    rcases hsign_value w with h | h <;> simp [h]
  have hcoeff : c * star c = (200000 : ℂ)⁻¹ := by
    simpa only [c, Nat.cast_ofNat] using uniformCoeff_mul_star 200000
  have hpoint (w : Config 10 10) :
      ‖ψ w‖ ^ 2 = if w ∈ support then (200000 : ℝ)⁻¹ else 0 := by
    by_cases hw : w ∈ support
    · rcases hsign_value w with h | h <;> simp [ψ, hw, h, c, uniformCoeff_norm_sq]
    · simp [ψ, hw]
  refine ⟨ψ, (isNormalized_iff_norm_sq_eq_one ψ).2 ?_, ?_⟩
  · calc
      ‖ψ‖ ^ 2 = ∑ w : Config 10 10, ‖ψ w‖ ^ 2 := by
        simpa using EuclideanSpace.norm_sq_eq ψ
      _ = ∑ _w ∈ support, (200000 : ℝ)⁻¹ := by
        simp [hpoint]
      _ = 1 := by simp [Finset.sum_const, nsmul_eq_mul, hcard]
  intro π
  unfold HasMaximallyMixedFirstReduction
  ext x y
  rw [maximallyMixed_apply]
  change (∑ t : Config 5 10, ψ (word π x t) * star (ψ (word π y t))) = _
  have hentry (w : Config 10 10) : ψ w = if w ∈ support then c * sign w else 0 := rfl
  have hsupported (w : Config 10 10) (hw : w ∈ support) : ψ w = c * sign w :=
    (hentry w).trans (if_pos hw)
  have hzero (t : Config 5 10)
      (h : ¬ (word π x t ∈ support ∧ word π y t ∈ support)) :
      ψ (word π x t) * star (ψ (word π y t)) = 0 := by
    by_cases hx : word π x t ∈ support
    · have hy : word π y t ∉ support := fun hy => h ⟨hx, hy⟩
      simp [hentry, hy]
    · simp [hentry, hx]
  by_cases hxy : x = y
  · subst y
    obtain ⟨a, b, hab, hpair⟩ := hrow π x
    have hsum := sum_on_pair (fun t => ψ (word π x t) * star (ψ (word π x t))) hab
      (fun t hta htb => hzero t (fun ht => Or.elim ((hpair t).1 ht.1) hta htb))
    have ha : word π x a ∈ support := (hpair a).2 (Or.inl rfl)
    have hb : word π x b ∈ support := (hpair b).2 (Or.inr rfl)
    have hterm (w : Config 10 10) (hw : w ∈ support) :
        ψ w * star (ψ w) = (200000 : ℂ)⁻¹ := by
      rw [hsupported w hw, star_mul, hsign_star]
      calc
        _ = (c * star c) * (sign w * sign w) := by ring
        _ = _ := by rw [hsign_sq, mul_one, hcoeff]
    rw [hsum, hterm _ ha, hterm _ hb, if_pos rfl, card_config]
    norm_num
  · rw [if_neg hxy]
    rcases hoverlap π x y hxy with hdisjoint | ⟨a, b, hab, hpair, hrect⟩
    · exact Finset.sum_eq_zero fun t _ => hzero t (hdisjoint t)
    · rw [sum_on_pair _ hab
        (fun t hta htb => hzero t (fun ht => Or.elim ((hpair t).1 ht) hta htb))]
      obtain ⟨hxa, hya⟩ := (hpair a).2 (Or.inl rfl)
      obtain ⟨hxb, hyb⟩ := (hpair b).2 (Or.inr rfl)
      have hproduct := hsign_rect (word π x a, word π x b, word π y a, word π y b) hrect
      have hcancel := sign_cancel (sign (word π x a)) (sign (word π x b))
        (sign (word π y a)) (sign (word π y b)) (hsign_sq (word π x a))
        (hsign_sq (word π y a)) hproduct
      rw [hsupported (word π x a) hxa, hsupported (word π y a) hya,
        hsupported (word π x b) hxb, hsupported (word π y b) hyb]
      simp only [star_mul, hsign_star]
      calc
        _ = (c * star c) *
            (sign (word π x a) * sign (word π y a) +
              sign (word π x b) * sign (word π y b)) := by ring
        _ = 0 := by rw [hcancel, mul_zero]

end OMA.R_OpenQuantumProblem35_ame_10_10_open_R1
