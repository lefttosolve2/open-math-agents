import OMAStatements.S_mo_353604

namespace OMA.X_mo_353604
open OMA.S_mo_353604

/-- With p*w = A and q = c*w, the value -c is a Neumann eigenvalue (constant eigenfunction). -/
lemma neumann_neg_c (a b A c : ℝ) (p q w : ℝ → ℝ) (hab : a < b)
    (hcoef : ∀ x ∈ Set.Icc a b, 0 < w x ∧ p x * w x = A ∧ q x = c * w x) :
    Eigen p q w a b (-c) false := by
  refine ⟨fun _ => 1, fun _ => 0, ⟨a, ⟨le_refl a, hab.le⟩, one_ne_zero⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨-, -, hq⟩ := hcoef x hx
    refine ⟨?_, ?_⟩
    · exact (hasDerivWithinAt_const x _ (1 : ℝ)).congr_deriv (by simp)
    · exact (hasDerivWithinAt_const x _ (0 : ℝ)).congr_deriv (by rw [hq]; ring)
  · simp

/-- With p*w = A and q = c*w, swapping the solution and its flux turns a Dirichlet
eigenfunction into a Neumann eigenfunction for the same eigenvalue. -/
lemma dirichlet_to_neumann (a b A c : ℝ) (p q w : ℝ → ℝ) (hab : a < b) (hA : 0 < A)
    (hcoef : ∀ x ∈ Set.Icc a b, 0 < w x ∧ p x * w x = A ∧ q x = c * w x) (L : ℝ)
    (h : Eigen p q w a b L true) : Eigen p q w a b L false := by
  obtain ⟨y, v, ⟨x0, hx0, hy0⟩, hder, hbd⟩ := h
  simp only [if_true] at hbd
  refine ⟨v, fun x => -(A * (c + L)) * y x, ?_, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have hdiff : DifferentiableOn ℝ y (Set.Icc a b) := fun x hx =>
      (hder x hx).1.differentiableWithinAt
    have hzero : ∀ x ∈ Set.Ico a b, derivWithin y (Set.Icc a b) x = 0 := by
      intro x hx
      have hx' : x ∈ Set.Icc a b := ⟨hx.1, hx.2.le⟩
      have h1 := (hder x hx').1
      rw [hcon x hx', zero_div] at h1
      exact h1.derivWithin (uniqueDiffOn_Icc hab x hx')
    have hconst := constant_of_derivWithin_zero hdiff hzero x0 hx0
    exact hy0 (by rw [hconst, hbd.1])
  · intro x hx
    obtain ⟨hw, hpw, hq⟩ := hcoef x hx
    have hp : p x ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hpw
      exact hA.ne hpw
    have hpx : p x = A / w x := by
      rw [eq_div_iff hw.ne']; exact hpw
    obtain ⟨h1, h2⟩ := hder x hx
    refine ⟨?_, ?_⟩
    · refine h2.congr_deriv ?_
      rw [hq, hpx]
      field_simp
    · have h3 := h1.const_mul (-(A * (c + L)))
      refine h3.congr_deriv ?_
      rw [hq, hpx]
      field_simp
  · simp [hbd.1, hbd.2]

end OMA.X_mo_353604

open OMA.S_mo_353604 OMA.X_mo_353604 in
theorem OMA.solution : type_of% @OMA.S_mo_353604.main := by
  intro a b A c p q w hab hA hc hcoef D N hD hN hD0 hDir hNeu
  -- every Dirichlet eigenvalue is a Neumann eigenvalue
  have hDN : ∀ j, ∃ k, N k = D j := by
    intro j
    have h1 : Eigen p q w a b (D j) true := (hDir (D j)).2 ⟨j, rfl⟩
    exact (hNeu (D j)).1 (dirichlet_to_neumann a b A c p q w hab hA hcoef (D j) h1)
  obtain ⟨k0, hk0⟩ := (hNeu (-c)).1 (neumann_neg_c a b A c p q w hab hcoef)
  have key : ∀ i, ∃ k, i + 1 ≤ k ∧ N k = D i := by
    intro i
    induction i with
    | zero =>
      obtain ⟨k, hk⟩ := hDN 0
      refine ⟨k, ?_, hk⟩
      have hlt : N k0 < N k := by rw [hk0, hk]; linarith
      have := hN.lt_iff_lt.1 hlt
      omega
    | succ i ih =>
      obtain ⟨k, hk1, hk2⟩ := ih
      obtain ⟨k', hk'⟩ := hDN (i + 1)
      refine ⟨k', ?_, hk'⟩
      have hlt : N k < N k' := by
        rw [hk2, hk']; exact hD (Nat.lt_succ_self i)
      have := hN.lt_iff_lt.1 hlt
      omega
  intro i
  obtain ⟨k, hk1, hk2⟩ := key i
  rw [← hk2]
  exact hN.monotone hk1
