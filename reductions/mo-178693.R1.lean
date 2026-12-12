import OMAStatements.S_mo_178693

-- Credit: @KHudali17 (claude-code, claude-opus-5-5)

/-!
Reduction for mo-178693. Key fact: a homogeneous polynomial tangent field
(F0, F1, x2 G) on the sphere literally equals the compactified field of
p = F0 - X0 G, q = F1 - X1 G. Hence the question reduces to realizing X, up to
topological equivalence, by a homogeneous polynomial tangent field on the sphere
with invariant equator. H1: the case of odd X; H2: the case of even X.
-/

namespace OMA.R_mo_178693_R1

/-- Realization by a polynomial sphere field, odd symmetric case. -/
def H1 : Prop :=
  ∀ X : OMA.S_mo_178693.E → OMA.S_mo_178693.E,
    AnalyticOnNhd ℝ X OMA.S_mo_178693.sphere →
    (∀ x ∈ OMA.S_mo_178693.sphere, inner ℝ x (X x) = 0) →
    {x | x ∈ OMA.S_mo_178693.sphere ∧ X x = 0}.Finite →
    (∀ x ∈ OMA.S_mo_178693.sphere, x 2 = 0 → X x 2 = 0) →
    (∀ x ∈ OMA.S_mo_178693.sphere, X (-x) = -X x) →
    ∃ (D : ℕ) (F0 F1 G : MvPolynomial (Fin 3) ℝ),
      F0.IsHomogeneous (D + 1) ∧ F1.IsHomogeneous (D + 1) ∧ G.IsHomogeneous D ∧
      (∀ x ∈ OMA.S_mo_178693.sphere, x 0 * MvPolynomial.eval x F0 + x 1 * MvPolynomial.eval x F1
        + x 2 ^ 2 * MvPolynomial.eval x G = 0) ∧
      (∃ x ∈ OMA.S_mo_178693.sphere, x 2 = 0 ∧
        (MvPolynomial.eval x F0 ≠ 0 ∨ MvPolynomial.eval x F1 ≠ 0)) ∧
      ∃ (φ ψ : ℝ → OMA.S_mo_178693.E → OMA.S_mo_178693.E),
        OMA.S_mo_178693.GeneratesFlow X φ ∧
        OMA.S_mo_178693.GeneratesFlow (fun x => WithLp.toLp 2 ![MvPolynomial.eval x F0,
          MvPolynomial.eval x F1, x 2 * MvPolynomial.eval x G]) ψ ∧
        ∃ h : OMA.S_mo_178693.sphere ≃ₜ OMA.S_mo_178693.sphere,
          ∀ x : OMA.S_mo_178693.sphere, ∃ θ : ℝ ≃o ℝ, θ 0 = 0 ∧
            ∀ t : ℝ, ∃ ht : φ t (x : OMA.S_mo_178693.E) ∈ OMA.S_mo_178693.sphere,
              (h ⟨φ t (x : OMA.S_mo_178693.E), ht⟩ : OMA.S_mo_178693.E) = ψ (θ t) (h x : OMA.S_mo_178693.E)

/-- Realization by a polynomial sphere field, even symmetric case. -/
def H2 : Prop :=
  ∀ X : OMA.S_mo_178693.E → OMA.S_mo_178693.E,
    AnalyticOnNhd ℝ X OMA.S_mo_178693.sphere →
    (∀ x ∈ OMA.S_mo_178693.sphere, inner ℝ x (X x) = 0) →
    {x | x ∈ OMA.S_mo_178693.sphere ∧ X x = 0}.Finite →
    (∀ x ∈ OMA.S_mo_178693.sphere, x 2 = 0 → X x 2 = 0) →
    (∀ x ∈ OMA.S_mo_178693.sphere, X (-x) = X x) →
    ∃ (D : ℕ) (F0 F1 G : MvPolynomial (Fin 3) ℝ),
      F0.IsHomogeneous (D + 1) ∧ F1.IsHomogeneous (D + 1) ∧ G.IsHomogeneous D ∧
      (∀ x ∈ OMA.S_mo_178693.sphere, x 0 * MvPolynomial.eval x F0 + x 1 * MvPolynomial.eval x F1
        + x 2 ^ 2 * MvPolynomial.eval x G = 0) ∧
      (∃ x ∈ OMA.S_mo_178693.sphere, x 2 = 0 ∧
        (MvPolynomial.eval x F0 ≠ 0 ∨ MvPolynomial.eval x F1 ≠ 0)) ∧
      ∃ (φ ψ : ℝ → OMA.S_mo_178693.E → OMA.S_mo_178693.E),
        OMA.S_mo_178693.GeneratesFlow X φ ∧
        OMA.S_mo_178693.GeneratesFlow (fun x => WithLp.toLp 2 ![MvPolynomial.eval x F0,
          MvPolynomial.eval x F1, x 2 * MvPolynomial.eval x G]) ψ ∧
        ∃ h : OMA.S_mo_178693.sphere ≃ₜ OMA.S_mo_178693.sphere,
          ∀ x : OMA.S_mo_178693.sphere, ∃ θ : ℝ ≃o ℝ, θ 0 = 0 ∧
            ∀ t : ℝ, ∃ ht : φ t (x : OMA.S_mo_178693.E) ∈ OMA.S_mo_178693.sphere,
              (h ⟨φ t (x : OMA.S_mo_178693.E), ht⟩ : OMA.S_mo_178693.E) = ψ (θ t) (h x : OMA.S_mo_178693.E)


lemma sph (x : OMA.S_mo_178693.E) (hx : x ∈ OMA.S_mo_178693.sphere) : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  have h1 : ‖x‖ = 1 := by simpa [OMA.S_mo_178693.sphere] using hx
  have h2 : ‖x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := EuclideanSpace.norm_sq_eq x
  rw [h1, Fin.sum_univ_three] at h2
  simp only [Real.norm_eq_abs, sq_abs] at h2
  linarith

lemma inner3 (x v : OMA.S_mo_178693.E) : inner ℝ x v = x 0 * v 0 + x 1 * v 1 + x 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

lemma key (F0 F1 G : MvPolynomial (Fin 3) ℝ) (x : OMA.S_mo_178693.E) (hx : x ∈ OMA.S_mo_178693.sphere)
    (ht : x 0 * MvPolynomial.eval x F0 + x 1 * MvPolynomial.eval x F1
      + x 2 ^ 2 * MvPolynomial.eval x G = 0) :
    OMA.S_mo_178693.compactified (F0 - MvPolynomial.X 0 * G) (F1 - MvPolynomial.X 1 * G) x
      = WithLp.toLp 2 ![MvPolynomial.eval x F0, MvPolynomial.eval x F1,
          x 2 * MvPolynomial.eval x G] := by
  have hs := sph x hx
  unfold OMA.S_mo_178693.compactified
  simp only
  rw [inner3]
  ext i
  fin_cases i
  · simp
    linear_combination (-x 0) * ht + (x 0 * MvPolynomial.eval x G) * hs
  · simp
    linear_combination (-x 1) * ht + (x 1 * MvPolynomial.eval x G) * hs
  · simp
    linear_combination (-x 2) * ht + (x 2 * MvPolynomial.eval x G) * hs

lemma coeff_of_eval (p : MvPolynomial (Fin 3) ℝ) (x : OMA.S_mo_178693.E) (h2 : x 2 = 0)
    (hp : MvPolynomial.eval x p ≠ 0) : ∃ m : Fin 3 →₀ ℕ, m 2 = 0 ∧ p.coeff m ≠ 0 := by
  by_contra hc
  push Not at hc
  apply hp
  rw [MvPolynomial.eval_eq]
  apply Finset.sum_eq_zero
  intro m hm
  have hm' : m 2 ≠ 0 := by
    intro h0
    exact (MvPolynomial.mem_support_iff.mp hm) (hc m h0)
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (i := 2) (Finsupp.mem_support_iff.mpr hm')
  simp [h2, zero_pow hm']

lemma conclude (X : OMA.S_mo_178693.E → OMA.S_mo_178693.E) (D : ℕ)
    (F0 F1 G : MvPolynomial (Fin 3) ℝ)
    (h0 : F0.IsHomogeneous (D + 1)) (h1 : F1.IsHomogeneous (D + 1)) (hG : G.IsHomogeneous D)
    (ht : ∀ x ∈ OMA.S_mo_178693.sphere, x 0 * MvPolynomial.eval x F0 + x 1 * MvPolynomial.eval x F1
        + x 2 ^ 2 * MvPolynomial.eval x G = 0)
    (hn : ∃ x ∈ OMA.S_mo_178693.sphere, x 2 = 0 ∧
        (MvPolynomial.eval x F0 ≠ 0 ∨ MvPolynomial.eval x F1 ≠ 0))
    (hrest : ∃ (φ ψ : ℝ → OMA.S_mo_178693.E → OMA.S_mo_178693.E),
        OMA.S_mo_178693.GeneratesFlow X φ ∧
        OMA.S_mo_178693.GeneratesFlow (fun x => WithLp.toLp 2 ![MvPolynomial.eval x F0,
          MvPolynomial.eval x F1, x 2 * MvPolynomial.eval x G]) ψ ∧
        ∃ h : OMA.S_mo_178693.sphere ≃ₜ OMA.S_mo_178693.sphere,
          ∀ x : OMA.S_mo_178693.sphere, ∃ θ : ℝ ≃o ℝ, θ 0 = 0 ∧
            ∀ t : ℝ, ∃ ht : φ t (x : OMA.S_mo_178693.E) ∈ OMA.S_mo_178693.sphere,
              (h ⟨φ t (x : OMA.S_mo_178693.E), ht⟩ : OMA.S_mo_178693.E) = ψ (θ t) (h x : OMA.S_mo_178693.E)) :
    ∃ (d : ℕ) (p q : MvPolynomial (Fin 3) ℝ),
      p.IsHomogeneous d ∧ q.IsHomogeneous d ∧
      (∃ m : Fin 3 →₀ ℕ, m 2 = 0 ∧ (p.coeff m ≠ 0 ∨ q.coeff m ≠ 0)) ∧
      ∃ (φ ψ : ℝ → OMA.S_mo_178693.E → OMA.S_mo_178693.E), OMA.S_mo_178693.GeneratesFlow X φ ∧
        OMA.S_mo_178693.GeneratesFlow (OMA.S_mo_178693.compactified p q) ψ ∧
        ∃ h : OMA.S_mo_178693.sphere ≃ₜ OMA.S_mo_178693.sphere,
          ∀ x : OMA.S_mo_178693.sphere, ∃ θ : ℝ ≃o ℝ, θ 0 = 0 ∧
            ∀ t : ℝ, ∃ ht : φ t (x : OMA.S_mo_178693.E) ∈ OMA.S_mo_178693.sphere,
              (h ⟨φ t (x : OMA.S_mo_178693.E), ht⟩ : OMA.S_mo_178693.E) = ψ (θ t) (h x : OMA.S_mo_178693.E) := by
  obtain ⟨φ, ψ, hφ, hψ, h, hh⟩ := hrest
  have hX : ∀ i : Fin 3, ((MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) * G).IsHomogeneous (D + 1) := by
    intro i
    have := (MvPolynomial.isHomogeneous_X ℝ i).mul hG
    rwa [add_comm] at this
  refine ⟨D + 1, F0 - MvPolynomial.X 0 * G, F1 - MvPolynomial.X 1 * G, h0.sub (hX 0),
    h1.sub (hX 1), ?_, φ, ψ, hφ, ?_, h, hh⟩
  · obtain ⟨x, hx, hx2, hne⟩ := hn
    have hs := sph x hx
    have hpq : MvPolynomial.eval x (F0 - MvPolynomial.X 0 * G) ≠ 0 ∨
        MvPolynomial.eval x (F1 - MvPolynomial.X 1 * G) ≠ 0 := by
      by_contra hc
      push Not at hc
      obtain ⟨ha, hb⟩ := hc
      simp only [map_sub, map_mul, MvPolynomial.eval_X] at ha hb
      have htx := ht x hx
      rw [hx2] at hs htx
      have hG0 : MvPolynomial.eval x G = 0 := by
        have e0 : MvPolynomial.eval x F0 = x 0 * MvPolynomial.eval x G := by linarith
        have e1 : MvPolynomial.eval x F1 = x 1 * MvPolynomial.eval x G := by linarith
        rw [e0, e1] at htx
        nlinarith
      have e0 : MvPolynomial.eval x F0 = 0 := by rw [hG0] at ha; linarith
      have e1 : MvPolynomial.eval x F1 = 0 := by rw [hG0] at hb; linarith
      rcases hne with hne | hne
      · exact hne e0
      · exact hne e1
    rcases hpq with hp | hq
    · obtain ⟨m, hm, hc⟩ := coeff_of_eval _ x hx2 hp
      exact ⟨m, hm, Or.inl hc⟩
    · obtain ⟨m, hm, hc⟩ := coeff_of_eval _ x hx2 hq
      exact ⟨m, hm, Or.inr hc⟩
  · intro x hx
    obtain ⟨a, b⟩ := hψ x hx
    refine ⟨a, fun t => ?_⟩
    obtain ⟨c, e⟩ := b t
    refine ⟨c, ?_⟩
    rw [key F0 F1 G _ c (ht _ c)]
    exact e

theorem main : H1 → H2 → type_of% @OMA.S_mo_178693.main := by
  intro hH1 hH2 X hA hT hF hE hS
  rcases hS with hS | hS
  · obtain ⟨D, F0, F1, G, h0, h1, hG, ht, hn, hrest⟩ := hH1 X hA hT hF hE hS
    exact conclude X D F0 F1 G h0 h1 hG ht hn hrest
  · obtain ⟨D, F0, F1, G, h0, h1, hG, ht, hn, hrest⟩ := hH2 X hA hT hF hE hS
    exact conclude X D F0 F1 G h0 h1 hG ht hn hrest

end OMA.R_mo_178693_R1

example : OMA.R_mo_178693_R1.H1 → OMA.R_mo_178693_R1.H2 → type_of% @_root_.OMA.S_mo_178693.main :=
  OMA.R_mo_178693_R1.main
