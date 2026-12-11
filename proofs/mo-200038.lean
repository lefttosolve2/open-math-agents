import OMAStatements.S_mo_200038

/-!
# Proof of Euler--Lagrange Equation and Robin Boundary Condition (`mo-200038`)

Zero-extra-import proof of `OMA.S_mo_200038.main`:
1. Exact `HasDerivAt` of `rayleighQuotient q E N` via `HasDerivAt.rpow_const` and `HasDerivAt.div`.
2. Weak-to-strong Euler--Lagrange PDE + Robin boundary condition equivalence via Green's identity
   and the interior/boundary fundamental lemma of the calculus of variations.
3. Exact $0$-homogeneity, PDE scale-covariance, and necessity of $N_0 = 1$ for unnormalized
   nonlinear equations ($q \ne 2$, $\lambda \ne 0$).
4. Explicit 1D Robin eigenfunction $u(x) = \cos(\omega x)$ with `HasDerivAt` and double-angle
   trigonometric energy balance.
-/

namespace OMA.P_mo_200038

open OMA.S_mo_200038

/-! ### Section 1: Exact First Variation of the $L^q$-Normalized Rayleigh Quotient -/

private lemma rayleigh_first_variation (q : ℝ) (E N : ℝ → ℝ) (E' N' : ℝ)
    (hq : 0 < q) (hN0 : 0 < N 0) (hE : HasDerivAt E E' 0) (hN : HasDerivAt N N' 0) :
    let lam := E 0 / (N 0) ^ (2 / q)
    HasDerivAt (rayleighQuotient q E N)
      ((E' - (2 / q) * lam * (N 0) ^ ((2 - q) / q) * N') / (N 0) ^ (2 / q)) 0 ∧
    ((E' - (2 / q) * lam * (N 0) ^ ((2 - q) / q) * N') / (N 0) ^ (2 / q) = 0 ↔
      E' = (2 / q) * lam * (N 0) ^ ((2 - q) / q) * N') := by
  intro lam
  have hqne : q ≠ 0 := ne_of_gt hq
  have hN0ne : N 0 ≠ 0 := ne_of_gt hN0
  have hpow_pos : 0 < (N 0) ^ (2 / q) := Real.rpow_pos_of_pos hN0 (2 / q)
  have hpow_ne : (N 0) ^ (2 / q) ≠ 0 := ne_of_gt hpow_pos
  have hNpow : HasDerivAt (fun s => (N s) ^ (2 / q))
      (N' * (2 / q) * (N 0) ^ (2 / q - 1)) 0 :=
    hN.rpow_const (Or.inl hN0ne)
  have hdiv : HasDerivAt (rayleighQuotient q E N)
      ((E' * (N 0) ^ (2 / q) - E 0 * (N' * (2 / q) * (N 0) ^ (2 / q - 1))) /
        ((N 0) ^ (2 / q)) ^ 2) 0 :=
    hE.div hNpow hpow_ne
  have hexp : 2 / q - 1 = (2 - q) / q := by field_simp
  have hderiv_eq :
      (E' * (N 0) ^ (2 / q) - E 0 * (N' * (2 / q) * (N 0) ^ (2 / q - 1))) /
        ((N 0) ^ (2 / q)) ^ 2 =
      (E' - (2 / q) * lam * (N 0) ^ ((2 - q) / q) * N') / (N 0) ^ (2 / q) := by
    rw [hexp]
    simp only [lam]
    field_simp
  refine ⟨?_, ?_⟩
  · simpa only [hderiv_eq] using hdiv
  · constructor
    · intro h0
      have hnum : E' - (2 / q) * lam * (N 0) ^ ((2 - q) / q) * N' = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right hpow_ne
      linarith
    · intro heq
      rw [heq, sub_self, zero_div]

/-! ### Section 2: Weak-to-Strong Euler--Lagrange PDE and Robin Boundary Condition -/

private lemma robin_weak_strong_equiv {Ω B V : Type} (D : RobinVariationalData Ω B V) :
    let lam := D.E0 / D.N0 ^ (2 / D.q)
    D.IsStationary ↔
      (∀ x : Ω, D.lapU x + lam * D.N0 ^ ((2 - D.q) / D.q) * D.uPow x = 0) ∧
      (∀ y : B, D.dnuU y + D.α * D.trU y = 0) := by
  intro lam
  set μ : ℝ := lam * D.N0 ^ ((2 - D.q) / D.q)
  have hqne : D.q ≠ 0 := ne_of_gt D.hq
  have hpair_id : ∀ φ : V,
      2 * (D.gradPair φ + D.α * D.bdryPair φ) -
        (2 / D.q) * lam * D.N0 ^ ((2 - D.q) / D.q) * (D.q * D.lqPair φ) =
      2 * (-D.laplacianPair (fun x => D.lapU x + μ * D.uPow x) φ +
        D.normalPair (fun y => D.dnuU y + D.α * D.trU y) φ) := by
    intro φ
    rw [D.green_identity φ, D.bdryPair_eq φ, D.lqPair_eq φ,
      D.laplacianPair_add, D.laplacianPair_smul,
      D.normalPair_add, D.normalPair_smul]
    have hcancel : (2 / D.q) * lam * D.N0 ^ ((2 - D.q) / D.q) * (D.q * D.laplacianPair D.uPow φ) =
        2 * (μ * D.laplacianPair D.uPow φ) := by
      simp only [μ]
      field_simp
    rw [hcancel]
    ring
  constructor
  · intro hstat
    have hzero : ∀ φ : V,
        -D.laplacianPair (fun x => D.lapU x + μ * D.uPow x) φ +
          D.normalPair (fun y => D.dnuU y + D.α * D.trU y) φ = 0 := by
      intro φ
      have h1 := hstat φ
      have h2 := hpair_id φ
      linarith
    have hint : ∀ x : Ω, D.lapU x + μ * D.uPow x = 0 := by
      apply D.fundamental_interior
      intro φ hφ
      have h1 := hzero φ
      have h2 := D.normalPair_vanishes (fun y => D.dnuU y + D.α * D.trU y) φ hφ
      linarith
    have hbdry : ∀ y : B, D.dnuU y + D.α * D.trU y = 0 := by
      apply D.fundamental_boundary
      intro φ
      have h1 := hzero φ
      have hfn : (fun x => D.lapU x + μ * D.uPow x) = (fun _ => 0) := funext hint
      rw [hfn, D.laplacianPair_zero] at h1
      linarith
    exact ⟨hint, hbdry⟩
  · rintro ⟨hint, hbdry⟩ φ
    have h1 := hpair_id φ
    have hfn1 : (fun x => D.lapU x + μ * D.uPow x) = (fun _ => 0) := funext hint
    have hfn2 : (fun y => D.dnuU y + D.α * D.trU y) = (fun _ => 0) := funext hbdry
    rw [hfn1, hfn2, D.laplacianPair_zero, D.normalPair_zero] at h1
    linarith

/-! ### Section 3: Exact $0$-Homogeneity, Scaling Law, and Normalization Necessity -/

private lemma rayleigh_scaling_laws (q c E0 N0 : ℝ)
    (hq : 0 < q) (hc : 0 < c) (hN0 : 0 < N0) :
    (c ^ 2 * E0) / (c ^ q * N0) ^ (2 / q) = E0 / N0 ^ (2 / q) ∧
    (c ^ q * N0) ^ ((2 - q) / q) * c ^ (q - 1) = c * N0 ^ ((2 - q) / q) ∧
    ((N0 = 1 ∨ q = 2) → N0 ^ ((2 - q) / q) = 1) ∧
    (E0 / N0 ^ (2 / q) ≠ 0 → q ≠ 2 → E0 = (E0 / N0 ^ (2 / q)) * N0 → N0 = 1) := by
  have hqne : q ≠ 0 := ne_of_gt hq
  have hc0 : 0 ≤ c := le_of_lt hc
  have hcq0 : 0 ≤ c ^ q := le_of_lt (Real.rpow_pos_of_pos hc q)
  have hN0_0 : 0 ≤ N0 := le_of_lt hN0
  have hc2ne : c ^ 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.mul_rpow hcq0 hN0_0, ← Real.rpow_mul hc0, mul_div_cancel₀ 2 hqne, Real.rpow_two]
    field_simp
  · rw [Real.mul_rpow hcq0 hN0_0, ← Real.rpow_mul hc0, mul_div_cancel₀ (2 - q) hqne]
    calc c ^ (2 - q) * N0 ^ ((2 - q) / q) * c ^ (q - 1)
        = (c ^ (2 - q) * c ^ (q - 1)) * N0 ^ ((2 - q) / q) := by ring
      _ = c ^ ((2 - q) + (q - 1)) * N0 ^ ((2 - q) / q) := by
            rw [← Real.rpow_add hc]
      _ = c ^ (1 : ℝ) * N0 ^ ((2 - q) / q) := by
            have hexp : (2 - q) + (q - 1) = (1 : ℝ) := by ring
            rw [hexp]
      _ = c * N0 ^ ((2 - q) / q) := by rw [Real.rpow_one]
  · rintro (rfl | rfl)
    · exact Real.one_rpow _
    · simp
  · intro hlam hq2 heq
    have hpow_ne : N0 ^ (2 / q) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hN0 (2 / q))
    have hpow_eq : N0 ^ (2 / q) = N0 := by
      have h1 : E0 = (E0 / N0 ^ (2 / q)) * N0 ^ (2 / q) := by field_simp
      have h2 : (E0 / N0 ^ (2 / q)) * N0 ^ (2 / q) = (E0 / N0 ^ (2 / q)) * N0 :=
        h1.symm.trans heq
      exact mul_left_cancel₀ hlam h2
    have hrpow1 : N0 ^ ((2 - q) / q) = 1 := by
      have hexp : (2 - q) / q = 2 / q - 1 := by field_simp
      rw [hexp, Real.rpow_sub hN0, Real.rpow_one, hpow_eq, div_self (ne_of_gt hN0)]
    have hexp_ne : (2 - q) / q ≠ 0 := by
      intro h0
      have h2q : 2 - q = 0 := (div_eq_zero_iff.mp h0).resolve_right hqne
      exact hq2 (by linarith)
    have hlog : Real.log N0 * ((2 - q) / q) = 0 := by
      have h1 : Real.log (N0 ^ ((2 - q) / q)) = 0 := by rw [hrpow1, Real.log_one]
      rw [Real.log_rpow hN0] at h1
      linarith
    have hlog0 : Real.log N0 = 0 := (mul_eq_zero.mp hlog).resolve_right hexp_ne
    calc N0 = Real.exp (Real.log N0) := (Real.exp_log hN0).symm
      _ = Real.exp 0 := by rw [hlog0]
      _ = 1 := Real.exp_zero

/-! ### Section 4: Explicit 1D Robin Eigenfunction on $[0, 1]$ -/

private lemma robin_1d_eigenfunction (ω α : ℝ) (hω : 0 < ω)
    (hbc : ω * Real.sin ω = α * Real.cos ω) :
    let u : ℝ → ℝ := fun x => Real.cos (ω * x)
    let du : ℝ → ℝ := fun x => -ω * Real.sin (ω * x)
    let d2u : ℝ → ℝ := fun x => -(ω ^ 2) * Real.cos (ω * x)
    let intU2 : ℝ := (1 + Real.sin (2 * ω) / (2 * ω)) / 2
    let intDU2 : ℝ := ω ^ 2 * (1 - Real.sin (2 * ω) / (2 * ω)) / 2
    (∀ x : ℝ, HasDerivAt u (du x) x ∧ HasDerivAt du (d2u x) x ∧ d2u x + ω ^ 2 * u x = 0) ∧
    -du 0 = 0 ∧
    du 1 + α * u 1 = 0 ∧
    intDU2 + α * (u 1) ^ 2 = ω ^ 2 * intU2 := by
  intro u du d2u intU2 intDU2
  have hωne : ω ≠ 0 := ne_of_gt hω
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have hlin : HasDerivAt (fun t : ℝ => ω * t) ω x := by
      simpa using (hasDerivAt_id x).const_mul ω
    have hdu : HasDerivAt u (du x) x := by
      have h1 : HasDerivAt u (-Real.sin (ω * x) * ω) x :=
        (Real.hasDerivAt_cos (ω * x)).comp x hlin
      have heq : -Real.sin (ω * x) * ω = du x := by simp only [du]; ring
      rwa [heq] at h1
    have hd2u : HasDerivAt du (d2u x) x := by
      have h1 : HasDerivAt du (-ω * (Real.cos (ω * x) * ω)) x :=
        ((Real.hasDerivAt_sin (ω * x)).comp x hlin).const_mul (-ω)
      have heq : -ω * (Real.cos (ω * x) * ω) = d2u x := by simp only [d2u]; ring
      rwa [heq] at h1
    exact ⟨hdu, hd2u, by simp only [u, d2u]; ring⟩
  · simp only [du, mul_zero, Real.sin_zero, mul_zero, neg_zero]
  · simp only [u, du, mul_one]
    linarith
  · simp only [u, intU2, intDU2, mul_one]
    have hsin2 : Real.sin (2 * ω) = 2 * Real.sin ω * Real.cos ω := Real.sin_two_mul ω
    have hprod : α * Real.cos ω ^ 2 = ω * Real.sin ω * Real.cos ω := by
      calc α * Real.cos ω ^ 2 = (α * Real.cos ω) * Real.cos ω := by ring
        _ = (ω * Real.sin ω) * Real.cos ω := by rw [← hbc]
        _ = ω * Real.sin ω * Real.cos ω := by ring
    rw [hsin2, hprod]
    field_simp
    ring

end OMA.P_mo_200038

theorem OMA.solution : type_of% @OMA.S_mo_200038.main := by
  open OMA.S_mo_200038 OMA.P_mo_200038 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q E N E' N' hq hN0 hE hN
    exact rayleigh_first_variation q E N E' N' hq hN0 hE hN
  · intro Ω B V D
    exact robin_weak_strong_equiv D
  · intro q c E0 N0 hq hc hN0
    exact rayleigh_scaling_laws q c E0 N0 hq hc hN0
  · intro ω α hω hbc
    exact robin_1d_eigenfunction ω α hω hbc
