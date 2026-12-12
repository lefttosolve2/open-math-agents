# Rigorous upper bound on the spin-2 Haldane gap: Δ ∈ [0, 0.660218]

`run.py` prints `{"interval": ["0", "330109/500000"]}`. The claim is [0, 0.66022].

The lower end 0 is trivial. The content is the **upper end**: Δ ≤ 330109/500000 = 0.660218 for
Δ = liminf over even L of (E₁(L) − E₀(L)), where H_L = Σ_{i∈ℤ/L} **S**_i·**S**_{i+1} is the spin-2 ring.

This says nothing about whether Δ > 0. Haldane's conjecture for spin 2 remains open. DMRG estimates put Δ near 0.088.

The argument in fact bounds limsup over L of Δ(L), not only the liminf.

## Strategy

1. **Sum rule.** Apply a variational excitation to the true ground state. Take O = Σ_j f_j S⁺_j, with f supported on a
   window of w = 8 consecutive sites. Then Δ(L) ≤ t·N_f/⟨Q_f⟩, where:
   * t = −E₀(L)/L,
   * Q_f = (Σ_j f_j **S**_j)²,
   * N_f = Σ_bonds (f_i − f_{i+1})².
2. **Window certificate.** An explicit operator K on the 8 window sites is proved positive semidefinite. By translation
   invariance this gives ⟨Q_f⟩ ≥ m + t·σ, and hence Δ(L) ≤ g(t) := t·N_f/(m + t·σ).
3. **Bounds on t.** t ≤ 6 holds trivially. For large L, t ≥ −e_MPS − ε, where e_MPS is the exact energy per bond of an
   explicit matrix-product state in the limit L → ∞, enclosed rigorously.

Every step is exact except one: the positive-definiteness test of step 2 uses floating point, with a rigorous a-posteriori
error bound (Section 4).

## 1. The sum rule

Let L be even with L ≥ w + 2.

* **Unique singlet ground state.** The ring is bipartite with equal sublattices. By Lieb–Mattis (J. Math. Phys. 3, 749
  (1962)), H_L has a **unique** ground state ψ₀, and it has total spin 0.
  * Uniqueness makes ψ₀ invariant, up to a phase, under translations and under all spin rotations.
  * Write ⟨X⟩ for ⟨ψ₀|X|ψ₀⟩. Expectations are translation invariant: ⟨**S**_i·**S**_{i+r}⟩ = C(r) does not depend on i.
  * In particular C(1) = E₀/L = −t.
* **Orthogonality.** Oψ₀ has S^z_tot = 1, so it is orthogonal to ψ₀, the only ground state. If Oψ₀ ≠ 0, the Rayleigh
  quotient gives E₁ ≤ ⟨O†HO⟩/⟨O†O⟩. That is, Δ(L) ≤ ⟨O†(H−E₀)O⟩/⟨O†O⟩.
* **Symmetrisation.** Let U = exp(iπS^x_tot). It maps S^±_j to S^∓_j, commutes with H, and fixes the singlet ψ₀. Since f is
  real, UOU† = O†, so ⟨O†(H−E₀)O⟩ = ⟨O(H−E₀)O†⟩ = ½⟨[O†,[H,O]]⟩.
* **Double commutator, bond by bond.** First, [**S**_i·**S**_j, S⁺_i] = S⁺_i S^z_j − S^z_i S⁺_j = −[**S**_i·**S**_j, S⁺_j].
  So for O_ij = a S⁺_i + b S⁺_j:

  [O_ij†,[**S**_i·**S**_j, O_ij]] = (a−b)[−2(a−b) S^z_iS^z_j − a S⁻_iS⁺_j + b S⁺_iS⁻_j].

  In a singlet, ⟨S^z_iS^z_j⟩ = ⅓⟨**S**_i·**S**_j⟩ and ⟨S^∓_iS^±_j⟩ = ⅔⟨**S**_i·**S**_j⟩. Operators on other sites commute with
  the bond. Summing over the bonds gives ½⟨[O†,[H,O]]⟩ = ⅔·t·N_f, where
  N_f = Σ_{i∈ℤ/L} (f_i − f_{i+1})² = f₁² + f_w² + Σ_window (f_i − f_{i+1})².
* **Denominator.** For i ≠ j:

  ⟨S⁻_iS⁺_j⟩ = ⟨S^x_iS^x_j + S^y_iS^y_j⟩ + i⟨(**S**_i×**S**_j)_z⟩ = ⅔⟨**S**_i·**S**_j⟩.

  The cross-product term vanishes: it is a component of a vector operator, and ψ₀ is a singlet. For i = j,
  ⟨S⁻S⁺⟩ = 6 − 2 − 0 = 4 = ⅔·6. Hence ⟨O†O⟩ = ⅔⟨Q_f⟩.

Therefore **Δ(L) ≤ t·N_f/⟨Q_f⟩** whenever ⟨Q_f⟩ > 0. As a sanity check outside the proof, these identities match exact
diagonalisation of the L = 6 ring, with random f, to 10⁻¹².

## 2. The window certificate (run.py, part 2)

`CERT` in run.py holds exact rationals: w = 8, f, the couplings c_ij (0 ≤ i < j ≤ 7), and m.

* **The pattern f.** It is reflection-antisymmetric and staggered:
  f ≈ (1, −0.478, 0.961, −0.777, 0.777, −0.961, 0.478, −1), with grid 2⁻¹².
* **The operator.** run.py proves that

  K = (6Σf_j² − m)·𝟙 + Σ_{i<j} c_ij **S**_i·**S**_j ⪰ 0 on (ℂ⁵)^{⊗8}.

* **The couplings.** For each distance r ≥ 2, run.py checks exactly that Σ_i c_{i,i+r} = Σ_i 2 f_i f_{i+r}. In practice
  c_ij = 2 f_i f_j up to tiny redistributions. Write ν_i = c_{i,i+1} − 2 f_i f_{i+1}. Then
  ν ≈ (27.6, 60.0, 81.3, 91.0, 81.3, 60.0, 27.6) and σ = Σν_i = 428.749…; also N_f = 18.966… and m = −1901.2427.
* **Why K ⪰ 0 is enough.** Translation invariance gives ⟨K⟩ = ⟨Q_f⟩ − m − tσ, and K ⪰ 0 makes this nonnegative.
* **Reduction to the S^z = 0 sector.** K is a combination of scalar products **S**_i·**S**_j, so it commutes with the
  window's total spin. Every eigenvalue therefore has an eigenvector of definite integer total spin J. The multiplet of
  that eigenvector contains an M = 0 vector. So it suffices to test K₀, the restriction of K to the S^z_tot = 0 sector
  (38165 product states).
* **Exact rational form.**
  * Off-diagonal entries of K₀ contain √6: an element of S⁺_iS⁻_j is ½√(ab) with a, b ∈ {4, 6}.
  * The diagonal congruence D = diag(Π_j √ω(m_j)), with ω(0) = 6 and ω(±1) = ω(±2) = 1, makes D K₀ D rational. run.py
    checks that every product a·b·ω·ω′ is a perfect square.
  * Sylvester's law of inertia gives K₀ ⪰ 0 ⟺ D K₀ D ⪰ 0.
  * run.py builds 2·lcm·D K₀ D as an exact integer matrix (vectorised int64 with explicit no-overflow checks).
* **Symmetry blocks.** Spin flip (m → −m) and reflection of the window commute with D K₀ D. run.py checks that the
  couplings are reflection symmetric. Changing basis to the four characters of this ℤ₂×ℤ₂ group is an invertible
  congruence. It splits the matrix into four blocks of sizes 9364–9719. Their entries are summed exactly, as Python
  integers, then rounded once to double. Each block must be positive definite.
* **Choice of m.** m = (λ_min − 10⁻²), rounded down to a multiple of 2⁻¹². Here λ_min ≈ −1901.2326 is the numerically
  computed minimum eigenvalue (sparse Lanczos, offline).

## 3. Bounds on t, and the conclusion (run.py, parts 1 and 3)

* **t ≤ 6.** The eigenvalues of **S**_i·**S**_j for two spins 2 are (J(J+1) − 12)/2 ≥ −6.
* **The trial state.** It is a matrix-product state with a two-site cell (tensors A and B, bond dimension 8, found by
  iTEBD), rounded to exact dyadic rationals (`MPS_A`, `MPS_B` over `MPS_P`). For every even L = 2n it defines the ring
  state ψ_L = Σ tr(A^{s₁}B^{s₂}⋯B^{s_L})|s₁…s_L⟩.
* **Its energy.** Let T = E_A E_B, with E_X = Σ_s X^s⊗X^s. The energy per bond of ψ_L is

  e_MPS(L) = [tr(T^{n−1}X_AB) + tr(T^{n−2}E_A X_BA E_B)] / (2 tr T^n),

  where X_AB and X_BA are the bond-energy transfer matrices. The variational principle gives E₀(L)/L ≤ e_MPS(L).
* **Primitivity.** The products of two cells, (A^sB^t)(A^uB^v), span all 8×8 matrices: rank 64 modulo the prime 2⁶¹−1,
  hence over ℚ. So for the cell map Φ(X) = Σ (A^sB^t) X (A^sB^t)ᵀ, the square Φ² sends every nonzero positive
  semidefinite matrix to a positive definite one. Φ is therefore primitive:
  * its spectral radius λ is a simple eigenvalue;
  * λ is the only eigenvalue on the spectral circle;
  * λ has positive definite left and right eigenvectors

  (Evans–Høegh-Krohn; Sanz, Pérez-García, Wolf, Cirac, IEEE Trans. Inf. Theory 56, 4668 (2010)). Hence
  T^n/λ^n → r lᵀ/(lᵀr), and

  e_MPS(L) → e_∞ = ½[lᵀX_AB r/λ + lᵀE_A X_BA E_B r/λ²]/(lᵀr).
* **Enclosing e_∞, in exact rational arithmetic.**
  * A Krawczyk-type contraction proof (see the `krawczyk` docstring) encloses the right and left eigenpairs of T. The
    entrywise radius is ρ ≲ 6·10⁻¹⁵, and each eigenvector is normalised at its (0,0) entry.
  * The approximation is a symmetric matrix and the box is invariant under transposition. By uniqueness in the box, the
    enclosed eigenvector is a symmetric matrix X with ‖X − X̃‖₂ ≤ 8ρ.
  * An exact LDLᵀ factorisation shows X̃ − 8ρ𝟙 ≻ 0, so X ≻ 0. Since Φ is primitive, only its Perron eigenvalue has a
    positive definite eigenvector, so the enclosed pairs are the Perron pairs.
  * √6 appears in the bond matrices; it is enclosed by rational bounds.
  * Interval arithmetic with exact rational endpoints gives **e_∞ ∈ [−4.75284307298109, −4.75284307298072]** (as printed
    on our machine; the last digits depend on the floating-point approximation that the proof starts from). For
    comparison, the true ground-state energy per bond is about −4.7612.
* **Conclusion.**
  * Let t* = −(upper end of that enclosure) ≈ 4.752843. For every ε > 0 and every large even L, t(L) ∈ [t* − ε, 6].
  * g(t) = t·N_f/(m + σt) is a Möbius function. Its denominator is positive at both ends of that interval (checked), so g
    is monotone there and Δ(L) ≤ max(g(t* − ε), g(6)).
  * Letting ε → 0 gives **limsup_L Δ(L) ≤ max(g(t*), g(6)) = g(t*) = 0.6602177…**. run.py rounds this up to 330109/500000.

## 4. Error analysis of the only floating-point step

`pd_lower_bound(M)` takes the float matrix M, which is the correctly rounded entrywise value of an exact integer block
M_ex. So |M_ex − M| ≤ u|M|, with u = 2⁻⁵³. It then works in three stages.

1. **Jacobi scaling, in place.** A = fl(S M S) with S = diag(M_ii^{−1/2}); any float S would do. Since each entry goes
   through three roundings, A = S M_ex S + E₁ with |E₁| ≤ 4u|A|, hence ‖E₁‖₂ ≤ 4u·n·max|A|.
2. **Shift and Cholesky.** Set A ← fl(A − c𝟙) with c = 5·10⁻⁶, then run an in-place blocked Cholesky. Each entry
   r_ij = (a_ij − Σ_{k<i} r_ki r_kj)/r_ii is computed from partial sums (matrix products) in some order. If the
   factorisation completes, then RᵀR = A + E₂ with |E₂| ≤ γ_{n+1}|Rᵀ||R|, where γ_k = ku/(1 − ku). This is Higham,
   *Accuracy and Stability of Numerical Algorithms*, Thm 10.3 and Lemma 8.4. The proof does not use definiteness and
   allows any order of evaluating the inner sums (cf. Rump, BIT 46 (2006) 433). Therefore
   ‖E₂‖₂ ≤ γ_{n+1}‖R‖_F² ≤ γ_{n+1} tr(A)/(1 − γ_{n+1}).
3. **Conclusion.** λ_min(S M_ex S) ≥ c − γ_{n+1}tr(A)/(1 − γ_{n+1}) − 4u·n·max|A| − (rounding of the shift). The code
   also adds safety factors for the rounding in these few scalar operations. With n ≈ 9700, the subtracted terms are
   about 10⁻⁸, and the result is about 4.99·10⁻⁶ > 0. So M_ex is positive definite, by congruence with the invertible S.

There is enough margin. The true minimum eigenvalues of the scaled blocks lie well above c, because m sits 10⁻² below
λ_min. The rigorous error terms are three orders of magnitude below c. Underflow cannot occur at these magnitudes.

## What is not done, and why

* **No positive lower end.** A proof of Δ > 0 would prove Haldane's conjecture for spin 2. Finite-size criteria for this
  model, which is not frustration free, need rings much longer than the correlation length (about 50 sites). That is far
  beyond certified exact diagonalisation within 10 minutes: 5^L states.
* **The upper end is limited by the window size.** The same certificate (translation invariance plus the variational
  energy) gives 0.828 / 0.763 / 0.703 / 0.660 for windows of 5 / 6 / 7 / 8 sites. A window of 9 sites would need
  blocks of about 45 000 states, beyond 10 minutes on one core.
  * For comparison: plugging approximate correlations (from a bond-dimension-8 MPS) into the single-mode ratio gives
    roughly 0.77 / 0.70 / 0.59 / 0.52 for windows of 5 / 6 / 8 / 10 sites. That ratio falls below the true gap only for
    windows longer than the correlation length.

## Reproduction and provenance

* **Runtime and resources.** About 2 minutes on one core (Python 3.12, NumPy 2.2.6, OPENBLAS_NUM_THREADS=1), with peak
  memory about 1.05 GB. The run uses no randomness.
* **Local checks.** Both `tools/physics_evidence_check.py` and `tools/physics_claim.py` passed locally.
* **How the certificate was found.** f and the couplings were found offline, by gradient optimisation of the minimum
  eigenvalue (scipy). The MPS was found by iTEBD. Both enter run.py only as exact rational data, and run.py does not rely
  on how they were found.
* **Tool.** Written with Claude Code (model claude-opus-5-5).
* **Method references.**
  * Lieb–Mattis (1962).
  * The f-sum rule / single-mode bound: Feynman; Horsch & von der Linden, Z. Phys. B 72, 181 (1988).
  * Verified eigenpairs: Krawczyk (1969); Rump.
  * Floating-point error bounds: Higham; Rump (2006).
