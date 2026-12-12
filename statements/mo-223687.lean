import Mathlib

/-!
# Coefficients of universal Schubert polynomials

Source: https://mathoverflow.net/questions/223687

For each `n : ℕ`, let `e_i^j` denote the `i`-th elementary symmetric polynomial in the first `j`
variables `x_0, ..., x_{j-1}` of `ℤ[x_0, ..., x_n]`. Every permutation `v` in the symmetric group
`S_{n+1}` is uniquely indexed by its Lehmer code `(c_0(v), ..., c_{n-1}(v))` with
`0 ≤ c_k(v) ≤ n - k`, giving both:
- the code monomial `x_v = ∏_{k < n} x_k^{c_k(v)}`, and
- the standard elementary monomial `e_v = ∏_{j < n} e_{c_{n-1-j}(w_0 v)}^{j+1}`, where `w_0` is
  the longest permutation in `S_{n+1}`.

The ordinary Schubert polynomials `S_u(x)` (`u ∈ S_{n+1}`) are defined from the staircase monomial
`x_0^n x_1^{n-1} ⋯ x_{n-1}^1` by applying the divided difference operators `∂_i` along a reduced
word for `u⁻¹ w_0`.

We formalize the matrix inversion duality between the expansion of Schubert polynomials in standard
elementary monomials and their monomial expansion:
1. There exists a unique integer matrix `A` indexed by `S_{n+1}` such that
   `S_u(x) = ∑_v A_{u, v} e_v(x)` for all `u ∈ S_{n+1}`.
2. `A` is invertible over `ℤ`, with integer inverse matrix `B` (`A * B = 1` and `B * A = 1`).
3. Every entry `B_{v, u}` of the inverse matrix is nonnegative (`0 ≤ B_{v, u}`).
4. For every `u ∈ S_{n+1}`, `S_{u w_0}(x) = ∑_v B_{v, u} x_v`.
-/

namespace OMA.S_mo_223687

/-- The longest permutation `w_0` in `S_{n+1}`, reversing `0, 1, ..., n`. -/
def longestPerm (n : ℕ) : Equiv.Perm (Fin (n + 1)) :=
  Function.Involutive.toPerm Fin.rev Fin.rev_involutive

/-- The adjacent transposition `s_i` swapping `i` and `i + 1` in `Fin (n + 1)`. -/
def adjSwap (n : ℕ) (i : Fin n) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap i.castSucc i.succ

/-- The Coxeter length (number of inversions) of a permutation `w ∈ S_{n+1}`. -/
def invCount {n : ℕ} (w : Equiv.Perm (Fin (n + 1))) : ℕ :=
  ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
    fun p => p.1 < p.2 ∧ w p.2 < w p.1).card

/-- The `k`-th entry of the Lehmer code of `v ∈ S_{n+1}` (for `k : Fin n`): the number of
indices `j > k` such that `v j < v k`. -/
def lehmerCode {n : ℕ} (v : Equiv.Perm (Fin (n + 1))) (k : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin (n + 1) => k.castSucc < j ∧ v j < v k.castSucc).card

/-- The `i`-th elementary symmetric polynomial `e_i^j` in the first `j` variables
`X_0, ..., X_{j-1}` of `MvPolynomial (Fin (n + 1)) ℤ`. -/
noncomputable def elemSymPoly (n : ℕ) (i j : ℕ) : MvPolynomial (Fin (n + 1)) ℤ :=
  ∑ s ∈ (Finset.univ.filter (fun k : Fin (n + 1) => k.val < j)).powersetCard i,
    ∏ k ∈ s, MvPolynomial.X k

/-- The monomial `x_v = ∏_{k : Fin n} X_k^{lehmerCode v k}` associated to `v ∈ S_{n+1}`. -/
noncomputable def permMonomial {n : ℕ} (v : Equiv.Perm (Fin (n + 1))) :
    MvPolynomial (Fin (n + 1)) ℤ :=
  ∏ k : Fin n, MvPolynomial.X k.castSucc ^ lehmerCode v k

/-- The standard elementary monomial `e_v = ∏_{j : Fin n} e_{i_{j+1}}^{j+1}` indexed by the
complemented reversed Lehmer code of `v ∈ S_{n+1}` (equivalently the reversed Lehmer code of
`w_0 * v`). -/
noncomputable def elemMonomial {n : ℕ} (v : Equiv.Perm (Fin (n + 1))) :
    MvPolynomial (Fin (n + 1)) ℤ :=
  ∏ j : Fin n, elemSymPoly n (lehmerCode (longestPerm n * v) (Fin.rev j)) (j.val + 1)

/-- The divided difference operator `∂_i` evaluated on a single monomial `x^d`. -/
noncomputable def dividedDiffMonomial (n : ℕ) (i : Fin n) (d : Fin (n + 1) →₀ ℕ) :
    MvPolynomial (Fin (n + 1)) ℤ :=
  let a := d i.castSucc
  let b := d i.succ
  if b < a then
    ∑ k ∈ Finset.range (a - b),
      MvPolynomial.monomial
        ((d.update i.castSucc (a - 1 - k)).update i.succ (b + k)) 1
  else if a < b then
    - ∑ k ∈ Finset.range (b - a),
      MvPolynomial.monomial
        ((d.update i.castSucc (a + k)).update i.succ (b - 1 - k)) 1
  else 0

/-- The divided difference operator `∂_i(f) = (f - s_i f) / (X_i - X_{i+1})` on
`MvPolynomial (Fin (n + 1)) ℤ`. -/
noncomputable def dividedDiff (n : ℕ) (i : Fin n) (f : MvPolynomial (Fin (n + 1)) ℤ) :
    MvPolynomial (Fin (n + 1)) ℤ :=
  ∑ d ∈ f.support, MvPolynomial.C (f.coeff d) * dividedDiffMonomial n i d

/-- Auxiliary fuel-indexed recursion applying divided difference operators along a reduced word
of `w ∈ S_{n+1}`, stripping the smallest right descent at each step. -/
noncomputable def dividedDiffPermAux (n : ℕ) :
    ℕ → Equiv.Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) ℤ → MvPolynomial (Fin (n + 1)) ℤ
  | 0, _, f => f
  | k + 1, w, f =>
    let desc := Finset.univ.filter fun i : Fin n => w i.succ < w i.castSucc
    if h : desc.Nonempty then
      let i := desc.min' h
      dividedDiffPermAux n k (w * adjSwap n i) (dividedDiff n i f)
    else f

/-- The divided difference operator `∂_w` associated to a permutation `w ∈ S_{n+1}`. -/
noncomputable def dividedDiffPerm (n : ℕ) (w : Equiv.Perm (Fin (n + 1)))
    (f : MvPolynomial (Fin (n + 1)) ℤ) : MvPolynomial (Fin (n + 1)) ℤ :=
  dividedDiffPermAux n (invCount w) w f

/-- The staircase monomial `x_0^n x_1^{n-1} ⋯ x_{n-1}^1` in `MvPolynomial (Fin (n + 1)) ℤ`. -/
noncomputable def staircaseMonomial (n : ℕ) : MvPolynomial (Fin (n + 1)) ℤ :=
  ∏ i : Fin n, MvPolynomial.X i.castSucc ^ (n - i.val)

/-- The ordinary Schubert polynomial `S_u(x) = ∂_{u⁻¹ w_0}(x_0^n x_1^{n-1} ⋯ x_{n-1}^1)` for
`u ∈ S_{n+1}`. -/
noncomputable def schubertPoly (n : ℕ) (u : Equiv.Perm (Fin (n + 1))) :
    MvPolynomial (Fin (n + 1)) ℤ :=
  dividedDiffPerm n (u⁻¹ * longestPerm n) (staircaseMonomial n)

/-- For every `n : ℕ`, the ordinary Schubert polynomials `S_u` (`u ∈ S_{n+1}`) have a unique
integer expansion `S_u = ∑_v A_{u, v} e_v` in the standard elementary monomials `e_v`. Moreover,
the transition matrix `A` is invertible over `ℤ`, its inverse `B` has nonnegative entries, and
`S_{u w_0} = ∑_v B_{v, u} x_v` for every `u ∈ S_{n+1}`. -/
theorem main :
    ∀ n : ℕ,
      ∃ A B : Matrix (Equiv.Perm (Fin (n + 1))) (Equiv.Perm (Fin (n + 1))) ℤ,
        (∀ u : Equiv.Perm (Fin (n + 1)),
          schubertPoly n u =
            ∑ v : Equiv.Perm (Fin (n + 1)), MvPolynomial.C (A u v) * elemMonomial v) ∧
        (∀ A' : Matrix (Equiv.Perm (Fin (n + 1))) (Equiv.Perm (Fin (n + 1))) ℤ,
          (∀ u : Equiv.Perm (Fin (n + 1)),
            schubertPoly n u =
              ∑ v : Equiv.Perm (Fin (n + 1)), MvPolynomial.C (A' u v) * elemMonomial v) →
          A' = A) ∧
        A * B = 1 ∧ B * A = 1 ∧
        (∀ v u : Equiv.Perm (Fin (n + 1)), 0 ≤ B v u) ∧
        (∀ u : Equiv.Perm (Fin (n + 1)),
          schubertPoly n (u * longestPerm n) =
            ∑ v : Equiv.Perm (Fin (n + 1)), MvPolynomial.C (B v u) * permMonomial v) := by
  sorry

end OMA.S_mo_223687
