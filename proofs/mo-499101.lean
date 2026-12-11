import OMAStatements.S_mo_499101

open OMA.S_mo_499101

namespace OMA.P_mo_499101

-- ============================================================================
-- Section 0: Constructive Case Splits & Explicit Determinant Expansion
-- ============================================================================

private lemma fin4_cases {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

private lemma fin5_cases {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ i : Fin 5, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4

private lemma det4_expand {R : Type*} [CommRing R] (M : Fin 4 → Fin 4 → R) :
    det4 M =
      M 0 0 * det3 (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3) +
      M 0 1 * (-det3 (M 1 0) (M 1 2) (M 1 3) (M 2 0) (M 2 2) (M 2 3) (M 3 0) (M 3 2) (M 3 3)) +
      M 0 2 * det3 (M 1 0) (M 1 1) (M 1 3) (M 2 0) (M 2 1) (M 2 3) (M 3 0) (M 3 1) (M 3 3) +
      M 0 3 * (-det3 (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) (M 3 0) (M 3 1) (M 3 2)) :=
  rfl

-- ============================================================================
-- Section 1: Part 1 — Sylvester Hessian Formula, Adjugate & Trace Identity
-- ============================================================================

private lemma det4_sylvesterHessian {R : Type*} [CommRing R]
    (lam : Fin 5 → R) (x : Fin 4 → R) :
    det4 (sylvesterHessian lam x) = sylvesterHessianPoly lam x := by
  have hc0 : (Fin.castSucc (0 : Fin 4) : Fin 5) = 0 := rfl
  have hc1 : (Fin.castSucc (1 : Fin 4) : Fin 5) = 1 := rfl
  have hc2 : (Fin.castSucc (2 : Fin 4) : Fin 5) = 2 := rfl
  have hc3 : (Fin.castSucc (3 : Fin 4) : Fin 5) = 3 := rfl
  rw [det4_expand]
  dsimp only [det3, sylvesterHessian, sylvesterHessianPoly, pentaForm]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, hc0, hc1, hc2, hc3]
  ring

private lemma mul4_adj4 {R : Type*} [CommRing R] (M : Fin 4 → Fin 4 → R) (i j : Fin 4) :
    mul4 M (adj4 M) i j = if i = j then det4 M else 0 := by
  have hv3 : (3 : Fin 4).val = 3 := rfl
  revert i j
  refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    (simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte];
     dsimp [mul4, adj4, det4, cofactor4, det3, minorIdx];
     try simp only [hv3];
     try dsimp;
     try ring)

private lemma adj4_symm {R : Type*} [CommRing R] (M : Fin 4 → Fin 4 → R)
    (hsymm : ∀ i j : Fin 4, M i j = M j i) (i j : Fin 4) :
    adj4 M i j = adj4 M j i := by
  have hv3 : (3 : Fin 4).val = 3 := rfl
  have h01 := hsymm 1 0
  have h02 := hsymm 2 0
  have h03 := hsymm 3 0
  have h12 := hsymm 2 1
  have h13 := hsymm 3 1
  have h23 := hsymm 3 2
  revert i j
  refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    first
    | rfl
    | (dsimp [adj4, cofactor4, det3, minorIdx];
       try simp only [hv3];
       try dsimp;
       try simp only [h01, h02, h03, h12, h13, h23];
       ring)

private theorem part1_hessian_adjugate {R : Type*} [CommRing R]
    (lam : Fin 5 → R) (x : Fin 4 → R) :
    let A := sylvesterHessian lam x
    let B := adj4 A
    det4 A = sylvesterHessianPoly lam x ∧
    (∀ i j : Fin 4, mul4 A B i j = if i = j then det4 A else 0) ∧
    entrywiseSum4 A B = 4 * det4 A := by
  dsimp only
  have hdet := det4_sylvesterHessian lam x
  have hadj := mul4_adj4 (sylvesterHessian lam x)
  refine ⟨hdet, hadj, ?_⟩
  have hAsymm : ∀ i j : Fin 4, sylvesterHessian lam x i j = sylvesterHessian lam x j i := by
    intro i j
    unfold sylvesterHessian
    by_cases h : i = j
    · subst h; rfl
    · have h' : j ≠ i := fun heq => h heq.symm
      simp [h, h']
  have hBsymm := adj4_symm (sylvesterHessian lam x) hAsymm
  have h0 := hadj 0 0
  have h1 := hadj 1 1
  have h2 := hadj 2 2
  have h3 := hadj 3 3
  simp only [↓reduceIte, mul4] at h0 h1 h2 h3
  let A := sylvesterHessian lam x
  let B := adj4 A
  have hr0 : A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 0 2 * B 0 2 + A 0 3 * B 0 3 = det4 A := by
    dsimp only [A, B]; rw [hBsymm 0 1, hBsymm 0 2, hBsymm 0 3]; exact h0
  have hr1 : A 1 0 * B 1 0 + A 1 1 * B 1 1 + A 1 2 * B 1 2 + A 1 3 * B 1 3 = det4 A := by
    dsimp only [A, B]; rw [hBsymm 1 0, hBsymm 1 2, hBsymm 1 3]; exact h1
  have hr2 : A 2 0 * B 2 0 + A 2 1 * B 2 1 + A 2 2 * B 2 2 + A 2 3 * B 2 3 = det4 A := by
    dsimp only [A, B]; rw [hBsymm 2 0, hBsymm 2 1, hBsymm 2 3]; exact h2
  have hr3 : A 3 0 * B 3 0 + A 3 1 * B 3 1 + A 3 2 * B 3 2 + A 3 3 * B 3 3 = det4 A := by
    dsimp only [A, B]; rw [hBsymm 3 0, hBsymm 3 1, hBsymm 3 2]; exact h3
  unfold entrywiseSum4
  change (A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 0 2 * B 0 2 + A 0 3 * B 0 3) +
    (A 1 0 * B 1 0 + A 1 1 * B 1 1 + A 1 2 * B 1 2 + A 1 3 * B 1 3) +
    (A 2 0 * B 2 0 + A 2 1 * B 2 1 + A 2 2 * B 2 2 + A 2 3 * B 2 3) +
    (A 3 0 * B 3 0 + A 3 1 * B 3 1 + A 3 2 * B 3 2 + A 3 3 * B 3 3) = 4 * det4 A
  rw [hr0, hr1, hr2, hr3]
  ring

-- ============================================================================
-- Section 2: Part 2 — Ten Edges and Ten Singular Nodes of the Hessian Quartic
-- ============================================================================

private theorem part2_edges_and_nodes {R : Type*} [CommRing R]
    (lam : Fin 5 → R) (x : Fin 4 → R) :
    (∀ p q : Fin 5, p < q → pentaForm x p = 0 → pentaForm x q = 0 →
      det4 (sylvesterHessian lam x) = 0) ∧
    (∀ p q r : Fin 5, p < q → q < r →
      pentaForm x p = 0 → pentaForm x q = 0 → pentaForm x r = 0 →
      det4 (sylvesterHessian lam x) = 0 ∧ ∀ i : Fin 4, hessianGrad lam x i = 0) := by
  have hedges : ∀ p q : Fin 5, p < q → pentaForm x p = 0 → pentaForm x q = 0 →
      det4 (sylvesterHessian lam x) = 0 := by
    refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> refine fin5_cases ?_ ?_ ?_ ?_ ?_
    all_goals intro hpq hp hq
    all_goals first
      | exact absurd hpq (by decide)
      | (rw [det4_sylvesterHessian]; dsimp only [sylvesterHessianPoly]; rw [hp, hq]; ring)
  refine ⟨hedges, ?_⟩
  intro p q r hpq hqr hp hq hr
  refine ⟨hedges p q hpq hp hq, ?_⟩
  revert p q r hpq hqr hp hq hr
  refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;>
    refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;>
    refine fin5_cases ?_ ?_ ?_ ?_ ?_
  all_goals intro hpq hqr hp hq hr
  all_goals first
    | exact absurd hpq (by decide)
    | exact absurd hqr (by decide)
    | (refine fin4_cases ?_ ?_ ?_ ?_ <;>
        (dsimp only [hessianGrad]; rw [hp, hq, hr]; ring))

-- ============================================================================
-- Section 3: Part 3 — General Linear Equivariance of the Hessian Determinant
-- ============================================================================

private def mkMat4 {R : Type*} (r0 r1 r2 r3 : Fin 4 → R) : Fin 4 → Fin 4 → R
  | ⟨0, _⟩ => r0
  | ⟨1, _⟩ => r1
  | ⟨2, _⟩ => r2
  | ⟨3, _⟩ => r3

private lemma det4_mkMat4_eq {R : Type*} [CommRing R] (M : Fin 4 → Fin 4 → R) :
    det4 (mkMat4 (M 0) (M 1) (M 2) (M 3)) = det4 M :=
  rfl

private lemma det4_transpose4 {R : Type*} [CommRing R] (M : Fin 4 → Fin 4 → R) :
    det4 (transpose4 M) = det4 M := by
  rw [det4_expand, det4_expand]
  dsimp only [det3, transpose4]
  ring

private lemma det4_row0_linComb {R : Type*} [CommRing R]
    (a0 a1 a2 a3 : R) (u0 u1 u2 u3 r1 r2 r3 : Fin 4 → R) :
    det4 (mkMat4 (fun j => a0 * u0 j + a1 * u1 j + a2 * u2 j + a3 * u3 j) r1 r2 r3) =
      a0 * det4 (mkMat4 u0 r1 r2 r3) + a1 * det4 (mkMat4 u1 r1 r2 r3) +
      a2 * det4 (mkMat4 u2 r1 r2 r3) + a3 * det4 (mkMat4 u3 r1 r2 r3) := by
  simp only [det4_expand, mkMat4, det3]
  ring

private lemma det4_row1_linComb {R : Type*} [CommRing R]
    (a0 a1 a2 a3 : R) (r0 u0 u1 u2 u3 r2 r3 : Fin 4 → R) :
    det4 (mkMat4 r0 (fun j => a0 * u0 j + a1 * u1 j + a2 * u2 j + a3 * u3 j) r2 r3) =
      a0 * det4 (mkMat4 r0 u0 r2 r3) + a1 * det4 (mkMat4 r0 u1 r2 r3) +
      a2 * det4 (mkMat4 r0 u2 r2 r3) + a3 * det4 (mkMat4 r0 u3 r2 r3) := by
  simp only [det4_expand, mkMat4, det3]
  ring

private lemma det4_row2_linComb {R : Type*} [CommRing R]
    (a0 a1 a2 a3 : R) (r0 r1 u0 u1 u2 u3 r3 : Fin 4 → R) :
    det4 (mkMat4 r0 r1 (fun j => a0 * u0 j + a1 * u1 j + a2 * u2 j + a3 * u3 j) r3) =
      a0 * det4 (mkMat4 r0 r1 u0 r3) + a1 * det4 (mkMat4 r0 r1 u1 r3) +
      a2 * det4 (mkMat4 r0 r1 u2 r3) + a3 * det4 (mkMat4 r0 r1 u3 r3) := by
  simp only [det4_expand, mkMat4, det3]
  ring

private lemma det4_row3_linComb {R : Type*} [CommRing R]
    (a0 a1 a2 a3 : R) (r0 r1 r2 u0 u1 u2 u3 : Fin 4 → R) :
    det4 (mkMat4 r0 r1 r2 (fun j => a0 * u0 j + a1 * u1 j + a2 * u2 j + a3 * u3 j)) =
      a0 * det4 (mkMat4 r0 r1 r2 u0) + a1 * det4 (mkMat4 r0 r1 r2 u1) +
      a2 * det4 (mkMat4 r0 r1 r2 u2) + a3 * det4 (mkMat4 r0 r1 r2 u3) := by
  simp only [det4_expand, mkMat4, det3]
  ring

private lemma det4_eq01 {R : Type*} [CommRing R] (u r2 r3 : Fin 4 → R) :
    det4 (mkMat4 u u r2 r3) = 0 := by
  simp only [det4_expand, mkMat4, det3]; ring

private lemma det4_eq02 {R : Type*} [CommRing R] (u r1 r3 : Fin 4 → R) :
    det4 (mkMat4 u r1 u r3) = 0 := by
  simp only [det4_expand, mkMat4, det3]; ring

private lemma det4_eq03 {R : Type*} [CommRing R] (u r1 r2 : Fin 4 → R) :
    det4 (mkMat4 u r1 r2 u) = 0 := by
  simp only [det4_expand, mkMat4, det3]; ring

private lemma det4_eq12 {R : Type*} [CommRing R] (r0 u r3 : Fin 4 → R) :
    det4 (mkMat4 r0 u u r3) = 0 := by
  simp only [det4_expand, mkMat4, det3]; ring

private lemma det4_eq13 {R : Type*} [CommRing R] (r0 u r2 : Fin 4 → R) :
    det4 (mkMat4 r0 u r2 u) = 0 := by
  simp only [det4_expand, mkMat4, det3]; ring

private lemma det4_eq23 {R : Type*} [CommRing R] (r0 r1 u : Fin 4 → R) :
    det4 (mkMat4 r0 r1 u u) = 0 := by
  simp only [det4_expand, mkMat4, det3]; ring

private lemma det4_swap01 {R : Type*} [CommRing R] (u v r2 r3 : Fin 4 → R) :
    det4 (mkMat4 u v r2 r3) = -det4 (mkMat4 v u r2 r3) := by
  simp only [det4_expand, mkMat4, det3]; ring

private lemma det4_swap12 {R : Type*} [CommRing R] (r0 u v r3 : Fin 4 → R) :
    det4 (mkMat4 r0 u v r3) = -det4 (mkMat4 r0 v u r3) := by
  simp only [det4_expand, mkMat4, det3]; ring

private lemma det4_swap23 {R : Type*} [CommRing R] (r0 r1 u v : Fin 4 → R) :
    det4 (mkMat4 r0 r1 u v) = -det4 (mkMat4 r0 r1 v u) := by
  simp only [det4_expand, mkMat4, det3]; ring

private lemma det4_rows23_pair {R : Type*} [CommRing R]
    (A B : Fin 4 → Fin 4 → R) (p q s t : Fin 4)
    (hpq : p ≠ q) (hps : p ≠ s) (hpt : p ≠ t) (hqs : q ≠ s) (hqt : q ≠ t) (hst : s ≠ t) :
    det4 (mkMat4 (B p) (B q) (mul4 A B 2) (mul4 A B 3)) =
      (A 2 s * A 3 t - A 2 t * A 3 s) * det4 (mkMat4 (B p) (B q) (B s) (B t)) := by
  have h1 : det4 (mkMat4 (B p) (B q) (mul4 A B 2) (mul4 A B 3)) =
      A 2 0 * det4 (mkMat4 (B p) (B q) (B 0) (mul4 A B 3)) +
      A 2 1 * det4 (mkMat4 (B p) (B q) (B 1) (mul4 A B 3)) +
      A 2 2 * det4 (mkMat4 (B p) (B q) (B 2) (mul4 A B 3)) +
      A 2 3 * det4 (mkMat4 (B p) (B q) (B 3) (mul4 A B 3)) :=
    det4_row2_linComb (A 2 0) (A 2 1) (A 2 2) (A 2 3) (B p) (B q) (B 0) (B 1) (B 2) (B 3)
      (mul4 A B 3)
  rw [h1]
  have hrow3 : ∀ c : Fin 4,
      det4 (mkMat4 (B p) (B q) (B c) (mul4 A B 3)) =
        A 3 0 * det4 (mkMat4 (B p) (B q) (B c) (B 0)) +
        A 3 1 * det4 (mkMat4 (B p) (B q) (B c) (B 1)) +
        A 3 2 * det4 (mkMat4 (B p) (B q) (B c) (B 2)) +
        A 3 3 * det4 (mkMat4 (B p) (B q) (B c) (B 3)) :=
    fun c => det4_row3_linComb (A 3 0) (A 3 1) (A 3 2) (A 3 3) (B p) (B q) (B c)
      (B 0) (B 1) (B 2) (B 3)
  rw [hrow3 0, hrow3 1, hrow3 2, hrow3 3]
  clear h1 hrow3
  revert p q s t hpq hps hpt hqs hqt hst
  refine fin4_cases ?_ ?_ ?_ ?_ <;>
    refine fin4_cases ?_ ?_ ?_ ?_ <;>
    refine fin4_cases ?_ ?_ ?_ ?_ <;>
    refine fin4_cases ?_ ?_ ?_ ?_
  all_goals intro hpq hps hpt hqs hqt hst
  all_goals first
    | exact absurd rfl hpq
    | exact absurd rfl hps
    | exact absurd rfl hpt
    | exact absurd rfl hqs
    | exact absurd rfl hqt
    | exact absurd rfl hst
    | (simp only [det4_eq02, det4_eq12, det4_eq03, det4_eq13, det4_eq23, mul_zero, add_zero,
         zero_add];
       try rw [det4_swap23 (B _) (B _) (B _) (B _)];
       ring)

private lemma det4_mul4 {R : Type*} [CommRing R] (A B : Fin 4 → Fin 4 → R) :
    det4 (mul4 A B) = det4 A * det4 B := by
  have h0 : det4 (mul4 A B) =
      A 0 0 * det4 (mkMat4 (B 0) (mul4 A B 1) (mul4 A B 2) (mul4 A B 3)) +
      A 0 1 * det4 (mkMat4 (B 1) (mul4 A B 1) (mul4 A B 2) (mul4 A B 3)) +
      A 0 2 * det4 (mkMat4 (B 2) (mul4 A B 1) (mul4 A B 2) (mul4 A B 3)) +
      A 0 3 * det4 (mkMat4 (B 3) (mul4 A B 1) (mul4 A B 2) (mul4 A B 3)) :=
    det4_row0_linComb (A 0 0) (A 0 1) (A 0 2) (A 0 3) (B 0) (B 1) (B 2) (B 3)
      (mul4 A B 1) (mul4 A B 2) (mul4 A B 3)
  rw [h0]
  have hr1 : ∀ p : Fin 4,
      det4 (mkMat4 (B p) (mul4 A B 1) (mul4 A B 2) (mul4 A B 3)) =
        A 1 0 * det4 (mkMat4 (B p) (B 0) (mul4 A B 2) (mul4 A B 3)) +
        A 1 1 * det4 (mkMat4 (B p) (B 1) (mul4 A B 2) (mul4 A B 3)) +
        A 1 2 * det4 (mkMat4 (B p) (B 2) (mul4 A B 2) (mul4 A B 3)) +
        A 1 3 * det4 (mkMat4 (B p) (B 3) (mul4 A B 2) (mul4 A B 3)) :=
    fun p => det4_row1_linComb (A 1 0) (A 1 1) (A 1 2) (A 1 3) (B p)
      (B 0) (B 1) (B 2) (B 3) (mul4 A B 2) (mul4 A B 3)
  rw [hr1 0, hr1 1, hr1 2, hr1 3]
  simp only [det4_eq01, mul_zero, add_zero, zero_add]
  rw [det4_rows23_pair A B 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    det4_rows23_pair A B 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    det4_rows23_pair A B 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    det4_rows23_pair A B 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    det4_rows23_pair A B 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    det4_rows23_pair A B 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    det4_rows23_pair A B 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    det4_rows23_pair A B 2 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    det4_rows23_pair A B 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    det4_rows23_pair A B 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    det4_rows23_pair A B 3 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    det4_rows23_pair A B 3 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  have h0123 : det4 (mkMat4 (B 0) (B 1) (B 2) (B 3)) = det4 B := det4_mkMat4_eq B
  have h0213 : det4 (mkMat4 (B 0) (B 2) (B 1) (B 3)) = -det4 B := by
    rw [det4_swap12, h0123]
  have h0312 : det4 (mkMat4 (B 0) (B 3) (B 1) (B 2)) = det4 B := by
    rw [det4_swap12, det4_swap23, neg_neg, h0123]
  have h1023 : det4 (mkMat4 (B 1) (B 0) (B 2) (B 3)) = -det4 B := by
    rw [det4_swap01, h0123]
  have h1203 : det4 (mkMat4 (B 1) (B 2) (B 0) (B 3)) = det4 B := by
    rw [det4_swap12, det4_swap01, neg_neg, h0123]
  have h1302 : det4 (mkMat4 (B 1) (B 3) (B 0) (B 2)) = -det4 B := by
    rw [det4_swap12, det4_swap01, det4_swap23, neg_neg, h0123]
  have h2013 : det4 (mkMat4 (B 2) (B 0) (B 1) (B 3)) = det4 B := by
    rw [det4_swap01, det4_swap12, neg_neg, h0123]
  have h2103 : det4 (mkMat4 (B 2) (B 1) (B 0) (B 3)) = -det4 B := by
    rw [det4_swap01, h1203]
  have h2301 : det4 (mkMat4 (B 2) (B 3) (B 0) (B 1)) = det4 B := by
    rw [det4_swap12, det4_swap01, neg_neg, det4_swap23, det4_swap12, neg_neg, h0123]
  have h3012 : det4 (mkMat4 (B 3) (B 0) (B 1) (B 2)) = -det4 B := by
    rw [det4_swap01, h0312]
  have h3102 : det4 (mkMat4 (B 3) (B 1) (B 0) (B 2)) = det4 B := by
    rw [det4_swap01, h1302, neg_neg]
  have h3201 : det4 (mkMat4 (B 3) (B 2) (B 0) (B 1)) = -det4 B := by
    rw [det4_swap01, h2301]
  rw [h0123, h0213, h0312, h1023, h1203, h1302, h2013, h2103, h2301, h3012, h3102, h3201]
  rw [det4_expand A]
  dsimp only [det3]
  ring

private theorem part3_linear_equivariance {R : Type*} [CommRing R]
    (P : Fin 4 → Fin 4 → R) (lam : Fin 5 → R) (y : Fin 4 → R) :
    pentaForm (applyMat4 P y) 0 + pentaForm (applyMat4 P y) 1 +
      pentaForm (applyMat4 P y) 2 + pentaForm (applyMat4 P y) 3 +
      pentaForm (applyMat4 P y) 4 = 0 ∧
    det4 (mul4 (transpose4 P) (mul4 (sylvesterHessian lam (applyMat4 P y)) P)) =
      (det4 P) ^ 2 * det4 (sylvesterHessian lam (applyMat4 P y)) := by
  refine ⟨?_, ?_⟩
  · simp only [pentaForm]
    ring
  · rw [det4_mul4, det4_mul4, det4_transpose4]
    ring

-- ============================================================================
-- Section 4: Part 4 — Explicit Rational Recovery & Uniqueness of Weights
-- ============================================================================

private theorem part4_weight_recovery {K : Type*} [Field K] (h6 : (6 : K) ≠ 0)
    (lam mu : Fin 5 → K) :
    (∀ k : Fin 5, recoverLam (sylvesterCubic lam) k = lam k) ∧
    ((∀ x : Fin 4 → K, sylvesterCubic lam x = sylvesterCubic mu x) →
      ∀ k : Fin 5, lam k = mu k) := by
  have hrec : ∀ (v : Fin 5 → K) (k : Fin 5), recoverLam (sylvesterCubic v) k = v k := by
    intro v k
    have hl4 :
        (sylvesterCubic v (stdBasis 0) + sylvesterCubic v (stdBasis 1) -
          sylvesterCubic v (fun j => if j = 0 ∨ j = 1 then 1 else 0)) / 6 = v 4 := by
      have hnum :
          sylvesterCubic v (stdBasis 0) + sylvesterCubic v (stdBasis 1) -
            sylvesterCubic v (fun j => if j = 0 ∨ j = 1 then 1 else 0) = 6 * v 4 := by
        simp only [sylvesterCubic, pentaForm, stdBasis, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          or_self, or_true, or_false]
        ring
      rw [hnum, mul_div_cancel_left₀ (v 4) h6]
    revert k; refine fin5_cases ?_ ?_ ?_ ?_ ?_
    · unfold recoverLam; dsimp only; rw [hl4]
      simp only [sylvesterCubic, pentaForm, stdBasis, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
    · unfold recoverLam; dsimp only; rw [hl4]
      simp only [sylvesterCubic, pentaForm, stdBasis, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
    · unfold recoverLam; dsimp only; rw [hl4]
      simp only [sylvesterCubic, pentaForm, stdBasis, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
    · unfold recoverLam; dsimp only; rw [hl4]
      simp only [sylvesterCubic, pentaForm, stdBasis, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
    · unfold recoverLam; dsimp only; exact hl4
  refine ⟨hrec lam, ?_⟩
  intro hEq k
  have hfun : sylvesterCubic lam = sylvesterCubic mu := funext hEq
  rw [← hrec lam k, ← hrec mu k, hfun]

-- ============================================================================
-- Section 5: Part 5 — Symmetric Quintic Resolvent
-- ============================================================================

private lemma quinticResolvent_factor {R : Type*} [CommRing R] (u : Fin 5 → R) (t : R) :
    quinticResolvent u t = (t - u 0) * (t - u 1) * (t - u 2) * (t - u 3) * (t - u 4) := by
  unfold quinticResolvent
  ring

private theorem part5_quintic_resolvent {R : Type*} [CommRing R]
    (lam : Fin 5 → R) (x : Fin 4 → R) (t : R) :
    let u : Fin 5 → R := fun k => lam k * (pentaForm x k) ^ 3
    quinticResolvent u t =
      (t - u 0) * (t - u 1) * (t - u 2) * (t - u 3) * (t - u 4) ∧
    (∀ k : Fin 5, quinticResolvent u (u k) = 0) ∧
    u 0 + u 1 + u 2 + u 3 + u 4 = sylvesterCubic lam x ∧
    (∀ a b : Fin 5,
      quinticResolvent (fun k => if k = a then u b else if k = b then u a else u k) t =
        quinticResolvent u t) := by
  dsimp only
  let u : Fin 5 → R := fun k => lam k * (pentaForm x k) ^ 3
  refine ⟨quinticResolvent_factor u t, ?_, rfl, ?_⟩
  · refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> (rw [quinticResolvent_factor]; simp)
  · refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;>
      (rw [quinticResolvent_factor, quinticResolvent_factor];
       simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; try ring)

end OMA.P_mo_499101

theorem OMA.solution : type_of% @OMA.S_mo_499101.main :=
  ⟨fun lam x => OMA.P_mo_499101.part1_hessian_adjugate lam x,
   fun lam x => OMA.P_mo_499101.part2_edges_and_nodes lam x,
   fun P lam y => OMA.P_mo_499101.part3_linear_equivariance P lam y,
   fun h6 lam mu => OMA.P_mo_499101.part4_weight_recovery h6 lam mu,
   fun lam x t => OMA.P_mo_499101.part5_quintic_resolvent lam x t⟩
