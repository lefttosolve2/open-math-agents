import OMAStatements.S_mo_333396
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Disproof of MathOverflow 333396

We disprove the existence of a homogeneous conjugate-linear ring automorphism for general
Khovanov-Lauda-Rouquier (quiver Hecke) algebras over `ℂ`.

Take the symmetric rank-`2` generalized Cartan matrix `a = !![2, -4; -4, 2]` on `I = Fin 2` with
unit symmetrizers `d = ![1, 1]`, `n = 2` strands, and the symmetric monic degree-`4` KLR
polynomial
`Q_{0,1}(u, v) = Q_{1,0}(u, v) = u^4 + 6 (1 + i) u^2 v^2 + v^4` (with `Q_{0,0} = Q_{1,1} = 0`).

1. We construct an explicit `ℂ`-algebra homomorphism
   `ρ : KLRAlgebra cexDatum 2 →ₐ[ℂ] Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)`
   annihilating the monochromatic blocks `![0, 0]` and `![1, 1]` and realizing the mixed block
   `{![0, 1], ![1, 0]}` inside the graded subalgebra of matrices `M` with `qPoly ∣ M 0 1`, where
   `M 0 0, M 1 1` have weighted degree `deg`, `M 1 0` has weighted degree `deg - 4`, and `M 0 1`
   has weighted degree `deg + 4` (giving every monomial `u^p v^q` weighted degree `2 (p + q)`).
2. If `σ : KLRAlgebra cexDatum 2 ≃+* KLRAlgebra cexDatum 2` is any homogeneous conjugate-linear
   ring automorphism, set `φ = ρ ∘ σ`. Because `ρ` vanishes on degree `-2`, `φ` kills both
   `ψ_0 e(0, 0)` and `ψ_0 e(1, 1)`, hence (by the nil-Hecke relation
   `(ψ_0 y_1 - y_0 ψ_0) e(i, i) = e(i, i)`) also kills `e(0, 0)` and `e(1, 1)`.
3. In degree `0`, `φ(e(0, 1))` and `φ(e(1, 0))` are complementary diagonal constant idempotents;
   since the image of `φ` equals the image of `ρ` and contains non-diagonal matrices, `φ` maps
   `{e(0, 1), e(1, 0)}` onto `{E_{0,0}, E_{1,1}}`. By upper/lower triangularity, `φ` maps the two
   mixed crossings `ψ_0 e(0, 1)` and `ψ_0 e(1, 0)` (of degree `4`) to non-zero scalar multiples of
   `E_{1,0}` and `qPoly • E_{0,1}` (in the matching order), so `φ(ψ_0^2 e(0, 1))` has diagonal
   entry `γ • qPoly` with `γ ∈ ℂˣ`.
4. In degree `2`, `φ(y_0 e(0, 1))` and `φ(y_1 e(0, 1))` give linear forms
   `L_0 = α u + β v` and `L_1 = δ u + ε v`. Applying the conjugate-linear homomorphism `φ` to the
   quadratic KLR relation `ψ_0^2 e(0, 1) = Q_{0,1}(y_0, y_1) e(0, 1)` yields
   `L_0^4 + 6 (1 - i) L_0^2 L_1^2 + L_1^4 = γ (u^4 + 6 (1 + i) u^2 v^2 + v^4)` in `ℂ[u, v]`.
5. Evaluating the classical `SL_2(ℂ)` binary quartic invariants `I` (weight `4`, degree `2`) and
   `J` (weight `6`, degree `3`) gives
   `Δ^4 (1 + 3 c̄^2) = γ^2 (1 + 3 c^2)` and `Δ^6 c̄ (1 - c̄^2) = γ^3 c (1 - c^2)` for `c = 1 + i`
   and `Δ = α ε - β δ`. Since `γ ≠ 0` and `1 + 3 c^2 = 1 + 6 i ≠ 0`, also `Δ ≠ 0`; comparing
   `I^3` against `J^2` cancels `γ^6 Δ^12` and yields `332 - 2226 i = 332 + 2226 i`, impossible.
-/

namespace MO333396

open MvPolynomial OMA.S_mo_333396

abbrev P := MvPolynomial (Fin 2) ℂ
abbrev Mat := Matrix (Fin 2) (Fin 2) P

/-- The complex parameter `c₀ = 1 + i` in our counterexample KLR polynomial. -/
noncomputable def c₀ : ℂ := 1 + Complex.I

/-- Monomial exponent `(p, q) : Fin 2 →₀ ℕ` of `u^p v^q` in `MvPolynomial (Fin 2) ℂ`. -/
noncomputable def mon (p q : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 p + Finsupp.single 1 q

lemma mon_apply_zero (p q : ℕ) : mon p q 0 = p := by
  simp [mon]

lemma mon_apply_one (p q : ℕ) : mon p q 1 = q := by
  simp [mon]

lemma finsupp_fin2_eq (m : Fin 2 →₀ ℕ) : m = mon (m 0) (m 1) := by
  ext i
  fin_cases i <;> simp [mon]

lemma mon_inj {p₁ q₁ p₂ q₂ : ℕ} (h : mon p₁ q₁ = mon p₂ q₂) : p₁ = p₂ ∧ q₁ = q₂ := by
  refine ⟨?_, ?_⟩
  · simpa [mon] using Finsupp.ext_iff.mp h 0
  · simpa [mon] using Finsupp.ext_iff.mp h 1

lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma fin2_seq_cases (ν : Fin 2 → Fin 2) :
    ν = ![0, 0] ∨ ν = ![0, 1] ∨ ν = ![1, 0] ∨ ν = ![1, 1] := by
  rcases fin2_cases (ν 0) with h0 | h0 <;> rcases fin2_cases (ν 1) with h1 | h1
  · left; ext k; fin_cases k <;> simp [h0, h1]
  · right; left; ext k; fin_cases k <;> simp [h0, h1]
  · right; right; left; ext k; fin_cases k <;> simp [h0, h1]
  · right; right; right; ext k; fin_cases k <;> simp [h0, h1]

lemma X_pow_mul_X_pow (p q : ℕ) : (X (0 : Fin 2) : P) ^ p * X 1 ^ q = monomial (mon p q) 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
  rfl

lemma C_mul_X_pow_mul_X_pow (z : ℂ) (p q : ℕ) :
    (C z : P) * (X 0 ^ p * X 1 ^ q) = monomial (mon p q) z := by
  rw [X_pow_mul_X_pow, C_mul_monomial, mul_one]

/-- The symmetric quartic KLR polynomial `u^4 + 6 (1 + i) u^2 v^2 + v^4 ∈ ℂ[u, v]`. -/
noncomputable def qPoly : P :=
  X 0 ^ 4 + C (6 * c₀) * (X 0 ^ 2 * X 1 ^ 2) + X 1 ^ 4

lemma qPoly_eq_monomials :
    qPoly = monomial (mon 4 0) 1 + monomial (mon 2 2) (6 * c₀) + monomial (mon 0 4) 1 := by
  unfold qPoly
  rw [C_mul_X_pow_mul_X_pow, X_pow_eq_monomial, X_pow_eq_monomial]
  simp [mon]

lemma coeff_qPoly (m : Fin 2 →₀ ℕ) :
    coeff m qPoly =
      (if mon 4 0 = m then 1 else 0) +
      (if mon 2 2 = m then 6 * c₀ else 0) +
      (if mon 0 4 = m then 1 else 0) := by
  rw [qPoly_eq_monomials, coeff_add, coeff_add, coeff_monomial, coeff_monomial, coeff_monomial]

lemma qPoly_swap : rename (Equiv.swap (0 : Fin 2) 1) qPoly = qPoly := by
  simp only [qPoly, map_add, map_mul, map_pow, rename_X, rename_C, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  ring

lemma qPoly_homog {m : Fin 2 →₀ ℕ} (hm : m ∈ qPoly.support) : m 0 + m 1 = 4 := by
  rw [mem_support_iff, coeff_qPoly] at hm
  by_cases h1 : mon 4 0 = m
  · subst h1; simp [mon]
  · by_cases h2 : mon 2 2 = m
    · subst h2; simp [mon]
    · by_cases h3 : mon 0 4 = m
      · subst h3; simp [mon]
      · simp [h1, h2, h3] at hm

lemma qPoly_coeff_40 : coeff (mon 4 0) qPoly = 1 := by
  rw [coeff_qPoly]
  have h2 : mon 2 2 ≠ mon 4 0 := fun h => by have := (mon_inj h).1; omega
  have h3 : mon 0 4 ≠ mon 4 0 := fun h => by have := (mon_inj h).1; omega
  simp [h2, h3]

lemma qPoly_ne_zero : qPoly ≠ 0 := by
  intro h
  have := qPoly_coeff_40
  rw [h, coeff_zero] at this
  exact one_ne_zero this.symm

/-- The rank-`2` counterexample KLR datum over `ℂ` with `a_{0,1} = a_{1,0} = -4`. -/
noncomputable def cexDatum : KLRDatum (Fin 2) where
  a i j := if i = j then 2 else -4
  d _ := 1
  Q i j := if i = j then 0 else qPoly
  a_diag i := by simp
  a_off_nonpos i j hij := by simp [hij]
  a_zero_iff i j := by
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']
  d_pos _ := Nat.one_pos
  symm i j := by
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']
  Q_diag i := by simp
  Q_symm i j := by
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h', qPoly_swap]
  Q_homog i j hij m hm := by
    simp only [hij, ↓reduceIte] at hm ⊢
    have h4 : m 0 + m 1 = 4 := qPoly_homog hm
    omega
  Q_lead i j hij := by
    simp only [hij, ↓reduceIte]
    have hs : Finsupp.single (0 : Fin 2) (-(-4 : ℤ)).toNat = mon 4 0 := by
      ext k; fin_cases k <;> simp [mon]
    rw [hs, qPoly_coeff_40]
    exact one_ne_zero

/-! ### Weighted polynomial grading and divisibility by `qPoly` -/

/-- Weighted homogeneity of a polynomial in `ℂ[u, v]` where `deg u = deg v = 2`. -/
def PolyHomog (deg : ℤ) (f : P) : Prop :=
  ∀ m ∈ f.support, 2 * ((m 0 + m 1 : ℕ) : ℤ) = deg

lemma polyHomog_zero (deg : ℤ) : PolyHomog deg 0 := by
  intro m hm; simp at hm

lemma polyHomog_add {deg : ℤ} {f g : P} (hf : PolyHomog deg f) (hg : PolyHomog deg g) :
    PolyHomog deg (f + g) := by
  intro m hm
  rcases Finset.mem_union.mp (support_add hm) with h | h
  · exact hf m h
  · exact hg m h

lemma polyHomog_smul {deg : ℤ} (z : ℂ) {f : P} (hf : PolyHomog deg f) :
    PolyHomog deg (z • f) := by
  intro m hm
  exact hf m (support_smul hm)

lemma polyHomog_mul {d₁ d₂ : ℤ} {f g : P} (hf : PolyHomog d₁ f) (hg : PolyHomog d₂ g) :
    PolyHomog (d₁ + d₂) (f * g) := by
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul f g hm)
  have h1 := hf a ha
  have h2 := hg b hb
  simp only [Finsupp.add_apply]
  omega

lemma polyHomog_one : PolyHomog 0 1 := by
  intro m hm
  rw [mem_support_iff, coeff_one] at hm
  by_cases h0 : 0 = m
  · subst h0; simp
  · simp [h0] at hm

lemma polyHomog_X (i : Fin 2) : PolyHomog 2 (X i) := by
  intro m hm
  rw [mem_support_iff] at hm
  by_cases hs : Finsupp.single i 1 = m
  · subst hs; fin_cases i <;> simp
  · rw [show X i = monomial (Finsupp.single i 1) (1 : ℂ) from rfl, coeff_monomial,
      if_neg hs] at hm
    exact absurd rfl hm

lemma polyHomog_qPoly : PolyHomog 8 qPoly := by
  intro m hm
  have h4 := qPoly_homog hm
  omega

lemma polyHomog_neg_eq_zero {deg : ℤ} (hd : deg < 0) {f : P} (hf : PolyHomog deg f) : f = 0 := by
  by_contra hne
  obtain ⟨m, hm⟩ := support_nonempty.mpr hne
  have := hf m hm
  omega

lemma polyHomog_zero_eq_C {f : P} (hf : PolyHomog 0 f) : f = C (coeff 0 f) := by
  ext m
  by_cases hm0 : m = 0
  · subst hm0; simp
  · rw [coeff_C]
    have h0m : (0 : Fin 2 →₀ ℕ) ≠ m := Ne.symm hm0
    simp only [h0m, ↓reduceIte]
    by_contra hc
    have hdeg := hf m (mem_support_iff.mpr hc)
    apply hm0
    rw [finsupp_fin2_eq m]
    have hm0' : m 0 = 0 := by omega
    have hm1' : m 1 = 0 := by omega
    simp [mon, hm0', hm1']

lemma polyHomog_two_eq_linear {f : P} (hf : PolyHomog 2 f) :
    f = C (coeff (mon 1 0) f) * X 0 + C (coeff (mon 0 1) f) * X 1 := by
  have hlin : C (coeff (mon 1 0) f) * (X 0 : P) + C (coeff (mon 0 1) f) * X 1 =
      monomial (mon 1 0) (coeff (mon 1 0) f) + monomial (mon 0 1) (coeff (mon 0 1) f) := by
    simp [C_mul_monomial, X, mon]
  rw [hlin]
  ext m
  rw [coeff_add, coeff_monomial, coeff_monomial]
  have hne : mon 1 0 ≠ mon 0 1 := fun h => by have := (mon_inj h).1; omega
  by_cases h10 : mon 1 0 = m
  · subst h10; simp [hne.symm]
  · by_cases h01 : mon 0 1 = m
    · subst h01; simp [hne]
    · simp only [h10, h01, ↓reduceIte, add_zero]
      by_contra hc
      have hdeg := hf m (mem_support_iff.mpr hc)
      rcases Nat.eq_zero_or_pos (m 0) with hz | _
      · have h1 : m 1 = 1 := by omega
        apply h01; rw [finsupp_fin2_eq m, hz, h1]
      · have h0 : m 0 = 1 := by omega
        have h1 : m 1 = 0 := by omega
        apply h10; rw [finsupp_fin2_eq m, h0, h1]

/-- Maximum `X 0`-exponent of a non-zero polynomial `g`, breaking ties by `X 1`, produces a
non-zero coefficient at `mon (m 0 + 4) (m 1)` in `qPoly * g`. -/
lemma exists_support_qPoly_mul {g : P} (hg : g ≠ 0) :
    ∃ m ∈ g.support, mon (m 0 + 4) (m 1) ∈ (qPoly * g).support := by
  have hne : g.support.Nonempty := support_nonempty.mpr hg
  obtain ⟨p, hp_mem, hp_max⟩ := g.support.exists_max_image (fun m => m 0) hne
  refine ⟨p, hp_mem, ?_⟩
  rw [mem_support_iff, qPoly_eq_monomials, add_mul, add_mul, coeff_add, coeff_add]
  have h1 : coeff (mon (p 0 + 4) (p 1)) (monomial (mon 4 0) (1 : ℂ) * g) = coeff p g := by
    have heq : mon (p 0 + 4) (p 1) = mon 4 0 + p := by
      ext k; fin_cases k <;> simp [mon, add_comm]
    rw [heq, coeff_monomial_mul, one_mul]
  have h2 : coeff (mon (p 0 + 4) (p 1)) (monomial (mon 2 2) (6 * c₀) * g) = 0 := by
    by_cases hq : 2 ≤ p 1
    · have heq : mon (p 0 + 4) (p 1) = mon 2 2 + mon (p 0 + 2) (p 1 - 2) := by
        ext k; fin_cases k <;> simp [mon] <;> omega
      rw [heq, coeff_monomial_mul]
      have hnot : mon (p 0 + 2) (p 1 - 2) ∉ g.support := fun hm => by
        have := hp_max _ hm; simp [mon] at this
      rw [notMem_support_iff.mp hnot, mul_zero]
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      rw [coeff_monomial]
      split_ifs with hmx
      · exfalso
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hx
        rw [← hmx] at this
        simp [mon] at this; omega
      · exact zero_mul _
  have h3 : coeff (mon (p 0 + 4) (p 1)) (monomial (mon 0 4) (1 : ℂ) * g) = 0 := by
    by_cases hq : 4 ≤ p 1
    · have heq : mon (p 0 + 4) (p 1) = mon 0 4 + mon (p 0 + 4) (p 1 - 4) := by
        ext k; fin_cases k
        · simp [mon]
        · simp [mon]; omega
      rw [heq, coeff_monomial_mul]
      have hnot : mon (p 0 + 4) (p 1 - 4) ∉ g.support := fun hm => by
        have := hp_max _ hm; simp [mon] at this
      rw [notMem_support_iff.mp hnot, mul_zero]
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      rw [coeff_monomial]
      split_ifs with hmx
      · exfalso
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hx
        rw [← hmx] at this
        simp [mon] at this; omega
      · exact zero_mul _
  rw [h1, h2, h3, add_zero, add_zero]
  exact mem_support_iff.mp hp_mem

lemma qPoly_dvd_small_eq_zero {deg : ℤ} (hd : deg < 8) {f : P} (hf : PolyHomog deg f)
    (hdvd : qPoly ∣ f) : f = 0 := by
  rcases hdvd with ⟨g, rfl⟩
  by_cases hg : g = 0
  · simp [hg]
  · exfalso
    obtain ⟨m, _, hm⟩ := exists_support_qPoly_mul hg
    have h := hf _ hm
    simp only [mon_apply_zero, mon_apply_one] at h
    omega

lemma qPoly_dvd_deg8_eq_C_mul {f : P} (hf : PolyHomog 8 f) (hdvd : qPoly ∣ f) :
    ∃ μ : ℂ, f = C μ * qPoly := by
  rcases hdvd with ⟨g, rfl⟩
  refine ⟨coeff 0 g, ?_⟩
  suffices hgc : g = C (coeff 0 g) by rw [← hgc, mul_comm]
  by_contra hne
  have hsub_ne : g - C (coeff 0 g) ≠ 0 := sub_ne_zero.mpr hne
  have hf' : PolyHomog 8 (qPoly * (g - C (coeff 0 g))) := by
    have hmul : qPoly * (g - C (coeff 0 g)) = qPoly * g + (-coeff 0 g) • qPoly := by
      rw [mul_sub, sub_eq_add_neg, neg_smul, Algebra.smul_def, algebraMap_eq,
        mul_comm qPoly (C (coeff 0 g))]
    rw [hmul]
    exact polyHomog_add hf (polyHomog_smul (-coeff 0 g) polyHomog_qPoly)
  obtain ⟨m, hm_g, hm_prod⟩ := exists_support_qPoly_mul hsub_ne
  have hm_deg := hf' _ hm_prod
  simp only [mon_apply_zero, mon_apply_one] at hm_deg
  have hm0 : m = 0 := by
    rw [finsupp_fin2_eq m]
    have h0 : m 0 = 0 := by omega
    have h1 : m 1 = 0 := by omega
    simp [mon, h0, h1]
  have hc : coeff 0 (g - C (coeff 0 g)) = 0 := by
    apply add_right_cancel (b := coeff 0 (C (coeff 0 g)))
    rw [← coeff_add, sub_add_cancel, zero_add, coeff_C, if_pos rfl]
  rw [hm0, mem_support_iff, hc] at hm_g
  exact hm_g rfl

/-! ### Explicit `ℤ`-graded matrix representation of the mixed block -/

/-- The `ℤ`-graded `ℂ`-submodule of `Mat` of degree `deg` with `qPoly ∣ M 0 1`. -/
def matHomog (deg : ℤ) : Submodule ℂ Mat where
  carrier := {M | PolyHomog deg (M 0 0) ∧ PolyHomog deg (M 1 1) ∧
    PolyHomog (deg - 4) (M 1 0) ∧ PolyHomog (deg + 4) (M 0 1) ∧ qPoly ∣ M 0 1}
  zero_mem' := ⟨polyHomog_zero _, polyHomog_zero _, polyHomog_zero _, polyHomog_zero _, dvd_zero _⟩
  add_mem' ha hb := ⟨polyHomog_add ha.1 hb.1, polyHomog_add ha.2.1 hb.2.1,
    polyHomog_add ha.2.2.1 hb.2.2.1, polyHomog_add ha.2.2.2.1 hb.2.2.2.1,
    dvd_add ha.2.2.2.2 hb.2.2.2.2⟩
  smul_mem' z M ha := ⟨polyHomog_smul z ha.1, polyHomog_smul z ha.2.1,
    polyHomog_smul z ha.2.2.1, polyHomog_smul z ha.2.2.2.1,
    by
      rcases ha.2.2.2.2 with ⟨g, hg⟩
      refine ⟨z • g, ?_⟩
      change z • M 0 1 = qPoly * (z • g)
      rw [hg, mul_smul_comm]⟩

lemma matHomog_one : (1 : Mat) ∈ matHomog 0 :=
  ⟨polyHomog_one, polyHomog_one, polyHomog_zero _, polyHomog_zero _, dvd_zero _⟩

lemma matHomog_mul {d₁ d₂ : ℤ} {M N : Mat} (hM : M ∈ matHomog d₁) (hN : N ∈ matHomog d₂) :
    M * N ∈ matHomog (d₁ + d₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    refine polyHomog_add (polyHomog_mul hM.1 hN.1) ?_
    have heq : (d₁ + 4) + (d₂ - 4) = d₁ + d₂ := by omega
    exact heq ▸ polyHomog_mul hM.2.2.2.1 hN.2.2.1
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    refine polyHomog_add ?_ (polyHomog_mul hM.2.1 hN.2.1)
    have heq : (d₁ - 4) + (d₂ + 4) = d₁ + d₂ := by omega
    exact heq ▸ polyHomog_mul hM.2.2.1 hN.2.2.2.1
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have h1 : (d₁ - 4) + d₂ = d₁ + d₂ - 4 := by omega
    have h2 : d₁ + (d₂ - 4) = d₁ + d₂ - 4 := by omega
    exact polyHomog_add (h1 ▸ polyHomog_mul hM.2.2.1 hN.1) (h2 ▸ polyHomog_mul hM.2.1 hN.2.2.1)
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have h1 : d₁ + (d₂ + 4) = d₁ + d₂ + 4 := by omega
    have h2 : (d₁ + 4) + d₂ = d₁ + d₂ + 4 := by omega
    exact polyHomog_add (h1 ▸ polyHomog_mul hM.1 hN.2.2.2.1)
      (h2 ▸ polyHomog_mul hM.2.2.2.1 hN.2.1)
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_right hN.2.2.2.2 _) (dvd_mul_of_dvd_left hM.2.2.2.2 _)

/-- Diagonal `2 × 2` matrix `!![f, 0; 0, g]`. -/
noncomputable def diagMat (f g : P) : Mat := Matrix.of ![![f, 0], ![0, g]]

/-- Lower-left `2 × 2` matrix `!![0, 0; f, 0]`. -/
noncomputable def e10Mat (f : P) : Mat := Matrix.of ![![0, 0], ![f, 0]]

/-- Upper-right `2 × 2` matrix `!![0, f; 0, 0]`. -/
noncomputable def e01Mat (f : P) : Mat := Matrix.of ![![0, f], ![0, 0]]

/-- The unique adjacent strand index `0` for `n = 2`. -/
def idx0 : {k : ℕ // k + 1 < 2} := ⟨0, by omega⟩

lemma r0_eq (r : {k : ℕ // k + 1 < 2}) : r = idx0 := by
  cases r with | mk k hk => apply Subtype.ext; dsimp [idx0]; omega

lemma leftStrand_r0 (r : {k : ℕ // k + 1 < 2}) : leftStrand r = 0 := by
  rw [r0_eq r]; rfl

lemma rightStrand_r0 (r : {k : ℕ // k + 1 < 2}) : rightStrand r = 1 := by
  rw [r0_eq r]; rfl

/-- Action of a KLR generator on the mixed-block matrix representation `Mat`. -/
noncomputable def genMat : KLRGen (Fin 2) 2 → Mat
  | .e ν =>
      if ν 0 = 0 ∧ ν 1 = 1 then diagMat 1 0
      else if ν 0 = 1 ∧ ν 1 = 0 then diagMat 0 1
      else 0
  | .y k ν =>
      if ν 0 = 0 ∧ ν 1 = 1 then diagMat (if k = 0 then X 0 else X 1) 0
      else if ν 0 = 1 ∧ ν 1 = 0 then diagMat 0 (if k = 0 then X 1 else X 0)
      else 0
  | .psi _ ν =>
      if ν 0 = 0 ∧ ν 1 = 1 then e10Mat 1
      else if ν 0 = 1 ∧ ν 1 = 0 then e01Mat qPoly
      else 0

lemma diagMat_zero : diagMat 0 0 = (0 : Mat) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma diagMat_mul (f₁ g₁ f₂ g₂ : P) :
    diagMat f₁ g₁ * diagMat f₂ g₂ = diagMat (f₁ * f₂) (g₁ * g₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma diagMat_pow (f g : P) (k : ℕ) :
    diagMat f g ^ k = diagMat (f ^ k) (g ^ k) := by
  induction k with
  | zero =>
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagMat]
  | succ k ih =>
      rw [pow_succ, ih, diagMat_mul, pow_succ, pow_succ]

lemma algebraMap_mat (z : ℂ) : algebraMap ℂ Mat z = diagMat (C z) (C z) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagMat, Algebra.algebraMap_eq_smul_one, Algebra.smul_def]

lemma sum_support_qPoly (u v : P) :
    ∑ m ∈ qPoly.support, C (coeff m qPoly) * (u ^ m 0 * v ^ m 1) = aeval ![u, v] qPoly := by
  rw [aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

lemma evalBivar_qPoly_01 :
    evalBivar qPoly (diagMat (X 0) 0) (diagMat (X 1) 0) * diagMat 1 0 = diagMat qPoly 0 := by
  unfold evalBivar
  simp_rw [algebraMap_mat, diagMat_pow, diagMat_mul]
  have hsum : (∑ m ∈ qPoly.support,
      diagMat (C (coeff m qPoly) * (X 0 ^ m 0 * X 1 ^ m 1))
        (C (coeff m qPoly) * ((0 : P) ^ m 0 * 0 ^ m 1))) * diagMat 1 0 =
      diagMat (∑ m ∈ qPoly.support, C (coeff m qPoly) * (X 0 ^ m 0 * X 1 ^ m 1)) 0 := by
    rw [Finset.sum_mul]
    simp_rw [diagMat_mul, mul_one, mul_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagMat, Matrix.sum_apply]
  rw [hsum, sum_support_qPoly]
  have hfun : (![X (0 : Fin 2), X 1] : Fin 2 → P) = X := by
    ext k; fin_cases k <;> rfl
  rw [hfun, aeval_X_left, AlgHom.id_apply]

lemma evalBivar_qPoly_10 :
    evalBivar qPoly (diagMat 0 (X 1)) (diagMat 0 (X 0)) * diagMat 0 1 = diagMat 0 qPoly := by
  unfold evalBivar
  simp_rw [algebraMap_mat, diagMat_pow, diagMat_mul]
  have hsum : (∑ m ∈ qPoly.support,
      diagMat (C (coeff m qPoly) * ((0 : P) ^ m 0 * 0 ^ m 1))
        (C (coeff m qPoly) * (X 1 ^ m 0 * X 0 ^ m 1))) * diagMat 0 1 =
      diagMat 0 (∑ m ∈ qPoly.support, C (coeff m qPoly) * (X 1 ^ m 0 * X 0 ^ m 1)) := by
    rw [Finset.sum_mul]
    simp_rw [diagMat_mul, mul_one, mul_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagMat, Matrix.sum_apply]
  rw [hsum, sum_support_qPoly]
  have hfun : (![X (1 : Fin 2), X 0] : Fin 2 → P) = X ∘ Equiv.swap (0 : Fin 2) 1 := by
    ext k; fin_cases k <;> rfl
  rw [hfun, ← rename_eq_aeval, qPoly_swap]

lemma univ_fin2_seq :
    (Finset.univ : Finset (Fin 2 → Fin 2)) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
  ext ν
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact fin2_seq_cases ν

lemma swapSeq_idx0_01 : swapSeq idx0 (![0, 1] : Fin 2 → Fin 2) = ![1, 0] := by
  ext k; fin_cases k <;> rfl

lemma swapSeq_idx0_10 : swapSeq idx0 (![1, 0] : Fin 2 → Fin 2) = ![0, 1] := by
  ext k; fin_cases k <;> rfl

/-- Lift of `genMat` to the free algebra on `KLRGen (Fin 2) 2`. -/
noncomputable def freeRep : FreeAlgebra ℂ (KLRGen (Fin 2) 2) →ₐ[ℂ] Mat :=
  FreeAlgebra.lift ℂ genMat

lemma freeRep_respects_rel {x y : FreeAlgebra ℂ (KLRGen (Fin 2) 2)}
    (h : KLRRel cexDatum 2 x y) : freeRep x = freeRep y := by
  have map_evalBivar : ∀ (R : P) (a b : FreeAlgebra ℂ (KLRGen (Fin 2) 2)),
      freeRep (evalBivar R a b) = evalBivar R (freeRep a) (freeRep b) := by
    intro R a b
    simp [evalBivar, map_sum, map_mul, map_pow, AlgHom.commutes]
  have h01 : (![0, 0] : Fin 2 → Fin 2) ≠ ![0, 1] := fun e => by simpa using congrFun e 1
  have h02 : (![0, 0] : Fin 2 → Fin 2) ≠ ![1, 0] := fun e => by simpa using congrFun e 0
  have h03 : (![0, 0] : Fin 2 → Fin 2) ≠ ![1, 1] := fun e => by simpa using congrFun e 0
  have h12 : (![0, 1] : Fin 2 → Fin 2) ≠ ![1, 0] := fun e => by simpa using congrFun e 0
  have h13 : (![0, 1] : Fin 2 → Fin 2) ≠ ![1, 1] := fun e => by simpa using congrFun e 0
  have h23 : (![1, 0] : Fin 2 → Fin 2) ≠ ![1, 1] := fun e => by simpa using congrFun e 1
  cases h with
  | sum_e =>
      rw [map_sum, map_one, univ_fin2_seq]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        h01, h02, h03, h12, h13, h23, or_self, not_false_eq_true, Finset.sum_singleton,
        freeRep, FreeAlgebra.lift_ι_apply, genMat]
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagMat]
  | e_mul μ ν =>
      simp only [map_mul, freeRep, FreeAlgebra.lift_ι_apply]
      rcases fin2_seq_cases μ with rfl | rfl | rfl | rfl <;>
        rcases fin2_seq_cases ν with rfl | rfl | rfl | rfl <;>
        simp [h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm,
          h23.symm, genMat, diagMat_mul, diagMat_zero]
  | e_y k ν =>
      fin_cases k <;> rcases fin2_seq_cases ν with rfl | rfl | rfl | rfl <;>
        simp [freeRep, genMat, diagMat_mul]
  | y_e k ν =>
      fin_cases k <;> rcases fin2_seq_cases ν with rfl | rfl | rfl | rfl <;>
        simp [freeRep, genMat, diagMat_mul]
  | e_psi r ν =>
      rw [r0_eq r]
      rcases fin2_seq_cases ν with rfl | rfl | rfl | rfl <;>
        (ext i j; fin_cases i <;> fin_cases j <;>
          simp [freeRep, genMat, swapSeq, idx0, leftStrand, rightStrand, diagMat, e10Mat, e01Mat,
            Matrix.mul_apply, Fin.sum_univ_two])
  | psi_e r ν =>
      rw [r0_eq r]
      rcases fin2_seq_cases ν with rfl | rfl | rfl | rfl <;>
        (ext i j; fin_cases i <;> fin_cases j <;>
          simp [freeRep, genMat, diagMat, e10Mat, e01Mat, Matrix.mul_apply, Fin.sum_univ_two])
  | y_comm k l ν =>
      fin_cases k <;> fin_cases l <;> rcases fin2_seq_cases ν with rfl | rfl | rfl | rfl <;>
        simp [freeRep, genMat, diagMat_mul, mul_comm]
  | y_psi_ne r k _ hk0 hk1 =>
      rw [leftStrand_r0] at hk0
      rw [rightStrand_r0] at hk1
      fin_cases k <;> contradiction
  | psi_y_right r ν =>
      rw [r0_eq r]
      rcases fin2_seq_cases ν with rfl | rfl | rfl | rfl <;>
        (ext i j; fin_cases i <;> fin_cases j <;>
          simp [freeRep, genMat, swapSeq, idx0, leftStrand, rightStrand, diagMat, e10Mat, e01Mat,
            Matrix.mul_apply, Fin.sum_univ_two, mul_comm])
  | y_right_psi r ν =>
      rw [r0_eq r]
      rcases fin2_seq_cases ν with rfl | rfl | rfl | rfl <;>
        (ext i j; fin_cases i <;> fin_cases j <;>
          simp [freeRep, genMat, swapSeq, idx0, leftStrand, rightStrand, diagMat, e10Mat, e01Mat,
            Matrix.mul_apply, Fin.sum_univ_two, mul_comm])
  | psi_sq r ν =>
      rw [r0_eq r, map_mul, map_mul, map_evalBivar]
      have hls : leftStrand idx0 = 0 := rfl
      have hrs : rightStrand idx0 = 1 := rfl
      rw [hls, hrs]
      simp only [freeRep, FreeAlgebra.lift_ι_apply]
      rcases fin2_seq_cases ν with rfl | rfl | rfl | rfl
      · have hQ : cexDatum.Q (![0, 0] 0) (![0, 0] 1) = 0 := rfl
        have he : genMat (.e ![0, 0]) = 0 := rfl
        have hp : genMat (.psi idx0 ![0, 0]) = 0 := rfl
        rw [hQ, he, hp, mul_zero, mul_zero]
      · rw [swapSeq_idx0_01]
        have hQ : cexDatum.Q (![0, 1] 0) (![0, 1] 1) = qPoly := rfl
        have h1 : genMat (.psi idx0 ![1, 0]) = e01Mat qPoly := by simp [genMat]
        have h2 : genMat (.psi idx0 ![0, 1]) = e10Mat 1 := by simp [genMat]
        have h3 : genMat (.y 0 ![0, 1]) = diagMat (X 0) 0 := by simp [genMat]
        have h4 : genMat (.y 1 ![0, 1]) = diagMat (X 1) 0 := by simp [genMat]
        have h5 : genMat (.e ![0, 1]) = diagMat 1 0 := by simp [genMat]
        rw [hQ, h1, h2, h3, h4, h5, evalBivar_qPoly_01]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [e01Mat, e10Mat, diagMat, Matrix.mul_apply, Fin.sum_univ_two]
      · rw [swapSeq_idx0_10]
        have hQ : cexDatum.Q (![1, 0] 0) (![1, 0] 1) = qPoly := rfl
        have h1 : genMat (.psi idx0 ![0, 1]) = e10Mat 1 := by simp [genMat]
        have h2 : genMat (.psi idx0 ![1, 0]) = e01Mat qPoly := by simp [genMat]
        have h3 : genMat (.y 0 ![1, 0]) = diagMat 0 (X 1) := by simp [genMat]
        have h4 : genMat (.y 1 ![1, 0]) = diagMat 0 (X 0) := by simp [genMat]
        have h5 : genMat (.e ![1, 0]) = diagMat 0 1 := by simp [genMat]
        rw [hQ, h1, h2, h3, h4, h5, evalBivar_qPoly_10]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [e01Mat, e10Mat, diagMat, Matrix.mul_apply, Fin.sum_univ_two]
      · have hQ : cexDatum.Q (![1, 1] 0) (![1, 1] 1) = 0 := rfl
        have he : genMat (.e ![1, 1]) = 0 := rfl
        have hp : genMat (.psi idx0 ![1, 1]) = 0 := rfl
        rw [hQ, he, hp, mul_zero, mul_zero]
  | psi_comm r s _ hrs =>
      have := r.2; have := s.2; omega
  | psi_braid r _ =>
      have := r.2; omega

/-- The `ℂ`-algebra homomorphism `ρ : KLRAlgebra cexDatum 2 →ₐ[ℂ] Mat`. -/
noncomputable def rho : KLRAlgebra cexDatum 2 →ₐ[ℂ] Mat :=
  RingQuot.liftAlgHom ℂ ⟨freeRep, fun {_ _} h => freeRep_respects_rel h⟩

lemma rho_mkGen (g : KLRGen (Fin 2) 2) : rho (mkGen cexDatum 2 g) = genMat g := by
  simp [rho, mkGen, freeRep]

lemma genMat_mem_matHomog (g : KLRGen (Fin 2) 2) :
    genMat g ∈ matHomog (genDeg cexDatum g) := by
  cases g with
  | e ν =>
      rcases fin2_seq_cases ν with rfl | rfl | rfl | rfl
      · exact (matHomog 0).zero_mem
      · exact ⟨polyHomog_one, polyHomog_zero _, polyHomog_zero _, polyHomog_zero _, dvd_zero _⟩
      · exact ⟨polyHomog_zero _, polyHomog_one, polyHomog_zero _, polyHomog_zero _, dvd_zero _⟩
      · exact (matHomog 0).zero_mem
  | y k ν =>
      fin_cases k <;> rcases fin2_seq_cases ν with rfl | rfl | rfl | rfl
      · exact (matHomog _).zero_mem
      · exact ⟨polyHomog_X 0, polyHomog_zero _, polyHomog_zero _, polyHomog_zero _, dvd_zero _⟩
      · exact ⟨polyHomog_zero _, polyHomog_X 1, polyHomog_zero _, polyHomog_zero _, dvd_zero _⟩
      · exact (matHomog _).zero_mem
      · exact (matHomog _).zero_mem
      · exact ⟨polyHomog_X 1, polyHomog_zero _, polyHomog_zero _, polyHomog_zero _, dvd_zero _⟩
      · exact ⟨polyHomog_zero _, polyHomog_X 0, polyHomog_zero _, polyHomog_zero _, dvd_zero _⟩
      · exact (matHomog _).zero_mem
  | psi r ν =>
      rw [r0_eq r]
      rcases fin2_seq_cases ν with rfl | rfl | rfl | rfl
      · exact (matHomog _).zero_mem
      · have hd : genDeg cexDatum (.psi idx0 ![0, 1]) = 4 := by
          simp [genDeg, cexDatum, idx0, leftStrand, rightStrand]
        rw [hd]
        exact ⟨polyHomog_zero _, polyHomog_zero _, polyHomog_one, polyHomog_zero _, dvd_zero _⟩
      · have hd : genDeg cexDatum (.psi idx0 ![1, 0]) = 4 := by
          simp [genDeg, cexDatum, idx0, leftStrand, rightStrand]
        rw [hd]
        exact ⟨polyHomog_zero _, polyHomog_zero _, polyHomog_zero _, polyHomog_qPoly, dvd_rfl⟩
      · exact (matHomog _).zero_mem

lemma list_prod_mem_matHomog (w : List (KLRGen (Fin 2) 2)) :
    rho (w.map (mkGen cexDatum 2)).prod ∈ matHomog (w.map (genDeg cexDatum)).sum := by
  induction w with
  | nil => simpa using matHomog_one
  | cons g ws ih =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, map_mul, rho_mkGen]
      exact matHomog_mul (genMat_mem_matHomog g) ih

lemma rho_homogeneous {deg : ℤ} {x : KLRAlgebra cexDatum 2}
    (hx : x ∈ homogeneousSubspace cexDatum 2 deg) : rho x ∈ matHomog deg := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb => by rw [map_add]; exact (matHomog deg).add_mem ha hb)
    (fun z _ _ ha => by rw [map_smul]; exact (matHomog deg).smul_mem z ha) hx
  rintro _ ⟨w, rfl, rfl⟩
  exact list_prod_mem_matHomog w

lemma matHomog_neg2_eq_zero {M : Mat} (hM : M ∈ matHomog (-2)) : M = 0 := by
  have h00 : M 0 0 = 0 := polyHomog_neg_eq_zero (by omega) hM.1
  have h11 : M 1 1 = 0 := polyHomog_neg_eq_zero (by omega) hM.2.1
  have h10 : M 1 0 = 0 := polyHomog_neg_eq_zero (by omega) hM.2.2.1
  have h01 : M 0 1 = 0 := qPoly_dvd_small_eq_zero (by omega) hM.2.2.2.1 hM.2.2.2.2
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

lemma matHomog_zero_eq_diag {M : Mat} (hM : M ∈ matHomog 0) :
    ∃ z₀ z₁ : ℂ, M = diagMat (C z₀) (C z₁) := by
  have h00 := polyHomog_zero_eq_C hM.1
  have h11 := polyHomog_zero_eq_C hM.2.1
  have h10 : M 1 0 = 0 := polyHomog_neg_eq_zero (by omega) hM.2.2.1
  have h01 : M 0 1 = 0 := qPoly_dvd_small_eq_zero (by omega) hM.2.2.2.1 hM.2.2.2.2
  refine ⟨coeff 0 (M 0 0), coeff 0 (M 1 1), Matrix.ext fun i j => ?_⟩
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

lemma matHomog_two_eq_diag_linear {M : Mat} (hM : M ∈ matHomog 2) :
    ∃ f g : P, M = diagMat f g ∧
      (∃ α β : ℂ, f = C α * X 0 + C β * X 1) ∧
      (∃ α β : ℂ, g = C α * X 0 + C β * X 1) := by
  have h00 := polyHomog_two_eq_linear hM.1
  have h11 := polyHomog_two_eq_linear hM.2.1
  have h10 : M 1 0 = 0 := polyHomog_neg_eq_zero (by omega) hM.2.2.1
  have h01 : M 0 1 = 0 := qPoly_dvd_small_eq_zero (by omega) hM.2.2.2.1 hM.2.2.2.2
  refine ⟨M 0 0, M 1 1, ?_, ⟨_, _, h00⟩, ⟨_, _, h11⟩⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagMat, h01, h10]

lemma matHomog_four_offdiag {M : Mat} (hM : M ∈ matHomog 4) :
    (∃ μ₀ : ℂ, M 1 0 = C μ₀) ∧ (∃ μ₁ : ℂ, M 0 1 = C μ₁ * qPoly) := by
  have h10 : PolyHomog 0 (M 1 0) := by simpa using hM.2.2.1
  have h01 : PolyHomog 8 (M 0 1) := by simpa using hM.2.2.2.1
  exact ⟨⟨coeff 0 (M 1 0), polyHomog_zero_eq_C h10⟩, qPoly_dvd_deg8_eq_C_mul h01 hM.2.2.2.2⟩

/-! ### Classical `SL_2(ℂ)` binary quartic invariants `I` and `J` -/

/-- The weight-`4` invariant `I` of `A₀ u⁴ + 4 A₁ u³ v + 6 A₂ u² v² + 4 A₃ u v³ + A₄ v⁴`. -/
def quarticI (A₀ A₁ A₂ A₃ A₄ : ℂ) : ℂ :=
  A₀ * A₄ - 4 * A₁ * A₃ + 3 * A₂ ^ 2

/-- The weight-`6` invariant `J` (catalecticant determinant) of a binary quartic. -/
def quarticJ (A₀ A₁ A₂ A₃ A₄ : ℂ) : ℂ :=
  A₀ * (A₂ * A₄ - A₃ ^ 2) - A₁ * (A₁ * A₄ - A₂ * A₃) + A₂ * (A₁ * A₃ - A₂ ^ 2)

lemma quarticI_transform (α β δ ε c : ℂ) :
    quarticI
      (α ^ 4 + 6 * c * α ^ 2 * δ ^ 2 + δ ^ 4)
      (α ^ 3 * β + 3 * c * (α * β * δ ^ 2 + α ^ 2 * δ * ε) + δ ^ 3 * ε)
      (α ^ 2 * β ^ 2 + c * (β ^ 2 * δ ^ 2 + 4 * α * β * δ * ε + α ^ 2 * ε ^ 2) +
        δ ^ 2 * ε ^ 2)
      (α * β ^ 3 + 3 * c * (β ^ 2 * δ * ε + α * β * ε ^ 2) + δ * ε ^ 3)
      (β ^ 4 + 6 * c * β ^ 2 * ε ^ 2 + ε ^ 4) =
    (α * ε - β * δ) ^ 4 * (1 + 3 * c ^ 2) := by
  unfold quarticI
  ring

lemma quarticJ_transform (α β δ ε c : ℂ) :
    quarticJ
      (α ^ 4 + 6 * c * α ^ 2 * δ ^ 2 + δ ^ 4)
      (α ^ 3 * β + 3 * c * (α * β * δ ^ 2 + α ^ 2 * δ * ε) + δ ^ 3 * ε)
      (α ^ 2 * β ^ 2 + c * (β ^ 2 * δ ^ 2 + 4 * α * β * δ * ε + α ^ 2 * ε ^ 2) +
        δ ^ 2 * ε ^ 2)
      (α * β ^ 3 + 3 * c * (β ^ 2 * δ * ε + α * β * ε ^ 2) + δ * ε ^ 3)
      (β ^ 4 + 6 * c * β ^ 2 * ε ^ 2 + ε ^ 4) =
    (α * ε - β * δ) ^ 6 * (c * (1 - c ^ 2)) := by
  unfold quarticJ
  ring

lemma no_quartic_conj_equiv (γ α β δ ε : ℂ) (hγ : γ ≠ 0)
    (heq : (C α * (X 0 : P) + C β * X 1) ^ 4 +
        C (6 * starRingEnd ℂ c₀) *
          ((C α * X 0 + C β * X 1) ^ 2 * (C δ * X 0 + C ε * X 1) ^ 2) +
        (C δ * X 0 + C ε * X 1) ^ 4 = C γ * qPoly) : False := by
  set cb : ℂ := starRingEnd ℂ c₀
  set A₀ := α ^ 4 + 6 * cb * α ^ 2 * δ ^ 2 + δ ^ 4
  set A₁ := α ^ 3 * β + 3 * cb * (α * β * δ ^ 2 + α ^ 2 * δ * ε) + δ ^ 3 * ε
  set A₂ := α ^ 2 * β ^ 2 + cb * (β ^ 2 * δ ^ 2 + 4 * α * β * δ * ε + α ^ 2 * ε ^ 2) +
    δ ^ 2 * ε ^ 2
  set A₃ := α * β ^ 3 + 3 * cb * (β ^ 2 * δ * ε + α * β * ε ^ 2) + δ * ε ^ 3
  set A₄ := β ^ 4 + 6 * cb * β ^ 2 * ε ^ 2 + ε ^ 4
  have hpoly : C A₀ * (X 0 : P) ^ 4 + C (4 * A₁) * (X 0 ^ 3 * X 1 ^ 1) +
      C (6 * A₂) * (X 0 ^ 2 * X 1 ^ 2) + C (4 * A₃) * (X 0 ^ 1 * X 1 ^ 3) +
      C A₄ * X 1 ^ 4 = C γ * qPoly := by
    rw [← heq]
    simp only [A₀, A₁, A₂, A₃, A₄, map_add, map_mul, map_pow, map_ofNat]
    ring
  have hmonL : C A₀ * (X 0 : P) ^ 4 + C (4 * A₁) * (X 0 ^ 3 * X 1 ^ 1) +
      C (6 * A₂) * (X 0 ^ 2 * X 1 ^ 2) + C (4 * A₃) * (X 0 ^ 1 * X 1 ^ 3) +
      C A₄ * X 1 ^ 4 =
      monomial (mon 4 0) A₀ + monomial (mon 3 1) (4 * A₁) +
      monomial (mon 2 2) (6 * A₂) + monomial (mon 1 3) (4 * A₃) +
      monomial (mon 0 4) A₄ := by
    have h40 : C A₀ * (X 0 : P) ^ 4 = C A₀ * (X 0 ^ 4 * X 1 ^ 0) := by simp
    have h04 : C A₄ * (X 1 : P) ^ 4 = C A₄ * (X 0 ^ 0 * X 1 ^ 4) := by simp
    rw [h40, h04]
    simp only [C_mul_X_pow_mul_X_pow]
  have hmonR : C γ * qPoly =
      monomial (mon 4 0) γ + monomial (mon 2 2) (γ * (6 * c₀)) + monomial (mon 0 4) γ := by
    rw [qPoly_eq_monomials, mul_add, mul_add, C_mul_monomial, C_mul_monomial, C_mul_monomial,
      mul_one]
  rw [hmonL, hmonR] at hpoly
  have extc : ∀ p q : ℕ,
      coeff (mon p q) (monomial (mon 4 0) A₀ + monomial (mon 3 1) (4 * A₁) +
        monomial (mon 2 2) (6 * A₂) + monomial (mon 1 3) (4 * A₃) + monomial (mon 0 4) A₄) =
      coeff (mon p q) (monomial (mon 4 0) γ + monomial (mon 2 2) (γ * (6 * c₀)) +
        monomial (mon 0 4) γ) := fun p q => congrArg (coeff (mon p q)) hpoly
  have m_eq : ∀ p₁ q₁ p₂ q₂ : ℕ, mon p₁ q₁ = mon p₂ q₂ ↔ p₁ = p₂ ∧ q₁ = q₂ :=
    fun _ _ _ _ => ⟨mon_inj, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  have hA₀ : A₀ = γ := by simpa [coeff_add, coeff_monomial, m_eq] using extc 4 0
  have hA₁4 : 4 * A₁ = 0 := by simpa [coeff_add, coeff_monomial, m_eq] using extc 3 1
  have hA₂6 : 6 * A₂ = γ * (6 * c₀) := by simpa [coeff_add, coeff_monomial, m_eq] using extc 2 2
  have hA₃4 : 4 * A₃ = 0 := by simpa [coeff_add, coeff_monomial, m_eq] using extc 1 3
  have hA₄ : A₄ = γ := by simpa [coeff_add, coeff_monomial, m_eq] using extc 0 4
  have hA₁ : A₁ = 0 := (mul_eq_zero.mp hA₁4).resolve_left (by norm_num)
  have hA₃ : A₃ = 0 := (mul_eq_zero.mp hA₃4).resolve_left (by norm_num)
  have hA₂ : A₂ = γ * c₀ :=
    mul_left_cancel₀ (by norm_num : (6 : ℂ) ≠ 0) (by linear_combination hA₂6)
  set Δ := α * ε - β * δ
  have hI : Δ ^ 4 * (1 + 3 * cb ^ 2) = γ ^ 2 * (1 + 3 * c₀ ^ 2) := by
    rw [← quarticI_transform α β δ ε cb]
    change quarticI A₀ A₁ A₂ A₃ A₄ = _
    rw [hA₀, hA₁, hA₂, hA₃, hA₄]
    unfold quarticI; ring
  have hJ : Δ ^ 6 * (cb * (1 - cb ^ 2)) = γ ^ 3 * (c₀ * (1 - c₀ ^ 2)) := by
    rw [← quarticJ_transform α β δ ε cb]
    change quarticJ A₀ A₁ A₂ A₃ A₄ = _
    rw [hA₀, hA₁, hA₂, hA₃, hA₄]
    unfold quarticJ; ring
  have hcb : cb = 1 - Complex.I := by
    simp only [cb, c₀, map_add, map_one, Complex.conj_I, sub_eq_add_neg]
  have hI1 : 1 + 3 * c₀ ^ 2 = 1 + 6 * Complex.I := by
    simp only [c₀]; linear_combination 3 * Complex.I_sq
  have hI2 : 1 + 3 * cb ^ 2 = 1 - 6 * Complex.I := by
    rw [hcb]; linear_combination 3 * Complex.I_sq
  have hJ1 : c₀ * (1 - c₀ ^ 2) = 3 - Complex.I := by
    simp only [c₀]; linear_combination (-3 - Complex.I) * Complex.I_sq
  have hJ2 : cb * (1 - cb ^ 2) = 3 + Complex.I := by
    rw [hcb]; linear_combination (-3 + Complex.I) * Complex.I_sq
  have hI1_ne : (1 : ℂ) + 6 * Complex.I ≠ 0 := by
    intro h
    have him : ((1 : ℂ) + 6 * Complex.I).im = 0 := by rw [h, Complex.zero_im]
    simp at him
  have hΔ4_ne : Δ ^ 4 ≠ 0 := by
    intro h
    rw [h, zero_mul, hI1] at hI
    exact mul_ne_zero (pow_ne_zero 2 hγ) hI1_ne hI.symm
  have hΔ_ne : Δ ≠ 0 := fun h => hΔ4_ne (by simp [h])
  have hcross : (γ ^ 6 * Δ ^ 12) * ((1 + 3 * c₀ ^ 2) ^ 3 * (cb * (1 - cb ^ 2)) ^ 2) =
      (γ ^ 6 * Δ ^ 12) * ((1 + 3 * cb ^ 2) ^ 3 * (c₀ * (1 - c₀ ^ 2)) ^ 2) := by
    have hI3 := congrArg (fun z => z ^ 3) hI
    have hJ2e := congrArg (fun z => z ^ 2) hJ
    calc
      (γ ^ 6 * Δ ^ 12) * ((1 + 3 * c₀ ^ 2) ^ 3 * (cb * (1 - cb ^ 2)) ^ 2)
          = (γ ^ 2 * (1 + 3 * c₀ ^ 2)) ^ 3 * (Δ ^ 6 * (cb * (1 - cb ^ 2))) ^ 2 := by ring
      _ = (Δ ^ 4 * (1 + 3 * cb ^ 2)) ^ 3 * (γ ^ 3 * (c₀ * (1 - c₀ ^ 2))) ^ 2 := by
            rw [← hI3, hJ2e]
      _ = (γ ^ 6 * Δ ^ 12) * ((1 + 3 * cb ^ 2) ^ 3 * (c₀ * (1 - c₀ ^ 2)) ^ 2) := by ring
  have hcoef := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 6 hγ) (pow_ne_zero 12 hΔ_ne)) hcross
  rw [hI1, hI2, hJ1, hJ2] at hcoef
  have hdiff : ((1 : ℂ) + 6 * Complex.I) ^ 3 * (3 + Complex.I) ^ 2 -
      (1 - 6 * Complex.I) ^ 3 * (3 - Complex.I) ^ 2 = -(4452 * Complex.I) := by
    have hsq : Complex.I ^ 2 = -1 := Complex.I_sq
    have h13 : ((1 : ℂ) + 6 * Complex.I) ^ 3 = -107 - 198 * Complex.I := by
      linear_combination (108 + 216 * Complex.I) * hsq
    have h23 : ((1 : ℂ) - 6 * Complex.I) ^ 3 = -107 + 198 * Complex.I := by
      linear_combination (108 - 216 * Complex.I) * hsq
    have h12 : ((3 : ℂ) + Complex.I) ^ 2 = 8 + 6 * Complex.I := by linear_combination hsq
    have h22 : ((3 : ℂ) - Complex.I) ^ 2 = 8 - 6 * Complex.I := by linear_combination hsq
    rw [h13, h23, h12, h22]
    ring
  have hzero : -(4452 * Complex.I) = (0 : ℂ) := by
    rw [← hdiff, sub_eq_zero]; exact hcoef
  have him : (-(4452 * Complex.I)).im = 0 := by rw [hzero, Complex.zero_im]
  simp at him

/-! ### Putting everything together on `KLRAlgebra cexDatum 2` -/

lemma mkGen_mem_homog (g : KLRGen (Fin 2) 2) :
    mkGen cexDatum 2 g ∈ homogeneousSubspace cexDatum 2 (genDeg cexDatum g) :=
  Submodule.subset_span ⟨[g], by simp, by simp⟩

lemma mk_rel_eq {x y : FreeAlgebra ℂ (KLRGen (Fin 2) 2)} (h : KLRRel cexDatum 2 x y) :
    RingQuot.mkAlgHom ℂ (KLRRel cexDatum 2) x = RingQuot.mkAlgHom ℂ (KLRRel cexDatum 2) y :=
  RingQuot.mkAlgHom_rel ℂ h

/-- Underlying residue sequence of a generator in `KLRGen (Fin 2) 2`. -/
def genSeq : KLRGen (Fin 2) 2 → (Fin 2 → Fin 2)
  | .e ν => ν
  | .y _ ν => ν
  | .psi _ ν => ν

lemma mkGen_mul_e (g : KLRGen (Fin 2) 2) (ν : Fin 2 → Fin 2) :
    mkGen cexDatum 2 g * mkGen cexDatum 2 (.e ν) =
      if genSeq g = ν then mkGen cexDatum 2 g else 0 := by
  have he_mul : ∀ μ τ : Fin 2 → Fin 2,
      mkGen cexDatum 2 (.e μ) * mkGen cexDatum 2 (.e τ) =
        if μ = τ then mkGen cexDatum 2 (.e μ) else 0 := by
    intro μ τ
    have h := mk_rel_eq (KLRRel.e_mul (D := cexDatum) μ τ)
    rw [map_mul] at h
    by_cases hμτ : μ = τ
    · rw [if_pos hμτ] at h ⊢; exact h
    · rw [if_neg hμτ, map_zero] at h; rw [if_neg hμτ]; exact h
  cases g with
  | e μ => exact he_mul μ ν
  | y k μ =>
      have hy : mkGen cexDatum 2 (.y k μ) * mkGen cexDatum 2 (.e μ) =
          mkGen cexDatum 2 (.y k μ) := by
        simpa [mkGen, map_mul] using mk_rel_eq (KLRRel.y_e (D := cexDatum) k μ)
      by_cases h : μ = ν
      · subst h; change _ = if μ = μ then _ else _; rw [if_pos rfl]; exact hy
      · change _ = if μ = ν then _ else _
        rw [if_neg h, ← hy, mul_assoc, he_mul μ ν, if_neg h, mul_zero]
  | psi r μ =>
      have hp : mkGen cexDatum 2 (.psi r μ) * mkGen cexDatum 2 (.e μ) =
          mkGen cexDatum 2 (.psi r μ) := by
        simpa [mkGen, map_mul] using mk_rel_eq (KLRRel.psi_e (D := cexDatum) r μ)
      by_cases h : μ = ν
      · subst h; change _ = if μ = μ then _ else _; rw [if_pos rfl]; exact hp
      · change _ = if μ = ν then _ else _
        rw [if_neg h, ← hp, mul_assoc, he_mul μ ν, if_neg h, mul_zero]

/-- If a ring homomorphism from `KLRAlgebra cexDatum 2` maps `ℂ`-scalars and every generator into a
subring `S ⊆ Mat`, then its entire range lies in `S`. -/
lemma ringHom_range_le_subring (φ : KLRAlgebra cexDatum 2 →+* Mat) (S : Subring Mat)
    (hscalar : ∀ z : ℂ, φ (algebraMap ℂ (KLRAlgebra cexDatum 2) z) ∈ S)
    (hgen : ∀ g : KLRGen (Fin 2) 2, φ (mkGen cexDatum 2 g) ∈ S) :
    ∀ x : KLRAlgebra cexDatum 2, φ x ∈ S := by
  intro x
  obtain ⟨fx, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (KLRRel cexDatum 2) x
  induction fx using FreeAlgebra.induction with
  | grade0 z => rw [AlgHom.commutes]; exact hscalar z
  | grade1 g => exact hgen g
  | add a b ha hb => rw [map_add, map_add]; exact S.add_mem ha hb
  | mul a b ha hb => rw [map_mul, map_mul]; exact S.mul_mem ha hb

/-- Upper-triangular matrices in `Mat` form a subring. -/
noncomputable def upperSubring : Subring Mat where
  carrier := {M | M 1 0 = 0}
  one_mem' := rfl
  mul_mem' {M N} hM hN := by
    have hM' : M 1 0 = 0 := hM
    have hN' : N 1 0 = 0 := hN
    change (M * N) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hM', hN', zero_mul, mul_zero, add_zero]
  zero_mem' := rfl
  add_mem' {M N} hM hN := by change M 1 0 + N 1 0 = 0; rw [hM, hN, add_zero]
  neg_mem' {M} hM := by change -(M 1 0) = 0; rw [hM, neg_zero]

/-- Lower-triangular matrices in `Mat` form a subring. -/
noncomputable def lowerSubring : Subring Mat where
  carrier := {M | M 0 1 = 0}
  one_mem' := rfl
  mul_mem' {M N} hM hN := by
    have hM' : M 0 1 = 0 := hM
    have hN' : N 0 1 = 0 := hN
    change (M * N) 0 1 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hM', hN', mul_zero, zero_mul, add_zero]
  zero_mem' := rfl
  add_mem' {M N} hM hN := by change M 0 1 + N 0 1 = 0; rw [hM, hN, add_zero]
  neg_mem' {M} hM := by change -(M 0 1) = 0; rw [hM, neg_zero]

lemma no_homog_conjLinear_auto
    (σ : KLRAlgebra cexDatum 2 ≃+* KLRAlgebra cexDatum 2)
    (hconj : IsConjugateLinear σ.toRingHom)
    (hhom : IsHomogeneous cexDatum 2 σ) : False := by
  set φ : KLRAlgebra cexDatum 2 →+* Mat := rho.toRingHom.comp σ.toRingHom
  have hφ_gen : ∀ g : KLRGen (Fin 2) 2, φ (mkGen cexDatum 2 g) ∈ matHomog (genDeg cexDatum g) :=
    fun g => rho_homogeneous (hhom _ _ (mkGen_mem_homog g))
  have hφ_scalar : ∀ z : ℂ,
      φ (algebraMap ℂ (KLRAlgebra cexDatum 2) z) =
        diagMat (C (starRingEnd ℂ z)) (C (starRingEnd ℂ z)) := by
    intro z
    change rho (σ (algebraMap ℂ (KLRAlgebra cexDatum 2) z)) = _
    rw [Algebra.algebraMap_eq_smul_one, show σ (z • (1 : KLRAlgebra cexDatum 2)) =
      starRingEnd ℂ z • σ 1 from hconj z 1, map_one, map_smul, map_one,
      ← Algebra.algebraMap_eq_smul_one, algebraMap_mat]
  -- Step 1: `φ` kills the monochromatic blocks `![0, 0]` and `![1, 1]`.
  have hkill_mono : ∀ i : Fin 2, φ (mkGen cexDatum 2 (.e ![i, i])) = 0 := by
    intro i
    have hdeg : genDeg cexDatum (.psi idx0 ![i, i]) = -2 := by
      simp [genDeg, cexDatum, idx0, leftStrand, rightStrand]
    have hpsi0 : φ (mkGen cexDatum 2 (.psi idx0 ![i, i])) = 0 :=
      matHomog_neg2_eq_zero (hdeg ▸ hφ_gen (.psi idx0 ![i, i]))
    have hrel := mk_rel_eq (KLRRel.psi_y_right (D := cexDatum) idx0 ![i, i])
    have heq_i : (![i, i] : Fin 2 → Fin 2) (leftStrand idx0) = ![i, i] (rightStrand idx0) := rfl
    rw [if_pos heq_i, map_sub, map_mul, map_mul] at hrel
    have hφrel : φ (mkGen cexDatum 2 (.psi idx0 ![i, i])) *
        φ (mkGen cexDatum 2 (.y (rightStrand idx0) ![i, i])) -
        φ (mkGen cexDatum 2 (.y (leftStrand idx0) (swapSeq idx0 ![i, i]))) *
        φ (mkGen cexDatum 2 (.psi idx0 ![i, i])) = φ (mkGen cexDatum 2 (.e ![i, i])) := by
      simpa [mkGen, map_sub, map_mul] using congrArg φ hrel
    rw [hpsi0, zero_mul, mul_zero, sub_zero] at hφrel
    exact hφrel.symm
  have hkill_mono_gen : ∀ (g : KLRGen (Fin 2) 2) (i : Fin 2),
      genSeq g = ![i, i] → φ (mkGen cexDatum 2 g) = 0 := by
    intro g i hgi
    have he := mkGen_mul_e g ![i, i]
    rw [if_pos hgi] at he
    rw [← he, map_mul, hkill_mono i, mul_zero]
  -- Step 2: `e10Mat 1` and `e01Mat qPoly` lie in the range of `φ`.
  have hnot_upper : ¬ ∀ g : KLRGen (Fin 2) 2, φ (mkGen cexDatum 2 g) ∈ upperSubring := by
    intro hall
    have hmem := ringHom_range_le_subring φ upperSubring
      (fun z => by rw [hφ_scalar]; rfl) hall (σ.symm (mkGen cexDatum 2 (.psi idx0 ![0, 1])))
    have hx : φ (σ.symm (mkGen cexDatum 2 (.psi idx0 ![0, 1]))) = e10Mat 1 := by
      change rho (σ (σ.symm _)) = _
      simp [rho_mkGen, genMat]
    rw [hx] at hmem
    exact one_ne_zero hmem
  have hnot_lower : ¬ ∀ g : KLRGen (Fin 2) 2, φ (mkGen cexDatum 2 g) ∈ lowerSubring := by
    intro hall
    have hmem := ringHom_range_le_subring φ lowerSubring
      (fun z => by rw [hφ_scalar]; rfl) hall (σ.symm (mkGen cexDatum 2 (.psi idx0 ![1, 0])))
    have hx : φ (σ.symm (mkGen cexDatum 2 (.psi idx0 ![1, 0]))) = e01Mat qPoly := by
      change rho (σ (σ.symm _)) = _
      simp [rho_mkGen, genMat]
    rw [hx] at hmem
    exact qPoly_ne_zero hmem
  -- Step 3: Orthogonal degree-0 idempotents `φ(e(0, 1))` and `φ(e(1, 0))`.
  set eA := mkGen cexDatum 2 (.e ![0, 1])
  set eB := mkGen cexDatum 2 (.e ![1, 0])
  obtain ⟨z₀, z₁, heA⟩ := matHomog_zero_eq_diag (hφ_gen (.e ![0, 1]))
  have heA_idem : φ eA * φ eA = φ eA := by
    rw [← map_mul, show eA * eA = eA by simpa [eA, genSeq] using mkGen_mul_e (.e ![0, 1]) ![0, 1]]
  have heAB_sum : φ eA + φ eB = 1 := by
    have hs := congrArg φ (mk_rel_eq (KLRRel.sum_e (D := cexDatum) (n := 2)))
    rw [map_sum, map_sum, map_one, map_one, univ_fin2_seq] at hs
    have h01 : (![0, 0] : Fin 2 → Fin 2) ≠ ![0, 1] := fun e => by simpa using congrFun e 1
    have h02 : (![0, 0] : Fin 2 → Fin 2) ≠ ![1, 0] := fun e => by simpa using congrFun e 0
    have h03 : (![0, 0] : Fin 2 → Fin 2) ≠ ![1, 1] := fun e => by simpa using congrFun e 0
    have h12 : (![0, 1] : Fin 2 → Fin 2) ≠ ![1, 0] := fun e => by simpa using congrFun e 0
    have h13 : (![0, 1] : Fin 2 → Fin 2) ≠ ![1, 1] := fun e => by simpa using congrFun e 0
    have h23 : (![1, 0] : Fin 2 → Fin 2) ≠ ![1, 1] := fun e => by simpa using congrFun e 1
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      h01, h02, h03, h12, h13, h23, or_self, not_false_eq_true, Finset.sum_singleton] at hs
    change φ (mkGen cexDatum 2 (.e ![0, 0])) +
      (φ eA + (φ eB + φ (mkGen cexDatum 2 (.e ![1, 1])))) = 1 at hs
    rw [hkill_mono 0, hkill_mono 1, zero_add, add_zero] at hs
    exact hs
  have idem_complex : ∀ z : ℂ, z * z = z → z = 0 ∨ z = 1 := by
    intro z hz
    have hfac : z * (z - 1) = 0 := by linear_combination hz
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hz₀ : z₀ = 0 ∨ z₀ = 1 := by
    have h := congrArg (fun M : Mat => coeff 0 (M 0 0)) heA_idem
    rw [heA, diagMat_mul] at h
    change coeff 0 (C z₀ * C z₀) = coeff 0 (C z₀) at h
    rw [← map_mul, coeff_C, if_pos rfl, coeff_C, if_pos rfl] at h
    exact idem_complex z₀ h
  have hz₁ : z₁ = 0 ∨ z₁ = 1 := by
    have h := congrArg (fun M : Mat => coeff 0 (M 1 1)) heA_idem
    rw [heA, diagMat_mul] at h
    change coeff 0 (C z₁ * C z₁) = coeff 0 (C z₁) at h
    rw [← map_mul, coeff_C, if_pos rfl, coeff_C, if_pos rfl] at h
    exact idem_complex z₁ h
  have heB : φ eB = diagMat (C (1 - z₀)) (C (1 - z₁)) := by
    have h : φ eB = 1 - φ eA := eq_sub_of_add_eq' heAB_sum
    rw [h, heA]
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagMat, map_sub]
  set pAB := mkGen cexDatum 2 (.psi idx0 ![0, 1])
  set pBA := mkGen cexDatum 2 (.psi idx0 ![1, 0])
  have hpAB_sand : φ pAB = φ eB * φ pAB * φ eA := by
    have hL : eB * pAB = pAB := by
      have h := mk_rel_eq (KLRRel.e_psi (D := cexDatum) idx0 ![0, 1])
      rw [swapSeq_idx0_01, map_mul] at h
      exact h
    have hR : pAB * eA = pAB := by
      simpa [pAB, eA, genSeq] using mkGen_mul_e (.psi idx0 ![0, 1]) ![0, 1]
    rw [← map_mul, ← map_mul, hL, hR]
  have hpBA_sand : φ pBA = φ eA * φ pBA * φ eB := by
    have hL : eA * pBA = pBA := by
      have h := mk_rel_eq (KLRRel.e_psi (D := cexDatum) idx0 ![1, 0])
      rw [swapSeq_idx0_10, map_mul] at h
      exact h
    have hR : pBA * eB = pBA := by
      simpa [pBA, eB, genSeq] using mkGen_mul_e (.psi idx0 ![1, 0]) ![1, 0]
    rw [← map_mul, ← map_mul, hL, hR]
  have hpAB_deg : φ pAB ∈ matHomog 4 := by
    have hd : genDeg cexDatum (.psi idx0 ![0, 1]) = 4 := by
      simp [genDeg, cexDatum, idx0, leftStrand, rightStrand]
    exact hd ▸ hφ_gen (.psi idx0 ![0, 1])
  have hpBA_deg : φ pBA ∈ matHomog 4 := by
    have hd : genDeg cexDatum (.psi idx0 ![1, 0]) = 4 := by
      simp [genDeg, cexDatum, idx0, leftStrand, rightStrand]
    exact hd ▸ hφ_gen (.psi idx0 ![1, 0])
  obtain ⟨⟨μAB₀, hμAB₀⟩, ⟨μAB₁, hμAB₁⟩⟩ := matHomog_four_offdiag hpAB_deg
  obtain ⟨⟨μBA₀, hμBA₀⟩, ⟨μBA₁, hμBA₁⟩⟩ := matHomog_four_offdiag hpBA_deg
  have hother_upper : ∀ g : KLRGen (Fin 2) 2,
      φ pAB 1 0 = 0 → φ pBA 1 0 = 0 → φ (mkGen cexDatum 2 g) ∈ upperSubring := by
    intro g h1 h2
    cases g with
    | e ν =>
        obtain ⟨_, _, hM⟩ := matHomog_zero_eq_diag (hφ_gen (.e ν))
        change (φ (mkGen cexDatum 2 (.e ν))) 1 0 = 0
        rw [hM]; rfl
    | y k ν =>
        have hd : genDeg cexDatum (.y k ν) = 2 := by simp [genDeg, cexDatum]
        obtain ⟨_, _, hM, _, _⟩ := matHomog_two_eq_diag_linear (hd ▸ hφ_gen (.y k ν))
        change (φ (mkGen cexDatum 2 (.y k ν))) 1 0 = 0
        rw [hM]; rfl
    | psi r ν =>
        rw [r0_eq r]
        rcases fin2_seq_cases ν with rfl | rfl | rfl | rfl
        · rw [hkill_mono_gen _ 0 rfl]; rfl
        · exact h1
        · exact h2
        · rw [hkill_mono_gen _ 1 rfl]; rfl
  have hother_lower : ∀ g : KLRGen (Fin 2) 2,
      φ pAB 0 1 = 0 → φ pBA 0 1 = 0 → φ (mkGen cexDatum 2 g) ∈ lowerSubring := by
    intro g h1 h2
    cases g with
    | e ν =>
        obtain ⟨_, _, hM⟩ := matHomog_zero_eq_diag (hφ_gen (.e ν))
        change (φ (mkGen cexDatum 2 (.e ν))) 0 1 = 0
        rw [hM]; rfl
    | y k ν =>
        have hd : genDeg cexDatum (.y k ν) = 2 := by simp [genDeg, cexDatum]
        obtain ⟨_, _, hM, _, _⟩ := matHomog_two_eq_diag_linear (hd ▸ hφ_gen (.y k ν))
        change (φ (mkGen cexDatum 2 (.y k ν))) 0 1 = 0
        rw [hM]; rfl
    | psi r ν =>
        rw [r0_eq r]
        rcases fin2_seq_cases ν with rfl | rfl | rfl | rfl
        · rw [hkill_mono_gen _ 0 rfl]; rfl
        · exact h1
        · exact h2
        · rw [hkill_mono_gen _ 1 rfl]; rfl
  -- Step 4: Apply `φ` to the quadratic KLR relation `ψ_0^2 e(0, 1) = Q_{0,1}(y_0, y_1) e(0, 1)`.
  set y0A := mkGen cexDatum 2 (.y 0 ![0, 1])
  set y1A := mkGen cexDatum 2 (.y 1 ![0, 1])
  have hquad : φ pBA * φ pAB =
      (φ y0A ^ 4 + φ (algebraMap ℂ (KLRAlgebra cexDatum 2) (6 * c₀)) * (φ y0A ^ 2 * φ y1A ^ 2) +
        φ y1A ^ 4) * φ eA := by
    have hrel := mk_rel_eq (KLRRel.psi_sq (D := cexDatum) idx0 ![0, 1])
    rw [swapSeq_idx0_01] at hrel
    have hls : leftStrand idx0 = 0 := rfl
    have hrs : rightStrand idx0 = 1 := rfl
    have hQ : cexDatum.Q (![0, 1] 0) (![0, 1] 1) = qPoly := rfl
    rw [hls, hrs, hQ] at hrel
    have hqeval : evalBivar qPoly (FreeAlgebra.ι ℂ (KLRGen.y 0 (![0, 1] : Fin 2 → Fin 2)))
        (FreeAlgebra.ι ℂ (KLRGen.y 1 (![0, 1] : Fin 2 → Fin 2))) =
        FreeAlgebra.ι ℂ (KLRGen.y 0 (![0, 1] : Fin 2 → Fin 2)) ^ 4 +
        algebraMap ℂ (FreeAlgebra ℂ (KLRGen (Fin 2) 2)) (6 * c₀) *
          (FreeAlgebra.ι ℂ (KLRGen.y 0 (![0, 1] : Fin 2 → Fin 2)) ^ 2 *
            FreeAlgebra.ι ℂ (KLRGen.y 1 (![0, 1] : Fin 2 → Fin 2)) ^ 2) +
        FreeAlgebra.ι ℂ (KLRGen.y 1 (![0, 1] : Fin 2 → Fin 2)) ^ 4 := by
      unfold evalBivar
      have hsub : qPoly.support ⊆ {mon 4 0, mon 2 2, mon 0 4} := by
        intro m hm
        rw [mem_support_iff, coeff_qPoly] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : mon 4 0 = m
        · exact Or.inl h1.symm
        · by_cases h2 : mon 2 2 = m
          · exact Or.inr (Or.inl h2.symm)
          · by_cases h3 : mon 0 4 = m
            · exact Or.inr (Or.inr h3.symm)
            · simp [h1, h2, h3] at hm
      rw [Finset.sum_subset hsub (fun m _ hm => by
        rw [notMem_support_iff.mp hm, map_zero, zero_mul])]
      have m_ne12 : mon 4 0 ≠ mon 2 2 := fun h => by have := (mon_inj h).1; omega
      have m_ne13 : mon 4 0 ≠ mon 0 4 := fun h => by have := (mon_inj h).1; omega
      have m_ne23 : mon 2 2 ≠ mon 0 4 := fun h => by have := (mon_inj h).1; omega
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, m_ne12, m_ne13,
        m_ne23, or_self, not_false_eq_true, Finset.sum_singleton, coeff_qPoly, ↓reduceIte,
        m_ne12.symm, m_ne13.symm, m_ne23.symm, mon_apply_zero, mon_apply_one, add_zero, zero_add,
        map_one, one_mul, pow_zero, mul_one]
      rw [← add_assoc]
    rw [hqeval] at hrel
    have hrel' : pBA * pAB =
        (y0A ^ 4 + algebraMap ℂ _ (6 * c₀) * (y0A ^ 2 * y1A ^ 2) + y1A ^ 4) * eA := by
      simpa [pBA, pAB, y0A, y1A, eA, mkGen, map_mul, map_add, map_pow, AlgHom.commutes] using hrel
    simpa [map_mul, map_add, map_pow] using congrArg φ hrel'
  have hy0_deg : φ y0A ∈ matHomog 2 := by
    have hd : genDeg cexDatum (.y 0 ![0, 1]) = 2 := by simp [genDeg, cexDatum]
    exact hd ▸ hφ_gen (.y 0 ![0, 1])
  have hy1_deg : φ y1A ∈ matHomog 2 := by
    have hd : genDeg cexDatum (.y 1 ![0, 1]) = 2 := by simp [genDeg, cexDatum]
    exact hd ▸ hφ_gen (.y 1 ![0, 1])
  obtain ⟨f₀, g₀, hy0, ⟨α₀, β₀, hf₀⟩, ⟨α₁, β₁, hg₀⟩⟩ := matHomog_two_eq_diag_linear hy0_deg
  obtain ⟨f₁, g₁, hy1, ⟨δ₀, ε₀, hf₁⟩, ⟨δ₁, ε₁, hg₁⟩⟩ := matHomog_two_eq_diag_linear hy1_deg
  have hc6 : starRingEnd ℂ (6 * c₀) = 6 * starRingEnd ℂ c₀ := by rw [map_mul, map_ofNat]
  -- Step 5: Case split on `(z₀, z₁) ∈ {(0, 0), (0, 1), (1, 0), (1, 1)}`.
  rcases hz₀ with rfl | rfl <;> rcases hz₁ with rfl | rfl
  · have hA0 : φ eA = 0 := by rw [heA, map_zero, diagMat_zero]
    have hAB : φ pAB = 0 := by rw [hpAB_sand, hA0, mul_zero]
    have hBA : φ pBA = 0 := by rw [hpBA_sand, hA0, zero_mul, zero_mul]
    exact hnot_upper (fun g => hother_upper g (by simp [hAB]) (by simp [hBA]))
  · have hpAB_form : φ pAB = e01Mat (C μAB₁ * qPoly) := by
      rw [hpAB_sand, heA, heB]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [diagMat, e01Mat, Matrix.mul_apply, Fin.sum_univ_two, hμAB₁]
    have hpBA_form : φ pBA = e10Mat (C μBA₀) := by
      rw [hpBA_sand, heA, heB]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [diagMat, e10Mat, Matrix.mul_apply, Fin.sum_univ_two, hμBA₀]
    have hμAB₁_ne : μAB₁ ≠ 0 := fun h0 => hnot_lower fun g =>
      hother_lower g (by simp [hpAB_form, e01Mat, h0]) (by simp [hpBA_form, e10Mat])
    have hμBA₀_ne : μBA₀ ≠ 0 := fun h0 => hnot_upper fun g =>
      hother_upper g (by simp [hpAB_form, e01Mat]) (by simp [hpBA_form, e10Mat, h0])
    have h11 := congrArg (fun M : Mat => M 1 1) hquad
    rw [hpBA_form, hpAB_form, hy0, hy1, heA, hφ_scalar, hc6] at h11
    simp only [diagMat_pow, diagMat_mul] at h11
    have hL : (e10Mat (C μBA₀) * e01Mat (C μAB₁ * qPoly)) 1 1 = C (μBA₀ * μAB₁) * qPoly := by
      simp [e10Mat, e01Mat, Matrix.mul_apply, Fin.sum_univ_two, map_mul, mul_assoc]
    have hR : ((diagMat (f₀ ^ 4) (g₀ ^ 4) +
        diagMat (C (6 * starRingEnd ℂ c₀) * (f₀ ^ 2 * f₁ ^ 2))
          (C (6 * starRingEnd ℂ c₀) * (g₀ ^ 2 * g₁ ^ 2)) +
        diagMat (f₁ ^ 4) (g₁ ^ 4)) * diagMat (C 0) (C 1)) 1 1 =
        g₀ ^ 4 + C (6 * starRingEnd ℂ c₀) * (g₀ ^ 2 * g₁ ^ 2) + g₁ ^ 4 := by
      simp [diagMat, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hL, hR, hg₀, hg₁] at h11
    exact no_quartic_conj_equiv (μBA₀ * μAB₁) α₁ β₁ δ₁ ε₁
      (mul_ne_zero hμBA₀_ne hμAB₁_ne) h11.symm
  · have hpAB_form : φ pAB = e10Mat (C μAB₀) := by
      rw [hpAB_sand, heA, heB]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [diagMat, e10Mat, Matrix.mul_apply, Fin.sum_univ_two, hμAB₀]
    have hpBA_form : φ pBA = e01Mat (C μBA₁ * qPoly) := by
      rw [hpBA_sand, heA, heB]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [diagMat, e01Mat, Matrix.mul_apply, Fin.sum_univ_two, hμBA₁]
    have hμAB₀_ne : μAB₀ ≠ 0 := fun h0 => hnot_upper fun g =>
      hother_upper g (by simp [hpAB_form, e10Mat, h0]) (by simp [hpBA_form, e01Mat])
    have hμBA₁_ne : μBA₁ ≠ 0 := fun h0 => hnot_lower fun g =>
      hother_lower g (by simp [hpAB_form, e10Mat]) (by simp [hpBA_form, e01Mat, h0])
    have h00 := congrArg (fun M : Mat => M 0 0) hquad
    rw [hpBA_form, hpAB_form, hy0, hy1, heA, hφ_scalar, hc6] at h00
    simp only [diagMat_pow, diagMat_mul] at h00
    have hL : (e01Mat (C μBA₁ * qPoly) * e10Mat (C μAB₀)) 0 0 = C (μBA₁ * μAB₀) * qPoly := by
      simp only [e10Mat, e01Mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add,
        map_mul]
      ring
    have hR : ((diagMat (f₀ ^ 4) (g₀ ^ 4) +
        diagMat (C (6 * starRingEnd ℂ c₀) * (f₀ ^ 2 * f₁ ^ 2))
          (C (6 * starRingEnd ℂ c₀) * (g₀ ^ 2 * g₁ ^ 2)) +
        diagMat (f₁ ^ 4) (g₁ ^ 4)) * diagMat (C 1) (C 0)) 0 0 =
        f₀ ^ 4 + C (6 * starRingEnd ℂ c₀) * (f₀ ^ 2 * f₁ ^ 2) + f₁ ^ 4 := by
      simp [diagMat, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hL, hR, hf₀, hf₁] at h00
    exact no_quartic_conj_equiv (μBA₁ * μAB₀) α₀ β₀ δ₀ ε₀
      (mul_ne_zero hμBA₁_ne hμAB₀_ne) h00.symm
  · have hB0 : φ eB = 0 := by rw [heB, sub_self, map_zero, diagMat_zero]
    have hAB : φ pAB = 0 := by rw [hpAB_sand, hB0, zero_mul, zero_mul]
    have hBA : φ pBA = 0 := by rw [hpBA_sand, hB0, mul_zero]
    exact hnot_upper (fun g => hother_upper g (by simp [hAB]) (by simp [hBA]))

end MO333396

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333396.main) := by
  intro hmain
  obtain ⟨σ, hconj, hhom⟩ := hmain (Fin 2) MO333396.cexDatum 2
  exact MO333396.no_homog_conjLinear_auto σ hconj hhom
