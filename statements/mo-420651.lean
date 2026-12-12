import Mathlib

/-!
# Is a subquotient of an unramified principal series unramified?

Source: https://mathoverflow.net/questions/420651
Credit: @nlhoahiep

Question, as the source states it: "Let $G$ be the unramified unitary group $U(3)$, built out of
an unramified extension $E/F$ over a local non-Archimedean field $F$. Let $H$ be the subgroup
$U(2)$ embedded 'in the corners', that is to say
$U(2) \ni \begin{pmatrix} a & b \\ c & d \end{pmatrix} \mapsto
\begin{pmatrix} a & 0 & b \\ 0 & 1 & 0 \\ c & 0 & d \end{pmatrix} \in U(3)$.
Let $(\pi, V)$ be a generic irreducible admissible representation of $G(F)$. Say we have an
$s \in \mathbb{C}$ such that $\dim \mathrm{Hom}_H(V, \mathrm{Ind}_{B_H}^H |\cdot|^s) = 1$,
where $B_H$ is a Borel of $H$. The representation $\mathrm{Ind}_{B_H}^H |\cdot|^s$ is an
unramified principal series of $H$. Letting $K$ be a maximal compact subgroup of $G$, we know
that $K_H := K \cap H$ is a maximal compact subgroup of $H$, and so
$\mathrm{Ind}_{B_H}^H |\cdot|^s$ has a $K_H$-fixed vector. Can we deduce that $\pi$ also has a
$K_H$-fixed vector?"

Conventions (standard readings in non-Archimedean representation theory):
* Non-Archimedean local fields `F` and `E` are modeled using Mathlib's
  `IsNonarchimedeanLocalField` (with `ValuativeRel` and `TopologicalSpace`), in the same
  universe `u`. The extension `E/F` is an unramified quadratic extension: `[Algebra F E]`,
  `[ValuativeExtension F E]`, `Module.finrank F E = 2`, and surjectivity of
  `ValuativeExtension.mapValueGroupWithZero F E` (ramification index `e = 1`, which forces
  residue degree `f = 2` and separability since the residue fields are finite). The nontrivial
  Galois involution `σ : E ≃ₐ[F] E` is characterized by `σ ≠ AlgEquiv.refl`.
* The quasi-split unramified unitary groups `G = U(3)` and `H = U(2)` are realized concretely
  as matrix subgroups of `GL (Fin 3) E` and `GL (Fin 2) E` preserving the anti-diagonal
  Hermitian forms `J_3` and `J_2` under `σ`-conjugate transpose, inheriting the subspace
  topology from `GL (Fin n) E`. The corner embedding `embH : H →* G` maps
  `[[a, b], [c, d]]` to `[[a, 0, b], [0, 1, 0], [c, 0, d]]`.
* Complex representations `π : Representation ℂ G V` act on a `ℂ`-vector space `V : Type v`
  (arbitrary universe `v`). Smoothness (`IsSmooth`) means every vector has an open stabilizer
  in `G`; admissibility (`IsAdmissible`) means smooth and `V^U` is finite-dimensional over `ℂ`
  for every compact open subgroup `U ≤ G`; irreducibility is `Representation.IsIrreducible π`.
* Genericity (`IsGeneric`) means existence of a nontrivial locally constant character
  `ψ : N_G →* ℂˣ` on the upper-unitriangular unipotent radical `N_G ≤ G` (since the relative
  root system of `U(3)` has a single simple root, every nontrivial character of `N_G` is
  non-degenerate) and a nonzero linear functional `Λ : V →ₗ[ℂ] ℂ` satisfying
  `Λ (π n v) = ψ n * Λ v`.
* Since all Borel subgroups of `H = U(2)` are conjugate in `H`, `B_H` is taken to be the
  upper-triangular subgroup `borelH ≤ H`. The unramified principal series
  `Ind_{B_H}^H |·|_E^s` is normalized smooth parabolic induction: locally constant functions
  `f : H → ℂ` satisfying `f (b * h) = |b 0 0|_E ^ (s + 1/2) * f h` for all `b ∈ B_H`, `h ∈ H`,
  where `|a|_E = q_E ^ (-v_E(a))` with `q_E = Nat.card 𝓀[E]` and the modulus character is
  `δ_{B_H}(b) = |b 0 0|_E`, with `H` acting by right translation. (Because `s` ranges over all
  of `ℂ`, normalized and unnormalized induction parametrize the same family of representations.)
* `Hom_H(V, Ind_{B_H}^H |·|^s)` is `Representation.IntertwiningMap` for the restricted
  representation `π.comp embH`, and `dim = 1` is `Module.rank ℂ (...) = 1`.
* `K` ranges over maximal compact subgroups of `G` (`IsMaximalCompact K`) such that
  `K_H = K.comap embH` is maximal compact in `H` (`IsMaximalCompact (K.comap embH)`), matching
  the source's setup. Having a `K_H`-fixed vector means existence of a nonzero `v : V` fixed by
  every `k ∈ K_H`.

`main` states the positive answer.
-/

namespace OMA.S_mo_420651

open Matrix
open scoped ValuativeRel

universe u v

/-- The anti-diagonal Hermitian form `J_n` with `1`s on the anti-diagonal and `0`s elsewhere. -/
def antiDiag (E : Type u) [Zero E] [One E] (n : ℕ) : Matrix (Fin n) (Fin n) E :=
  Matrix.of fun i j => if i.val + j.val + 1 = n then 1 else 0

/-- The `σ`-conjugate transpose `A ↦ σ(Aᵀ)` of a square matrix over `E`. -/
def sigmaConjTranspose {F E : Type u} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) {n : ℕ} (A : Matrix (Fin n) (Fin n) E) : Matrix (Fin n) (Fin n) E :=
  Aᵀ.map σ

/-- The quasi-split unitary group `U(n)` preserving the anti-diagonal Hermitian form `J_n`
with respect to the Galois involution `σ : E ≃ₐ[F] E`, as a subgroup of `GL (Fin n) E`. -/
def UnitaryGroup (F E : Type u) [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (n : ℕ) : Subgroup (GL (Fin n) E) where
  carrier := {g | sigmaConjTranspose σ g.val * antiDiag E n * g.val = antiDiag E n}
  one_mem' := by
    have hone : sigmaConjTranspose σ (1 : Matrix (Fin n) (Fin n) E) = 1 := by
      ext i j
      by_cases h : i = j <;> simp [sigmaConjTranspose, Matrix.one_apply, h]
    simp [hone]
  mul_mem' := by
    intro a b ha hb
    have hmul : ∀ A B : Matrix (Fin n) (Fin n) E,
        sigmaConjTranspose σ (A * B) = sigmaConjTranspose σ B * sigmaConjTranspose σ A := by
      intro A B
      ext i j
      simp only [sigmaConjTranspose, Matrix.map_apply, Matrix.transpose_apply, Matrix.mul_apply,
        map_sum, map_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    change sigmaConjTranspose σ (a.val * b.val) * antiDiag E n * (a.val * b.val) = antiDiag E n
    calc
      sigmaConjTranspose σ (a.val * b.val) * antiDiag E n * (a.val * b.val)
          = sigmaConjTranspose σ b.val *
              (sigmaConjTranspose σ a.val * antiDiag E n * a.val) * b.val := by
            rw [hmul]
            simp only [Matrix.mul_assoc]
      _ = sigmaConjTranspose σ b.val * antiDiag E n * b.val := by rw [ha]
      _ = antiDiag E n := hb
  inv_mem' := by
    intro a ha
    have hone : sigmaConjTranspose σ (1 : Matrix (Fin n) (Fin n) E) = 1 := by
      ext i j
      by_cases h : i = j <;> simp [sigmaConjTranspose, Matrix.one_apply, h]
    have hmul : ∀ A B : Matrix (Fin n) (Fin n) E,
        sigmaConjTranspose σ (A * B) = sigmaConjTranspose σ B * sigmaConjTranspose σ A := by
      intro A B
      ext i j
      simp only [sigmaConjTranspose, Matrix.map_apply, Matrix.transpose_apply, Matrix.mul_apply,
        map_sum, map_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    change sigmaConjTranspose σ a⁻¹.val * antiDiag E n * a⁻¹.val = antiDiag E n
    have h1 : sigmaConjTranspose σ a⁻¹.val * sigmaConjTranspose σ a.val = 1 := by
      rw [← hmul, show a.val * a⁻¹.val = 1 from a.val_inv, hone]
    calc
      sigmaConjTranspose σ a⁻¹.val * antiDiag E n * a⁻¹.val
          = sigmaConjTranspose σ a⁻¹.val *
              (sigmaConjTranspose σ a.val * antiDiag E n * a.val) * a⁻¹.val := by rw [ha]
      _ = (sigmaConjTranspose σ a⁻¹.val * sigmaConjTranspose σ a.val) *
            antiDiag E n * (a.val * a⁻¹.val) := by simp only [Matrix.mul_assoc]
      _ = antiDiag E n := by rw [h1, show a.val * a⁻¹.val = 1 from a.val_inv, one_mul, mul_one]

/-- The corner embedding of `2 × 2` matrices into `3 × 3` matrices:
`[[a, b], [c, d]] ↦ [[a, 0, b], [0, 1, 0], [c, 0, d]]`. -/
def cornerMatHom (E : Type u) [Semiring E] :
    Matrix (Fin 2) (Fin 2) E →* Matrix (Fin 3) (Fin 3) E where
  toFun A := !![A 0 0, 0, A 0 1; 0, 1, 0; A 1 0, 0, A 1 1]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]

/-- The corner embedding of `H = U(2)` into `G = U(3)`. -/
def embH (F E : Type u) [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E) :
    UnitaryGroup F E σ 2 →* UnitaryGroup F E σ 3 where
  toFun h := ⟨Units.map (cornerMatHom E) h.1, by
    have hh : sigmaConjTranspose σ h.1.val * antiDiag E 2 * h.1.val = antiDiag E 2 := h.2
    have h00 := congr_fun (congr_fun hh 0) 0
    have h01 := congr_fun (congr_fun hh 0) 1
    have h10 := congr_fun (congr_fun hh 1) 0
    have h11 := congr_fun (congr_fun hh 1) 1
    simp [sigmaConjTranspose, antiDiag, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
    change sigmaConjTranspose σ (cornerMatHom E h.1.val) * antiDiag E 3 *
        cornerMatHom E h.1.val = antiDiag E 3
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sigmaConjTranspose, antiDiag, cornerMatHom, Matrix.mul_apply,
        Fin.sum_univ_three, h00, h01, h10, h11]⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (Units.map (cornerMatHom E))
  map_mul' a b := by
    apply Subtype.ext
    exact map_mul (Units.map (cornerMatHom E)) a.1 b.1

/-- The upper-triangular Borel subgroup `B_H` of `H = U(2)`. -/
def borelH (F E : Type u) [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E) :
    Subgroup (UnitaryGroup F E σ 2) where
  carrier := {b | b.1.val 1 0 = 0}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change a.1.val 1 0 = 0 at ha
    change b.1.val 1 0 = 0 at hb
    change (a.1.val * b.1.val) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  inv_mem' := by
    intro a ha
    change a.1.val 1 0 = 0 at ha
    have hJ : antiDiag E 2 * antiDiag E 2 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [antiDiag, Matrix.mul_apply, Fin.sum_univ_two]
    have hinv : a⁻¹.1.val = antiDiag E 2 * sigmaConjTranspose σ a.1.val * antiDiag E 2 := by
      have h1 : (antiDiag E 2 * sigmaConjTranspose σ a.1.val * antiDiag E 2) * a.1.val = 1 := by
        calc
          antiDiag E 2 * sigmaConjTranspose σ a.1.val * antiDiag E 2 * a.1.val
              = antiDiag E 2 * (sigmaConjTranspose σ a.1.val * antiDiag E 2 * a.1.val) := by
                simp only [Matrix.mul_assoc]
          _ = antiDiag E 2 * antiDiag E 2 := by rw [a.2]
          _ = 1 := hJ
      calc
        a⁻¹.1.val = 1 * a⁻¹.1.val := (one_mul _).symm
        _ = (antiDiag E 2 * sigmaConjTranspose σ a.1.val * antiDiag E 2) * a.1.val * a⁻¹.1.val := by
              rw [h1]
        _ = (antiDiag E 2 * sigmaConjTranspose σ a.1.val * antiDiag E 2) *
              (a.1.val * a⁻¹.1.val) := by simp only [Matrix.mul_assoc]
        _ = antiDiag E 2 * sigmaConjTranspose σ a.1.val * antiDiag E 2 := by
              rw [show a.1.val * a⁻¹.1.val = 1 from a.1.val_inv, mul_one]
    change a⁻¹.1.val 1 0 = 0
    rw [hinv]
    simp [antiDiag, sigmaConjTranspose, Matrix.mul_apply, Fin.sum_univ_two, ha]

/-- The upper-unitriangular unipotent radical `N_G` of the upper-triangular Borel subgroup
of `G = U(3)`. -/
def unipotentG (F E : Type u) [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E) :
    Subgroup (UnitaryGroup F E σ 3) where
  carrier := {n | (∀ i : Fin 3, n.1.val i i = 1) ∧ (∀ i j : Fin 3, j < i → n.1.val i j = 0)}
  one_mem' := by
    refine ⟨fun i => by simp, fun i j hij => ?_⟩
    simp [ne_of_gt hij]
  mul_mem' := by
    intro a b ⟨ha1, ha0⟩ ⟨hb1, hb0⟩
    have ha10 : a.1.val 1 0 = 0 := ha0 1 0 (by decide)
    have ha20 : a.1.val 2 0 = 0 := ha0 2 0 (by decide)
    have ha21 : a.1.val 2 1 = 0 := ha0 2 1 (by decide)
    have hb10 : b.1.val 1 0 = 0 := hb0 1 0 (by decide)
    have hb20 : b.1.val 2 0 = 0 := hb0 2 0 (by decide)
    have hb21 : b.1.val 2 1 = 0 := hb0 2 1 (by decide)
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, ha1, hb1, ha10, ha20, ha21, hb10, hb20, hb21]
    · fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | simp [Matrix.mul_apply, Fin.sum_univ_three, ha10, ha20, ha21, hb10, hb20, hb21]
  inv_mem' := by
    intro a ⟨ha1, ha0⟩
    have ha10 : a.1.val 1 0 = 0 := ha0 1 0 (by decide)
    have ha20 : a.1.val 2 0 = 0 := ha0 2 0 (by decide)
    have ha21 : a.1.val 2 1 = 0 := ha0 2 1 (by decide)
    have hJ : antiDiag E 3 * antiDiag E 3 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [antiDiag, Matrix.mul_apply, Fin.sum_univ_three]
    have hinv : a⁻¹.1.val = antiDiag E 3 * sigmaConjTranspose σ a.1.val * antiDiag E 3 := by
      have h1 : (antiDiag E 3 * sigmaConjTranspose σ a.1.val * antiDiag E 3) * a.1.val = 1 := by
        calc
          antiDiag E 3 * sigmaConjTranspose σ a.1.val * antiDiag E 3 * a.1.val
              = antiDiag E 3 * (sigmaConjTranspose σ a.1.val * antiDiag E 3 * a.1.val) := by
                simp only [Matrix.mul_assoc]
          _ = antiDiag E 3 * antiDiag E 3 := by rw [a.2]
          _ = 1 := hJ
      calc
        a⁻¹.1.val = 1 * a⁻¹.1.val := (one_mul _).symm
        _ = (antiDiag E 3 * sigmaConjTranspose σ a.1.val * antiDiag E 3) * a.1.val * a⁻¹.1.val := by
              rw [h1]
        _ = (antiDiag E 3 * sigmaConjTranspose σ a.1.val * antiDiag E 3) *
              (a.1.val * a⁻¹.1.val) := by simp only [Matrix.mul_assoc]
        _ = antiDiag E 3 * sigmaConjTranspose σ a.1.val * antiDiag E 3 := by
              rw [show a.1.val * a⁻¹.1.val = 1 from a.1.val_inv, mul_one]
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · change a⁻¹.1.val i i = 1
      rw [hinv]
      fin_cases i <;>
        simp [antiDiag, sigmaConjTranspose, Matrix.mul_apply, Fin.sum_univ_three, ha1]
    · change a⁻¹.1.val i j = 0
      rw [hinv]
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | simp [antiDiag, sigmaConjTranspose, Matrix.mul_apply, Fin.sum_univ_three, ha10, ha20, ha21]

/-- The subspace of `U`-fixed vectors of a representation `π`. -/
def fixedSubmodule {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (U : Subgroup G) : Submodule ℂ V where
  carrier := {v | ∀ u ∈ U, π u v = v}
  zero_mem' u _ := map_zero (π u)
  add_mem' {x y} hx hy u hu := by simp [map_add, hx u hu, hy u hu]
  smul_mem' c {x} hx u hu := by simp [map_smul, hx u hu]

/-- A representation of a topological group is smooth if every vector has an open stabilizer. -/
def IsSmooth {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) : Prop :=
  ∀ v : V, IsOpen {g : G | π g v = v}

/-- A representation of a topological group is admissible if it is smooth and the fixed
subspace of every compact open subgroup is finite-dimensional over `ℂ`. -/
def IsAdmissible {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) : Prop :=
  IsSmooth π ∧ ∀ U : Subgroup G, IsOpen (U : Set G) → IsCompact (U : Set G) →
    Module.Finite ℂ (fixedSubmodule π U)

/-- A representation of `G = U(3)` is generic if it admits a nonzero Whittaker functional
for some nontrivial locally constant character of the unipotent radical `N_G`. -/
def IsGeneric {F E : Type u} [Field F] [Field E] [Algebra F E] [TopologicalSpace E]
    (σ : E ≃ₐ[F] E) {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (UnitaryGroup F E σ 3) V) : Prop :=
  ∃ (ψ : unipotentG F E σ →* ℂˣ), IsLocallyConstant ⇑ψ ∧ ψ ≠ 1 ∧
    ∃ Λ : V →ₗ[ℂ] ℂ, Λ ≠ 0 ∧ ∀ (n : unipotentG F E σ) (v : V),
      Λ (π n.1 v) = (ψ n : ℂ) * Λ v

/-- A subgroup of a topological group is maximal compact if it is compact and not properly
contained in any larger compact subgroup. -/
def IsMaximalCompact {G : Type u} [Group G] [TopologicalSpace G] (K : Subgroup G) : Prop :=
  Maximal (fun L : Subgroup G => IsCompact (L : Set G)) K

/-- For a non-Archimedean local field `E`, the negative of the normalized discrete valuation
on `Eˣ` (so a uniformizer maps to `-1`), extended by `0` at `0`. -/
noncomputable def valExp (E : Type u) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (x : E) : ℤ :=
  WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt E (ValuativeRel.valuation E x))

/-- The unramified character `b ↦ |b_{0,0}|_E^{s + 1/2}` on `B_H`, encoding `δ_{B_H}^{1/2} |·|_E^s`
for normalized parabolic induction from `B_H` to `H = U(2)`. -/
noncomputable def borelChar (F E : Type u) [Field F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (s : ℂ) (b : borelH F E σ) : ℂ :=
  (Nat.card 𝓀[E] : ℂ) ^ ((s + 1 / 2) * (valExp E (b.1.1.val 0 0) : ℂ))

/-- The underlying complex vector space of the normalized unramified principal series
representation `Ind_{B_H}^H |·|_E^s` of `H = U(2)`. -/
noncomputable def principalSeries (F E : Type u) [Field F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (s : ℂ) : Submodule ℂ (UnitaryGroup F E σ 2 → ℂ) where
  carrier := {f | IsLocallyConstant f ∧
    ∀ (b : borelH F E σ) (h : UnitaryGroup F E σ 2),
      f (b.1 * h) = borelChar F E σ s b * f h}
  zero_mem' := ⟨IsLocallyConstant.const 0, fun _ _ => by simp⟩
  add_mem' := by
    intro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    refine ⟨hf1.comp₂ hg1 (· + ·), fun b h => ?_⟩
    change f (b.1 * h) + g (b.1 * h) = borelChar F E σ s b * (f h + g h)
    rw [hf2 b h, hg2 b h, mul_add]
  smul_mem' := by
    intro c f ⟨hf1, hf2⟩
    refine ⟨hf1.comp (c • ·), fun b h => ?_⟩
    change c * f (b.1 * h) = borelChar F E σ s b * (c * f h)
    rw [hf2 b h]
    ring

/-- The right-translation action of `H = U(2)` on the normalized unramified principal series
`Ind_{B_H}^H |·|_E^s`. -/
noncomputable def principalSeriesRep (F E : Type u) [Field F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (s : ℂ) :
    Representation ℂ (UnitaryGroup F E σ 2) (principalSeries F E σ s) where
  toFun g :=
    { toFun := fun f => ⟨fun h => f.1 (h * g),
        ⟨fun t => (f.2.1 t).preimage (by fun_prop),
         fun b h => by
           dsimp only
           rw [mul_assoc, f.2.2 b (h * g)]⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f h
    change f.1 (h * 1) = f.1 h
    rw [mul_one]
  map_mul' g₁ g₂ := by
    ext f h
    change f.1 (h * (g₁ * g₂)) = f.1 (h * g₁ * g₂)
    rw [mul_assoc]

theorem main :
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      (E : Type u) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
      [Algebra F E] [ValuativeExtension F E],
      Module.finrank F E = 2 →
      Function.Surjective (ValuativeExtension.mapValueGroupWithZero F E) →
      ∀ (σ : E ≃ₐ[F] E), σ ≠ AlgEquiv.refl →
      ∀ (V : Type v) [AddCommGroup V] [Module ℂ V]
        (π : Representation ℂ (UnitaryGroup F E σ 3) V),
        IsGeneric σ π →
        Representation.IsIrreducible π →
        IsAdmissible π →
        ∀ (s : ℂ),
          Module.rank ℂ (Representation.IntertwiningMap
            (π.comp (embH F E σ)) (principalSeriesRep F E σ s)) = 1 →
          ∀ (K : Subgroup (UnitaryGroup F E σ 3)),
            IsMaximalCompact K →
            IsMaximalCompact (K.comap (embH F E σ)) →
            ∃ v : V, v ≠ 0 ∧ ∀ k ∈ K.comap (embH F E σ), π (embH F E σ k) v = v := by
  sorry

end OMA.S_mo_420651
