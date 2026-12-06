import OMAStatements.S_mo_50236
import Mathlib.RingTheory.RegularLocalRing.Polynomial

namespace OMA.S_mo_50236

universe u

/-- Naturality of `castPart` for a family of `S`-linear maps `g : ∀ n, P n →ₗ[S] Q n`. -/
theorem apply_castPart {S : Type u} [CommRing S] {P Q : ℤ → Type u}
    [∀ n, AddCommGroup (P n)] [∀ n, Module S (P n)]
    [∀ n, AddCommGroup (Q n)] [∀ n, Module S (Q n)]
    (g : ∀ n : ℤ, P n →ₗ[S] Q n) {m n : ℤ} (h : m = n) (x : P m) :
    g n (castPart h x) = castPart h (g m x) :=
  Eq.rec (motive := fun k hk => g k (castPart hk x) = castPart hk (g m x)) rfl h

/-- Compatibility of `φ : DGHom M N` with `prevDiff n`. -/
theorem DGHom.comm_prevDiff {S : Type u} [CommRing S] {A : DGAlgebra S} {M N : DGModule A}
    (φ : DGHom M N) (n : ℤ) (w : M.part (n - 1)) :
    φ.f n (M.prevDiff n w) = N.prevDiff n (φ.f (n - 1) w) :=
  Eq.rec (motive := fun k hk =>
      φ.f k (castLinear S M.part hk (M.d (n - 1) w)) =
        castLinear S N.part hk (N.d (n - 1) (φ.f (n - 1) w)))
    (φ.comm_d (n - 1) w) (sub_add_cancel n 1)

/-- Un-signed (ordinary) commutativity `b · a = a · b` across all homogeneous components. -/
def DGAlgebra.IsStrictlyCommutative {S : Type u} [CommRing S] (A : DGAlgebra S) : Prop :=
  ∀ {i j : ℤ} (a : A.part i) (b : A.part j),
    A.mul b a = castPart (add_comm i j) (A.mul a b)

/-- A dg-`S`-algebra `A` is degreewise finitely generated `S`-free. -/
def DGAlgebra.IsDegreewiseFiniteFree {S : Type u} [CommRing S] (A : DGAlgebra S) : Prop :=
  ∀ n : ℤ, Module.Free S (A.part n) ∧ Module.Finite S (A.part n)

/-- Connectivity in degree zero: the unit map `s ↦ s • 1` is surjective `S → A^0`. -/
def DGAlgebra.HasScalarDegreeZero {S : Type u} [CommRing S] (A : DGAlgebra S) : Prop :=
  ∀ a : A.part 0, ∃ s : S, s • A.one = a

/-- Cohomology class `[z] ∈ H^n(M)` of a cocycle `z ∈ Z^n(M)`. -/
def DGModule.cohMk {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) {n : ℤ}
    (z : M.cocycles n) : M.cohomology n :=
  Submodule.Quotient.mk z

/-- A dg-`A`-module `M` is bounded below if `M^n = 0` for all `n < lo` for some `lo : ℤ`. -/
def DGModule.IsBoundedBelow {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) : Prop :=
  ∃ lo : ℤ, ∀ n : ℤ, n < lo → Subsingleton (M.part n)

/-- A dg-`A`-module `M` is degreewise `S`-free if `M^n` is a free `S`-module for every `n : ℤ`. -/
def DGModule.IsDegreewiseFree {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) :
    Prop :=
  ∀ n : ℤ, Module.Free S (M.part n)

/-- A dg-`A`-module `M` is degreewise finitely generated `S`-free. -/
def DGModule.IsDegreewiseFiniteFree {S : Type u} [CommRing S] {A : DGAlgebra S}
    (M : DGModule A) : Prop :=
  ∀ n : ℤ, Module.Free S (M.part n) ∧ Module.Finite S (M.part n)

/-- A dg-`A`-module `M` is degreewise `S`-projective. -/
def DGModule.IsDegreewiseProjective {S : Type u} [CommRing S] {A : DGAlgebra S}
    (M : DGModule A) : Prop :=
  ∀ n : ℤ, Module.Projective S (M.part n)

/-- A dg-`A`-module `M` has free `S`-rank at most `r` in every degree `n : ℤ`. -/
def DGModule.HasDegreewiseRankLE {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A)
    (r : ℕ) : Prop :=
  ∀ n : ℤ, ∃ (k : ℕ), k ≤ r ∧ Nonempty (M.part n ≃ₗ[S] (Fin k → S))

/-- Identity morphism of a dg-`A`-module `M`. -/
def DGHom.id {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) : DGHom M M where
  f _ := LinearMap.id
  comm_d _ _ := rfl
  comm_act _ _ := rfl

/-- Composition `ψ.comp φ : L → N` of dg-`A`-module morphisms `φ : L → M` and `ψ : M → N`. -/
def DGHom.comp {S : Type u} [CommRing S] {A : DGAlgebra S} {L M N : DGModule A}
    (ψ : DGHom M N) (φ : DGHom L M) : DGHom L N where
  f n := (ψ.f n).comp (φ.f n)
  comm_d n m := (congrArg (ψ.f (n + 1)) (φ.comm_d n m)).trans (ψ.comm_d n (φ.f n m))
  comm_act a m := (congrArg (ψ.f _) (φ.comm_act a m)).trans (ψ.comm_act a (φ.f _ m))

/-- A degree-`(-1)` dg-`A`-homotopy `h` from `φ` to `ψ` (`φ, ψ : DGHom M N`): `S`-linear maps
`h^n : M^n →ₗ[S] N^{n-1}` satisfying `h(a · m) = (-1)^{|a|} a · h(m)` and
`φ^n(m) - ψ^n(m) = d_N^{n-1}(h^n m) + h^{n+1}(d_M^n m)`. -/
structure DGHomotopy {S : Type u} [CommRing S] {A : DGAlgebra S} {M N : DGModule A}
    (φ ψ : DGHom M N) : Type u where
  /-- Degree-`n` component `h^n : M^n →ₗ[S] N^{n-1}`. -/
  h : ∀ n : ℤ, M.part n →ₗ[S] N.part (n - 1)
  /-- Graded `A`-linearity of degree `-1`: `h(a · m) = (-1)^{|a|} a · h(m)`. -/
  h_act : ∀ {i j : ℤ} (a : A.part i) (m : M.part j),
    h (i + j) (M.act a m) =
      koszulSign i • castPart (add_sub_assoc i j 1).symm (N.act a (h j m))
  /-- Cochain homotopy identity `φ^n(m) - ψ^n(m) = d_N(h^n m) + h^{n+1}(d_M m)`. -/
  htpy : ∀ (n : ℤ) (m : M.part n),
    φ.f n m - ψ.f n m =
      N.prevDiff n (h n m) + castPart (add_sub_cancel_right n 1) (h (n + 1) (M.d n m))

/-- Two dg-`A`-module morphisms `φ, ψ : M → N` are homotopic in `K(A)`. -/
def DGHomotopic {S : Type u} [CommRing S] {A : DGAlgebra S} {M N : DGModule A}
    (φ ψ : DGHom M N) : Prop :=
  Nonempty (DGHomotopy φ ψ)

/-- A Verdier left roof `M →[φ] Z ←[σ] N` representing a morphism `M → N` in `D(A) = K(A)[Qis⁻¹]`,
where `σ : N → Z` is a quasi-isomorphism. -/
structure VerdierRoof {S : Type u} [CommRing S] {A : DGAlgebra S} (M N : DGModule A) :
    Type (u + 1) where
  /-- Apex dg-`A`-module `Z`. -/
  apex : DGModule A
  /-- Forward leg `φ : M → Z`. -/
  fw : DGHom M apex
  /-- Backward quasi-isomorphism leg `σ : N → Z`. -/
  bw : DGHom N apex
  /-- The backward leg `σ` is a quasi-isomorphism. -/
  bw_qis : bw.IsQuasiIso

/-- Equality of Verdier left roofs `r₁, r₂ : M ⟶ N` in `D(A) = K(A)[Qis⁻¹]`: existence of a
dominating dg-`A`-module `W` and morphisms `u₁ : r₁.apex → W`, `u₂ : r₂.apex → W` such that
`u₁ ∘ r₁.bw` is a quasi-isomorphism and both `u₁ ∘ r₁.fw ~ u₂ ∘ r₂.fw` and
`u₁ ∘ r₁.bw ~ u₂ ∘ r₂.bw` in `K(A)`. -/
def VerdierRoofEq {S : Type u} [CommRing S] {A : DGAlgebra S} {M N : DGModule A}
    (r₁ r₂ : VerdierRoof M N) : Prop :=
  ∃ (W : DGModule A) (u₁ : DGHom r₁.apex W) (u₂ : DGHom r₂.apex W),
    (u₁.comp r₁.bw).IsQuasiIso ∧
    DGHomotopic (u₁.comp r₁.fw) (u₂.comp r₂.fw) ∧
    DGHomotopic (u₁.comp r₁.bw) (u₂.comp r₂.bw)

/-- The identity morphism `DGHom.id M` is a quasi-isomorphism. -/
theorem DGHom.id_isQuasiIso {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) :
    (DGHom.id M).IsQuasiIso := fun _ =>
  ⟨fun c₁ c₂ h =>
    Submodule.Quotient.induction_on _ c₁ (fun _ =>
      Submodule.Quotient.induction_on _ c₂ (fun _ h' => h')) h,
   fun c => ⟨c, Submodule.Quotient.induction_on _ c fun _ => rfl⟩⟩

/-- Identity Verdier left roof `M →[id] M ←[id] M` in `D(A) = K(A)[Qis⁻¹]`. -/
def VerdierRoof.id {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) :
    VerdierRoof M M where
  apex := M
  fw := DGHom.id M
  bw := DGHom.id M
  bw_qis := DGHom.id_isQuasiIso M

/-- Composition relation `VerdierComp r₁ r₂ r₃` (`r₃ = r₂ ∘ r₁` in `D(A) = K(A)[Qis⁻¹]`) for
`r₁ : L ⟶ M`, `r₂ : M ⟶ N`, `r₃ : L ⟶ N`, mediated by a homotopy-commutative Ore square
`r₁.apex →[v₁] W ←[v₂] r₂.apex` with `v₁` a quasi-isomorphism and `v₁ ∘ r₁.bw ~ v₂ ∘ r₂.fw`. -/
def VerdierComp {S : Type u} [CommRing S] {A : DGAlgebra S} {L M N : DGModule A}
    (r₁ : VerdierRoof L M) (r₂ : VerdierRoof M N) (r₃ : VerdierRoof L N) : Prop :=
  ∃ (v₁ : DGHom r₁.apex r₃.apex) (v₂ : DGHom r₂.apex r₃.apex),
    v₁.IsQuasiIso ∧
    DGHomotopic (v₁.comp r₁.bw) (v₂.comp r₂.fw) ∧
    r₃.fw = v₁.comp r₁.fw ∧
    r₃.bw = v₂.comp r₂.bw

/-- Isomorphism `M ≅ N` in the Verdier roof localization `D(A) = K(A)[Qis⁻¹]`: existence of
left roofs `r : M ⟶ N` and `s : N ⟶ M` with composites `s ∘ r` and `r ∘ s` equal in `D(A)` to
`id_M` and `id_N` respectively. -/
def VerdierIso {S : Type u} [CommRing S] {A : DGAlgebra S} (M N : DGModule A) : Prop :=
  ∃ (r : VerdierRoof M N) (s : VerdierRoof N M) (c₁ : VerdierRoof M M) (c₂ : VerdierRoof N N),
    VerdierComp r s c₁ ∧ VerdierRoofEq c₁ (VerdierRoof.id M) ∧
    VerdierComp s r c₂ ∧ VerdierRoofEq c₂ (VerdierRoof.id N)

section BasicLemmas

private theorem castLinear_apply {S : Type u} [CommRing S] {P : ℤ → Type u}
    [∀ n, AddCommGroup (P n)] [∀ n, Module S (P n)] {m n : ℤ} (h : m = n) (x : P m) :
    castLinear S P h x = castPart h x := by
  cases h
  rfl

private theorem castPart_rfl {P : ℤ → Type u} {n : ℤ} (x : P n) :
    castPart (rfl : n = n) x = x :=
  rfl

private theorem castPart_trans {P : ℤ → Type u} {k m n : ℤ} (h₁ : k = m) (h₂ : m = n)
    (x : P k) : castPart h₂ (castPart h₁ x) = castPart (h₁.trans h₂) x := by
  cases h₁
  cases h₂
  rfl

private theorem castPart_zero {P : ℤ → Type u} [∀ n, AddCommGroup (P n)] {m n : ℤ} (h : m = n) :
    castPart h (0 : P m) = 0 := by
  cases h
  rfl

private theorem castPart_add {P : ℤ → Type u} [∀ n, AddCommGroup (P n)] {m n : ℤ} (h : m = n)
    (x y : P m) : castPart h (x + y) = castPart h x + castPart h y := by
  cases h
  rfl

private theorem castPart_neg {P : ℤ → Type u} [∀ n, AddCommGroup (P n)] {m n : ℤ} (h : m = n)
    (x : P m) : castPart h (-x) = -castPart h x := by
  cases h
  rfl

private theorem castPart_sub {P : ℤ → Type u} [∀ n, AddCommGroup (P n)] {m n : ℤ} (h : m = n)
    (x y : P m) : castPart h (x - y) = castPart h x - castPart h y := by
  cases h
  rfl

private theorem castPart_smul {R : Type*} {P : ℤ → Type u} [Semiring R]
    [∀ n, AddCommGroup (P n)] [∀ n, Module R (P n)] {m n : ℤ} (h : m = n) (r : R) (x : P m) :
    castPart h (r • x) = r • castPart h x := by
  cases h
  rfl

private theorem castPart_zsmul {P : ℤ → Type u} [∀ n, AddCommGroup (P n)] {m n : ℤ} (h : m = n)
    (c : ℤ) (x : P m) : castPart h (c • x) = c • castPart h x := by
  cases h
  rfl

private theorem castPart_eq_iff {P : ℤ → Type u} {m n : ℤ} (h : m = n) (x : P m) (y : P n) :
    castPart h x = y ↔ x = castPart h.symm y := by
  cases h
  exact Iff.rfl

private theorem castPart_inj {P : ℤ → Type u} {m n : ℤ} (h : m = n) {x y : P m}
    (hxy : castPart h x = castPart h y) : x = y := by
  cases h
  exact hxy

private theorem d_castPart {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A)
    {m n : ℤ} (h : m = n) (x : M.part m) :
    M.d n (castPart h x) = castPart (congrArg (· + 1) h) (M.d m x) := by
  cases h
  rfl

private theorem act_castPart_left {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A)
    {i₁ i₂ j : ℤ} (h : i₁ = i₂) (a : A.part i₁) (x : M.part j) :
    M.act (castPart h a) x = castPart (congrArg (· + j) h) (M.act a x) := by
  cases h
  rfl

private theorem act_castPart_right {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A)
    {i j₁ j₂ : ℤ} (h : j₁ = j₂) (a : A.part i) (x : M.part j₁) :
    M.act a (castPart h x) = castPart (congrArg (i + ·) h) (M.act a x) := by
  cases h
  rfl

private theorem koszulSign_zero : koszulSign 0 = 1 :=
  rfl

private theorem koszulSign_one : koszulSign 1 = -1 :=
  rfl

private theorem koszulSign_neg_one : koszulSign (-1) = -1 :=
  rfl

private theorem koszulSign_sq (i : ℤ) : koszulSign i * koszulSign i = 1 := by
  unfold koszulSign
  rw [← pow_add, ← two_mul, pow_mul]
  change ((1 : ℤ) ^ i.natAbs) = 1
  exact one_pow _

private theorem koszulSign_add (i j : ℤ) : koszulSign (i + j) = koszulSign i * koszulSign j := by
  have hpar : ∀ k : ℤ, koszulSign k = if Even k then 1 else -1 := fun k => by
    unfold koszulSign
    by_cases hk : Even k
    · rw [if_pos hk]
      exact Even.neg_one_pow (Int.natAbs_even.mpr hk)
    · rw [if_neg hk]
      exact Odd.neg_one_pow (Nat.not_even_iff_odd.mp fun he => hk (Int.natAbs_even.mp he))
  rw [hpar (i + j), hpar i, hpar j]
  by_cases hi : Even i <;> by_cases hj : Even j
  · have hij : Even (i + j) := Int.even_add.mpr (iff_of_true hi hj)
    simp only [hi, hj, hij, if_true, mul_one]
  · have hij : ¬ Even (i + j) := fun h => hj ((Int.even_add.mp h).mp hi)
    simp only [hi, hj, hij, if_true, if_false, one_mul]
  · have hij : ¬ Even (i + j) := fun h => hi ((Int.even_add.mp h).mpr hj)
    simp only [hi, hj, hij, if_false, if_true, mul_one]
  · have hij : Even (i + j) := Int.even_add.mpr (iff_of_false hi hj)
    simp only [hi, hj, hij, if_false, if_true]
    rfl

private theorem koszulSign_neg (i : ℤ) : koszulSign (-i) = koszulSign i := by
  unfold koszulSign
  rw [Int.natAbs_neg]

private theorem koszulSign_of_even {i : ℤ} (hi : Even i) : koszulSign i = 1 := by
  unfold koszulSign
  exact Even.neg_one_pow (Int.natAbs_even.mpr hi)

private theorem koszulSign_of_odd {i : ℤ} (hi : Odd i) : koszulSign i = -1 := by
  unfold koszulSign
  exact Odd.neg_one_pow (Int.natAbs_odd.mpr hi)

private theorem prevDiff_eq {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) (n : ℤ)
    (w : M.part (n - 1)) :
    M.prevDiff n w = castPart (sub_add_cancel n 1) (M.d (n - 1) w) := by
  dsimp only [DGModule.prevDiff, LinearMap.comp_apply]
  exact castLinear_apply (sub_add_cancel n 1) _

private theorem d_prevDiff {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) (n : ℤ)
    (w : M.part (n - 1)) : M.d n (M.prevDiff n w) = 0 := by
  rw [prevDiff_eq, d_castPart, M.d_sq, castPart_zero]

private theorem d_mem_coboundaries {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A)
    (n : ℤ) (m : M.part n) : M.d n m ∈ M.coboundaries (n + 1) := by
  refine ⟨castPart (add_sub_cancel_right n 1).symm m, ?_⟩
  rw [prevDiff_eq, d_castPart, castPart_trans, castPart_rfl]

private theorem coboundaries_le_cocycles {S : Type u} [CommRing S] {A : DGAlgebra S}
    (M : DGModule A) (n : ℤ) : M.coboundaries n ≤ M.cocycles n := by
  rintro _ ⟨w, rfl⟩
  exact d_prevDiff M n w

private theorem cohMk_eq_zero_iff {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A)
    {n : ℤ} (z : M.cocycles n) : M.cohMk z = 0 ↔ z.1 ∈ M.coboundaries n :=
  Submodule.Quotient.mk_eq_zero _

private theorem cohMk_eq_iff {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A)
    {n : ℤ} (z₁ z₂ : M.cocycles n) : M.cohMk z₁ = M.cohMk z₂ ↔ z₁.1 - z₂.1 ∈ M.coboundaries n := by
  rw [← sub_eq_zero]
  change M.cohMk (z₁ - z₂) = 0 ↔ _
  exact cohMk_eq_zero_iff M (z₁ - z₂)

private theorem cohomology_subsingleton_iff {S : Type u} [CommRing S] {A : DGAlgebra S}
    (M : DGModule A) (n : ℤ) :
    Subsingleton (M.cohomology n) ↔ ∀ z : M.part n, M.d n z = 0 → z ∈ M.coboundaries n := by
  constructor
  · intro h z hz
    exact (cohMk_eq_zero_iff M ⟨z, hz⟩).mp (Subsingleton.elim _ _)
  · intro h
    refine ⟨fun c₁ c₂ => ?_⟩
    refine Submodule.Quotient.induction_on _ c₁ fun z₁ => ?_
    refine Submodule.Quotient.induction_on _ c₂ fun z₂ => ?_
    exact (cohMk_eq_iff M z₁ z₂).mpr (h (z₁.1 - z₂.1) (z₁ - z₂).2)

private theorem mem_coboundaries_succ_iff {S : Type u} [CommRing S] {A : DGAlgebra S}
    (M : DGModule A) {n : ℤ} (x : M.part (n + 1)) :
    x ∈ M.coboundaries (n + 1) ↔ ∃ w : M.part n, M.d n w = x := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨castPart (add_sub_cancel_right n 1) w, ?_⟩
    rw [d_castPart, prevDiff_eq]
  · rintro ⟨w, rfl⟩
    exact d_mem_coboundaries M n w

private theorem mem_coboundaries_iff_d {S : Type u} [CommRing S] {A : DGAlgebra S}
    (M : DGModule A) {m n : ℤ} (h : m + 1 = n) (x : M.part n) :
    x ∈ M.coboundaries n ↔ ∃ w : M.part m, castPart h (M.d m w) = x := by
  subst h
  exact mem_coboundaries_succ_iff M x

private theorem cohomologyMap_id {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A)
    (n : ℤ) : (DGHom.id M).cohomologyMap n = LinearMap.id := by
  ext ⟨z, hz⟩
  rfl

private theorem cohomologyMap_comp {S : Type u} [CommRing S] {A : DGAlgebra S}
    {L M N : DGModule A} (ψ : DGHom M N) (φ : DGHom L M) (n : ℤ) :
    (ψ.comp φ).cohomologyMap n = (ψ.cohomologyMap n).comp (φ.cohomologyMap n) := by
  ext ⟨z, hz⟩
  rfl

private theorem isQuasiIso_id {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) :
    (DGHom.id M).IsQuasiIso := fun n => by
  rw [cohomologyMap_id]
  exact Function.bijective_id

private theorem isQuasiIso_comp {S : Type u} [CommRing S] {A : DGAlgebra S}
    {L M N : DGModule A} {ψ : DGHom M N} {φ : DGHom L M}
    (hψ : ψ.IsQuasiIso) (hφ : φ.IsQuasiIso) : (ψ.comp φ).IsQuasiIso := fun n => by
  rw [cohomologyMap_comp]
  exact (hψ n).comp (hφ n)

private theorem isQuasiIso_of_comp_left {S : Type u} [CommRing S] {A : DGAlgebra S}
    {L M N : DGModule A} {ψ : DGHom M N} {φ : DGHom L M}
    (hcomp : (ψ.comp φ).IsQuasiIso) (hψ : ψ.IsQuasiIso) : φ.IsQuasiIso := fun n => by
  have hc : Function.Bijective ((ψ.cohomologyMap n) ∘ (φ.cohomologyMap n)) := by
    rw [← LinearMap.coe_comp, ← cohomologyMap_comp]
    exact hcomp n
  exact ⟨Function.Injective.of_comp hc.1, fun y =>
    let ⟨x, hx⟩ := hc.2 (ψ.cohomologyMap n y)
    ⟨x, (hψ n).1 hx⟩⟩

private theorem isQuasiIso_of_comp_right {S : Type u} [CommRing S] {A : DGAlgebra S}
    {L M N : DGModule A} {ψ : DGHom M N} {φ : DGHom L M}
    (hcomp : (ψ.comp φ).IsQuasiIso) (hφ : φ.IsQuasiIso) : ψ.IsQuasiIso := fun n => by
  have hc : Function.Bijective ((ψ.cohomologyMap n) ∘ (φ.cohomologyMap n)) := by
    rw [← LinearMap.coe_comp, ← cohomologyMap_comp]
    exact hcomp n
  refine ⟨fun y₁ y₂ hy => ?_, Function.Surjective.of_comp hc.2⟩
  obtain ⟨x₁, rfl⟩ := (hφ n).2 y₁
  obtain ⟨x₂, rfl⟩ := (hφ n).2 y₂
  exact congrArg (φ.cohomologyMap n) (hc.1 hy)

end BasicLemmas

/-- Homotopic morphisms of dg-`A`-modules induce identical maps on every cohomology group. -/
theorem DGHomotopic.cohomologyMap_eq {S : Type u} [CommRing S] {A : DGAlgebra S}
    {M N : DGModule A} {φ ψ : DGHom M N} (H : DGHomotopic φ ψ) (n : ℤ) :
    φ.cohomologyMap n = ψ.cohomologyMap n := by
  rcases H with ⟨ht⟩
  refine LinearMap.ext fun c => Submodule.Quotient.induction_on _ c fun z => ?_
  refine (cohMk_eq_iff N (φ.cocycleMap n z) (ψ.cocycleMap n z)).mpr ?_
  change φ.f n z.1 - ψ.f n z.1 ∈ N.coboundaries n
  rw [ht.htpy n z.1, LinearMap.mem_ker.mp z.2, map_zero, castPart_zero, add_zero]
  exact ⟨ht.h n z.1, rfl⟩

/-- Degree-`n` differential `(m, y) ↦ (-d_M m, φ(m) + d_N y)` of the mapping cone `Cone(φ)`. -/
def coneDiff {S : Type u} [CommRing S] {A : DGAlgebra S} {M N : DGModule A}
    (φ : DGHom M N) (n : ℤ) :
    M.part (n + 1) × N.part n →ₗ[S] M.part (n + 1 + 1) × N.part (n + 1) :=
  LinearMap.prod (-(M.d (n + 1)).comp (LinearMap.fst S _ _))
    ((φ.f (n + 1)).comp (LinearMap.fst S _ _) + (N.d n).comp (LinearMap.snd S _ _))

/-- Graded `A`-action `a · (m, y) = ((-1)^{|a|} a · m, a · y)` on the mapping cone `Cone(φ)`. -/
def coneAct {S : Type u} [CommRing S] (A : DGAlgebra S) (M N : DGModule A) {i j : ℤ} :
    A.part i →ₗ[S] (M.part (j + 1) × N.part j →ₗ[S] M.part (i + j + 1) × N.part (i + j)) :=
  { toFun := fun a =>
      LinearMap.prod
        (koszulSign i • ((castLinear S M.part (add_assoc i j 1).symm).comp
          ((M.act a).comp (LinearMap.fst S _ _))))
        ((N.act a).comp (LinearMap.snd S _ _))
    map_add' := fun a b => LinearMap.ext fun p => Prod.ext
      ((congrArg (fun x => koszulSign i • castLinear S M.part (add_assoc i j 1).symm x)
        (LinearMap.congr_fun (M.act.map_add a b) p.1)).trans
        ((congrArg (koszulSign i • ·) (map_add _ _ _)).trans (smul_add _ _ _)))
      (LinearMap.congr_fun (N.act.map_add a b) p.2)
    map_smul' := fun s a => LinearMap.ext fun p => Prod.ext
      ((congrArg (fun x => koszulSign i • castLinear S M.part (add_assoc i j 1).symm x)
        (LinearMap.congr_fun (M.act.map_smul s a) p.1)).trans
        ((congrArg (koszulSign i • ·) (LinearMap.map_smul _ s _)).trans (smul_comm _ s _)))
      (LinearMap.congr_fun (N.act.map_smul s a) p.2) }

/-- Cochain law `d² = 0` for `mappingCone φ`. -/
theorem coneDiff_sq {S : Type u} [CommRing S] {A : DGAlgebra S} {M N : DGModule A}
    (φ : DGHom M N) (n : ℤ) (p : M.part (n + 1) × N.part n) :
    coneDiff φ (n + 1) (coneDiff φ n p) = 0 :=
  Prod.ext
    (by
      change -M.d (n + 1 + 1) (-M.d (n + 1) p.1) = 0
      rw [map_neg, M.d_sq, neg_zero, neg_zero])
    (by
      change φ.f (n + 1 + 1) (-M.d (n + 1) p.1) + N.d (n + 1) (φ.f (n + 1) p.1 + N.d n p.2) = 0
      rw [map_neg, φ.comm_d, map_add, N.d_sq, add_zero, neg_add_cancel])

/-- Left unit law for `coneAct`. -/
theorem coneAct_one {S : Type u} [CommRing S] {A : DGAlgebra S} (M N : DGModule A) {n : ℤ}
    (p : M.part (n + 1) × N.part n) :
    castPart (P := fun k => M.part (k + 1) × N.part k) (zero_add n)
      (coneAct A M N A.one p) = p := by
  have h1 : ∀ {a b : ℤ} (e : a = b) (q : M.part (a + 1) × N.part a),
      castPart (P := fun k => M.part (k + 1) × N.part k) e q =
        (castPart (congrArg (· + 1) e) q.1, castPart e q.2) := by
    intro a b e q; cases e; rfl
  rw [h1]
  refine Prod.ext ?_ (N.one_act p.2)
  change castPart (congrArg (· + 1) (zero_add n))
    (koszulSign 0 • castLinear S M.part (add_assoc 0 n 1).symm (M.act A.one p.1)) = p.1
  rw [koszulSign_zero, one_zsmul, castLinear_apply, castPart_trans]
  exact M.one_act p.1

/-- Associativity law for `coneAct`. -/
theorem coneAct_mul {S : Type u} [CommRing S] {A : DGAlgebra S} (M N : DGModule A) {i j k : ℤ}
    (a : A.part i) (b : A.part j) (p : M.part (k + 1) × N.part k) :
    coneAct A M N (A.mul a b) p =
      castPart (P := fun l => M.part (l + 1) × N.part l) (add_assoc i j k).symm
        (coneAct A M N a (coneAct A M N b p)) := by
  have h1 : ∀ {x y : ℤ} (e : x = y) (q : M.part (x + 1) × N.part x),
      castPart (P := fun l => M.part (l + 1) × N.part l) e q =
        (castPart (congrArg (· + 1) e) q.1, castPart e q.2) := by
    intro x y e q; cases e; rfl
  rw [h1]
  refine Prod.ext ?_ (N.mul_act a b p.2)
  change koszulSign (i + j) • castLinear S M.part (add_assoc (i + j) k 1).symm
      (M.act (A.mul a b) p.1) =
    castPart (congrArg (· + 1) (add_assoc i j k).symm)
      (koszulSign i • castLinear S M.part (add_assoc i (j + k) 1).symm
        (M.act a (koszulSign j • castLinear S M.part (add_assoc j k 1).symm (M.act b p.1))))
  rw [castLinear_apply, castLinear_apply, castLinear_apply, M.mul_act, map_zsmul,
    act_castPart_right, castPart_zsmul, castPart_zsmul, castPart_zsmul, smul_smul, koszulSign_add,
    castPart_trans, castPart_trans, castPart_trans]

/-- Graded Leibniz rule for `mappingCone φ`. -/
theorem coneAct_leibniz {S : Type u} [CommRing S] {A : DGAlgebra S} {M N : DGModule A}
    (φ : DGHom M N) {i j : ℤ} (a : A.part i) (p : M.part (j + 1) × N.part j) :
    coneDiff φ (i + j) (coneAct A M N a p) =
      castPart (P := fun l => M.part (l + 1) × N.part l) (add_right_comm i 1 j)
        (coneAct A M N (A.d i a) p) +
      koszulSign i • castPart (P := fun l => M.part (l + 1) × N.part l) (add_assoc i j 1).symm
        (coneAct A M N a (coneDiff φ j p)) := by
  have h1 : ∀ {x y : ℤ} (e : x = y) (q : M.part (x + 1) × N.part x),
      castPart (P := fun l => M.part (l + 1) × N.part l) e q =
        (castPart (congrArg (· + 1) e) q.1, castPart e q.2) := by
    intro x y e q; cases e; rfl
  rw [h1, h1]
  refine Prod.ext ?_ ?_
  · change -M.d (i + j + 1)
        (koszulSign i • castLinear S M.part (add_assoc i j 1).symm (M.act a p.1)) =
      castPart (congrArg (· + 1) (add_right_comm i 1 j))
        (koszulSign (i + 1) • castLinear S M.part (add_assoc (i + 1) j 1).symm
          (M.act (A.d i a) p.1)) +
      koszulSign i • castPart (congrArg (· + 1) (add_assoc i j 1).symm)
        (koszulSign i • castLinear S M.part (add_assoc i (j + 1) 1).symm
          (M.act a (-M.d (j + 1) p.1)))
    rw [castLinear_apply, castLinear_apply, castLinear_apply, map_zsmul, d_castPart, M.leibniz,
      castPart_add, castPart_zsmul, smul_add, neg_add, koszulSign_add, koszulSign_one, mul_neg,
      mul_one, neg_zsmul, castPart_neg, castPart_zsmul, map_neg, castPart_neg, smul_neg,
      castPart_neg, smul_neg, castPart_zsmul, castPart_trans, castPart_trans, castPart_trans]
  · change φ.f (i + j + 1)
        (koszulSign i • castLinear S M.part (add_assoc i j 1).symm (M.act a p.1)) +
        N.d (i + j) (N.act a p.2) =
      castPart (add_right_comm i 1 j) (N.act (A.d i a) p.2) +
        koszulSign i • castPart (add_assoc i j 1).symm (N.act a (φ.f (j + 1) p.1 + N.d j p.2))
    rw [castLinear_apply, map_zsmul, apply_castPart φ.f, φ.comm_act, N.leibniz, map_add,
      castPart_add, smul_add]
    abel

/-- Cohomological mapping cone `Cone(φ)` of a dg-`A`-module morphism `φ : M → N`, with
`Cone(φ)^n = M^{n+1} × N^n`, differential `d(m, y) = (-d_M m, φ(m) + d_N y)`, and graded action
`a · (m, y) = ((-1)^{|a|} a · m, a · y)`. -/
def mappingCone {S : Type u} [CommRing S] {A : DGAlgebra S} {M N : DGModule A}
    (φ : DGHom M N) : DGModule A where
  part n := M.part (n + 1) × N.part n
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  d := coneDiff φ
  d_sq := coneDiff_sq φ
  act := coneAct A M N
  one_act := coneAct_one M N
  mul_act := coneAct_mul M N
  leibniz := coneAct_leibniz φ

/-- Degree-`n` differential `(x, m, y) ↦ (d_M x - m, -d_M m, φ(m) + d_N y)` of `Cyl(φ)`. -/
def cylDiff {S : Type u} [CommRing S] {A : DGAlgebra S} {M N : DGModule A}
    (φ : DGHom M N) (n : ℤ) :
    M.part n × (M.part (n + 1) × N.part n) →ₗ[S]
      M.part (n + 1) × (M.part (n + 1 + 1) × N.part (n + 1)) :=
  LinearMap.prod
    ((M.d n).comp (LinearMap.fst S _ _) -
      (LinearMap.fst S _ _).comp (LinearMap.snd S _ _))
    ((coneDiff φ n).comp (LinearMap.snd S _ _))

/-- Graded `A`-action `a · (x, m, y) = (a · x, (-1)^{|a|} a · m, a · y)` on `Cyl(φ)`. -/
def cylAct {S : Type u} [CommRing S] (A : DGAlgebra S) (M N : DGModule A) {i j : ℤ} :
    A.part i →ₗ[S]
      (M.part j × (M.part (j + 1) × N.part j) →ₗ[S]
        M.part (i + j) × (M.part (i + j + 1) × N.part (i + j))) :=
  { toFun := fun a => (M.act a).prodMap (coneAct A M N a)
    map_add' := fun a b => LinearMap.ext fun t => Prod.ext
      (LinearMap.congr_fun (M.act.map_add a b) t.1)
      (LinearMap.congr_fun ((coneAct A M N).map_add a b) t.2)
    map_smul' := fun s a => LinearMap.ext fun t => Prod.ext
      (LinearMap.congr_fun (M.act.map_smul s a) t.1)
      (LinearMap.congr_fun ((coneAct A M N).map_smul s a) t.2) }

/-- Cochain law `d² = 0` for `mappingCylinder φ`. -/
theorem cylDiff_sq {S : Type u} [CommRing S] {A : DGAlgebra S} {M N : DGModule A}
    (φ : DGHom M N) (n : ℤ) (t : M.part n × (M.part (n + 1) × N.part n)) :
    cylDiff φ (n + 1) (cylDiff φ n t) = 0 :=
  Prod.ext
    (by
      change M.d (n + 1) (M.d n t.1 - t.2.1) - (-M.d (n + 1) t.2.1) = 0
      rw [map_sub, M.d_sq, zero_sub, sub_neg_eq_add, neg_add_cancel])
    (coneDiff_sq φ n t.2)

/-- Left unit law for `cylAct`. -/
theorem cylAct_one {S : Type u} [CommRing S] {A : DGAlgebra S} (M N : DGModule A) {n : ℤ}
    (t : M.part n × (M.part (n + 1) × N.part n)) :
    castPart (P := fun k => M.part k × (M.part (k + 1) × N.part k)) (zero_add n)
      (cylAct A M N A.one t) = t := by
  have h1 : ∀ {a b : ℤ} (e : a = b) (q : M.part a × (M.part (a + 1) × N.part a)),
      castPart (P := fun k => M.part k × (M.part (k + 1) × N.part k)) e q =
        (castPart e q.1, castPart (P := fun k => M.part (k + 1) × N.part k) e q.2) := by
    intro a b e q; cases e; rfl
  rw [h1]
  exact Prod.ext (M.one_act t.1) (coneAct_one M N t.2)

/-- Associativity law for `cylAct`. -/
theorem cylAct_mul {S : Type u} [CommRing S] {A : DGAlgebra S} (M N : DGModule A) {i j k : ℤ}
    (a : A.part i) (b : A.part j) (t : M.part k × (M.part (k + 1) × N.part k)) :
    cylAct A M N (A.mul a b) t =
      castPart (P := fun l => M.part l × (M.part (l + 1) × N.part l)) (add_assoc i j k).symm
        (cylAct A M N a (cylAct A M N b t)) := by
  have h1 : ∀ {x y : ℤ} (e : x = y) (q : M.part x × (M.part (x + 1) × N.part x)),
      castPart (P := fun l => M.part l × (M.part (l + 1) × N.part l)) e q =
        (castPart e q.1, castPart (P := fun l => M.part (l + 1) × N.part l) e q.2) := by
    intro x y e q; cases e; rfl
  rw [h1]
  exact Prod.ext (M.mul_act a b t.1) (coneAct_mul M N a b t.2)

/-- Graded Leibniz rule for `mappingCylinder φ`. -/
theorem cylAct_leibniz {S : Type u} [CommRing S] {A : DGAlgebra S} {M N : DGModule A}
    (φ : DGHom M N) {i j : ℤ} (a : A.part i) (t : M.part j × (M.part (j + 1) × N.part j)) :
    cylDiff φ (i + j) (cylAct A M N a t) =
      castPart (P := fun l => M.part l × (M.part (l + 1) × N.part l)) (add_right_comm i 1 j)
        (cylAct A M N (A.d i a) t) +
      koszulSign i • castPart (P := fun l => M.part l × (M.part (l + 1) × N.part l))
        (add_assoc i j 1).symm (cylAct A M N a (cylDiff φ j t)) := by
  have h1 : ∀ {x y : ℤ} (e : x = y) (q : M.part x × (M.part (x + 1) × N.part x)),
      castPart (P := fun l => M.part l × (M.part (l + 1) × N.part l)) e q =
        (castPart e q.1, castPart (P := fun l => M.part (l + 1) × N.part l) e q.2) := by
    intro x y e q; cases e; rfl
  rw [h1, h1]
  refine Prod.ext ?_ (coneAct_leibniz φ a t.2)
  change M.d (i + j) (M.act a t.1) -
      koszulSign i • castLinear S M.part (add_assoc i j 1).symm (M.act a t.2.1) =
    castPart (add_right_comm i 1 j) (M.act (A.d i a) t.1) +
      koszulSign i • castPart (add_assoc i j 1).symm (M.act a (M.d j t.1 - t.2.1))
  rw [castLinear_apply, M.leibniz, map_sub, castPart_sub, smul_sub, add_sub_assoc]

/-- Mapping cylinder `Cyl(φ)` of a dg-`A`-module morphism `φ : M → N`, with
`Cyl(φ)^n = M^n × M^{n+1} × N^n`, differential `d(x, m, y) = (d_M x - m, -d_M m, φ(m) + d_N y)`,
and graded action `a · (x, m, y) = (a · x, (-1)^{|a|} a · m, a · y)`. -/
def mappingCylinder {S : Type u} [CommRing S] {A : DGAlgebra S} {M N : DGModule A}
    (φ : DGHom M N) : DGModule A where
  part n := M.part n × M.part (n + 1) × N.part n
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  d := cylDiff φ
  d_sq := cylDiff_sq φ
  act := cylAct A M N
  one_act := cylAct_one M N
  mul_act := cylAct_mul M N
  leibniz := cylAct_leibniz φ

section VerdierSection

private theorem htpyRefl {S : Type u} [CommRing S] {A : DGAlgebra S} {M N : DGModule A}
    (φ : DGHom M N) : DGHomotopic φ φ :=
  ⟨{ h := fun _ => 0
     h_act := fun _ _ => by simp only [LinearMap.zero_apply, map_zero, castPart_zero, smul_zero]
     htpy := fun _ _ => by
       simp only [sub_self, LinearMap.zero_apply, map_zero, castPart_zero, add_zero] }⟩

private def cylBack {S : Type u} [CommRing S] {A : DGAlgebra S} {M N : DGModule A}
    (φ : DGHom M N) : DGHom N (mappingCylinder φ) where
  f _ :=
    { toFun := fun y => (0, 0, y)
      map_add' := fun y₁ y₂ => Prod.ext (add_zero 0).symm (Prod.ext (add_zero 0).symm rfl)
      map_smul' := fun s y => Prod.ext (smul_zero s).symm (Prod.ext (smul_zero s).symm rfl) }
  comm_d n y := Prod.ext
    (by change (0 : M.part _) = M.d n 0 - 0; rw [map_zero, sub_zero])
    (Prod.ext
      (by change (0 : M.part _) = -M.d (n + 1) 0; rw [map_zero, neg_zero])
      (by change N.d n y = φ.f (n + 1) 0 + N.d n y; rw [map_zero, zero_add]))
  comm_act a y := Prod.ext (by change (0 : M.part _) = M.act a 0; rw [map_zero]) (Prod.ext
    (by
      change (0 : M.part _) = koszulSign _ • castLinear S M.part _ (M.act a 0)
      rw [map_zero, map_zero, smul_zero])
    rfl)

private def cylProj {S : Type u} [CommRing S] {A : DGAlgebra S} {M N : DGModule A}
    (φ : DGHom M N) : DGHom (mappingCylinder φ) N where
  f n :=
    { toFun := fun t => φ.f n t.1 + t.2.2
      map_add' := fun t₁ t₂ => by
        change φ.f n (t₁.1 + t₂.1) + (t₁.2.2 + t₂.2.2) = _
        rw [map_add, add_add_add_comm]
      map_smul' := fun s t => by
        change φ.f n (s • t.1) + s • t.2.2 = s • (φ.f n t.1 + t.2.2)
        rw [map_smul, smul_add] }
  comm_d n t := by
    change φ.f (n + 1) (M.d n t.1 - t.2.1) + (φ.f (n + 1) t.2.1 + N.d n t.2.2) =
      N.d n (φ.f n t.1 + t.2.2)
    rw [map_sub, φ.comm_d, map_add]
    abel
  comm_act a t := by
    change φ.f _ (M.act a t.1) + N.act a t.2.2 = N.act a (φ.f _ t.1 + t.2.2)
    rw [φ.comm_act, map_add]

private theorem cylBack_isQuasiIso {S : Type u} [CommRing S] {A : DGAlgebra S}
    {M N : DGModule A} (φ : DGHom M N) : (cylBack φ).IsQuasiIso := by
  have hht : DGHomotopic (DGHom.id (mappingCylinder φ)) ((cylBack φ).comp (cylProj φ)) := ⟨{
    h := fun n =>
      { toFun := fun t => (0, -castPart (sub_add_cancel n 1).symm t.1, 0)
        map_add' := fun t₁ t₂ => Prod.ext (add_zero 0).symm
          (Prod.ext
            (by
              change -castPart (sub_add_cancel n 1).symm (t₁.1 + t₂.1) =
                -castPart (sub_add_cancel n 1).symm t₁.1 +
                  -castPart (sub_add_cancel n 1).symm t₂.1
              rw [castPart_add, neg_add])
            (add_zero 0).symm)
        map_smul' := fun s t => Prod.ext (smul_zero s).symm
          (Prod.ext
            (by
              change -castPart (sub_add_cancel n 1).symm (s • t.1) =
                s • (-castPart (sub_add_cancel n 1).symm t.1)
              rw [castPart_smul, smul_neg])
            (smul_zero s).symm) }
    h_act := fun {i j} a t => by
      have h1 : ∀ {x y : ℤ} (e : x = y) (p : M.part x × M.part (x + 1) × N.part x),
          castPart (P := fun k => M.part k × M.part (k + 1) × N.part k) e p =
            (castPart e p.1, castPart (congrArg (· + 1) e) p.2.1, castPart e p.2.2) := by
        intro x y e p; cases e; rfl
      let q : M.part (i + (j - 1)) × M.part (i + (j - 1) + 1) × N.part (i + (j - 1)) :=
        (M.act a 0,
         koszulSign i • castLinear S M.part (add_assoc i (j - 1) 1).symm
           (M.act a (-castPart (sub_add_cancel j 1).symm t.1)),
         N.act a 0)
      change ((0 : M.part (i + j - 1)), -castPart (sub_add_cancel (i + j) 1).symm (M.act a t.1),
          (0 : N.part (i + j - 1))) =
        koszulSign i • castPart (P := fun k => M.part k × M.part (k + 1) × N.part k)
          (add_sub_assoc i j 1).symm q
      rw [h1]
      dsimp only [q]
      refine Prod.ext
        (by
          change (0 : M.part _) = koszulSign i • castPart _ (M.act a 0)
          rw [map_zero, castPart_zero, smul_zero])
        (Prod.ext ?_
          (by
            change (0 : N.part _) = koszulSign i • castPart _ (N.act a 0)
            rw [map_zero, castPart_zero, smul_zero]))
      change -castPart (sub_add_cancel (i + j) 1).symm (M.act a t.1) =
        koszulSign i • castPart (congrArg (· + 1) (add_sub_assoc i j 1).symm)
          (koszulSign i • castLinear S M.part (add_assoc i (j - 1) 1).symm
            (M.act a (-castPart (sub_add_cancel j 1).symm t.1)))
      rw [castLinear_apply, map_neg, act_castPart_right, castPart_neg, smul_neg, castPart_neg,
        smul_neg, castPart_zsmul, smul_smul, koszulSign_sq, one_zsmul, castPart_trans,
        castPart_trans]
    htpy := fun n t => by
      have h1 : ∀ {a b : ℤ} (e : a = b) (p : M.part a × M.part (a + 1) × N.part a),
          castPart (P := fun k => M.part k × M.part (k + 1) × N.part k) e p =
            (castPart e p.1, castPart (congrArg (· + 1) e) p.2.1, castPart e p.2.2) := by
        intro a b e p; cases e; rfl
      rw [prevDiff_eq]
      let p₁ : M.part (n - 1 + 1) × M.part (n - 1 + 1 + 1) × N.part (n - 1 + 1) :=
        (M.d (n - 1) 0 - (-castPart (sub_add_cancel n 1).symm t.1),
         -M.d (n - 1 + 1) (-castPart (sub_add_cancel n 1).symm t.1),
         φ.f (n - 1 + 1) (-castPart (sub_add_cancel n 1).symm t.1) + N.d (n - 1) 0)
      let p₂ : M.part (n + 1 - 1) × M.part (n + 1 - 1 + 1) × N.part (n + 1 - 1) :=
        (0, -castPart (sub_add_cancel (n + 1) 1).symm (M.d n t.1 - t.2.1), 0)
      change (t.1 - 0, t.2.1 - 0, t.2.2 - (φ.f n t.1 + t.2.2)) =
        castPart (P := fun k => M.part k × M.part (k + 1) × N.part k) (sub_add_cancel n 1) p₁ +
        castPart (P := fun k => M.part k × M.part (k + 1) × N.part k) (add_sub_cancel_right n 1) p₂
      rw [h1, h1]
      dsimp only [p₁, p₂]
      rw [map_zero, zero_sub, neg_neg, map_neg, neg_neg, d_castPart, map_neg,
        apply_castPart φ.f, map_zero, add_zero, castPart_neg, castPart_neg, castPart_zero,
        castPart_zero, castPart_trans, castPart_trans, castPart_trans, castPart_trans,
        castPart_rfl, castPart_rfl, castPart_rfl, castPart_rfl]
      exact Prod.ext (by change t.1 - 0 = t.1 + 0; rw [sub_zero, add_zero])
        (Prod.ext (by change t.2.1 - 0 = M.d n t.1 + -(M.d n t.1 - t.2.1)
                      rw [sub_zero, neg_sub, add_sub_cancel])
          (by change t.2.2 - (φ.f n t.1 + t.2.2) = -φ.f n t.1 + 0
              rw [add_zero, add_comm (φ.f n t.1), sub_add_eq_sub_sub, sub_self, zero_sub])) }⟩
  intro n
  have hpi : (cylProj φ).cohomologyMap n ∘ (cylBack φ).cohomologyMap n = id := by
    ext c
    rw [Function.comp_apply, ← LinearMap.comp_apply, ← cohomologyMap_comp]
    have heq : (cylProj φ).comp (cylBack φ) = DGHom.id N :=
      (show ∀ a b : DGHom N N, a.f = b.f → a = b from fun a b h => by
        cases a; cases b; cases h; rfl) _ _
        (funext fun k => LinearMap.ext fun y => by change φ.f k 0 + y = y; rw [map_zero, zero_add])
    rw [heq, cohomologyMap_id]
    rfl
  have hip : (cylBack φ).cohomologyMap n ∘ (cylProj φ).cohomologyMap n = id := by
    ext c
    rw [Function.comp_apply, ← LinearMap.comp_apply, ← cohomologyMap_comp, ← hht.cohomologyMap_eq n,
      cohomologyMap_id]
    rfl
  exact ⟨Function.LeftInverse.injective (congrFun hpi),
    Function.RightInverse.surjective (congrFun hip)⟩

private theorem left_ore_square {S : Type u} [CommRing S] {A : DGAlgebra S} {L M N : DGModule A}
    (φ : DGHom L M) {σ : DGHom L N} (hσ : σ.IsQuasiIso) :
    ∃ (W : DGModule A) (τ : DGHom M W) (ψ : DGHom N W),
      τ.IsQuasiIso ∧ DGHomotopic (τ.comp φ) (ψ.comp σ) := by
  have hcp : ∀ {x y : ℤ} (e : x = y) (q : M.part x × N.part x),
      castPart (P := fun k => M.part k × N.part k) e q = (castPart e q.1, castPart e q.2) := by
    intro _ _ e _; cases e; rfl
  have hcw : ∀ {a b : ℤ} (e : a = b) (p : L.part (a + 1) × (M.part a × N.part a)),
      castPart (P := fun k => L.part (k + 1) × (M.part k × N.part k)) e p =
        (castPart (congrArg (· + 1) e) p.1, (castPart e p.2.1, castPart e p.2.2)) := by
    intro _ _ e _; cases e; rfl
  let prodMN : DGModule A :=
    { part := fun n => M.part n × N.part n
      instAddCommGroup := fun _ => inferInstance
      instModule := fun _ => inferInstance
      d := fun n => (M.d n).prodMap (N.d n)
      d_sq := fun n p => Prod.ext (M.d_sq n p.1) (N.d_sq n p.2)
      act := fun {i j} =>
        { toFun := fun a => (M.act a).prodMap (N.act a)
          map_add' := fun a b => LinearMap.ext fun p => Prod.ext
            (LinearMap.congr_fun (M.act.map_add a b) p.1)
            (LinearMap.congr_fun (N.act.map_add a b) p.2)
          map_smul' := fun s a => LinearMap.ext fun p => Prod.ext
            (LinearMap.congr_fun (M.act.map_smul s a) p.1)
            (LinearMap.congr_fun (N.act.map_smul s a) p.2) }
      one_act := fun p => (hcp _ _).trans (Prod.ext (M.one_act p.1) (N.one_act p.2))
      mul_act := fun a b p =>
        (Prod.ext (M.mul_act a b p.1) (N.mul_act a b p.2)).trans (hcp _ _).symm
      leibniz := fun a p => by
        rw [hcp, hcp]; exact Prod.ext (M.leibniz a p.1) (N.leibniz a p.2) }
  let α : DGHom L prodMN :=
    { f := fun n => (φ.f n).prod (-σ.f n)
      comm_d := fun n x => Prod.ext (φ.comm_d n x)
        (by
          change -σ.f (n + 1) (L.d n x) = N.d n (-σ.f n x)
          rw [σ.comm_d, map_neg])
      comm_act := fun a x => Prod.ext (φ.comm_act a x)
        (by
          change -σ.f _ (L.act a x) = N.act a (-σ.f _ x)
          rw [σ.comm_act, map_neg]) }
  let W : DGModule A := mappingCone α
  let τ : DGHom M W :=
    { f := fun _ =>
        { toFun := fun m => (0, (m, 0))
          map_add' := fun m₁ m₂ => Prod.ext (add_zero 0).symm (Prod.ext rfl (add_zero 0).symm)
          map_smul' := fun s m => Prod.ext (smul_zero s).symm (Prod.ext rfl (smul_zero s).symm) }
      comm_d := fun n m => Prod.ext
        (by change (0 : L.part _) = -L.d (n + 1) 0; rw [map_zero, neg_zero])
        (Prod.ext
          (by change M.d n m = φ.f (n + 1) 0 + M.d n m; rw [map_zero, zero_add])
          (by change (0 : N.part _) = -σ.f (n + 1) 0 + N.d n 0; rw [map_zero, neg_zero, map_zero,
            add_zero]))
      comm_act := fun a m => Prod.ext
        (by
          change (0 : L.part _) = koszulSign _ • castLinear S L.part _ (L.act a 0)
          rw [map_zero, map_zero, smul_zero])
        (Prod.ext rfl (by change (0 : N.part _) = N.act a 0; rw [map_zero])) }
  let ψ : DGHom N W :=
    { f := fun _ =>
        { toFun := fun y => (0, (0, y))
          map_add' := fun y₁ y₂ => Prod.ext (add_zero 0).symm (Prod.ext (add_zero 0).symm rfl)
          map_smul' := fun s y => Prod.ext (smul_zero s).symm (Prod.ext (smul_zero s).symm rfl) }
      comm_d := fun n y => Prod.ext
        (by change (0 : L.part _) = -L.d (n + 1) 0; rw [map_zero, neg_zero])
        (Prod.ext
          (by change (0 : M.part _) = φ.f (n + 1) 0 + M.d n 0; rw [map_zero, map_zero, add_zero])
          (by change N.d n y = -σ.f (n + 1) 0 + N.d n y; rw [map_zero, neg_zero, zero_add]))
      comm_act := fun a y => Prod.ext
        (by
          change (0 : L.part _) = koszulSign _ • castLinear S L.part _ (L.act a 0)
          rw [map_zero, map_zero, smul_zero])
        (Prod.ext (by change (0 : M.part _) = M.act a 0; rw [map_zero]) rfl) }
  have hτ : τ.IsQuasiIso := fun n => by
    constructor
    · intro c₁ c₂ hc
      refine Submodule.Quotient.induction_on _ c₁ (fun z₁ => ?_) hc
      refine Submodule.Quotient.induction_on _ c₂ fun z₂ hz => ?_
      have hz' := (cohMk_eq_iff W (τ.cocycleMap n z₁) (τ.cocycleMap n z₂)).mp hz
      refine (cohMk_eq_iff M z₁ z₂).mpr ?_
      rcases hz' with ⟨w₀, hlm⟩
      rw [prevDiff_eq] at hlm
      rcases w₀ with ⟨l, ⟨m₀, y₀⟩⟩
      let p₀ : L.part (n - 1 + 1 + 1) × (M.part (n - 1 + 1) × N.part (n - 1 + 1)) :=
        (-L.d (n - 1 + 1) l,
         (φ.f (n - 1 + 1) l + M.d (n - 1) m₀, -σ.f (n - 1 + 1) l + N.d (n - 1) y₀))
      change castPart (P := fun k => L.part (k + 1) × (M.part k × N.part k))
        (sub_add_cancel n 1) p₀ =
        ((0 : L.part (n + 1)) - 0, (z₁.1 - z₂.1, (0 : N.part n) - 0)) at hlm
      rw [hcw, sub_zero, sub_zero] at hlm
      dsimp only [p₀] at hlm
      let l' : L.part n := castPart (sub_add_cancel n 1) l
      have hl' : L.d n l' = 0 := by
        have hfst := congrArg Prod.fst hlm
        dsimp only at hfst
        rw [castPart_neg, ← d_castPart L (sub_add_cancel n 1) l] at hfst
        exact neg_eq_zero.mp hfst
      have hσl' : σ.f n l' ∈ N.coboundaries n := by
        have htrd := congrArg (fun p : L.part (n + 1) × (M.part n × N.part n) => p.2.2) hlm
        dsimp only at htrd
        rw [castPart_add, castPart_neg, ← apply_castPart σ.f, ← prevDiff_eq] at htrd
        exact ⟨y₀, neg_inj.mp (eq_neg_of_add_eq_zero_left htrd).symm⟩
      have hl0 : L.cohMk ⟨l', hl'⟩ = 0 := (hσ n).1 (by
        rw [map_zero]
        exact (cohMk_eq_zero_iff N (σ.cocycleMap n ⟨l', hl'⟩)).mpr hσl')
      rcases (cohMk_eq_zero_iff L ⟨l', hl'⟩).mp hl0 with ⟨u, hu⟩
      have hsnd := congrArg (fun p : L.part (n + 1) × (M.part n × N.part n) => p.2.1) hlm
      dsimp only at hsnd
      rw [castPart_add, ← apply_castPart φ.f, ← prevDiff_eq] at hsnd
      refine ⟨φ.f (n - 1) u + m₀, ?_⟩
      rw [map_add, ← φ.comm_prevDiff, hu]
      exact hsnd
    · intro c
      refine Submodule.Quotient.induction_on _ c fun z => ?_
      rcases z with ⟨⟨l, ⟨m, y⟩⟩, hz⟩
      have hl : L.d (n + 1) l = 0 := neg_eq_zero.mp (congrArg Prod.fst hz)
      have hm : φ.f (n + 1) l + M.d n m = 0 := congrArg (fun p : W.part (n + 1) => p.2.1) hz
      have hy : -σ.f (n + 1) l + N.d n y = 0 := congrArg (fun p : W.part (n + 1) => p.2.2) hz
      have hσl : σ.f (n + 1) l ∈ N.coboundaries (n + 1) :=
        (mem_coboundaries_succ_iff N _).mpr ⟨y, neg_inj.mp (eq_neg_of_add_eq_zero_left hy).symm⟩
      have hl0 : L.cohMk ⟨l, hl⟩ = 0 := (hσ (n + 1)).1 (by
        rw [map_zero]
        exact (cohMk_eq_zero_iff N (σ.cocycleMap (n + 1) ⟨l, hl⟩)).mpr hσl)
      obtain ⟨u, hu⟩ := (mem_coboundaries_succ_iff L l).mp ((cohMk_eq_zero_iff L ⟨l, hl⟩).mp hl0)
      have hdy : N.d n (y - σ.f n u) = 0 := by
        rw [map_sub, ← σ.comm_d, hu, sub_eq_add_neg]
        exact (add_comm (-σ.f (n + 1) l) (N.d n y)).symm.trans hy
      obtain ⟨c₀, hc₀⟩ := (hσ n).2 (N.cohMk ⟨y - σ.f n u, hdy⟩)
      refine Submodule.Quotient.induction_on _ c₀ (fun w hw => ?_) hc₀
      rcases (cohMk_eq_iff N (σ.cocycleMap n w) ⟨y - σ.f n u, hdy⟩).mp hw with ⟨v, hv⟩
      change N.prevDiff n v = σ.f n w.1 - (y - σ.f n u) at hv
      have hdm : M.d n (m + φ.f n u + φ.f n w.1) = 0 := by
        rw [map_add, map_add, ← φ.comm_d, ← φ.comm_d, hu, LinearMap.mem_ker.mp w.2, map_zero,
          add_zero]
        exact (add_comm (φ.f (n + 1) l) (M.d n m)).symm.trans hm
      refine ⟨M.cohMk ⟨m + φ.f n u + φ.f n w.1, hdm⟩, ?_⟩
      refine (cohMk_eq_iff W (τ.cocycleMap n ⟨m + φ.f n u + φ.f n w.1, hdm⟩)
        ⟨(l, (m, y)), hz⟩).mpr ?_
      let wt : W.part (n - 1) := (castPart (sub_add_cancel n 1).symm (u + w.1), (0, v))
      refine ⟨wt, ?_⟩
      rw [prevDiff_eq]
      let q₀ : L.part (n - 1 + 1 + 1) × (M.part (n - 1 + 1) × N.part (n - 1 + 1)) :=
        (-L.d (n - 1 + 1) (castPart (sub_add_cancel n 1).symm (u + w.1)),
         (φ.f (n - 1 + 1) (castPart (sub_add_cancel n 1).symm (u + w.1)) + M.d (n - 1) 0,
          -σ.f (n - 1 + 1) (castPart (sub_add_cancel n 1).symm (u + w.1)) + N.d (n - 1) v))
      change castPart (P := fun k => L.part (k + 1) × (M.part k × N.part k))
        (sub_add_cancel n 1) q₀ =
        ((0 : L.part (n + 1)) - l, ((m + φ.f n u + φ.f n w.1) - m, (0 : N.part n) - y))
      rw [hcw]; dsimp only [q₀]
      rw [castPart_neg, d_castPart, castPart_trans, castPart_rfl, map_add, hu,
        LinearMap.mem_ker.mp w.2, add_zero, zero_sub, map_zero, add_zero, apply_castPart φ.f,
        castPart_trans, castPart_rfl, map_add, castPart_add, castPart_neg, apply_castPart σ.f,
        castPart_trans, castPart_rfl, ← prevDiff_eq, hv, map_add]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · change φ.f n u + φ.f n w.1 = m + φ.f n u + φ.f n w.1 - m
        rw [add_assoc m, add_sub_cancel_left]
      · change -(σ.f n u + σ.f n w.1) + (σ.f n w.1 - (y - σ.f n u)) = 0 - y
        rw [zero_sub, neg_add_rev, sub_eq_add_neg, add_assoc (-(σ.f n w.1)),
          ← add_assoc (-(σ.f n u)), add_right_comm (-(σ.f n u)), neg_sub, sub_eq_add_neg,
          ← add_assoc (-(σ.f n u)), neg_add_cancel, zero_add, add_comm (-y),
          neg_add_cancel_left]
  have hht : DGHomotopic (τ.comp φ) (ψ.comp σ) := ⟨{
    h := fun n =>
      { toFun := fun x => (castPart (sub_add_cancel n 1).symm x, (0, 0))
        map_add' := fun x₁ x₂ => Prod.ext (castPart_add _ x₁ x₂)
          (Prod.ext (add_zero 0).symm (add_zero 0).symm)
        map_smul' := fun s x => Prod.ext (castPart_smul _ s x)
          (Prod.ext (smul_zero s).symm (smul_zero s).symm) }
    h_act := fun {i j} a x => by
      let q : L.part (i + (j - 1) + 1) × (M.part (i + (j - 1)) × N.part (i + (j - 1))) :=
        (koszulSign i • castLinear S L.part (add_assoc i (j - 1) 1).symm
          (L.act a (castPart (sub_add_cancel j 1).symm x)),
         (M.act a 0, N.act a 0))
      change (castPart (sub_add_cancel (i + j) 1).symm (L.act a x),
          ((0 : M.part (i + j - 1)), (0 : N.part (i + j - 1)))) =
        koszulSign i • castPart (P := fun k => L.part (k + 1) × (M.part k × N.part k))
          (add_sub_assoc i j 1).symm q
      rw [hcw]; dsimp only [q]
      refine Prod.ext ?_ (Prod.ext
        (by
          change (0 : M.part _) = koszulSign i • castPart _ (M.act a 0)
          rw [map_zero, castPart_zero, smul_zero])
        (by
          change (0 : N.part _) = koszulSign i • castPart _ (N.act a 0)
          rw [map_zero, castPart_zero, smul_zero]))
      change castPart (sub_add_cancel (i + j) 1).symm (L.act a x) =
        koszulSign i • castPart (congrArg (· + 1) (add_sub_assoc i j 1).symm)
          (koszulSign i • castLinear S L.part (add_assoc i (j - 1) 1).symm
            (L.act a (castPart (sub_add_cancel j 1).symm x)))
      rw [castLinear_apply, act_castPart_right, castPart_zsmul, smul_smul, koszulSign_sq,
        one_zsmul, castPart_trans, castPart_trans]
    htpy := fun n x => by
      rw [prevDiff_eq]
      let p₁ : L.part (n - 1 + 1 + 1) × (M.part (n - 1 + 1) × N.part (n - 1 + 1)) :=
        (-L.d (n - 1 + 1) (castPart (sub_add_cancel n 1).symm x),
         (φ.f (n - 1 + 1) (castPart (sub_add_cancel n 1).symm x) + M.d (n - 1) 0,
          -σ.f (n - 1 + 1) (castPart (sub_add_cancel n 1).symm x) + N.d (n - 1) 0))
      let p₂ : L.part (n + 1 - 1 + 1) × (M.part (n + 1 - 1) × N.part (n + 1 - 1)) :=
        (castPart (sub_add_cancel (n + 1) 1).symm (L.d n x), (0, 0))
      change ((0 : L.part (n + 1)) - 0, (φ.f n x - 0, (0 : N.part n) - σ.f n x)) =
        castPart (P := fun k => L.part (k + 1) × (M.part k × N.part k)) (sub_add_cancel n 1) p₁ +
        castPart (P := fun k => L.part (k + 1) × (M.part k × N.part k))
          (add_sub_cancel_right n 1) p₂
      rw [hcw, hcw]; dsimp only [p₁, p₂]
      rw [castPart_neg, d_castPart, castPart_trans, castPart_rfl, map_zero, add_zero,
        map_zero, add_zero, apply_castPart φ.f, castPart_trans, castPart_rfl, castPart_neg,
        apply_castPart σ.f, castPart_trans, castPart_rfl, castPart_trans, castPart_rfl,
        castPart_zero, castPart_zero]
      exact Prod.ext (by change (0 : L.part _) - 0 = -L.d n x + L.d n x
                         rw [sub_self, neg_add_cancel])
        (Prod.ext (by change φ.f n x - 0 = φ.f n x + 0; rw [sub_zero, add_zero])
          (by change (0 : N.part _) - σ.f n x = -σ.f n x + 0
              rw [zero_sub, add_zero])) }⟩
  exact ⟨W, τ, ψ, hτ, hht⟩

private noncomputable def roofCohMap {S : Type u} [CommRing S] {A : DGAlgebra S}
    {M N : DGModule A} (r : VerdierRoof M N) (n : ℤ) : M.cohomology n →ₗ[S] N.cohomology n :=
  (LinearEquiv.ofBijective (r.bw.cohomologyMap n) (r.bw_qis n)).symm.toLinearMap.comp
    (r.fw.cohomologyMap n)

private theorem roofCohMap_id {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A)
    (n : ℤ) : roofCohMap (VerdierRoof.id M) n = LinearMap.id := by
  ext c
  have hb := (LinearEquiv.ofBijective ((DGHom.id M).cohomologyMap n)
    ((VerdierRoof.id M).bw_qis n)).symm_apply_apply c
  exact hb

private theorem roofCohMap_eq_of_roofEq {S : Type u} [CommRing S] {A : DGAlgebra S}
    {M N : DGModule A} {r₁ r₂ : VerdierRoof M N} (h : VerdierRoofEq r₁ r₂) (n : ℤ) :
    roofCohMap r₁ n = roofCohMap r₂ n := by
  rcases h with ⟨W, u₁, u₂, hu₁bw, hfw, hbw⟩
  ext c
  apply (hu₁bw n).1
  have h1 : (u₁.comp r₁.bw).cohomologyMap n (roofCohMap r₁ n c) =
      (u₁.comp r₁.fw).cohomologyMap n c := by
    rw [cohomologyMap_comp, LinearMap.comp_apply, cohomologyMap_comp, LinearMap.comp_apply]
    exact congrArg (u₁.cohomologyMap n)
      ((LinearEquiv.ofBijective (r₁.bw.cohomologyMap n) (r₁.bw_qis n)).apply_symm_apply _)
  have h2 : (u₂.comp r₂.bw).cohomologyMap n (roofCohMap r₂ n c) =
      (u₂.comp r₂.fw).cohomologyMap n c := by
    rw [cohomologyMap_comp, LinearMap.comp_apply, cohomologyMap_comp, LinearMap.comp_apply]
    exact congrArg (u₂.cohomologyMap n)
      ((LinearEquiv.ofBijective (r₂.bw.cohomologyMap n) (r₂.bw_qis n)).apply_symm_apply _)
  rw [h1, hfw.cohomologyMap_eq n, ← h2, hbw.cohomologyMap_eq n]

private theorem roofCohMap_comp {S : Type u} [CommRing S] {A : DGAlgebra S}
    {L M N : DGModule A} {r₁ : VerdierRoof L M} {r₂ : VerdierRoof M N} {r₃ : VerdierRoof L N}
    (hc : VerdierComp r₁ r₂ r₃) (n : ℤ) :
    roofCohMap r₃ n = (roofCohMap r₂ n).comp (roofCohMap r₁ n) := by
  rcases hc with ⟨v₁, v₂, _, hmid, hfw, hbw⟩
  ext c
  apply (r₃.bw_qis n).1
  have hl : r₃.bw.cohomologyMap n (roofCohMap r₃ n c) = r₃.fw.cohomologyMap n c :=
    (LinearEquiv.ofBijective (r₃.bw.cohomologyMap n) (r₃.bw_qis n)).apply_symm_apply _
  rw [hl, hfw, hbw, cohomologyMap_comp, LinearMap.comp_apply, cohomologyMap_comp,
    LinearMap.comp_apply, LinearMap.comp_apply]
  have hr₂ : r₂.bw.cohomologyMap n (roofCohMap r₂ n (roofCohMap r₁ n c)) =
      r₂.fw.cohomologyMap n (roofCohMap r₁ n c) :=
    (LinearEquiv.ofBijective (r₂.bw.cohomologyMap n) (r₂.bw_qis n)).apply_symm_apply _
  have hr₁ : r₁.bw.cohomologyMap n (roofCohMap r₁ n c) = r₁.fw.cohomologyMap n c :=
    (LinearEquiv.ofBijective (r₁.bw.cohomologyMap n) (r₁.bw_qis n)).apply_symm_apply _
  rw [hr₂]
  have hstep : v₂.cohomologyMap n (r₂.fw.cohomologyMap n (roofCohMap r₁ n c)) =
      v₁.cohomologyMap n (r₁.bw.cohomologyMap n (roofCohMap r₁ n c)) := by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, ← hmid.cohomologyMap_eq n,
      cohomologyMap_comp, LinearMap.comp_apply]
  rw [hstep, hr₁]

private theorem verdierIso_refl {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) :
    VerdierIso M M :=
  let r := VerdierRoof.id M
  ⟨r, r, r, r,
    ⟨DGHom.id M, DGHom.id M, isQuasiIso_id M, htpyRefl _, rfl, rfl⟩,
    ⟨M, DGHom.id M, DGHom.id M, isQuasiIso_id M, htpyRefl _, htpyRefl _⟩,
    ⟨DGHom.id M, DGHom.id M, isQuasiIso_id M, htpyRefl _, rfl, rfl⟩,
    ⟨M, DGHom.id M, DGHom.id M, isQuasiIso_id M, htpyRefl _, htpyRefl _⟩⟩

private theorem verdierIso_of_two_step {S : Type u} [CommRing S] {A : DGAlgebra S}
    {M N Z : DGModule A} {φ : DGHom M Z} {σ : DGHom N Z}
    (hφ : φ.IsQuasiIso) (hσ : σ.IsQuasiIso) : VerdierIso M N := by
  let r : VerdierRoof M N := ⟨Z, φ, σ, hσ⟩
  let s : VerdierRoof N M := ⟨Z, σ, φ, hφ⟩
  let c₁ : VerdierRoof M M := ⟨Z, (DGHom.id Z).comp φ, (DGHom.id Z).comp φ,
    isQuasiIso_comp (isQuasiIso_id Z) hφ⟩
  let c₂ : VerdierRoof N N := ⟨Z, (DGHom.id Z).comp σ, (DGHom.id Z).comp σ,
    isQuasiIso_comp (isQuasiIso_id Z) hσ⟩
  have h1 : VerdierRoofEq c₁ (VerdierRoof.id M) :=
    ⟨Z, DGHom.id Z, φ, isQuasiIso_comp (isQuasiIso_id Z) (isQuasiIso_comp (isQuasiIso_id Z) hφ),
      htpyRefl _, htpyRefl _⟩
  have h2 : VerdierRoofEq c₂ (VerdierRoof.id N) :=
    ⟨Z, DGHom.id Z, σ, isQuasiIso_comp (isQuasiIso_id Z) (isQuasiIso_comp (isQuasiIso_id Z) hσ),
      htpyRefl _, htpyRefl _⟩
  exact ⟨r, s, c₁, c₂,
    ⟨DGHom.id Z, DGHom.id Z, isQuasiIso_id Z, htpyRefl _, rfl, rfl⟩, h1,
    ⟨DGHom.id Z, DGHom.id Z, isQuasiIso_id Z, htpyRefl _, rfl, rfl⟩, h2⟩

private theorem verdierIso_iff_single_qis_cospan {S : Type u} [CommRing S] {A : DGAlgebra S}
    (M N : DGModule A) :
    VerdierIso M N ↔ ∃ (Z : DGModule A) (φ : DGHom M Z) (σ : DGHom N Z),
      φ.IsQuasiIso ∧ σ.IsQuasiIso := by
  constructor
  · rintro ⟨r, s, c₁, c₂, h₁, he₁, h₂, he₂⟩
    refine ⟨r.apex, r.fw, r.bw, fun n => ?_, r.bw_qis⟩
    have hsr : (roofCohMap s n).comp (roofCohMap r n) = LinearMap.id := by
      rw [← roofCohMap_comp h₁ n, roofCohMap_eq_of_roofEq he₁ n, roofCohMap_id]
    have hrs : (roofCohMap r n).comp (roofCohMap s n) = LinearMap.id := by
      rw [← roofCohMap_comp h₂ n, roofCohMap_eq_of_roofEq he₂ n, roofCohMap_id]
    have hrbij : Function.Bijective (roofCohMap r n) :=
      ⟨fun x₁ x₂ hx => (LinearMap.congr_fun hsr x₁).symm.trans
          ((congrArg (roofCohMap s n) hx).trans (LinearMap.congr_fun hsr x₂)),
       fun y => ⟨roofCohMap s n y, LinearMap.congr_fun hrs y⟩⟩
    have heq : r.fw.cohomologyMap n = (r.bw.cohomologyMap n).comp (roofCohMap r n) := by
      ext c
      exact ((LinearEquiv.ofBijective (r.bw.cohomologyMap n) (r.bw_qis n)).apply_symm_apply _).symm
    rw [heq]
    exact (r.bw_qis n).comp hrbij
  · rintro ⟨Z, φ, σ, hφ, hσ⟩
    exact verdierIso_of_two_step hφ hσ

private theorem single_qis_cospan_trans {S : Type u} [CommRing S] {A : DGAlgebra S}
    {L M N : DGModule A}
    (h₁ : ∃ (Z : DGModule A) (φ : DGHom L Z) (σ : DGHom M Z), φ.IsQuasiIso ∧ σ.IsQuasiIso)
    (h₂ : ∃ (Z : DGModule A) (φ : DGHom M Z) (σ : DGHom N Z), φ.IsQuasiIso ∧ σ.IsQuasiIso) :
    ∃ (Z : DGModule A) (φ : DGHom L Z) (σ : DGHom N Z), φ.IsQuasiIso ∧ σ.IsQuasiIso := by
  rcases h₁ with ⟨Z₁, φ₁, σ₁, hφ₁, hσ₁⟩
  rcases h₂ with ⟨Z₂, φ₂, σ₂, hφ₂, hσ₂⟩
  obtain ⟨W, τ, ψ, hτ, hht⟩ := left_ore_square φ₂ hσ₁
  have hψ : ψ.IsQuasiIso := by
    intro n
    have hc : (ψ.comp σ₁).cohomologyMap n = (τ.comp φ₂).cohomologyMap n :=
      (hht.cohomologyMap_eq n).symm
    have hbij : Function.Bijective ((ψ.comp σ₁).cohomologyMap n) := by
      rw [hc]
      exact (isQuasiIso_comp hτ hφ₂) n
    exact isQuasiIso_of_comp_right (fun k => by
      have hk := (hht.cohomologyMap_eq k).symm
      rw [hk]
      exact (isQuasiIso_comp hτ hφ₂) k) hσ₁ n
  exact ⟨W, ψ.comp φ₁, τ.comp σ₂, isQuasiIso_comp hψ hφ₁, isQuasiIso_comp hτ hσ₂⟩

end VerdierSection

/-- **Theorem 1.1 (Equivalence of quasi-isomorphism zigzags, Verdier derived isomorphisms, and
two-step cospans).** For any commutative ring `S`, any cohomological dg-`S`-algebra `A`, and any
two dg-`A`-modules `M` and `N`, `DerivedIso M N` holds if and only if `VerdierIso M N` holds in the
Verdier roof localization `D(A) = K(A)[Qis⁻¹]`, and both are equivalent to the existence of a
single two-step quasi-isomorphism cospan `M →[φ] Z ←[σ] N` (with `Cyl(φ)` also validating the
mapping-cylinder projection and inclusion quasi-isomorphisms). -/
theorem derivedIso_iff_verdierIso {S : Type u} [CommRing S] {A : DGAlgebra S}
    (M N : DGModule A) :
    DerivedIso M N ↔ VerdierIso M N := by
  rw [verdierIso_iff_single_qis_cospan]
  constructor
  · intro h
    induction h with
    | rel X Y hXY =>
      rcases hXY with ⟨φ, hφ⟩
      exact ⟨mappingCylinder φ, (cylBack φ).comp φ, cylBack φ,
        isQuasiIso_comp (cylBack_isQuasiIso φ) hφ, cylBack_isQuasiIso φ⟩
    | refl X => exact ⟨X, DGHom.id X, DGHom.id X, isQuasiIso_id X, isQuasiIso_id X⟩
    | symm _ _ _ ih =>
      rcases ih with ⟨Z, φ, σ, hφ, hσ⟩
      exact ⟨Z, σ, φ, hσ, hφ⟩
    | trans _ _ _ _ _ ih₁ ih₂ => exact single_qis_cospan_trans ih₁ ih₂
  · rintro ⟨Z, φ, σ, hφ, hσ⟩
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨φ, hφ⟩)
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨σ, hσ⟩))

/-- Every derived isomorphism `DerivedIso M N` induces an `S`-linear isomorphism
`H^n(M) ≃ₗ[S] H^n(N)` on every cohomology group `n : ℤ`. -/
theorem derivedIso_cohomology_linearEquiv {S : Type u} [CommRing S] {A : DGAlgebra S}
    {M N : DGModule A} (h : DerivedIso M N) (n : ℤ) :
    Nonempty (M.cohomology n ≃ₗ[S] N.cohomology n) := by
  rcases (verdierIso_iff_single_qis_cospan M N).mp ((derivedIso_iff_verdierIso M N).mp h) with
    ⟨Z, φ, σ, hφ, hσ⟩
  exact ⟨(LinearEquiv.ofBijective (φ.cohomologyMap n) (hφ n)).trans
    (LinearEquiv.ofBijective (σ.cohomologyMap n) (hσ n)).symm⟩

/-- Finite basis index of the square-zero bi-generator dg-`S`-algebra
`A_{p,q} = S[x, y] / (x², x y, y²)` (`1` generator in each of degrees `-p`, `0`, `q`, and `0`
elsewhere). -/
inductive BiGenTag (p q : ℕ) : ℤ → Type
  /-- Unit basis element `1` in degree `0`. -/
  | one : BiGenTag p q 0
  /-- Negative-degree square-zero generator `x` in degree `-p`. -/
  | x : BiGenTag p q (-(p : ℤ))
  /-- Positive-degree square-zero generator `y` in degree `q`. -/
  | y : BiGenTag p q (q : ℤ)

/-- Free `S`-module `I → S` indexed by a `Type 0` basis family `I`. -/
def TagMod (S : Type u) (I : Type) : Type u :=
  I → S

/-- Additive commutative group structure on `TagMod S I`. -/
instance instAddCommGroupTagMod (S : Type u) [CommRing S] (I : Type) :
    AddCommGroup (TagMod S I) :=
  Pi.addCommGroup

/-- `S`-module structure on `TagMod S I`. -/
instance instModuleTagMod (S : Type u) [CommRing S] (I : Type) :
    Module S (TagMod S I) :=
  Pi.module I (fun _ => S) S

/-- Multiplication of a homogeneous basis tag `BiGenTag p q i` with an element of
`TagMod S (BiGenTag p q j)`, enforcing `1 · t = t = t · 1` and `x² = x y = y x = y² = 0`. -/
def biGenMulFun (S : Type u) [CommRing S] (p q : ℕ) {i j : ℤ}
    (a : TagMod S (BiGenTag p q i)) (b : TagMod S (BiGenTag p q j)) :
    TagMod S (BiGenTag p q (i + j)) :=
  fun t =>
    (if hi : i = 0 then
      a (castPart hi.symm BiGenTag.one) *
        b (castPart ((congrArg (· + j) hi).trans (zero_add j)) t)
    else 0) +
    (if hj : j = 0 then
      if i = 0 then 0
      else a (castPart ((congrArg (i + ·) hj).trans (add_zero i)) t) *
        b (castPart hj.symm BiGenTag.one)
    else 0)

/-- Right additivity of `biGenMulFun`. -/
theorem biGenMulFun_add_right (S : Type u) [CommRing S] (p q : ℕ) {i j : ℤ}
    (a : TagMod S (BiGenTag p q i)) (b₁ b₂ : TagMod S (BiGenTag p q j)) :
    biGenMulFun S p q a (b₁ + b₂) = biGenMulFun S p q a b₁ + biGenMulFun S p q a b₂ := by
  funext t
  have hadd : ∀ {k : ℤ} (u v : TagMod S (BiGenTag p q k)) (w : BiGenTag p q k),
      (u + v) w = u w + v w := fun _ _ _ => rfl
  rw [hadd]
  unfold biGenMulFun
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · simp only [hi, hj, ↓reduceDIte, ↓reduceIte, hadd, mul_add, add_zero]
  · simp only [hi, hj, ↓reduceDIte, hadd, mul_add, add_zero]
  · simp only [hi, hj, ↓reduceDIte, if_false, hadd, mul_add, zero_add]
  · simp only [hi, hj, ↓reduceDIte, add_zero]

/-- Right `S`-linearity of `biGenMulFun`. -/
theorem biGenMulFun_smul_right (S : Type u) [CommRing S] (p q : ℕ) {i j : ℤ}
    (a : TagMod S (BiGenTag p q i)) (s : S) (b : TagMod S (BiGenTag p q j)) :
    biGenMulFun S p q a (s • b) = s • biGenMulFun S p q a b := by
  funext t
  have hsm : ∀ {k : ℤ} (u : TagMod S (BiGenTag p q k)) (w : BiGenTag p q k),
      (s • u) w = s * u w := fun _ _ => rfl
  rw [hsm]
  unfold biGenMulFun
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · simp only [hi, hj, ↓reduceDIte, ↓reduceIte, hsm, add_zero, mul_left_comm]
  · simp only [hi, hj, ↓reduceDIte, hsm, add_zero, mul_left_comm]
  · simp only [hi, hj, ↓reduceDIte, if_false, hsm, zero_add, mul_left_comm]
  · simp only [hi, hj, ↓reduceDIte, add_zero, mul_zero]

/-- Left additivity of `biGenMulFun`. -/
theorem biGenMulFun_add_left (S : Type u) [CommRing S] (p q : ℕ) {i j : ℤ}
    (a₁ a₂ : TagMod S (BiGenTag p q i)) (b : TagMod S (BiGenTag p q j)) :
    biGenMulFun S p q (a₁ + a₂) b = biGenMulFun S p q a₁ b + biGenMulFun S p q a₂ b := by
  funext t
  have hadd : ∀ {k : ℤ} (u v : TagMod S (BiGenTag p q k)) (w : BiGenTag p q k),
      (u + v) w = u w + v w := fun _ _ _ => rfl
  rw [hadd]
  unfold biGenMulFun
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · simp only [hi, hj, ↓reduceDIte, ↓reduceIte, hadd, add_mul, add_zero]
  · simp only [hi, hj, ↓reduceDIte, hadd, add_mul, add_zero]
  · simp only [hi, hj, ↓reduceDIte, if_false, hadd, add_mul, zero_add]
  · simp only [hi, hj, ↓reduceDIte, add_zero]

/-- Left `S`-linearity of `biGenMulFun`. -/
theorem biGenMulFun_smul_left (S : Type u) [CommRing S] (p q : ℕ) {i j : ℤ}
    (s : S) (a : TagMod S (BiGenTag p q i)) (b : TagMod S (BiGenTag p q j)) :
    biGenMulFun S p q (s • a) b = s • biGenMulFun S p q a b := by
  funext t
  have hsm : ∀ {k : ℤ} (u : TagMod S (BiGenTag p q k)) (w : BiGenTag p q k),
      (s • u) w = s * u w := fun _ _ => rfl
  rw [hsm]
  unfold biGenMulFun
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · simp only [hi, hj, ↓reduceDIte, ↓reduceIte, hsm, add_zero, mul_assoc]
  · simp only [hi, hj, ↓reduceDIte, hsm, add_zero, mul_assoc]
  · simp only [hi, hj, ↓reduceDIte, if_false, hsm, zero_add, mul_assoc]
  · simp only [hi, hj, ↓reduceDIte, add_zero, mul_zero]

/-- `S`-bilinear multiplication map for `biGenDGAlg S p q`. -/
def biGenMul (S : Type u) [CommRing S] (p q : ℕ) {i j : ℤ} :
    TagMod S (BiGenTag p q i) →ₗ[S] TagMod S (BiGenTag p q j) →ₗ[S]
      TagMod S (BiGenTag p q (i + j)) where
  toFun a :=
    { toFun := fun b => biGenMulFun S p q a b
      map_add' := biGenMulFun_add_right S p q a
      map_smul' := biGenMulFun_smul_right S p q a }
  map_add' a₁ a₂ := LinearMap.ext (biGenMulFun_add_left S p q a₁ a₂)
  map_smul' s a := LinearMap.ext (biGenMulFun_smul_left S p q s a)

/-- Left unit law for `biGenMul`. -/
theorem biGenMul_one_mul (S : Type u) [CommRing S] (p q : ℕ) {n : ℤ}
    (a : TagMod S (BiGenTag p q n)) :
    castPart (P := fun k => TagMod S (BiGenTag p q k)) (zero_add n)
      (biGenMul S p q (fun _ => (1 : S)) a) = a := by
  funext t
  have h1 : ∀ {k m : ℤ} (e : k = m) (v : TagMod S (BiGenTag p q k)) (u : BiGenTag p q m),
      (castPart (P := fun l => TagMod S (BiGenTag p q l)) e v) u = v (castPart e.symm u) := by
    intro k m e v u; cases e; rfl
  rw [h1]
  change biGenMulFun S p q (fun _ => (1 : S)) a (castPart (zero_add n).symm t) = a t
  unfold biGenMulFun
  simp only [↓reduceDIte, one_mul, castPart_trans, castPart_rfl]
  by_cases hn : n = 0
  · simp only [hn, ↓reduceDIte, ↓reduceIte, add_zero]
  · simp only [hn, ↓reduceDIte, add_zero]

/-- Right unit law for `biGenMul`. -/
theorem biGenMul_mul_one (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {n : ℤ}
    (a : TagMod S (BiGenTag p q n)) :
    castPart (P := fun k => TagMod S (BiGenTag p q k)) (add_zero n)
      (biGenMul S p q a (fun _ => (1 : S))) = a := by
  funext t
  have h1 : ∀ {k m : ℤ} (e : k = m) (v : TagMod S (BiGenTag p q k)) (u : BiGenTag p q m),
      (castPart (P := fun l => TagMod S (BiGenTag p q l)) e v) u = v (castPart e.symm u) := by
    intro k m e v u; cases e; rfl
  rw [h1]
  change biGenMulFun S p q a (fun _ => (1 : S)) (castPart (add_zero n).symm t) = a t
  unfold biGenMulFun
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceDIte, ↓reduceIte, add_zero, mul_one, castPart_rfl]
    have ht : t = BiGenTag.one := by
      have : ∀ (m : ℤ) (v : BiGenTag p q m) (hm : m = 0), castPart hm v = BiGenTag.one := by
        intro m v hm
        cases v with
        | one => cases hm; rfl
        | x => omega
        | y => omega
      exact this 0 t rfl
    rw [ht]
  · simp only [hn, ↓reduceDIte, if_false, zero_add, mul_one, castPart_trans, castPart_rfl]

/-- Associativity law for `biGenMul` when `p ≥ 1` and `q ≥ 1`. -/
theorem biGenMul_assoc (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {i j k : ℤ} (a : TagMod S (BiGenTag p q i)) (b : TagMod S (BiGenTag p q j))
    (c : TagMod S (BiGenTag p q k)) :
    castPart (P := fun l => TagMod S (BiGenTag p q l)) (add_assoc i j k)
      (biGenMul S p q (biGenMul S p q a b) c) =
    biGenMul S p q a (biGenMul S p q b c) := by
  have htag0 : ∀ u : BiGenTag p q 0, u = BiGenTag.one := fun u => by
    have : ∀ (m : ℤ) (v : BiGenTag p q m) (hm : m = 0), castPart hm v = BiGenTag.one := by
      intro m v hm
      cases v with
      | one => cases hm; rfl
      | x => omega
      | y => omega
    exact this 0 u rfl
  have h1 : ∀ {l m : ℤ} (e : l = m) (v : TagMod S (BiGenTag p q l)) (u : BiGenTag p q m),
      (castPart (P := fun r => TagMod S (BiGenTag p q r)) e v) u = v (castPart e.symm u) := by
    intro l m e v u; cases e; rfl
  have hl0 : ∀ {m : ℤ} (x : TagMod S (BiGenTag p q 0)) (y : TagMod S (BiGenTag p q m))
      (u : BiGenTag p q (0 + m)),
      biGenMul S p q x y u = x BiGenTag.one * y (castPart (zero_add m) u) := fun {m} x y u => by
    change biGenMulFun S p q x y u = _
    unfold biGenMulFun
    by_cases hm : m = 0
    · rw [dif_pos rfl, dif_pos hm, if_pos rfl, add_zero]; rfl
    · rw [dif_pos rfl, dif_neg hm, add_zero]; rfl
  have hr0 : ∀ {l : ℤ} (x : TagMod S (BiGenTag p q l)) (y : TagMod S (BiGenTag p q 0))
      (u : BiGenTag p q (l + 0)),
      biGenMul S p q x y u = x (castPart (add_zero l) u) * y BiGenTag.one := fun {l} x y u => by
    by_cases hl : l = 0
    · subst hl
      rw [hl0, htag0 (castPart (zero_add 0) u)]
    · change biGenMulFun S p q x y u = _
      unfold biGenMulFun
      rw [dif_neg hl, dif_pos rfl, if_neg hl, zero_add]; rfl
  have h00 : ∀ {l m : ℤ} (hl : l ≠ 0) (hm : m ≠ 0) (x : TagMod S (BiGenTag p q l))
      (y : TagMod S (BiGenTag p q m)) (u : BiGenTag p q (l + m)),
      biGenMul S p q x y u = 0 := fun hl hm x y u => by
    change biGenMulFun S p q x y u = 0
    unfold biGenMulFun
    rw [dif_neg hl, dif_neg hm, add_zero]
  funext t
  rw [h1]
  by_cases hi : i = 0
  · subst hi
    rw [hl0]
    by_cases hj : j = 0
    · subst hj
      have hcast : ∀ (u : BiGenTag p q (0 + 0 + k)),
          biGenMul S p q (biGenMul S p q a b) c u =
            (a BiGenTag.one * b BiGenTag.one) * c (castPart (by omega) u) := fun u => by
        change biGenMulFun S p q _ c u = _
        unfold biGenMulFun
        have h0 : (0 : ℤ) + 0 = 0 := rfl
        by_cases hk : k = 0
        · rw [dif_pos h0, dif_pos hk, if_pos h0, add_zero, hl0,
            htag0 (castPart (zero_add 0) (castPart h0.symm BiGenTag.one))]
        · rw [dif_pos h0, dif_neg hk, add_zero, hl0,
            htag0 (castPart (zero_add 0) (castPart h0.symm BiGenTag.one))]
      rw [hcast, hl0, castPart_trans, mul_assoc]
    · by_cases hk : k = 0
      · subst hk
        rw [hr0, hl0, hr0, castPart_trans, castPart_trans, castPart_trans, mul_assoc]
      · rw [h00 (by omega) hk, h00 hj hk, mul_zero]
  · by_cases hj : j = 0
    · subst hj
      by_cases hk : k = 0
      · subst hk
        rw [hr0, hr0, hr0, hl0, htag0 (castPart (zero_add 0) BiGenTag.one),
          castPart_trans, castPart_trans, mul_assoc]
      · rw [h00 (by omega) hk, h00 hi (by omega)]
    · by_cases hk : k = 0
      · subst hk
        rw [hr0, h00 hi hj, h00 hi (by omega), zero_mul]
      · have hlhs : biGenMul S p q (biGenMul S p q a b) c (castPart (add_assoc i j k).symm t) =
            0 := by
          by_cases hij : i + j = 0
          · change biGenMulFun S p q _ c _ = 0
            unfold biGenMulFun
            rw [dif_pos hij, dif_neg hk, add_zero, h00 hi hj, zero_mul]
          · exact h00 hij hk _ _ _
        have hrhs : biGenMul S p q a (biGenMul S p q b c) t = 0 := by
          by_cases hjk : j + k = 0
          · change biGenMulFun S p q a _ t = 0
            unfold biGenMulFun
            rw [dif_neg hi, dif_pos hjk, if_neg hi, zero_add, h00 hj hk, mul_zero]
          · exact h00 hi hjk _ _ _
        rw [hlhs, hrhs]

/-- Graded Leibniz identity for the zero differential on `biGenMul`. -/
theorem biGenMul_leibniz (S : Type u) [CommRing S] (p q : ℕ) {i j : ℤ}
    (a : TagMod S (BiGenTag p q i)) (b : TagMod S (BiGenTag p q j)) :
    (0 : TagMod S (BiGenTag p q (i + j)) →ₗ[S] TagMod S (BiGenTag p q (i + j + 1)))
      (biGenMul S p q a b) =
      castPart (P := fun r => TagMod S (BiGenTag p q r)) (add_right_comm i 1 j)
        (biGenMul S p q ((0 : TagMod S (BiGenTag p q i) →ₗ[S] TagMod S (BiGenTag p q (i + 1))) a)
          b) +
      koszulSign i • castPart (P := fun r => TagMod S (BiGenTag p q r)) (add_assoc i j 1).symm
        (biGenMul S p q a
          ((0 : TagMod S (BiGenTag p q j) →ₗ[S] TagMod S (BiGenTag p q (j + 1))) b)) := by
  simp only [LinearMap.zero_apply, map_zero, castPart_zero, smul_zero, add_zero]

/-- The bounded, total-rank-`3`, square-zero graded-commutative cohomological dg-`S`-algebra
`A_{p,q} = S[x, y] / (x², x y, y²)` with `deg x = -p`, `deg y = q`, and zero differential
(for `p ≥ 1` and `q ≥ 1`). -/
def biGenDGAlg (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) : DGAlgebra S where
  part n := TagMod S (BiGenTag p q n)
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  d _ := 0
  d_sq _ _ := rfl
  one := fun _ => 1
  d_one := rfl
  mul := biGenMul S p q
  one_mul := biGenMul_one_mul S p q
  mul_one := biGenMul_mul_one S hp hq
  mul_assoc := biGenMul_assoc S hp hq
  leibniz := biGenMul_leibniz S p q

/-- Negative-degree generator `x ∈ (A_{p,q})^{-p}`. -/
def biGenX (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (biGenDGAlg S hp hq).part (-(p : ℤ)) :=
  fun _ => 1

/-- Positive-degree generator `y ∈ (A_{p,q})^q`. -/
def biGenY (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (biGenDGAlg S hp hq).part (q : ℤ) :=
  fun _ => 1

/-- Structural properties of `A_{p,q} = biGenDGAlg S hp hq`: it is supported in `[-p, q]` (hence
bounded), degreewise finitely generated `S`-free (of rank `1` in degrees `-p, 0, q` and `0`
elsewhere, hence total `S`-rank `3`), connected in degree `0` (`A^0 = S · 1`), strictly
graded-commutative, and un-signed strictly commutative (`b · a = a · b` for all degrees). -/
theorem biGenDGAlg_properties (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (biGenDGAlg S hp hq).SupportedIn (-(p : ℤ)) (q : ℤ) ∧
    (biGenDGAlg S hp hq).IsBounded ∧
    (biGenDGAlg S hp hq).IsDegreewiseFree ∧
    (biGenDGAlg S hp hq).IsDegreewiseFiniteFree ∧
    (biGenDGAlg S hp hq).HasScalarDegreeZero ∧
    (biGenDGAlg S hp hq).IsGradedCommutative ∧
    (biGenDGAlg S hp hq).IsStrictlyCommutative := by
  have h1 : ∀ {k m : ℤ} (e : k = m) (v : TagMod S (BiGenTag p q k)) (u : BiGenTag p q m),
      (castPart (P := fun l => TagMod S (BiGenTag p q l)) e v) u = v (castPart e.symm u) := by
    intro k m e v u; cases e; rfl
  have hsupp : (biGenDGAlg S hp hq).SupportedIn (-(p : ℤ)) (q : ℤ) := by
    intro n hn
    refine ⟨fun u v => funext fun t => ?_⟩
    cases t <;> omega
  have hfinfree : (biGenDGAlg S hp hq).IsDegreewiseFiniteFree := by
    have hunit : ∀ {I : Type} (i₀ : I), (∀ t : I, t = i₀) →
        Module.Free S (TagMod S I) ∧ Module.Finite S (TagMod S I) := by
      intro I i₀ huniq
      let e : TagMod S I ≃ₗ[S] S :=
        { toFun := fun f => f i₀
          invFun := fun s _ => s
          left_inv := fun f => funext fun t => by rw [huniq t]
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩
    intro n
    by_cases h0 : n = 0
    · subst h0
      refine hunit BiGenTag.one fun t => ?_
      have : ∀ (m : ℤ) (v : BiGenTag p q m) (hm : m = 0), castPart hm v = BiGenTag.one := by
        intro m v hm; cases v <;> first | (cases hm; rfl) | omega
      exact this 0 t rfl
    · by_cases hpn : n = -(p : ℤ)
      · subst hpn
        refine hunit BiGenTag.x fun t => ?_
        have : ∀ (m : ℤ) (v : BiGenTag p q m) (hm : m = -(p : ℤ)), castPart hm v = BiGenTag.x := by
          intro m v hm; cases v <;> first | (cases hm; rfl) | omega
        exact this _ t rfl
      · by_cases hqn : n = (q : ℤ)
        · subst hqn
          refine hunit BiGenTag.y fun t => ?_
          have : ∀ (m : ℤ) (v : BiGenTag p q m) (hm : m = (q : ℤ)),
              castPart hm v = BiGenTag.y := by
            intro m v hm; cases v <;> first | (cases hm; rfl) | omega
          exact this _ t rfl
        · have : IsEmpty (BiGenTag p q n) := ⟨fun t => by cases t <;> omega⟩
          exact ⟨Module.Free.pi S _, Module.Finite.pi⟩
  have hsc0 : (biGenDGAlg S hp hq).HasScalarDegreeZero := fun a => by
    refine ⟨a BiGenTag.one, funext fun t => ?_⟩
    have ht : t = BiGenTag.one := by
      have : ∀ (m : ℤ) (v : BiGenTag p q m) (hm : m = 0), castPart hm v = BiGenTag.one := by
        intro m v hm; cases v <;> first | (cases hm; rfl) | omega
      exact this 0 t rfl
    rw [ht]
    exact mul_one (a BiGenTag.one)
  have hcomm : (biGenDGAlg S hp hq).IsStrictlyCommutative := by
    intro i j a b
    funext t
    change biGenMulFun S p q b a t =
      (castPart (P := fun l => TagMod S (BiGenTag p q l)) (add_comm i j) (biGenMulFun S p q a b)) t
    rw [h1]
    unfold biGenMulFun
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst hi; subst hj
      have ht : t = BiGenTag.one := by
        have : ∀ (m : ℤ) (v : BiGenTag p q m) (hm : m = 0), castPart hm v = BiGenTag.one := by
          intro m v hm; cases v <;> first | (cases hm; rfl) | omega
        exact this 0 t rfl
      simp only [↓reduceDIte, ↓reduceIte, add_zero, castPart_rfl, ht]
      exact mul_comm (b BiGenTag.one) (a BiGenTag.one)
    · subst hi
      simp only [hj, ↓reduceDIte, zero_add, add_zero, castPart_trans, castPart_rfl]
      exact mul_comm (b (castPart (add_zero j) t)) (a BiGenTag.one)
    · subst hj
      simp only [hi, ↓reduceDIte, zero_add, add_zero, castPart_trans, castPart_rfl]
      exact mul_comm (b BiGenTag.one) (a (castPart (zero_add i) t))
    · simp only [hi, hj, ↓reduceDIte, add_zero]
  have hgcomm : (biGenDGAlg S hp hq).IsGradedCommutative := by
    refine ⟨fun {i j} a b => ?_, fun {i} hi a => ?_⟩
    · by_cases hi : i = 0
      · subst hi
        simp only [Int.natAbs_zero, zero_mul, pow_zero, one_zsmul]
        exact hcomm a b
      · by_cases hj : j = 0
        · subst hj
          simp only [Int.natAbs_zero, mul_zero, pow_zero, one_zsmul]
          exact hcomm a b
        · have hba : (biGenDGAlg S hp hq).mul b a = 0 := by
            funext t; change biGenMulFun S p q b a t = 0
            unfold biGenMulFun; simp only [hi, hj, ↓reduceDIte, add_zero]
          have hab : (biGenDGAlg S hp hq).mul a b = 0 := by
            funext t; change biGenMulFun S p q a b t = 0
            unfold biGenMulFun; simp only [hi, hj, ↓reduceDIte, add_zero]
          rw [hba, hab, castPart_zero, smul_zero]
    · have hi0 : i ≠ 0 := by rintro rfl; rcases hi with ⟨k, hk⟩; omega
      funext t
      change biGenMulFun S p q a a t = 0
      unfold biGenMulFun
      simp only [hi0, ↓reduceDIte, add_zero]
  exact ⟨hsupp, ⟨-(p : ℤ), (q : ℤ), hsupp⟩, fun n => (hfinfree n).1, hfinfree, hsc0, hgcomm, hcomm⟩

/-- Higher `(x^{r(q-1)}, y^{r(p+1)})`-Massey cochain system on a left dg-`A`-module `X` attached to
homogeneous elements `x ∈ A^{-p}` and `y ∈ A^q` (`t = p + 1`, `s = q - 1`): a cocycle
`z ∈ Z^{-1}(X)` representing `ξ ∈ H^{-1}(X)`, a descending `x`-chain `α_k ∈ X^{-(k+1)t - 1}`
(`0 ≤ k < r s`) with `d(α_0) = x · z` and `d(α_{k+1}) = x · α_k`, and an ascending `y`-chain
`β_j ∈ X^{-r s t + (j+1) s - 1}` (`0 ≤ j < r t - 1`) with `d(β_0) = y · α_{r s - 1}`,
`d(β_{j+1}) = y · β_j`, and `[y · β_{r t - 2}] = η` in `H^0(X)`. -/
def MasseyChain {S : Type u} [CommRing S] {A : DGAlgebra S} (p q : ℕ)
    (x : A.part (-(p : ℤ))) (y : A.part (q : ℤ)) (X : DGModule A) (r : ℕ)
    (ξ : X.cohomology (-1)) (η : X.cohomology 0) : Prop :=
  let t : ℤ := (p : ℤ) + 1
  let s : ℤ := (q : ℤ) - 1
  let adeg : ℕ → ℤ := fun k => -(((k : ℤ) + 1) * t) - 1
  let bdeg : ℕ → ℤ := fun j => -((r : ℤ) * s * t) + ((j : ℤ) + 1) * s - 1
  ∃ (z : X.cocycles (-1))
    (α : ∀ k : ℕ, X.part (adeg k))
    (β : ∀ j : ℕ, X.part (bdeg j)),
    X.cohMk z = ξ ∧
    (∃ e₀ : adeg 0 + 1 = -(p : ℤ) + (-1),
      castPart (P := X.part) e₀ (X.d (adeg 0) (α 0)) = X.act x z.1) ∧
    (∀ k : ℕ, k + 1 < r * (q - 1) →
      ∃ e : adeg (k + 1) + 1 = -(p : ℤ) + adeg k,
        castPart (P := X.part) e (X.d (adeg (k + 1)) (α (k + 1))) = X.act x (α k)) ∧
    (∃ e₁ : bdeg 0 + 1 = (q : ℤ) + adeg (r * (q - 1) - 1),
      castPart (P := X.part) e₁ (X.d (bdeg 0) (β 0)) = X.act y (α (r * (q - 1) - 1))) ∧
    (∀ j : ℕ, j + 1 < r * (p + 1) - 1 →
      ∃ e : bdeg (j + 1) + 1 = (q : ℤ) + bdeg j,
        castPart (P := X.part) e (X.d (bdeg (j + 1)) (β (j + 1))) = X.act y (β j)) ∧
    (∃ (etop : (q : ℤ) + bdeg (r * (p + 1) - 2) = 0)
        (hz : castPart (P := X.part) etop (X.act y (β (r * (p + 1) - 2))) ∈ X.cocycles 0),
      X.cohMk ⟨castPart (P := X.part) etop (X.act y (β (r * (p + 1) - 2))), hz⟩ = η)

/-- Higher `(x^{r(q-1)}, y^{r(p+1)})`-Massey relation `MasseyRel S hp hq X r ξ η` between
`ξ ∈ H^{-1}(X)` and `η ∈ H^0(X)` for a left dg-`A_{p,q}`-module `X` (with `p ≥ 1`, `q ≥ 1`,
`r ≥ 1`), specializing `MasseyChain` to the canonical generators `x ∈ A_{p,q}^{-p}` and
`y ∈ A_{p,q}^q`. -/
def MasseyRel (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (X : DGModule (biGenDGAlg S hp hq)) (r : ℕ)
    (ξ : X.cohomology (-1)) (η : X.cohomology 0) : Prop :=
  MasseyChain p q (biGenX S hp hq) (biGenY S hp hq) X r ξ η

/-- A dg-`A`-module `X` has cohomology concentrated in the two adjacent degrees `{-1, 0}`. -/
def HasTwoTermCohomology {S : Type u} [CommRing S] {A : DGAlgebra S} (X : DGModule A) : Prop :=
  ∀ n : ℤ, n ≠ -1 → n ≠ 0 → Subsingleton (X.cohomology n)

section MasseyProofs

private theorem sqZero_act {S : Type u} [CommRing S] {A : DGAlgebra S} (X : DGModule A)
    {i j k : ℤ} {a : A.part i} {b : A.part j} (hab : A.mul a b = 0) (m : X.part k) :
    X.act a (X.act b m) = 0 :=
  castPart_inj (add_assoc i j k).symm (by
    rw [← X.mul_act, hab, map_zero, LinearMap.zero_apply, castPart_zero])

private theorem cocycle_d_act {S : Type u} [CommRing S] {A : DGAlgebra S} (X : DGModule A)
    {i j : ℤ} {a : A.part i} (hda : A.d i a = 0) (m : X.part j) :
    X.d (i + j) (X.act a m) =
      koszulSign i • castPart (add_assoc i j 1).symm (X.act a (X.d j m)) := by
  have hl := X.leibniz a m
  rw [hda, map_zero, LinearMap.zero_apply, castPart_zero, zero_add] at hl
  exact hl

private theorem cocycle_act_d {S : Type u} [CommRing S] {A : DGAlgebra S} (X : DGModule A)
    {i j : ℤ} {a : A.part i} (hda : A.d i a = 0) (m : X.part j) :
    X.act a (X.d j m) =
      koszulSign i • castPart (add_assoc i j 1) (X.d (i + j) (X.act a m)) := by
  rw [cocycle_d_act X hda m, castPart_zsmul, castPart_trans, castPart_rfl, smul_smul,
    koszulSign_sq, one_zsmul]

private theorem biGen_square_zero {S : Type u} [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {i j : ℤ} (hi : i ≠ 0) (hj : j ≠ 0) (a : (biGenDGAlg S hp hq).part i)
    (b : (biGenDGAlg S hp hq).part j) :
    (biGenDGAlg S hp hq).mul a b = 0 := by
  funext t
  change biGenMulFun S p q a b t = 0
  unfold biGenMulFun
  simp only [hi, hj, ↓reduceDIte, add_zero]

private theorem vanish_step {S : Type u} [CommRing S] {A : DGAlgebra S}
    {X : DGModule A} (hX : HasTwoTermCohomology X)
    {i m n : ℤ} {a : A.part i} (hda : A.d i a = 0)
    (hm : m ≤ -2) (e : m + 1 = i + n)
    (cur : X.part m) (prev : X.part (n - 1))
    (hcur : castPart e (X.d m cur) = X.act a (X.prevDiff n prev)) :
    ∃ u : X.part (m - 1),
      cur = koszulSign i • castPart (by omega : i + (n - 1) = m) (X.act a prev) +
        X.prevDiff m u := by
  let corr : X.part m := koszulSign i • castPart (by omega : i + (n - 1) = m) (X.act a prev)
  have hdcorr : castPart e (X.d m corr) = X.act a (X.prevDiff n prev) := by
    dsimp only [corr]
    rw [map_zsmul, d_castPart, cocycle_d_act X hda prev, castPart_zsmul, castPart_trans,
      castPart_zsmul, smul_smul, koszulSign_sq, one_zsmul, prevDiff_eq, act_castPart_right,
      castPart_trans]
  have hdiff : X.d m (cur - corr) = 0 :=
    castPart_inj e (by rw [map_sub, castPart_sub, hcur, hdcorr, sub_self, castPart_zero])
  obtain ⟨u, hu⟩ :=
    (cohomology_subsingleton_iff X m).mp (hX m (by omega) (by omega)) _ hdiff
  exact ⟨u, eq_add_of_sub_eq' hu.symm⟩

private theorem vanish_chain_zero {S : Type u} [CommRing S] {A : DGAlgebra S}
    {p q : ℕ} (hq : 2 ≤ q) {x : A.part (-(p : ℤ))} {y : A.part (q : ℤ)}
    (hdx : A.d _ x = 0) (hdy : A.d _ y = 0)
    (hxx : A.mul x x = 0) (hyx : A.mul y x = 0) (hyy : A.mul y y = 0)
    {X : DGModule A} (hX : HasTwoTermCohomology X)
    {r : ℕ} (hr : 1 ≤ r) (hrt : 2 ≤ r * (p + 1))
    (z : X.part (-1)) (hz0 : z ∈ X.coboundaries (-1))
    (α : ∀ k : ℕ, X.part (-(((k : ℤ) + 1) * ((p : ℤ) + 1)) - 1))
    (β : ∀ j : ℕ, X.part (-((r : ℤ) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
      ((j : ℤ) + 1) * ((q : ℤ) - 1) - 1))
    (hα0 : let adeg : ℕ → ℤ := fun m => -(((m : ℤ) + 1) * ((p : ℤ) + 1)) - 1
      ∀ e₀ : adeg 0 + 1 = -(p : ℤ) + (-1),
        castPart (P := X.part) e₀ (X.d (adeg 0) (α 0)) = X.act x z)
    (hα : ∀ k : ℕ, k + 1 < r * (q - 1) →
      let adeg : ℕ → ℤ := fun m => -(((m : ℤ) + 1) * ((p : ℤ) + 1)) - 1
      ∀ e : adeg (k + 1) + 1 = -(p : ℤ) + adeg k,
        castPart (P := X.part) e (X.d (adeg (k + 1)) (α (k + 1))) = X.act x (α k))
    (hβ0 : let adeg : ℕ → ℤ := fun m => -(((m : ℤ) + 1) * ((p : ℤ) + 1)) - 1
      let bdeg : ℕ → ℤ := fun m =>
        -((r : ℤ) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) + ((m : ℤ) + 1) * ((q : ℤ) - 1) - 1
      ∀ e₁ : bdeg 0 + 1 = (q : ℤ) + adeg (r * (q - 1) - 1),
        castPart (P := X.part) e₁ (X.d (bdeg 0) (β 0)) = X.act y (α (r * (q - 1) - 1)))
    (hβ : ∀ j : ℕ, j + 1 < r * (p + 1) - 1 →
      let bdeg : ℕ → ℤ := fun m =>
        -((r : ℤ) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) + ((m : ℤ) + 1) * ((q : ℤ) - 1) - 1
      ∀ e : bdeg (j + 1) + 1 = (q : ℤ) + bdeg j,
        castPart (P := X.part) e (X.d (bdeg (j + 1)) (β (j + 1))) = X.act y (β j)) :
    let bdeg : ℕ → ℤ := fun m =>
      -((r : ℤ) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) + ((m : ℤ) + 1) * ((q : ℤ) - 1) - 1
    ∀ etop : (q : ℤ) + bdeg (r * (p + 1) - 2) = 0,
      castPart (P := X.part) etop (X.act y (β (r * (p + 1) - 2))) ∈ X.coboundaries 0 := by
  have hα_ind : ∀ k : ℕ, k < r * (q - 1) →
      ∃ (u : X.part (-(((k : ℤ) + 1) * ((p : ℤ) + 1)) - 1 - 1))
        (prev : X.part (-((k : ℤ) * ((p : ℤ) + 1)) - 1 - 1)),
        α k = koszulSign (-(p : ℤ)) •
          castPart (by ring) (X.act x prev) + X.prevDiff _ u := fun k hk => by
    induction k with
    | zero =>
      rcases hz0 with ⟨w₀, hw₀⟩
      have he₀ : -(((0 : ℤ) + 1) * ((p : ℤ) + 1)) - 1 + 1 = -(p : ℤ) + (-1) := by ring
      have hc : castPart he₀ (X.d _ (α 0)) = X.act x (X.prevDiff (-1) w₀) := by
        rw [hw₀]; exact hα0 he₀
      obtain ⟨u, hu⟩ := vanish_step hX hdx (by nlinarith) he₀ (α 0) w₀ hc
      exact ⟨u, castPart (by ring) w₀, by rw [act_castPart_right, castPart_trans]; exact hu⟩
    | succ k ih =>
      obtain ⟨u_prev, prev₀, hprev⟩ := ih (by omega)
      have he : -((((k + 1 : ℕ) : ℤ) + 1) * ((p : ℤ) + 1)) - 1 + 1 =
          -(p : ℤ) + (-(((k : ℤ) + 1) * ((p : ℤ) + 1)) - 1) := by push_cast; ring
      have hc : castPart he (X.d _ (α (k + 1))) = X.act x (X.prevDiff _ u_prev) := by
        rw [hα k hk, hprev, map_add, map_zsmul, act_castPart_right,
          sqZero_act X hxx prev₀, castPart_zero, smul_zero, zero_add]
      obtain ⟨u, hu⟩ := vanish_step hX hdx (by push_cast; nlinarith) he (α (k + 1)) u_prev hc
      exact ⟨u, castPart (by push_cast; ring) u_prev, by
        rw [act_castPart_right, castPart_trans]; exact hu⟩
  have hrs_pos : 1 ≤ r * (q - 1) := Nat.mul_pos hr (by omega)
  obtain ⟨u_last, prev_last, hα_last⟩ := hα_ind (r * (q - 1) - 1) (by omega)
  have hβ_ind : ∀ j : ℕ, j < r * (p + 1) - 1 →
      ∃ (v : X.part (-(↑r * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
          ((j : ℤ) + 1) * ((q : ℤ) - 1) - 1 - 1))
        (k_p : ℤ) (w_p : X.part k_p)
        (ew : (q : ℤ) + k_p = -(↑r * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
          ((j : ℤ) + 1) * ((q : ℤ) - 1) - 1),
        β j = koszulSign (q : ℤ) • castPart ew (X.act y w_p) + X.prevDiff _ v := fun j hj => by
    induction j with
    | zero =>
      have hsub : (((r * (q - 1) - 1 : ℕ) : ℤ) + 1) = (r : ℤ) * ((q : ℤ) - 1) := by
        rw [Int.ofNat_sub hrs_pos, Nat.cast_mul, Int.ofNat_sub (by omega : 1 ≤ q)]; ring
      have he₁ : -(↑r * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
          ((0 : ℤ) + 1) * ((q : ℤ) - 1) - 1 + 1 =
          (q : ℤ) + (-((((r * (q - 1) - 1 : ℕ) : ℤ) + 1) * ((p : ℤ) + 1)) - 1) := by
        rw [hsub]; ring
      have hc : castPart he₁ (X.d _ (β 0)) = X.act y (X.prevDiff _ u_last) :=
        (hβ0 he₁).trans (by
          rw [hα_last, map_add, map_zsmul, act_castPart_right,
            sqZero_act X hyx prev_last, castPart_zero, smul_zero, zero_add])
      have hdeg : -(↑r * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
          ((0 : ℤ) + 1) * ((q : ℤ) - 1) - 1 ≤ -2 := by
        nlinarith [show (1 : ℤ) ≤ (q : ℤ) - 1 by omega,
          show (2 : ℤ) ≤ (r : ℤ) * ((p : ℤ) + 1) by exact_mod_cast hrt]
      obtain ⟨v, hv⟩ := vanish_step hX hdy hdeg he₁ (β 0) u_last hc
      exact ⟨v, _, u_last, by rw [hsub]; ring, hv⟩
    | succ j ih =>
      obtain ⟨v_prev, k_p, w_p, ew, hprev⟩ := ih (by omega)
      have he : -(↑r * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
          ((((j + 1 : ℕ) : ℤ) + 1) * ((q : ℤ) - 1)) - 1 + 1 =
          (q : ℤ) + (-(↑r * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
            ((j : ℤ) + 1) * ((q : ℤ) - 1) - 1) := by push_cast; ring
      have hc : castPart he (X.d _ (β (j + 1))) = X.act y (X.prevDiff _ v_prev) :=
        (hβ j hj he).trans (by
          rw [hprev, map_add, map_zsmul, act_castPart_right,
            sqZero_act X hyy w_p, castPart_zero, smul_zero, zero_add])
      have hdeg : -(↑r * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
          ((((j + 1 : ℕ) : ℤ) + 1) * ((q : ℤ) - 1)) - 1 ≤ -2 := by
        have h1 := Int.ofNat_le.mpr (show j + 2 ≤ r * (p + 1) - 1 by omega)
        rw [Int.ofNat_sub (show 1 ≤ r * (p + 1) by omega)] at h1; push_cast at h1
        have : ((((j + 1 : ℕ) : ℤ) + 1) - (r : ℤ) * ((p : ℤ) + 1)) ≤ -1 := by push_cast; linarith
        nlinarith [show (1 : ℤ) ≤ (q : ℤ) - 1 by omega]
      obtain ⟨v, hv⟩ := vanish_step hX hdy hdeg he (β (j + 1)) v_prev hc
      exact ⟨v, _, v_prev, by push_cast; ring, hv⟩
  intro _ etop
  have _ : (q : ℤ) + (-((r : ℤ) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
      (((r * (p + 1) - 2 : ℕ) : ℤ) + 1) * ((q : ℤ) - 1) - 1) = 0 := etop
  obtain ⟨v_top, k_p, w_p, ew, htop⟩ := hβ_ind (r * (p + 1) - 2) (by omega)
  rw [htop, map_add, map_zsmul, act_castPart_right, sqZero_act X hyy w_p,
    castPart_zero, smul_zero, zero_add, prevDiff_eq, act_castPart_right,
    cocycle_act_d X hdy v_top]
  refine ⟨koszulSign (q : ℤ) • castPart (by omega) (X.act y v_top), ?_⟩
  rw [map_zsmul, prevDiff_eq, d_castPart, castPart_trans, castPart_trans, castPart_zsmul,
    castPart_trans]

private theorem masseyChain_unique {S : Type u} [CommRing S] {A : DGAlgebra S}
    {p q : ℕ} (hq : 2 ≤ q) {x : A.part (-(p : ℤ))} {y : A.part (q : ℤ)}
    (hdx : A.d _ x = 0) (hdy : A.d _ y = 0)
    (hxx : A.mul x x = 0) (hyx : A.mul y x = 0) (hyy : A.mul y y = 0)
    {X : DGModule A} (hX : HasTwoTermCohomology X)
    {r : ℕ} (hr : 1 ≤ r) (hrt : 2 ≤ r * (p + 1))
    {ξ : X.cohomology (-1)} {η₁ η₂ : X.cohomology 0}
    (h₁ : MasseyChain p q x y X r ξ η₁) (h₂ : MasseyChain p q x y X r ξ η₂) :
    η₁ = η₂ := by
  rcases h₁ with ⟨z₁, α₁, β₁, hz₁, ⟨_, hα₀₁⟩, hα₁, ⟨_, hβ₀₁⟩, hβ₁, ⟨etop, _, hη₁⟩⟩
  rcases h₂ with ⟨z₂, α₂, β₂, hz₂, ⟨_, hα₀₂⟩, hα₂, ⟨_, hβ₀₂⟩, hβ₂, ⟨_, _, hη₂⟩⟩
  have hzero := vanish_chain_zero hq hdx hdy hxx hyx hyy hX hr hrt
    (z₁.1 - z₂.1) ((cohMk_eq_iff X z₁ z₂).mp (hz₁.trans hz₂.symm))
    (fun k => α₁ k - α₂ k) (fun j => β₁ j - β₂ j)
    (fun _ => by rw [map_sub, castPart_sub, hα₀₁, hα₀₂, map_sub])
    (fun k hk _ => by
      obtain ⟨_, hk₁⟩ := hα₁ k hk; obtain ⟨_, hk₂⟩ := hα₂ k hk
      rw [map_sub, castPart_sub, hk₁, hk₂, map_sub])
    (fun _ => by rw [map_sub, castPart_sub, hβ₀₁, hβ₀₂, map_sub])
    (fun j hj _ => by
      obtain ⟨_, hj₁⟩ := hβ₁ j hj; obtain ⟨_, hj₂⟩ := hβ₂ j hj
      rw [map_sub, castPart_sub, hj₁, hj₂, map_sub])
    etop
  rw [← hη₁, ← hη₂]
  refine (cohMk_eq_iff X _ _).mpr ?_
  change castPart etop _ - castPart etop _ ∈ X.coboundaries 0
  rw [← castPart_sub, ← map_sub]
  exact hzero

private theorem masseyChain_fwd {S : Type u} [CommRing S] {A : DGAlgebra S}
    {p q : ℕ} {x : A.part (-(p : ℤ))} {y : A.part (q : ℤ)}
    {X Y : DGModule A} (φ : DGHom X Y) {r : ℕ}
    {ξ : X.cohomology (-1)} {η : X.cohomology 0}
    (h : MasseyChain p q x y X r ξ η) :
    MasseyChain p q x y Y r (φ.cohomologyMap (-1) ξ) (φ.cohomologyMap 0 η) := by
  rcases h with ⟨z, α, β, rfl, ⟨e₀, hα₀⟩, hα, ⟨e₁, hβ₀⟩, hβ, ⟨etop, htop, rfl⟩⟩
  refine ⟨φ.cocycleMap (-1) z, fun k => φ.f _ (α k), fun j => φ.f _ (β j), rfl,
    ⟨e₀, by rw [← φ.comm_d, ← apply_castPart φ.f, hα₀]; exact φ.comm_act x z.1⟩,
    fun k hk => let ⟨e, he⟩ := hα k hk
      ⟨e, by rw [← φ.comm_d, ← apply_castPart φ.f, he]; exact φ.comm_act x (α k)⟩,
    ⟨e₁, by rw [← φ.comm_d, ← apply_castPart φ.f, hβ₀]; exact φ.comm_act y _⟩,
    fun j hj => let ⟨e, he⟩ := hβ j hj
      ⟨e, by rw [← φ.comm_d, ← apply_castPart φ.f, he]; exact φ.comm_act y (β j)⟩,
    ⟨etop, by
      change Y.d 0 (castPart etop (Y.act y (φ.f _ (β _)))) = 0
      rw [← φ.comm_act, ← apply_castPart φ.f, ← φ.comm_d, LinearMap.mem_ker.mp htop, map_zero],
     (cohMk_eq_iff Y _ _).mpr (by
      change castPart etop (Y.act y (φ.f _ _)) - φ.f 0 (castPart etop (X.act y _)) ∈
        Y.coboundaries 0
      rw [apply_castPart φ.f, φ.comm_act, sub_self]; exact Submodule.zero_mem _)⟩⟩

private theorem masseyChain_lift_alpha {S : Type u} [CommRing S] {A : DGAlgebra S}
    {p q : ℕ} (hq : 2 ≤ q) {x : A.part (-(p : ℤ))}
    (hdx : A.d _ x = 0) (hxx : A.mul x x = 0)
    {X Y : DGModule A} (hX : HasTwoTermCohomology X) (hY : HasTwoTermCohomology Y)
    {φ : DGHom X Y} (hφ : φ.IsQuasiIso) {r : ℕ} (hr : 1 ≤ r)
    (zX : X.cocycles (-1)) (zY : Y.cocycles (-1)) (w₀ : Y.part ((-1 : ℤ) - 1))
    (hw₀ : Y.prevDiff (-1) w₀ = (φ.cocycleMap (-1) zX).1 - zY.1)
    (αY : ∀ k : ℕ, Y.part (-(((k : ℤ) + 1) * ((p : ℤ) + 1)) - 1))
    (e₀ : -((((0 : ℕ) : ℤ) + 1) * ((p : ℤ) + 1)) - 1 + 1 = -(p : ℤ) + (-1))
    (hα₀Y : castPart e₀ (Y.d _ (αY 0)) = Y.act x zY.1)
    (hαY : ∀ k : ℕ, k + 1 < r * (q - 1) →
      ∃ e : -((((k + 1 : ℕ) : ℤ) + 1) * ((p : ℤ) + 1)) - 1 + 1 =
          -(p : ℤ) + (-(((k : ℤ) + 1) * ((p : ℤ) + 1)) - 1),
        castPart e (Y.d _ (αY (k + 1))) = Y.act x (αY k)) :
    ∃ αX : ∀ k : ℕ, X.part (-(((k : ℤ) + 1) * ((p : ℤ) + 1)) - 1),
      castPart e₀ (X.d _ (αX 0)) = X.act x zX.1 ∧
      (∀ k : ℕ, k + 1 ≤ r * (q - 1) →
        ∀ e : -((((k + 1 : ℕ) : ℤ) + 1) * ((p : ℤ) + 1)) - 1 + 1 =
            -(p : ℤ) + (-(((k : ℤ) + 1) * ((p : ℤ) + 1)) - 1),
          castPart e (X.d _ (αX (k + 1))) = X.act x (αX k)) ∧
      ∃ (u_last : Y.part (-((((r * (q - 1) - 1 : ℕ) : ℤ) + 1) * ((p : ℤ) + 1)) - 1 - 1))
        (prev_last : Y.part (-(((r * (q - 1) - 1 : ℕ) : ℤ) * ((p : ℤ) + 1)) - 1 - 1)),
        φ.f _ (αX (r * (q - 1) - 1)) - αY (r * (q - 1) - 1) =
          koszulSign (-(p : ℤ)) • castPart (by ring) (Y.act x prev_last) +
            Y.prevDiff _ u_last := by
  have hrs_pos : 1 ≤ r * (q - 1) := Nat.mul_pos hr (by omega)
  have hα0_ex : ∃ a₀ : X.part (-((((0 : ℕ) : ℤ) + 1) * ((p : ℤ) + 1)) - 1),
      castPart e₀ (X.d _ a₀) = X.act x zX.1 := by
    have hd : X.d _ (X.act x zX.1) = 0 := by
      rw [cocycle_d_act X hdx zX.1, LinearMap.mem_ker.mp zX.2, map_zero, castPart_zero, smul_zero]
    have hfy : φ.f _ (X.act x zX.1) ∈ Y.coboundaries (-(p : ℤ) + (-1)) := by
      have hz_eq : φ.f (-1) zX.1 = zY.1 + Y.prevDiff (-1) w₀ := eq_add_of_sub_eq' hw₀.symm
      rw [φ.comm_act, hz_eq, map_add]
      refine Submodule.add_mem _ ((mem_coboundaries_iff_d Y e₀ _).mpr ⟨αY 0, hα₀Y⟩) ?_
      rw [prevDiff_eq, act_castPart_right, cocycle_act_d Y hdx w₀, castPart_zsmul, castPart_trans]
      exact zsmul_mem ((mem_coboundaries_iff_d Y (by ring) _).mpr ⟨Y.act x w₀, rfl⟩) _
    have hc0 : X.cohMk ⟨X.act x zX.1, hd⟩ = 0 :=
      (hφ _).1 (by rw [map_zero]; exact (cohMk_eq_zero_iff Y _).mpr hfy)
    exact (mem_coboundaries_iff_d X e₀ _).mp ((cohMk_eq_zero_iff X _).mp hc0)
  have hα_build : ∀ K : ℕ, ∃ αX : ∀ k : ℕ, X.part (-(((k : ℤ) + 1) * ((p : ℤ) + 1)) - 1),
      castPart e₀ (X.d _ (αX 0)) = X.act x zX.1 ∧
      ∀ k : ℕ, k + 1 ≤ K →
        ∀ e : -((((k + 1 : ℕ) : ℤ) + 1) * ((p : ℤ) + 1)) - 1 + 1 =
            -(p : ℤ) + (-(((k : ℤ) + 1) * ((p : ℤ) + 1)) - 1),
          castPart e (X.d _ (αX (k + 1))) = X.act x (αX k) := fun K => by
    induction K with
    | zero =>
      obtain ⟨a₀, ha₀⟩ := hα0_ex
      refine ⟨fun k => if hk : k = 0 then
          castPart (P := X.part) (by subst hk; rfl) a₀ else 0,
        by dsimp only; rw [dif_pos rfl, castPart_rfl]; exact ha₀, fun _ hk => by omega⟩
    | succ K ih =>
      obtain ⟨αX, h0, hprev⟩ := ih
      have he : -((((K + 1 : ℕ) : ℤ) + 1) * ((p : ℤ) + 1)) - 1 + 1 =
          -(p : ℤ) + (-(((K : ℤ) + 1) * ((p : ℤ) + 1)) - 1) := by push_cast; ring
      have hdcoc : X.d _ (X.act x (αX K)) = 0 := by
        cases K with
        | zero =>
          rw [cocycle_d_act X hdx (αX 0), (castPart_eq_iff e₀ _ _).mp h0, act_castPart_right,
            sqZero_act X hxx zX.1, castPart_zero, castPart_zero, smul_zero]
        | succ K' =>
          have he' : -((((K' + 1 : ℕ) : ℤ) + 1) * ((p : ℤ) + 1)) - 1 + 1 =
              -(p : ℤ) + (-(((K' : ℤ) + 1) * ((p : ℤ) + 1)) - 1) := by push_cast; ring
          rw [cocycle_d_act X hdx (αX (K' + 1)),
            (castPart_eq_iff he' _ _).mp (hprev K' (by omega) he'), act_castPart_right,
            sqZero_act X hxx (αX K'), castPart_zero, castPart_zero, smul_zero]
      have hdeg : -(p : ℤ) + (-(((K : ℤ) + 1) * ((p : ℤ) + 1)) - 1) ≤ -2 := by nlinarith
      obtain ⟨a_next, ha_next⟩ := (mem_coboundaries_iff_d X he _).mp
        ((cohomology_subsingleton_iff X _).mp (hX _ (by omega) (by omega)) _ hdcoc)
      refine ⟨fun k => if hk : k = K + 1 then
          castPart (P := X.part) (by subst hk; rfl) a_next else αX k,
        by dsimp only; rw [dif_neg (by omega)]; exact h0, fun k hk e => ?_⟩
      dsimp only
      by_cases hkK : k = K
      · subst hkK; rw [dif_pos rfl, castPart_rfl, dif_neg (by omega)]; exact ha_next
      · rw [dif_neg (by omega), dif_neg (by omega)]; exact hprev k (by omega) e
  obtain ⟨αX, hαX0, hαX⟩ := hα_build (r * (q - 1))
  have hind : ∀ k : ℕ, k < r * (q - 1) →
      ∃ (u : Y.part (-(((k : ℤ) + 1) * ((p : ℤ) + 1)) - 1 - 1))
        (prev : Y.part (-((k : ℤ) * ((p : ℤ) + 1)) - 1 - 1)),
          φ.f _ (αX k) - αY k = koszulSign (-(p : ℤ)) •
            castPart (by ring) (Y.act x prev) + Y.prevDiff _ u := fun k hk => by
    induction k with
    | zero =>
      have hc : castPart e₀ (Y.d _ (φ.f _ (αX 0) - αY 0)) = Y.act x (Y.prevDiff (-1) w₀) := by
        rw [map_sub, ← φ.comm_d, castPart_sub, ← apply_castPart φ.f, hαX0, φ.comm_act, hα₀Y,
          ← map_sub]
        exact congrArg (Y.act x) hw₀.symm
      obtain ⟨u, hu⟩ := vanish_step hY hdx (by nlinarith) e₀ _ w₀ hc
      exact ⟨u, castPart (by ring) w₀, by rw [act_castPart_right, castPart_trans]; exact hu⟩
    | succ k ih =>
      obtain ⟨u_p, pr_p, hpr⟩ := ih (by omega)
      obtain ⟨e, heY⟩ := hαY k hk
      have hc : castPart e (Y.d _ (φ.f _ (αX (k + 1)) - αY (k + 1))) =
          Y.act x (Y.prevDiff _ u_p) := by
        rw [map_sub, ← φ.comm_d, castPart_sub, ← apply_castPart φ.f, hαX k (by omega) e,
          φ.comm_act, heY, ← map_sub, hpr, map_add, map_zsmul, act_castPart_right,
          sqZero_act Y hxx pr_p, castPart_zero, smul_zero, zero_add]
      obtain ⟨u, hu⟩ := vanish_step hY hdx (by push_cast; nlinarith) e _ u_p hc
      exact ⟨u, castPart (by push_cast; ring) u_p, by
        rw [act_castPart_right, castPart_trans]; exact hu⟩
  exact ⟨αX, hαX0, hαX, hind (r * (q - 1) - 1) (by omega)⟩

private def mAdeg (p k : ℕ) : ℤ := -(((k : ℤ) + 1) * ((p : ℤ) + 1)) - 1

private def mBdeg (p q r j : ℕ) : ℤ :=
  -((r : ℤ) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) + ((j : ℤ) + 1) * ((q : ℤ) - 1) - 1

private theorem masseyChain_beta_step {S : Type u} [CommRing S] {A : DGAlgebra S}
    {p q : ℕ} (hq : 2 ≤ q) {y : A.part (q : ℤ)} (hdy : A.d _ y = 0) (hyy : A.mul y y = 0)
    {X Y : DGModule A} (hY : HasTwoTermCohomology Y) {φ : DGHom X Y} (hφ : φ.IsQuasiIso)
    {r J : ℕ} (hJ : J + 1 < r * (p + 1) - 1)
    {αlastX : X.part (mAdeg p (r * (q - 1) - 1))}
    (e₁ : mBdeg p q r 0 + 1 = (q : ℤ) + mAdeg p (r * (q - 1) - 1))
    (βX : ∀ j : ℕ, X.part (mBdeg p q r j))
    (h0 : castPart (P := X.part) e₁ (X.d (mBdeg p q r 0) (βX 0)) = X.act y αlastX)
    (hprev : ∀ j : ℕ, j + 1 ≤ J → ∀ e : mBdeg p q r (j + 1) + 1 = (q : ℤ) + mBdeg p q r j,
      castPart (P := X.part) e (X.d (mBdeg p q r (j + 1)) (βX (j + 1))) = X.act y (βX j))
    (βYnext : Y.part (mBdeg p q r (J + 1))) (βYJ : Y.part (mBdeg p q r J))
    (eJ : mBdeg p q r (J + 1) + 1 = (q : ℤ) + mBdeg p q r J)
    (heJY : castPart (P := Y.part) eJ (Y.d (mBdeg p q r (J + 1)) βYnext) = Y.act y βYJ)
    (v_p : Y.part (mBdeg p q r J - 1)) {k_p : ℤ} (w_p : Y.part k_p)
    (ew : (q : ℤ) + k_p = mBdeg p q r J)
    (hcmp : φ.f (mBdeg p q r J) (βX J) - βYJ =
      koszulSign (q : ℤ) • castPart (P := Y.part) ew (Y.act y w_p) +
        Y.prevDiff (mBdeg p q r J) v_p) :
    ∃ (b_next : X.part (mBdeg p q r (J + 1))) (v_next : Y.part (mBdeg p q r (J + 1) - 1))
      (en : (q : ℤ) + (mBdeg p q r J - 1) = mBdeg p q r (J + 1)),
      castPart (P := X.part) eJ (X.d (mBdeg p q r (J + 1)) b_next) = X.act y (βX J) ∧
      φ.f (mBdeg p q r (J + 1)) b_next - βYnext =
        koszulSign (q : ℤ) • castPart (P := Y.part) en (Y.act y v_p) +
          Y.prevDiff (mBdeg p q r (J + 1)) v_next := by
  have hdJ : X.d _ (X.act y (βX J)) = 0 := by
    cases J with
    | zero =>
      rw [cocycle_d_act X hdy (βX 0), (castPart_eq_iff e₁ _ _).mp h0, act_castPart_right,
        sqZero_act X hyy αlastX, castPart_zero, castPart_zero, smul_zero]
    | succ J' =>
      have he' : mBdeg p q r (J' + 1) + 1 = (q : ℤ) + mBdeg p q r J' := by
        dsimp only [mBdeg]; push_cast; ring
      rw [cocycle_d_act X hdy (βX (J' + 1)),
        (castPart_eq_iff he' _ _).mp (hprev J' (by omega) he'), act_castPart_right,
        sqZero_act X hyy (βX J'), castPart_zero, castPart_zero, smul_zero]
  have hfy : φ.f _ (X.act y (βX J)) ∈ Y.coboundaries _ := by
    rw [φ.comm_act, eq_add_of_sub_eq hcmp, map_add, map_add, map_zsmul, act_castPart_right,
      sqZero_act Y hyy w_p, castPart_zero, smul_zero, zero_add]
    refine Submodule.add_mem _ ?_ ((mem_coboundaries_iff_d Y eJ _).mpr ⟨βYnext, heJY⟩)
    rw [prevDiff_eq, act_castPart_right, cocycle_act_d Y hdy v_p, castPart_zsmul, castPart_trans]
    exact zsmul_mem ((mem_coboundaries_iff_d Y (by omega) _).mpr ⟨Y.act y v_p, rfl⟩) _
  have hcJ0 : X.cohMk ⟨X.act y (βX J), hdJ⟩ = 0 :=
    (hφ _).1 (by rw [map_zero]; exact (cohMk_eq_zero_iff Y _).mpr hfy)
  obtain ⟨b_next, hb_next⟩ :=
    (mem_coboundaries_iff_d X eJ _).mp ((cohMk_eq_zero_iff X _).mp hcJ0)
  have hc : castPart eJ (Y.d _ (φ.f _ b_next - βYnext)) = Y.act y (Y.prevDiff _ v_p) := by
    rw [map_sub, ← φ.comm_d, castPart_sub, ← apply_castPart φ.f, hb_next, φ.comm_act, heJY,
      ← map_sub, hcmp, map_add, map_zsmul, act_castPart_right,
      sqZero_act Y hyy w_p, castPart_zero, smul_zero, zero_add]
  have hdeg : mBdeg p q r (J + 1) ≤ -2 := by
    dsimp only [mBdeg]
    have h1 := Int.ofNat_le.mpr (show J + 2 ≤ r * (p + 1) - 1 by omega)
    rw [Int.ofNat_sub (show 1 ≤ r * (p + 1) by omega)] at h1; push_cast at h1
    have : ((((J + 1 : ℕ) : ℤ) + 1) - (r : ℤ) * ((p : ℤ) + 1)) ≤ -1 := by push_cast; linarith
    nlinarith [show (1 : ℤ) ≤ (q : ℤ) - 1 by omega]
  obtain ⟨v_next, hv_next⟩ := vanish_step hY hdy hdeg eJ _ v_p hc
  exact ⟨b_next, v_next, by omega, hb_next, hv_next⟩

private theorem masseyChain_lift_beta {S : Type u} [CommRing S] {A : DGAlgebra S}
    {p q : ℕ} (hq : 2 ≤ q) {x : A.part (-(p : ℤ))} {y : A.part (q : ℤ)}
    (hdy : A.d _ y = 0) (hyx : A.mul y x = 0) (hyy : A.mul y y = 0)
    {X Y : DGModule A} (hY : HasTwoTermCohomology Y) {φ : DGHom X Y} (hφ : φ.IsQuasiIso)
    {r : ℕ} (hrt : 2 ≤ r * (p + 1))
    (αlastX : X.part (mAdeg p (r * (q - 1) - 1)))
    (αlastY : Y.part (mAdeg p (r * (q - 1) - 1)))
    (u_last : Y.part (mAdeg p (r * (q - 1) - 1) - 1))
    (prev_last : Y.part (-(((r * (q - 1) - 1 : ℕ) : ℤ) * ((p : ℤ) + 1)) - 1 - 1))
    (eα : -(p : ℤ) + (-(((r * (q - 1) - 1 : ℕ) : ℤ) * ((p : ℤ) + 1)) - 1 - 1) =
      mAdeg p (r * (q - 1) - 1))
    (hα_last : φ.f (mAdeg p (r * (q - 1) - 1)) αlastX - αlastY =
      koszulSign (-(p : ℤ)) • castPart (P := Y.part) eα (Y.act x prev_last) +
        Y.prevDiff (mAdeg p (r * (q - 1) - 1)) u_last)
    (e₁ : mBdeg p q r 0 + 1 = (q : ℤ) + mAdeg p (r * (q - 1) - 1))
    (b₀ : X.part (mBdeg p q r 0))
    (hb₀ : castPart (P := X.part) e₁ (X.d (mBdeg p q r 0) b₀) = X.act y αlastX)
    (βY : ∀ j : ℕ, Y.part (mBdeg p q r j))
    (hβ₀Y : castPart (P := Y.part) e₁ (Y.d (mBdeg p q r 0) (βY 0)) = Y.act y αlastY)
    (hβY : ∀ j : ℕ, j + 1 < r * (p + 1) - 1 →
      ∃ e : mBdeg p q r (j + 1) + 1 = (q : ℤ) + mBdeg p q r j,
        castPart (P := Y.part) e (Y.d (mBdeg p q r (j + 1)) (βY (j + 1))) = Y.act y (βY j))
    (J : ℕ) (hJ : J < r * (p + 1) - 1) :
    ∃ βX : ∀ j : ℕ, X.part (mBdeg p q r j),
      castPart (P := X.part) e₁ (X.d (mBdeg p q r 0) (βX 0)) = X.act y αlastX ∧
      (∀ j : ℕ, j + 1 ≤ J → ∀ e : mBdeg p q r (j + 1) + 1 = (q : ℤ) + mBdeg p q r j,
        castPart (P := X.part) e (X.d (mBdeg p q r (j + 1)) (βX (j + 1))) = X.act y (βX j)) ∧
      ∃ (v : Y.part (mBdeg p q r J - 1)) (k_p : ℤ) (w_p : Y.part k_p)
        (ew : (q : ℤ) + k_p = mBdeg p q r J),
        φ.f (mBdeg p q r J) (βX J) - βY J =
          koszulSign (q : ℤ) • castPart (P := Y.part) ew (Y.act y w_p) +
            Y.prevDiff (mBdeg p q r J) v := by
  induction J with
  | zero =>
    have hdeg0 : mBdeg p q r 0 ≤ -2 := by
      dsimp only [mBdeg]; push_cast
      nlinarith [show (1 : ℤ) ≤ (q : ℤ) - 1 by omega,
        show (2 : ℤ) ≤ (r : ℤ) * ((p : ℤ) + 1) by exact_mod_cast hrt]
    have hc : castPart e₁ (Y.d _ (φ.f _ b₀ - βY 0)) = Y.act y (Y.prevDiff _ u_last) := by
      rw [map_sub, ← φ.comm_d, castPart_sub, ← apply_castPart φ.f, hb₀, φ.comm_act, hβ₀Y,
        ← map_sub, hα_last, map_add, map_zsmul, act_castPart_right,
        sqZero_act Y hyx prev_last, castPart_zero, smul_zero, zero_add]
    obtain ⟨v, hv⟩ := vanish_step hY hdy hdeg0 e₁ _ u_last hc
    refine ⟨fun j => if hj : j = 0 then castPart (P := X.part) (by subst hj; rfl) b₀ else 0,
      by dsimp only; rw [dif_pos rfl, castPart_rfl]; exact hb₀,
      fun _ hj => by omega,
      ⟨v, _, u_last, by omega, by dsimp only; rw [dif_pos rfl, castPart_rfl]; exact hv⟩⟩
  | succ J ih =>
    obtain ⟨βX, h0, hprev, ⟨v_p, k_p, w_p, ew, hcmp⟩⟩ := ih (by omega)
    obtain ⟨eJ, heJY⟩ := hβY J hJ
    obtain ⟨b_next, v_next, en, hb_next, hv_next⟩ :=
      masseyChain_beta_step hq hdy hyy hY hφ hJ e₁ βX h0 hprev
        (βY (J + 1)) (βY J) eJ heJY v_p w_p ew hcmp
    refine ⟨fun j => if hj : j = J + 1 then
        castPart (P := X.part) (by subst hj; rfl) b_next else βX j,
      by dsimp only; rw [dif_neg (by omega)]; exact h0, fun j hj e => ?_,
      ⟨v_next, _, v_p, en, by dsimp only; rw [dif_pos rfl, castPart_rfl]; exact hv_next⟩⟩
    dsimp only
    by_cases hjJ : j = J
    · subst hjJ; rw [dif_pos rfl, castPart_rfl, dif_neg (by omega)]; exact hb_next
    · rw [dif_neg (by omega), dif_neg (by omega)]; exact hprev j (by omega) e

private theorem masseyChain_quasiIso_iff {S : Type u} [CommRing S] {A : DGAlgebra S}
    {p q : ℕ} (hq : 2 ≤ q) {x : A.part (-(p : ℤ))} {y : A.part (q : ℤ)}
    (hdx : A.d _ x = 0) (hdy : A.d _ y = 0)
    (hxx : A.mul x x = 0) (hyx : A.mul y x = 0) (hyy : A.mul y y = 0)
    {X Y : DGModule A} (hY : HasTwoTermCohomology Y) {φ : DGHom X Y} (hφ : φ.IsQuasiIso)
    {r : ℕ} (hr : 1 ≤ r) (hrt : 2 ≤ r * (p + 1))
    (ξ : X.cohomology (-1)) (η : X.cohomology 0) :
    MasseyChain p q x y X r ξ η ↔
      MasseyChain p q x y Y r (φ.cohomologyMap (-1) ξ) (φ.cohomologyMap 0 η) := by
  have hX : HasTwoTermCohomology X := fun n hn1 hn0 =>
    ⟨fun _ _ => (hφ n).1 (@Subsingleton.elim _ (hY n hn1 hn0) _ _)⟩
  refine ⟨masseyChain_fwd φ, fun hrel => ?_⟩
  rcases hrel with ⟨zY, αY, βY, hzY, ⟨e₀, hα₀Y⟩, hαY, ⟨e₁, hβ₀Y⟩, hβY, ⟨etop, htopY, hηY⟩⟩
  refine Submodule.Quotient.induction_on _ ξ (fun zX => ?_) hzY
  intro hzY
  rcases (cohMk_eq_iff Y (φ.cocycleMap (-1) zX) zY).mp hzY.symm with ⟨w₀, hw₀⟩
  obtain ⟨αX, hαX0, hαX, ⟨u_last, prev_last, hα_last⟩⟩ :=
    masseyChain_lift_alpha hq hdx hxx hX hY hφ hr zX zY w₀ hw₀ αY e₀ hα₀Y hαY
  have hd_last : X.d _ (X.act y (αX (r * (q - 1) - 1))) = 0 := by
    rcases hk : r * (q - 1) - 1 with _ | k'
    · rw [cocycle_d_act X hdy (αX 0), (castPart_eq_iff e₀ _ _).mp hαX0, act_castPart_right,
        sqZero_act X hyx zX.1, castPart_zero, castPart_zero, smul_zero]
    · have he' : -((((k' + 1 : ℕ) : ℤ) + 1) * ((p : ℤ) + 1)) - 1 + 1 =
          -(p : ℤ) + (-(((k' : ℤ) + 1) * ((p : ℤ) + 1)) - 1) := by push_cast; ring
      rw [cocycle_d_act X hdy (αX (k' + 1)),
        (castPart_eq_iff he' _ _).mp (hαX k' (by omega) he'), act_castPart_right,
        sqZero_act X hyx (αX k'), castPart_zero, castPart_zero, smul_zero]
  have hβ0_cb : X.act y (αX (r * (q - 1) - 1)) ∈ X.coboundaries _ := by
    have hfy : φ.f _ (X.act y (αX (r * (q - 1) - 1))) ∈ Y.coboundaries _ := by
      rw [φ.comm_act, eq_add_of_sub_eq hα_last, map_add, map_add, map_zsmul, act_castPart_right,
        sqZero_act Y hyx prev_last, castPart_zero, smul_zero, zero_add]
      refine Submodule.add_mem _ ?_ ((mem_coboundaries_iff_d Y e₁ _).mpr ⟨βY 0, hβ₀Y⟩)
      rw [prevDiff_eq, act_castPart_right, cocycle_act_d Y hdy u_last, castPart_zsmul,
        castPart_trans]
      exact zsmul_mem ((mem_coboundaries_iff_d Y (by ring) _).mpr ⟨Y.act y u_last, rfl⟩) _
    have hc0 : X.cohMk ⟨X.act y (αX (r * (q - 1) - 1)), hd_last⟩ = 0 :=
      (hφ _).1 (by rw [map_zero]; exact (cohMk_eq_zero_iff Y _).mpr hfy)
    exact (cohMk_eq_zero_iff X _).mp hc0
  obtain ⟨b₀, hb₀⟩ := (mem_coboundaries_iff_d X e₁ _).mp hβ0_cb
  obtain ⟨βX, hβX0, hβX, _⟩ :=
    masseyChain_lift_beta hq hdy hyx hyy hY hφ hrt _ _ u_last prev_last
      (by dsimp only [mAdeg]; ring) hα_last
      e₁ b₀ hb₀ βY hβ₀Y hβY (r * (p + 1) - 2) (by omega)
  have htopX : castPart etop (X.act y (βX (r * (p + 1) - 2))) ∈ X.cocycles 0 := by
    change X.d 0 _ = 0
    have hdtop : ∀ K : ℕ, K ≤ r * (p + 1) - 2 → X.d _ (X.act y (βX K)) = 0 := fun K hK => by
      cases K with
      | zero =>
        have h0 : X.act y (X.d (mBdeg p q r 0) (βX 0)) = 0 := by
          have hd0 : X.d (mBdeg p q r 0) (βX 0) =
              castPart e₁.symm (X.act y (αX (r * (q - 1) - 1))) := (castPart_eq_iff e₁ _ _).mp hβX0
          have ha := act_castPart_right X e₁.symm y (X.act y (αX (r * (q - 1) - 1)))
          rw [sqZero_act X hyy _, castPart_zero] at ha
          exact (congrArg (X.act y) hd0).trans ha
        rw [cocycle_d_act X hdy (βX 0), h0, castPart_zero, smul_zero]
      | succ j' =>
        have he' : mBdeg p q r (j' + 1) + 1 = (q : ℤ) + mBdeg p q r j' := by
          dsimp only [mBdeg]; push_cast; ring
        rw [cocycle_d_act X hdy (βX (j' + 1)),
          (castPart_eq_iff he' _ _).mp (hβX j' (by omega) he'), act_castPart_right,
          sqZero_act X hyy _, castPart_zero, castPart_zero, smul_zero]
    have hd_end : X.d ((q : ℤ) + (-((r : ℤ) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
        ((((r * (p + 1) - 2 : ℕ) : ℤ) + 1) * ((q : ℤ) - 1)) - 1))
        (X.act y (βX (r * (p + 1) - 2))) = 0 := hdtop _ le_rfl
    rw [d_castPart, hd_end, castPart_zero]
  let η' : X.cohomology 0 := X.cohMk ⟨castPart etop (X.act y (βX (r * (p + 1) - 2))), htopX⟩
  have hXrel : MasseyChain p q x y X r (X.cohMk zX) η' :=
    ⟨zX, αX, βX, rfl, ⟨e₀, hαX0⟩,
      fun k hk => ⟨by push_cast; ring, hαX k (by omega) _⟩,
      ⟨e₁, hβX0⟩,
      fun j hj => ⟨by push_cast; ring, hβX j (by omega) _⟩,
      ⟨etop, htopX, rfl⟩⟩
  have hYorig : MasseyChain p q x y Y r (φ.cohomologyMap (-1) (X.cohMk zX))
      (φ.cohomologyMap 0 η) :=
    ⟨zY, αY, βY, hzY, ⟨e₀, hα₀Y⟩, hαY, ⟨e₁, hβ₀Y⟩, hβY, ⟨etop, htopY, hηY⟩⟩
  have hηeq : η' = η :=
    (hφ 0).1 (masseyChain_unique hq hdx hdy hxx hyx hyy hY hr hrt (masseyChain_fwd φ hXrel) hYorig)
  rwa [hηeq] at hXrel

private theorem masseyChain_eq_zero_of_isBoundedBelow {S : Type u} [CommRing S] {A : DGAlgebra S}
    {p q : ℕ} (hq : 2 ≤ q) {x : A.part (-(p : ℤ))} {y : A.part (q : ℤ)}
    (hdx : A.d _ x = 0) (hdy : A.d _ y = 0)
    (hxx : A.mul x x = 0) (hyx : A.mul y x = 0) (hyy : A.mul y y = 0)
    {N : DGModule A} (hN : HasTwoTermCohomology N)
    {lo : ℤ} (hlo : ∀ n : ℤ, n < lo → Subsingleton (N.part n))
    {r : ℕ} (hr : max 1 (Int.toNat (-lo) + 1) ≤ r) (hrt : 2 ≤ r * (p + 1))
    {ξ : N.cohomology (-1)} {η : N.cohomology 0}
    (hrel : MasseyChain p q x y N r ξ η) :
    η = 0 := by
  have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hr
  have hrlo : (Int.toNat (-lo) : ℤ) + 1 ≤ (r : ℤ) := by
    exact_mod_cast le_trans (le_max_right _ _) hr
  rcases hrel with ⟨z, α, β, hz, ⟨e₀, hα₀⟩, hα, ⟨e₁, hβ₀⟩, hβ, ⟨etop, htop, hη⟩⟩
  have hrs_pos : 1 ≤ r * (q - 1) := Nat.mul_pos hr1 (by omega)
  have hdeg_lt : -((((r * (q - 1) - 1 : ℕ) : ℤ) + 1) * ((p : ℤ) + 1)) - 1 < lo := by
    have hsub : (((r * (q - 1) - 1 : ℕ) : ℤ) + 1) = (r : ℤ) * ((q : ℤ) - 1) := by
      rw [Int.ofNat_sub hrs_pos, Nat.cast_mul, Int.ofNat_sub (by omega : 1 ≤ q)]; ring
    rw [hsub]
    have hprod : (r : ℤ) ≤ (r : ℤ) * ((q : ℤ) - 1) * ((p : ℤ) + 1) := by
      have : (r : ℤ) ≤ (r : ℤ) * ((q : ℤ) - 1) := by
        nlinarith [show (1 : ℤ) ≤ (q : ℤ) - 1 by omega]
      nlinarith [show (1 : ℤ) ≤ (p : ℤ) + 1 by omega]
    linarith [Int.self_le_toNat (-lo)]
  have hα_zero : α (r * (q - 1) - 1) = 0 := @Subsingleton.elim _ (hlo _ hdeg_lt) _ _
  have hrel0 : MasseyChain p q x y N r ξ 0 :=
    ⟨z, α, fun _ => 0, hz, ⟨e₀, hα₀⟩, hα,
      ⟨e₁, by rw [hα_zero, map_zero, map_zero, castPart_zero]⟩,
      fun _ _ => ⟨by push_cast; ring, by rw [map_zero, map_zero, castPart_zero]⟩,
      ⟨etop, by rw [map_zero, castPart_zero]; exact Submodule.zero_mem _,
       (cohMk_eq_zero_iff N _).mpr (by
         change castPart etop (N.act y 0) ∈ N.coboundaries 0
         rw [map_zero, castPart_zero]; exact Submodule.zero_mem _)⟩⟩
  exact masseyChain_unique hq hdx hdy hxx hyx hyy hN hr1 hrt
    ⟨z, α, β, hz, ⟨e₀, hα₀⟩, hα, ⟨e₁, hβ₀⟩, hβ, ⟨etop, htop, hη⟩⟩ hrel0

end MasseyProofs

/-- **Theorem 2.1 (Zero indeterminacy of the higher `(x^{r(q-1)}, y^{r(p+1)})`-Massey relation).**
For any commutative ring `S`, any `p ≥ 1`, `q ≥ 2`, `r ≥ 1`, and any dg-`A_{p,q}`-module `X` with
cohomology concentrated in `{-1, 0}`, `MasseyRel S hp hq₁ X r` is single-valued: if both
`MasseyRel S hp hq₁ X r ξ η₁` and `MasseyRel S hp hq₁ X r ξ η₂` hold, then `η₁ = η₂`. -/
theorem masseyRel_unique {S : Type u} [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    {X : DGModule (biGenDGAlg S hp (Nat.le_of_succ_le hq))} (hX : HasTwoTermCohomology X)
    {r : ℕ} (hr : 1 ≤ r) {ξ : X.cohomology (-1)} {η₁ η₂ : X.cohomology 0}
    (h₁ : MasseyRel S hp (Nat.le_of_succ_le hq) X r ξ η₁)
    (h₂ : MasseyRel S hp (Nat.le_of_succ_le hq) X r ξ η₂) :
    η₁ = η₂ :=
  have hq1 := Nat.le_of_succ_le hq
  masseyChain_unique hq rfl rfl
    (biGen_square_zero hp hq1 (by omega) (by omega) _ _)
    (biGen_square_zero hp hq1 (by omega) (by omega) _ _)
    (biGen_square_zero hp hq1 (by omega) (by omega) _ _)
    hX hr (by nlinarith) h₁ h₂

/-- **Theorem 2.2 (Strict quasi-isomorphism and derived invariance of `MasseyRel`).** Every
quasi-isomorphism `φ : X → Y` of dg-`A_{p,q}`-modules (`p ≥ 1`, `q ≥ 2`) with cohomology
concentrated in `{-1, 0}` preserves and reflects `MasseyRel` for every `r ≥ 1`:
`MasseyRel X r ξ η ↔ MasseyRel Y r (H^{-1}(φ) ξ) (H^0(φ) η)`. -/
theorem masseyRel_quasiIso_iff {S : Type u} [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    {X Y : DGModule (biGenDGAlg S hp (Nat.le_of_succ_le hq))}
    (hY : HasTwoTermCohomology Y) {φ : DGHom X Y} (hφ : φ.IsQuasiIso)
    {r : ℕ} (hr : 1 ≤ r) (ξ : X.cohomology (-1)) (η : X.cohomology 0) :
    MasseyRel S hp (Nat.le_of_succ_le hq) X r ξ η ↔
      MasseyRel S hp (Nat.le_of_succ_le hq) Y r
        (φ.cohomologyMap (-1) ξ) (φ.cohomologyMap 0 η) :=
  have hq1 := Nat.le_of_succ_le hq
  masseyChain_quasiIso_iff hq rfl rfl
    (biGen_square_zero hp hq1 (by omega) (by omega) _ _)
    (biGen_square_zero hp hq1 (by omega) (by omega) _ _)
    (biGen_square_zero hp hq1 (by omega) (by omega) _ _)
    hY hφ hr (by nlinarith) ξ η

/-- **Theorem 2.3 (Bounded-below vanishing of `MasseyRel`).** If `N` is any bounded-below left
dg-`A_{p,q}`-module (`N^n = 0` for all `n < lo`, with no upper bound or `S`-freeness assumed) whose
cohomology is concentrated in `{-1, 0}`, then for every `r ≥ max 1 (Int.toNat (-lo) + 1)` and every
pair `(ξ, η)` satisfying `MasseyRel S hp hq₁ N r ξ η`, one has `η = 0`. -/
theorem masseyRel_eq_zero_of_isBoundedBelow {S : Type u} [CommRing S] {p q : ℕ}
    (hp : 1 ≤ p) (hq : 2 ≤ q)
    {N : DGModule (biGenDGAlg S hp (Nat.le_of_succ_le hq))}
    (hN : HasTwoTermCohomology N) {lo : ℤ} (hlo : ∀ n : ℤ, n < lo → Subsingleton (N.part n))
    {r : ℕ} (hr : max 1 (Int.toNat (-lo) + 1) ≤ r)
    {ξ : N.cohomology (-1)} {η : N.cohomology 0}
    (hrel : MasseyRel S hp (Nat.le_of_succ_le hq) N r ξ η) :
    η = 0 :=
  have hq1 := Nat.le_of_succ_le hq
  have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hr
  masseyChain_eq_zero_of_isBoundedBelow hq rfl rfl
    (biGen_square_zero hp hq1 (by omega) (by omega) _ _)
    (biGen_square_zero hp hq1 (by omega) (by omega) _ _)
    (biGen_square_zero hp hq1 (by omega) (by omega) _ _)
    hN hlo hr (by nlinarith) hrel

/-- Homogeneous free-basis index of the shared-ladder bounded-above left dg-`A_{p,q}`-module
`M_{p,q}` (for `p ≥ 1`, `q ≥ 2`, with `t = p + 1` and `s = q - 1`):
* cocycle generators `e0` (degree `0`) and `em1` (degree `-1`);
* descending `x`-spine pairs `pk k` (degree `-(k+1) t`) and `ak k` (degree `-(k+1) t - 1`) for
  `k ≥ 0`, with `d(ak k) = pk k`, `x · em1 = pk 0`, and `x · ak k = pk (k + 1)`;
* shared ascending `y`-rungs `qrj r j` (degree `-(r+1) s t + (j+1) s`) and `brj r j`
  (degree `-(r+1) s t + (j+1) s - 1`) for `r ≥ 0` and `j < p` when `r = 0`, `j < p + 1` when
  `r ≥ 1`, with `d(brj r j) = qrj r j`, `y · ak ((r+1)(q-1) - 1) = qrj r 0`,
  `y · brj r j = qrj r (j + 1)`, `y · brj (r + 1) p = qrj r 0`, and `y · brj 0 (p - 1) = e0`. -/
inductive LadderBasis (p q : ℕ) : ℤ → Type
  /-- Degree-`0` cohomology generator `e_0`. -/
  | e0 : LadderBasis p q 0
  /-- Degree-`(-1)` cohomology generator `e_{-1}`. -/
  | em1 : LadderBasis p q (-1)
  /-- Spine coboundary basis element `p_{k+1}` in degree `-(k + 1)(p + 1)`. -/
  | pk (k : ℕ) : LadderBasis p q (-(((k : ℤ) + 1) * ((p : ℤ) + 1)))
  /-- Spine primitive basis element `a_{k+1}` in degree `-(k + 1)(p + 1) - 1`. -/
  | ak (k : ℕ) : LadderBasis p q (-(((k : ℤ) + 1) * ((p : ℤ) + 1)) - 1)
  /-- Rung coboundary basis element `q_{r+1, j+1}` in degree `-(r+1)(q-1)(p+1) + (j+1)(q-1)`. -/
  | qrj (r j : ℕ) (hj : j < if r = 0 then p else p + 1) :
      LadderBasis p q (-(((r : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
        ((j : ℤ) + 1) * ((q : ℤ) - 1))
  /-- Rung primitive basis element `b_{r+1, j+1}` in degree `-(r+1)(q-1)(p+1) + (j+1)(q-1) - 1`. -/
  | brj (r j : ℕ) (hj : j < if r = 0 then p else p + 1) :
      LadderBasis p q (-(((r : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
        ((j : ℤ) + 1) * ((q : ℤ) - 1) - 1)

/-- Degree-shifted differential helper `M_{p,q}^{m-1} → M_{p,q}^m` matching each coboundary basis
element `pk k` (resp. `qrj r j`) with its unique primitive `ak k` (resp. `brj r j`). -/
def ladderDiffAux (S : Type u) [CommRing S] (p q : ℕ) {m : ℤ}
    (v : TagMod S (LadderBasis p q (m - 1))) : TagMod S (LadderBasis p q m)
  | .e0 => 0
  | .em1 => 0
  | .ak _ => 0
  | .brj _ _ _ => 0
  | .pk _ => v (LadderBasis.ak _)
  | .qrj r j hj => v (LadderBasis.brj r j hj)

/-- Differential `d^n : M_{p,q}^n → M_{p,q}^{n+1}` induced by `ladderDiffAux`. -/
def ladderDiffFun (S : Type u) [CommRing S] (p q : ℕ) (n : ℤ)
    (v : TagMod S (LadderBasis p q n)) : TagMod S (LadderBasis p q (n + 1)) :=
  ladderDiffAux S p q (castPart (P := fun k => TagMod S (LadderBasis p q k))
    (add_sub_cancel_right n 1).symm v)

/-- Degree congruence helper `-(p : ℤ) + (-1) = -((0 + 1) * (p + 1))`. -/
theorem ladder_x0_deg (p : ℕ) : -(((0 : ℤ) + 1) * ((p : ℤ) + 1)) = -(p : ℤ) + (-1) :=
  (by omega)

/-- Degree transition equalities for the `x`- and `y`-actions on `LadderBasis p q`. -/
theorem ladder_xk_deg (p k : ℕ) :
    -(((k : ℤ) + 1) * ((p : ℤ) + 1)) - 1 =
      -((((k + 1 : ℕ) : ℤ) + 1) * ((p : ℤ) + 1)) - (-(p : ℤ)) := by
  push_cast; ring

/-- Checkpoint degree equality for `y · a_{(r+1)(q-1)} = q_{r+1, 1}`. -/
theorem ladder_ya_deg {p q : ℕ} (hq : 2 ≤ q) (r : ℕ) :
    -((((((r + 1) * (q - 1) - 1 : ℕ) : ℤ) + 1) * ((p : ℤ) + 1))) - 1 =
      (-(((r : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
        ((0 : ℤ) + 1) * ((q : ℤ) - 1)) - (q : ℤ) := by
  have hpos : 1 ≤ (r + 1) * (q - 1) := Nat.mul_pos (Nat.succ_pos r) (by omega)
  have h1 : ((((r + 1) * (q - 1) - 1 : ℕ) : ℤ) + 1) = (((r + 1) * (q - 1) : ℕ) : ℤ) := by
    exact_mod_cast Nat.sub_add_cancel hpos
  have hq' : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Int.ofNat_sub (by omega)
  rw [h1, Nat.cast_mul, hq']
  push_cast
  ring

/-- Top rung degree equality for `y · b_{1, p} = e_0`. -/
theorem ladder_ytop_deg {p q : ℕ} (hp : 1 ≤ p) :
    -(((0 : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
      ((((p - 1 : ℕ) : ℤ) + 1) * ((q : ℤ) - 1)) - 1 = (0 : ℤ) - (q : ℤ) := by
  have hp' : ((p - 1 : ℕ) : ℤ) + 1 = (p : ℤ) := by exact_mod_cast Nat.sub_add_cancel hp
  rw [hp']
  ring

/-- Shared handoff degree equality for `y · b_{r+2, p+1} = q_{r+1, 1}`. -/
theorem ladder_yshare_deg (p q r : ℕ) :
    -(((((r + 1 : ℕ) : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1))) +
      ((p : ℤ) + 1) * ((q : ℤ) - 1) - 1 =
      (-(((r : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
        ((0 : ℤ) + 1) * ((q : ℤ) - 1)) - (q : ℤ) := by
  push_cast; ring

/-- Ascending step degree equality for `y · b_{r+1, j+1} = q_{r+1, j+2}`. -/
theorem ladder_ystep_deg (p q r j : ℕ) :
    -(((r : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
      ((j : ℤ) + 1) * ((q : ℤ) - 1) - 1 =
      (-(((r : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
        ((((j + 1 : ℕ) : ℤ) + 1) * ((q : ℤ) - 1))) - (q : ℤ) := by
  push_cast; ring

/-- Action of `x` (degree `-p`) on `LadderBasis p q`, shifting `j` to `-(p : ℤ) + j`. -/
def ladderXFun (S : Type u) [CommRing S] (p q : ℕ) {n : ℤ}
    (v : TagMod S (LadderBasis p q (n - -(p : ℤ)))) : TagMod S (LadderBasis p q n)
  | .pk 0 => v (castPart (by_cases (fun _ : True =>
      sub_eq_of_eq_add' (ladder_x0_deg p)) (fun h => False.elim (h trivial))).symm LadderBasis.em1)
  | .pk (k + 1) => v (castPart (ladder_xk_deg p k) (LadderBasis.ak k))
  | .e0 => 0
  | .em1 => 0
  | .ak _ => 0
  | .qrj _ _ _ => 0
  | .brj _ _ _ => 0

/-- Bound proof `p - 1 < if 0 = 0 then p else p + 1` for `p ≥ 1`. -/
theorem ladder_top_lt {p : ℕ} (hp : 1 ≤ p) : p - 1 < (if (0 : ℕ) = 0 then p else p + 1) :=
  (if_pos rfl).symm ▸ Nat.sub_lt hp Nat.one_pos

/-- Bound proof `p < if r + 1 = 0 then p else p + 1`. -/
theorem ladder_share_lt (p r : ℕ) : p < (if r + 1 = 0 then p else p + 1) :=
  (if_neg (Nat.succ_ne_zero r)).symm ▸ Nat.lt_succ_self p

/-- Bound proof `j < if r = 0 then p else p + 1` from `j + 1 < if r = 0 then p else p + 1`. -/
theorem ladder_prev_lt {p r j : ℕ} (hj : j + 1 < if r = 0 then p else p + 1) :
    j < if r = 0 then p else p + 1 :=
  Nat.lt_of_succ_lt hj

/-- Action of `y` (degree `q`) on `LadderBasis p q`: captures `y · a_{(r+1)(q-1)} = q_{r+1, 1}`,
the shared handoff `y · b_{r+2, p+1} = q_{r+1, 1}` (so `q_{r+1, 1}` sums both incoming arrows),
the intra-rung steps `y · b_{r+1, j+1} = q_{r+1, j+2}`, and the top arrival `y · b_{1, p} = e_0`. -/
def ladderYFun (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) {n : ℤ}
    (v : TagMod S (LadderBasis p q (n - (q : ℤ)))) : TagMod S (LadderBasis p q n)
  | .e0 => v (castPart (ladder_ytop_deg hp) (LadderBasis.brj 0 (p - 1) (ladder_top_lt hp)))
  | .qrj r 0 _ =>
      v (castPart (ladder_ya_deg hq r) (LadderBasis.ak ((r + 1) * (q - 1) - 1))) +
      v (castPart (ladder_yshare_deg p q r) (LadderBasis.brj (r + 1) p (ladder_share_lt p r)))
  | .qrj r (j + 1) hj =>
      v (castPart (ladder_ystep_deg p q r j) (LadderBasis.brj r j (ladder_prev_lt hj)))
  | .em1 => 0
  | .pk _ => 0
  | .ak _ => 0
  | .brj _ _ _ => 0

section LadderBuild

private theorem ladder_x0_eq (p : ℕ) : (-1 : ℤ) = -(((0 : ℤ) + 1) * ((p : ℤ) + 1)) - -(p : ℤ) := by
  ring

private theorem ladderDiffAux_add (S : Type u) [CommRing S] (p q : ℕ) {m : ℤ}
    (v w : TagMod S (LadderBasis p q (m - 1))) :
    ladderDiffAux S p q (v + w) = ladderDiffAux S p q v + ladderDiffAux S p q w :=
  funext fun t => by cases t <;> first | exact (add_zero 0).symm | rfl

private theorem ladderDiffAux_smul (S : Type u) [CommRing S] (p q : ℕ) {m : ℤ}
    (s : S) (v : TagMod S (LadderBasis p q (m - 1))) :
    ladderDiffAux S p q (s • v) = s • ladderDiffAux S p q v :=
  funext fun t => by cases t <;> first | exact (smul_zero s).symm | exact (smul_eq_mul s _).symm

private def ladderDiffLin (S : Type u) [CommRing S] (p q : ℕ) (n : ℤ) :
    TagMod S (LadderBasis p q n) →ₗ[S] TagMod S (LadderBasis p q (n + 1)) where
  toFun := ladderDiffFun S p q n
  map_add' v w := by
    unfold ladderDiffFun
    rw [castPart_add, ladderDiffAux_add]
  map_smul' s v := by
    unfold ladderDiffFun
    rw [castPart_smul, ladderDiffAux_smul]
    rfl

/-- Additivity of `ladderDiffFun`. -/
theorem ladderDiffFun_add (S : Type u) [CommRing S] (p q : ℕ) (n : ℤ)
    (v w : TagMod S (LadderBasis p q n)) :
    ladderDiffFun S p q n (v + w) = ladderDiffFun S p q n v + ladderDiffFun S p q n w := by
  unfold ladderDiffFun
  rw [castPart_add, ladderDiffAux_add]

/-- `S`-linearity of `ladderDiffFun`. -/
theorem ladderDiffFun_smul (S : Type u) [CommRing S] (p q : ℕ) (n : ℤ) (s : S)
    (v : TagMod S (LadderBasis p q n)) :
    ladderDiffFun S p q n (s • v) = s • ladderDiffFun S p q n v := by
  unfold ladderDiffFun
  rw [castPart_smul, ladderDiffAux_smul]

/-- Cochain law `d² = 0` for `ladderDiffFun`. -/
theorem ladderDiffFun_sq (S : Type u) [CommRing S] (p q : ℕ) (n : ℤ)
    (v : TagMod S (LadderBasis p q n)) :
    ladderDiffFun S p q (n + 1) (ladderDiffFun S p q n v) = 0 := by
  have haux : ∀ {m : ℤ} (w : TagMod S (LadderBasis p q (m - 1 - 1))) (t : LadderBasis p q m),
      ladderDiffAux S p q (ladderDiffAux S p q w) t = 0 := by
    intro m w t; cases t <;> rfl
  have hcast : ∀ {a b : ℤ} (e : a = b) (u : TagMod S (LadderBasis p q (a - 1))),
      castPart (P := fun k => TagMod S (LadderBasis p q k)) e (ladderDiffAux S p q u) =
        ladderDiffAux S p q (castPart (P := fun k => TagMod S (LadderBasis p q k))
          (congrArg (· - 1) e) u) := by
    intro a b e u; cases e; rfl
  funext t
  unfold ladderDiffFun
  rw [hcast]
  exact haux _ t

end LadderBuild

/-- Graded `A_{p,q}`-action `A_{p,q}^i × M_{p,q}^j → M_{p,q}^{i+j}` on `LadderBasis p q`. -/
def ladderActFun (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    {i j : ℤ} (a : TagMod S (BiGenTag p q i)) (v : TagMod S (LadderBasis p q j)) :
    TagMod S (LadderBasis p q (i + j)) :=
  (if hi0 : i = 0 then
    a (castPart hi0.symm BiGenTag.one) •
      castPart (P := fun l => TagMod S (LadderBasis p q l))
        ((zero_add j).symm.trans (congrArg (· + j) hi0.symm)) v
  else 0) +
  (if hip : i = -(p : ℤ) then
    a (castPart hip.symm BiGenTag.x) •
      ladderXFun S p q (castPart (P := fun l => TagMod S (LadderBasis p q l))
        ((add_sub_cancel_left i j).symm.trans (congrArg (i + j - ·) hip)) v)
  else 0) +
  (if hiq : i = (q : ℤ) then
    a (castPart hiq.symm BiGenTag.y) •
      ladderYFun S hp hq (castPart (P := fun l => TagMod S (LadderBasis p q l))
        ((add_sub_cancel_left i j).symm.trans (congrArg (i + j - ·) hiq)) v)
  else 0)

section LadderActProofs

private theorem ladderXFun_add (S : Type u) [CommRing S] (p q : ℕ) {n : ℤ}
    (v w : TagMod S (LadderBasis p q (n - -(p : ℤ)))) :
    ladderXFun S p q (v + w) = ladderXFun S p q v + ladderXFun S p q w := by
  funext t
  cases t with
  | pk k => cases k <;> rfl
  | _ => exact (add_zero 0).symm

private theorem ladderXFun_smul (S : Type u) [CommRing S] (p q : ℕ) {n : ℤ} (s : S)
    (v : TagMod S (LadderBasis p q (n - -(p : ℤ)))) :
    ladderXFun S p q (s • v) = s • ladderXFun S p q v := by
  funext t
  cases t with
  | pk k => cases k <;> rfl
  | _ => exact (smul_zero s).symm

private theorem ladderYFun_add (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    {n : ℤ} (v w : TagMod S (LadderBasis p q (n - (q : ℤ)))) :
    ladderYFun S hp hq (v + w) = ladderYFun S hp hq v + ladderYFun S hp hq w := by
  funext t
  cases t with
  | e0 => rfl
  | qrj r j hj =>
    cases j with
    | zero => exact add_add_add_comm _ _ _ _
    | succ _ => rfl
  | _ => exact (add_zero 0).symm

private theorem ladderYFun_smul (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    {n : ℤ} (s : S) (v : TagMod S (LadderBasis p q (n - (q : ℤ)))) :
    ladderYFun S hp hq (s • v) = s • ladderYFun S hp hq v := by
  funext t
  cases t with
  | e0 => rfl
  | qrj r j hj =>
    cases j with
    | zero => exact (mul_add s _ _).symm
    | succ _ => rfl
  | _ => exact (smul_zero s).symm

/-- Right additivity of `ladderActFun`. -/
theorem ladderActFun_add_right (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p)
    (hq : 2 ≤ q) {i j : ℤ} (a : TagMod S (BiGenTag p q i))
    (v w : TagMod S (LadderBasis p q j)) :
    ladderActFun S hp hq a (v + w) = ladderActFun S hp hq a v + ladderActFun S hp hq a w := by
  have h3 : ∀ x₁ x₂ y₁ y₂ z₁ z₂ : TagMod S (LadderBasis p q (i + j)),
      (x₁ + x₂) + (y₁ + y₂) + (z₁ + z₂) = (x₁ + y₁ + z₁) + (x₂ + y₂ + z₂) :=
    fun x₁ x₂ y₁ y₂ z₁ z₂ =>
    (congrArg (· + (z₁ + z₂)) (add_add_add_comm x₁ x₂ y₁ y₂)).trans
      (add_add_add_comm (x₁ + y₁) (x₂ + y₂) z₁ z₂)
  unfold ladderActFun; refine Eq.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_)
    (h3 _ _ _ _ _ _)
  · by_cases h : i = 0
    · rw [dif_pos h, dif_pos h, dif_pos h, castPart_add, smul_add]
    · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  · by_cases h : i = -(p : ℤ)
    · rw [dif_pos h, dif_pos h, dif_pos h, castPart_add, ladderXFun_add, smul_add]
    · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  · by_cases h : i = (q : ℤ)
    · rw [dif_pos h, dif_pos h, dif_pos h, castPart_add, ladderYFun_add, smul_add]
    · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]

/-- Right `S`-linearity of `ladderActFun`. -/
theorem ladderActFun_smul_right (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p)
    (hq : 2 ≤ q) {i j : ℤ} (a : TagMod S (BiGenTag p q i)) (s : S)
    (v : TagMod S (LadderBasis p q j)) :
    ladderActFun S hp hq a (s • v) = s • ladderActFun S hp hq a v := by
  unfold ladderActFun; rw [smul_add, smul_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · by_cases h : i = 0
    · rw [dif_pos h, dif_pos h, castPart_smul, smul_comm]
    · rw [dif_neg h, dif_neg h, smul_zero]
  · by_cases h : i = -(p : ℤ)
    · rw [dif_pos h, dif_pos h, castPart_smul, ladderXFun_smul, smul_comm]
    · rw [dif_neg h, dif_neg h, smul_zero]
  · by_cases h : i = (q : ℤ)
    · rw [dif_pos h, dif_pos h, castPart_smul, ladderYFun_smul, smul_comm]
    · rw [dif_neg h, dif_neg h, smul_zero]

/-- Left additivity of `ladderActFun`. -/
theorem ladderActFun_add_left (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p)
    (hq : 2 ≤ q) {i j : ℤ} (a b : TagMod S (BiGenTag p q i))
    (v : TagMod S (LadderBasis p q j)) :
    ladderActFun S hp hq (a + b) v = ladderActFun S hp hq a v + ladderActFun S hp hq b v := by
  have ha : ∀ t : BiGenTag p q i, (a + b) t = a t + b t := fun _ => rfl
  have h3 : ∀ x₁ x₂ y₁ y₂ z₁ z₂ : TagMod S (LadderBasis p q (i + j)),
      (x₁ + x₂) + (y₁ + y₂) + (z₁ + z₂) = (x₁ + y₁ + z₁) + (x₂ + y₂ + z₂) :=
    fun x₁ x₂ y₁ y₂ z₁ z₂ =>
    (congrArg (· + (z₁ + z₂)) (add_add_add_comm x₁ x₂ y₁ y₂)).trans
      (add_add_add_comm (x₁ + y₁) (x₂ + y₂) z₁ z₂)
  unfold ladderActFun; refine Eq.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_)
    (h3 _ _ _ _ _ _)
  · by_cases h : i = 0
    · rw [dif_pos h, dif_pos h, dif_pos h, ha, add_smul]
    · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  · by_cases h : i = -(p : ℤ)
    · rw [dif_pos h, dif_pos h, dif_pos h, ha, add_smul]
    · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  · by_cases h : i = (q : ℤ)
    · rw [dif_pos h, dif_pos h, dif_pos h, ha, add_smul]
    · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]

/-- Left `S`-linearity of `ladderActFun`. -/
theorem ladderActFun_smul_left (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p)
    (hq : 2 ≤ q) {i j : ℤ} (s : S) (a : TagMod S (BiGenTag p q i))
    (v : TagMod S (LadderBasis p q j)) :
    ladderActFun S hp hq (s • a) v = s • ladderActFun S hp hq a v := by
  unfold ladderActFun
  have hs : ∀ t : BiGenTag p q i, (s • a) t = s * a t := fun _ => rfl
  rw [smul_add, smul_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · by_cases hi0 : i = 0
    · rw [dif_pos hi0, dif_pos hi0, hs, mul_smul]
    · rw [dif_neg hi0, dif_neg hi0, smul_zero]
  · by_cases hip : i = -(p : ℤ)
    · rw [dif_pos hip, dif_pos hip, hs, mul_smul]
    · rw [dif_neg hip, dif_neg hip, smul_zero]
  · by_cases hiq : i = (q : ℤ)
    · rw [dif_pos hiq, dif_pos hiq, hs, mul_smul]
    · rw [dif_neg hiq, dif_neg hiq, smul_zero]

private theorem ladderX_on_cob {S : Type u} [CommRing S] (p q : ℕ) {n : ℤ}
    (v : TagMod S (LadderBasis p q (n - -(p : ℤ))))
    (hvan : (∀ (e : -1 = n - -(p : ℤ)), v (castPart e LadderBasis.em1) = 0) ∧
      (∀ (k : ℕ) (e : -(((k : ℤ) + 1) * ((p : ℤ) + 1)) - 1 = n - -(p : ℤ)),
        v (castPart e (LadderBasis.ak k)) = 0)) :
    ladderXFun S p q v = 0 := by
  funext t
  cases t with
  | pk k =>
    cases k with
    | zero => exact hvan.1 _
    | succ k => exact hvan.2 k _
  | _ => rfl

private theorem ladderY_on_cob {S : Type u} [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    {n : ℤ} (v : TagMod S (LadderBasis p q (n - (q : ℤ))))
    (hvan : (∀ (k : ℕ) (e : -(((k : ℤ) + 1) * ((p : ℤ) + 1)) - 1 = n - (q : ℤ)),
        v (castPart e (LadderBasis.ak k)) = 0) ∧
      (∀ (r j : ℕ) (hj : j < if r = 0 then p else p + 1)
        (e : -(((r : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
          ((j : ℤ) + 1) * ((q : ℤ) - 1) - 1 = n - (q : ℤ)),
        v (castPart e (LadderBasis.brj r j hj)) = 0)) :
    ladderYFun S hp hq v = 0 := by
  funext t
  cases t with
  | e0 => exact hvan.2 0 (p - 1) (ladder_top_lt hp) _
  | qrj r j hj =>
    cases j with
    | zero =>
      change v _ + v _ = 0
      rw [hvan.1 _ _, hvan.2 _ _ _ _, add_zero]
    | succ j => exact hvan.2 r j (ladder_prev_lt hj) _
  | _ => rfl

private def IsPrimZero {S : Type u} [CommRing S] (p q : ℕ) {m : ℤ}
    (w : TagMod S (LadderBasis p q m)) : Prop :=
  (∀ (e : -1 = m), w (castPart e LadderBasis.em1) = 0) ∧
  (∀ (k : ℕ) (e : -(((k : ℤ) + 1) * ((p : ℤ) + 1)) - 1 = m),
    w (castPart e (LadderBasis.ak k)) = 0) ∧
  (∀ (r j : ℕ) (hj : j < if r = 0 then p else p + 1)
    (e : -(((r : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
      ((j : ℤ) + 1) * ((q : ℤ) - 1) - 1 = m),
    w (castPart e (LadderBasis.brj r j hj)) = 0)

private theorem isPrimZero_cast {S : Type u} [CommRing S] (p q : ℕ) {m n : ℤ} (h : m = n)
    {w : TagMod S (LadderBasis p q m)} (hw : IsPrimZero p q w) :
    IsPrimZero p q (castPart (P := fun l => TagMod S (LadderBasis p q l)) h w) := by
  subst h; exact hw

private theorem isPrimZero_smul {S : Type u} [CommRing S] (p q : ℕ) {m : ℤ} (s : S)
    {w : TagMod S (LadderBasis p q m)} (hw : IsPrimZero p q w) :
    IsPrimZero p q (s • w) :=
  ⟨fun e => by change s * w _ = 0; rw [hw.1 e, mul_zero],
   fun k e => by change s * w _ = 0; rw [hw.2.1 k e, mul_zero],
   fun r j hj e => by change s * w _ = 0; rw [hw.2.2 r j hj e, mul_zero]⟩

private theorem isPrimZero_add {S : Type u} [CommRing S] (p q : ℕ) {m : ℤ}
    {v w : TagMod S (LadderBasis p q m)} (hv : IsPrimZero p q v) (hw : IsPrimZero p q w) :
    IsPrimZero p q (v + w) :=
  ⟨fun e => by change v _ + w _ = 0; rw [hv.1 e, hw.1 e, add_zero],
   fun k e => by change v _ + w _ = 0; rw [hv.2.1 k e, hw.2.1 k e, add_zero],
   fun r j hj e => by change v _ + w _ = 0; rw [hv.2.2 r j hj e, hw.2.2 r j hj e, add_zero]⟩

private theorem isPrimZero_zero {S : Type u} [CommRing S] (p q : ℕ) {m : ℤ} :
    IsPrimZero p q (0 : TagMod S (LadderBasis p q m)) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

private theorem isPrimZero_diffAux {S : Type u} [CommRing S] (p q : ℕ) {m : ℤ}
    (u : TagMod S (LadderBasis p q (m - 1))) : IsPrimZero p q (ladderDiffAux S p q u) :=
  ⟨fun e => by subst e; rfl,
   fun k e => by subst e; rfl,
   fun r j hj e => by subst e; rfl⟩

private theorem isPrimZero_diff {S : Type u} [CommRing S] (p q : ℕ) (n : ℤ)
    (v : TagMod S (LadderBasis p q n)) : IsPrimZero p q (ladderDiffFun S p q n v) :=
  isPrimZero_diffAux p q _

private theorem isPrimZero_X {S : Type u} [CommRing S] (p q : ℕ) {n : ℤ}
    (v : TagMod S (LadderBasis p q (n - -(p : ℤ)))) :
    IsPrimZero p q (ladderXFun S p q v) :=
  ⟨fun e => by subst e; rfl,
   fun k e => by subst e; rfl,
   fun r j hj e => by subst e; rfl⟩

private theorem isPrimZero_Y {S : Type u} [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    {n : ℤ} (v : TagMod S (LadderBasis p q (n - (q : ℤ)))) :
    IsPrimZero p q (ladderYFun S hp hq v) :=
  ⟨fun e => by subst e; rfl,
   fun k e => by subst e; rfl,
   fun r j hj e => by subst e; rfl⟩

private theorem diffAux_of_isPrimZero {S : Type u} [CommRing S] (p q : ℕ) {m : ℤ}
    {u : TagMod S (LadderBasis p q (m - 1))} (hu : IsPrimZero p q u) :
    ladderDiffAux S p q u = 0 := by
  funext t
  cases t with
  | pk k => exact hu.2.1 k rfl
  | qrj r j hj => exact hu.2.2 r j hj rfl
  | _ => rfl

private theorem diff_of_isPrimZero {S : Type u} [CommRing S] (p q : ℕ) {n : ℤ}
    {w : TagMod S (LadderBasis p q n)} (hw : IsPrimZero p q w) :
    ladderDiffFun S p q n w = 0 :=
  diffAux_of_isPrimZero p q (isPrimZero_cast p q _ hw)

private theorem act_of_isPrimZero {S : Type u} [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    {i j : ℤ} (hi : i ≠ 0) (a : TagMod S (BiGenTag p q i))
    {w : TagMod S (LadderBasis p q j)} (hw : IsPrimZero p q w) :
    ladderActFun S hp hq a w = 0 := by
  unfold ladderActFun
  rw [dif_neg hi, zero_add]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero 0)
  · by_cases hip : i = -(p : ℤ)
    · rw [dif_pos hip]
      have hc := isPrimZero_cast p q (by omega : j = i + j - -(p : ℤ)) hw
      rw [ladderX_on_cob p q _ ⟨hc.1, hc.2.1⟩, smul_zero]
    · rw [dif_neg hip]
  · by_cases hiq : i = (q : ℤ)
    · rw [dif_pos hiq]
      have hc := isPrimZero_cast p q (by omega : j = i + j - (q : ℤ)) hw
      rw [ladderY_on_cob hp hq _ ⟨hc.2.1, hc.2.2⟩, smul_zero]
    · rw [dif_neg hiq]

private theorem isPrimZero_act {S : Type u} [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    {i j : ℤ} (hi : i ≠ 0) (a : TagMod S (BiGenTag p q i))
    (w : TagMod S (LadderBasis p q j)) :
    IsPrimZero p q (ladderActFun S hp hq a w) := by
  unfold ladderActFun
  rw [dif_neg hi, zero_add]
  refine isPrimZero_add p q ?_ ?_
  · split_ifs
    · exact isPrimZero_smul p q _ (isPrimZero_X p q _)
    · exact isPrimZero_zero p q
  · split_ifs
    · exact isPrimZero_smul p q _ (isPrimZero_Y hp hq _)
    · exact isPrimZero_zero p q

private theorem ladderAct_eq_scalar {S : Type u} [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    {j : ℤ} (a : TagMod S (BiGenTag p q 0)) (v : TagMod S (LadderBasis p q j)) :
    ladderActFun S hp hq a v =
      a BiGenTag.one • castPart (P := fun l => TagMod S (LadderBasis p q l))
        (zero_add j).symm v := by
  unfold ladderActFun
  have hp0 : (0 : ℤ) ≠ -(p : ℤ) := by omega
  have hq0 : (0 : ℤ) ≠ (q : ℤ) := by omega
  simp only [hp0, hq0, ↓reduceDIte, add_zero, castPart_rfl]

/-- Left unit action `1 · v = v` for `ladderActFun`. -/
theorem ladderActFun_one (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    {n : ℤ} (v : TagMod S (LadderBasis p q n)) :
    castPart (P := fun l => TagMod S (LadderBasis p q l)) (zero_add n)
      (ladderActFun S hp hq (fun _ : BiGenTag p q 0 => (1 : S)) v) = v := by
  rw [ladderAct_eq_scalar hp hq (fun _ : BiGenTag p q 0 => (1 : S)) v, one_smul, castPart_trans,
    castPart_rfl]

/-- Associativity `(a b) · v = a · (b · v)` for `ladderActFun` over `biGenMulFun`. -/
theorem ladderActFun_mul (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    {i j k : ℤ} (a : TagMod S (BiGenTag p q i)) (b : TagMod S (BiGenTag p q j))
    (v : TagMod S (LadderBasis p q k)) :
    ladderActFun S hp hq (biGenMulFun S p q a b) v =
      castPart (P := fun l => TagMod S (LadderBasis p q l)) (add_assoc i j k).symm
        (ladderActFun S hp hq a (ladderActFun S hp hq b v)) := by
  have hct : ∀ {l m : ℤ} (e : l = m) (c : TagMod S (BiGenTag p q l)) (t : BiGenTag p q m),
      (castPart (P := fun r => TagMod S (BiGenTag p q r)) e c) t = c (castPart e.symm t) := by
    intro l m e c t; cases e; rfl
  have hshift : ∀ {i₁ i₂ k₁ k₂ : ℤ} (e₁ : i₁ = i₂) (e₂ : k₁ = k₂)
      (c : TagMod S (BiGenTag p q i₁)) (w : TagMod S (LadderBasis p q k₁)),
      ladderActFun S hp hq (castPart (P := fun r => TagMod S (BiGenTag p q r)) e₁ c)
        (castPart (P := fun r => TagMod S (LadderBasis p q r)) e₂ w) =
      castPart (P := fun r => TagMod S (LadderBasis p q r)) (by omega : i₁ + k₁ = i₂ + k₂)
        (ladderActFun S hp hq c w) := by
    intro i₁ i₂ k₁ k₂ e₁ e₂ c w; cases e₁; cases e₂; rfl
  by_cases hi : i = 0
  · subst hi
    rw [ladderAct_eq_scalar hp hq, castPart_smul, castPart_trans]
    have hmul : biGenMulFun S p q a b =
        a BiGenTag.one • castPart (P := fun l => TagMod S (BiGenTag p q l))
          (zero_add j).symm b := funext fun t => by
      change biGenMulFun S p q a b t =
        a BiGenTag.one *
          (castPart (P := fun r => TagMod S (BiGenTag p q r)) (zero_add j).symm b) t
      rw [hct]; unfold biGenMulFun
      by_cases hj : j = 0
      · rw [dif_pos rfl, dif_pos hj, if_pos rfl, add_zero, castPart_rfl]
      · rw [dif_pos rfl, dif_neg hj, add_zero, castPart_rfl]
    rw [hmul, ladderActFun_smul_left]
    exact congrArg (a BiGenTag.one • ·) (hshift (zero_add j).symm rfl b v)
  · by_cases hj : j = 0
    · subst hj
      rw [ladderAct_eq_scalar hp hq, ladderActFun_smul_right]
      have hmul : biGenMulFun S p q a b =
          b BiGenTag.one • castPart (P := fun l => TagMod S (BiGenTag p q l))
            (add_zero i).symm a := funext fun t => by
        change biGenMulFun S p q a b t =
          b BiGenTag.one *
            (castPart (P := fun r => TagMod S (BiGenTag p q r)) (add_zero i).symm a) t
        rw [hct]; unfold biGenMulFun
        simp only [hi, ↓reduceDIte, zero_add, castPart_rfl]
        exact mul_comm _ _
      rw [hmul, ladderActFun_smul_left, castPart_smul]
      exact congrArg (b BiGenTag.one • ·) (by
        have h1 := hshift (add_zero i).symm rfl a v
        have h2 := hshift rfl (zero_add k).symm a v
        dsimp only [castPart_rfl] at h1 h2
        rw [h1, h2, castPart_trans])
    · have hmul0 : biGenMulFun S p q a b = 0 :=
        biGen_square_zero hp (Nat.le_of_succ_le hq) hi hj a b
      have hact0 := ladderActFun_smul_left S hp hq (0 : S)
        (0 : TagMod S (BiGenTag p q (i + j))) v
      rw [zero_smul, zero_smul] at hact0
      rw [hmul0, hact0,
        act_of_isPrimZero hp hq hi a (isPrimZero_act hp hq hj b v), castPart_zero]

/-- Graded Leibniz rule `d(a · v) = 0 · v + (-1)^i a · d(v)` for `ladderActFun`. -/
theorem ladderActFun_leibniz (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    {i j : ℤ} (a : TagMod S (BiGenTag p q i)) (v : TagMod S (LadderBasis p q j)) :
    ladderDiffFun S p q (i + j) (ladderActFun S hp hq a v) =
      castPart (P := fun l => TagMod S (LadderBasis p q l)) (add_right_comm i 1 j)
        (ladderActFun S hp hq (0 : TagMod S (BiGenTag p q (i + 1))) v) +
      koszulSign i • castPart (P := fun l => TagMod S (LadderBasis p q l))
        (add_assoc i j 1).symm (ladderActFun S hp hq a (ladderDiffFun S p q j v)) := by
  have hact0 := ladderActFun_smul_left S hp hq (0 : S)
    (0 : TagMod S (BiGenTag p q (i + 1))) v
  rw [zero_smul, zero_smul] at hact0
  rw [hact0, castPart_zero, zero_add]
  by_cases hi : i = 0
  · subst hi
    rw [ladderAct_eq_scalar hp hq, ladderAct_eq_scalar hp hq, koszulSign_zero, one_zsmul,
      ladderDiffFun_smul, castPart_smul]
    congr 1
    have hdcast : ∀ (m n : ℤ) (e : m = n) (w : TagMod S (LadderBasis p q m)),
        ladderDiffFun S p q n (castPart (P := fun l => TagMod S (LadderBasis p q l)) e w) =
          castPart (P := fun l => TagMod S (LadderBasis p q l)) (congrArg (· + 1) e)
            (ladderDiffFun S p q m w) := by
      intro m n e w; subst e; rfl
    rw [hdcast j (0 + j) (zero_add j).symm v, castPart_trans]
  · rw [diff_of_isPrimZero p q (isPrimZero_act hp hq hi a v),
      act_of_isPrimZero hp hq hi a (isPrimZero_diff p q j v), castPart_zero, smul_zero]

end LadderActProofs

/-- The shared-ladder bounded-above degreewise finite-free left dg-`A_{p,q}`-module `M_{p,q}`
(for `p ≥ 1`, `q ≥ 2`), with `M_{p,q}^n = 0` for `n > 0`, degreewise `S`-rank at most `3`, and
cohomology `S` in degrees `-1` and `0` and `0` elsewhere. -/
def ladderDGMod (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    DGModule (biGenDGAlg S hp (Nat.le_of_succ_le hq)) where
  part n := TagMod S (LadderBasis p q n)
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  d n :=
    { toFun := ladderDiffFun S p q n
      map_add' := ladderDiffFun_add S p q n
      map_smul' := ladderDiffFun_smul S p q n }
  d_sq := ladderDiffFun_sq S p q
  act :=
    { toFun := fun a =>
        { toFun := fun v => ladderActFun S hp hq a v
          map_add' := ladderActFun_add_right S hp hq a
          map_smul' := ladderActFun_smul_right S hp hq a }
      map_add' := fun a b => LinearMap.ext (ladderActFun_add_left S hp hq a b)
      map_smul' := fun s a => LinearMap.ext (ladderActFun_smul_left S hp hq s a) }
  one_act := ladderActFun_one S hp hq
  mul_act := ladderActFun_mul S hp hq
  leibniz := ladderActFun_leibniz S hp hq

section LadderProperties

private def ladderCode {p q : ℕ} {m : ℤ} : LadderBasis p q m → Fin 6
  | .e0 => 0
  | .em1 => 1
  | .pk _ => 2
  | .ak _ => 3
  | .qrj _ _ _ => 4
  | .brj _ _ _ => 5

private theorem ladderBasis_rank_bound (p q : ℕ) (hp : 1 ≤ p) (hq : 2 ≤ q) (n : ℤ) :
    ∃ (k : ℕ), k ≤ (if q = 2 then 3 else 2) ∧ Nonempty (LadderBasis p q n ≃ Fin k) := by
  let t : ℤ := (p : ℤ) + 1; let s : ℤ := (q : ℤ) - 1
  have hrj_u : ∀ r₁ j₁ r₂ j₂ : ℕ, j₁ < (if r₁ = 0 then p else p + 1) →
      j₂ < (if r₂ = 0 then p else p + 1) →
      -(((r₁ : ℤ) + 1) * s * t) + ((j₁ : ℤ) + 1) * s =
        -(((r₂ : ℤ) + 1) * s * t) + ((j₂ : ℤ) + 1) * s → r₁ = r₂ ∧ j₁ = j₂ := by
    intro r₁ j₁ r₂ j₂ h₁ h₂ h
    have heq := mul_right_cancel₀ (by omega : s ≠ 0) (show (-(((r₁ : ℤ) + 1) * t) +
      ((j₁ : ℤ) + 1)) * s = (-(((r₂ : ℤ) + 1) * t) + ((j₂ : ℤ) + 1)) * s by linear_combination h)
    have : (j₁ : ℤ) < t := by split_ifs at h₁ <;> omega
    have : (j₂ : ℤ) < t := by split_ifs at h₂ <;> omega
    have hr : (r₁ : ℤ) = (r₂ : ℤ) := by
      by_contra hne; rcases lt_or_gt_of_ne hne with h' | h'
      · have : ((r₂ : ℤ) - (r₁ : ℤ)) * t ≥ t := by nlinarith [show (2 : ℤ) ≤ t by omega]
        nlinarith
      · have : ((r₁ : ℤ) - (r₂ : ℤ)) * t ≥ t := by nlinarith [show (2 : ℤ) ≤ t by omega]
        nlinarith
    cases Int.ofNat.inj hr; exact ⟨rfl, by omega⟩
  have hcode_inj : Function.Injective (@ladderCode p q n) := by
    have hgen : ∀ m₁ m₂ (b₁ : LadderBasis p q m₁) (b₂ : LadderBasis p q m₂) (hm : m₁ = m₂),
        ladderCode b₁ = ladderCode b₂ → castPart hm b₁ = b₂ := by
      intro m₁ m₂ b₁ b₂ hm hc; cases b₁ <;> cases b₂
      all_goals first
        | exact absurd (congrArg Fin.val hc) (by dsimp only [ladderCode]; omega) | skip
      · cases hm; rfl
      · cases hm; rfl
      · rename_i k₁ k₂
        have := mul_right_cancel₀ (by omega : t ≠ 0) (neg_inj.mp hm)
        obtain rfl : k₁ = k₂ := by omega
        cases hm; rfl
      · rename_i k₁ k₂
        have := mul_right_cancel₀ (by omega : t ≠ 0)
          (show ((k₁ : ℤ) + 1) * t = ((k₂ : ℤ) + 1) * t by linarith)
        obtain rfl : k₁ = k₂ := by omega
        cases hm; rfl
      · rename_i r₁ j₁ h₁ r₂ j₂ h₂; obtain ⟨rfl, rfl⟩ := hrj_u r₁ j₁ r₂ j₂ h₁ h₂ hm; cases hm; rfl
      · rename_i r₁ j₁ h₁ r₂ j₂ h₂
        obtain ⟨rfl, rfl⟩ := hrj_u r₁ j₁ r₂ j₂ h₁ h₂ (by linarith); cases hm; rfl
    exact fun b₁ b₂ hc => hgen n n b₁ b₂ rfl hc
  let code : LadderBasis p q n → Fin 6 := @ladderCode p q n
  have : Finite (LadderBasis p q n) := Finite.of_injective code hcode_inj
  let _ : Fintype (LadderBasis p q n) := Fintype.ofFinite _
  refine ⟨Fintype.card (LadderBasis p q n), ?_, ⟨Fintype.equivFin _⟩⟩
  have himg : ∀ S₀ : Finset (Fin 6), (∀ b, code b ∈ S₀) →
      Fintype.card (LadderBasis p q n) ≤ S₀.card := fun S₀ hS₀ =>
    (Finset.card_image_of_injective Finset.univ hcode_inj).symm.trans_le
      (Finset.card_le_card fun _ hc => by
        rcases Finset.mem_image.mp hc with ⟨b, _, rfl⟩; exact hS₀ b)
  have hdeg : ∀ (m : ℤ) (b : LadderBasis p q m),
      (ladderCode b = 0 → m = 0) ∧ (ladderCode b = 1 → m = -1) ∧
      (ladderCode b = 2 → m ≤ -2 ∧ t ∣ m) ∧ (ladderCode b = 3 → m ≤ -3 ∧ t ∣ (m + 1)) ∧
      (ladderCode b = 4 → m ≤ -s ∧ s ∣ m) ∧ (ladderCode b = 5 → m ≤ -s - 1 ∧ s ∣ (m + 1)) := by
    have hrj_le : ∀ r j : ℕ, j < (if r = 0 then p else p + 1) →
        -(((r : ℤ) + 1) * s * t) + ((j : ℤ) + 1) * s ≤ -s := fun r j hj => by
      have hlt : (j : ℤ) + 1 ≤ ((r : ℤ) + 1) * t - 1 := by
        by_cases hr : r = 0
        · subst hr; rw [if_pos rfl] at hj; push_cast; omega
        · rw [if_neg hr] at hj; nlinarith [show (1 : ℤ) ≤ r by omega, show (2 : ℤ) ≤ t by omega]
      nlinarith [show (1 : ℤ) ≤ s by omega]
    intro m b
    cases b <;> refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
        fun h => ?_⟩ <;>
      first | rfl | exact absurd (congrArg Fin.val h) (by dsimp only [ladderCode]; omega) | skip
    · exact ⟨by nlinarith [show (2 : ℤ) ≤ t by omega], ⟨-((_ : ℤ) + 1), by ring⟩⟩
    · exact ⟨by nlinarith [show (2 : ℤ) ≤ t by omega], ⟨-((_ : ℤ) + 1), by ring⟩⟩
    · rename_i r j hj; exact ⟨hrj_le r j hj, ⟨-(((r : ℤ) + 1) * t) + (j + 1), by ring⟩⟩
    · rename_i r j hj
      exact ⟨by have := hrj_le r j hj; dsimp only [s, t] at this; omega,
        ⟨-(((r : ℤ) + 1) * t) + (j + 1), by ring⟩⟩
  have h23 : ∀ b₁ b₂, code b₁ = 2 → code b₂ = 3 → False := fun b₁ b₂ h2 h3 => by
    have hd : t ∣ (1 : ℤ) := by
      have := dvd_sub ((hdeg n b₂).2.2.2.1 h3).2 ((hdeg n b₁).2.2.1 h2).2
      rwa [add_sub_cancel_left] at this
    have := Int.le_of_dvd one_pos hd; omega
  have hfin6 : ∀ c : Fin 6, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := fun c => by
    have := c.2
    rcases (show c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 2 ∨ c.1 = 3 ∨ c.1 = 4 ∨ c.1 = 5 by omega) with
      h | h | h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h)))))
  have hc1 : ∀ a : Fin 6, ({a} : Finset (Fin 6)).card ≤ 1 := fun _ => le_rfl
  have hc2 : ∀ a b : Fin 6, ({a, b} : Finset (Fin 6)).card ≤ 2 := fun _ _ =>
    Finset.card_insert_le _ _
  have hc3 : ∀ a b c : Fin 6, ({a, b, c} : Finset (Fin 6)).card ≤ 3 := fun _ _ _ =>
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
  have hpos : 0 ≤ n → Fintype.card (LadderBasis p q n) ≤ 1 := fun hn =>
    (himg {0} fun b => Finset.mem_singleton.mpr (by
      have d := hdeg n b; have : (1 : ℤ) ≤ s := by omega
      rcases hfin6 (code b) with h | h | h | h | h | h
      · exact h
      · have := d.2.1 h; omega
      · have := (d.2.2.1 h).1; omega
      · have := (d.2.2.2.1 h).1; omega
      · have := (d.2.2.2.2.1 h).1; omega
      · have := (d.2.2.2.2.2 h).1; omega)).trans (hc1 0)
  by_cases hn0 : 0 ≤ n
  · exact (hpos hn0).trans (by split_ifs <;> omega)
  · by_cases hn1 : n = -1
    · refine (himg (if q = 2 then {1, 4} else {1}) fun b => ?_).trans
        (by split_ifs <;> [exact (hc2 1 4).trans (by omega); exact (hc1 1).trans (by omega)])
      have d := hdeg n b
      have h14 : code b = 1 ∨ code b = 4 := by
        have : (1 : ℤ) ≤ s := by omega
        rcases hfin6 (code b) with h | h | h | h | h | h
        · have := d.1 h; omega
        · exact Or.inl h
        · have := (d.2.2.1 h).1; omega
        · have := (d.2.2.2.1 h).1; omega
        · exact Or.inr h
        · have := (d.2.2.2.2.2 h).1; omega
      split_ifs with hq2
      · rwa [Finset.mem_insert, Finset.mem_singleton]
      · refine Finset.mem_singleton.mpr (h14.resolve_right fun h4 => ?_)
        have := (d.2.2.2.2.1 h4).1; dsimp only [s] at this; omega
    · have h23p : ∃ c₁ : Fin 6, (c₁ = 2 ∨ c₁ = 3) ∧ ∀ b, code b = 2 ∨ code b = 3 → code b = c₁ :=
        if h : ∃ b, code b = 2 then ⟨2, Or.inl rfl, fun b hb =>
          hb.elim id fun h3 => (h23 h.choose b h.choose_spec h3).elim⟩
        else ⟨3, Or.inr rfl, fun b hb => hb.elim (fun h2 => (h ⟨b, h2⟩).elim) id⟩
      rcases h23p with ⟨c₁, _, hc₁⟩
      by_cases hq2 : q = 2
      · rw [if_pos hq2]; refine (himg {c₁, 4, 5} fun b => ?_).trans (hc3 c₁ 4 5)
        have d := hdeg n b; simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hfin6 (code b) with h | h | h | h | h | h
        · have := d.1 h; omega
        · have := d.2.1 h; omega
        · exact Or.inl (hc₁ b (Or.inl h))
        · exact Or.inl (hc₁ b (Or.inr h))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rw [if_neg hq2]
        have h45p : ∃ c₂ : Fin 6, ∀ b, code b = 4 ∨ code b = 5 → code b = c₂ :=
          if h : ∃ b, code b = 4 then ⟨4, fun b hb => hb.elim id fun h5 => by
            rcases h with ⟨b₁, h4⟩
            have hd := dvd_sub ((hdeg n b).2.2.2.2.2 h5).2 ((hdeg n b₁).2.2.2.2.1 h4).2
            rw [add_sub_cancel_left] at hd; have := Int.le_of_dvd one_pos hd; omega⟩
          else ⟨5, fun b hb => hb.elim (fun h4 => (h ⟨b, h4⟩).elim) id⟩
        rcases h45p with ⟨c₂, hc₂⟩
        refine (himg {c₁, c₂} fun b => ?_).trans (hc2 c₁ c₂)
        have d := hdeg n b; simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hfin6 (code b) with h | h | h | h | h | h
        · have := d.1 h; omega
        · have := d.2.1 h; omega
        · exact Or.inl (hc₁ b (Or.inl h))
        · exact Or.inl (hc₁ b (Or.inr h))
        · exact Or.inr (hc₂ b (Or.inl h))
        · exact Or.inr (hc₂ b (Or.inr h))

private def ladderSingle (S : Type u) [CommRing S] (p q : ℕ) {n : ℤ}
    (b : LadderBasis p q n) : TagMod S (LadderBasis p q n) :=
  fun b' => if ladderCode b' = ladderCode b then 1 else 0

private theorem ladderBasis_ne_of_kind {p q : ℕ} {m₁ m₂ : ℤ} (b₁ : LadderBasis p q m₁)
    (b₂ : LadderBasis p q m₂) (e : m₁ = m₂) (hkind : (ladderCode b₁).1 ≠ (ladderCode b₂).1) :
    castPart e b₁ ≠ b₂ := by
  subst e
  intro h
  subst h
  exact hkind rfl

private theorem ladderBasis_ak_inj {p q : ℕ} {k₁ k₂ : ℕ}
    (e : -(((k₁ : ℤ) + 1) * ((p : ℤ) + 1)) - 1 = -(((k₂ : ℤ) + 1) * ((p : ℤ) + 1)) - 1)
    (_ : castPart e (LadderBasis.ak (p := p) (q := q) k₁) = LadderBasis.ak k₂) :
    k₁ = k₂ := by
  have : (k₁ : ℤ) + 1 = (k₂ : ℤ) + 1 := mul_right_cancel₀ (by omega : ((p : ℤ) + 1) ≠ 0) (by omega)
  omega

private theorem ladderBasis_brj_inj {p q : ℕ} (_ : 1 ≤ p) (hq : 2 ≤ q) {r₁ j₁ r₂ j₂ : ℕ}
    {h₁ : j₁ < if r₁ = 0 then p else p + 1} {h₂ : j₂ < if r₂ = 0 then p else p + 1}
    (e : -(((r₁ : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) + ((j₁ : ℤ) + 1) * ((q : ℤ) - 1) - 1 =
      -(((r₂ : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) + ((j₂ : ℤ) + 1) * ((q : ℤ) - 1) - 1) :
    r₁ = r₂ ∧ j₁ = j₂ := by
  let t : ℤ := (p : ℤ) + 1
  let s : ℤ := (q : ℤ) - 1
  have hs : s ≠ 0 := by omega
  have hmul : (-(((r₁ : ℤ) + 1) * t) + ((j₁ : ℤ) + 1)) * s =
      (-(((r₂ : ℤ) + 1) * t) + ((j₂ : ℤ) + 1)) * s := by linear_combination e
  have heq := mul_right_cancel₀ hs hmul
  have hj₁ : (j₁ : ℤ) < t := by split_ifs at h₁ <;> omega
  have hj₂ : (j₂ : ℤ) < t := by split_ifs at h₂ <;> omega
  have hr : (r₁ : ℤ) = (r₂ : ℤ) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((r₂ : ℤ) - (r₁ : ℤ)) * t ≥ t := by nlinarith
      nlinarith
    · have : ((r₁ : ℤ) - (r₂ : ℤ)) * t ≥ t := by nlinarith
      nlinarith
  have hrn : r₁ = r₂ := Int.ofNat.inj hr
  subst hrn
  exact ⟨rfl, by omega⟩

private theorem ladderCode_inj {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) {n : ℤ} :
    Function.Injective (@ladderCode p q n) := by
  have hgen : ∀ (m₁ m₂ : ℤ) (b₁ : LadderBasis p q m₁) (b₂ : LadderBasis p q m₂) (hm : m₁ = m₂),
      ladderCode b₁ = ladderCode b₂ → castPart hm b₁ = b₂ := by
    intro m₁ m₂ b₁ b₂ hm hc
    cases b₁ <;> cases b₂
    all_goals first
      | (exfalso; exact absurd (congrArg Fin.val hc)
          (by dsimp only [ladderCode]; omega))
      | skip
    · cases hm; rfl
    · cases hm; rfl
    · rename_i k₁ k₂
      have h1 : (k₁ : ℤ) + 1 = (k₂ : ℤ) + 1 :=
        mul_right_cancel₀ (by omega : ((p : ℤ) + 1) ≠ 0) (neg_inj.mp hm)
      have hk : k₁ = k₂ := by omega
      subst hk; cases hm; rfl
    · rename_i k₁ k₂
      have h1 : (k₁ : ℤ) + 1 = (k₂ : ℤ) + 1 :=
        mul_right_cancel₀ (by omega : ((p : ℤ) + 1) ≠ 0) (by omega)
      have hk : k₁ = k₂ := by omega
      subst hk; cases hm; rfl
    · rename_i r₁ j₁ h₁ r₂ j₂ h₂
      have hm' : -(((r₁ : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
          ((j₁ : ℤ) + 1) * ((q : ℤ) - 1) - 1 =
          -(((r₂ : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
          ((j₂ : ℤ) + 1) * ((q : ℤ) - 1) - 1 := by omega
      obtain ⟨hr, hj⟩ := ladderBasis_brj_inj hp hq hm' (h₁ := h₁) (h₂ := h₂)
      subst hr; subst hj; cases hm; rfl
    · rename_i r₁ j₁ h₁ r₂ j₂ h₂
      obtain ⟨hr, hj⟩ := ladderBasis_brj_inj hp hq hm (h₁ := h₁) (h₂ := h₂)
      subst hr; subst hj; cases hm; rfl
  exact fun b₁ b₂ hc => hgen n n b₁ b₂ rfl hc

private theorem ladderSingle_apply_cast_eq {S : Type u} [CommRing S] (p q : ℕ) {m n : ℤ}
    (e : m = n) (b : LadderBasis p q n) (b' : LadderBasis p q m)
    (heq : castPart e b' = b) :
    ladderSingle S p q b (castPart e b') = 1 :=
  if_pos (congrArg ladderCode heq)

private theorem ladderSingle_apply_cast_ne {S : Type u} [CommRing S] {p q : ℕ}
    (hp : 1 ≤ p) (hq : 2 ≤ q) {m n : ℤ}
    (e : m = n) (b : LadderBasis p q n) (b' : LadderBasis p q m)
    (hne : castPart e b' ≠ b) :
    ladderSingle S p q b (castPart e b') = 0 :=
  if_neg fun hc => hne (ladderCode_inj hp hq hc)

private theorem ladderSingle_eq_one {S : Type u} [CommRing S] (p q : ℕ) {m n : ℤ}
    (b : LadderBasis p q n) (u : LadderBasis p q m) (e : m = n)
    (hc : ladderCode u = ladderCode b) :
    ladderSingle S p q b (castPart e u) = 1 := by subst e; exact if_pos hc

private theorem ladderSingle_of_kind {S : Type u} [CommRing S] (p q : ℕ) {m n : ℤ}
    (b : LadderBasis p q n) (u : LadderBasis p q m) (e : m = n)
    (hne : (ladderCode u).1 ≠ (ladderCode b).1) :
    ladderSingle S p q b (castPart e u) = 0 := by
  subst e; exact if_neg fun h => hne (congrArg Fin.val h)

private theorem ladder_d_ak (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    (k : ℕ) :
    (ladderDGMod S hp hq).d _ (ladderSingle S p q (LadderBasis.ak k)) =
      castPart (P := fun r => TagMod S (LadderBasis p q r)) (by ring)
        (ladderSingle S p q (LadderBasis.pk k)) := by
  have h1 : ∀ {l m : ℤ} (e : l = m) (w : TagMod S (LadderBasis p q l)) (u : LadderBasis p q m),
      (castPart (P := fun r => TagMod S (LadderBasis p q r)) e w) u = w (castPart e.symm u) := by
    intro l m e w u; cases e; rfl
  let dg : ℤ := -(((k : ℤ) + 1) * ((p : ℤ) + 1))
  have hgen : ∀ (m : ℤ) (u : LadderBasis p q m) (em : m = dg - 1 + 1),
      (ladderDGMod S hp hq).d (dg - 1)
        (ladderSingle S p q (LadderBasis.ak k)) (castPart em u) =
      (castPart (P := fun r => TagMod S (LadderBasis p q r)) (sub_add_cancel dg 1).symm
        (ladderSingle S p q (LadderBasis.pk k))) (castPart em u) := by
    intro m u em; rw [h1, castPart_trans]
    have hd : ∀ {m' : ℤ} (u' : LadderBasis p q m') (e' : m' = dg - 1 + 1),
        (ladderDGMod S hp hq).d (dg - 1)
          (ladderSingle S p q (LadderBasis.ak k)) (castPart e' u') =
        ladderDiffAux S p q
          (castPart (P := fun r => TagMod S (LadderBasis p q r)) (by omega)
            (ladderSingle S p q (LadderBasis.ak k))) u' := by intro _ _ e'; subst e'; rfl
    rw [hd u em]
    cases u with
    | pk k' =>
      dsimp only [ladderDiffAux]; rw [h1]
      have heq_deg : -(((k' : ℤ) + 1) * ((p : ℤ) + 1)) = dg := em.trans (sub_add_cancel dg 1)
      have := mul_right_cancel₀ (by omega : ((p : ℤ) + 1) ≠ 0) (neg_inj.mp heq_deg)
      obtain rfl : k' = k := by omega
      exact (ladderSingle_apply_cast_eq (S := S) p q _ _ _ rfl).trans
        (ladderSingle_apply_cast_eq (S := S) p q _ _ _ rfl).symm
    | qrj _ _ _ =>
      dsimp only [ladderDiffAux]; rw [h1]
      rw [ladderSingle_of_kind p q _ _ _ (by change 5 ≠ 3; omega),
        ladderSingle_of_kind p q _ _ _ (by change 4 ≠ 2; omega)]
    | e0 => exact (ladderSingle_of_kind p q _ _ _ (by change 0 ≠ 2; omega)).symm
    | em1 => exact (ladderSingle_of_kind p q _ _ _ (by change 1 ≠ 2; omega)).symm
    | ak _ => exact (ladderSingle_of_kind p q _ _ _ (by change 3 ≠ 2; omega)).symm
    | brj _ _ _ => exact (ladderSingle_of_kind p q _ _ _ (by change 5 ≠ 2; omega)).symm
  exact funext fun t => hgen _ t rfl

private theorem ladder_d_brj (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    (r j : ℕ) (hj : j < if r = 0 then p else p + 1) :
    (ladderDGMod S hp hq).d _ (ladderSingle S p q (LadderBasis.brj r j hj)) =
      castPart (P := fun l => TagMod S (LadderBasis p q l)) (by ring)
        (ladderSingle S p q (LadderBasis.qrj r j hj)) := by
  have h1 : ∀ {l m : ℤ} (e : l = m) (w : TagMod S (LadderBasis p q l)) (u : LadderBasis p q m),
      (castPart (P := fun l => TagMod S (LadderBasis p q l)) e w) u = w (castPart e.symm u) := by
    intro l m e w u; cases e; rfl
  let dg := -(((r : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) + ((j : ℤ) + 1) * ((q : ℤ) - 1)
  have hgen : ∀ (m : ℤ) (u : LadderBasis p q m) (em : m = dg - 1 + 1),
      (ladderDGMod S hp hq).d (dg - 1)
        (ladderSingle S p q (LadderBasis.brj r j hj)) (castPart em u) =
      (castPart (P := fun l => TagMod S (LadderBasis p q l)) (sub_add_cancel dg 1).symm
        (ladderSingle S p q (LadderBasis.qrj r j hj))) (castPart em u) := by
    intro m u em; rw [h1, castPart_trans]
    have hd : ∀ {m' : ℤ} (u' : LadderBasis p q m') (e' : m' = dg - 1 + 1),
        (ladderDGMod S hp hq).d (dg - 1)
          (ladderSingle S p q (LadderBasis.brj r j hj)) (castPart e' u') =
        ladderDiffAux S p q
          (castPart (P := fun l => TagMod S (LadderBasis p q l)) (by omega)
            (ladderSingle S p q (LadderBasis.brj r j hj))) u' := by intro _ _ e'; subst e'; rfl
    rw [hd u em]
    cases u with
    | qrj r' j' hj' =>
      dsimp only [ladderDiffAux]; rw [h1]
      obtain ⟨rfl, rfl⟩ := ladderBasis_brj_inj hp hq (by omega) (h₁ := hj') (h₂ := hj)
      exact (ladderSingle_apply_cast_eq (S := S) p q _ _ _ rfl).trans
        (ladderSingle_apply_cast_eq (S := S) p q _ _ _ rfl).symm
    | pk _ =>
      dsimp only [ladderDiffAux]; rw [h1]
      rw [ladderSingle_of_kind p q _ _ _ (by change 3 ≠ 5; omega),
        ladderSingle_of_kind p q _ _ _ (by change 2 ≠ 4; omega)]
    | e0 => exact (ladderSingle_of_kind p q _ _ _ (by change 0 ≠ 4; omega)).symm
    | em1 => exact (ladderSingle_of_kind p q _ _ _ (by change 1 ≠ 4; omega)).symm
    | ak _ => exact (ladderSingle_of_kind p q _ _ _ (by change 3 ≠ 4; omega)).symm
    | brj _ _ _ => exact (ladderSingle_of_kind p q _ _ _ (by change 5 ≠ 4; omega)).symm
  exact funext fun t => hgen _ t rfl

private theorem ladder_actX_eq (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    {k : ℤ} (v : TagMod S (LadderBasis p q k)) :
    (ladderDGMod S hp hq).act (biGenX S hp (Nat.le_of_succ_le hq)) v =
      ladderXFun S p q (castPart (P := fun l => TagMod S (LadderBasis p q l))
        (add_sub_cancel_left (-(p : ℤ)) k).symm v) := by
  change ladderActFun S hp hq (fun _ => (1 : S)) v = _
  unfold ladderActFun
  rw [dif_neg (by omega), dif_pos rfl, dif_neg (by omega), zero_add, add_zero, one_smul]

private theorem ladder_actY_eq (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    {k : ℤ} (v : TagMod S (LadderBasis p q k)) :
    (ladderDGMod S hp hq).act (biGenY S hp (Nat.le_of_succ_le hq)) v =
      ladderYFun S hp hq (castPart (P := fun l => TagMod S (LadderBasis p q l))
        (add_sub_cancel_left (q : ℤ) k).symm v) := by
  change ladderActFun S hp hq (fun _ => (1 : S)) v = _
  unfold ladderActFun
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl, zero_add, zero_add, one_smul]

private theorem ladder_divmod_step {r p j : ℕ} (hlt : j + 1 < r * (p + 1) - 1) :
    (j % (p + 1) < p ∧ r - 1 - (j + 1) / (p + 1) = r - 1 - j / (p + 1) ∧
        (j + 1) % (p + 1) = j % (p + 1) + 1) ∨
    (j % (p + 1) = p ∧ 1 ≤ r - 1 - j / (p + 1) ∧
        r - 1 - j / (p + 1) = r - 1 - (j + 1) / (p + 1) + 1 ∧ (j + 1) % (p + 1) = 0) := by
  have hmod : j % (p + 1) < p + 1 := Nat.mod_lt j (Nat.succ_pos p)
  have hdm : (p + 1) * (j / (p + 1)) + j % (p + 1) = j := Nat.div_add_mod j (p + 1)
  by_cases hjp : j % (p + 1) < p
  · left
    have h1 : j + 1 = (p + 1) * (j / (p + 1)) + (j % (p + 1) + 1) := by omega
    have hd : (j + 1) / (p + 1) = j / (p + 1) := by
      rw [h1, Nat.mul_add_div (Nat.succ_pos p),
        Nat.div_eq_of_lt (show j % (p + 1) + 1 < p + 1 by omega), add_zero]
    have hm : (j + 1) % (p + 1) = j % (p + 1) + 1 := by
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hjp, congrArg (r - 1 - ·) hd, hm⟩
  · right
    have hjp' : j % (p + 1) = p := by omega
    have h1 : j + 1 = (j / (p + 1) + 1) * (p + 1) := by
      rw [Nat.add_mul, one_mul, mul_comm (j / (p + 1))]; omega
    have hd : (j + 1) / (p + 1) = j / (p + 1) + 1 := by
      rw [h1, Nat.mul_div_cancel _ (Nat.succ_pos p)]
    have hm : (j + 1) % (p + 1) = 0 := by rw [h1, Nat.mul_mod_left]
    have hdle : j / (p + 1) + 1 ≤ r - 1 := by
      have hlt' : (j + 1) / (p + 1) < r :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < p + 1)).mpr (by omega)
      rw [hd] at hlt'; omega
    have h1le : 1 ≤ r - 1 - j / (p + 1) := Nat.le_sub_of_add_le' hdle
    exact ⟨hjp', h1le, by
      rw [hd, ← Nat.sub_sub]; exact (Nat.sub_add_cancel h1le).symm, hm⟩

private theorem ladder_qrj_deg_neg {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) (r' j' : ℕ)
    (hj' : j' < if r' = 0 then p else p + 1) :
    -(((r' : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) + ((j' : ℤ) + 1) * ((q : ℤ) - 1) ≤ -1 := by
  have _ := hp
  have hlt : (j' : ℤ) + 1 < ((r' : ℤ) + 1) * ((p : ℤ) + 1) := by
    by_cases hr' : r' = 0
    · subst hr'; rw [if_pos rfl] at hj'; push_cast; omega
    · rw [if_neg hr'] at hj'
      have := Int.mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ (r' : ℤ) + 1 by omega)
        (show (0 : ℤ) ≤ (p : ℤ) + 1 by omega)
      omega
  have := Int.mul_le_mul_of_nonneg_right
    (show ((j' : ℤ) + 1) - ((r' : ℤ) + 1) * ((p : ℤ) + 1) ≤ -1 by omega)
    (show (0 : ℤ) ≤ (q : ℤ) - 1 by omega)
  have hrew : -(((r' : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) + ((j' : ℤ) + 1) * ((q : ℤ) - 1) =
      (((j' : ℤ) + 1) - ((r' : ℤ) + 1) * ((p : ℤ) + 1)) * ((q : ℤ) - 1) := by ring
  omega

private theorem ladder_top_y (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    {r : ℕ} (hr : 1 ≤ r) (etop : (q : ℤ) + (-(↑r * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
      ((((r * (p + 1) - 2 : ℕ) : ℤ) + 1) * ((q : ℤ) - 1)) - 1) = 0)
    (r₀ j₀ : ℕ) (hr₀ : r₀ = 0) (hj₀ : j₀ = p - 1)
    (hjtop : j₀ < if r₀ = 0 then p else p + 1)
    (edtop : -(((r₀ : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
      ((j₀ : ℤ) + 1) * ((q : ℤ) - 1) - 1 =
      -(↑r * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
      ((((r * (p + 1) - 2 : ℕ) : ℤ) + 1) * ((q : ℤ) - 1)) - 1) :
    castPart (P := (ladderDGMod S hp hq).part) etop
      ((ladderDGMod S hp hq).act (biGenY S hp (Nat.le_of_succ_le hq))
        (castPart (P := fun l => TagMod S (LadderBasis p q l)) edtop
          (ladderSingle S p q (LadderBasis.brj r₀ j₀ hjtop)))) =
      ladderSingle S p q LadderBasis.e0 := by
  have _ := hr
  have h1 : ∀ {l m : ℤ} (e : l = m) (w : TagMod S (LadderBasis p q l)) (u : LadderBasis p q m),
      (castPart (P := fun s => TagMod S (LadderBasis p q s)) e w) u = w (castPart e.symm u) := by
    intro l m e w u; cases e; rfl
  have hY : ∀ {a m : ℤ} (em : m = a) (w : TagMod S (LadderBasis p q (a - (q : ℤ))))
      (u : LadderBasis p q m), ladderYFun S hp hq w (castPart em u) =
      ladderYFun S hp hq (castPart (P := fun l => TagMod S (LadderBasis p q l))
        (by omega) w) u := by intro a m em w u; subst em; rfl
  rw [ladder_actY_eq S hp hq, castPart_trans]
  have hcase : ∀ (m : ℤ) (u : LadderBasis p q m) (em : m = 0),
      ladderYFun S hp hq (castPart (P := fun l => TagMod S (LadderBasis p q l)) (by omega)
        (ladderSingle S p q (LadderBasis.brj r₀ j₀ hjtop))) (castPart (em.trans etop.symm) u) =
      ladderSingle S p q LadderBasis.e0 (castPart em u) := by
    intro m u em
    cases u with
    | e0 =>
      rw [ladderSingle_eq_one p q _ _ _ rfl, hY (em.trans etop.symm)]
      dsimp only [ladderYFun]; rw [h1, castPart_trans, h1, castPart_trans]
      have _ := hr₀; have _ := hj₀
      exact ladderSingle_eq_one (S := S) p q _ _ _ rfl
    | em1 => omega
    | pk k => have := one_le_mul_of_one_le_of_one_le (by omega : 1 ≤ (k : ℤ) + 1)
                (by omega : 1 ≤ (p : ℤ) + 1); omega
    | ak k => have := one_le_mul_of_one_le_of_one_le (by omega : 1 ≤ (k : ℤ) + 1)
                (by omega : 1 ≤ (p : ℤ) + 1); omega
    | qrj r' j' hj' => have := ladder_qrj_deg_neg hp hq r' j' hj'; omega
    | brj r' j' hj' => have := ladder_qrj_deg_neg hp hq r' j' hj'; omega
  exact funext fun t => (h1 etop _ t).trans (hcase 0 t rfl)

private theorem ladder_massey_aux (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    (hprev_e0 : ∀ w : (ladderDGMod S hp hq).part (0 - 1),
      (ladderDGMod S hp hq).prevDiff 0 w LadderBasis.e0 = 0)
    (he0_coc : ladderSingle S p q LadderBasis.e0 ∈ (ladderDGMod S hp hq).cocycles 0)
    (hem1_coc : ladderSingle S p q LadderBasis.em1 ∈ (ladderDGMod S hp hq).cocycles (-1))
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ (ξ : (ladderDGMod S hp hq).cohomology (-1)) (η : (ladderDGMod S hp hq).cohomology 0),
      ([Nontrivial S] → η ≠ 0) ∧
      MasseyRel S hp (Nat.le_of_succ_le hq) (ladderDGMod S hp hq) r ξ η := by
  let M := ladderDGMod S hp hq
  have h1 : ∀ {l m : ℤ} (e : l = m) (w : TagMod S (LadderBasis p q l)) (u : LadderBasis p q m),
      (castPart (P := fun s => TagMod S (LadderBasis p q s)) e w) u = w (castPart e.symm u) := by
    intro l m e w u; cases e; rfl
  let ξ : M.cohomology (-1) := M.cohMk ⟨ladderSingle S p q LadderBasis.em1, hem1_coc⟩
  let η : M.cohomology 0 := M.cohMk ⟨ladderSingle S p q LadderBasis.e0, he0_coc⟩
  have hη_ne : ∀ [Nontrivial S], η ≠ 0 := fun h0 => by
    rcases (cohMk_eq_zero_iff M ⟨ladderSingle S p q LadderBasis.e0, he0_coc⟩).mp h0 with ⟨w, hw⟩
    have hev := congrFun hw LadderBasis.e0
    rw [hprev_e0] at hev
    change (0 : S) = if ladderCode (LadderBasis.e0 (p := p) (q := q)) =
      ladderCode (LadderBasis.e0 (p := p) (q := q)) then 1 else 0 at hev
    rw [if_pos rfl] at hev
    exact zero_ne_one hev
  let α : ∀ k : ℕ, M.part (-(((k : ℤ) + 1) * ((p : ℤ) + 1)) - 1) :=
    fun k => ladderSingle S p q (LadderBasis.ak k)
  let β : ∀ j : ℕ, M.part (-(↑r * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
      ((j : ℤ) + 1) * ((q : ℤ) - 1) - 1) := fun j =>
    let rIdx : ℕ := r - 1 - j / (p + 1)
    let jIdx : ℕ := j % (p + 1)
    if hlt : j < r * (p + 1) - 1 then
      have hjIdx : jIdx < if rIdx = 0 then p else p + 1 := by
        have hmod : jIdx < p + 1 := Nat.mod_lt j (by omega)
        split_ifs with hr0
        · have hdiv : r - 1 ≤ j / (p + 1) := by omega
          have : (r - 1) * (p + 1) + jIdx ≤ j := by
            have hm := Nat.mul_le_mul_right (p + 1) hdiv
            have hd : (p + 1) * (j / (p + 1)) + jIdx = j := Nat.div_add_mod j (p + 1)
            rw [mul_comm (p + 1)] at hd; omega
          have hrt : r * (p + 1) = (r - 1) * (p + 1) + (p + 1) := by
            cases r with | zero => omega | succ r' => simp only [Nat.add_sub_cancel]; ring
          omega
        · exact hmod
      have hdeg : -(((rIdx : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
          ((jIdx : ℤ) + 1) * ((q : ℤ) - 1) - 1 =
          -(↑r * ((q : ℤ) - 1) * ((p : ℤ) + 1)) + ((j : ℤ) + 1) * ((q : ℤ) - 1) - 1 := by
        have hdiv_le : j / (p + 1) ≤ r - 1 := by
          have : j < r * (p + 1) := by omega
          have := (Nat.div_lt_iff_lt_mul (by omega : 0 < p + 1)).mpr this
          omega
        have hrIdx_z : ((rIdx : ℤ) + 1) = (r : ℤ) - ((j / (p + 1) : ℕ) : ℤ) := by
          dsimp only [rIdx]
          omega
        have hdm : ((j / (p + 1) : ℕ) : ℤ) * ((p : ℤ) + 1) + (jIdx : ℤ) = (j : ℤ) := by
          dsimp only [jIdx]
          have := Nat.div_add_mod j (p + 1)
          have hz : ((p + 1 : ℕ) : ℤ) * ((j / (p + 1) : ℕ) : ℤ) + ((j % (p + 1) : ℕ) : ℤ) =
              (j : ℤ) := by exact_mod_cast this
          rw [mul_comm] at hz; push_cast at hz; exact hz
        rw [hrIdx_z]
        linear_combination ((q : ℤ) - 1) * hdm
      castPart hdeg (ladderSingle S p q (LadderBasis.brj rIdx jIdx hjIdx))
    else 0
  have hpk_inj : ∀ {k₁ k₂ : ℕ},
      -(((k₁ : ℤ) + 1) * ((p : ℤ) + 1)) = -(((k₂ : ℤ) + 1) * ((p : ℤ) + 1)) → k₁ = k₂ := by
    intro k₁ k₂ h
    have := mul_right_cancel₀ (by omega : ((p : ℤ) + 1) ≠ 0) (neg_inj.mp h)
    omega
  have hα0 : ∃ e₀ : -(((0 : ℤ) + 1) * ((p : ℤ) + 1)) - 1 + 1 = -(p : ℤ) + (-1),
      castPart e₀ (M.d _ (α 0)) =
        M.act (biGenX S hp (Nat.le_of_succ_le hq)) (ladderSingle S p q LadderBasis.em1) := by
    refine ⟨by ring, ?_⟩
    change castPart (P := fun l => TagMod S (LadderBasis p q l)) _
      ((ladderDGMod S hp hq).d _ (ladderSingle S p q (LadderBasis.ak 0))) = _
    have hX_ev : ∀ {a m : ℤ} (em : m = a) (w : TagMod S (LadderBasis p q (a - -(p : ℤ))))
        (u : LadderBasis p q m), ladderXFun S p q w (castPart em u) =
        ladderXFun S p q (castPart (P := fun l => TagMod S (LadderBasis p q l))
          (by omega) w) u := by intro a m em w u; subst em; rfl
    rw [ladder_d_ak S hp hq 0, castPart_trans, ladder_actX_eq S hp hq]
    have hcase : ∀ (m : ℤ) (u : LadderBasis p q m) (em : m = -(p : ℤ) + -1),
        ladderSingle S p q (LadderBasis.pk 0) (castPart (by omega) u) =
          ladderXFun S p q (castPart (P := fun l => TagMod S (LadderBasis p q l))
            (add_sub_cancel_left (-(p : ℤ)) (-1)).symm (ladderSingle S p q LadderBasis.em1))
            (castPart em u) := by
      intro m u em; rw [hX_ev em]
      cases u with
      | pk k =>
        cases k with
        | zero =>
          dsimp only [ladderXFun]; rw [h1, castPart_trans, h1, castPart_trans]
          exact (if_pos rfl).trans (if_pos rfl).symm
        | succ k =>
          have := Int.mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) + 1 by omega)
            (show (0 : ℤ) ≤ (p : ℤ) + 1 by omega)
          omega
      | e0 => exact ladderSingle_of_kind p q _ _ _ (by change 0 ≠ 2; omega)
      | em1 => exact ladderSingle_of_kind p q _ _ _ (by change 1 ≠ 2; omega)
      | ak _ => exact ladderSingle_of_kind p q _ _ _ (by change 3 ≠ 2; omega)
      | qrj _ _ _ => exact ladderSingle_of_kind p q _ _ _ (by change 4 ≠ 2; omega)
      | brj _ _ _ => exact ladderSingle_of_kind p q _ _ _ (by change 5 ≠ 2; omega)
    exact funext fun t => (h1 _ _ t).trans (hcase _ t rfl)
  have hαstep : ∀ k : ℕ, k + 1 < r * (q - 1) →
      ∃ e : -((((k + 1 : ℕ) : ℤ) + 1) * ((p : ℤ) + 1)) - 1 + 1 =
          -(p : ℤ) + (-(((k : ℤ) + 1) * ((p : ℤ) + 1)) - 1),
        castPart e (M.d _ (α (k + 1))) = M.act (biGenX S hp (Nat.le_of_succ_le hq)) (α k) := by
    intro k _
    refine ⟨by push_cast; ring, ?_⟩
    change castPart (P := fun l => TagMod S (LadderBasis p q l)) _
      ((ladderDGMod S hp hq).d _ (ladderSingle S p q (LadderBasis.ak (k + 1)))) = _
    have hX_ev : ∀ {a m : ℤ} (em : m = a) (w : TagMod S (LadderBasis p q (a - -(p : ℤ))))
        (u : LadderBasis p q m), ladderXFun S p q w (castPart em u) =
        ladderXFun S p q (castPart (P := fun l => TagMod S (LadderBasis p q l))
          (by omega) w) u := by intro a m em w u; subst em; rfl
    rw [ladder_d_ak S hp hq (k + 1), castPart_trans, ladder_actX_eq S hp hq]
    have hcase : ∀ (m : ℤ) (u : LadderBasis p q m)
        (em : m = -(p : ℤ) + (-(((k : ℤ) + 1) * ((p : ℤ) + 1)) - 1)),
        ladderSingle S p q (LadderBasis.pk (k + 1)) (castPart (by push_cast; linarith) u) =
          ladderXFun S p q (castPart (P := fun l => TagMod S (LadderBasis p q l))
            (add_sub_cancel_left (-(p : ℤ)) _).symm (ladderSingle S p q (LadderBasis.ak k)))
            (castPart em u) := by
      intro m u em; rw [hX_ev em]
      cases u with
      | pk k' =>
        have hk' : k' = k + 1 := by
          have := mul_right_cancel₀ (by omega : ((p : ℤ) + 1) ≠ 0)
            (show ((k' : ℤ) + 1) * ((p : ℤ) + 1) = ((k : ℤ) + 2) * ((p : ℤ) + 1) by linarith)
          omega
        subst hk'; dsimp only [ladderXFun]; rw [h1, castPart_trans, h1, castPart_trans]
        exact (if_pos rfl).trans (if_pos rfl).symm
      | e0 => exact ladderSingle_of_kind p q _ _ _ (by change 0 ≠ 2; omega)
      | em1 => exact ladderSingle_of_kind p q _ _ _ (by change 1 ≠ 2; omega)
      | ak _ => exact ladderSingle_of_kind p q _ _ _ (by change 3 ≠ 2; omega)
      | qrj _ _ _ => exact ladderSingle_of_kind p q _ _ _ (by change 4 ≠ 2; omega)
      | brj _ _ _ => exact ladderSingle_of_kind p q _ _ _ (by change 5 ≠ 2; omega)
    exact funext fun t => (h1 _ _ t).trans (hcase _ t rfl)
  have hrt_ge2 : 2 ≤ r * (p + 1) := by nlinarith
  have hrs_eq : (r - 1 + 1) * (q - 1) - 1 = r * (q - 1) - 1 := by rw [Nat.sub_add_cancel hr]
  have hd_cast : ∀ {l m : ℤ} (e : l = m) (w : TagMod S (LadderBasis p q l)),
      M.d m (castPart (P := fun s => TagMod S (LadderBasis p q s)) e w) =
        castPart (P := fun s => TagMod S (LadderBasis p q s)) (congrArg (· + 1) e) (M.d l w) := by
    intro l m e w; subst e; rfl
  have hY_ev : ∀ {a m : ℤ} (em : m = a) (w : TagMod S (LadderBasis p q (a - (q : ℤ))))
      (u : LadderBasis p q m), ladderYFun S hp hq w (castPart em u) =
      ladderYFun S hp hq (castPart (P := fun l => TagMod S (LadderBasis p q l))
        (by omega) w) u := by intro a m em w u; subst em; rfl
  have hβ_unpack : ∀ j : ℕ, j < r * (p + 1) - 1 →
      ∃ (hj : j % (p + 1) < if r - 1 - j / (p + 1) = 0 then p else p + 1) (ed : _),
        β j = castPart (P := fun l => TagMod S (LadderBasis p q l)) ed (ladderSingle S p q
          (LadderBasis.brj (r - 1 - j / (p + 1)) (j % (p + 1)) hj)) := by
    intro j hlt; dsimp only [β]; rw [dif_pos hlt]; exact ⟨_, _, rfl⟩
  have hβ0 : ∃ e₁ : -(↑r * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
        ((0 : ℤ) + 1) * ((q : ℤ) - 1) - 1 + 1 =
        (q : ℤ) + (-((((r * (q - 1) - 1 : ℕ) : ℤ) + 1) * ((p : ℤ) + 1)) - 1),
      castPart e₁ (M.d _ (β 0)) =
        M.act (biGenY S hp (Nat.le_of_succ_le hq)) (α (r * (q - 1) - 1)) := by
    have he₁ : -(↑r * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
        ((0 : ℤ) + 1) * ((q : ℤ) - 1) - 1 + 1 =
        (q : ℤ) + (-((((r * (q - 1) - 1 : ℕ) : ℤ) + 1) * ((p : ℤ) + 1)) - 1) := by
      have hpos : 1 ≤ r * (q - 1) := Nat.mul_pos hr (by omega)
      have hsub : (((r * (q - 1) - 1 : ℕ) : ℤ) + 1) = (r : ℤ) * ((q : ℤ) - 1) := by
        have hq' : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Int.ofNat_sub (by omega)
        have hr' : ((r * (q - 1) - 1 : ℕ) : ℤ) + 1 = ((r * (q - 1) : ℕ) : ℤ) := by
          exact_mod_cast Nat.sub_add_cancel hpos
        rw [hr', Nat.cast_mul, hq']
      rw [hsub]; ring
    refine ⟨he₁, ?_⟩
    have hlt0 : 0 < r * (p + 1) - 1 := by omega
    obtain ⟨hj0', ed, hβ0_val⟩ := hβ_unpack 0 hlt0
    have hβ0_eq : ∃ (hj0 : 0 < if r - 1 = 0 then p else p + 1) (ed' : _),
        β 0 = castPart (P := fun l => TagMod S (LadderBasis p q l)) ed'
          (ladderSingle S p q (LadderBasis.brj (r - 1) 0 hj0)) := by
      have hd0 : 0 / (p + 1) = 0 := Nat.zero_div _
      have hm0 : 0 % (p + 1) = 0 := Nat.zero_mod _
      revert hj0' ed hβ0_val; rw [hd0, hm0, Nat.sub_zero]
      intro hj0' ed hβ0_val; exact ⟨hj0', ed, hβ0_val⟩
    rcases hβ0_eq with ⟨hj0, ed, hβ0_val⟩
    have hd0' := hd_cast ed (ladderSingle S p q (LadderBasis.brj (r - 1) 0 hj0))
    rw [hβ0_val]; exact (congrArg (castPart he₁) hd0').trans (by
    change castPart (P := fun l => TagMod S (LadderBasis p q l)) he₁
      (castPart (P := fun l => TagMod S (LadderBasis p q l)) _
        ((ladderDGMod S hp hq).d _ _)) = _
    rw [ladder_d_brj S hp hq, castPart_trans, castPart_trans, ladder_actY_eq S hp hq]
    let target0 : ℤ := (q : ℤ) + (-((((r * (q - 1) - 1 : ℕ) : ℤ) + 1) * ((p : ℤ) + 1)) - 1)
    have htd : -((((r - 1 : ℕ) : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
        ((0 : ℤ) + 1) * ((q : ℤ) - 1) = target0 := by
      have hr1 : ((r - 1 : ℕ) : ℤ) + 1 = (r : ℤ) := by exact_mod_cast Nat.sub_add_cancel hr
      rw [hr1]; dsimp only [target0]; linarith [he₁]
    have hcase : ∀ (m : ℤ) (u : LadderBasis p q m) (em : m = target0),
        ladderSingle S p q (LadderBasis.qrj (r - 1) 0 hj0) (castPart (em.trans htd.symm) u) =
          ladderYFun S hp hq (castPart (P := fun l => TagMod S (LadderBasis p q l))
            (add_sub_cancel_left (q : ℤ) _).symm
            (ladderSingle S p q (LadderBasis.ak (r * (q - 1) - 1)))) (castPart em u) := by
      intro m u em; rw [hY_ev em]
      cases u with
      | qrj r' j' hj' =>
        obtain ⟨hrr, hjj⟩ := ladderBasis_brj_inj hp hq (h₁ := hj') (h₂ := hj0)
          (by have := em.trans htd.symm; omega)
        subst hrr; subst hjj
        rw [ladderSingle_eq_one p q _ _ _ rfl]
        dsimp only [ladderYFun]; rw [h1, h1, castPart_trans, castPart_trans,
          h1, castPart_trans, h1, castPart_trans,
          ladderSingle_of_kind p q (LadderBasis.ak _) (LadderBasis.brj _ _ _) _
            (by change 5 ≠ 3; omega), add_zero]
        have hkeq : (r - 1 + 1) * (q - 1) - 1 = r * (q - 1) - 1 := hrs_eq
        symm
        have : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (ek : -(((k₁ : ℤ) + 1) * ((p : ℤ) + 1)) - 1 =
            -(((k₂ : ℤ) + 1) * ((p : ℤ) + 1)) - 1),
            ladderSingle S p q (LadderBasis.ak k₂) (castPart ek (LadderBasis.ak k₁)) = 1 := by
          intro k₁ k₂ hk ek; subst hk; exact ladderSingle_apply_cast_eq (S := S) p q _ _ _ rfl
        exact this _ _ hkeq _
      | e0 =>
        have hne : (0 : ℤ) ≠ target0 := by
          have : (1 : ℤ) ≤ r := by exact_mod_cast hr
          have : (1 : ℤ) ≤ p := by exact_mod_cast hp
          have : (1 : ℤ) ≤ (q : ℤ) - 1 := by omega
          have hr1 : ((r - 1 : ℕ) : ℤ) + 1 = (r : ℤ) := by exact_mod_cast Nat.sub_add_cancel hr
          rw [← htd, hr1]; nlinarith
        exact False.elim (hne em)
      | em1 => exact ladderSingle_of_kind p q _ _ _ (by change 1 ≠ 4; omega)
      | pk _ => exact ladderSingle_of_kind p q _ _ _ (by change 2 ≠ 4; omega)
      | ak _ => exact ladderSingle_of_kind p q _ _ _ (by change 3 ≠ 4; omega)
      | brj _ _ _ => exact ladderSingle_of_kind p q _ _ _ (by change 5 ≠ 4; omega)
    exact funext fun t => (h1 _ _ t).trans (hcase _ t rfl))
  have hβstep : ∀ j : ℕ, j + 1 < r * (p + 1) - 1 →
      ∃ e : -(↑r * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
          ((((j + 1 : ℕ) : ℤ) + 1) * ((q : ℤ) - 1)) - 1 + 1 =
          (q : ℤ) + (-(↑r * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
            ((j : ℤ) + 1) * ((q : ℤ) - 1) - 1),
        castPart e (M.d _ (β (j + 1))) =
          M.act (biGenY S hp (Nat.le_of_succ_le hq)) (β j) := by
    intro j hlt
    refine ⟨by push_cast; ring, ?_⟩
    obtain ⟨hj1, ed1, hβ1⟩ := hβ_unpack (j + 1) hlt
    obtain ⟨hj0, ed0, hβ0'⟩ := hβ_unpack j (by omega)
    rw [hβ1, hβ0']; dsimp only [M]; rw [hd_cast ed1]
    change castPart (P := fun l => TagMod S (LadderBasis p q l)) _
      (castPart (P := fun l => TagMod S (LadderBasis p q l)) _
        ((ladderDGMod S hp hq).d _ _)) = _
    rw [ladder_d_brj S hp hq, castPart_trans, castPart_trans]
    rw [ladder_actY_eq S hp hq, castPart_trans]
    set r₀ := r - 1 - j / (p + 1)
    set j₀ := j % (p + 1)
    set r₁ := r - 1 - (j + 1) / (p + 1)
    set j₁ := (j + 1) % (p + 1)
    have hstep_cases : (j₀ < p ∧ r₁ = r₀ ∧ j₁ = j₀ + 1) ∨
        (j₀ = p ∧ 1 ≤ r₀ ∧ r₀ = r₁ + 1 ∧ j₁ = 0) := ladder_divmod_step hlt
    let tgt : ℤ := (q : ℤ) + (-(↑r * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
      ((j : ℤ) + 1) * ((q : ℤ) - 1) - 1)
    have hdt1 : -(((r₁ : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
        ((j₁ : ℤ) + 1) * ((q : ℤ) - 1) = tgt := by
      have : -(((r₁ : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
          ((j₁ : ℤ) + 1) * ((q : ℤ) - 1) - 1 =
          -(↑r * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
          ((((j + 1 : ℕ) : ℤ) + 1) * ((q : ℤ) - 1)) - 1 := ed1
      dsimp only [tgt]; push_cast at this; linarith
    have hcase : ∀ (m : ℤ) (u : LadderBasis p q m) (em : m = tgt),
        ladderSingle S p q (LadderBasis.qrj r₁ j₁ hj1) (castPart (em.trans hdt1.symm) u) =
          ladderYFun S hp hq (castPart (P := fun l => TagMod S (LadderBasis p q l))
            (by omega) (ladderSingle S p q (LadderBasis.brj r₀ j₀ hj0))) (castPart em u) := by
      intro m u em; rw [hY_ev em]
      cases u with
      | e0 =>
        have hlt_rp : (j : ℤ) + 2 < (r : ℤ) * ((p : ℤ) + 1) := by
          exact_mod_cast (show j + 2 < r * (p + 1) by omega)
        have hmul : ((j : ℤ) + 2 - (r : ℤ) * ((p : ℤ) + 1)) * ((q : ℤ) - 1) ≤ -1 := by
          have := Int.mul_le_mul_of_nonneg_right
            (show (j : ℤ) + 2 - (r : ℤ) * ((p : ℤ) + 1) ≤ -1 by omega)
            (show (0 : ℤ) ≤ (q : ℤ) - 1 by omega)
          omega
        have hrew : tgt = ((j : ℤ) + 2 - (r : ℤ) * ((p : ℤ) + 1)) * ((q : ℤ) - 1) := by
          dsimp only [tgt]; ring
        omega
      | qrj r' j' hj' =>
        obtain ⟨hrr, hjj⟩ := ladderBasis_brj_inj hp hq (h₁ := hj') (h₂ := hj1)
          (by have := em.trans hdt1.symm; omega)
        subst hrr; rw [ladderSingle_eq_one (S := S) p q (LadderBasis.qrj r₁ j₁ hj1)
          (LadderBasis.qrj r₁ j' hj') _ rfl]; symm
        rcases hstep_cases with ⟨_, _, hj1eq⟩ | ⟨_, _, _, hj1eq⟩
        · have hj'eq : j' = j₀ + 1 := hjj.trans hj1eq
          subst hj'eq; dsimp only [ladderYFun]; rw [h1, castPart_trans, h1, castPart_trans]
          exact ladderSingle_eq_one (S := S) p q _ _ _ rfl
        · have hj'eq : j' = 0 := hjj.trans hj1eq
          subst hj'eq; dsimp only [ladderYFun]; rw [h1, h1, castPart_trans, castPart_trans,
            h1, castPart_trans, h1, castPart_trans,
            ladderSingle_of_kind p q (LadderBasis.brj _ _ _) (LadderBasis.ak _) _
              (by change 3 ≠ 5; omega), zero_add]
          exact ladderSingle_eq_one (S := S) p q _ _ _ rfl
      | em1 => exact ladderSingle_of_kind p q _ _ _ (by change 1 ≠ 4; omega)
      | pk _ => exact ladderSingle_of_kind p q _ _ _ (by change 2 ≠ 4; omega)
      | ak _ => exact ladderSingle_of_kind p q _ _ _ (by change 3 ≠ 4; omega)
      | brj _ _ _ => exact ladderSingle_of_kind p q _ _ _ (by change 5 ≠ 4; omega)
    exact funext fun t => (h1 _ _ t).trans (hcase _ t rfl)
  have htop : ∃ (etop : (q : ℤ) + (-(↑r * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
        ((((r * (p + 1) - 2 : ℕ) : ℤ) + 1) * ((q : ℤ) - 1)) - 1) = 0)
      (hz : castPart etop (M.act (biGenY S hp (Nat.le_of_succ_le hq))
        (β (r * (p + 1) - 2))) ∈ M.cocycles 0),
      M.cohMk ⟨castPart etop (M.act (biGenY S hp (Nat.le_of_succ_le hq))
        (β (r * (p + 1) - 2))), hz⟩ = η := by
    have etop : (q : ℤ) + (-(↑r * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
        ((((r * (p + 1) - 2 : ℕ) : ℤ) + 1) * ((q : ℤ) - 1)) - 1) = 0 := by
      have hsub : (((r * (p + 1) - 2 : ℕ) : ℤ) + 1) = (r : ℤ) * ((p : ℤ) + 1) - 1 := by
        rw [Int.ofNat_sub hrt_ge2]; push_cast; ring
      rw [hsub]; ring
    obtain ⟨hjtop, edtop, hβtop⟩ := hβ_unpack (r * (p + 1) - 2) (by omega)
    have hdecomp : r * (p + 1) - 2 = (r - 1) * (p + 1) + (p - 1) := by
      cases r with
      | zero => omega
      | succ r' =>
        simp only [Nat.add_sub_cancel]
        have : (r' + 1) * (p + 1) = r' * (p + 1) + (p + 1) := by ring
        omega
    have hdiv_top : (r * (p + 1) - 2) / (p + 1) = r - 1 := by
      rw [hdecomp, mul_comm, Nat.mul_add_div (Nat.succ_pos p),
        Nat.div_eq_of_lt (by omega : p - 1 < p + 1), add_zero]
    have hmod_top : (r * (p + 1) - 2) % (p + 1) = p - 1 := by
      rw [hdecomp, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : p - 1 < p + 1)]
    have heq_e0 : castPart (P := M.part) etop (M.act (biGenY S hp (Nat.le_of_succ_le hq))
        (β (r * (p + 1) - 2))) = ladderSingle S p q LadderBasis.e0 := by
      rw [hβtop]; exact ladder_top_y S hp hq hr etop _ _
        (by rw [hdiv_top, Nat.sub_self]) hmod_top hjtop edtop
    have hcoc_t : castPart (P := M.part) etop
        (M.act (biGenY S hp (Nat.le_of_succ_le hq)) (β (r * (p + 1) - 2))) ∈ M.cocycles 0 :=
      heq_e0.symm ▸ he0_coc
    have hcoh_t : M.cohMk ⟨_, hcoc_t⟩ = η :=
      congrArg M.cohMk (Subtype.ext heq_e0)
    exact ⟨etop, hcoc_t, hcoh_t⟩
  exact ⟨ξ, η, hη_ne, ⟨⟨ladderSingle S p q LadderBasis.em1, hem1_coc⟩, α, β, rfl,
    hα0, hαstep, hβ0, hβstep, htop⟩⟩

private theorem ladder_cohomology (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    let M := ladderDGMod S hp hq
    HasTwoTermCohomology M ∧
    Nonempty (M.cohomology 0 ≃ₗ[S] S) ∧
    Nonempty (M.cohomology (-1) ≃ₗ[S] S) ∧
    ∀ (r : ℕ), 1 ≤ r →
      ∃ (ξ : M.cohomology (-1)) (η : M.cohomology 0),
        ([Nontrivial S] → η ≠ 0) ∧
        MasseyRel S hp (Nat.le_of_succ_le hq) M r ξ η := by
  intro M
  have h1 : ∀ {l m : ℤ} (e : l = m) (w : TagMod S (LadderBasis p q l)) (u : LadderBasis p q m),
      (castPart (P := fun s => TagMod S (LadderBasis p q s)) e w) u = w (castPart e.symm u) := by
    intro l m e w u; cases e; rfl
  have h1M : ∀ {l m : ℤ} (e : l = m) (w : M.part l) (u : LadderBasis p q m),
      (castPart (P := M.part) e w) u = w (castPart e.symm u) := h1
  have hdiff_ev : ∀ {a m : ℤ} (em : m = a + 1) (w : M.part a) (u : LadderBasis p q m),
      M.d a w (castPart em u) =
        ladderDiffAux S p q (castPart (P := fun s => TagMod S (LadderBasis p q s))
          (by omega : a = m - 1) w) u := by intro a m em w u; subst em; rfl
  have hprim : ∀ {n : ℤ} (z : M.part n), M.d n z = 0 →
      (∀ (k : ℕ) (e : -(((k : ℤ) + 1) * ((p : ℤ) + 1)) - 1 = n),
        z (castPart e (LadderBasis.ak k)) = 0) ∧
      (∀ (r j : ℕ) (hj : j < if r = 0 then p else p + 1)
        (e : -(((r : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
          ((j : ℤ) + 1) * ((q : ℤ) - 1) - 1 = n),
        z (castPart e (LadderBasis.brj r j hj)) = 0) := by
    intro n z hz
    refine ⟨fun k e => ?_, fun r j hj e => ?_⟩
    · subst e
      have h0 : M.d _ z (castPart (by ring) (LadderBasis.pk k)) = 0 :=
        congrFun hz (castPart (by ring) (LadderBasis.pk k))
      rw [hdiff_ev] at h0; dsimp only [ladderDiffAux] at h0; rwa [h1 _ z, castPart_rfl] at h0
    · subst e
      have h0 : M.d _ z (castPart (by ring) (LadderBasis.qrj r j hj)) = 0 :=
        congrFun hz (castPart (by ring) (LadderBasis.qrj r j hj))
      rw [hdiff_ev] at h0; dsimp only [ladderDiffAux] at h0; rwa [h1 _ z, castPart_rfl] at h0
  have hprev_build : ∀ (n : ℤ) (z : M.part n),
      ∃ w : M.part (n - 1),
        (∀ (k : ℕ) (e : -(((k : ℤ) + 1) * ((p : ℤ) + 1)) = n),
          M.prevDiff n w (castPart e (LadderBasis.pk k)) =
            z (castPart e (LadderBasis.pk k))) ∧
        (∀ (r j : ℕ) (hj : j < if r = 0 then p else p + 1)
          (e : -(((r : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) +
            ((j : ℤ) + 1) * ((q : ℤ) - 1) = n),
          M.prevDiff n w (castPart e (LadderBasis.qrj r j hj)) =
            z (castPart e (LadderBasis.qrj r j hj))) := by
    intro n z
    let w₀ : M.part (n - 1) :=
      (fun (m : ℤ) (hm : m + 1 = n) =>
        (fun b : LadderBasis p q m =>
          match h : m, b with
          | _, .ak k => z (castPart (by omega) (LadderBasis.pk k))
          | _, .brj r j hj => z (castPart (by omega) (LadderBasis.qrj r j hj))
          | _, .e0 => 0
          | _, .em1 => 0
          | _, .pk _ => 0
          | _, .qrj _ _ _ => 0)) (n - 1) (sub_add_cancel n 1)
    refine ⟨w₀, fun k e => ?_, fun r j hj e => ?_⟩
    · subst e; rw [prevDiff_eq, h1M, castPart_trans, hdiff_ev]
      dsimp only [ladderDiffAux]; rw [h1 _ w₀]; rfl
    · subst e; rw [prevDiff_eq, h1M, castPart_trans, hdiff_ev]
      dsimp only [ladderDiffAux]; rw [h1 _ w₀]; rfl
  have htwo : HasTwoTermCohomology M := fun n hn1 hn0 => by
    rw [cohomology_subsingleton_iff]
    intro z hz
    obtain ⟨hak, hbrj⟩ := hprim z hz
    obtain ⟨w, hwp, hwq⟩ := hprev_build n z
    refine ⟨w, funext fun t => ?_⟩
    have hcase : ∀ (m : ℤ) (u : LadderBasis p q m) (em : m = n),
        M.prevDiff n w (castPart em u) = z (castPart em u) := by
      intro m u em
      cases u with
      | e0 => exact False.elim (hn0 em.symm)
      | em1 => exact False.elim (hn1 em.symm)
      | pk k => exact hwp k em
      | qrj r j hj => exact hwq r j hj em
      | ak k => rw [hak k em, prevDiff_eq, h1M, castPart_trans, hdiff_ev]; rfl
      | brj r j hj => rw [hbrj r j hj em, prevDiff_eq, h1M, castPart_trans, hdiff_ev]; rfl
    exact hcase n t rfl
  have hprev_e0 : ∀ w : M.part (0 - 1), M.prevDiff 0 w LadderBasis.e0 = 0 := fun w => by
    rw [prevDiff_eq, h1M, hdiff_ev]; rfl
  have hprev_em1 : ∀ w : M.part (-1 - 1), M.prevDiff (-1) w LadderBasis.em1 = 0 := fun w => by
    rw [prevDiff_eq, h1M, hdiff_ev]; rfl
  have he0_coc : ladderSingle S p q LadderBasis.e0 ∈ M.cocycles 0 := by
    change M.d 0 _ = 0
    exact diff_of_isPrimZero p q
      ⟨fun e => by omega,
       fun k e => ladderSingle_of_kind p q _ _ e (by change 3 ≠ 0; omega),
       fun r j hj e => ladderSingle_of_kind p q _ _ e (by change 5 ≠ 0; omega)⟩
  have hem1_coc : ladderSingle S p q LadderBasis.em1 ∈ M.cocycles (-1) := by
    change M.d (-1) _ = 0
    have hg : ∀ (m : ℤ) (u : LadderBasis p q m) (em : m = (-1 : ℤ) + 1),
        M.d (-1) (ladderSingle S p q LadderBasis.em1) (castPart em u) = 0 := by
      intro m u em
      rw [hdiff_ev em (ladderSingle S p q LadderBasis.em1) u]
      cases u with
      | pk _ => dsimp only [ladderDiffAux]; rw [h1]
                exact ladderSingle_of_kind p q _ _ _ (by change 3 ≠ 1; omega)
      | qrj _ _ _ => dsimp only [ladderDiffAux]; rw [h1]
                     exact ladderSingle_of_kind p q _ _ _ (by change 5 ≠ 1; omega)
      | e0 => rfl | em1 => rfl | ak _ => rfl | brj _ _ _ => rfl
    exact funext fun t => hg _ t rfl
  have hcoh0 : Nonempty (M.cohomology 0 ≃ₗ[S] S) := by
    let evZ : M.cocycles 0 →ₗ[S] S :=
      { toFun := fun z => z.1 LadderBasis.e0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let ev : M.cohomology 0 →ₗ[S] S :=
      Submodule.liftQ _ evZ
        (by rintro z ⟨w, hw⟩; have h := congrFun hw LadderBasis.e0
            rw [hprev_e0] at h; exact h.symm)
    refine ⟨LinearEquiv.ofBijective ev ⟨fun c₁ c₂ hc => ?_, fun s => ?_⟩⟩
    · refine Submodule.Quotient.induction_on _ c₁ (fun z₁ => ?_) hc
      refine Submodule.Quotient.induction_on _ c₂ fun z₂ heq => ?_
      change z₁.1 LadderBasis.e0 = z₂.1 LadderBasis.e0 at heq
      refine (cohMk_eq_iff M z₁ z₂).mpr ?_
      let z := z₁.1 - z₂.1
      have hz : M.d 0 z = 0 := (z₁ - z₂).2
      obtain ⟨hak, hbrj⟩ := hprim z hz
      obtain ⟨w, hwp, hwq⟩ := hprev_build 0 z
      refine ⟨w, funext fun t => ?_⟩
      have hcase : ∀ (m : ℤ) (u : LadderBasis p q m) (em : m = 0),
          M.prevDiff 0 w (castPart em u) = z (castPart em u) := by
        intro m u em
        cases u with
        | e0 => cases em; exact (hprev_e0 w).trans (sub_eq_zero.mpr heq).symm
        | em1 => omega
        | pk k => exact hwp k em
        | qrj r j hj => exact hwq r j hj em
        | ak k => rw [hak k em, prevDiff_eq, h1M, castPart_trans, hdiff_ev]; rfl
        | brj r j hj => rw [hbrj r j hj em, prevDiff_eq, h1M, castPart_trans, hdiff_ev]; rfl
      exact hcase 0 t rfl
    · refine ⟨s • M.cohMk ⟨ladderSingle S p q LadderBasis.e0, he0_coc⟩, ?_⟩
      rw [map_smul]
      change s • ladderSingle S p q LadderBasis.e0 LadderBasis.e0 = s
      dsimp only [ladderSingle]
      rw [if_pos rfl, smul_eq_mul, mul_one]
  have hcoh1 : Nonempty (M.cohomology (-1) ≃ₗ[S] S) := by
    let evZ : M.cocycles (-1) →ₗ[S] S :=
      { toFun := fun z => z.1 LadderBasis.em1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let ev : M.cohomology (-1) →ₗ[S] S :=
      Submodule.liftQ _ evZ
        (by rintro z ⟨w, hw⟩; have h := congrFun hw LadderBasis.em1
            rw [hprev_em1] at h; exact h.symm)
    refine ⟨LinearEquiv.ofBijective ev ⟨fun c₁ c₂ hc => ?_, fun s => ?_⟩⟩
    · refine Submodule.Quotient.induction_on _ c₁ (fun z₁ => ?_) hc
      refine Submodule.Quotient.induction_on _ c₂ fun z₂ heq => ?_
      change z₁.1 LadderBasis.em1 = z₂.1 LadderBasis.em1 at heq
      refine (cohMk_eq_iff M z₁ z₂).mpr ?_
      let z := z₁.1 - z₂.1
      have hz : M.d (-1) z = 0 := (z₁ - z₂).2
      obtain ⟨hak, hbrj⟩ := hprim z hz
      obtain ⟨w, hwp, hwq⟩ := hprev_build (-1) z
      refine ⟨w, funext fun t => ?_⟩
      have hcase : ∀ (m : ℤ) (u : LadderBasis p q m) (em : m = -1),
          M.prevDiff (-1) w (castPart em u) = z (castPart em u) := by
        intro m u em
        cases u with
        | e0 => omega
        | em1 => cases em; exact (hprev_em1 w).trans (sub_eq_zero.mpr heq).symm
        | pk k => exact hwp k em
        | qrj r j hj => exact hwq r j hj em
        | ak k => rw [hak k em, prevDiff_eq, h1M, castPart_trans, hdiff_ev]; rfl
        | brj r j hj => rw [hbrj r j hj em, prevDiff_eq, h1M, castPart_trans, hdiff_ev]; rfl
      exact hcase (-1) t rfl
    · refine ⟨s • M.cohMk ⟨ladderSingle S p q LadderBasis.em1, hem1_coc⟩, ?_⟩
      rw [map_smul]
      change s • ladderSingle S p q LadderBasis.em1 LadderBasis.em1 = s
      dsimp only [ladderSingle]
      rw [if_pos rfl, smul_eq_mul, mul_one]
  exact ⟨htwo, hcoh0, hcoh1, ladder_massey_aux S hp hq hprev_e0 he0_coc hem1_coc⟩

end LadderProperties

/-- Structural properties of the shared-ladder dg-`A_{p,q}`-module `M_{p,q}` (`p ≥ 1`, `q ≥ 2`):
`M_{p,q}^n = 0` for all `n > 0` (bounded above at `0`), degreewise finitely generated `S`-free with
uniform `S`-rank bound `3` when `q = 2` and `2` when `q ≥ 3` (hence `≤ 3` in every degree), and
bounded cohomology (`H^0(M_{p,q}) ≃ₗ[S] S`, `H^{-1}(M_{p,q}) ≃ₗ[S] S`, and `H^n(M_{p,q}) = 0` for
all `n ∉ {-1, 0}`). -/
theorem ladderDGMod_properties (S : Type u) [CommRing S] {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    let M := ladderDGMod S hp hq
    (∀ n : ℤ, 0 < n → Subsingleton (M.part n)) ∧
    M.IsBoundedAbove ∧
    M.HasDegreewiseRankLE (if q = 2 then 3 else 2) ∧
    M.HasDegreewiseRankLE 3 ∧
    M.IsDegreewiseFree ∧
    M.IsDegreewiseFiniteFree ∧
    HasTwoTermCohomology M ∧
    M.HasBoundedCohomology ∧
    Nonempty (M.cohomology 0 ≃ₗ[S] S) ∧
    Nonempty (M.cohomology (-1) ≃ₗ[S] S) := by
  intro M
  have hpos : ∀ n : ℤ, 0 < n → Subsingleton (M.part n) := fun n hn => by
    refine ⟨fun u v => funext fun t => ?_⟩
    exfalso
    have hle : ∀ (m : ℤ), LadderBasis p q m → m ≤ 0 := by
      intro m b
      cases b with
      | e0 => omega
      | em1 => omega
      | pk k => nlinarith
      | ak k => nlinarith
      | qrj r j hj =>
        have hs : (1 : ℤ) ≤ (q : ℤ) - 1 := by omega
        by_cases hr0 : r = 0
        · subst hr0; simp only [↓reduceIte] at hj; simp only [Nat.cast_zero, zero_add, one_mul]
          nlinarith
        · simp only [hr0, ↓reduceIte] at hj
          have hrp : ((r : ℤ) + 1) * ((p : ℤ) + 1) ≥ (j : ℤ) + 1 := by
            nlinarith [show (1 : ℤ) ≤ (r : ℤ) by omega]
          have : -(((r : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) =
              -(((r : ℤ) + 1) * ((p : ℤ) + 1)) * ((q : ℤ) - 1) := by ring
          nlinarith
      | brj r j hj =>
        have hs : (1 : ℤ) ≤ (q : ℤ) - 1 := by omega
        by_cases hr0 : r = 0
        · subst hr0; simp only [↓reduceIte] at hj; simp only [Nat.cast_zero, zero_add, one_mul]
          nlinarith
        · simp only [hr0, ↓reduceIte] at hj
          have hrp : ((r : ℤ) + 1) * ((p : ℤ) + 1) ≥ (j : ℤ) + 1 := by
            nlinarith [show (1 : ℤ) ≤ (r : ℤ) by omega]
          have : -(((r : ℤ) + 1) * ((q : ℤ) - 1) * ((p : ℤ) + 1)) =
              -(((r : ℤ) + 1) * ((p : ℤ) + 1)) * ((q : ℤ) - 1) := by ring
          nlinarith
    have := hle n t
    omega
  have hrk : M.HasDegreewiseRankLE (if q = 2 then 3 else 2) := fun n => by
    obtain ⟨k, hk, ⟨e⟩⟩ := ladderBasis_rank_bound p q hp hq n
    exact ⟨k, hk, ⟨LinearEquiv.funCongrLeft S S e.symm⟩⟩
  have hrk3 : M.HasDegreewiseRankLE 3 := fun n => by
    obtain ⟨k, hk, he⟩ := hrk n
    exact ⟨k, le_trans hk (by split_ifs <;> omega), he⟩
  have hff : M.IsDegreewiseFiniteFree := fun n => by
    obtain ⟨k, _, ⟨e⟩⟩ := hrk3 n
    exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩
  obtain ⟨htwo, h0, h1, _⟩ := ladder_cohomology S hp hq
  have hbcoh : M.HasBoundedCohomology :=
    ⟨-1, 0, fun n hn => htwo n (by omega) (by omega)⟩
  exact ⟨hpos, ⟨0, hpos⟩, hrk, hrk3, fun n => (hff n).1, hff, htwo, hbcoh, h0, h1⟩

/-- **Theorem 2.4 (Universal non-existence of bounded-below derived models for all `p ≥ 1`,
`q ≥ 2`).** For every nontrivial commutative ring `S` and every pair of integers `p ≥ 1`, `q ≥ 2`,
the bounded-above degreewise finite-free (rank `≤ 3`) dg-`A_{p,q}`-module `M_{p,q}` has bounded
cohomology concentrated in `{-1, 0}`, yet there exists no bounded-below (and in particular no
bounded) dg-`A_{p,q}`-module `N` — with or without `S`-freeness — satisfying
`DerivedIso M_{p,q} N` (or equivalently `VerdierIso M_{p,q} N`). -/
theorem no_boundedBelow_derivedModel_of_neg_and_ge_two (S : Type u) [CommRing S] [Nontrivial S]
    {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    ¬ ∃ N : DGModule (biGenDGAlg S hp (Nat.le_of_succ_le hq)),
      N.IsBoundedBelow ∧ DerivedIso (ladderDGMod S hp hq) N := by
  rintro ⟨N, ⟨lo, hlo⟩, hder⟩
  let M := ladderDGMod S hp hq
  let r : ℕ := max 1 (Int.toNat (-lo) + 1)
  have hr1 : 1 ≤ r := le_max_left _ _
  obtain ⟨hMtwo, _, _, hMmas⟩ := ladder_cohomology S hp hq
  obtain ⟨ξM, ηM, hηM_ne, hrelM⟩ := hMmas r hr1
  have hne : ηM ≠ 0 := hηM_ne
  have htransport : ∀ {X Y : DGModule (biGenDGAlg S hp (Nat.le_of_succ_le hq))},
      DerivedIso X Y → HasTwoTermCohomology X →
      ∀ (ξ : X.cohomology (-1)) (η : X.cohomology 0),
        η ≠ 0 → MasseyRel S hp (Nat.le_of_succ_le hq) X r ξ η →
        HasTwoTermCohomology Y ∧
          ∃ (ξ' : Y.cohomology (-1)) (η' : Y.cohomology 0),
            η' ≠ 0 ∧ MasseyRel S hp (Nat.le_of_succ_le hq) Y r ξ' η' := by
    intro X Y hXY
    induction hXY with
    | rel A₁ A₂ hrel =>
      rcases hrel with ⟨φ, hφ⟩
      intro hA₁ ξ η hη hm
      have hA₂ : HasTwoTermCohomology A₂ := fun n hn1 hn0 =>
        ⟨fun c₁ c₂ => by
          obtain ⟨x₁, rfl⟩ := (hφ n).2 c₁
          obtain ⟨x₂, rfl⟩ := (hφ n).2 c₂
          exact congrArg (φ.cohomologyMap n) (@Subsingleton.elim _ (hA₁ n hn1 hn0) x₁ x₂)⟩
      refine ⟨hA₂, φ.cohomologyMap (-1) ξ, φ.cohomologyMap 0 η,
        fun h0 => hη ((hφ 0).1 (h0.trans (map_zero _).symm)),
        (masseyRel_quasiIso_iff hp hq hA₂ hφ hr1 ξ η).mp hm⟩
    | refl A₁ => exact fun hA₁ ξ η hη hm => ⟨hA₁, ξ, η, hη, hm⟩
    | symm A₁ A₂ h₁₂ _ =>
      rcases (verdierIso_iff_single_qis_cospan A₂ A₁).mp
        ((derivedIso_iff_verdierIso A₂ A₁).mp (Relation.EqvGen.symm _ _ h₁₂)) with
        ⟨Z, φ, σ, hφ, hσ⟩
      intro hA₂ ξ η hη hm
      have hZ : HasTwoTermCohomology Z := fun n hn1 hn0 =>
        ⟨fun c₁ c₂ => by
          obtain ⟨x₁, rfl⟩ := (hφ n).2 c₁
          obtain ⟨x₂, rfl⟩ := (hφ n).2 c₂
          exact congrArg (φ.cohomologyMap n) (@Subsingleton.elim _ (hA₂ n hn1 hn0) x₁ x₂)⟩
      have hA₁ : HasTwoTermCohomology A₁ := fun n hn1 hn0 =>
        ⟨fun c₁ c₂ => (hσ n).1 (@Subsingleton.elim _ (hZ n hn1 hn0) _ _)⟩
      have hmZ := (masseyRel_quasiIso_iff hp hq hZ hφ hr1 ξ η).mp hm
      obtain ⟨ξ', hξ'⟩ := (hσ (-1)).2 (φ.cohomologyMap (-1) ξ)
      obtain ⟨η', hη'⟩ := (hσ 0).2 (φ.cohomologyMap 0 η)
      rw [← hξ', ← hη'] at hmZ
      refine ⟨hA₁, ξ', η', fun h0 => hη ((hφ 0).1 (by
          rw [← hη', h0, map_zero, map_zero])),
        (masseyRel_quasiIso_iff hp hq hZ hσ hr1 ξ' η').mpr hmZ⟩
    | trans _ _ _ _ _ ih₁ ih₂ =>
      intro hA₁ ξ η hη hm
      obtain ⟨hA₂, ξ', η', hη', hm'⟩ := ih₁ hA₁ ξ η hη hm
      exact ih₂ hA₂ ξ' η' hη' hm'
  obtain ⟨hNtwo, ξN, ηN, hηN_ne, hrelN⟩ := htransport hder hMtwo ξM ηM hne hrelM
  exact hηN_ne (masseyRel_eq_zero_of_isBoundedBelow hp hq hNtwo hlo le_rfl hrelN)

/-- **Corollary 2.5a (Failure over every commutative regular local Noetherian ring).** For every
commutative regular local Noetherian ring `S` (of arbitrary Krull dimension `d ≥ 0`), there exist a
bounded, total-rank-`3` degreewise finitely generated `S`-free, connected, graded-commutative and
strictly commutative cohomological dg-`S`-algebra `A` (supported in `{-2, 0, 2}`) and a
bounded-above, degreewise finitely generated `S`-free (rank `≤ 3`) dg-`A`-module `M` with bounded
cohomology such that no bounded (indeed, no bounded-below) dg-`A`-module `N` satisfies
`DerivedIso M N`. -/
theorem regularLocal_disproof_every_ring (S : Type u) [CommRing S] [IsRegularLocalRing S] :
    ∃ (A : DGAlgebra S) (M : DGModule A),
      A.SupportedIn (-2) 2 ∧ A.IsBounded ∧ A.IsDegreewiseFree ∧ A.IsDegreewiseFiniteFree ∧
      A.HasScalarDegreeZero ∧ A.IsGradedCommutative ∧ A.IsStrictlyCommutative ∧
      M.IsBoundedAbove ∧ M.HasDegreewiseRankLE 3 ∧ M.IsDegreewiseFree ∧
      M.IsDegreewiseFiniteFree ∧ M.HasBoundedCohomology ∧
      ¬ ∃ N : DGModule A, N.IsBounded ∧ DerivedIso M N := by
  have hp : 1 ≤ 2 := by omega
  have hq : 2 ≤ 2 := le_rfl
  obtain ⟨hsupp, hbA, hfA, hffA, hscA, hgcA, hcommA⟩ :=
    biGenDGAlg_properties S hp (Nat.le_of_succ_le hq)
  obtain ⟨_, hbaM, _, hrkM, hfM, hffM, _, hbcM, _, _⟩ := ladderDGMod_properties S hp hq
  refine ⟨biGenDGAlg S hp (Nat.le_of_succ_le hq), ladderDGMod S hp hq,
    hsupp, hbA, hfA, hffA, hscA, hgcA, hcommA, hbaM, hrkM, hfM, hffM, hbcM, ?_⟩
  rintro ⟨N, ⟨lo, _, hN⟩, hder⟩
  exact no_boundedBelow_derivedModel_of_neg_and_ge_two S hp hq
    ⟨N, ⟨lo, fun n hn => hN n (Or.inl hn)⟩, hder⟩

/-- **Corollary 2.5b (Main Disproof of MathOverflow Question 50236 — bounded model version).** It
is false that for every commutative regular local Noetherian base ring `S`, every bounded
degreewise `S`-free graded-commutative cohomological dg-`S`-algebra `A`, and every bounded-above
dg-`A`-module `M` with bounded cohomology, there exists a bounded dg-`A`-module `N` isomorphic to
`M` in `D(A)`. -/
theorem not_bounded_derived_model :
    ¬ (∀ (S : Type u) [CommRing S] [IsRegularLocalRing S] (A : DGAlgebra S),
        A.IsBounded → A.IsDegreewiseFree → A.IsGradedCommutative →
        ∀ M : DGModule A, M.IsBoundedAbove → M.HasBoundedCohomology →
          ∃ N : DGModule A, N.IsBounded ∧ DerivedIso M N) := by
  intro H
  let K : Type u := ULift.{u} ℚ
  let _ : Field K :=
    IsField.toField ((ULift.ringEquiv (R := ℚ)).toMulEquiv.isField (Field.toIsField ℚ))
  obtain ⟨A, M, _, hbA, hfA, _, _, hgcA, _, hbaM, _, _, _, hbcM, hno⟩ :=
    regularLocal_disproof_every_ring K
  exact hno (H K A hbA hfA hgcA M hbaM hbcM)

/-- **Corollary 2.5c (Disproof of MathOverflow Question 50236 — `S`-free model version).** It is
also false that when `M` is additionally assumed degreewise `S`-free (or even degreewise finitely
generated `S`-free of rank at most `3`), there exists a bounded degreewise `S`-free dg-`A`-module
`N` isomorphic to `M` in `D(A)`. -/
theorem not_bounded_free_derived_model :
    ¬ (∀ (S : Type u) [CommRing S] [IsRegularLocalRing S] (A : DGAlgebra S),
        A.IsBounded → A.IsDegreewiseFree → A.IsGradedCommutative →
        ∀ M : DGModule A, M.IsBoundedAbove → M.IsDegreewiseFree → M.HasBoundedCohomology →
          ∃ N : DGModule A, N.IsBounded ∧ N.IsDegreewiseFree ∧ DerivedIso M N) := by
  intro H
  let K : Type u := ULift.{u} ℚ
  let _ : Field K :=
    IsField.toField ((ULift.ringEquiv (R := ℚ)).toMulEquiv.isField (Field.toIsField ℚ))
  obtain ⟨A, M, _, hbA, hfA, _, _, hgcA, _, hbaM, _, hfM, _, hbcM, hno⟩ :=
    regularLocal_disproof_every_ring K
  obtain ⟨N, hbN, _, hder⟩ := H K A hbA hfA hgcA M hbaM hfM hbcM
  exact hno ⟨N, hbN, hder⟩

section SubQuotDGModule

private structure DGSubmodule {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) :
    Type u where
  sub : ∀ n : ℤ, Submodule S (M.part n)
  d_mem : ∀ (n : ℤ) {m : M.part n}, m ∈ sub n → M.d n m ∈ sub (n + 1)
  act_mem : ∀ {i j : ℤ} (a : A.part i) {m : M.part j}, m ∈ sub j → M.act a m ∈ sub (i + j)

private theorem sub_castPart_mem {S : Type u} [CommRing S] {A : DGAlgebra S} {M : DGModule A}
    (L : DGSubmodule M) {m n : ℤ} (h : m = n) {x : M.part m} (hx : x ∈ L.sub m) :
    castPart h x ∈ L.sub n := by
  cases h
  exact hx

private def DGSubmodule.toDGModule {S : Type u} [CommRing S] {A : DGAlgebra S} {M : DGModule A}
    (L : DGSubmodule M) : DGModule A where
  part n := L.sub n
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  d n :=
    { toFun := fun x => ⟨M.d n x.1, L.d_mem n x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (M.d n) x.1 y.1)
      map_smul' := fun s x => Subtype.ext (LinearMap.map_smul (M.d n) s x.1) }
  d_sq n x := Subtype.ext (M.d_sq n x.1)
  act {i j} :=
    { toFun := fun a =>
        { toFun := fun x => ⟨M.act a x.1, L.act_mem a x.2⟩
          map_add' := fun x y => Subtype.ext (map_add (M.act a) x.1 y.1)
          map_smul' := fun s x => Subtype.ext (LinearMap.map_smul (M.act a) s x.1) }
      map_add' := fun a b => LinearMap.ext fun x => Subtype.ext
        (LinearMap.congr_fun (M.act.map_add a b) x.1)
      map_smul' := fun s a => LinearMap.ext fun x => Subtype.ext
        (LinearMap.congr_fun (M.act.map_smul s a) x.1) }
  one_act {n} x := Subtype.ext (by
    have hc : ∀ {k m : ℤ} (e : k = m) (u : L.sub k), (castPart (P := fun r => L.sub r) e u).1 =
        castPart e u.1 := by intro k m e u; cases e; rfl
    rw [hc]
    exact M.one_act x.1)
  mul_act {i j k} a b x := Subtype.ext (by
    have hc : ∀ {l m : ℤ} (e : l = m) (u : L.sub l), (castPart (P := fun r => L.sub r) e u).1 =
        castPart e u.1 := by intro l m e u; cases e; rfl
    change M.act (A.mul a b) x.1 = (castPart (P := fun r => L.sub r) _ _).1
    rw [hc]
    exact M.mul_act a b x.1)
  leibniz {i j} a x := Subtype.ext (by
    have hc : ∀ {l m : ℤ} (e : l = m) (u : L.sub l), (castPart (P := fun r => L.sub r) e u).1 =
        castPart e u.1 := by intro l m e u; cases e; rfl
    change M.d (i + j) (M.act a x.1) =
      (castPart (P := fun r => L.sub r) _ _).1 +
        koszulSign i • (castPart (P := fun r => L.sub r) _ _).1
    rw [hc, hc]
    exact M.leibniz a x.1)

private def DGSubmodule.subtypeHom {S : Type u} [CommRing S] {A : DGAlgebra S} {M : DGModule A}
    (L : DGSubmodule M) : DGHom L.toDGModule M where
  f n := (L.sub n).subtype
  comm_d _ _ := rfl
  comm_act _ _ := rfl

private theorem DGSubmodule.prevDiff_mem {S : Type u} [CommRing S] {A : DGAlgebra S}
    {M : DGModule A} (L : DGSubmodule M) (n : ℤ) {w : M.part (n - 1)} (hw : w ∈ L.sub (n - 1)) :
    M.prevDiff n w ∈ L.sub n := by
  rw [prevDiff_eq]
  exact sub_castPart_mem L _ (L.d_mem (n - 1) hw)

private def DGSubmodule.quotient {S : Type u} [CommRing S] {A : DGAlgebra S} {M : DGModule A}
    (K : DGSubmodule M) : DGModule A where
  part n := M.part n ⧸ K.sub n
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  d n := Submodule.mapQ (K.sub n) (K.sub (n + 1)) (M.d n) (fun _ hx => K.d_mem n hx)
  d_sq n c := Submodule.Quotient.induction_on _ c fun m => by
    change Submodule.Quotient.mk (M.d (n + 1) (M.d n m)) = 0
    rw [M.d_sq, Submodule.Quotient.mk_zero]
  act {i j} :=
    { toFun := fun a =>
        Submodule.mapQ (K.sub j) (K.sub (i + j)) (M.act a) (fun _ hx => K.act_mem a hx)
      map_add' := fun a b => LinearMap.ext fun c => Submodule.Quotient.induction_on _ c fun m =>
        (congrArg (K.sub (i + j)).mkQ (LinearMap.congr_fun (M.act.map_add a b) m)).trans
          (map_add (K.sub (i + j)).mkQ (M.act a m) (M.act b m))
      map_smul' := fun s a => LinearMap.ext fun c => Submodule.Quotient.induction_on _ c fun m =>
        (congrArg (K.sub (i + j)).mkQ (LinearMap.congr_fun (M.act.map_smul s a) m)).trans
          (LinearMap.map_smul (K.sub (i + j)).mkQ s (M.act a m)) }
  one_act {n} c := Submodule.Quotient.induction_on _ c fun m => by
    have hq : ∀ {k l : ℤ} (e : k = l) (x : M.part k),
        castPart (P := fun r => M.part r ⧸ K.sub r) e (Submodule.Quotient.mk x) =
          Submodule.Quotient.mk (castPart e x) := by intro k l e x; cases e; rfl
    change castPart (P := fun r => M.part r ⧸ K.sub r) (zero_add n)
      (Submodule.Quotient.mk (M.act A.one m)) = Submodule.Quotient.mk m
    rw [hq, M.one_act]
  mul_act {i j k} a b c := Submodule.Quotient.induction_on _ c fun m => by
    have hq : ∀ {l r : ℤ} (e : l = r) (x : M.part l),
        castPart (P := fun t => M.part t ⧸ K.sub t) e (Submodule.Quotient.mk x) =
          Submodule.Quotient.mk (castPart e x) := by intro l r e x; cases e; rfl
    change Submodule.Quotient.mk (M.act (A.mul a b) m) =
      castPart (P := fun t => M.part t ⧸ K.sub t) (add_assoc i j k).symm
        (Submodule.Quotient.mk (M.act a (M.act b m)))
    rw [hq, M.mul_act]
  leibniz {i j} a c := Submodule.Quotient.induction_on _ c fun m => by
    have hq : ∀ {l r : ℤ} (e : l = r) (x : M.part l),
        castPart (P := fun t => M.part t ⧸ K.sub t) e (Submodule.Quotient.mk x) =
          Submodule.Quotient.mk (castPart e x) := by intro l r e x; cases e; rfl
    change Submodule.Quotient.mk (M.d (i + j) (M.act a m)) =
      castPart (P := fun t => M.part t ⧸ K.sub t) (add_right_comm i 1 j)
        (Submodule.Quotient.mk (M.act (A.d i a) m)) +
      koszulSign i • castPart (P := fun t => M.part t ⧸ K.sub t) (add_assoc i j 1).symm
        (Submodule.Quotient.mk (M.act a (M.d j m)))
    rw [hq, hq, M.leibniz, Submodule.Quotient.mk_add]
    exact congrArg (_ + ·) (map_zsmul (K.sub (i + j + 1)).mkQ (koszulSign i) _)

private def DGSubmodule.mkQHom {S : Type u} [CommRing S] {A : DGAlgebra S} {M : DGModule A}
    (K : DGSubmodule M) : DGHom M K.quotient where
  f n := (K.sub n).mkQ
  comm_d _ _ := rfl
  comm_act _ _ := rfl

private theorem DGSubmodule.mkQ_isQuasiIso_of_acyclic {S : Type u} [CommRing S] {A : DGAlgebra S}
    {M : DGModule A} (K : DGSubmodule M)
    (hacyc : ∀ (n : ℤ) (x : M.part n), x ∈ K.sub n → M.d n x = 0 →
      ∃ w ∈ K.sub (n - 1), M.prevDiff n w = x) :
    K.mkQHom.IsQuasiIso := fun n => by
  have hprevQ : ∀ w : M.part (n - 1),
      K.quotient.prevDiff n (Submodule.Quotient.mk w) =
        Submodule.Quotient.mk (M.prevDiff n w) := fun w =>
    (K.mkQHom.comm_prevDiff n w).symm
  constructor
  · intro c₁ c₂ hc
    refine Submodule.Quotient.induction_on _ c₁ (fun z₁ => ?_) hc
    refine Submodule.Quotient.induction_on _ c₂ fun z₂ hz => ?_
    rcases (cohMk_eq_iff K.quotient (K.mkQHom.cocycleMap n z₁) (K.mkQHom.cocycleMap n z₂)).mp hz
      with ⟨cq, hcq⟩
    refine (cohMk_eq_iff M z₁ z₂).mpr ?_
    refine Submodule.Quotient.induction_on _ cq (fun w hw => ?_) hcq
    rw [hprevQ] at hw
    change Submodule.Quotient.mk (M.prevDiff n w) = Submodule.Quotient.mk (z₁.1 - z₂.1) at hw
    have hk : (z₁.1 - z₂.1) - M.prevDiff n w ∈ K.sub n :=
      (Submodule.Quotient.eq (K.sub n)).mp hw.symm
    have hdk : M.d n ((z₁.1 - z₂.1) - M.prevDiff n w) = 0 := by
      rw [map_sub, map_sub, LinearMap.mem_ker.mp z₁.2, LinearMap.mem_ker.mp z₂.2,
        d_prevDiff, sub_zero, sub_zero]
    obtain ⟨v, _, hv⟩ := hacyc n _ hk hdk
    exact ⟨w + v, by rw [map_add, hv, add_sub_cancel]⟩
  · intro cq
    refine Submodule.Quotient.induction_on _ cq fun zq => ?_
    rcases zq with ⟨cm, hcm⟩
    refine Submodule.Quotient.induction_on _ cm (fun m hm => ?_) hcm
    have hdm : M.d n m ∈ K.sub (n + 1) := (Submodule.Quotient.mk_eq_zero (K.sub (n + 1))).mp hm
    obtain ⟨v, hv_mem, hv⟩ := hacyc (n + 1) (M.d n m) hdm (M.d_sq n m)
    let v' : M.part n := castPart (add_sub_cancel_right n 1) v
    have hv'_mem : v' ∈ K.sub n := sub_castPart_mem K _ hv_mem
    have hdv' : M.d n v' = M.d n m := by
      rw [prevDiff_eq] at hv
      dsimp only [v']
      rw [d_castPart]
      exact hv
    have hdz : M.d n (m - v') = 0 := by rw [map_sub, hdv', sub_self]
    refine ⟨M.cohMk ⟨m - v', hdz⟩, (cohMk_eq_iff K.quotient _ _).mpr ?_⟩
    refine ⟨0, ?_⟩
    rw [map_zero]
    change (0 : M.part n ⧸ K.sub n) =
      Submodule.Quotient.mk (p := K.sub n) (m - v') - Submodule.Quotient.mk (p := K.sub n) m
    rw [← Submodule.Quotient.mk_sub, sub_sub_cancel_left, eq_comm, Submodule.Quotient.mk_eq_zero]
    exact neg_mem hv'_mem

private theorem DGSubmodule.subtype_isQuasiIso {S : Type u} [CommRing S] {A : DGAlgebra S}
    {M : DGModule A} (L : DGSubmodule M)
    (hinj : ∀ (n : ℤ) (z : M.part n), z ∈ L.sub n → M.d n z = 0 → z ∈ M.coboundaries n →
      ∃ w ∈ L.sub (n - 1), M.prevDiff n w = z)
    (hsurj : ∀ (n : ℤ) (z : M.part n), M.d n z = 0 →
      ∃ y ∈ L.sub n, M.d n y = 0 ∧ y - z ∈ M.coboundaries n) :
    L.subtypeHom.IsQuasiIso := fun n => by
  have hprevL : ∀ w : L.sub (n - 1), (L.toDGModule.prevDiff n w).1 = M.prevDiff n w.1 :=
    fun w => L.subtypeHom.comm_prevDiff n w
  constructor
  · intro c₁ c₂ hc
    refine Submodule.Quotient.induction_on _ c₁ (fun z₁ => ?_) hc
    refine Submodule.Quotient.induction_on _ c₂ fun z₂ hz => ?_
    have hz' : z₁.1.1 - z₂.1.1 ∈ M.coboundaries n :=
      (cohMk_eq_iff M (L.subtypeHom.cocycleMap n z₁) (L.subtypeHom.cocycleMap n z₂)).mp hz
    refine (cohMk_eq_iff L.toDGModule z₁ z₂).mpr ?_
    obtain ⟨w, hw_mem, hw⟩ := hinj n (z₁.1.1 - z₂.1.1) (sub_mem z₁.1.2 z₂.1.2)
      (by
        have hd₁ : M.d n z₁.1.1 = 0 := congrArg Subtype.val z₁.2
        have hd₂ : M.d n z₂.1.1 = 0 := congrArg Subtype.val z₂.2
        rw [map_sub, hd₁, hd₂, sub_self]) hz'
    exact ⟨⟨w, hw_mem⟩, Subtype.ext ((hprevL ⟨w, hw_mem⟩).trans hw)⟩
  · intro c
    refine Submodule.Quotient.induction_on _ c fun z => ?_
    obtain ⟨y, hy_mem, hdy, hyz⟩ := hsurj n z.1 z.2
    refine ⟨L.toDGModule.cohMk ⟨⟨y, hy_mem⟩, Subtype.ext hdy⟩, ?_⟩
    exact (cohMk_eq_iff M _ _).mpr hyz

private def nonposUpperSub {S : Type u} [CommRing S] {A : DGAlgebra S}
    (hA : ∀ i : ℤ, 0 < i → Subsingleton (A.part i)) (M : DGModule A) (hi : ℤ) :
    DGSubmodule M where
  sub n :=
    if n < hi then ⊤
    else if n = hi then M.cocycles n
    else ⊥
  d_mem n {m} hm := by
    by_cases h1 : n + 1 < hi
    · rw [if_pos h1]; trivial
    · by_cases h2 : n + 1 = hi
      · rw [if_neg h1, if_pos h2]; exact M.d_sq n m
      · rw [if_neg h1, if_neg h2]
        by_cases hn : n = hi
        · rw [if_neg (by omega), if_pos hn] at hm
          exact hm
        · rw [if_neg (by omega), if_neg hn] at hm
          rw [(Submodule.mem_bot S).mp hm, map_zero]
          exact (Submodule.mem_bot S).mpr rfl
  act_mem {i j} a {m} hm := by
    by_cases hi_pos : 0 < i
    · rw [@Subsingleton.elim _ (hA i hi_pos) a 0, map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    · by_cases h1 : i + j < hi
      · rw [if_pos h1]; trivial
      · by_cases h2 : i + j = hi
        · rw [if_neg h1, if_pos h2]
          by_cases hj : j = hi
          · have hi0 : i = 0 := by omega
            subst hi0
            rw [if_neg (by omega), if_pos hj] at hm
            change M.d (0 + j) (M.act a m) = 0
            have hdm0 : M.d j m = 0 := hm
            rw [M.leibniz, @Subsingleton.elim _ (hA 1 (by omega)) (A.d 0 a) 0, map_zero,
              LinearMap.zero_apply, castPart_zero, hdm0, map_zero, castPart_zero, smul_zero,
              add_zero]
          · have hj_gt : hi < j := by omega
            rw [if_neg (by omega), if_neg (by omega)] at hm
            rw [(Submodule.mem_bot S).mp hm, map_zero]
            exact Submodule.zero_mem _
        · rw [if_neg h1, if_neg h2]
          rw [if_neg (by omega : ¬ j < hi), if_neg (by omega : j ≠ hi)] at hm
          rw [(Submodule.mem_bot S).mp hm, map_zero]
          exact (Submodule.mem_bot S).mpr rfl

private def nonposLowerSub {S : Type u} [CommRing S] {A : DGAlgebra S}
    (hA : ∀ i : ℤ, 0 < i → Subsingleton (A.part i)) (M : DGModule A) (lo : ℤ) :
    DGSubmodule M where
  sub n :=
    if n < lo then ⊤
    else if n = lo then M.coboundaries n
    else ⊥
  d_mem n {m} hm := by
    by_cases h1 : n + 1 < lo
    · rw [if_pos h1]; trivial
    · by_cases h2 : n + 1 = lo
      · rw [if_neg h1, if_pos h2]; exact d_mem_coboundaries M n m
      · rw [if_neg h1, if_neg h2]
        by_cases hn : n = lo
        · rw [if_neg (by omega), if_pos hn] at hm
          exact (Submodule.mem_bot S).mpr (coboundaries_le_cocycles M n hm)
        · rw [if_neg (by omega), if_neg hn] at hm
          rw [(Submodule.mem_bot S).mp hm, map_zero]
          exact (Submodule.mem_bot S).mpr rfl
  act_mem {i j} a {m} hm := by
    by_cases hi_pos : 0 < i
    · rw [@Subsingleton.elim _ (hA i hi_pos) a 0, map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    · by_cases h1 : i + j < lo
      · rw [if_pos h1]; trivial
      · by_cases h2 : i + j = lo
        · rw [if_neg h1, if_pos h2]
          by_cases hj : j = lo
          · have hi0 : i = 0 := by omega
            subst hi0
            rw [if_neg (by omega), if_pos hj] at hm
            rcases hm with ⟨w, rfl⟩
            rw [prevDiff_eq, act_castPart_right]
            have hda : A.d 0 a = 0 := @Subsingleton.elim _ (hA 1 (by omega)) _ _
            have hleib := M.leibniz a w
            have heq : M.act a (M.d (j - 1) w) =
                castPart (add_assoc 0 (j - 1) 1) (M.d (0 + (j - 1)) (M.act a w)) := by
              have h0 : castPart (add_right_comm 0 1 (j - 1)) (M.act (A.d 0 a) w) = 0 := by
                rw [hda, map_zero, LinearMap.zero_apply, castPart_zero]
              have hleib' : M.d (0 + (j - 1)) (M.act a w) =
                  castPart (add_assoc 0 (j - 1) 1).symm (M.act a (M.d (j - 1) w)) := by
                rw [koszulSign_zero, one_zsmul] at hleib
                exact hleib.trans ((congrArg (· + _) h0).trans (zero_add _))
              rw [hleib', castPart_trans, castPart_rfl]
            rw [heq, castPart_trans]
            refine ⟨castPart (by omega) (M.act a w), ?_⟩
            rw [prevDiff_eq, d_castPart, castPart_trans]
          · rw [if_neg (by omega : ¬ j < lo), if_neg hj] at hm
            rw [(Submodule.mem_bot S).mp hm, map_zero]
            exact Submodule.zero_mem _
        · rw [if_neg h1, if_neg h2]
          rw [if_neg (by omega : ¬ j < lo), if_neg (by omega : j ≠ lo)] at hm
          rw [(Submodule.mem_bot S).mp hm, map_zero]
          exact (Submodule.mem_bot S).mpr rfl

private theorem nonposLowerSub_acyclic {S : Type u} [CommRing S] {A : DGAlgebra S}
    (hA : ∀ i : ℤ, 0 < i → Subsingleton (A.part i)) (M : DGModule A) (lo : ℤ)
    (hlo : ∀ n : ℤ, n < lo → Subsingleton (M.cohomology n)) :
    ∀ (n : ℤ) (x : M.part n), x ∈ (nonposLowerSub hA M lo).sub n → M.d n x = 0 →
      ∃ w ∈ (nonposLowerSub hA M lo).sub (n - 1), M.prevDiff n w = x := by
  intro n x hx hdx
  dsimp only [nonposLowerSub] at hx ⊢
  by_cases h1 : n < lo
  · rcases (cohomology_subsingleton_iff M n).mp (hlo n h1) x hdx with ⟨w, hw⟩
    exact ⟨w, by rw [if_pos (by omega)]; trivial, hw⟩
  · by_cases h2 : n = lo
    · rw [if_neg h1, if_pos h2] at hx
      rcases hx with ⟨w, hw⟩
      exact ⟨w, by rw [if_pos (by omega)]; trivial, hw⟩
    · rw [if_neg h1, if_neg h2] at hx
      exact ⟨0, Submodule.zero_mem _, by rw [(Submodule.mem_bot S).mp hx, map_zero]⟩

private def actOneSpan {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) (k n : ℤ)
    (h : 1 + k = n) : Submodule S (M.part n) :=
  Submodule.span S {x : M.part n | ∃ (y : A.part 1) (m : M.part k), castPart h (M.act y m) = x}

private theorem actOne_mem_span {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A)
    {k n : ℤ} (h : 1 + k = n) (y : A.part 1) (m : M.part k) :
    castPart h (M.act y m) ∈ actOneSpan M k n h :=
  Submodule.subset_span ⟨y, m, rfl⟩

private theorem d_actOne_eq {S : Type u} [CommRing S] {A : DGAlgebra S}
    (hA : ∀ i : ℤ, 2 ≤ i → Subsingleton (A.part i)) (M : DGModule A)
    {k : ℤ} (y : A.part 1) (m : M.part k) :
    M.d (1 + k) (M.act y m) = -castPart (add_assoc 1 k 1).symm (M.act y (M.d k m)) := by
  have hl := M.leibniz y m
  have hdy : A.d 1 y = 0 := @Subsingleton.elim _ (hA 2 (by omega)) _ _
  rw [hdy, map_zero, LinearMap.zero_apply, castPart_zero, zero_add, koszulSign_one,
    neg_one_zsmul] at hl
  exact hl

private theorem actOne_actOne_zero {S : Type u} [CommRing S] {A : DGAlgebra S}
    (hA : ∀ i : ℤ, 2 ≤ i → Subsingleton (A.part i)) (M : DGModule A)
    {k : ℤ} (y₁ y₂ : A.part 1) (m : M.part k) :
    M.act y₁ (M.act y₂ m) = 0 := by
  apply castPart_inj (add_assoc 1 1 k).symm
  rw [← M.mul_act, @Subsingleton.elim _ (hA (1 + 1) (by omega)) (A.mul y₁ y₂) 0, map_zero,
    LinearMap.zero_apply, castPart_zero]

private def leOneUpperSub {S : Type u} [CommRing S] {A : DGAlgebra S}
    (hA : ∀ i : ℤ, 2 ≤ i → Subsingleton (A.part i)) (M : DGModule A) (b : ℤ)
    (hb1 : Subsingleton (M.cohomology (b + 1))) :
    DGSubmodule M where
  sub n :=
    if n ≤ b then ⊤
    else if h1 : n = b + 1 then
      M.cocycles n ⊔ actOneSpan M b n (by omega)
    else if h2 : n = b + 2 then
      (actOneSpan M b (b + 1) (by omega)).map
        ((castLinear S M.part (by omega : (b + 1) + 1 = n)).comp (M.d (b + 1)))
    else ⊥
  d_mem n {m} hm := by
    by_cases h0 : n + 1 ≤ b
    · rw [if_pos h0]; trivial
    · by_cases h1 : n + 1 = b + 1
      · rw [if_neg h0, dif_pos h1]
        exact Submodule.mem_sup_left (M.d_sq n m)
      · by_cases h2 : n + 1 = b + 2
        · rw [if_neg h0, dif_neg h1, dif_pos h2]
          have hn1 : n = b + 1 := by omega
          rw [if_neg (by omega), dif_pos hn1] at hm
          rcases Submodule.mem_sup.mp hm with ⟨u, hu, v, hv, rfl⟩
          rw [map_add, LinearMap.mem_ker.mp hu, zero_add]
          subst hn1
          exact ⟨v, hv, by simp only [LinearMap.comp_apply, castLinear_apply, castPart_rfl]⟩
        · rw [if_neg h0, dif_neg h1, dif_neg h2]
          by_cases hn2 : n = b + 2
          · rw [if_neg (by omega), dif_neg (by omega), dif_pos hn2] at hm
            rcases hm with ⟨v, _, rfl⟩
            simp only [LinearMap.comp_apply, castLinear_apply, d_castPart, M.d_sq, castPart_zero]
            exact (Submodule.mem_bot S).mpr rfl
          · rw [if_neg (by omega), dif_neg (by omega), dif_neg hn2] at hm
            rw [(Submodule.mem_bot S).mp hm, map_zero]
            exact (Submodule.mem_bot S).mpr rfl
  act_mem {i j} x {m} hm := by
    have hact_coc : ∀ (y : A.part 1) {z : M.part (b + 1)}, M.d (b + 1) z = 0 →
        ∃ u ∈ actOneSpan M b (b + 1) (by omega),
          M.d (b + 1) u = castPart (by omega : 1 + (b + 1) = (b + 1) + 1) (M.act y z) := by
      intro y z hdz
      rcases (cohomology_subsingleton_iff M (b + 1)).mp hb1 z hdz with ⟨w, rfl⟩
      let w₀ : M.part b := castPart (by omega) w
      refine ⟨-castPart (by omega) (M.act y w₀), neg_mem (actOne_mem_span M _ y w₀), ?_⟩
      have hw : w = castPart (by omega) w₀ := by dsimp only [w₀]; rw [castPart_trans, castPart_rfl]
      rw [map_neg, d_castPart, d_actOne_eq hA M y w₀, castPart_neg, neg_neg, prevDiff_eq,
        act_castPart_right, castPart_trans]
      have hd : M.d (b + 1 - 1) w = castPart (by omega) (M.d b w₀) := by
        rw [hw, d_castPart]
      rw [hd, act_castPart_right, castPart_trans, castPart_trans]
    by_cases hi2 : 2 ≤ i
    · rw [@Subsingleton.elim _ (hA i hi2) x 0, map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    · by_cases hij0 : i + j ≤ b
      · rw [if_pos hij0]; trivial
      · by_cases hij1 : i + j = b + 1
        · rw [if_neg hij0, dif_pos hij1]
          by_cases hi1 : i = 1
          · subst hi1
            have hj : j = b := by omega
            subst hj
            exact Submodule.mem_sup_right (actOne_mem_span M _ x m)
          · by_cases hi0 : i = 0
            · subst hi0
              have hj : j = b + 1 := by omega
              rw [if_neg (by omega), dif_pos hj] at hm
              rcases Submodule.mem_sup.mp hm with ⟨u, hu, v, hv, rfl⟩
              rw [map_add]
              refine add_mem ?_ ?_
              · subst hj
                have hleib := M.leibniz x u
                rw [LinearMap.mem_ker.mp hu, map_zero, castPart_zero, smul_zero, add_zero] at hleib
                obtain ⟨c, hc_mem, hdc⟩ := hact_coc (A.d 0 x) hu
                let c' : M.part (0 + (b + 1)) := castPart (by omega) c
                have hdiff : M.act x u - c' ∈ M.cocycles (0 + (b + 1)) := by
                  change M.d (0 + (b + 1)) (M.act x u - c') = 0
                  rw [map_sub, hleib]
                  dsimp only [c']
                  rw [d_castPart, hdc, castPart_trans, sub_self]
                have hc'_mem : c' ∈ actOneSpan M b (0 + (b + 1)) (by omega) := by
                  dsimp only [c']
                  refine Submodule.span_induction ?_
                    (by rw [castPart_zero]; exact Submodule.zero_mem _)
                    (fun p q _ _ hp hq => by rw [castPart_add]; exact add_mem hp hq)
                    (fun s p _ hp => by rw [castPart_smul]; exact Submodule.smul_mem _ s hp) hc_mem
                  rintro _ ⟨y, w, rfl⟩
                  rw [castPart_trans]
                  exact actOne_mem_span M _ y w
                rw [show M.act x u = (M.act x u - c') + c' from (sub_add_cancel _ _).symm]
                exact add_mem (Submodule.mem_sup_left hdiff) (Submodule.mem_sup_right hc'_mem)
              · refine Submodule.mem_sup_right ?_
                refine Submodule.span_induction ?_
                  (by rw [map_zero]; exact Submodule.zero_mem _)
                  (fun p q _ _ hp hq => by rw [map_add]; exact add_mem hp hq)
                  (fun s p _ hp => by rw [map_smul]; exact Submodule.smul_mem _ s hp) hv
                rintro _ ⟨y, w, rfl⟩
                rw [act_castPart_right]
                let y₀ : A.part 1 := castPart (zero_add 1) (A.mul x y)
                have hrev : M.act x (M.act y w) =
                    castPart (by omega) (M.act y₀ w) := by
                  have hma := M.mul_act x y w
                  have hy₀ : A.mul x y = castPart (zero_add 1).symm y₀ := by
                    dsimp only [y₀]; rw [castPart_trans, castPart_rfl]
                  rw [hy₀, act_castPart_left] at hma
                  apply castPart_inj (add_assoc 0 1 b).symm
                  rw [← hma, castPart_trans]
                rw [hrev, castPart_trans]
                exact actOne_mem_span M _ y₀ w
            · by_cases him1 : i = -1
              · subst him1
                have hj : j = b + 2 := by omega
                rw [if_neg (by omega), dif_neg (by omega), dif_pos hj] at hm
                rcases hm with ⟨v, hv, rfl⟩
                simp only [LinearMap.comp_apply, castLinear_apply]
                refine Submodule.span_induction ?_
                  (by rw [map_zero, castPart_zero, map_zero]; exact Submodule.zero_mem _)
                  (fun p q _ _ hp hq => by
                    rw [map_add, castPart_add, map_add]; exact add_mem hp hq)
                  (fun s p _ hp => by
                    rw [map_smul, castPart_smul, map_smul]; exact Submodule.smul_mem _ s hp) hv
                rintro _ ⟨y, w, rfl⟩
                rw [act_castPart_right]
                have hleib := M.leibniz x (castPart (by omega : 1 + b = b + 1) (M.act y w))
                rw [koszulSign_neg_one, neg_one_zsmul] at hleib
                have hrew : M.act x (M.d (b + 1)
                    (castPart (by omega : 1 + b = b + 1) (M.act y w))) =
                    castPart (by omega)
                      (M.act (A.d (-1) x) (castPart (by omega : 1 + b = b + 1) (M.act y w))) -
                    castPart (by omega) (M.d (-1 + (b + 1))
                      (M.act x (castPart (by omega : 1 + b = b + 1) (M.act y w)))) := by
                  apply castPart_inj (add_assoc (-1) (b + 1) 1).symm
                  rw [castPart_sub, castPart_trans, castPart_trans, castPart_rfl, hleib]
                  exact eq_sub_of_add_eq' (neg_add_cancel_right _ _)
                rw [hrew, castPart_sub, castPart_trans, castPart_trans]
                refine sub_mem ?_ ?_
                · refine Submodule.mem_sup_right ?_
                  rw [act_castPart_right]
                  let y₀ : A.part 1 := castPart (zero_add 1) (A.mul (A.d (-1) x) y)
                  have hrev : M.act (A.d (-1) x) (M.act y w) =
                      castPart (by omega) (M.act y₀ w) := by
                    have hma := M.mul_act (A.d (-1) x) y w
                    have hy₀ : A.mul (A.d (-1) x) y = castPart (zero_add 1).symm y₀ := by
                      dsimp only [y₀]; rw [castPart_trans, castPart_rfl]
                    rw [hy₀, act_castPart_left] at hma
                    apply castPart_inj (add_assoc (-1 + 1) 1 b).symm
                    rw [← hma, castPart_trans]
                  rw [hrev, castPart_trans, castPart_trans]
                  exact actOne_mem_span M _ y₀ w
                · refine Submodule.mem_sup_left ?_
                  change M.d (-1 + j) (castPart _ (M.d _ _)) = 0
                  rw [d_castPart, M.d_sq, castPart_zero]
              · rw [if_neg (by omega : ¬ j ≤ b), dif_neg (by omega : j ≠ b + 1),
                  dif_neg (by omega : j ≠ b + 2)] at hm
                rw [(Submodule.mem_bot S).mp hm, map_zero]
                exact Submodule.zero_mem _
        · by_cases hij2 : i + j = b + 2
          · rw [if_neg hij0, dif_neg hij1, dif_pos hij2]
            by_cases hi1 : i = 1
            · subst hi1
              have hj : j = b + 1 := by omega
              rw [if_neg (by omega), dif_pos hj] at hm
              rcases Submodule.mem_sup.mp hm with ⟨u, hu, v, hv, rfl⟩
              rw [map_add]
              refine add_mem ?_ ?_
              · subst hj
                obtain ⟨c, hc_mem, hdc⟩ := hact_coc x hu
                exact ⟨c, hc_mem, by
                  simp only [LinearMap.comp_apply, castLinear_apply, hdc, castPart_trans,
                    castPart_rfl]⟩
              · have hv0 : M.act x v = 0 := by
                  refine Submodule.span_induction ?_ (map_zero _)
                    (fun p q _ _ hp hq => by rw [map_add, hp, hq, add_zero])
                    (fun s p _ hp => by rw [map_smul, hp, smul_zero]) hv
                  rintro _ ⟨y, w, rfl⟩
                  rw [act_castPart_right, actOne_actOne_zero hA M x y w, castPart_zero]
                rw [hv0]
                exact Submodule.zero_mem _
            · by_cases hi0 : i = 0
              · subst hi0
                have hj : j = b + 2 := by omega
                rw [if_neg (by omega), dif_neg (by omega), dif_pos hj] at hm
                rcases hm with ⟨v, hv, rfl⟩
                simp only [LinearMap.comp_apply, castLinear_apply]
                refine Submodule.span_induction ?_
                  (by rw [map_zero, castPart_zero, map_zero]; exact Submodule.zero_mem _)
                  (fun p q _ _ hp hq => by
                    rw [map_add, castPart_add, map_add]; exact add_mem hp hq)
                  (fun s p _ hp => by
                    rw [map_smul, castPart_smul, map_smul]; exact Submodule.smul_mem _ s hp) hv
                rintro _ ⟨y, w, rfl⟩
                rw [act_castPart_right]
                have hleib := M.leibniz x (castPart (by omega : 1 + b = b + 1) (M.act y w))
                have hrev : M.act x (M.d (b + 1)
                    (castPart (by omega : 1 + b = b + 1) (M.act y w))) =
                    castPart (by omega) (M.d (0 + (b + 1))
                      (M.act x (castPart (by omega : 1 + b = b + 1) (M.act y w)))) := by
                  have h0 : castPart (add_right_comm 0 1 (b + 1))
                      (M.act (A.d 0 x) (castPart (by omega : 1 + b = b + 1) (M.act y w))) = 0 := by
                    rw [act_castPart_right, actOne_actOne_zero hA M (A.d 0 x) y w, castPart_zero,
                      castPart_zero]
                  have hleib' : M.d (0 + (b + 1))
                      (M.act x (castPart (by omega : 1 + b = b + 1) (M.act y w))) =
                      castPart (add_assoc 0 (b + 1) 1).symm
                        (M.act x (M.d (b + 1) (castPart (by omega) (M.act y w)))) := by
                    rw [koszulSign_zero, one_zsmul] at hleib
                    exact hleib.trans ((congrArg (· + _) h0).trans (zero_add _))
                  rw [hleib', castPart_trans, castPart_rfl]
                rw [hrev, castPart_trans]
                let y₀ : A.part 1 := castPart (zero_add 1) (A.mul x y)
                have hy₀ : castPart (by omega : 0 + (b + 1) = b + 1)
                    (M.act x (castPart (by omega) (M.act y w))) =
                    castPart (by omega : 1 + b = b + 1) (M.act y₀ w) := by
                  rw [act_castPart_right]
                  have hma := M.mul_act x y w
                  have hy1 : A.mul x y = castPart (zero_add 1).symm y₀ := by
                    dsimp only [y₀]; rw [castPart_trans, castPart_rfl]
                  rw [hy1, act_castPart_left] at hma
                  have h2 : M.act x (M.act y w) = castPart (by omega) (M.act y₀ w) := by
                    apply castPart_inj (add_assoc 0 1 b).symm
                    rw [← hma, castPart_trans]
                  rw [h2, castPart_trans, castPart_trans]
                exact ⟨castPart (by omega) (M.act y₀ w), actOne_mem_span M _ y₀ w, by
                  simp only [LinearMap.comp_apply, castLinear_apply, ← hy₀, d_castPart,
                    castPart_trans]⟩
              · rw [if_neg (by omega : ¬ j ≤ b), dif_neg (by omega : j ≠ b + 1),
                  dif_neg (by omega : j ≠ b + 2)] at hm
                rw [(Submodule.mem_bot S).mp hm, map_zero]
                exact Submodule.zero_mem _
          · rw [if_neg hij0, dif_neg hij1, dif_neg hij2]
            by_cases hi1 : i = 1
            · subst hi1
              by_cases hj2 : j = b + 2
              · rw [if_neg (by omega), dif_neg (by omega), dif_pos hj2] at hm
                rcases hm with ⟨v, hv, rfl⟩
                simp only [LinearMap.comp_apply, castLinear_apply]
                refine (Submodule.mem_bot S).mpr ?_
                refine Submodule.span_induction ?_
                  (by rw [map_zero, castPart_zero, map_zero])
                  (fun p q _ _ hp hq => by rw [map_add, castPart_add, map_add, hp, hq, add_zero])
                  (fun s p _ hp => by rw [map_smul, castPart_smul, map_smul, hp, smul_zero]) hv
                rintro _ ⟨y, w, rfl⟩
                rw [act_castPart_right]
                have hdeq := d_actOne_eq hA M x (castPart (by omega : 1 + b = b + 1) (M.act y w))
                rw [act_castPart_right, actOne_actOne_zero hA M x y w, castPart_zero,
                  map_zero] at hdeq
                have h0 : M.act x (M.d (b + 1) (castPart (by omega) (M.act y w))) = 0 :=
                  castPart_inj (add_assoc 1 (b + 1) 1).symm
                    ((neg_eq_zero.mp hdeq.symm).trans (castPart_zero _).symm)
                rw [h0, castPart_zero]
              · rw [if_neg (by omega), dif_neg (by omega), dif_neg hj2] at hm
                rw [(Submodule.mem_bot S).mp hm, map_zero]
                exact (Submodule.mem_bot S).mpr rfl
            · rw [if_neg (by omega : ¬ j ≤ b), dif_neg (by omega : j ≠ b + 1),
                dif_neg (by omega : j ≠ b + 2)] at hm
              rw [(Submodule.mem_bot S).mp hm, map_zero]
              exact (Submodule.mem_bot S).mpr rfl

private theorem leOneLowerSub_acyclic {S : Type u} [CommRing S] {A : DGAlgebra S}
    (hA : ∀ i : ℤ, 2 ≤ i → Subsingleton (A.part i)) (M : DGModule A) (a : ℤ)
    (hlo : ∀ n : ℤ, n < a → Subsingleton (M.cohomology n)) :
    ∀ (n : ℤ) (x : M.part n),
      x ∈ (leOneUpperSub hA M (a - 2) (by
        have h : a - 2 + 1 < a := by omega
        exact hlo _ h)).sub n → M.d n x = 0 →
      ∃ w ∈ (leOneUpperSub hA M (a - 2) (hlo _ (by omega))).sub (n - 1),
        M.prevDiff n w = x := by
  intro n x hx hdx
  by_cases h0 : n ≤ a - 1
  · rcases (cohomology_subsingleton_iff M n).mp (hlo n (by omega)) x hdx with ⟨w, hw⟩
    exact ⟨w, by dsimp only [leOneUpperSub]; rw [if_pos (by omega)]; trivial, hw⟩
  · by_cases h2 : n = a
    · dsimp only [leOneUpperSub] at hx ⊢
      rw [if_neg (by omega), dif_neg (by omega), dif_pos (by omega)] at hx
      rcases hx with ⟨v, hv, rfl⟩
      refine ⟨castPart (by omega) v, ?_, ?_⟩
      · rw [if_neg (by omega), dif_pos (by omega)]
        refine Submodule.mem_sup_right (Submodule.span_induction
          (fun _ ⟨y, w, hyw⟩ => by rw [← hyw, castPart_trans]; exact actOne_mem_span M _ y w)
          (by rw [castPart_zero]; exact Submodule.zero_mem _)
          (fun _ _ _ _ hp hq => by rw [castPart_add]; exact add_mem hp hq)
          (fun s _ _ hp => by rw [castPart_smul]; exact Submodule.smul_mem _ s hp) hv)
      · simp only [LinearMap.comp_apply, castLinear_apply, prevDiff_eq, d_castPart, castPart_trans]
    · dsimp only [leOneUpperSub] at hx
      rw [if_neg (by omega), dif_neg (by omega), dif_neg (by omega)] at hx
      exact ⟨0, Submodule.zero_mem _, by rw [(Submodule.mem_bot S).mp hx, map_zero]⟩

private theorem leOneUpperSub_isQuasiIso {S : Type u} [CommRing S] {A : DGAlgebra S}
    (hA : ∀ i : ℤ, 2 ≤ i → Subsingleton (A.part i)) (M : DGModule A) (b : ℤ)
    (hhi : ∀ n : ℤ, b < n → Subsingleton (M.cohomology n)) :
    (leOneUpperSub hA M b (hhi (b + 1) (by omega))).subtypeHom.IsQuasiIso := by
  let L := leOneUpperSub hA M b (hhi (b + 1) (by omega))
  refine L.subtype_isQuasiIso (fun n z hz hdz hcb => ?_) (fun n z hdz => ?_)
  · by_cases h0 : n ≤ b + 1
    · rcases hcb with ⟨w, hw⟩
      exact ⟨w, by dsimp only [L, leOneUpperSub]; rw [if_pos (by omega)]; trivial, hw⟩
    · by_cases h2 : n = b + 2
      · dsimp only [L, leOneUpperSub] at hz ⊢
        rw [if_neg (by omega), dif_neg (by omega), dif_pos h2] at hz
        rcases hz with ⟨v, hv, rfl⟩
        subst h2
        refine ⟨castPart (by omega) v, ?_, ?_⟩
        · rw [if_neg (by omega), dif_pos (by omega)]
          refine Submodule.mem_sup_right ?_
          refine Submodule.span_induction ?_
            (by rw [castPart_zero]; exact Submodule.zero_mem _)
            (fun p q _ _ hp hq => by rw [castPart_add]; exact add_mem hp hq)
            (fun s p _ hp => by rw [castPart_smul]; exact Submodule.smul_mem _ s hp) hv
          rintro _ ⟨y, w, rfl⟩
          rw [castPart_trans]
          exact actOne_mem_span M _ y w
        · simp only [LinearMap.comp_apply, castLinear_apply, prevDiff_eq, d_castPart,
            castPart_trans]
      · dsimp only [L, leOneUpperSub] at hz
        rw [if_neg (by omega), dif_neg (by omega), dif_neg h2] at hz
        exact ⟨0, Submodule.zero_mem _, by rw [(Submodule.mem_bot S).mp hz, map_zero]⟩
  · by_cases h0 : n ≤ b
    · refine ⟨z, by dsimp only [L, leOneUpperSub]; rw [if_pos h0]; trivial, hdz, ?_⟩
      rw [sub_self]; exact Submodule.zero_mem _
    · refine ⟨0, Submodule.zero_mem _, map_zero _, ?_⟩
      rw [zero_sub]
      exact neg_mem ((cohomology_subsingleton_iff M n).mp (hhi n (by omega)) z hdz)

end SubQuotDGModule

/-- **Theorem 3.1 (Sharp canonical truncation in `[lo, hi]` for non-positive dg-algebras `q = 0`).**
For any commutative ring `S`, any (not necessarily commutative or bounded-below) cohomological
dg-`S`-algebra `A` with `A^i = 0` for all `i > 0`, and any (possibly two-sided-unbounded) left
dg-`A`-module `M` with `H^n(M) = 0` for `n < lo` and `n > hi`, there exists a two-step
quasi-isomorphism span `M ←[ι] L →[π] N` (hence `DerivedIso M N`) whose target `N` is supported in
`[lo, hi]` (and hence bounded). -/
theorem bounded_derivedModel_of_nonpos {S : Type u} [CommRing S] {A : DGAlgebra S}
    (hA : ∀ i : ℤ, 0 < i → Subsingleton (A.part i)) (M : DGModule A) (lo hi : ℤ)
    (hcoh : ∀ n : ℤ, (n < lo ∨ hi < n) → Subsingleton (M.cohomology n)) :
    ∃ N : DGModule A, N.SupportedIn lo hi ∧ N.IsBounded ∧ DerivedIso M N := by
  let U := nonposUpperSub hA M hi
  have hU_qis : U.subtypeHom.IsQuasiIso := by
    refine U.subtype_isQuasiIso (fun n z hz _ hcb => ?_) (fun n z hdz => ?_)
    · by_cases h1 : n ≤ hi
      · rcases hcb with ⟨w, hw⟩
        exact ⟨w, by dsimp only [U, nonposUpperSub]; rw [if_pos (by omega)]; trivial, hw⟩
      · dsimp only [U, nonposUpperSub] at hz
        rw [if_neg (by omega), if_neg (by omega)] at hz
        exact ⟨0, Submodule.zero_mem _, by rw [(Submodule.mem_bot S).mp hz, map_zero]⟩
    · by_cases h1 : n < hi
      · exact ⟨z, by dsimp only [U, nonposUpperSub]; rw [if_pos h1]; trivial, hdz, by
          rw [sub_self]; exact Submodule.zero_mem _⟩
      · by_cases h2 : n = hi
        · exact ⟨z, by dsimp only [U, nonposUpperSub]; rw [if_neg h1, if_pos h2]; exact hdz,
            hdz, by rw [sub_self]; exact Submodule.zero_mem _⟩
        · refine ⟨0, Submodule.zero_mem _, map_zero _, ?_⟩
          rw [zero_sub]
          exact neg_mem ((cohomology_subsingleton_iff M n).mp (hcoh n (Or.inr (by omega))) z hdz)
  have hU_lo : ∀ n : ℤ, n < lo → Subsingleton (U.toDGModule.cohomology n) := fun n hn =>
    ⟨fun c₁ c₂ => (hU_qis n).1 (@Subsingleton.elim _ (hcoh n (Or.inl hn)) _ _)⟩
  let K := nonposLowerSub hA U.toDGModule lo
  have hK_qis : K.mkQHom.IsQuasiIso :=
    K.mkQ_isQuasiIso_of_acyclic (nonposLowerSub_acyclic hA U.toDGModule lo hU_lo)
  have hsupp : K.quotient.SupportedIn lo hi := fun n hn => by
    rcases hn with hlt | hgt
    · refine ⟨fun c₁ c₂ => Submodule.Quotient.induction_on _ c₁ fun x₁ =>
        Submodule.Quotient.induction_on _ c₂ fun x₂ =>
          (Submodule.Quotient.eq (K.sub n)).mpr ?_⟩
      dsimp only [K, nonposLowerSub]; rw [if_pos hlt]; trivial
    · have hUsub : Subsingleton (U.toDGModule.part n) := ⟨fun x₁ x₂ => Subtype.ext (by
        rcases x₁ with ⟨v₁, h1⟩; rcases x₂ with ⟨v₂, h2⟩
        dsimp only [U, nonposUpperSub] at h1 h2
        rw [if_neg (by omega), if_neg (by omega)] at h1 h2
        exact ((Submodule.mem_bot S).mp h1).trans ((Submodule.mem_bot S).mp h2).symm)⟩
      exact ⟨fun c₁ c₂ => Submodule.Quotient.induction_on _ c₁ fun x₁ =>
        Submodule.Quotient.induction_on _ c₂ fun x₂ =>
          congrArg Submodule.Quotient.mk (Subsingleton.elim x₁ x₂)⟩
  exact ⟨K.quotient, hsupp, ⟨lo, hi, hsupp⟩,
    Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨U.subtypeHom, hU_qis⟩))
      (Relation.EqvGen.rel _ _ ⟨K.mkQHom, hK_qis⟩)⟩

/-- **Theorem 3.2a (One-step surjective truncation in `[a - 1, D]` for bounded-above modules when
`q ≤ 1`).** For any commutative ring `S`, any (not necessarily commutative or bounded-below)
cohomological dg-`S`-algebra `A` with arbitrary differential and `A^i = 0` for all `i ≥ 2`, and any
left dg-`A`-module `M` with `M^n = 0` for all `n > D` and `H^n(M) = 0` for all `n < a`, there
exists a bounded dg-`A`-module `N` supported in `[a - 1, D]` together with a surjective
quasi-isomorphism `π : M → N` (and hence `DerivedIso M N`). -/
theorem bounded_derivedModel_of_le_one_boundedAbove {S : Type u} [CommRing S] {A : DGAlgebra S}
    (hA : ∀ i : ℤ, 2 ≤ i → Subsingleton (A.part i)) (M : DGModule A) (a D : ℤ)
    (hD : ∀ n : ℤ, D < n → Subsingleton (M.part n))
    (ha : ∀ n : ℤ, n < a → Subsingleton (M.cohomology n)) :
    ∃ (N : DGModule A) (π : DGHom M N),
      N.SupportedIn (a - 1) D ∧ N.IsBounded ∧
      (∀ n : ℤ, Function.Surjective (π.f n)) ∧ π.IsQuasiIso ∧ DerivedIso M N := by
  let K := leOneUpperSub hA M (a - 2) (ha (a - 2 + 1) (by omega))
  have hqis : K.mkQHom.IsQuasiIso :=
    K.mkQ_isQuasiIso_of_acyclic (leOneLowerSub_acyclic hA M a ha)
  have hsupp : K.quotient.SupportedIn (a - 1) D := fun n hn => by
    rcases hn with hlt | hgt
    · refine ⟨fun c₁ c₂ => Submodule.Quotient.induction_on _ c₁ fun x₁ =>
        Submodule.Quotient.induction_on _ c₂ fun x₂ =>
          (Submodule.Quotient.eq (K.sub n)).mpr ?_⟩
      dsimp only [K, leOneUpperSub]; rw [if_pos (by omega)]; trivial
    · exact ⟨fun c₁ c₂ => Submodule.Quotient.induction_on _ c₁ fun x₁ =>
        Submodule.Quotient.induction_on _ c₂ fun x₂ =>
          congrArg Submodule.Quotient.mk (@Subsingleton.elim _ (hD n hgt) x₁ x₂)⟩
  exact ⟨K.quotient, K.mkQHom, hsupp, ⟨a - 1, D, hsupp⟩,
    fun n => Submodule.mkQ_surjective (K.sub n), hqis,
    Relation.EqvGen.rel _ _ ⟨K.mkQHom, hqis⟩⟩

/-- **Theorem 3.2b (Two-step truncation roof in `[a - 1, b + 2]` for arbitrary unbounded modules
when `q ≤ 1`).** For any commutative ring `S`, any (not necessarily commutative or bounded-below)
cohomological dg-`S`-algebra `A` with arbitrary differential and `A^i = 0` for all `i ≥ 2`, and any
(even two-sided-unbounded) left dg-`A`-module `M` with `H^n(M) = 0` outside `[a, b]`, there exists
a bounded dg-`A`-module `N` supported in `[a - 1, b + 2]` with `DerivedIso M N`. -/
theorem bounded_derivedModel_of_le_one {S : Type u} [CommRing S] {A : DGAlgebra S}
    (hA : ∀ i : ℤ, 2 ≤ i → Subsingleton (A.part i)) (M : DGModule A) (a b : ℤ)
    (hcoh : ∀ n : ℤ, (n < a ∨ b < n) → Subsingleton (M.cohomology n)) :
    ∃ N : DGModule A, N.SupportedIn (a - 1) (b + 2) ∧ N.IsBounded ∧ DerivedIso M N := by
  let L := leOneUpperSub hA M b (hcoh (b + 1) (Or.inr (by omega)))
  have hLqis : L.subtypeHom.IsQuasiIso :=
    leOneUpperSub_isQuasiIso hA M b (fun n hn => hcoh n (Or.inr hn))
  have hLhi : ∀ n : ℤ, b + 2 < n → Subsingleton (L.toDGModule.part n) := fun n hn =>
    ⟨fun x₁ x₂ => Subtype.ext (by
      rcases x₁ with ⟨v₁, h1⟩; rcases x₂ with ⟨v₂, h2⟩
      dsimp only [L, leOneUpperSub] at h1 h2
      rw [if_neg (by omega), dif_neg (by omega), dif_neg (by omega)] at h1 h2
      exact ((Submodule.mem_bot S).mp h1).trans ((Submodule.mem_bot S).mp h2).symm)⟩
  have hLlo : ∀ n : ℤ, n < a → Subsingleton (L.toDGModule.cohomology n) := fun n hn =>
    ⟨fun c₁ c₂ => (hLqis n).1 (@Subsingleton.elim _ (hcoh n (Or.inl hn)) _ _)⟩
  obtain ⟨N, _, hsupp, hbN, _, _, hLN⟩ :=
    bounded_derivedModel_of_le_one_boundedAbove hA L.toDGModule a (b + 2) hLhi hLlo
  exact ⟨N, hsupp, hbN, Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨L.subtypeHom, hLqis⟩)) hLN⟩

/-- Inductive upper bound `pd_S(M) ≤ g` on the projective dimension of an `S`-module `M : Type u`:
`pd_S(M) ≤ 0` asserts that `M` is `S`-projective, and `pd_S(M) ≤ g + 1` asserts the existence of a
short exact sequence `0 → K → P → M → 0` of `S`-modules in `Type u` with `P` projective and
`pd_S(K) ≤ g`. -/
inductive HasProjDimLE (S : Type u) [CommRing S] :
    ∀ (M : Type u) [AddCommGroup M] [Module S M], ℕ → Prop
  | zero (M : Type u) [AddCommGroup M] [Module S M] :
      Module.Projective S M → HasProjDimLE S M 0
  | succ {g : ℕ} (M P K : Type u) [AddCommGroup M] [Module S M]
      [AddCommGroup P] [Module S P] [AddCommGroup K] [Module S K]
      (i : K →ₗ[S] P) (π : P →ₗ[S] M) :
      Module.Projective S P → Function.Injective i → Function.Surjective π →
      LinearMap.range i = LinearMap.ker π → HasProjDimLE S K g → HasProjDimLE S M (g + 1)

/-- Upper bound `gldim(S) ≤ g` on the global dimension of a commutative ring `S : Type u`: every
`S`-module `M : Type u` (finitely or infinitely generated) has projective dimension at most `g`. -/
def HasGlobalDimLE (S : Type u) [CommRing S] (g : ℕ) : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module S M], HasProjDimLE S M g

section ProjDimAndFiltration

private theorem fSel_ex {S : Type u} [CommRing S] (P : Prop) (x : S) :
    ∃ s : S, (P → s = x) ∧ (¬ P → s = 0) := by
  by_cases h : P
  · exact ⟨x, fun _ => rfl, fun hn => False.elim (hn h)⟩
  · exact ⟨0, fun hp => False.elim (h hp), fun _ => rfl⟩

private noncomputable def fFilter {S α : Type u} [CommRing S] (p : α → Prop) :
    (α →₀ S) →ₗ[S] (α →₀ S) where
  toFun v :=
    Finsupp.onFinset v.support (fun a => (fSel_ex (p a) (v a)).choose) fun a hne =>
      Finsupp.mem_support_iff.mpr fun hv0 => hne (by
        by_cases ha : p a
        · exact ((fSel_ex (p a) (v a)).choose_spec.1 ha).trans hv0
        · exact (fSel_ex (p a) (v a)).choose_spec.2 ha)
  map_add' u v := Finsupp.ext fun a => by
    change (fSel_ex (p a) ((u + v) a)).choose =
      (fSel_ex (p a) (u a)).choose + (fSel_ex (p a) (v a)).choose
    by_cases ha : p a
    · rw [(fSel_ex (p a) ((u + v) a)).choose_spec.1 ha, (fSel_ex (p a) (u a)).choose_spec.1 ha,
        (fSel_ex (p a) (v a)).choose_spec.1 ha, Finsupp.add_apply]
    · rw [(fSel_ex (p a) ((u + v) a)).choose_spec.2 ha, (fSel_ex (p a) (u a)).choose_spec.2 ha,
        (fSel_ex (p a) (v a)).choose_spec.2 ha, add_zero]
  map_smul' c v := Finsupp.ext fun a => by
    change (fSel_ex (p a) ((c • v) a)).choose = c * (fSel_ex (p a) (v a)).choose
    by_cases ha : p a
    · rw [(fSel_ex (p a) ((c • v) a)).choose_spec.1 ha, (fSel_ex (p a) (v a)).choose_spec.1 ha,
        Finsupp.smul_apply, smul_eq_mul]
    · rw [(fSel_ex (p a) ((c • v) a)).choose_spec.2 ha, (fSel_ex (p a) (v a)).choose_spec.2 ha,
        mul_zero]

private theorem fFilter_pos {S α : Type u} [CommRing S] (p : α → Prop) (v : α →₀ S) {a : α}
    (ha : p a) : fFilter p v a = v a :=
  (fSel_ex (p a) (v a)).choose_spec.1 ha

private theorem fFilter_neg {S α : Type u} [CommRing S] (p : α → Prop) (v : α →₀ S) {a : α}
    (ha : ¬ p a) : fFilter p v a = 0 :=
  (fSel_ex (p a) (v a)).choose_spec.2 ha

private theorem fFilter_mem {S α : Type u} [CommRing S] {p : α → Prop} {v : α →₀ S} {a : α}
    (ha : a ∈ (fFilter p v).support) : a ∈ v.support ∧ p a := by
  have hne : fFilter p v a ≠ 0 := Finsupp.mem_support_iff.mp ha
  have hp : p a := by by_contra hn; exact hne (fFilter_neg p v hn)
  exact ⟨Finsupp.mem_support_iff.mpr (by rwa [fFilter_pos p v hp] at hne), hp⟩

private theorem fFilter_add_not {S α : Type u} [CommRing S] (p : α → Prop) (v : α →₀ S) :
    fFilter p v + fFilter (fun a => ¬ p a) v = v := Finsupp.ext fun a => by
  rw [Finsupp.add_apply]
  by_cases ha : p a
  · rw [fFilter_pos p v ha, fFilter_neg (fun x => ¬ p x) v (not_not.mpr ha), add_zero]
  · rw [fFilter_neg p v ha, fFilter_pos (fun x => ¬ p x) v ha, zero_add]

private theorem schanuel_equiv {S : Type u} [CommRing S] {M P₁ K₁ P₂ K₂ : Type u}
    [AddCommGroup M] [Module S M] [AddCommGroup P₁] [Module S P₁] [AddCommGroup K₁] [Module S K₁]
    [AddCommGroup P₂] [Module S P₂] [AddCommGroup K₂] [Module S K₂]
    (i₁ : K₁ →ₗ[S] P₁) (π₁ : P₁ →ₗ[S] M) (hP₁ : Module.Projective S P₁)
    (hi₁ : Function.Injective i₁) (hπ₁ : Function.Surjective π₁)
    (hex₁ : LinearMap.range i₁ = LinearMap.ker π₁)
    (i₂ : K₂ →ₗ[S] P₂) (π₂ : P₂ →ₗ[S] M) (hP₂ : Module.Projective S P₂)
    (hi₂ : Function.Injective i₂) (hπ₂ : Function.Surjective π₂)
    (hex₂ : LinearMap.range i₂ = LinearMap.ker π₂) :
    Nonempty ((P₁ × K₂) ≃ₗ[S] (P₂ × K₁)) := by
  let E : Submodule S (P₁ × P₂) :=
    LinearMap.ker (π₁.comp (LinearMap.fst S P₁ P₂) - π₂.comp (LinearMap.snd S P₁ P₂))
  have hmemE : ∀ p : P₁ × P₂, p ∈ E ↔ π₁ p.1 = π₂ p.2 := fun p => by
    change π₁ p.1 - π₂ p.2 = 0 ↔ π₁ p.1 = π₂ p.2
    exact sub_eq_zero
  have split_left : ∀ {A KA B KB : Type u} [AddCommGroup A] [Module S A]
      [AddCommGroup KA] [Module S KA] [AddCommGroup B] [Module S B]
      [AddCommGroup KB] [Module S KB]
      (iA : KA →ₗ[S] A) (πA : A →ₗ[S] M) (hA : Module.Projective S A)
      (iB : KB →ₗ[S] B) (πB : B →ₗ[S] M) (hiB : Function.Injective iB)
      (hπB : Function.Surjective πB) (hexB : LinearMap.range iB = LinearMap.ker πB),
      let EAB : Submodule S (A × B) :=
        LinearMap.ker (πA.comp (LinearMap.fst S A B) - πB.comp (LinearMap.snd S A B))
      Nonempty (↥EAB ≃ₗ[S] (A × KB)) := by
    intro A KA B KB _ _ _ _ _ _ _ _ _ πA hA iB πB hiB hπB hexB EAB
    have hm : ∀ p : A × B, p ∈ EAB ↔ πA p.1 = πB p.2 := fun p => sub_eq_zero
    let q : ↥EAB →ₗ[S] A := (LinearMap.fst S A B).comp EAB.subtype
    have hq : Function.Surjective q := fun a => by
      obtain ⟨b, hb⟩ := hπB (πA a)
      exact ⟨⟨(a, b), (hm (a, b)).mpr hb.symm⟩, rfl⟩
    have _ := hA
    obtain ⟨σ, hσ⟩ := Module.projective_lifting_property q LinearMap.id hq
    let j : KB →ₗ[S] ↥EAB :=
      { toFun := fun k => ⟨(0, iB k), (hm (0, iB k)).mpr (by
          have hk : iB k ∈ LinearMap.ker πB := hexB ▸ ⟨k, rfl⟩
          rw [map_zero, LinearMap.mem_ker.mp hk])⟩
        map_add' := fun x y => Subtype.ext (Prod.ext (add_zero 0).symm (map_add iB x y))
        map_smul' := fun r x => Subtype.ext (Prod.ext (smul_zero r).symm (map_smul iB r x)) }
    let eKB : KB ≃ₗ[S] ↥(LinearMap.range iB) := LinearEquiv.ofInjective iB hiB
    let φ : (A × KB) →ₗ[S] ↥EAB :=
      { toFun := fun p => σ p.1 + j p.2
        map_add' := fun x y => by
          simp only [Prod.fst_add, Prod.snd_add, map_add]
          exact add_add_add_comm _ _ _ _
        map_smul' := fun r x => by
          simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add] }
    have hφ_inj : Function.Injective φ := fun p₁ p₂ hp => by
      have h1 : p₁.1 = p₂.1 := by
        have := congrArg q hp
        change q (σ p₁.1) + q (j p₁.2) = q (σ p₂.1) + q (j p₂.2) at this
        have hσ1 : q (σ p₁.1) = p₁.1 := LinearMap.congr_fun hσ p₁.1
        have hσ2 : q (σ p₂.1) = p₂.1 := LinearMap.congr_fun hσ p₂.1
        have hj1 : q (j p₁.2) = 0 := rfl
        have hj2 : q (j p₂.2) = 0 := rfl
        rw [hσ1, hσ2, hj1, hj2, add_zero, add_zero] at this
        exact this
      have h2 : j p₁.2 = j p₂.2 := by
        change σ p₁.1 + j p₁.2 = σ p₂.1 + j p₂.2 at hp
        rw [h1] at hp
        exact add_left_cancel hp
      exact Prod.ext h1 (hiB (congrArg (fun z : ↥EAB => z.1.2) h2))
    have hφ_surj : Function.Surjective φ := fun z => by
      let a := q z
      let w := z - σ a
      have hw1 : w.1.1 = 0 := by
        change q z - q (σ a) = 0
        have hσa : q (σ a) = a := LinearMap.congr_fun hσ a
        rw [hσa, sub_self]
      have hw2 : w.1.2 ∈ LinearMap.range iB := by
        rw [hexB, LinearMap.mem_ker]
        have hwE := (hm w.1).mp w.2
        rw [hw1, map_zero] at hwE
        exact hwE.symm
      let k : KB := eKB.symm ⟨w.1.2, hw2⟩
      have hik : iB k = w.1.2 := congrArg Subtype.val (eKB.apply_symm_apply ⟨w.1.2, hw2⟩)
      have hjk : j k = w := Subtype.ext (Prod.ext hw1.symm hik)
      exact ⟨(a, k), by change σ a + j k = z; rw [hjk, add_sub_cancel]⟩
    exact ⟨(LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm⟩
  obtain ⟨e₁⟩ := split_left i₁ π₁ hP₁ i₂ π₂ hi₂ hπ₂ hex₂
  obtain ⟨e₂⟩ := split_left i₂ π₂ hP₂ i₁ π₁ hi₁ hπ₁ hex₁
  let swapE : ↥E ≃ₗ[S]
      ↥(LinearMap.ker (π₂.comp (LinearMap.fst S P₂ P₁) - π₁.comp (LinearMap.snd S P₂ P₁))) :=
    { toFun := fun z => ⟨(z.1.2, z.1.1), sub_eq_zero.mpr ((hmemE z.1).mp z.2).symm⟩
      invFun := fun z => ⟨(z.1.2, z.1.1), (hmemE _).mpr (sub_eq_zero.mp z.2).symm⟩
      left_inv := fun z => Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun z => Subtype.ext (Prod.ext rfl rfl)
      map_add' := fun _ _ => Subtype.ext (Prod.ext rfl rfl)
      map_smul' := fun _ _ => Subtype.ext (Prod.ext rfl rfl) }
  exact ⟨e₁.symm.trans (swapE.trans e₂)⟩

private theorem hasProjDimLE_of_equiv {S : Type u} [CommRing S] {M N : Type u}
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    (e : M ≃ₗ[S] N) {g : ℕ} (h : HasProjDimLE S M g) : HasProjDimLE S N g := by
  cases h with
  | zero _ hP =>
    have _ := hP; exact HasProjDimLE.zero N (Module.Projective.of_equiv e)
  | succ _ P K i π hP hi hπ hex hK =>
    refine HasProjDimLE.succ N P K i (e.toLinearMap.comp π) hP hi (e.surjective.comp hπ) ?_ hK
    rw [hex]
    ext x
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, map_eq_zero_iff _
      e.injective]

private theorem hasProjDimLE_succ_of_le {S : Type u} [CommRing S] {M : Type u}
    [AddCommGroup M] [Module S M] {g : ℕ} (h : HasProjDimLE S M g) : HasProjDimLE S M (g + 1) := by
  induction h with
  | zero M hP =>
    refine HasProjDimLE.succ M M PUnit.{u + 1} 0 LinearMap.id hP
      (fun a b _ => Subsingleton.elim a b) Function.surjective_id ?_
      (HasProjDimLE.zero PUnit.{u + 1}
        (let _ : Module.Free S PUnit.{u + 1} := Module.Free.of_subsingleton S PUnit.{u + 1}
         Module.Projective.of_free))
    rw [LinearMap.range_zero, LinearMap.ker_id]
  | succ M P K i π hP hi hπ hex _ ih =>
    exact HasProjDimLE.succ M P K i π hP hi hπ hex ih

private theorem hasProjDimLE_mono {S : Type u} [CommRing S] {M : Type u}
    [AddCommGroup M] [Module S M] {g₁ g₂ : ℕ} (hle : g₁ ≤ g₂) (h : HasProjDimLE S M g₁) :
    HasProjDimLE S M g₂ := by
  induction hle with
  | refl => exact h
  | step _ ih => exact hasProjDimLE_succ_of_le ih

private theorem hasProjDimLE_of_projective {S : Type u} [CommRing S] (P : Type u)
    [AddCommGroup P] [Module S P] (hP : Module.Projective S P) (g : ℕ) :
    HasProjDimLE S P g :=
  hasProjDimLE_mono (Nat.zero_le g) (HasProjDimLE.zero P hP)

private theorem projective_prod_of {S : Type u} [CommRing S] {P₁ P₂ : Type u}
    [AddCommGroup P₁] [Module S P₁] [AddCommGroup P₂] [Module S P₂]
    (h₁ : Module.Projective S P₁) (h₂ : Module.Projective S P₂) :
    Module.Projective S (P₁ × P₂) :=
  let _ := h₁; let _ := h₂; inferInstance

private theorem hasProjDimLE_prod {S : Type u} [CommRing S] {g : ℕ} :
    ∀ {M₁ M₂ : Type u} [AddCommGroup M₁] [Module S M₁] [AddCommGroup M₂] [Module S M₂],
      HasProjDimLE S M₁ g → HasProjDimLE S M₂ g → HasProjDimLE S (M₁ × M₂) g := by
  induction g with
  | zero =>
    intro M₁ M₂ _ _ _ _ h₁ h₂
    cases h₁ with | zero _ hP₁ =>
    cases h₂ with | zero _ hP₂ =>
    exact HasProjDimLE.zero (M₁ × M₂) (projective_prod_of hP₁ hP₂)
  | succ g ih =>
    intro M₁ M₂ _ _ _ _ h₁ h₂
    cases h₁ with | succ _ P₁ K₁ i₁ π₁ hP₁ hi₁ hπ₁ hex₁ hK₁ =>
    cases h₂ with | succ _ P₂ K₂ i₂ π₂ hP₂ hi₂ hπ₂ hex₂ hK₂ =>
    refine HasProjDimLE.succ (M₁ × M₂) (P₁ × P₂) (K₁ × K₂) (i₁.prodMap i₂) (π₁.prodMap π₂)
      (projective_prod_of hP₁ hP₂)
      (fun a b h => Prod.ext (hi₁ (congrArg Prod.fst h)) (hi₂ (congrArg Prod.snd h)))
      (fun m => by
        obtain ⟨p₁, hp₁⟩ := hπ₁ m.1; obtain ⟨p₂, hp₂⟩ := hπ₂ m.2
        exact ⟨(p₁, p₂), Prod.ext hp₁ hp₂⟩)
      ?_ (ih hK₁ hK₂)
    ext p
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.prodMap_apply, Prod.ext_iff,
      Prod.fst_zero, Prod.snd_zero]
    rw [← LinearMap.mem_ker, ← LinearMap.mem_ker, ← hex₁, ← hex₂]
    exact ⟨fun ⟨k, hk1, hk2⟩ => ⟨⟨k.1, hk1⟩, ⟨k.2, hk2⟩⟩,
      fun ⟨⟨k₁, hk1⟩, ⟨k₂, hk2⟩⟩ => ⟨(k₁, k₂), hk1, hk2⟩⟩

private theorem free_presentation (S : Type u) [CommRing S] (M : Type u)
    [AddCommGroup M] [Module S M] :
    ∃ (F K : Type u) (_ : AddCommGroup F) (_ : Module S F) (_ : AddCommGroup K) (_ : Module S K)
      (i : K →ₗ[S] F) (π : F →ₗ[S] M),
      Module.Projective S F ∧ Function.Injective i ∧ Function.Surjective π ∧
      LinearMap.range i = LinearMap.ker π := by
  let π : (M →₀ S) →ₗ[S] M := Finsupp.linearCombination S id
  have hπ : Function.Surjective π := fun m =>
    ⟨Finsupp.single m 1, by simp only [π, Finsupp.linearCombination_single, id_eq, one_smul]⟩
  let K := LinearMap.ker π
  exact ⟨M →₀ S, ↥K, inferInstance, inferInstance, inferInstance, inferInstance,
    K.subtype, π, inferInstance, Subtype.val_injective, hπ, Submodule.range_subtype K⟩

private theorem hasProjDimLE_of_retract {S : Type u} [CommRing S] {g : ℕ} :
    ∀ {M N : Type u} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
      (i : N →ₗ[S] M) (r : M →ₗ[S] N),
      r.comp i = LinearMap.id → HasProjDimLE S M g → HasProjDimLE S N g := by
  induction g with
  | zero =>
    intro M N _ _ _ _ i r hri hM
    cases hM with | zero _ hP =>
    let _ := hP
    exact HasProjDimLE.zero N (Module.Projective.of_split i r hri)
  | succ g ih =>
    intro M N _ _ _ _ i r hri hM
    cases hM with | succ _ P K j π hP hj hπ hex hK =>
    let Q := LinearMap.ker r
    let eMQ : (N × ↥Q) ≃ₗ[S] M :=
      { toFun := fun p => i p.1 + p.2.1
        invFun := fun m => (r m, ⟨m - i (r m), by
          change r (m - i (r m)) = 0
          rw [map_sub, show r (i (r m)) = r m from LinearMap.congr_fun hri (r m), sub_self]⟩)
        left_inv := fun p => by
          have hrp : r (i p.1 + p.2.1) = p.1 := by
            rw [map_add, show r (i p.1) = p.1 from LinearMap.congr_fun hri p.1,
              LinearMap.mem_ker.mp p.2.2, add_zero]
          exact Prod.ext hrp (Subtype.ext (by
            dsimp only
            rw [hrp, add_sub_cancel_left]))
        right_inv := fun m => add_sub_cancel (i (r m)) m
        map_add' := fun x y => by
          simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]
          exact add_add_add_comm _ _ _ _
        map_smul' := fun s x => by
          simp only [Prod.smul_fst, Prod.smul_snd, map_smul, SetLike.val_smul,
            RingHom.id_apply, smul_add] }
    obtain ⟨FN, KN, _, _, _, _, iN, πN, hFN, hiN, hπN, hexN⟩ := free_presentation S N
    obtain ⟨FQ, KQ, _, _, _, _, iQ, πQ, hFQ, hiQ, hπQ, hexQ⟩ := free_presentation S ↥Q
    have hprod_surj : Function.Surjective (eMQ.toLinearMap.comp (πN.prodMap πQ)) :=
      eMQ.surjective.comp fun p => by
        obtain ⟨a, ha⟩ := hπN p.1; obtain ⟨b, hb⟩ := hπQ p.2
        exact ⟨(a, b), Prod.ext ha hb⟩
    have hprod_inj : Function.Injective (iN.prodMap iQ) := fun a b h =>
      Prod.ext (hiN (congrArg Prod.fst h)) (hiQ (congrArg Prod.snd h))
    have hprod_ex : LinearMap.range (iN.prodMap iQ) =
        LinearMap.ker (eMQ.toLinearMap.comp (πN.prodMap πQ)) := by
      ext p; constructor
      · rintro ⟨k, rfl⟩
        have h1 : πN (iN k.1) = 0 := LinearMap.mem_ker.mp (hexN ▸ ⟨k.1, rfl⟩)
        have h2 : πQ (iQ k.2) = 0 := LinearMap.mem_ker.mp (hexQ ▸ ⟨k.2, rfl⟩)
        change eMQ (πN (iN k.1), πQ (iQ k.2)) = 0; rw [h1, h2]; exact map_zero eMQ
      · intro hp
        have h0 : (πN p.1, πQ p.2) = 0 := eMQ.injective (hp.trans (map_zero eMQ).symm)
        have hk1 : p.1 ∈ LinearMap.ker πN := congrArg Prod.fst h0
        have hk2 : p.2 ∈ LinearMap.ker πQ := congrArg Prod.snd h0
        obtain ⟨k₁, hk₁⟩ : p.1 ∈ LinearMap.range iN := hexN.symm ▸ hk1
        obtain ⟨k₂, hk₂⟩ : p.2 ∈ LinearMap.range iQ := hexQ.symm ▸ hk2
        exact ⟨(k₁, k₂), Prod.ext hk₁ hk₂⟩
    obtain ⟨eS⟩ := schanuel_equiv j π hP hj hπ hex
      (iN.prodMap iQ) (eMQ.toLinearMap.comp (πN.prodMap πQ)) (projective_prod_of hFN hFQ)
      hprod_inj hprod_surj hprod_ex
    have hRHS : HasProjDimLE S (P × (KN × KQ)) g :=
      hasProjDimLE_of_equiv eS.symm
        (hasProjDimLE_prod (hasProjDimLE_of_projective (FN × FQ) (projective_prod_of hFN hFQ) g) hK)
    let inKN : KN →ₗ[S] P × (KN × KQ) :=
      (LinearMap.inr S P (KN × KQ)).comp (LinearMap.inl S KN KQ)
    let prKN : (P × (KN × KQ)) →ₗ[S] KN :=
      (LinearMap.fst S KN KQ).comp (LinearMap.snd S P (KN × KQ))
    have hKN : HasProjDimLE S KN g := ih inKN prKN (LinearMap.ext fun _ => rfl) hRHS
    exact HasProjDimLE.succ N FN KN iN πN hFN hiN hπN hexN hKN

private theorem hasProjDimLE_syzygy {S : Type u} [CommRing S] {M P K : Type u}
    [AddCommGroup M] [Module S M] [AddCommGroup P] [Module S P] [AddCommGroup K] [Module S K]
    (i : K →ₗ[S] P) (π : P →ₗ[S] M) (hP : Module.Projective S P)
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : LinearMap.range i = LinearMap.ker π) {g : ℕ}
    (hM : HasProjDimLE S M (g + 1)) : HasProjDimLE S K g := by
  cases hM with
  | succ _ P' K' i' π' hP' hi' hπ' hex' hK' =>
    obtain ⟨eS⟩ := schanuel_equiv i' π' hP' hi' hπ' hex' i π hP hi hπ hex
    have hPK : HasProjDimLE S (P' × K) g :=
      hasProjDimLE_of_equiv eS.symm
        (hasProjDimLE_prod (hasProjDimLE_of_projective P hP g) hK')
    exact hasProjDimLE_of_retract (LinearMap.inr S P' K) (LinearMap.snd S P' K)
      (LinearMap.ext fun _ => rfl) hPK

private theorem exists_max_of_finset {I : Type u} (r : I → I → Prop) [IsStrictTotalOrder I r]
    {α : Type u} (s : Finset α) (hs : s.Nonempty) (f : α → I) :
    ∃ a ∈ s, ∀ b ∈ s, r (f b) (f a) ∨ f b = f a := by
  have hlist : ∀ l : List α, l ≠ [] → ∃ a ∈ l, ∀ b ∈ l, r (f b) (f a) ∨ f b = f a := by
    intro l
    induction l with
    | nil => intro h; exact False.elim (h rfl)
    | cons x xs ih =>
      intro _
      cases xs with
      | nil =>
        refine ⟨x, List.mem_singleton_self x, fun b hb => ?_⟩
        rw [List.mem_singleton.mp hb]; exact Or.inr rfl
      | cons y ys =>
        obtain ⟨m, hm, hmax⟩ := ih (List.cons_ne_nil y ys)
        rcases trichotomous_of r (f x) (f m) with hlt | heq | hgt
        · refine ⟨m, List.mem_cons_of_mem x hm, fun b hb => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact Or.inl hlt
          · exact hmax b hb'
        · refine ⟨m, List.mem_cons_of_mem x hm, fun b hb => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact Or.inr heq
          · exact hmax b hb'
        · refine ⟨x, List.mem_cons_self, fun b hb => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact Or.inr rfl
          · rcases hmax b hb' with h1 | h2
            · exact Or.inl (_root_.trans h1 hgt)
            · exact Or.inl (h2 ▸ hgt)
  rcases hs with ⟨a₀, ha₀⟩
  have hne : s.toList ≠ [] := fun he => by
    have : a₀ ∈ s.toList := Finset.mem_toList.mpr ha₀
    rw [he] at this
    exact List.not_mem_nil this
  obtain ⟨a, ha, hmax⟩ := hlist s.toList hne
  exact ⟨a, Finset.mem_toList.mp ha, fun b hb => hmax b (Finset.mem_toList.mpr hb)⟩

private theorem mem_iSup_of_strictTotalOrder {S : Type u} [CommRing S] {M : Type u}
    [AddCommGroup M] [Module S M] {I : Type u} (r : I → I → Prop) [IsStrictTotalOrder I r]
    (F : I → Submodule S M) (hmono : ∀ {i j : I}, r i j → F i ≤ F j) {x : M}
    (hx : x ∈ ⨆ i : I, F i) (hx0 : x ≠ 0) :
    ∃ i : I, x ∈ F i := by
  have _ : Nonempty I := by
    by_contra hem
    have _ : IsEmpty I := not_nonempty_iff.mp hem
    rw [iSup_of_empty] at hx
    exact hx0 ((Submodule.mem_bot S).mp hx)
  have hdir : Directed (· ≤ ·) F := fun i j => by
    rcases trichotomous_of r i j with hlt | rfl | hgt
    · exact ⟨j, hmono hlt, le_rfl⟩
    · exact ⟨i, le_rfl, le_rfl⟩
    · exact ⟨i, le_rfl, hmono hgt⟩
  exact (Submodule.mem_iSup_of_directed F hdir).mp hx

private theorem mem_lt_iSup_iff {S : Type u} [CommRing S] {M : Type u}
    [AddCommGroup M] [Module S M] {I : Type u} (r : I → I → Prop) [IsStrictTotalOrder I r]
    (F : I → Submodule S M) (hmono : ∀ {i j : I}, r i j → F i ≤ F j) (i : I) {x : M}
    (hx0 : x ≠ 0) :
    x ∈ (⨆ j : {j : I // r j i}, F j.1) ↔ ∃ j : I, r j i ∧ x ∈ F j := by
  constructor
  · intro hx
    let r' : {j : I // r j i} → {j : I // r j i} → Prop := fun a b => r a.1 b.1
    have _ : IsStrictTotalOrder {j : I // r j i} r' :=
      { trichotomous := fun a b h1 h2 => Subtype.ext
          (((trichotomous_of r a.1 b.1).resolve_left h1).resolve_right h2)
        irrefl := fun a => irrefl_of r a.1
        trans := fun _ _ _ => _root_.trans (r := r) }
    obtain ⟨⟨j, hj⟩, hxj⟩ :=
      mem_iSup_of_strictTotalOrder r' (fun j : {j : I // r j i} => F j.1)
        (fun h => hmono h) hx hx0
    exact ⟨j, hj, hxj⟩
  · rintro ⟨j, hj, hxj⟩
    exact Submodule.mem_iSup_of_mem (⟨j, hj⟩ : {j : I // r j i}) hxj

private theorem filtration_complements {S : Type u} [CommRing S] {M : Type u}
    [AddCommGroup M] [Module S M] {I : Type u} (r : I → I → Prop) [IsWellOrder I r]
    (F : I → Submodule S M) (hmono : ∀ {i j : I}, r i j → F i ≤ F j)
    (hproj : ∀ i : I,
      Module.Projective S (↥(F i) ⧸ (⨆ j : {j : I // r j i}, F j.1).comap (F i).subtype)) :
    ∃ P : I → Submodule S M,
      (∀ i : I, P i ≤ F i) ∧
      (∀ i : I, P i ⊓ (⨆ j : {j : I // r j i}, F j.1) = ⊥) ∧
      (∀ i : I, (⨆ j : {j : I // r j i}, F j.1) ⊔ P i = F i) ∧
      (∀ i : I, Nonempty
        (↥(P i) ≃ₗ[S] (↥(F i) ⧸ (⨆ j : {j : I // r j i}, F j.1).comap (F i).subtype))) := by
  let Flt : I → Submodule S M := fun i => ⨆ j : {j : I // r j i}, F j.1
  have hsplit : ∀ i : I, ∃ Pi : Submodule S M,
      Pi ≤ F i ∧ Pi ⊓ Flt i = ⊥ ∧ Flt i ⊔ Pi = F i ∧
      Nonempty (↥Pi ≃ₗ[S] (↥(F i) ⧸ (Flt i).comap (F i).subtype)) := fun i => by
    let K := (Flt i).comap (F i).subtype
    let Q := ↥(F i) ⧸ K
    have _ : Module.Projective S Q := hproj i
    obtain ⟨σ, hσ⟩ :=
      Module.projective_lifting_property K.mkQ LinearMap.id (Submodule.mkQ_surjective K)
    have hσ_inj : Function.Injective ((F i).subtype.comp σ) := fun a b hab => by
      have h1 : σ a = σ b := Subtype.ext hab
      have ha : K.mkQ (σ a) = a := LinearMap.congr_fun hσ a
      have hb : K.mkQ (σ b) = b := LinearMap.congr_fun hσ b
      rw [← ha, ← hb, h1]
    let Pi : Submodule S M := LinearMap.range ((F i).subtype.comp σ)
    have hle : Pi ≤ F i := by rintro _ ⟨q, rfl⟩; exact (σ q).2
    have hdisj : Pi ⊓ Flt i = ⊥ := (Submodule.eq_bot_iff _).mpr fun x ⟨hxP, hxL⟩ => by
      rcases hxP with ⟨q, rfl⟩
      have hmem : σ q ∈ K := hxL
      have hq0 : q = 0 := by
        have hq : K.mkQ (σ q) = q := LinearMap.congr_fun hσ q
        exact hq.symm.trans ((Submodule.Quotient.mk_eq_zero K).mpr hmem)
      rw [hq0, map_zero]
    have hsup : Flt i ⊔ Pi = F i := le_antisymm
      (sup_le (iSup_le fun j => hmono j.2) hle)
      (fun x hx => by
        let y : ↥(F i) := ⟨x, hx⟩
        let p : ↥(F i) := σ (K.mkQ y)
        have hdiff : y - p ∈ K := by
          rw [← Submodule.Quotient.mk_eq_zero K]
          change K.mkQ (y - p) = 0
          rw [map_sub, show K.mkQ p = K.mkQ y from LinearMap.congr_fun hσ (K.mkQ y), sub_self]
        rw [(sub_add_cancel x p.1).symm]
        exact Submodule.add_mem_sup hdiff ⟨K.mkQ y, rfl⟩)
    exact ⟨Pi, hle, hdisj, hsup, ⟨(LinearEquiv.ofInjective ((F i).subtype.comp σ) hσ_inj).symm⟩⟩
  choose P hle hdisj hsup heq using hsplit
  exact ⟨P, hle, hdisj, hsup, heq⟩

private noncomputable def decProp (P : Prop) : Decidable P := by
  by_cases h : P
  · exact isTrue h
  · exact isFalse h

private theorem directSum_of_wellOrder_filtration {S : Type u} [CommRing S] {M : Type u}
    [AddCommGroup M] [Module S M] {I : Type u} (r : I → I → Prop) [IsWellOrder I r]
    (F : I → Submodule S M) (hmono : ∀ {i j : I}, r i j → F i ≤ F j) (htop : ⨆ i : I, F i = ⊤)
    (hproj : ∀ i : I,
      Module.Projective S (↥(F i) ⧸ (⨆ j : {j : I // r j i}, F j.1).comap (F i).subtype)) :
    ∃ P : I → Submodule S M,
      (∀ i, Nonempty (↥(P i) ≃ₗ[S]
        (↥(F i) ⧸ (⨆ j : {j : I // r j i}, F j.1).comap (F i).subtype))) ∧
      Nonempty (DirectSum I (fun i => ↥(P i)) ≃ₗ[S] M) := by
  let Flt : I → Submodule S M := fun i => ⨆ j : {j : I // r j i}, F j.1
  obtain ⟨P, hle, hdisj, hsup, heq⟩ := filtration_complements r F hmono hproj
  let _ : DecidableEq I := fun a b => decProp (a = b)
  let _ : ∀ (i : I) (x : ↥(P i)), Decidable (x ≠ 0) := fun _ _ => decProp _
  let φ : DirectSum I (fun i => ↥(P i)) →ₗ[S] M := DirectSum.toModule S I M fun i => (P i).subtype
  have hinj : Function.Injective φ := fun u₁ u₂ hu => by
    let v := u₁ - u₂
    suffices v = 0 from sub_eq_zero.mp this
    by_contra hne
    obtain ⟨m, hm, hmax⟩ := exists_max_of_finset r (DFinsupp.support v)
      (Finset.nonempty_iff_ne_empty.mpr fun he => hne (DFinsupp.ext fun i => by
        by_contra hi; exact Finset.notMem_empty i (he ▸ (DFinsupp.mem_support_toFun v i).mpr hi)))
      id
    have hsum : φ v = ∑ i ∈ DFinsupp.support v, (v i).1 := by
      change DFinsupp.sumAddHom (fun i => (P i).subtype.toAddMonoidHom) v = _
      rw [DFinsupp.sumAddHom_apply, DFinsupp.sum]; rfl
    rw [map_sub, hu, sub_self, ← Finset.add_sum_erase _ _ hm] at hsum
    have hrest : ∑ i ∈ (DFinsupp.support v).erase m, (v i).1 ∈ Flt m :=
      Submodule.sum_mem _ fun i hi => by
        obtain ⟨hne_m, his⟩ := Finset.mem_erase.mp hi
        exact Submodule.mem_iSup_of_mem (⟨i, (hmax i his).resolve_right hne_m⟩ : {j // r j m})
          (hle i (v i).2)
    have hboth : (v m).1 ∈ P m ⊓ Flt m :=
      ⟨(v m).2, (eq_neg_of_add_eq_zero_left hsum.symm) ▸ neg_mem hrest⟩
    rw [hdisj m] at hboth
    exact (DFinsupp.mem_support_toFun v m).mp hm (Subtype.ext ((Submodule.mem_bot S).mp hboth))
  have hFle : ∀ i : I, F i ≤ LinearMap.range φ := fun i =>
    WellFounded.induction (C := fun x => F x ≤ LinearMap.range φ)
      (IsWellFounded.wf (r := r)) i fun i ih => by
      rw [← hsup i]; refine sup_le (iSup_le fun j => ih j.1 j.2) fun x hx =>
        ⟨DirectSum.lof S I (fun k => ↥(P k)) i ⟨x, hx⟩, by
          dsimp only [φ]; exact DirectSum.toModule_lof (M := fun k => ↥(P k)) S i ⟨x, hx⟩⟩
  exact ⟨P, heq, ⟨LinearEquiv.ofBijective φ
    ⟨hinj, fun x => iSup_le hFle (htop.symm ▸ Submodule.mem_top)⟩⟩⟩

private theorem free_of_wellOrder_filtration {S : Type u} [CommRing S] {M : Type u}
    [AddCommGroup M] [Module S M] {I : Type u} (r : I → I → Prop) [IsWellOrder I r]
    (F : I → Submodule S M) (hmono : ∀ {i j : I}, r i j → F i ≤ F j) (htop : ⨆ i : I, F i = ⊤)
    (hfree : ∀ i : I,
      Module.Free S (↥(F i) ⧸ (⨆ j : {j : I // r j i}, F j.1).comap (F i).subtype)) :
    Module.Free S M := by
  obtain ⟨P, heq, ⟨eM⟩⟩ := directSum_of_wellOrder_filtration r F hmono htop
    (fun i => let _ := hfree i; Module.Projective.of_free)
  have _ : ∀ i, Module.Free S ↥(P i) := fun i =>
    let _ := hfree i; Module.Free.of_equiv (heq i).some.symm
  let _ : DecidableEq I := fun a b => decProp (a = b)
  exact Module.Free.of_basis ((DFinsupp.basis fun i => Module.Free.chooseBasis S ↥(P i)).map eM)

private theorem projective_of_wellOrder_filtration {S : Type u} [CommRing S] {M : Type u}
    [AddCommGroup M] [Module S M] {I : Type u} (r : I → I → Prop) [IsWellOrder I r]
    (F : I → Submodule S M) (hmono : ∀ {i j : I}, r i j → F i ≤ F j) (htop : ⨆ i : I, F i = ⊤)
    (hproj : ∀ i : I,
      Module.Projective S (↥(F i) ⧸ (⨆ j : {j : I // r j i}, F j.1).comap (F i).subtype)) :
    Module.Projective S M := by
  obtain ⟨P, heq, ⟨eM⟩⟩ := directSum_of_wellOrder_filtration r F hmono htop hproj
  have _ : ∀ i, Module.Projective S ↥(P i) := fun i =>
    let _ := hproj i; Module.Projective.of_equiv (heq i).some.symm
  let _ : DecidableEq I := fun a b => decProp (a = b)
  exact Module.Projective.of_equiv eM

private theorem hasProjDimLE_of_wellOrder_filtration {S : Type u} [CommRing S] {g : ℕ} :
    ∀ {M : Type u} [AddCommGroup M] [Module S M] {I : Type u} (r : I → I → Prop) [IsWellOrder I r]
      (F : I → Submodule S M),
      (∀ {i j : I}, r i j → F i ≤ F j) →
      (⨆ i : I, F i = ⊤) →
      (∀ i : I,
        HasProjDimLE S (↥(F i) ⧸ (⨆ j : {j : I // r j i}, F j.1).comap (F i).subtype) g) →
      HasProjDimLE S M g := by
  induction g with
  | zero =>
    intro M _ _ I r _ F hmono htop hq
    refine HasProjDimLE.zero M (projective_of_wellOrder_filtration r F hmono htop fun i => ?_)
    cases hq i with | zero _ hP => exact hP
  | succ g ih =>
    intro M _ _ I r _ F hmono htop hq
    let Flt : I → Submodule S M := fun i => ⨆ j : {j : I // r j i}, F j.1
    let X : Type u := {x : M // x ≠ 0}
    let π : (X →₀ S) →ₗ[S] M := Finsupp.linearCombination S Subtype.val
    have hπ : Function.Surjective π := fun m => by
      by_cases hm : m = 0
      · exact ⟨0, by rw [hm, map_zero]⟩
      · exact ⟨Finsupp.single ⟨m, hm⟩ 1, by
          simp only [π, Finsupp.linearCombination_single, one_smul]⟩
    let Ω : Submodule S (X →₀ S) := LinearMap.ker π
    let coordSub : Submodule S M → Submodule S (X →₀ S) := fun N =>
      { carrier := {v : X →₀ S | ∀ x ∈ v.support, x.1 ∈ N}
        zero_mem' := fun _ hx => False.elim ((Finsupp.mem_support_iff.mp hx) rfl)
        add_mem' := fun {a b} ha hb x hx => by
          by_cases hxa : x ∈ a.support
          · exact ha x hxa
          · have hxb : x ∈ b.support := Finsupp.mem_support_iff.mpr fun h0 =>
              (Finsupp.mem_support_iff.mp hx) (by
                rw [Finsupp.add_apply, Finsupp.notMem_support_iff.mp hxa, h0, add_zero])
            exact hb x hxb
        smul_mem' := fun c {a} ha x hx =>
          ha x (Finsupp.support_smul hx) }
    let G : I → Submodule S ↥Ω := fun i => (coordSub (F i)).comap Ω.subtype
    have hG_mono : ∀ {i j : I}, r i j → G i ≤ G j := fun hij v hv x hx => hmono hij (hv x hx)
    have hG_top : ⨆ i : I, G i = ⊤ := eq_top_iff.mpr fun v _ => by
      by_cases hv0 : v.1 = 0
      · have : v = 0 := Subtype.ext hv0
        rw [this]; exact Submodule.zero_mem _
      · have hidx : ∀ x : X, ∃ i : I, x.1 ∈ F i := fun x =>
          mem_iSup_of_strictTotalOrder r F hmono (htop.symm ▸ Submodule.mem_top) x.2
        choose idx hidx_mem using hidx
        obtain ⟨xm, _, hmax⟩ := exists_max_of_finset r v.1.support
          (Finsupp.support_nonempty_iff.mpr hv0) idx
        refine Submodule.mem_iSup_of_mem (idx xm) fun x hx => ?_
        rcases hmax x hx with hlt | heq
        · exact hmono hlt (hidx_mem x)
        · exact heq ▸ hidx_mem x
    have hG_lt : ∀ i : I, (⨆ j : {j : I // r j i}, G j.1) = (coordSub (Flt i)).comap Ω.subtype :=
      fun i => le_antisymm
        (iSup_le fun j v hv x hx => Submodule.mem_iSup_of_mem j (hv x hx))
        (fun v hv => by
          by_cases hv0 : v.1 = 0
          · have : v = 0 := Subtype.ext hv0
            rw [this]; exact Submodule.zero_mem _
          · have hsub : ∀ x : {x : X // x ∈ v.1.support}, ∃ j : I, r j i ∧ x.1.1 ∈ F j :=
              fun x => (mem_lt_iSup_iff r F hmono i x.1.2).mp (hv x.1 x.2)
            choose jfn hjlt hjmem using hsub
            obtain ⟨xm, _, hmax⟩ := exists_max_of_finset r v.1.support.attach
              (Finset.attach_nonempty_iff.mpr (Finsupp.support_nonempty_iff.mpr hv0)) jfn
            refine Submodule.mem_iSup_of_mem (⟨jfn xm, hjlt xm⟩ : {j : I // r j i}) fun x hx => ?_
            rcases hmax ⟨x, hx⟩ (Finset.mem_attach _ _) with hlt | heq
            · exact hmono hlt (hjmem ⟨x, hx⟩)
            · have hmx := hjmem ⟨x, hx⟩; rwa [heq] at hmx)
    let _ : AddCommGroup ↥Ω := inferInstance
    have hG_quot : ∀ i : I,
        HasProjDimLE S (↥(G i) ⧸ (⨆ j : {j // r j i}, G j.1).comap (G i).subtype) g := fun i => by
        let Xi : Type u := {x : X // x.1 ∈ F i ∧ x.1 ∉ Flt i}
        let Hi : Type u := Xi →₀ S
        let KFi := (Flt i).comap (F i).subtype
        let Qi := ↥(F i) ⧸ KFi
        let ψ : Hi →ₗ[S] Qi :=
          Finsupp.linearCombination S (fun x : Xi => KFi.mkQ ⟨x.1.1, x.2.1⟩)
        have hψ_surj : Function.Surjective ψ := fun q => by
          obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.mkQ_surjective KFi q
          by_cases hmlt : m ∈ Flt i
          · refine ⟨0, ?_⟩
            rw [map_zero]
            exact ((Submodule.Quotient.mk_eq_zero KFi).mpr hmlt).symm
          · have hm0 : m ≠ 0 := fun h0 => hmlt (h0 ▸ Submodule.zero_mem _)
            refine ⟨Finsupp.single ⟨⟨m, hm0⟩, hm, hmlt⟩ 1, ?_⟩
            dsimp only [ψ]
            rw [Finsupp.linearCombination_single, one_smul]
        let res : ↥(G i) →ₗ[S] Hi :=
          { toFun := fun v =>
              Finsupp.onFinset
                (v.1.1.support.preimage (Subtype.val : Xi → X)
                  (Set.injOn_of_injective Subtype.val_injective))
                (fun x : Xi => v.1.1 x.1)
                (fun x hx =>
                  Finset.mem_preimage (f := Subtype.val).mpr (Finsupp.mem_support_iff.mpr hx))
            map_add' := fun a b => by ext x; rfl
            map_smul' := fun s a => by ext x; rfl }
        let KGi := (⨆ j : {j : I // r j i}, G j.1).comap (G i).subtype
        have hker_res : LinearMap.ker res = KGi := by
          ext v
          simp only [KGi, hG_lt i, LinearMap.mem_ker, Submodule.mem_comap]
          constructor
          · intro h0 x hx
            have hFi : x.1 ∈ F i := v.2 x hx
            by_contra hnot
            have : res v ⟨x, hFi, hnot⟩ = 0 := by rw [h0]; rfl
            exact (Finsupp.mem_support_iff.mp hx) this
          · intro hlt
            ext x
            change v.1.1 x.1 = 0
            by_contra hne
            exact x.2.2 (hlt x.1 (Finsupp.mem_support_iff.mpr hne))
        let θ : (↥(G i) ⧸ KGi) →ₗ[S] Hi :=
          Submodule.liftQ KGi res (hker_res.symm.le)
        have hθ_inj : Function.Injective θ :=
          LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot KGi res hker_res.symm.le hker_res.le)
        have hex : LinearMap.range θ = LinearMap.ker ψ := by
          ext w
          simp only [θ, Submodule.range_liftQ, LinearMap.mem_range, LinearMap.mem_ker]
          constructor
          · rintro ⟨v, rfl⟩
            let vlt := fFilter (fun x : X => x.1 ∈ Flt i) v.1.1
            let vhi := fFilter (fun x : X => x.1 ∉ Flt i) v.1.1
            have hsplit : vlt + vhi = v.1.1 :=
              fFilter_add_not (fun x : X => x.1 ∈ Flt i) v.1.1
            have hmap : Finsupp.mapDomain (Subtype.val : Xi → X) (res v) = vhi := by
              ext x
              by_cases hxl : x.1 ∈ Flt i
              · rw [fFilter_neg _ v.1.1 (not_not.mpr hxl),
                  Finsupp.mapDomain_of_notMem_range]
                rintro ⟨y, rfl⟩; exact y.2.2 hxl
              · rw [fFilter_pos _ v.1.1 hxl]
                by_cases hxf : x.1 ∈ F i
                · exact Finsupp.mapDomain_apply Subtype.val_injective (res v) ⟨x, hxf, hxl⟩
                · rw [Finsupp.mapDomain_of_notMem_range]
                  · by_contra hne; exact hxf (v.2 x (Finsupp.mem_support_iff.mpr (Ne.symm hne)))
                  · rintro ⟨y, rfl⟩; exact hxf y.2.1
            have hπ_hi : π vhi ∈ Flt i := by
              have hsum0 : π vlt + π vhi = 0 := by
                rw [← map_add, hsplit, LinearMap.mem_ker.mp v.1.2]
              have hπ_lt : π vlt ∈ Flt i :=
                Submodule.sum_mem (Flt i) fun x hx =>
                  Submodule.smul_mem (Flt i) (vlt x) (fFilter_mem hx).2
              exact (eq_neg_of_add_eq_zero_right hsum0) ▸ neg_mem hπ_lt
            have hπ_res : π (Finsupp.mapDomain (Subtype.val : Xi → X) (res v)) =
                ((res v).sum fun y s => s • (⟨y.1.1, y.2.1⟩ : ↥(F i))).1 := by
              simp only [π, Finsupp.linearCombination_mapDomain]
              change ((res v).sum fun y s => s • y.1.1) = _
              rw [Finsupp.sum, Finsupp.sum, AddSubmonoidClass.coe_finsetSum]
              rfl
            change (res v).sum (fun y s => s • KFi.mkQ ⟨y.1.1, y.2.1⟩) = 0
            have hmk : (res v).sum (fun y s => s • KFi.mkQ ⟨y.1.1, y.2.1⟩) =
                KFi.mkQ ((res v).sum fun y s => s • (⟨y.1.1, y.2.1⟩ : ↥(F i))) := by
              simp only [Finsupp.sum, map_sum, map_smul]
            rw [hmk]
            apply (Submodule.Quotient.mk_eq_zero KFi).mpr
            change ((res v).sum fun y s => s • (⟨y.1.1, y.2.1⟩ : ↥(F i))).1 ∈ Flt i
            rw [← hπ_res, hmap]
            exact hπ_hi
          · intro hψw
            let v₀ : X →₀ S := Finsupp.mapDomain (Subtype.val : Xi → X) w
            have hv₀_Fi : ∀ x ∈ v₀.support, x.1 ∈ F i := fun x hx => by
              by_contra hn
              refine Finsupp.mem_support_iff.mp hx (Finsupp.mapDomain_of_notMem_range _ _ ?_)
              rintro ⟨y, rfl⟩; exact hn y.2.1
            have hπv₀_lt : π v₀ ∈ Flt i := by
              have hmk : ψ w = KFi.mkQ (w.sum fun y s => s • (⟨y.1.1, y.2.1⟩ : ↥(F i))) := by
                change w.sum (fun y s => s • KFi.mkQ ⟨y.1.1, y.2.1⟩) = _
                simp only [Finsupp.sum, map_sum, map_smul]
              rw [hmk] at hψw
              have hmem : (w.sum fun y s => s • (⟨y.1.1, y.2.1⟩ : ↥(F i))).1 ∈ Flt i :=
                (Submodule.Quotient.mk_eq_zero KFi).mp hψw
              have heq : π v₀ = (w.sum fun y s => s • (⟨y.1.1, y.2.1⟩ : ↥(F i))).1 := by
                dsimp only [v₀, π]; rw [Finsupp.linearCombination_mapDomain]
                change (w.sum fun y s => s • y.1.1) = _
                rw [Finsupp.sum, Finsupp.sum, AddSubmonoidClass.coe_finsetSum]
                rfl
              rwa [heq]
            by_cases hm0 : π v₀ = 0
            · refine ⟨⟨⟨v₀, hm0⟩, hv₀_Fi⟩, ?_⟩
              ext y
              exact Finsupp.mapDomain_apply Subtype.val_injective w y
            · let corr : X →₀ S := Finsupp.single ⟨π v₀, hm0⟩ 1
              have hv_ker : v₀ - corr ∈ Ω := by
                change π (v₀ - corr) = 0
                rw [map_sub]
                simp only [corr, π, Finsupp.linearCombination_single, one_smul, sub_self]
              have hv_Fi : v₀ - corr ∈ coordSub (F i) :=
                sub_mem hv₀_Fi fun x hx => by
                  have hxeq : x = ⟨π v₀, hm0⟩ :=
                    Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
                  rw [hxeq]
                  exact (iSup_le fun j => hmono j.2) hπv₀_lt
              refine ⟨⟨⟨v₀ - corr, hv_ker⟩, hv_Fi⟩, ?_⟩
              ext y
              change (v₀ - corr) y.1 = w y
              have hcorr0 : corr y.1 = 0 := by
                by_contra hne
                have hyeq : y.1 = ⟨π v₀, hm0⟩ :=
                  Finset.mem_singleton.mp
                    (Finsupp.support_single_subset (Finsupp.mem_support_iff.mpr hne))
                exact y.2.2 ((congrArg Subtype.val hyeq).symm ▸ hπv₀_lt)
              rw [Finsupp.sub_apply, hcorr0, sub_zero]
              exact Finsupp.mapDomain_apply Subtype.val_injective w y
        exact hasProjDimLE_syzygy θ ψ inferInstance hθ_inj hψ_surj hex (hq i)
    have hΩ : HasProjDimLE S ↥Ω g := ih r G hG_mono hG_top hG_quot
    exact HasProjDimLE.succ M (X →₀ S) ↥Ω Ω.subtype π inferInstance Subtype.val_injective hπ
      (Submodule.range_subtype Ω) hΩ

private theorem hasGlobalDimLE_of_ideals {S : Type u} [CommRing S] {g : ℕ}
    (hI : ∀ I : Ideal S, HasProjDimLE S (S ⧸ I) g) : HasGlobalDimLE S g := by
  intro M _ _
  let r : M → M → Prop := WellOrderingRel
  let F : M → Submodule S M := fun m => Submodule.span S {x : M | r x m ∨ x = m}
  have hmono : ∀ {a b : M}, r a b → F a ≤ F b := fun hab =>
    Submodule.span_mono fun x hx =>
      Or.inl (hx.elim (fun h => _root_.trans h hab) (fun h => h ▸ hab))
  have htop : ⨆ m : M, F m = ⊤ := eq_top_iff.mpr fun m _ =>
    Submodule.mem_iSup_of_mem m (Submodule.subset_span (Or.inr rfl))
  refine hasProjDimLE_of_wellOrder_filtration r F hmono htop fun m => ?_
  let Flt : Submodule S M := ⨆ j : {j : M // r j m}, F j.1
  let K : Submodule S ↥(F m) := Flt.comap (F m).subtype
  let α : S →ₗ[S] ↥(F m) ⧸ K :=
    { toFun := fun s =>
        K.mkQ ⟨s • m, Submodule.smul_mem (F m) s (Submodule.subset_span (Or.inr rfl))⟩
      map_add' := fun a b => by
        rw [← map_add]; exact congrArg K.mkQ (Subtype.ext (add_smul a b m))
      map_smul' := fun a b => by
        rw [← map_smul]; exact congrArg K.mkQ (Subtype.ext (mul_smul a b m)) }
  have hα_surj : Function.Surjective α := fun q => by
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective K q
    have hmem : ∃ s : S, y - s • m ∈ Flt := by
      refine Submodule.span_induction ?_ ⟨0, by simp only [zero_smul, sub_zero, zero_mem]⟩
        (fun a b _ _ ⟨sa, ha⟩ ⟨sb, hb⟩ => ⟨sa + sb, by
          have heq : (a + b) - (sa + sb) • m = (a - sa • m) + (b - sb • m) := by
            rw [add_smul]; abel
          rw [heq]; exact add_mem ha hb⟩)
        (fun c a _ ⟨sa, ha⟩ => ⟨c * sa, by
          have heq : c • a - (c * sa) • m = c • (a - sa • m) := by
            rw [smul_sub, mul_smul]
          rw [heq]; exact Submodule.smul_mem Flt c ha⟩) hy
      intro x hx
      rcases hx with hlt | rfl
      · exact ⟨0, by
          rw [zero_smul, sub_zero]
          exact Submodule.mem_iSup_of_mem (⟨x, hlt⟩ : {j : M // r j m})
            (Submodule.subset_span (Or.inr rfl))⟩
      · exact ⟨1, by rw [one_smul, sub_self]; exact zero_mem Flt⟩
    obtain ⟨s, hs⟩ := hmem
    refine ⟨s, ?_⟩
    exact ((Submodule.Quotient.eq K).mpr hs).symm
  let J : Ideal S := LinearMap.ker α
  let e : (S ⧸ J) ≃ₗ[S] (↥(F m) ⧸ K) := α.quotKerEquivOfSurjective hα_surj
  exact hasProjDimLE_of_equiv e (hI J)

end ProjDimAndFiltration

section KaplanskyTheorem

private theorem nat_exists_min {p : ℕ → Prop} (hex : ∃ n : ℕ, p n) :
    ∃ m : ℕ, p m ∧ ∀ k : ℕ, k < m → ¬ p k := by
  rcases hex with ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ k : ℕ, k < n ∧ p k
    · rcases hlt with ⟨k, hk, hpk⟩
      exact ih k hk hpk
    · exact ⟨n, hn, fun k hk hpk => hlt ⟨k, hk, hpk⟩⟩

private theorem finset_equiv_fin {α : Type u} (s : Finset α) :
    Nonempty (Fin s.card ≃ ↥s) := by
  have hlist : ∀ (l : List α), l.Nodup →
      ∃ f : Fin l.length → α, Function.Injective f ∧ ∀ x : α, x ∈ l ↔ ∃ i, f i = x := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun x => ⟨fun h => False.elim (List.not_mem_nil h), fun ⟨i, _⟩ => Fin.elim0 i⟩⟩
    | cons a xs ih =>
      intro hnd
      obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
      obtain ⟨f, hfinj, hfmem⟩ := ih hnd'
      let g : Fin (xs.length + 1) → α := Fin.cases a f
      have hginj : Function.Injective g := fun i =>
        Fin.cases
          (fun j => Fin.cases (fun _ => rfl)
            (fun j' h => False.elim (ha ((hfmem a).mpr ⟨j', h.symm⟩))) j)
          (fun i' j => Fin.cases
            (fun h => False.elim (ha ((hfmem a).mpr ⟨i', h⟩)))
            (fun j' h => congrArg Fin.succ (hfinj h)) j) i
      refine ⟨g, hginj, fun x => ?_⟩
      rw [List.mem_cons, hfmem x]
      constructor
      · rintro (rfl | ⟨i, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨i.succ, rfl⟩
      · rintro ⟨i, rfl⟩
        exact Fin.cases (Or.inl rfl) (fun i' => Or.inr ⟨i', rfl⟩) i
  obtain ⟨f, hfinj, hfmem⟩ := hlist s.toList s.nodup_toList
  have hlen : s.toList.length = s.card := Finset.length_toList s
  let g : Fin s.card → ↥s := fun i =>
    ⟨f (i.cast hlen.symm), Finset.mem_toList.mp ((hfmem _).mpr ⟨i.cast hlen.symm, rfl⟩)⟩
  have hginj : Function.Injective g := fun i j hij =>
    Fin.cast_injective hlen.symm (hfinj (congrArg Subtype.val hij))
  have hgsurj : Function.Surjective g := fun ⟨x, hx⟩ => by
    obtain ⟨i, rfl⟩ := (hfmem x).mp (Finset.mem_toList.mpr hx)
    exact ⟨i.cast hlen, Subtype.ext (congrArg f (Fin.ext rfl))⟩
  exact ⟨Equiv.ofBijective g ⟨hginj, hgsurj⟩⟩

private theorem free_span_of_basis_comp.{v} {S : Type u} [CommRing S] {M J : Type u}
    {K : Type v} [AddCommGroup M] [Module S M] (b : Module.Basis J S M) (g : K → J)
    (hg : Function.Injective g) :
    Module.Free S ↥(Submodule.span S (Set.range fun k : K => b (g k))) := by
  let N := Submodule.span S (Set.range fun k : K => b (g k))
  let φN : (K →₀ S) →ₗ[S] ↥N :=
    Finsupp.linearCombination S fun k => ⟨b (g k), Submodule.subset_span ⟨k, rfl⟩⟩
  have hinj : Function.Injective φN := fun f₁ f₂ hf => by
    have h0 : Finsupp.linearCombination S b (Finsupp.mapDomain g (f₁ - f₂)) = 0 := by
      rw [Finsupp.linearCombination_mapDomain]
      have hs : (φN (f₁ - f₂)).1 = 0 := by rw [map_sub, hf, sub_self, Submodule.coe_zero]
      refine Eq.trans ?_ hs
      change ((f₁ - f₂).sum fun k s => s • b (g k)) =
        ((f₁ - f₂).sum fun k s => s • (⟨b (g k), Submodule.subset_span ⟨k, rfl⟩⟩ : ↥N)).1
      rw [Finsupp.sum, Finsupp.sum, AddSubmonoidClass.coe_finsetSum]; rfl
    have hm0 := b.linearIndependent (h0.trans (map_zero _).symm)
    exact sub_eq_zero.mp (Finsupp.ext fun k => by
      rw [← Finsupp.mapDomain_apply hg (f₁ - f₂) k, hm0]; rfl)
  refine Module.Free.of_equiv (LinearEquiv.ofBijective φN ⟨hinj, fun y => ?_⟩)
  obtain ⟨f, hf⟩ : y.1 ∈ LinearMap.range (N.subtype.comp φN) := Submodule.span_induction
    (by rintro _ ⟨k, rfl⟩; exact ⟨Finsupp.single k 1, by
          simp only [LinearMap.comp_apply, Submodule.coe_subtype, φN,
            Finsupp.linearCombination_single, one_smul]⟩)
    (zero_mem _) (fun _ _ _ _ => add_mem) (fun s _ _ => Submodule.smul_mem _ s) y.2
  exact ⟨f, Subtype.ext hf⟩

private theorem kaplansky_extract_summand {S : Type u} [CommRing S] [IsLocalRing S]
    {M : Type u} [AddCommGroup M] [Module S M] (hF : Module.Free S M)
    (e : M →ₗ[S] M) (hidem : e.comp e = e) {x : M} (hx : x ∈ LinearMap.range e) :
    ∃ (L M' : Submodule S M) (e' : ↥M' →ₗ[S] ↥M'),
      x ∈ L ∧ L ≤ LinearMap.range e ∧ Module.Free S ↥L ∧ Module.Free S ↥M' ∧
      L ⊓ M' = ⊥ ∧ L ⊔ M' = ⊤ ∧ e'.comp e' = e' ∧
      (LinearMap.range e').map M'.subtype = LinearMap.range e ⊓ M' := by
  have hex_x : e x = x := by rcases hx with ⟨u, rfl⟩; exact LinearMap.congr_fun hidem u
  have hex_p : ∃ m : ℕ, ∃ (J : Type u) (b : Module.Basis J S M), (b.repr x).support.card = m :=
    let _ := hF
    ⟨((Module.Free.chooseBasis S M).repr x).support.card,
      Module.Free.ChooseBasisIndex S M, Module.Free.chooseBasis S M, rfl⟩
  obtain ⟨m, ⟨J, b, hcard⟩, hmin⟩ := nat_exists_min hex_p
  by_cases hm0 : m = 0
  · have hx0 : x = 0 := by
      have hsupp : (b.repr x).support = ∅ := Finset.card_eq_zero.mp (hcard.trans hm0)
      exact b.repr.injective (by rw [map_zero]; exact Finsupp.support_eq_empty.mp hsupp)
    let eTop : ↥(⊤ : Submodule S M) ≃ₗ[S] M := Submodule.topEquiv
    let e' : ↥(⊤ : Submodule S M) →ₗ[S] ↥(⊤ : Submodule S M) :=
      eTop.symm.toLinearMap.comp (e.comp eTop.toLinearMap)
    have he' : e'.comp e' = e' := LinearMap.ext fun y => Subtype.ext (LinearMap.congr_fun hidem y.1)
    have hrange : (LinearMap.range e').map (⊤ : Submodule S M).subtype = LinearMap.range e ⊓ ⊤ := by
      ext z
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_inf, Submodule.mem_top,
        and_true, e', eTop, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.topEquiv_apply,
        Submodule.coe_subtype]
      exact ⟨fun ⟨_, ⟨u, rfl⟩, h⟩ => ⟨u.1, h⟩,
        fun ⟨u, hu⟩ => ⟨⟨e u, trivial⟩, ⟨⟨u, trivial⟩, rfl⟩, hu⟩⟩
    have _ := hF
    exact ⟨⊥, ⊤, e', hx0.symm ▸ Submodule.zero_mem ⊥, bot_le, inferInstance,
      Module.Free.of_equiv eTop.symm, bot_inf_eq ⊤, bot_sup_eq ⊤, he', hrange⟩
  · let T : Finset J := (b.repr x).support
    obtain ⟨σ0⟩ := finset_equiv_fin T
    let σ : Fin m ≃ ↥T := (finCongr hcard.symm).trans σ0
    let idx : Fin m → J := fun r => (σ r).1
    have hidx_inj : Function.Injective idx := fun r₁ r₂ h => σ.injective (Subtype.ext h)
    have hidx_mem : ∀ j : J, j ∈ T ↔ ∃ r : Fin m, idx r = j := fun j =>
      ⟨fun hj => ⟨σ.symm ⟨j, hj⟩, congrArg Subtype.val (σ.apply_symm_apply ⟨j, hj⟩)⟩,
       fun ⟨r, hr⟩ => hr ▸ (σ r).2⟩
    let c : Fin m → S := fun r => b.repr x (idx r)
    have hx_sum : x = ∑ r : Fin m, c r • b (idx r) := by
      have h1 : x = (b.repr x).sum (fun j s => s • b j) := (b.linearCombination_repr x).symm
      rw [h1, Finsupp.sum]
      refine (Finset.sum_coe_sort T (fun j => b.repr x j • b j)).symm.trans ?_
      exact (Fintype.sum_equiv σ (fun r => c r • b (idx r))
        (fun t : ↥T => b.repr x t.1 • b t.1) (fun _ => rfl)).symm
    have hno_comb : ∀ (k : Fin m) (d : Fin m → S),
        c k ≠ ∑ r ∈ Finset.univ.erase k, d r * c r := fun k d hck => by
      let _ : ∀ j : J, Decidable (∃ r : Fin m, r ≠ k ∧ idx r = j) := fun _ => decProp _
      have hsh : ∀ s : S,
          (b.constr S fun j => if h : ∃ r, r ≠ k ∧ idx r = j then b j + (s * d h.choose) • b (idx k)
            else b j) ∘ₗ
          (b.constr S fun j => if h : ∃ r, r ≠ k ∧ idx r = j then
            b j + (-s * d h.choose) • b (idx k) else b j) = LinearMap.id := fun s =>
        b.ext fun j => by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Module.Basis.constr_basis]
        by_cases h : ∃ r, r ≠ k ∧ idx r = j
        · have hk0 : ¬ ∃ r, r ≠ k ∧ idx r = idx k := fun ⟨r, hr, he⟩ => hr (hidx_inj he)
          simp only [h, hk0, ↓reduceDIte, map_add, map_smul, Module.Basis.constr_basis,
            add_assoc, ← add_smul, neg_mul, add_neg_cancel, zero_smul, add_zero]
        · simp only [h, ↓reduceDIte, Module.Basis.constr_basis]
      let φ := b.constr S fun j =>
        if h : ∃ r, r ≠ k ∧ idx r = j then b j + (1 * d h.choose) • b (idx k) else b j
      let ψ := b.constr S fun j =>
        if h : ∃ r, r ≠ k ∧ idx r = j then b j + (-1 * d h.choose) • b (idx k) else b j
      let b' : Module.Basis J S M :=
        b.map (LinearEquiv.ofLinearMap φ ψ (hsh 1) (by have h := hsh (-1); rwa [neg_neg] at h))
      have hx_new : x = ∑ r ∈ Finset.univ.erase k, c r • b' (idx r) := by
        have hterm : ∀ r ∈ Finset.univ.erase k,
            c r • b' (idx r) = c r • b (idx r) + (d r * c r) • b (idx k) := fun r hr => by
          have hex : ∃ r', r' ≠ k ∧ idx r' = idx r := ⟨r, Finset.ne_of_mem_erase hr, rfl⟩
          have heq : hex.choose = r := hidx_inj hex.choose_spec.2
          change c r • φ (b (idx r)) = _
          simp only [φ, Module.Basis.constr_basis, hex, ↓reduceDIte, heq, one_mul, smul_add,
            smul_smul, mul_comm]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_smul, ← hck,
          add_comm, Finset.add_sum_erase Finset.univ (fun r => c r • b (idx r))
            (Finset.mem_univ k), ← hx_sum]
      have hrepr' : b'.repr x = ∑ r ∈ Finset.univ.erase k, Finsupp.single (idx r) (c r) := by
        rw [hx_new, map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
      have hsub_supp : ∀ j ∈ (b'.repr x).support, ∃ r ∈ Finset.univ.erase k, idx r = j := by
        intro j hj
        have hne : (∑ r ∈ Finset.univ.erase k, Finsupp.single (idx r) (c r)) j ≠ 0 := by
          rw [← hrepr']; exact Finsupp.mem_support_iff.mp hj
        rw [Finsupp.finsetSum_apply] at hne
        obtain ⟨r, hr, hrne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        refine ⟨r, hr, ?_⟩
        by_contra hnej
        exact hrne (Finsupp.single_eq_of_ne (Ne.symm hnej))
      have hcard_lt : (b'.repr x).support.card < m := by
        let S' := (b'.repr x).support
        have hmap_le : S'.card ≤ (Finset.univ.erase k).card := by
          have hfinj_pre : ∀ s : ↥S', ∃ r : ↥(Finset.univ.erase k), idx r.1 = s.1 := fun s => by
            obtain ⟨r, hr, he⟩ := hsub_supp s.1 s.2
            exact ⟨⟨r, hr⟩, he⟩
          choose g hg using hfinj_pre
          have hginj : Function.Injective g := fun s₁ s₂ hs =>
            Subtype.ext ((hg s₁).symm.trans ((congrArg (fun r => idx r.1) hs).trans (hg s₂)))
          have hle := Fintype.card_le_of_injective g hginj
          rwa [Fintype.card_coe, Fintype.card_coe] at hle
        have herase : (Finset.univ.erase k).card = m - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
        change S'.card < m; omega
      exact hmin (b'.repr x).support.card hcard_lt ⟨J, b', rfl⟩
    let A : Matrix (Fin m) (Fin m) S := fun r k => b.repr (e (b (idx r))) (idx k)
    have hrow : ∀ k : Fin m, (1 - A k k) * c k = ∑ r ∈ Finset.univ.erase k, A r k * c r :=
      fun k => by
        have h1 : c k = ∑ r : Fin m, A r k * c r := by
          change b.repr x (idx k) = _
          conv_lhs => rw [← hex_x, hx_sum]
          simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
          exact Finset.sum_congr rfl fun r _ => mul_comm (c r) (A r k)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h1
        have h2 : c k - A k k * c k = ∑ r ∈ Finset.univ.erase k, A r k * c r :=
          sub_eq_of_eq_add' h1
        rwa [sub_mul, one_mul]
    let 𝔪 := IsLocalRing.maximalIdeal S
    have hdiag : ∀ k : Fin m, 1 - A k k ∈ 𝔪 := fun k => by
      by_contra hnot
      obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hnot
      refine hno_comb k (fun r => (↑u⁻¹ : S) * A r k) ?_
      have hmul := congrArg ((↑u⁻¹ : S) * ·) (hrow k)
      rw [← hu, ← mul_assoc, Units.inv_mul, one_mul, Finset.mul_sum] at hmul
      exact hmul.trans (Finset.sum_congr rfl fun r _ => (mul_assoc _ _ _).symm)
    have hoff : ∀ r k : Fin m, r ≠ k → A r k ∈ 𝔪 := fun r₀ k hrk => by
      by_contra hnot
      obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hnot
      have hmem : r₀ ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hrk, Finset.mem_univ r₀⟩
      have hsplit := hrow k
      rw [← Finset.add_sum_erase _ _ hmem] at hsplit
      have hsolve : A r₀ k * c r₀ =
          (1 - A k k) * c k - ∑ r ∈ (Finset.univ.erase k).erase r₀, A r k * c r :=
        eq_sub_of_add_eq hsplit.symm
      let d : Fin m → S := fun r =>
        if r = k then (↑u⁻¹ : S) * (1 - A k k) else -((↑u⁻¹ : S) * A r k)
      refine hno_comb r₀ d ?_
      have hmul := congrArg ((↑u⁻¹ : S) * ·) hsolve
      rw [← hu, ← mul_assoc, Units.inv_mul, one_mul, mul_sub, Finset.mul_sum] at hmul
      rw [hmul]
      have hkm : k ∈ Finset.univ.erase r₀ := Finset.mem_erase.mpr ⟨hrk.symm, Finset.mem_univ k⟩
      rw [← Finset.add_sum_erase _ _ hkm]
      have hdk : d k * c k = (↑u⁻¹ : S) * ((1 - A k k) * c k) := by
        simp only [d, ↓reduceIte, mul_assoc]
      have heq_set : (Finset.univ.erase r₀).erase k = (Finset.univ.erase k).erase r₀ := by
        ext r; simp only [Finset.mem_erase, Finset.mem_univ, and_true]; exact and_comm
      rw [hdk, heq_set, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun r hr => ?_)
      have hrk' : r ≠ k := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1
      simp only [d, if_neg hrk', neg_mul, mul_assoc]
    have hdet_unit : IsUnit A.det := by
      apply IsLocalRing.notMem_maximalIdeal.mp
      intro hmem
      let q := Ideal.Quotient.mk 𝔪
      have hmap1 : A.map q = 1 := Matrix.ext fun r k => by
        rw [Matrix.map_apply]
        by_cases hrk : r = k
        · subst hrk
          rw [Matrix.one_apply_eq]
          have h0 : q (1 - A r r) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr (hdiag r)
          rw [map_sub, map_one] at h0
          exact (sub_eq_zero.mp h0).symm
        · rw [Matrix.one_apply_ne hrk]
          exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hoff r k hrk)
      have hqdet : q A.det = 1 := by
        rw [RingHom.map_det q A]
        change (A.map q).det = 1
        rw [hmap1, Matrix.det_one]
      have hq0 : q A.det = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
      have _ : Nontrivial (S ⧸ 𝔪) :=
        Ideal.Quotient.nontrivial_iff.mpr (IsLocalRing.maximalIdeal.isMaximal S).ne_top
      exact one_ne_zero (hqdet.symm.trans hq0)
    obtain ⟨uA, huA⟩ := (Matrix.isUnit_iff_isUnit_det A).mpr hdet_unit
    let B : Matrix (Fin m) (Fin m) S := ↑uA⁻¹
    have hAB : A * B = 1 := by dsimp only [B]; rw [← huA, Units.mul_inv]
    have hBA : B * A = 1 := by dsimp only [B]; rw [← huA, Units.inv_mul]
    let w : Fin m → M := fun r => e (b (idx r)) - ∑ k : Fin m, A r k • b (idx k)
    have hw_supp : ∀ (r : Fin m) (j : J), j ∈ (b.repr (w r)).support → j ∉ T :=
      fun r j hj hjT => by
        obtain ⟨k₀, rfl⟩ := (hidx_mem j).mp hjT
        apply Finsupp.mem_support_iff.mp hj
        simp only [w, map_sub, map_sum, map_smul, Module.Basis.repr_self, Finsupp.sub_apply,
          Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
        have hsum_k : ∑ k : Fin m, A r k * Finsupp.single (idx k) (1 : S) (idx k₀) = A r k₀ := by
          rw [Finset.sum_eq_single k₀]
          · rw [Finsupp.single_eq_same, mul_one]
          · intro k _ hne
            rw [Finsupp.single_eq_of_ne (fun h => hne (hidx_inj h).symm), mul_zero]
          · intro h; exact False.elim (h (Finset.mem_univ k₀))
        rw [hsum_k]; exact sub_self (A r k₀)
    have hfg : ∀ j : J, ∃ (fa fb : M),
        (∀ r : Fin m, j = idx r →
          fa = e (b (idx r)) ∧ fb = ∑ k : Fin m, B r k • (b (idx k) - w k)) ∧
        (j ∉ T → fa = b j ∧ fb = b j) := fun j => by
      by_cases hj : j ∈ T
      · obtain ⟨r, rfl⟩ := (hidx_mem j).mp hj
        exact ⟨e (b (idx r)), ∑ k : Fin m, B r k • (b (idx k) - w k),
          fun r' he => by cases hidx_inj he; exact ⟨rfl, rfl⟩,
          fun hn => False.elim (hn hj)⟩
      · exact ⟨b j, b j, fun r he => False.elim (hj (he ▸ (σ r).2)), fun _ => ⟨rfl, rfl⟩⟩
    choose fa fb hfg_spec using hfg
    let α : M →ₗ[S] M := b.constr S fa
    let β : M →ₗ[S] M := b.constr S fb
    have hα_fix : ∀ z : M, (∀ j ∈ (b.repr z).support, j ∉ T) → α z = z ∧ β z = z :=
      fun z hz => by
        have h1 : z = (b.repr z).sum (fun j s => s • b j) := (b.linearCombination_repr z).symm
        constructor
        · conv_lhs => rw [h1]
          rw [Finsupp.sum, map_sum]
          refine (Finset.sum_congr rfl fun j hj => ?_).trans (h1.symm)
          rw [map_smul, Module.Basis.constr_basis, ((hfg_spec j).2 (hz j hj)).1]
        · conv_lhs => rw [h1]
          rw [Finsupp.sum, map_sum]
          refine (Finset.sum_congr rfl fun j hj => ?_).trans (h1.symm)
          rw [map_smul, Module.Basis.constr_basis, ((hfg_spec j).2 (hz j hj)).2]
    have hαβ : α.comp β = LinearMap.id := b.ext fun j => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, α, β, Module.Basis.constr_basis]
      by_cases hj : j ∈ T
      · obtain ⟨r, rfl⟩ := (hidx_mem j).mp hj
        rw [((hfg_spec (idx r)).1 r rfl).2, map_sum]
        have hstep : ∀ k : Fin m,
            α (B r k • (b (idx k) - w k)) = ∑ l : Fin m, (B r k * A k l) • b (idx l) := fun k => by
          rw [map_smul, map_sub, Module.Basis.constr_basis, ((hfg_spec (idx k)).1 k rfl).1,
            (hα_fix (w k) (hw_supp k)).1, sub_sub_cancel, Finset.smul_sum]
          exact Finset.sum_congr rfl fun l _ => (mul_smul (B r k) (A k l) _).symm
        rw [Finset.sum_congr rfl fun k _ => hstep k, Finset.sum_comm]
        simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, hBA]
        rw [Finset.sum_eq_single r]
        · rw [Matrix.one_apply_eq, one_smul]
        · intro l _ hne; rw [Matrix.one_apply_ne (Ne.symm hne), zero_smul]
        · intro h; exact False.elim (h (Finset.mem_univ r))
      · rw [((hfg_spec j).2 hj).2, Module.Basis.constr_basis, ((hfg_spec j).2 hj).1]
    have hβα : β.comp α = LinearMap.id := b.ext fun j => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, α, β, Module.Basis.constr_basis]
      by_cases hj : j ∈ T
      · obtain ⟨r, rfl⟩ := (hidx_mem j).mp hj
        rw [((hfg_spec (idx r)).1 r rfl).1]
        have hew : e (b (idx r)) = (∑ k : Fin m, A r k • b (idx k)) + w r :=
          (add_sub_cancel _ _).symm
        rw [hew, map_add, (hα_fix (w r) (hw_supp r)).2, map_sum]
        have hstep : ∀ k : Fin m,
            β (A r k • b (idx k)) =
              ∑ l : Fin m, (A r k * B k l) • (b (idx l) - w l) := fun k => by
          rw [map_smul, Module.Basis.constr_basis, ((hfg_spec (idx k)).1 k rfl).2,
            Finset.smul_sum]
          exact Finset.sum_congr rfl fun l _ => (mul_smul (A r k) (B k l) _).symm
        rw [Finset.sum_congr rfl fun k _ => hstep k, Finset.sum_comm]
        simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, hAB]
        rw [Finset.sum_eq_single r]
        · rw [Matrix.one_apply_eq, one_smul, sub_add_cancel]
        · intro l _ hne; rw [Matrix.one_apply_ne (Ne.symm hne), zero_smul]
        · intro h; exact False.elim (h (Finset.mem_univ r))
      · rw [((hfg_spec j).2 hj).1, Module.Basis.constr_basis, ((hfg_spec j).2 hj).2]
    let bnew : Module.Basis J S M := b.map (LinearEquiv.ofLinearMap α β hαβ hβα)
    have hbnew_T : ∀ r : Fin m, bnew (idx r) = e (b (idx r)) := fun r => by
      change α (b (idx r)) = _
      rw [Module.Basis.constr_basis, ((hfg_spec (idx r)).1 r rfl).1]
    let Jc : Type u := {j : J // j ∉ T}
    let L : Submodule S M := Submodule.span S (Set.range fun r : Fin m => bnew (idx r))
    let M' : Submodule S M := Submodule.span S (Set.range fun j : Jc => bnew j.1)
    have hx_L : x ∈ L := by
      rw [← hex_x, hx_sum, map_sum]
      refine Submodule.sum_mem L fun r _ => ?_
      rw [map_smul, ← hbnew_T r]
      exact Submodule.smul_mem L (c r) (Submodule.subset_span ⟨r, rfl⟩)
    have hL_le : L ≤ LinearMap.range e := Submodule.span_le.mpr (by
      rintro _ ⟨r, rfl⟩; exact ⟨b (idx r), (hbnew_T r).symm⟩)
    let pL : M →ₗ[S] M :=
      Finsupp.linearCombination S bnew ∘ₗ fFilter (· ∈ T) ∘ₗ bnew.repr.toLinearMap
    let pM : M →ₗ[S] M :=
      Finsupp.linearCombination S bnew ∘ₗ fFilter (· ∉ T) ∘ₗ bnew.repr.toLinearMap
    have hpL_mem : ∀ z : M, pL z ∈ L := fun z => by
      change (fFilter (· ∈ T) (bnew.repr z)).sum (fun j s => s • bnew j) ∈ L
      refine Submodule.sum_mem L fun j hj => ?_
      obtain ⟨r, rfl⟩ := (hidx_mem j).mp (fFilter_mem hj).2
      exact Submodule.smul_mem L _ (Submodule.subset_span ⟨r, rfl⟩)
    have hpM_mem : ∀ z : M, pM z ∈ M' := fun z => by
      change (fFilter (· ∉ T) (bnew.repr z)).sum (fun j s => s • bnew j) ∈ M'
      refine Submodule.sum_mem M' fun j hj =>
        Submodule.smul_mem M' _ (Submodule.subset_span ⟨⟨j, (fFilter_mem hj).2⟩, rfl⟩)
    have hp_sum : ∀ z : M, pL z + pM z = z := fun z => by
      change Finsupp.linearCombination S bnew (fFilter (· ∈ T) (bnew.repr z)) +
        Finsupp.linearCombination S bnew (fFilter (· ∉ T) (bnew.repr z)) = z
      rw [← map_add, fFilter_add_not]
      exact bnew.linearCombination_repr z
    have hpM_on_L : ∀ z ∈ L, pM z = 0 := fun z hz =>
      Submodule.span_induction
        (by rintro _ ⟨r, rfl⟩
            change Finsupp.linearCombination S bnew (fFilter (· ∉ T) (bnew.repr (bnew (idx r)))) = 0
            have hf0 : fFilter (· ∉ T) (bnew.repr (bnew (idx r))) = 0 := by
              ext j
              by_cases hj : j ∉ T
              · rw [fFilter_pos (· ∉ T) _ hj, Module.Basis.repr_self,
                  Finsupp.single_eq_of_ne (fun h : j = idx r => hj (h.symm ▸ (σ r).2))]; rfl
              · rw [fFilter_neg (· ∉ T) _ hj]; rfl
            rw [hf0, map_zero])
        (map_zero pM)
        (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
        (fun s _ _ h1 => by rw [map_smul, h1, smul_zero]) hz
    have hpM_on_M' : ∀ z ∈ M', pM z = z := fun z hz =>
      Submodule.span_induction
        (by rintro _ ⟨j, rfl⟩
            change Finsupp.linearCombination S bnew
              (fFilter (· ∉ T) (bnew.repr (bnew j.1))) = bnew j.1
            have hfeq : fFilter (· ∉ T) (bnew.repr (bnew j.1)) = bnew.repr (bnew j.1) := by
              ext j'
              by_cases hj' : j' ∉ T
              · rw [fFilter_pos (· ∉ T) _ hj']
              · rw [fFilter_neg (· ∉ T) _ hj', Module.Basis.repr_self,
                  Finsupp.single_eq_of_ne (fun h : j' = j.1 => hj' (h.symm ▸ j.2))]
            rw [hfeq]; exact bnew.linearCombination_repr (bnew j.1))
        (map_zero pM)
        (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2])
        (fun s _ _ h1 => by rw [map_smul, h1]) hz
    have hdisj : L ⊓ M' = ⊥ := (Submodule.eq_bot_iff _).mpr fun z ⟨hzL, hzM⟩ => by
      rw [← hpM_on_M' z hzM, hpM_on_L z hzL]
    have hsup : L ⊔ M' = ⊤ := eq_top_iff.mpr fun z _ => by
      rw [← hp_sum z]; exact Submodule.add_mem_sup (hpL_mem z) (hpM_mem z)
    have hL_free : Module.Free S ↥L :=
      @free_span_of_basis_comp S _ M J (Fin m) _ _ bnew idx hidx_inj
    have hM'_free : Module.Free S ↥M' :=
      @free_span_of_basis_comp S _ M J Jc _ _ bnew Subtype.val Subtype.val_injective
    let π' : M →ₗ[S] ↥M' := LinearMap.codRestrict M' pM hpM_mem
    let e' : ↥M' →ₗ[S] ↥M' := π'.comp (e.comp M'.subtype)
    have he'_in_range : ∀ y : ↥M', (e' y).1 ∈ LinearMap.range e := fun y => by
      have hdiff : pL (e y.1) ∈ LinearMap.range e := hL_le (hpL_mem (e y.1))
      have heq : (e' y).1 = e y.1 - pL (e y.1) := eq_sub_of_add_eq' (hp_sum (e y.1))
      rw [heq]
      exact sub_mem ⟨y.1, rfl⟩ hdiff
    have he'_idem : e'.comp e' = e' := LinearMap.ext fun y => Subtype.ext (by
      have hey : e (e' y).1 = (e' y).1 := by
        rcases he'_in_range y with ⟨u, hu⟩
        rw [← hu]; exact LinearMap.congr_fun hidem u
      change pM (e (e' y).1) = (e' y).1
      rw [hey]; exact hpM_on_M' (e' y).1 (e' y).2)
    have he'_range : (LinearMap.range e').map M'.subtype = LinearMap.range e ⊓ M' := by
      ext z
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_inf, Submodule.coe_subtype]
      constructor
      · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
        exact ⟨he'_in_range y, (e' y).2⟩
      · rintro ⟨⟨u, rfl⟩, hzM⟩
        refine ⟨⟨e u, hzM⟩, ⟨⟨e u, hzM⟩, Subtype.ext ?_⟩, rfl⟩
        change pM (e (e u)) = e u
        rw [show e (e u) = e u from LinearMap.congr_fun hidem u]
        exact hpM_on_M' (e u) hzM
    exact ⟨L, M', e', hx_L, hL_le, hL_free, hM'_free, hdisj, hsup, he'_idem, he'_range⟩

private structure KaplanskyStep {S : Type u} [CommRing S] {M : Type u}
    [AddCommGroup M] [Module S M] (e : M →ₗ[S] M) : Type u where
  rem : Submodule S M
  proj : ↥rem →ₗ[S] ↥rem
  acc : Submodule S M
  hfree_rem : Module.Free S ↥rem
  hfree_acc : Module.Free S ↥acc
  hidem : proj.comp proj = proj
  hdisj : acc ⊓ rem = ⊥
  hacc_le : acc ≤ LinearMap.range e
  hdecomp : LinearMap.range e = acc ⊔ (LinearMap.range proj).map rem.subtype

private noncomputable def kaplanskyNext {S : Type u} [CommRing S] [IsLocalRing S]
    {M : Type u} [AddCommGroup M] [Module S M] {e : M →ₗ[S] M}
    (st : KaplanskyStep e) (g : M) (hg : g ∈ LinearMap.range e) :
    {st' : KaplanskyStep e //
      g ∈ st'.acc ∧ st.acc ≤ st'.acc ∧ st'.rem ≤ st.rem ∧
      ∃ L : Submodule S M, Module.Free S ↥L ∧ L ≤ st.rem ∧
        st.acc ⊓ L = ⊥ ∧ st'.acc = st.acc ⊔ L} := by
  have hg' : g ∈ st.acc ⊔ (LinearMap.range st.proj).map st.rem.subtype := st.hdecomp ▸ hg
  have hex_split : ∃ (a : M) (y : ↥st.rem),
      a ∈ st.acc ∧ y ∈ LinearMap.range st.proj ∧ a + y.1 = g := by
    rcases Submodule.mem_sup.mp hg' with ⟨a, ha, b, ⟨y, hy, rfl⟩, hab⟩
    exact ⟨a, y, ha, hy, hab⟩
  let a : M := hex_split.choose
  let y : ↥st.rem := hex_split.choose_spec.choose
  have ha : a ∈ st.acc := hex_split.choose_spec.choose_spec.1
  have hy : y ∈ LinearMap.range st.proj := hex_split.choose_spec.choose_spec.2.1
  have hay : a + y.1 = g := hex_split.choose_spec.choose_spec.2.2
  have hex := kaplansky_extract_summand st.hfree_rem st.proj st.hidem hy
  let L₀ : Submodule S ↥st.rem := hex.choose
  let N₀ : Submodule S ↥st.rem := hex.choose_spec.choose
  let e₀ : ↥N₀ →ₗ[S] ↥N₀ := hex.choose_spec.choose_spec.choose
  obtain ⟨hyL, hLle, hLfree, hNfree, hLNdisj, _, he₀_idem, he₀_range⟩ :=
    hex.choose_spec.choose_spec.choose_spec
  let L : Submodule S M := L₀.map st.rem.subtype
  let rem' : Submodule S M := N₀.map st.rem.subtype
  let eL : ↥L₀ ≃ₗ[S] ↥L :=
    Submodule.equivMapOfInjective st.rem.subtype Subtype.val_injective L₀
  let eN : ↥N₀ ≃ₗ[S] ↥rem' :=
    Submodule.equivMapOfInjective st.rem.subtype Subtype.val_injective N₀
  let proj' : ↥rem' →ₗ[S] ↥rem' := eN.toLinearMap.comp (e₀.comp eN.symm.toLinearMap)
  have hproj'_idem : proj'.comp proj' = proj' := LinearMap.ext fun z => by
    dsimp only [proj', LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [eN.symm_apply_apply, show e₀ (e₀ (eN.symm z)) = e₀ (eN.symm z) from
      LinearMap.congr_fun he₀_idem (eN.symm z)]
  have hL_in_rem : L ≤ st.rem := by rintro _ ⟨u, _, rfl⟩; exact u.2
  have hrem'_le : rem' ≤ st.rem := by rintro _ ⟨u, _, rfl⟩; exact u.2
  have hL_in_e : L ≤ LinearMap.range e := by
    rintro _ ⟨u, hu, rfl⟩
    rw [st.hdecomp]
    exact Submodule.mem_sup_right ⟨u, hLle hu, rfl⟩
  have hacc_L_disj : st.acc ⊓ L = ⊥ := (Submodule.eq_bot_iff _).mpr fun z ⟨hza, hzL⟩ => by
    have : z ∈ st.acc ⊓ st.rem := ⟨hza, hL_in_rem hzL⟩
    rw [st.hdisj] at this
    exact (Submodule.mem_bot S).mp this
  let acc' : Submodule S M := st.acc ⊔ L
  have hacc'_free : Module.Free S ↥acc' := by
    let _ := st.hfree_acc
    let _ : Module.Free S ↥L := Module.Free.of_equiv eL
    let ψ : (↥st.acc × ↥L) →ₗ[S] ↥acc' :=
      { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
        map_add' := fun p q => Subtype.ext (add_add_add_comm p.1.1 q.1.1 p.2.1 q.2.1)
        map_smul' := fun s p => Subtype.ext (by
          change s • p.1.1 + s • p.2.1 = s • (p.1.1 + p.2.1); exact (smul_add s _ _).symm) }
    have hψ_inj : Function.Injective ψ := fun p q hpq => by
      have heq : p.1.1 - q.1.1 = q.2.1 - p.2.1 := by
        have h1 : p.1.1 + p.2.1 = q.1.1 + q.2.1 := congrArg Subtype.val hpq
        have h2 : p.1.1 + p.2.1 - q.1.1 = q.2.1 := sub_eq_of_eq_add (h1.trans (add_comm _ _))
        exact eq_sub_of_add_eq (by rw [sub_add_eq_add_sub]; exact h2)
      have hmem : p.1.1 - q.1.1 ∈ st.acc ⊓ L :=
        ⟨sub_mem p.1.2 q.1.2, heq ▸ sub_mem q.2.2 p.2.2⟩
      rw [hacc_L_disj] at hmem
      have h10 : p.1.1 - q.1.1 = 0 := (Submodule.mem_bot S).mp hmem
      have h20 : q.2.1 - p.2.1 = 0 := heq.symm.trans h10
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp h10)) (Subtype.ext (sub_eq_zero.mp h20).symm)
    have hψ_surj : Function.Surjective ψ := fun z => by
      rcases Submodule.mem_sup.mp z.2 with ⟨u, hu, v, hv, huv⟩
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), Subtype.ext huv⟩
    exact Module.Free.of_equiv (LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩)
  have hdisj' : acc' ⊓ rem' = ⊥ := (Submodule.eq_bot_iff _).mpr fun z ⟨hza, hzr⟩ => by
    rcases Submodule.mem_sup.mp hza with ⟨u, hu, v, ⟨v₀, hv₀, rfl⟩, rfl⟩
    rcases hzr with ⟨w₀, hw₀, hw⟩
    have hu_rem : u ∈ st.acc ⊓ st.rem := ⟨hu, by
      have : u = w₀.1 - v₀.1 := eq_sub_of_add_eq hw.symm
      rw [this]; exact sub_mem w₀.2 v₀.2⟩
    rw [st.hdisj] at hu_rem
    have hu0 : u = 0 := (Submodule.mem_bot S).mp hu_rem
    rw [hu0, zero_add] at hw ⊢
    have hvw : v₀ = w₀ := Subtype.ext hw.symm
    have hv_both : v₀ ∈ L₀ ⊓ N₀ := ⟨hv₀, hvw ▸ hw₀⟩
    rw [hLNdisj] at hv_both
    rw [(Submodule.mem_bot S).mp hv_both, map_zero]
  have hrange_proj' : (LinearMap.range proj').map rem'.subtype =
      (LinearMap.range e₀).map (st.rem.subtype.comp N₀.subtype) := by
    ext z
    simp only [Submodule.mem_map, LinearMap.mem_range, proj', LinearMap.comp_apply,
      LinearEquiv.coe_coe, Submodule.coe_subtype]
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨e₀ (eN.symm w), ⟨eN.symm w, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨eN (e₀ u), ⟨eN u, ?_⟩, rfl⟩
      rw [eN.symm_apply_apply]
  have hP_split : LinearMap.range st.proj = L₀ ⊔ (LinearMap.range e₀).map N₀.subtype := by
    rw [he₀_range]
    refine le_antisymm ?_ (sup_le hLle inf_le_left)
    intro u hu
    have htop : u ∈ L₀ ⊔ N₀ := by
      have hLNtop : L₀ ⊔ N₀ = ⊤ := hex.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
      rw [hLNtop]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨l, hl, n, hn, rfl⟩
    have hn_mem : n ∈ LinearMap.range st.proj := by
      have h := sub_mem hu (hLle hl)
      rwa [add_sub_cancel_left] at h
    exact Submodule.add_mem_sup hl ⟨hn_mem, hn⟩
  have hdecomp' : LinearMap.range e = acc' ⊔ (LinearMap.range proj').map rem'.subtype := by
    refine le_antisymm ?_ (sup_le (sup_le st.hacc_le hL_in_e) (by
      rw [hrange_proj']
      rintro _ ⟨u, hu, rfl⟩
      rw [st.hdecomp]
      refine Submodule.mem_sup_right ⟨u.1, ?_, rfl⟩
      have : u.1 ∈ (LinearMap.range e₀).map N₀.subtype := ⟨u, hu, rfl⟩
      rw [he₀_range] at this
      exact this.1))
    intro z hz
    rw [st.hdecomp] at hz
    rcases Submodule.mem_sup.mp hz with ⟨u, hu, v, ⟨w, hw, rfl⟩, rfl⟩
    rw [hP_split] at hw
    rcases Submodule.mem_sup.mp hw with ⟨l, hl, n, ⟨n₀, hn₀, rfl⟩, rfl⟩
    change u + (l.1 + n₀.1.1) ∈ _
    rw [← add_assoc]
    refine Submodule.add_mem_sup (Submodule.add_mem_sup hu ⟨l, hl, rfl⟩) ?_
    rw [hrange_proj']
    exact ⟨n₀, hn₀, rfl⟩
  have hg_mem : g ∈ acc' := by
    rw [← hay]
    exact Submodule.add_mem_sup ha ⟨y, hyL, rfl⟩
  let _ := hNfree
  let _ := hLfree
  exact ⟨{ rem := rem'
           proj := proj'
           acc := acc'
           hfree_rem := Module.Free.of_equiv eN
           hfree_acc := hacc'_free
           hidem := hproj'_idem
           hdisj := hdisj'
           hacc_le := sup_le st.hacc_le hL_in_e
           hdecomp := hdecomp' },
    hg_mem, le_sup_left, hrem'_le, L, Module.Free.of_equiv eL, hL_in_rem, hacc_L_disj, rfl⟩

private theorem kaplansky_free_of_countably_gen {S : Type u} [CommRing S] [IsLocalRing S]
    {M : Type u} [AddCommGroup M] [Module S M] (hF : Module.Free S M)
    (e : M →ₗ[S] M) (hidem : e.comp e = e) (g : ℕ → M)
    (hg_mem : ∀ n : ℕ, g n ∈ LinearMap.range e)
    (hg_span : LinearMap.range e ≤ Submodule.span S (Set.range g)) :
    Module.Free S ↥(LinearMap.range e) := by
  let _ := hF
  let eTop : ↥(⊤ : Submodule S M) ≃ₗ[S] M := Submodule.topEquiv
  let st0 : KaplanskyStep e :=
    { rem := ⊤
      proj := eTop.symm.toLinearMap.comp (e.comp eTop.toLinearMap)
      acc := ⊥
      hfree_rem := Module.Free.of_equiv eTop.symm
      hfree_acc := inferInstance
      hidem := LinearMap.ext fun y => Subtype.ext (LinearMap.congr_fun hidem y.1)
      hdisj := bot_inf_eq ⊤
      hacc_le := bot_le
      hdecomp := by
        rw [bot_sup_eq]
        ext z
        simp only [LinearMap.mem_range, Submodule.mem_map, eTop, LinearMap.comp_apply,
          LinearEquiv.coe_coe, Submodule.topEquiv_apply, Submodule.coe_subtype]
        exact ⟨fun ⟨u, hu⟩ => ⟨⟨e u, trivial⟩, ⟨⟨u, trivial⟩, rfl⟩, hu⟩,
          fun ⟨_, ⟨u, rfl⟩, hu⟩ => ⟨u.1, hu⟩⟩ }
  let seq : ℕ → KaplanskyStep e := fun n =>
    Nat.rec st0 (fun k st => (kaplanskyNext st (g k) (hg_mem k)).1) n
  have hstep : ∀ n : ℕ,
      g n ∈ (seq (n + 1)).acc ∧ (seq n).acc ≤ (seq (n + 1)).acc ∧
      ∃ L : Submodule S M, Module.Free S ↥L ∧ (seq n).acc ⊓ L = ⊥ ∧
        (seq (n + 1)).acc = (seq n).acc ⊔ L := fun n => by
    obtain ⟨hg', hle', _, L, hLf, _, hd, heq⟩ := (kaplanskyNext (seq n) (g n) (hg_mem n)).2
    exact ⟨hg', hle', L, hLf, hd, heq⟩
  let P := LinearMap.range e
  let F : ℕ → Submodule S ↥P := fun n => ((seq n).acc).comap P.subtype
  have hmono_le : ∀ {a b : ℕ}, a ≤ b → F a ≤ F b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih => exact ih.trans (fun x hx => (hstep k).2.1 hx)
  have hmono : ∀ {a b : ℕ}, a < b → F a ≤ F b := fun h => hmono_le (Nat.le_of_lt h)
  have htop : ⨆ n : ℕ, F n = ⊤ := eq_top_iff.mpr fun x _ => by
    have hspan_le : Submodule.span S (Set.range g) ≤ ⨆ n : ℕ, (seq n).acc :=
      Submodule.span_le.mpr (by
        rintro _ ⟨n, rfl⟩
        exact Submodule.mem_iSup_of_mem (n + 1) (hstep n).1)
    have hx_mem : x.1 ∈ ⨆ n : ℕ, (seq n).acc := hspan_le (hg_span x.2)
    by_cases hx0 : x.1 = 0
    · have : x = 0 := Subtype.ext hx0
      rw [this]; exact zero_mem _
    · have hdir : Directed (· ≤ ·) (fun n : ℕ => (seq n).acc) := fun a b =>
        ⟨max a b,
          fun z hz =>
            @hmono_le a (max a b) (le_max_left a b) ⟨z, (seq a).hacc_le hz⟩ hz,
          fun z hz =>
            @hmono_le b (max a b) (le_max_right a b) ⟨z, (seq b).hacc_le hz⟩ hz⟩
      obtain ⟨n, hxn⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp hx_mem
      exact Submodule.mem_iSup_of_mem n hxn
  let rU : ULift.{u} ℕ → ULift.{u} ℕ → Prop := fun a b => a.down < b.down
  let _ : IsTrans (ULift.{u} ℕ) rU := ⟨fun _ _ _ => Nat.lt_trans⟩
  let _ : Std.Trichotomous rU :=
    ⟨fun a b h1 h2 => ULift.ext _ _ (Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1))⟩
  let _ : IsWellFounded (ULift.{u} ℕ) rU := ⟨InvImage.wf ULift.down wellFounded_lt⟩
  have _ : IsWellOrder (ULift.{u} ℕ) rU := {}
  have htopU : (⨆ a : ULift.{u} ℕ, F a.down) = ⊤ :=
    eq_top_iff.mpr fun x _ => by
      have hx : x ∈ ⨆ n : ℕ, F n := htop.symm ▸ Submodule.mem_top
      exact (iSup_le (fun n : ℕ => le_iSup (fun a : ULift.{u} ℕ => F a.down) (ULift.up n))) hx
  refine free_of_wellOrder_filtration rU (fun a => F a.down) (fun h => hmono h) htopU fun a => ?_
  have hlt_eq : (⨆ j : {j : ULift.{u} ℕ // rU j a}, F j.1.down) =
      (⨆ j : {j : ℕ // j < a.down}, F j.1) := le_antisymm
    (iSup_le fun j => le_iSup (fun k : {k : ℕ // k < a.down} => F k.1) ⟨j.1.down, j.2⟩)
    (iSup_le fun k => le_iSup (fun j : {j : ULift.{u} ℕ // rU j a} => F j.1.down)
      ⟨ULift.up k.1, k.2⟩)
  rw [hlt_eq]
  rcases a with ⟨n⟩
  cases n with
  | zero =>
    have hF0 : ∀ y : ↥(F 0), y = 0 := fun y =>
      Subtype.ext (Subtype.ext ((Submodule.mem_bot S).mp y.2))
    have _ : Subsingleton (↥(F 0) ⧸ (⨆ j : {j : ℕ // j < 0}, F j.1).comap (F 0).subtype) :=
      ⟨fun a b => by
        obtain ⟨ya, rfl⟩ := Submodule.mkQ_surjective _ a
        obtain ⟨yb, rfl⟩ := Submodule.mkQ_surjective _ b
        rw [hF0 ya, hF0 yb]⟩
    exact Module.Free.of_subsingleton S _
  | succ n =>
    have hlt_eq : (⨆ j : {j : ℕ // j < n + 1}, F j.1) = F n :=
      le_antisymm (iSup_le fun j => hmono_le (Nat.lt_succ_iff.mp j.2))
        (le_iSup (fun j : {j : ℕ // j < n + 1} => F j.1) ⟨n, Nat.lt_succ_self n⟩)
    obtain ⟨L, hLfree, hdisjL, hacc_eq⟩ := (hstep n).2.2
    have hL_le_P : L ≤ P := le_trans le_sup_right (hacc_eq ▸ (seq (n + 1)).hacc_le)
    let K := (⨆ j : {j : ℕ // j < n + 1}, F j.1).comap (F (n + 1)).subtype
    have hL_in : ∀ l : ↥L, (⟨l.1, hL_le_P l.2⟩ : ↥P) ∈ F (n + 1) := fun l => by
      change l.1 ∈ (seq (n + 1)).acc; rw [hacc_eq]; exact Submodule.mem_sup_right l.2
    let θ : ↥L →ₗ[S] ↥(F (n + 1)) ⧸ K :=
      { toFun := fun l => K.mkQ ⟨⟨l.1, hL_le_P l.2⟩, hL_in l⟩
        map_add' := fun a b => by rw [← map_add]; rfl
        map_smul' := fun s a => by rw [← map_smul]; rfl }
    have hθ_inj : Function.Injective θ := fun a b hab => by
      have hsub : θ (a - b) = 0 := by rw [map_sub, hab, sub_self]
      have hmemK : (⟨⟨(a - b).1, hL_le_P (a - b).2⟩, hL_in (a - b)⟩ : ↥(F (n + 1))) ∈ K :=
        (Submodule.Quotient.mk_eq_zero K).mp hsub
      have hmemFn : (⟨(a - b).1, hL_le_P (a - b).2⟩ : ↥P) ∈ F n := by
        change _ ∈ ⨆ j : {j : ℕ // j < n + 1}, F j.1 at hmemK
        rwa [hlt_eq] at hmemK
      have hboth : (a - b).1 ∈ (seq n).acc ⊓ L := ⟨hmemFn, (a - b).2⟩
      rw [hdisjL] at hboth
      exact sub_eq_zero.mp (Subtype.ext ((Submodule.mem_bot S).mp hboth))
    have hθ_surj : Function.Surjective θ := fun q => by
      obtain ⟨⟨⟨z, hzP⟩, hz1⟩, rfl⟩ := Submodule.mkQ_surjective K q
      change z ∈ (seq (n + 1)).acc at hz1
      rw [hacc_eq] at hz1
      rcases Submodule.mem_sup.mp hz1 with ⟨u, hu, v, hv, rfl⟩
      refine ⟨⟨v, hv⟩, ?_⟩
      symm
      apply (Submodule.Quotient.eq K).mpr
      change (⟨u + v, hzP⟩ - ⟨v, hL_le_P hv⟩ : ↥P) ∈ ⨆ j : {j : ℕ // j < n + 1}, F j.1
      rw [hlt_eq]
      change (u + v) - v ∈ (seq n).acc
      rwa [add_sub_cancel_right]
    let _ := hLfree
    exact Module.Free.of_equiv (LinearEquiv.ofBijective θ ⟨hθ_inj, hθ_surj⟩)

/-- **Theorem 4.1 (Kaplansky's theorem for projective modules over commutative local rings).**
Every projective module `P : Type u` (of arbitrary, not necessarily finite or countable, rank)
over a commutative local ring `S : Type u` is free. -/
theorem kaplansky_free_of_projective_of_isLocalRing (S : Type u) [CommRing S] [IsLocalRing S]
    (P : Type u) [AddCommGroup P] [Module S P] [Module.Projective S P] :
    Module.Free S P := by
  let π : (P →₀ S) →ₗ[S] P := Finsupp.linearCombination S id
  have hπ : Function.Surjective π := fun x =>
    ⟨Finsupp.single x 1, by simp only [π, Finsupp.linearCombination_single, id_eq, one_smul]⟩
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ
  let e : (P →₀ S) →ₗ[S] (P →₀ S) := σ.comp π
  have hidem : e.comp e = e := LinearMap.ext fun v => by
    simp only [e, LinearMap.comp_apply, show π (σ (π v)) = π v from LinearMap.congr_fun hσ (π v)]
  let Q : Submodule S (P →₀ S) := LinearMap.range e
  have hPQ : Nonempty (P ≃ₗ[S] ↥Q) := by
    have hσ_inj : Function.Injective σ := fun a b hab => by
      have ha : π (σ a) = a := LinearMap.congr_fun hσ a
      have hb : π (σ b) = b := LinearMap.congr_fun hσ b
      rw [← ha, ← hb, hab]
    have hrange_eq : LinearMap.range σ = Q := le_antisymm
      (by rintro _ ⟨x, rfl⟩
          refine ⟨Finsupp.single x 1, ?_⟩
          simp only [e, π, LinearMap.comp_apply, Finsupp.linearCombination_single, id_eq, one_smul])
      (by rintro _ ⟨v, rfl⟩; exact ⟨π v, rfl⟩)
    exact ⟨(LinearEquiv.ofInjective σ hσ_inj).trans (LinearEquiv.ofEq _ _ hrange_eq)⟩
  let orbSet : P → ℕ → Set P := fun i n =>
    Nat.rec {i} (fun _ s => ⋃ k ∈ s, ((e (Finsupp.single k 1)).support : Set P)) n
  have horb_cnt : ∀ (i : P) (n : ℕ), (orbSet i n).Countable := fun i n => by
    induction n with
    | zero => exact Set.countable_singleton i
    | succ n ih => exact ih.biUnion fun k _ => (e (Finsupp.single k 1)).support.countable_toSet
  let cl : P → Set P := fun i => ⋃ n : ℕ, orbSet i n
  have hcl_self : ∀ i : P, i ∈ cl i := fun i => Set.mem_iUnion.mpr ⟨0, Set.mem_singleton i⟩
  have hcl_cnt : ∀ i : P, (cl i).Countable := fun i => Set.countable_iUnion (horb_cnt i)
  have hcl_closed : ∀ (i k : P), k ∈ cl i →
      ∀ j ∈ (e (Finsupp.single k 1)).support, j ∈ cl i := fun i k hk j hj => by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hk
    exact Set.mem_iUnion.mpr ⟨n + 1, Set.mem_biUnion hn hj⟩
  let r : P → P → Prop := WellOrderingRel
  let Sle : P → Set P := fun i =>
    (IsWellFounded.wf (r := r)).fix
      (fun x rec => (⋃ y : {y : P // r y x}, rec y.1 y.2) ∪ cl x) i
  have hSle_eq : ∀ i : P, Sle i = (⋃ y : {y : P // r y i}, Sle y.1) ∪ cl i := fun i =>
    (IsWellFounded.wf (r := r)).fix_eq _ i
  let Slt : P → Set P := fun i => ⋃ y : {y : P // r y i}, Sle y.1
  have hSle_mono : ∀ {a b : P}, r a b → Sle a ⊆ Sle b := fun {a b} hab x hx => by
    rw [hSle_eq b]; exact Or.inl (Set.mem_iUnion.mpr ⟨⟨a, hab⟩, hx⟩)
  have hSle_self : ∀ i : P, i ∈ Sle i := fun i => by
    rw [hSle_eq i]; exact Or.inr (hcl_self i)
  have hSle_closed : ∀ i : P, ∀ k ∈ Sle i,
      ∀ j ∈ (e (Finsupp.single k 1)).support, j ∈ Sle i := fun i =>
    WellFounded.induction
      (C := fun z => ∀ k ∈ Sle z, ∀ j ∈ (e (Finsupp.single k 1)).support, j ∈ Sle z)
      (IsWellFounded.wf (r := r)) i fun x ih k hk j hj => by
      rw [hSle_eq x] at hk ⊢
      rcases hk with hlt | hcl
      · obtain ⟨⟨y, hy⟩, hky⟩ := Set.mem_iUnion.mp hlt
        exact Or.inl (Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ih y hy k hky j hj⟩)
      · exact Or.inr (hcl_closed x k hcl j hj)
  have hSlt_closed : ∀ i : P, ∀ k ∈ Slt i,
      ∀ j ∈ (e (Finsupp.single k 1)).support, j ∈ Slt i := fun i k hk j hj => by
    obtain ⟨⟨y, hy⟩, hky⟩ := Set.mem_iUnion.mp hk
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hSle_closed y k hky j hj⟩
  let coord : Set P → Submodule S (P →₀ S) := fun U =>
    { carrier := {v : P →₀ S | ∀ k ∈ v.support, k ∈ U}
      zero_mem' := fun _ hk => False.elim ((Finsupp.mem_support_iff.mp hk) rfl)
      add_mem' := fun {a b} ha hb k hk => by
        by_cases hka : k ∈ a.support
        · exact ha k hka
        · refine hb k (Finsupp.mem_support_iff.mpr fun h0 =>
            (Finsupp.mem_support_iff.mp hk) ?_)
          rw [Finsupp.add_apply, Finsupp.notMem_support_iff.mp hka, h0, add_zero]
      smul_mem' := fun s {a} ha k hk => ha k (Finsupp.support_smul hk) }
  have he_inv : ∀ (U : Set P),
      (∀ k ∈ U, ∀ j ∈ (e (Finsupp.single k 1)).support, j ∈ U) →
      ∀ v ∈ coord U, e v ∈ coord U := fun U hU v hv => by
    have hv_eq : v = v.sum (fun k s => s • Finsupp.single k 1) := by
      conv_lhs => rw [← Finsupp.sum_single v]
      exact Finsupp.sum_congr fun k _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have hmem : e (v.sum fun k s => s • Finsupp.single k 1) ∈ coord U := by
      rw [Finsupp.sum, map_sum]
      refine Submodule.sum_mem (coord U) fun k hk => ?_
      rw [map_smul]
      exact Submodule.smul_mem (coord U) (v k) fun j hj => hU k (hv k hk) j hj
    rwa [← hv_eq] at hmem
  let F : P → Submodule S ↥Q := fun i => (coord (Sle i)).comap Q.subtype
  let _ : AddCommGroup ↥Q := inferInstance
  have hF_mono : ∀ {a b : P}, r a b → F a ≤ F b := fun hab _ hv k hk => hSle_mono hab (hv k hk)
  have hF_top : ⨆ i : P, F i = ⊤ := eq_top_iff.mpr fun v _ => by
    by_cases hv0 : v.1 = 0
    · exact (show v = 0 from Subtype.ext hv0) ▸ zero_mem _
    · obtain ⟨km, _, hmax⟩ := exists_max_of_finset r v.1.support
        (Finsupp.support_nonempty_iff.mpr hv0) id
      refine Submodule.mem_iSup_of_mem km fun k hk => ?_
      rcases hmax k hk with hlt | heq
      · exact hSle_mono hlt (hSle_self k)
      · change k = km at heq; exact heq ▸ hSle_self k
  have hF_lt : ∀ i : P, (⨆ y : {y : P // r y i}, F y.1) = (coord (Slt i)).comap Q.subtype :=
    fun i => le_antisymm
      (iSup_le fun y v hv k hk => Set.mem_iUnion.mpr ⟨y, hv k hk⟩)
      (fun v hv => by
        by_cases hv0 : v.1 = 0
        · have : v = 0 := Subtype.ext hv0
          rw [this]; exact zero_mem _
        · have hsub : ∀ k : {k : P // k ∈ v.1.support}, ∃ y : P, r y i ∧ k.1 ∈ Sle y := fun k => by
            obtain ⟨⟨y, hy⟩, hky⟩ := Set.mem_iUnion.mp (hv k.1 k.2)
            exact ⟨y, hy, hky⟩
          choose yfn hylt hymem using hsub
          obtain ⟨km, _, hmax⟩ := exists_max_of_finset r v.1.support.attach
            (Finset.attach_nonempty_iff.mpr (Finsupp.support_nonempty_iff.mpr hv0)) yfn
          refine Submodule.mem_iSup_of_mem (⟨yfn km, hylt km⟩ : {y : P // r y i}) fun k hk => ?_
          rcases hmax ⟨k, hk⟩ (Finset.mem_attach _ _) with hlt | heq
          · exact hSle_mono hlt (hymem ⟨k, hk⟩)
          · have hmk := hymem ⟨k, hk⟩; rwa [heq] at hmk)
  have hQ_free : Module.Free S ↥Q :=
    free_of_wellOrder_filtration r F hF_mono hF_top fun i => by
      let Di : Type u := {k : P // k ∈ Sle i ∧ k ∉ Slt i}
      have hDi_cnt : ({k : P | k ∈ Sle i ∧ k ∉ Slt i} : Set P).Countable :=
        (hcl_cnt i).mono fun k ⟨h1, h2⟩ => by
          rw [hSle_eq i] at h1
          exact h1.resolve_left h2
      let Mi : Type u := Di →₀ S
      let liftD : Mi →ₗ[S] (P →₀ S) :=
        Finsupp.lmapDomain S S (Subtype.val : Di → P)
      let resD : (P →₀ S) →ₗ[S] Mi :=
        Finsupp.lcomapDomain (Subtype.val : Di → P) Subtype.val_injective
      have hres_app : ∀ (v : P →₀ S) (d : Di), resD v d = v d.1 := fun v d =>
        Finsupp.comapDomain_apply (Subtype.val : Di → P) v
          (Set.injOn_of_injective Subtype.val_injective) d
      have hres_lift : ∀ w : Mi, resD (liftD w) = w := fun w => by
        ext d
        rw [hres_app]
        exact Finsupp.mapDomain_apply Subtype.val_injective w d
      have hlift_mem : ∀ w : Mi, liftD w ∈ coord (Sle i) :=
        fun w k hk => by
          by_contra hn
          refine Finsupp.mem_support_iff.mp hk
            (Finsupp.mapDomain_of_notMem_range _ _ ?_)
          rintro ⟨d, rfl⟩
          exact hn d.2.1
      have hdiff_lt : ∀ v ∈ coord (Sle i), v - liftD (resD v) ∈ coord (Slt i) := fun v hv k hk => by
        by_contra hnot
        have hSle_k : k ∈ Sle i := by
          by_cases hkv : k ∈ v.support
          · exact hv k hkv
          · have hkl : k ∈ (liftD (resD v)).support := Finsupp.mem_support_iff.mpr fun h0 =>
              (Finsupp.mem_support_iff.mp hk) (by
                rw [Finsupp.sub_apply, Finsupp.notMem_support_iff.mp hkv, h0, sub_zero])
            exact hlift_mem (resD v) k hkl
        let d : Di := ⟨k, hSle_k, hnot⟩
        have h0 : (v - liftD (resD v)) d.1 = 0 := by
          rw [Finsupp.sub_apply]
          change v d.1 - Finsupp.mapDomain Subtype.val (resD v) d.1 = 0
          rw [Finsupp.mapDomain_apply Subtype.val_injective (resD v) d, hres_app]
          exact sub_self (v d.1)
        exact (Finsupp.mem_support_iff.mp hk) h0
      have hres_zero_of_lt : ∀ v ∈ coord (Slt i), resD v = 0 := fun v hv => by
        ext d
        rw [hres_app]
        by_contra hne
        exact d.2.2 (hv d.1 (Finsupp.mem_support_iff.mpr hne))
      have hres_e_comm : ∀ v ∈ coord (Sle i), resD (e (liftD (resD v))) = resD (e v) :=
        fun v hv => by
          have hsub : e v - e (liftD (resD v)) = e (v - liftD (resD v)) := (map_sub e _ _).symm
          have h0 : resD (e v - e (liftD (resD v))) = 0 := by
            rw [hsub]
            exact hres_zero_of_lt _ (he_inv (Slt i) (hSlt_closed i) _ (hdiff_lt v hv))
          rw [map_sub] at h0
          exact (sub_eq_zero.mp h0).symm
      let ei : Mi →ₗ[S] Mi := resD.comp (e.comp liftD)
      have hei_idem : ei.comp ei = ei := LinearMap.ext fun w => by
        change resD (e (liftD (resD (e (liftD w))))) = resD (e (liftD w))
        rw [hres_e_comm (e (liftD w)) (he_inv (Sle i) (hSle_closed i) _ (hlift_mem w)),
          show e (e (liftD w)) = e (liftD w) from LinearMap.congr_fun hidem (liftD w)]
      have hrange_ei_free : Module.Free S ↥(LinearMap.range ei) := by
        by_cases hneD : Nonempty Di
        · have _ : Nonempty Di := hneD
          have _ : Countable Di := hDi_cnt.to_subtype
          obtain ⟨δ, hδ⟩ := exists_surjective_nat Di
          let g : ℕ → Mi := fun n => ei (Finsupp.single (δ n) 1)
          have hg_mem : ∀ n : ℕ, g n ∈ LinearMap.range ei := fun n => ⟨_, rfl⟩
          have hg_span : LinearMap.range ei ≤ Submodule.span S (Set.range g) := by
            rintro _ ⟨w, rfl⟩
            have hw_eq : w = w.sum (fun d s => s • Finsupp.single d 1) := by
              conv_lhs => rw [← Finsupp.sum_single w]
              exact Finsupp.sum_congr fun d _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
            rw [hw_eq, Finsupp.sum, map_sum]
            refine Submodule.sum_mem _ fun d _ => ?_
            rw [map_smul]
            obtain ⟨n, hd_eq⟩ := hδ d
            refine Submodule.smul_mem _ (w d) (Submodule.subset_span ⟨n, ?_⟩)
            simp only [g, hd_eq]
          exact kaplansky_free_of_countably_gen inferInstance ei hei_idem g hg_mem hg_span
        · have _ : IsEmpty Di := not_nonempty_iff.mp hneD
          exact Module.Free.of_subsingleton S ↥(LinearMap.range ei)
      let KFi := (⨆ y : {y : P // r y i}, F y.1).comap (F i).subtype
      let α : ↥(F i) →ₗ[S] ↥(LinearMap.range ei) :=
        { toFun := fun v => ⟨resD v.1.1, ⟨resD v.1.1, by
            change resD (e (liftD (resD v.1.1))) = resD v.1.1
            rw [hres_e_comm v.1.1 v.2]
            rcases v.1.2 with ⟨u, hu⟩
            have hev : e v.1.1 = v.1.1 := by rw [← hu]; exact LinearMap.congr_fun hidem u
            rw [hev]⟩⟩
          map_add' := fun a b => Subtype.ext (map_add resD a.1.1 b.1.1)
          map_smul' := fun s a => Subtype.ext (map_smul resD s a.1.1) }
      have hker_α : LinearMap.ker α = KFi := by
        ext v
        simp only [KFi, hF_lt i, LinearMap.mem_ker, Submodule.mem_comap, Subtype.ext_iff]
        constructor
        · intro h0
          change resD v.1.1 = 0 at h0
          have := hdiff_lt v.1.1 v.2
          rwa [h0, map_zero, sub_zero] at this
        · intro hlt
          exact hres_zero_of_lt v.1.1 hlt
      have hα_surj : Function.Surjective α := fun ⟨_, ⟨w, rfl⟩⟩ => by
        let v : P →₀ S := e (liftD w); have hvQ : v ∈ Q := ⟨liftD w, rfl⟩
        have hvF : v ∈ coord (Sle i) := he_inv (Sle i) (hSle_closed i) _ (hlift_mem w)
        exact ⟨⟨⟨v, hvQ⟩, hvF⟩, Subtype.ext rfl⟩
      let _ : AddCommGroup ↥(LinearMap.range ei) := inferInstance
      let θ : (↥(F i) ⧸ KFi) ≃ₗ[S] ↥(LinearMap.range ei) :=
        LinearEquiv.ofBijective (Submodule.liftQ KFi α hker_α.symm.le)
          ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot KFi α hker_α.symm.le hker_α.le),
           by rwa [← LinearMap.range_eq_top, Submodule.range_liftQ, LinearMap.range_eq_top]⟩
      let _ := hrange_ei_free
      exact Module.Free.of_equiv θ.symm
  obtain ⟨ePQ⟩ := hPQ
  let _ := hQ_free
  exact Module.Free.of_equiv ePQ.symm

end KaplanskyTheorem

section AuslanderBuchsbaumSerre

private theorem regularLocal_quotient_regular_param {S : Type u} [CommRing S]
    [IsRegularLocalRing S] {h : ℕ}
    (hspan : (IsLocalRing.maximalIdeal S).spanFinrank = h + 1) :
    ∃ x : S, x ∈ IsLocalRing.maximalIdeal S ∧
      x ∉ (IsLocalRing.maximalIdeal S) ^ 2 ∧
      (∀ p ∈ minimalPrimes S, x ∉ p) ∧
      ∃ (_ : IsRegularLocalRing (S ⧸ Ideal.span {x})),
        (IsLocalRing.maximalIdeal (S ⧸ Ideal.span {x})).spanFinrank = h := by
  let 𝔪 := IsLocalRing.maximalIdeal S
  have h𝔪_max : 𝔪.IsMaximal := IsLocalRing.maximalIdeal.isMaximal S
  have hreg_dim : (h + 1 : WithBot ℕ∞) = ringKrullDim S := by
    have hr := (isRegularLocalRing_iff S).mp inferInstance
    rw [hspan] at hr
    exact_mod_cast hr
  have hnot_sq : ¬ (𝔪 ≤ 𝔪 ^ 2) := fun hle => by
    have hfg : 𝔪.FG := IsNoetherian.noetherian 𝔪
    have hsmul : 𝔪 ≤ 𝔪 • 𝔪 := by rwa [smul_eq_mul, ← pow_two]
    have hbot : 𝔪 = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot 𝔪 𝔪 hfg hsmul
      (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    have h0 : 𝔪.spanFinrank = 0 := by rw [hbot, Submodule.spanFinrank_bot]
    exact Nat.succ_ne_zero h (hspan.symm.trans h0)
  have hnot_min : ∀ p ∈ minimalPrimes S, ¬ (𝔪 ≤ p) := fun p hp hle => by
    have hp_prime : p.IsPrime := hp.1.1
    have heq : 𝔪 = p := h𝔪_max.eq_of_le hp_prime.ne_top hle
    have hp_ht : p.height = 0 := Ideal.height_eq_zero_iff.mpr hp
    have hht𝔪 : (𝔪.height : WithBot ℕ∞) = ringKrullDim S :=
      IsLocalRing.maximalIdeal_height_eq_ringKrullDim
    rw [← hreg_dim, heq, hp_ht] at hht𝔪
    have h01 : ((0 : ℕ∞) : WithBot ℕ∞) = (((h : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) := hht𝔪
    exact absurd (WithBot.coe_injective h01).symm
      (ne_of_gt (lt_of_lt_of_le zero_lt_one le_add_self))
  let bad : Set (Ideal S) := insert (𝔪 ^ 2) (minimalPrimes S)
  have hbad_fin : bad.Finite := (minimalPrimes.finite_of_isNoetherianRing S).insert (𝔪 ^ 2)
  have hnot_sub : ¬ ((𝔪 : Set S) ⊆ ⋃ I ∈ bad, (I : Set S)) := fun hsub => by
    obtain ⟨I, hIbad, hle⟩ :=
      (Ideal.subset_union_prime_finite hbad_fin (f := id) (𝔪 ^ 2) (𝔪 ^ 2)
        (fun J hJ hne _ => ((Set.mem_insert_iff.mp hJ).resolve_left hne).1.1)).mp hsub
    rcases Set.mem_insert_iff.mp hIbad with rfl | hmin
    · exact hnot_sq hle
    · exact hnot_min I hmin hle
  have hex_x : ∃ x ∈ 𝔪, x ∉ 𝔪 ^ 2 ∧ ∀ p ∈ minimalPrimes S, x ∉ p := by
    by_contra hall
    refine hnot_sub fun x hx => ?_
    by_cases hx2 : x ∈ 𝔪 ^ 2
    · exact Set.mem_biUnion (Set.mem_insert _ _) hx2
    · have hexp : ∃ p ∈ minimalPrimes S, x ∈ p := by
        by_contra hnp
        exact hall ⟨x, hx, hx2, fun p hp hxp => hnp ⟨p, hp, hxp⟩⟩
      rcases hexp with ⟨p, hp, hxp⟩
      exact Set.mem_biUnion (Set.mem_insert_of_mem _ hp) hxp
  obtain ⟨x, hx𝔪, hx_nsq, hx_nmin⟩ := hex_x
  let J : Ideal S := Ideal.span {x}
  let q := Ideal.Quotient.mk J
  have hJ_le : J ≤ 𝔪 := (Submodule.span_singleton_le_iff_mem _ _).mpr hx𝔪
  have hJ_ne : J ≠ ⊤ := fun ht => h𝔪_max.ne_top (top_le_iff.mp (ht ▸ hJ_le))
  have _ : Nontrivial (S ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ_ne
  let _ : IsLocalRing (S ⧸ J) := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have hmax_map : IsLocalRing.maximalIdeal (S ⧸ J) = 𝔪.map q := by
    have hmap_max : (𝔪.map q).IsMaximal := Ideal.isMaximal_iff.mpr
      ⟨fun h1 => by
        obtain ⟨a, ha, ha1⟩ := (Ideal.mem_map_iff_of_surjective q
          Ideal.Quotient.mk_surjective).mp h1
        have hdiff : a - 1 ∈ 𝔪 := hJ_le (Ideal.Quotient.eq.mp ha1)
        exact (Ideal.isMaximal_iff.mp h𝔪_max).1 (sub_sub_cancel a 1 ▸ sub_mem ha hdiff),
       fun I y hlt hyn hyI => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        have han : a ∉ 𝔪 := fun ha => hyn (Ideal.mem_map_of_mem q ha)
        have h1 : (1 : S) ∈ I.comap q :=
          (Ideal.isMaximal_iff.mp h𝔪_max).2 (I.comap q) a
            (fun z hz => hlt (Ideal.mem_map_of_mem q hz)) han hyI
        exact (map_one q) ▸ h1⟩
    exact ((IsLocalRing.eq_maximalIdeal hmap_max).symm)
  have hspan_bar : (IsLocalRing.maximalIdeal (S ⧸ J)).spanFinrank ≤ h := by
    let k := IsLocalRing.ResidueField S
    let V := IsLocalRing.CotangentSpace S
    have hfinV : Module.finrank k V = h + 1 := by
      rw [← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, hspan]
    let v₀ : V := 𝔪.toCotangent ⟨x, hx𝔪⟩
    have hv₀_ne : v₀ ≠ 0 := fun h0 => hx_nsq ((Ideal.toCotangent_eq_zero _ _).mp h0)
    let L₀ : Submodule k V := Submodule.span k {v₀}
    have hfinL₀ : Module.finrank k ↥L₀ = 1 := finrank_span_singleton hv₀_ne
    have hfinQ : Module.finrank k (V ⧸ L₀) = h := by
      have hadd := Submodule.finrank_quotient_add_finrank L₀
      omega
    let bQ : Module.Basis (Fin h) k (V ⧸ L₀) := Module.finBasisOfFinrankEq k (V ⧸ L₀) hfinQ
    have hlift : ∀ i : Fin h, ∃ y : ↥𝔪, L₀.mkQ (𝔪.toCotangent y) = bQ i := fun i => by
      obtain ⟨v, hv⟩ := Submodule.mkQ_surjective L₀ (bQ i)
      obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective 𝔪 v
      exact ⟨y, hv⟩
    choose y hy using hlift
    let s : Set ↥𝔪 := insert ⟨x, hx𝔪⟩ (Set.range y)
    have hspan_V : Submodule.span k (𝔪.toCotangent '' s) = ⊤ := eq_top_iff.mpr fun v _ => by
      let c := bQ.repr (L₀.mkQ v)
      let w : V := ∑ i : Fin h, c i • 𝔪.toCotangent (y i)
      have hw_mem : w ∈ Submodule.span k (𝔪.toCotangent '' s) :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (c i)
          (Submodule.subset_span ⟨y i, Set.mem_insert_of_mem _ ⟨i, rfl⟩, rfl⟩)
      have hdiff : v - w ∈ L₀ := by
        rw [← Submodule.Quotient.mk_eq_zero L₀]
        change L₀.mkQ (v - w) = 0
        rw [map_sub, map_sum]
        have hsum_eq : ∑ i : Fin h, L₀.mkQ (c i • 𝔪.toCotangent (y i)) = L₀.mkQ v := by
          simp_rw [map_smul, hy]
          exact bQ.sum_repr (L₀.mkQ v)
        rw [hsum_eq, sub_self]
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hdiff
      have hv₀_mem : a • v₀ ∈ Submodule.span k (𝔪.toCotangent '' s) :=
        Submodule.smul_mem _ a (Submodule.subset_span ⟨⟨x, hx𝔪⟩, Set.mem_insert _ _, rfl⟩)
      rw [← sub_add_cancel v w, ← ha]
      exact add_mem hv₀_mem hw_mem
    have hspan_𝔪_sub : Submodule.span S s = ⊤ :=
      (IsLocalRing.CotangentSpace.span_image_eq_top_iff).mp hspan_V
    have hspan_𝔪 : Ideal.span (insert x (Set.range fun i : Fin h => (y i).1)) = 𝔪 := by
      have hmap := congrArg (Submodule.map 𝔪.subtype) hspan_𝔪_sub
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hmap
      have himg : (Subtype.val : ↥𝔪 → S) '' s =
          insert x (Set.range fun i : Fin h => (y i).1) := Set.ext fun z => by
        simp only [s, Set.mem_image, Set.mem_insert_iff, Set.mem_range]
        constructor
        · rintro ⟨u, rfl | ⟨i, rfl⟩, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨i, rfl⟩
        · rintro (rfl | ⟨i, rfl⟩)
          · exact ⟨⟨z, hx𝔪⟩, Or.inl rfl, rfl⟩
          · exact ⟨y i, Or.inr ⟨i, rfl⟩, rfl⟩
      change Submodule.span S ((Subtype.val : ↥𝔪 → S) '' s) = 𝔪 at hmap
      rwa [himg] at hmap
    have hspan_map : IsLocalRing.maximalIdeal (S ⧸ J) =
        Ideal.span (Set.range fun i : Fin h => q (y i).1) := by
      rw [hmax_map, congrArg (Ideal.map q) hspan_𝔪.symm, Ideal.map_span]
      have himg : q '' insert x (Set.range fun i : Fin h => (y i).1) =
          insert (0 : S ⧸ J) (Set.range fun i : Fin h => q (y i).1) := by
        rw [Set.image_insert_eq,
          show q x = 0 from (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl)]
        ext z
        simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_range]
        exact or_congr_right ⟨by rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩,
          by rintro ⟨i, rfl⟩; exact ⟨(y i).1, ⟨i, rfl⟩, rfl⟩⟩
      rw [himg]; exact Submodule.span_insert_zero
    rw [hspan_map]
    have hfin_rng : (Set.range fun i : Fin h => q (y i).1).Finite := Set.finite_range _
    refine (Submodule.spanFinrank_span_le_ncard_of_finite hfin_rng).trans ?_
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by rw [Set.ncard_univ, Nat.card_fin])
  have hdim_ge : (h : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ J) := by
    have h1 : (𝔪.height : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ J) + 1 :=
      Ideal.height_le_ringKrullDim_quotient_add_one hx𝔪
    rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hreg_dim] at h1
    rcases hk : ringKrullDim (S ⧸ J) with _ | d
    · rw [hk] at h1
      exact False.elim (not_le_of_gt (WithBot.bot_lt_coe _) h1)
    · rw [hk] at h1
      change (((h : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((d + 1 : ℕ∞) : WithBot ℕ∞) at h1
      have hd : (h : ℕ∞) ≤ d := by
        have hle : (h : ℕ∞) + 1 ≤ d + 1 := WithBot.coe_le_coe.mp h1
        exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp hle
      exact WithBot.coe_le_coe.mpr hd
  have hreg_bar : IsRegularLocalRing (S ⧸ J) :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le (S ⧸ J)
      (le_trans (by exact_mod_cast hspan_bar) hdim_ge)
  have hspan_eq : (IsLocalRing.maximalIdeal (S ⧸ J)).spanFinrank = h := by
    refine le_antisymm hspan_bar ?_
    have hr := (isRegularLocalRing_iff (S ⧸ J)).mp hreg_bar
    rw [← hr] at hdim_ge
    exact_mod_cast hdim_ge
  exact ⟨x, hx𝔪, hx_nsq, hx_nmin, hreg_bar, hspan_eq⟩

private def smulTop {S : Type u} [CommRing S] (x : S) (M : Type u) [AddCommGroup M]
    [Module S M] : Submodule S M :=
  (⊤ : Submodule S M).map (DistribSMul.toLinearMap S M x)

private instance instQuotSMulModule {S : Type u} [CommRing S] (x : S) (M : Type u)
    [AddCommGroup M] [Module S M] : Module (S ⧸ Ideal.span {x}) (M ⧸ smulTop x M) where
  smul r c :=
    Quotient.liftOn' r (fun s => s • c) fun a b hab => by
      have hmem : a - b ∈ Ideal.span {x} := (Submodule.quotientRel_def _).mp hab
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hmem
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ c
      apply (Submodule.Quotient.eq _).mpr
      change a • m - b • m ∈ smulTop x M
      rw [← sub_smul, ← ht, mul_comm, mul_smul]
      exact ⟨t • m, trivial, rfl⟩
  one_smul c := one_smul S c
  mul_smul r₁ r₂ c := Quotient.inductionOn₂' r₁ r₂ fun a b => mul_smul a b c
  smul_zero r := Quotient.inductionOn' r fun a => smul_zero a
  smul_add r c₁ c₂ := Quotient.inductionOn' r fun a => smul_add a c₁ c₂
  add_smul r₁ r₂ c := Quotient.inductionOn₂' r₁ r₂ fun a b => add_smul a b c
  zero_smul c := zero_smul S c

private theorem projDim_lift_mod_reg {S : Type u} [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] {x : S} (hx𝔪 : x ∈ IsLocalRing.maximalIdeal S)
    (hx_reg : ∀ s : S, x * s = 0 → s = 0) :
    ∀ {k : ℕ} {K : Type u} [AddCommGroup K] [Module S K] [Module.Finite S K],
      (∀ m : K, x • m = 0 → m = 0) →
      HasProjDimLE (S ⧸ Ideal.span {x}) (K ⧸ smulTop x K) k →
      HasProjDimLE S K k := by
  let J : Ideal S := Ideal.span {x}
  let Sbar : Type u := S ⧸ J
  let q : S →+* Sbar := Ideal.Quotient.mk J
  have hJ_ne : J ≠ ⊤ := fun ht =>
    (IsLocalRing.maximalIdeal.isMaximal S).ne_top
      (top_le_iff.mp (ht ▸ (Submodule.span_singleton_le_iff_mem _ _).mpr hx𝔪))
  have _ : Nontrivial Sbar := Ideal.Quotient.nontrivial_iff.mpr hJ_ne
  have _ : IsLocalRing Sbar := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  intro k
  induction k with
  | zero =>
    intro K _ _ _ hreg hpd
    let xK : Submodule S K := smulTop x K
    let Kbar : Type u := K ⧸ xK
    let _ : Module Sbar Kbar := instQuotSMulModule x K
    have _ : IsScalarTower S Sbar Kbar := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    cases hpd with | zero _ hPbar =>
    have hFbar : Module.Free Sbar Kbar := by
      let _ := hPbar
      exact kaplansky_free_of_projective_of_isLocalRing Sbar Kbar
    let _ := hFbar
    let I : Type u := Module.Free.ChooseBasisIndex Sbar Kbar
    let bbar : Module.Basis I Sbar Kbar := Module.Free.chooseBasis Sbar Kbar
    choose v hv using fun i : I => Submodule.mkQ_surjective xK (bbar i)
    let φ : (I →₀ S) →ₗ[S] K := Finsupp.linearCombination S v
    have hφ_surj : Function.Surjective φ := by
      have hle : (⊤ : Submodule S K) ≤
          LinearMap.range φ ⊔ (IsLocalRing.maximalIdeal S) • (⊤ : Submodule S K) := fun m _ => by
        let c : I →₀ Sbar := bbar.repr (xK.mkQ m)
        have hcl : ∀ i : I, ∃ s : S, q s = c i ∧ (c i = 0 → s = 0) := fun i => by
          by_cases h0 : c i = 0
          · exact ⟨0, by rw [h0, map_zero], fun _ => rfl⟩
          · obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (c i)
            exact ⟨s, hs, fun hc => False.elim (h0 hc)⟩
        choose s hs hs0 using hcl
        let f : I →₀ S := Finsupp.onFinset c.support s
          (fun i hi => Finsupp.mem_support_iff.mpr fun hc => hi (hs0 i hc))
        have hdiff : m - φ f ∈ xK := by
          rw [← Submodule.Quotient.mk_eq_zero]
          change xK.mkQ (m - φ f) = 0
          rw [map_sub]
          have hmk : xK.mkQ (φ f) = xK.mkQ m := by
            change xK.mkQ (f.sum fun i a => a • v i) = _
            rw [Finsupp.sum, map_sum]
            have hsub : ∑ i ∈ f.support, xK.mkQ (f i • v i) = ∑ i ∈ c.support, c i • bbar i :=
              (Finset.sum_subset Finsupp.support_onFinset_subset fun i _ hn => by
                rw [Finsupp.notMem_support_iff.mp hn, zero_smul, map_zero]).trans
              (Finset.sum_congr rfl fun i _ => by
                rw [map_smul, hv i]; change q (s i) • bbar i = c i • bbar i; rw [hs i])
            rw [hsub]; exact bbar.linearCombination_repr _
          rw [hmk, sub_self]
        have hx_le : xK ≤ (IsLocalRing.maximalIdeal S) • (⊤ : Submodule S K) := by
          rintro _ ⟨u, _, rfl⟩; exact Submodule.smul_mem_smul hx𝔪 trivial
        rw [← add_sub_cancel (φ f) m]
        exact Submodule.add_mem_sup ⟨f, rfl⟩ (hx_le hdiff)
      have hsub : (⊤ : Submodule S K) ≤ LinearMap.range φ :=
        Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian ⊤)
          (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
          (sup_comm φ.range (IsLocalRing.maximalIdeal S • ⊤) ▸ hle)
      exact fun m => hsub trivial
    have _ : Module.Finite S Kbar := Module.Finite.of_surjective xK.mkQ (Submodule.mkQ_surjective _)
    have _ : Module.Finite Sbar Kbar := Module.Finite.of_restrictScalars_finite S Sbar Kbar
    have _ : Finite I := Module.Finite.finite_basis bbar
    let N : Submodule S (I →₀ S) := LinearMap.ker φ
    have hN_fg : N.FG := IsNoetherian.noetherian N
    have hN_le : N ≤ (IsLocalRing.maximalIdeal S) • N := fun f hf => by
      have hdiv : ∀ i : I, q (f i) = 0 := fun i => by
        have hrel : ∑ j ∈ f.support, q (f j) • bbar j = 0 := by
          have h1 : ∑ j ∈ f.support, q (f j) • bbar j = xK.mkQ (φ f) := by
            change _ = xK.mkQ (f.sum fun j a => a • v j)
            rw [Finsupp.sum, map_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hv j]; rfl
          rw [h1, LinearMap.mem_ker.mp hf, map_zero]
        have hrep := congrArg (fun z => bbar.repr z i) hrel
        simp only [map_sum, map_smul, Module.Basis.repr_self, map_zero,
          Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hrep
        by_cases hi : i ∈ f.support
        · rw [Finset.sum_eq_single i
            (fun j _ hne => by rw [Finsupp.single_eq_of_ne hne.symm, mul_zero])
            (fun h => False.elim (h hi)), Finsupp.single_eq_same, mul_one] at hrep
          exact hrep
        · rw [Finsupp.notMem_support_iff.mp hi, map_zero]
      have hgl : ∀ i : I, ∃ a : S, f i = x * a ∧ (f i = 0 → a = 0) := fun i => by
        by_cases h0 : f i = 0
        · exact ⟨0, by rw [h0, mul_zero], fun _ => rfl⟩
        · obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp
            ((Ideal.Quotient.eq_zero_iff_mem).mp (hdiv i))
          exact ⟨a, ha, fun hf0 => False.elim (h0 hf0)⟩
      choose a ha ha0 using hgl
      let g : I →₀ S := Finsupp.onFinset f.support a
        (fun i hi => Finsupp.mem_support_iff.mpr fun hf0 => hi (ha0 i hf0))
      have hfg : f = x • g := Finsupp.ext fun i => ha i
      have hgN : g ∈ N := LinearMap.mem_ker.mpr (hreg (φ g) (by
        rw [← map_smul, ← hfg]; exact LinearMap.mem_ker.mp hf))
      rw [hfg]
      exact Submodule.smul_mem_smul hx𝔪 hgN
    have hN_bot : N = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
      (IsLocalRing.maximalIdeal S) N hN_fg hN_le
      (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    exact HasProjDimLE.zero K
      (Module.Projective.of_equiv
        (LinearEquiv.ofBijective φ ⟨LinearMap.ker_eq_bot.mp hN_bot, hφ_surj⟩))
  | succ k ih =>
    intro K _ _ _ hreg hpd
    obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' S K
    let F : Type u := Fin n → S
    let Lsub : Submodule S F := LinearMap.ker π
    let L : Type u := ↥Lsub
    have _ : Module.Finite S L := Module.IsNoetherian.finite S L
    have hL_reg : ∀ l : L, x • l = 0 → l = 0 := fun l hl =>
      Subtype.ext (funext fun j => hx_reg (l.1 j) (congrFun (congrArg Subtype.val hl) j))
    let xL : Submodule S L := smulTop x L
    let xF : Submodule S F := smulTop x F
    let xK : Submodule S K := smulTop x K
    let _ : Module Sbar (L ⧸ xL) := instQuotSMulModule x L
    let _ : Module Sbar (F ⧸ xF) := instQuotSMulModule x F
    let _ : Module Sbar (K ⧸ xK) := instQuotSMulModule x K
    let ibar : (L ⧸ xL) →ₗ[Sbar] (F ⧸ xF) :=
      { toFun := Submodule.mapQ xL xF Lsub.subtype (by
          rintro _ ⟨l, _, rfl⟩; exact ⟨l.1, trivial, rfl⟩)
        map_add' := map_add _
        map_smul' := fun r c =>
          Quotient.inductionOn' r fun s =>
            Submodule.Quotient.induction_on xL c fun l => rfl }
    let πbar : (F ⧸ xF) →ₗ[Sbar] (K ⧸ xK) :=
      { toFun := Submodule.mapQ xF xK π (by
          rintro _ ⟨f, _, rfl⟩; exact ⟨π f, trivial, (map_smul π x f).symm⟩)
        map_add' := map_add _
        map_smul' := fun r c =>
          Quotient.inductionOn' r fun s =>
            Submodule.Quotient.induction_on xF c fun f => by
              change xK.mkQ (π (s • f)) = xK.mkQ (s • π f); rw [map_smul] }
    have hibar_inj : Function.Injective ibar := fun c₁ c₂ hc => by
      obtain ⟨l₁, rfl⟩ := Submodule.mkQ_surjective xL c₁
      obtain ⟨l₂, rfl⟩ := Submodule.mkQ_surjective xL c₂
      apply (Submodule.Quotient.eq xL).mpr
      have hmem : (l₁ - l₂).1 ∈ xF := (Submodule.Quotient.eq xF).mp hc
      rcases hmem with ⟨f, _, hf⟩
      have hfx : x • f = (l₁ - l₂).1 := hf
      have hfL : f ∈ Lsub := LinearMap.mem_ker.mpr (hreg (π f) (by
        rw [← map_smul, hfx]; exact LinearMap.mem_ker.mp (l₁ - l₂).2))
      exact ⟨⟨f, hfL⟩, trivial, Subtype.ext hf⟩
    have hπbar_surj : Function.Surjective πbar := fun c => by
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective xK c
      obtain ⟨f, rfl⟩ := hπ m
      exact ⟨xF.mkQ f, rfl⟩
    have hex_bar : LinearMap.range ibar = LinearMap.ker πbar := by
      ext c
      obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective xF c
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨cL, hcL⟩
        obtain ⟨l, rfl⟩ := Submodule.mkQ_surjective xL cL
        have hdiff : l.1 - f ∈ xF := (Submodule.Quotient.eq xF).mp hcL
        rcases hdiff with ⟨g, _, hg⟩
        apply (Submodule.Quotient.mk_eq_zero xK).mpr
        have hgx : x • g = l.1 - f := hg
        refine ⟨-π g, trivial, ?_⟩
        change x • (-π g) = π f
        rw [smul_neg, ← map_smul, hgx, map_sub, LinearMap.mem_ker.mp l.2, zero_sub, neg_neg]
      · intro h0
        have hmem : π f ∈ xK := (Submodule.Quotient.mk_eq_zero xK).mp h0
        rcases hmem with ⟨m, _, hm⟩
        obtain ⟨g, rfl⟩ := hπ m
        have hgx : x • π g = π f := hm
        have hl : f - x • g ∈ Lsub := LinearMap.mem_ker.mpr (by
          rw [map_sub, map_smul, hgx, sub_self])
        refine ⟨xL.mkQ ⟨f - x • g, hl⟩, (Submodule.Quotient.eq xF).mpr ?_⟩
        change (f - x • g) - f ∈ xF
        rw [sub_sub_cancel_left]
        exact ⟨-g, trivial, smul_neg x g⟩
    have hFbar_proj : Module.Projective Sbar (F ⧸ xF) := by
      let α : (F ⧸ xF) →ₗ[Sbar] (Fin n → Sbar) :=
        { toFun := fun c =>
            Quotient.liftOn' c (fun f j => q (f j)) fun a b hab => by
              have hmem : a - b ∈ xF := (Submodule.quotientRel_def xF).mp hab
              rcases hmem with ⟨g, _, hg⟩
              funext j
              apply Ideal.Quotient.eq.mpr
              refine Ideal.mem_span_singleton.mpr ⟨g j, ?_⟩
              have := congrFun hg j
              exact this.symm
          map_add' := fun c₁ c₂ =>
            Submodule.Quotient.induction_on xF c₁ fun a =>
              Submodule.Quotient.induction_on xF c₂ fun b => rfl
          map_smul' := fun r c =>
            Quotient.inductionOn' r fun s =>
              Submodule.Quotient.induction_on xF c fun a => rfl }
      have hα_inj : Function.Injective α := fun c₁ c₂ hc => by
        obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective xF c₁
        obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective xF c₂
        apply (Submodule.Quotient.eq xF).mpr
        have hdiv : ∀ j : Fin n, ∃ g : S, a j - b j = x * g := fun j =>
          Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrFun hc j))
        choose g hg using hdiv
        exact ⟨g, trivial, funext fun j => (hg j).symm⟩
      have hα_surj : Function.Surjective α := fun w => by
        choose f hf using fun j : Fin n => Ideal.Quotient.mk_surjective (w j)
        exact ⟨xF.mkQ f, funext hf⟩
      exact Module.Projective.of_equiv (LinearEquiv.ofBijective α ⟨hα_inj, hα_surj⟩).symm
    have hLbar : HasProjDimLE Sbar (L ⧸ xL) k :=
      hasProjDimLE_syzygy ibar πbar hFbar_proj hibar_inj hπbar_surj hex_bar hpd
    have hL : HasProjDimLE S L k := ih hL_reg hLbar
    exact HasProjDimLE.succ K F L Lsub.subtype π inferInstance Subtype.val_injective hπ
      (Submodule.range_subtype Lsub) hL

private theorem regularLocal_domain_and_globalDim :
    ∀ (g : ℕ) (S : Type u) [CommRing S] [IsRegularLocalRing S],
      (IsLocalRing.maximalIdeal S).spanFinrank = g →
      IsDomain S ∧ HasGlobalDimLE S g := by
  intro g
  induction g with
  | zero =>
    intro S _ _ h0
    have hfin0 :
        Module.finrank (IsLocalRing.ResidueField S) (IsLocalRing.CotangentSpace S) = 0 := by
      rw [← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, h0]
    have hisf : IsField S := IsLocalRing.finrank_cotangentSpace_eq_zero_iff.mp hfin0
    let _ : Field S := hisf.toField
    exact ⟨inferInstance, fun M _ _ => HasProjDimLE.zero M Module.Projective.of_free⟩
  | succ h ih =>
    intro S _ _ hspan
    obtain ⟨x, hx𝔪, _, hx_nmin, hreg_bar, hspan_bar⟩ :=
      regularLocal_quotient_regular_param hspan
    let J : Ideal S := Ideal.span {x}
    obtain ⟨hdom_bar, hgldim_bar⟩ := @ih (S ⧸ J) _ hreg_bar hspan_bar
    have hJ_prime : J.IsPrime := by
      let _ := hdom_bar
      exact (Ideal.Quotient.isDomain_iff_prime J).mp inferInstance
    obtain ⟨p, hp_min, hp_le⟩ := Ideal.exists_minimalPrimes_le (J := J) bot_le
    have hxp : x ∉ p := hx_nmin p hp_min
    have hp_prime : p.IsPrime := hp_min.1.1
    have hp_smul : p ≤ (IsLocalRing.maximalIdeal S) • p := fun y hy => by
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp (hp_le hy)
      have hap : a ∈ p := (hp_prime.mem_or_mem hy).resolve_left hxp
      rw [smul_eq_mul]
      exact Submodule.mul_mem_mul hx𝔪 hap
    have hp_bot : p = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
      (IsLocalRing.maximalIdeal S) p (IsNoetherian.noetherian p) hp_smul
      (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    have hbot_prime : (⊥ : Ideal S).IsPrime := hp_bot ▸ hp_prime
    have hdom : IsDomain S :=
      { toIsCancelMulZero :=
          { mul_left_cancel_of_ne_zero := fun {a} ha {b c} h => sub_eq_zero.mp (by
              have hm : a * (b - c) ∈ (⊥ : Ideal S) := by
                change a * b = a * c at h; rw [mul_sub, h, sub_self]; exact zero_mem _
              exact (Submodule.mem_bot S).mp ((hbot_prime.mem_or_mem hm).resolve_left
                fun ha0 => ha ((Submodule.mem_bot S).mp ha0)))
            mul_right_cancel_of_ne_zero := fun {b} hb {a c} h => sub_eq_zero.mp (by
              have hm : (a - c) * b ∈ (⊥ : Ideal S) := by
                change a * b = c * b at h; rw [sub_mul, h, sub_self]; exact zero_mem _
              exact (Submodule.mem_bot S).mp ((hbot_prime.mem_or_mem hm).resolve_right
                fun hb0 => hb ((Submodule.mem_bot S).mp hb0))) }
        exists_pair_ne := ⟨0, 1, fun h01 => hbot_prime.ne_top
          (Ideal.eq_top_of_isUnit_mem ⊥ (h01 ▸ Submodule.zero_mem _) isUnit_one)⟩ }
    let _ := hdom
    have hx_ne : x ≠ 0 := fun h0 => hxp (h0 ▸ p.zero_mem)
    have hx_reg : ∀ s : S, x * s = 0 → s = 0 := fun s hs =>
      (mul_eq_zero.mp hs).resolve_left hx_ne
    have hgldim : HasGlobalDimLE S (h + 1) := hasGlobalDimLE_of_ideals fun I => by
      let K : Type u := ↥I
      have _ : Module.Finite S K := Module.IsNoetherian.finite S K
      have hK_reg : ∀ m : K, x • m = 0 → m = 0 := fun m hm =>
        Subtype.ext (hx_reg m.1 (congrArg Subtype.val hm))
      have hKbar : HasProjDimLE (S ⧸ J) (K ⧸ smulTop x K) h := hgldim_bar (K ⧸ smulTop x K)
      have hK : HasProjDimLE S K h := projDim_lift_mod_reg hx𝔪 hx_reg hK_reg hKbar
      exact HasProjDimLE.succ (S ⧸ I) S K I.subtype I.mkQ inferInstance Subtype.val_injective
        (Submodule.mkQ_surjective I)
        ((Submodule.range_subtype I).trans (Submodule.ker_mkQ I).symm) hK
    exact ⟨hdom, hgldim⟩

/-- **Theorem 4.2 (Auslander--Buchsbaum--Serre global dimension bound for regular local rings).**
Every commutative regular local Noetherian ring `S : Type u` is an integral domain and has global
dimension at most `(IsLocalRing.maximalIdeal S).spanFinrank` (the common value of its Krull
dimension and the `S / 𝔪`-dimension of its cotangent space `𝔪 / 𝔪²`) across all `S`-modules. -/
theorem auslander_buchsbaum_serre_globalDimLE (S : Type u) [CommRing S] [IsRegularLocalRing S] :
    IsDomain S ∧ HasGlobalDimLE S (IsLocalRing.maximalIdeal S).spanFinrank :=
  regularLocal_domain_and_globalDim (IsLocalRing.maximalIdeal S).spanFinrank S rfl

end AuslanderBuchsbaumSerre

section GlobalDimTruncations

private theorem coboundary_complement_of_globalDimLE {S : Type u} [CommRing S] {A : DGAlgebra S}
    {g : ℕ} (hg : HasGlobalDimLE S g) (M : DGModule A) (hproj : M.IsDegreewiseProjective)
    (a : ℤ) (ha : ∀ n : ℤ, n < a → Subsingleton (M.cohomology n)) :
    ∃ C : Submodule S (M.part (a - (g : ℤ))),
      M.coboundaries (a - (g : ℤ)) ⊓ C = ⊥ ∧
      M.coboundaries (a - (g : ℤ)) ⊔ C = ⊤ ∧
      Module.Projective S ↥C ∧
      Module.Projective S (M.part (a - (g : ℤ)) ⧸ M.coboundaries (a - (g : ℤ))) := by
  have hsyz : ∀ k : ℕ, k ≤ g →
      HasProjDimLE S (M.part (a - (k : ℤ)) ⧸ M.coboundaries (a - (k : ℤ))) (g - k) := by
    intro k hk
    induction k with
    | zero => exact hg _
    | succ k ih =>
      have hk_le : k ≤ g := Nat.le_of_succ_le hk
      have hprev := ih hk_le
      have hsub_eq : g - k = (g - (k + 1)) + 1 := by omega
      rw [hsub_eq] at hprev
      let m : ℤ := a - ((k : ℤ) + 1)
      have hm1 : a - (k : ℤ) = m + 1 := by ring
      have hlt : m < a := by omega
      let Bm1 := M.coboundaries (a - (k : ℤ))
      have hBm1_proj : HasProjDimLE S ↥Bm1 (g - (k + 1)) :=
        hasProjDimLE_syzygy Bm1.subtype Bm1.mkQ (hproj (a - (k : ℤ))) Subtype.val_injective
          (Submodule.mkQ_surjective Bm1)
          ((Submodule.range_subtype Bm1).trans (Submodule.ker_mkQ Bm1).symm) hprev
      let π : M.part m →ₗ[S] ↥Bm1 :=
        { toFun := fun x => ⟨castPart hm1.symm (M.d m x),
            ⟨castPart (by omega : m = a - (k : ℤ) - 1) x, by
              rw [prevDiff_eq, d_castPart, castPart_trans]⟩⟩
          map_add' := fun x y => Subtype.ext (by
            change castPart hm1.symm (M.d m (x + y)) =
              castPart hm1.symm (M.d m x) + castPart hm1.symm (M.d m y)
            rw [map_add, castPart_add])
          map_smul' := fun s x => Subtype.ext (by
            change castPart hm1.symm (M.d m (s • x)) = s • castPart hm1.symm (M.d m x)
            rw [map_smul, castPart_smul]) }
      have hπ_surj : Function.Surjective π := fun ⟨_, ⟨w, rfl⟩⟩ =>
        ⟨castPart (by omega : a - (k : ℤ) - 1 = m) w, Subtype.ext (by
          change castPart hm1.symm (M.d m (castPart _ w)) = M.prevDiff (a - (k : ℤ)) w
          rw [d_castPart, prevDiff_eq, castPart_trans])⟩
      have hker_π : LinearMap.ker π = M.coboundaries m := le_antisymm
        (fun x hx => by
          have hdx : M.d m x = 0 :=
            castPart_inj hm1.symm ((congrArg Subtype.val hx).trans (castPart_zero hm1.symm).symm)
          exact (cohomology_subsingleton_iff M m).mp (ha m hlt) x hdx)
        (fun x hx => by
          rcases hx with ⟨w, rfl⟩
          exact Subtype.ext (by
            change castPart hm1.symm (M.d m (M.prevDiff m w)) = 0
            rw [d_prevDiff M m w, castPart_zero]))
      let eQ : (M.part m ⧸ M.coboundaries m) ≃ₗ[S] ↥Bm1 :=
        LinearEquiv.ofBijective (Submodule.liftQ (M.coboundaries m) π hker_π.symm.le)
          ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ π hker_π.symm.le hker_π.le),
           by rwa [← LinearMap.range_eq_top, Submodule.range_liftQ, LinearMap.range_eq_top]⟩
      have hm_eq : a - (((k + 1 : ℕ) : ℤ)) = m := by push_cast; rfl
      rw [hm_eq]
      exact hasProjDimLE_of_equiv eQ.symm hBm1_proj
  have h0 := hsyz g le_rfl
  rw [Nat.sub_self] at h0
  cases h0 with | zero _ hQproj =>
  let B := M.coboundaries (a - (g : ℤ))
  let Q := M.part (a - (g : ℤ)) ⧸ B
  have _ : Module.Projective S Q := hQproj
  obtain ⟨σ, hσ⟩ :=
    Module.projective_lifting_property B.mkQ LinearMap.id (Submodule.mkQ_surjective B)
  have hσ_inj : Function.Injective σ := fun x y hxy => by
    have hx : B.mkQ (σ x) = x := LinearMap.congr_fun hσ x
    have hy : B.mkQ (σ y) = y := LinearMap.congr_fun hσ y
    rw [← hx, ← hy, hxy]
  let C : Submodule S (M.part (a - (g : ℤ))) := LinearMap.range σ
  have hdisj : B ⊓ C = ⊥ := (Submodule.eq_bot_iff _).mpr (by
    rintro _ ⟨hxB, q, rfl⟩
    have hq0 : q = 0 := by
      have hq : B.mkQ (σ q) = q := LinearMap.congr_fun hσ q
      exact hq.symm.trans ((Submodule.Quotient.mk_eq_zero B).mpr hxB)
    rw [hq0, map_zero])
  have hsup : B ⊔ C = ⊤ := eq_top_iff.mpr fun x _ => by
    let p := σ (B.mkQ x)
    have hB : x - p ∈ B := by
      rw [← Submodule.Quotient.mk_eq_zero B]
      change B.mkQ (x - p) = 0
      rw [map_sub, show B.mkQ p = B.mkQ x from LinearMap.congr_fun hσ (B.mkQ x), sub_self]
    rw [← sub_add_cancel x p]
    exact Submodule.add_mem_sup hB ⟨B.mkQ x, rfl⟩
  have hCproj : Module.Projective S ↥C :=
    Module.Projective.of_equiv (LinearEquiv.ofInjective σ hσ_inj)
  exact ⟨C, hdisj, hsup, hCproj, hQproj⟩

private def nonnegConnSub {S : Type u} [CommRing S] {A : DGAlgebra S}
    (hA : ∀ i : ℤ, i < 0 → Subsingleton (A.part i)) (hconn : A.HasScalarDegreeZero)
    (M : DGModule A) (m : ℤ) (C : Submodule S (M.part m)) : DGSubmodule M where
  sub n :=
    if n < m then ⊥
    else if hn : n = m then C.map (castLinear S M.part hn.symm)
    else ⊤
  d_mem n {x} hx := by
    by_cases hlt : n + 1 < m
    · rw [if_pos hlt]
      rw [if_pos (by omega)] at hx
      rw [(Submodule.mem_bot S).mp hx, map_zero]
      exact zero_mem ⊥
    · by_cases heq : n + 1 = m
      · rw [if_neg hlt, dif_pos heq]
        rw [if_pos (by omega)] at hx
        rw [(Submodule.mem_bot S).mp hx, map_zero]
        exact zero_mem _
      · rw [if_neg hlt, dif_neg heq]; trivial
  act_mem {i j} x {y} hy := by
    by_cases hi_neg : i < 0
    · rw [@Subsingleton.elim _ (hA i hi_neg) x 0, map_zero, LinearMap.zero_apply]
      exact zero_mem _
    · by_cases hlt : i + j < m
      · rw [if_pos hlt]
        rw [if_pos (by omega)] at hy
        rw [(Submodule.mem_bot S).mp hy, map_zero]
        exact zero_mem ⊥
      · by_cases heq : i + j = m
        · rw [if_neg hlt, dif_pos heq]
          by_cases hi0 : i = 0
          · subst hi0
            obtain ⟨s, rfl⟩ := hconn x
            have hjm : j = m := by omega
            rw [if_neg (by omega), dif_pos hjm] at hy
            rcases hy with ⟨c, hc, rfl⟩
            rw [map_smul, LinearMap.smul_apply]
            refine ⟨s • c, Submodule.smul_mem C s hc, ?_⟩
            simp only [castLinear_apply, map_smul]
            refine congrArg (s • ·) (castPart_inj (zero_add j) ?_)
            rw [M.one_act, castPart_trans]
          · have hjlt : j < m := by omega
            rw [if_pos hjlt] at hy
            rw [(Submodule.mem_bot S).mp hy, map_zero]
            exact zero_mem _
        · rw [if_neg hlt, dif_neg heq]; trivial

private theorem nonnegConnSub_isQuasiIso {S : Type u} [CommRing S] {A : DGAlgebra S}
    (hA : ∀ i : ℤ, i < 0 → Subsingleton (A.part i)) (hconn : A.HasScalarDegreeZero)
    (M : DGModule A) (m : ℤ) (C : Submodule S (M.part m))
    (hdisj : M.coboundaries m ⊓ C = ⊥) (hsup : M.coboundaries m ⊔ C = ⊤)
    (hlo : ∀ n : ℤ, n < m → Subsingleton (M.cohomology n)) :
    (nonnegConnSub hA hconn M m C).subtypeHom.IsQuasiIso := by
  let L := nonnegConnSub hA hconn M m C
  intro n
  constructor
  · intro c₁ c₂ hc
    refine Submodule.Quotient.induction_on _ c₁ (fun z₁ => ?_) hc
    refine Submodule.Quotient.induction_on _ c₂ (fun z₂ => ?_)
    intro hc
    apply (Submodule.Quotient.eq _).mpr
    obtain ⟨w, hw⟩ := (Submodule.Quotient.eq _).mp hc
    change M.prevDiff n w = (z₁.1.1 - z₂.1.1) at hw
    by_cases hlt : n < m
    · have hz1 : z₁.1.1 = 0 := by
        have h1 : z₁.1.1 ∈ if n < m then ⊥ else if hn : n = m then
            C.map (castLinear S M.part hn.symm) else ⊤ := z₁.1.2
        rw [if_pos hlt] at h1; exact (Submodule.mem_bot S).mp h1
      have hz2 : z₂.1.1 = 0 := by
        have h2 : z₂.1.1 ∈ if n < m then ⊥ else if hn : n = m then
            C.map (castLinear S M.part hn.symm) else ⊤ := z₂.1.2
        rw [if_pos hlt] at h2; exact (Submodule.mem_bot S).mp h2
      refine ⟨0, Subtype.ext ?_⟩
      rw [map_zero]; change (0 : M.part n) = z₁.1.1 - z₂.1.1; rw [hz1, hz2, sub_self]
    · by_cases heq : n = m
      · subst heq
        have hz_sub : z₁.1.1 - z₂.1.1 ∈ C := by
          have h1 : z₁.1.1 ∈ if n < n then ⊥ else if hn : n = n then
              C.map (castLinear S M.part hn.symm) else ⊤ := z₁.1.2
          have h2 : z₂.1.1 ∈ if n < n then ⊥ else if hn : n = n then
              C.map (castLinear S M.part hn.symm) else ⊤ := z₂.1.2
          rw [if_neg (lt_irrefl n), dif_pos rfl] at h1 h2
          rcases h1 with ⟨u₁, hu₁, rfl⟩; rcases h2 with ⟨u₂, hu₂, rfl⟩
          exact sub_mem hu₁ hu₂
        have hboth : z₁.1.1 - z₂.1.1 ∈ M.coboundaries n ⊓ C := ⟨⟨w, hw⟩, hz_sub⟩
        rw [hdisj] at hboth
        refine ⟨0, Subtype.ext ?_⟩
        rw [map_zero]; exact ((Submodule.mem_bot S).mp hboth).symm
      · by_cases heq1 : n = m + 1
        · have hnm : n - 1 = m := by omega
          have htop : castPart hnm w ∈ M.coboundaries m ⊔ C := hsup.symm ▸ trivial
          rcases Submodule.mem_sup.mp htop with ⟨b, ⟨u, rfl⟩, c, hcC, hbc⟩
          have hw_split : w = castPart hnm.symm (M.prevDiff m u) + castPart hnm.symm c := by
            apply castPart_inj hnm
            rw [castPart_add, castPart_trans, castPart_trans, castPart_rfl, castPart_rfl, hbc]
          have hc_mem : castPart hnm.symm c ∈ L.sub (n - 1) := by
            dsimp only [L, nonnegConnSub]
            rw [if_neg (by omega), dif_pos hnm]
            exact ⟨c, hcC, castLinear_apply hnm.symm c⟩
          refine ⟨⟨castPart hnm.symm c, hc_mem⟩, Subtype.ext ?_⟩
          refine (L.subtypeHom.comm_prevDiff n ⟨castPart hnm.symm c, hc_mem⟩).trans ?_
          change M.prevDiff n (castPart hnm.symm c) = z₁.1.1 - z₂.1.1
          have h0u : M.prevDiff n (castPart hnm.symm (M.prevDiff m u)) = 0 := by
            rw [prevDiff_eq, d_castPart, d_prevDiff M m u, castPart_zero, castPart_zero]
          rw [← hw, hw_split, map_add, h0u, zero_add]
        · have hw_mem : w ∈ L.sub (n - 1) := by
            dsimp only [L, nonnegConnSub]
            rw [if_neg (by omega), dif_neg (by omega)]; trivial
          refine ⟨⟨w, hw_mem⟩, Subtype.ext ?_⟩
          exact (L.subtypeHom.comm_prevDiff n ⟨w, hw_mem⟩).trans hw
  · intro c
    refine Submodule.Quotient.induction_on _ c fun z => ?_
    by_cases hlt : n < m
    · exact ⟨0, by rw [map_zero]; exact @Subsingleton.elim _ (hlo n hlt) _ _⟩
    · by_cases heq : n = m
      · subst heq
        have htop : z.1 ∈ M.coboundaries n ⊔ C := hsup.symm ▸ trivial
        rcases Submodule.mem_sup.mp htop with ⟨b, ⟨w, rfl⟩, c₀, hc₀, hbc⟩
        have hc₀_mem : c₀ ∈ L.sub n := by
          dsimp only [L, nonnegConnSub]
          rw [if_neg (lt_irrefl n), dif_pos rfl]
          exact ⟨c₀, hc₀, rfl⟩
        have hc₀_coc : (⟨c₀, hc₀_mem⟩ : L.toDGModule.part n) ∈ L.toDGModule.cocycles n :=
          Subtype.ext (by
            change M.d n c₀ = 0
            have hc_eq : c₀ = z.1 - M.prevDiff n w := eq_sub_of_add_eq' hbc
            rw [hc_eq, map_sub, LinearMap.mem_ker.mp z.2, d_prevDiff M n w, sub_self])
        refine ⟨L.toDGModule.cohMk ⟨⟨c₀, hc₀_mem⟩, hc₀_coc⟩,
          (Submodule.Quotient.eq _).mpr ⟨-w, ?_⟩⟩
        change M.prevDiff n (-w) = c₀ - z.1
        rw [map_neg, ← hbc, add_comm _ c₀, sub_add_cancel_left]
      · have hz_mem : z.1 ∈ L.sub n := by
          dsimp only [L, nonnegConnSub]
          rw [if_neg hlt, dif_neg heq]; trivial
        have hz_coc : (⟨z.1, hz_mem⟩ : L.toDGModule.part n) ∈ L.toDGModule.cocycles n :=
          Subtype.ext (LinearMap.mem_ker.mp z.2)
        exact ⟨L.toDGModule.cohMk ⟨⟨z.1, hz_mem⟩, hz_coc⟩, rfl⟩

/-- **Theorem 4.3 (`S`-projective and `S`-free lower truncation in `[a - g, D]` for connected
nonnegatively graded dg-algebras).** Let `S : Type u` be a commutative ring with
`HasGlobalDimLE S g`, let `A : DGAlgebra S` satisfy `A^i = 0` for all `i < 0` and
`A.HasScalarDegreeZero` (`A^0 = S · 1`, with `A` not necessarily commutative and `d_A` arbitrary),
and let `M : DGModule A` be degreewise `S`-projective with `M^n = 0` for `n > D` and
`H^n(M) = 0` for `n < a`. Then there exists a bounded degreewise `S`-projective dg-`A`-module `N`
supported in `[a - g, D]` with an injective quasi-isomorphism `ι : N → M` (hence `DerivedIso M N`);
moreover `N` is degreewise `S`-free whenever `S` is local (by Theorem 4.1), and degreewise
finitely generated `S`-free whenever `S` is local Noetherian and `M` is degreewise finitely
generated. -/
theorem bounded_free_derivedModel_of_nonneg_connected {S : Type u} [CommRing S] {g : ℕ}
    (hg : HasGlobalDimLE S g) {A : DGAlgebra S}
    (hA : ∀ i : ℤ, i < 0 → Subsingleton (A.part i)) (hconn : A.HasScalarDegreeZero)
    (M : DGModule A) (hproj : M.IsDegreewiseProjective) (a D : ℤ)
    (hD : ∀ n : ℤ, D < n → Subsingleton (M.part n))
    (ha : ∀ n : ℤ, n < a → Subsingleton (M.cohomology n)) :
    ∃ (N : DGModule A) (ι : DGHom N M),
      N.SupportedIn (a - (g : ℤ)) D ∧ N.IsBounded ∧ N.IsDegreewiseProjective ∧
      ([IsLocalRing S] → N.IsDegreewiseFree) ∧
      ([IsLocalRing S] → [IsNoetherianRing S] →
        (∀ n : ℤ, Module.Finite S (M.part n)) → N.IsDegreewiseFiniteFree) ∧
      (∀ n : ℤ, Function.Injective (ι.f n)) ∧ ι.IsQuasiIso ∧ DerivedIso M N := by
  obtain ⟨C, hdisj, hsup, hCproj, _⟩ :=
    coboundary_complement_of_globalDimLE hg M hproj a ha
  let m : ℤ := a - (g : ℤ)
  let L := nonnegConnSub hA hconn M m C
  have hqis : L.subtypeHom.IsQuasiIso :=
    nonnegConnSub_isQuasiIso hA hconn M m C hdisj hsup (fun n hn => ha n (by omega))
  have hsupp : L.toDGModule.SupportedIn m D := fun n hn => by
    rcases hn with hlt | hgt
    · refine ⟨fun x y => Subtype.ext ?_⟩
      have hx : x.1 ∈ if n < m then ⊥ else if hn : n = m then
          C.map (castLinear S M.part hn.symm) else ⊤ := x.2
      have hy : y.1 ∈ if n < m then ⊥ else if hn : n = m then
          C.map (castLinear S M.part hn.symm) else ⊤ := y.2
      rw [if_pos hlt] at hx hy
      exact ((Submodule.mem_bot S).mp hx).trans ((Submodule.mem_bot S).mp hy).symm
    · exact ⟨fun x y => Subtype.ext (@Subsingleton.elim _ (hD n hgt) x.1 y.1)⟩
  have hNproj : L.toDGModule.IsDegreewiseProjective := fun n => by
    by_cases hlt : n < m
    · have _ : Subsingleton (L.toDGModule.part n) := hsupp n (Or.inl hlt)
      have _ : Module.Free S (L.toDGModule.part n) := Module.Free.of_subsingleton S _
      exact Module.Projective.of_free
    · by_cases heq : n = m
      · have hinj : Function.Injective (castLinear S M.part heq.symm) := fun u v huv => by
          cases heq; exact huv
        let eC : ↥C ≃ₗ[S] L.toDGModule.part n :=
          (LinearEquiv.ofInjective ((castLinear S M.part heq.symm).comp C.subtype)
            (hinj.comp Subtype.val_injective)).trans
          (LinearEquiv.ofEq _ _ (by
            dsimp only [L, nonnegConnSub]
            rw [if_neg hlt, dif_pos heq]
            ext z
            simp only [LinearMap.mem_range, Submodule.mem_map, LinearMap.comp_apply,
              Submodule.coe_subtype]
            exact ⟨fun ⟨u, hu⟩ => ⟨u.1, u.2, hu⟩, fun ⟨u, hu, hz⟩ => ⟨⟨u, hu⟩, hz⟩⟩))
        have _ := hCproj; exact Module.Projective.of_equiv eC
      · let eM : L.toDGModule.part n ≃ₗ[S] M.part n :=
          (LinearEquiv.ofEq _ _ (by
            dsimp only [L, nonnegConnSub]; rw [if_neg hlt, dif_neg heq])).trans Submodule.topEquiv
        have _ := hproj n; exact Module.Projective.of_equiv eM.symm
  have hNfree : [IsLocalRing S] → L.toDGModule.IsDegreewiseFree := by
    intro _ n; let _ := hNproj n
    exact kaplansky_free_of_projective_of_isLocalRing S (L.toDGModule.part n)
  have hNff : [IsLocalRing S] → [IsNoetherianRing S] →
      (∀ n : ℤ, Module.Finite S (M.part n)) → L.toDGModule.IsDegreewiseFiniteFree := by
    intro _ _ hfin n
    have _ := hfin n
    exact ⟨hNfree n, Module.IsNoetherian.finite S ↥(L.sub n)⟩
  exact ⟨L.toDGModule, L.subtypeHom, hsupp, ⟨m, D, hsupp⟩, hNproj, hNfree, hNff,
    fun _ => Subtype.val_injective, hqis,
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨L.subtypeHom, hqis⟩)⟩

/-- **Corollary 4.3a (Regular local positive case for connected nonnegatively graded dg-algebras).**
Over any commutative regular local Noetherian ring `S : Type u` with
`g = (IsLocalRing.maximalIdeal S).spanFinrank`, if `A : DGAlgebra S` has `A^i = 0` for all `i < 0`
and `A.HasScalarDegreeZero`, then every bounded-above degreewise `S`-free dg-`A`-module `M` with
bounded cohomology is quasi-isomorphic (via an injective quasi-isomorphism) to a bounded degreewise
`S`-free dg-`A`-module `N` (also degreewise finitely generated `S`-free whenever `M` is). -/
theorem regularLocal_bounded_free_of_nonneg_connected (S : Type u) [CommRing S]
    [IsRegularLocalRing S] {A : DGAlgebra S}
    (hA : ∀ i : ℤ, i < 0 → Subsingleton (A.part i)) (hconn : A.HasScalarDegreeZero)
    (M : DGModule A) (hfree : M.IsDegreewiseFree) (hba : M.IsBoundedAbove)
    (hbc : M.HasBoundedCohomology) :
    ∃ N : DGModule A, N.IsBounded ∧ N.IsDegreewiseFree ∧
      (M.IsDegreewiseFiniteFree → N.IsDegreewiseFiniteFree) ∧ DerivedIso M N := by
  obtain ⟨D, hD⟩ := hba
  obtain ⟨a, _, hcoh⟩ := hbc
  have hg := (auslander_buchsbaum_serre_globalDimLE S).2
  have hproj : M.IsDegreewiseProjective := fun n =>
    let _ := hfree n; Module.Projective.of_free
  obtain ⟨N, _, _, hbN, _, hfN, hffN, _, _, hder⟩ :=
    bounded_free_derivedModel_of_nonneg_connected hg hA hconn M hproj a D hD
      (fun n hn => hcoh n (Or.inl hn))
  exact ⟨N, hbN, hfN, fun hff => hffN (fun n => (hff n).2), hder⟩

/-- **Theorem 4.4 (`S`-projective and `S`-free lower truncation in `[a - g, D]` for arbitrary
nonpositively graded dg-algebras).** Let `S : Type u` be a commutative ring with
`HasGlobalDimLE S g`, let `A : DGAlgebra S` satisfy `A^i = 0` for all `i > 0` (with arbitrary
non-connected `A^0`, arbitrary differential, and no commutativity hypothesis), and let
`M : DGModule A` be degreewise `S`-projective with `M^n = 0` for `n > D` and `H^n(M) = 0` for
`n < a`. Then the canonical quotient in `[a - g, D]` is a bounded degreewise `S`-projective
dg-`A`-module `N` admitting a surjective quasi-isomorphism `π : M → N` (hence `DerivedIso M N`),
degreewise `S`-free when `S` is local, and degreewise finitely generated `S`-free when `S` is local
and `M` is degreewise finitely generated. -/
theorem bounded_free_derivedModel_of_nonpos_globalDim {S : Type u} [CommRing S] {g : ℕ}
    (hg : HasGlobalDimLE S g) {A : DGAlgebra S}
    (hA : ∀ i : ℤ, 0 < i → Subsingleton (A.part i))
    (M : DGModule A) (hproj : M.IsDegreewiseProjective) (a D : ℤ)
    (hD : ∀ n : ℤ, D < n → Subsingleton (M.part n))
    (ha : ∀ n : ℤ, n < a → Subsingleton (M.cohomology n)) :
    ∃ (N : DGModule A) (π : DGHom M N),
      N.SupportedIn (a - (g : ℤ)) D ∧ N.IsBounded ∧ N.IsDegreewiseProjective ∧
      ([IsLocalRing S] → N.IsDegreewiseFree) ∧
      ([IsLocalRing S] → (∀ n : ℤ, Module.Finite S (M.part n)) → N.IsDegreewiseFiniteFree) ∧
      (∀ n : ℤ, Function.Surjective (π.f n)) ∧ π.IsQuasiIso ∧ DerivedIso M N := by
  obtain ⟨_, _, _, _, hQproj⟩ :=
    coboundary_complement_of_globalDimLE hg M hproj a ha
  let m : ℤ := a - (g : ℤ)
  let K := nonposLowerSub hA M m
  have hqis : K.mkQHom.IsQuasiIso :=
    K.mkQ_isQuasiIso_of_acyclic (nonposLowerSub_acyclic hA M m (fun n hn => ha n (by omega)))
  have hsupp : K.quotient.SupportedIn m D := fun n hn => by
    rcases hn with hlt | hgt
    · refine ⟨fun c₁ c₂ => Submodule.Quotient.induction_on _ c₁ fun x₁ =>
        Submodule.Quotient.induction_on _ c₂ fun x₂ => (Submodule.Quotient.eq _).mpr ?_⟩
      dsimp only [K, nonposLowerSub]; rw [if_pos hlt]; trivial
    · exact ⟨fun c₁ c₂ => Submodule.Quotient.induction_on _ c₁ fun x₁ =>
        Submodule.Quotient.induction_on _ c₂ fun x₂ =>
          congrArg Submodule.Quotient.mk (@Subsingleton.elim _ (hD n hgt) x₁ x₂)⟩
  have hNproj : K.quotient.IsDegreewiseProjective := fun n => by
    by_cases hlt : n < m
    · have _ : Subsingleton (K.quotient.part n) := hsupp n (Or.inl hlt)
      have _ : Module.Free S (K.quotient.part n) := Module.Free.of_subsingleton S _
      exact Module.Projective.of_free
    · by_cases heq : n = m
      · subst heq
        have hKeq : K.sub m = M.coboundaries m := by
          dsimp only [K, nonposLowerSub]; rw [if_neg (lt_irrefl m), if_pos rfl]
        have _ : Module.Projective S (M.part m ⧸ M.coboundaries m) := hQproj
        let eQ : (M.part m ⧸ K.sub m) ≃ₗ[S] (M.part m ⧸ M.coboundaries m) :=
          Submodule.Quotient.equiv (K.sub m) (M.coboundaries m) (LinearEquiv.refl S _)
            (by rw [hKeq]; exact Submodule.map_id _)
        exact Module.Projective.of_equiv eQ.symm
      · have hKbot : K.sub n = ⊥ := by
          dsimp only [K, nonposLowerSub]; rw [if_neg hlt, if_neg heq]
        let eM : K.quotient.part n ≃ₗ[S] M.part n :=
          Submodule.quotEquivOfEqBot (K.sub n) hKbot
        have _ := hproj n; exact Module.Projective.of_equiv eM.symm
  have hNfree : [IsLocalRing S] → K.quotient.IsDegreewiseFree := by
    intro _ n; let _ := hNproj n
    exact kaplansky_free_of_projective_of_isLocalRing S (K.quotient.part n)
  have hNff : [IsLocalRing S] → (∀ n : ℤ, Module.Finite S (M.part n)) →
      K.quotient.IsDegreewiseFiniteFree := by
    intro _ hfin n
    have _ := hfin n
    exact ⟨hNfree n, Module.Finite.of_surjective _ (Submodule.mkQ_surjective (K.sub n))⟩
  exact ⟨K.quotient, K.mkQHom, hsupp, ⟨m, D, hsupp⟩, hNproj, hNfree, hNff,
    fun n => Submodule.mkQ_surjective (K.sub n), hqis,
    Relation.EqvGen.rel _ _ ⟨K.mkQHom, hqis⟩⟩

/-- **Corollary 4.4a (Regular local positive case for nonpositively graded dg-algebras).**
Over any commutative regular local Noetherian ring `S : Type u`, if `A : DGAlgebra S` satisfies
`A^i = 0` for all `i > 0` (arbitrary `A^0`, arbitrary differential, not necessarily commutative),
then every bounded-above degreewise `S`-free dg-`A`-module `M` with bounded cohomology admits a
surjective quasi-isomorphism onto a bounded degreewise `S`-free dg-`A`-module `N` (also degreewise
finitely generated `S`-free whenever `M` is). -/
theorem regularLocal_bounded_free_of_nonpos (S : Type u) [CommRing S] [IsRegularLocalRing S]
    {A : DGAlgebra S} (hA : ∀ i : ℤ, 0 < i → Subsingleton (A.part i))
    (M : DGModule A) (hfree : M.IsDegreewiseFree) (hba : M.IsBoundedAbove)
    (hbc : M.HasBoundedCohomology) :
    ∃ N : DGModule A, N.IsBounded ∧ N.IsDegreewiseFree ∧
      (M.IsDegreewiseFiniteFree → N.IsDegreewiseFiniteFree) ∧ DerivedIso M N := by
  obtain ⟨D, hD⟩ := hba
  obtain ⟨a, _, hcoh⟩ := hbc
  have hg := (auslander_buchsbaum_serre_globalDimLE S).2
  have hproj : M.IsDegreewiseProjective := fun n =>
    let _ := hfree n; Module.Projective.of_free
  obtain ⟨N, _, _, hbN, _, hfN, hffN, _, _, hder⟩ :=
    bounded_free_derivedModel_of_nonpos_globalDim hg hA M hproj a D hD
      (fun n hn => hcoh n (Or.inl hn))
  exact ⟨N, hbN, hfN, fun hff => hffN (fun n => (hff n).2), hder⟩

end GlobalDimTruncations

section NonconnectedSharpness

private theorem tagCast_eq {α β : Type} (h : α = β) {a : α} {b : β} (hc : cast h a = b) :
    a = cast h.symm b := by cases h; exact hc

private def ncAlgTag (q : ℕ) (n : ℤ) : Type :=
  if n = 0 then Fin 2 else if n = (q : ℤ) then Fin 1 else Fin 0

private abbrev ncAlgPart (S : Type u) (q : ℕ) (n : ℤ) : Type u :=
  TagMod S (ncAlgTag q n)

private def ncAlgQToS (S : Type u) [CommRing S] {q : ℕ} (hq : 2 ≤ q) :
    ncAlgPart S q (q : ℤ) ≃ₗ[S] S :=
  have he : ncAlgTag q (q : ℤ) = Fin 1 := by
    unfold ncAlgTag; rw [if_neg (by omega), if_pos rfl]
  { toFun := fun f => f (cast he.symm 0)
    invFun := fun s _ => s
    left_inv := fun f => funext fun i => by
      have hi : i = cast he.symm 0 := by
        exact tagCast_eq he (Subsingleton.elim (cast he i) 0)
      rw [hi]
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private def ncAlgZeroToProd (S : Type u) [CommRing S] (q : ℕ) :
    ncAlgPart S q 0 ≃ₗ[S] S × S :=
  have he : ncAlgTag q 0 = Fin 2 := if_pos rfl
  { toFun := fun f => (f (cast he.symm 0), f (cast he.symm 1))
    invFun := fun p i => if (cast he i).1 = 0 then p.1 else p.2
    left_inv := fun f => funext fun i => by
      have h2 : cast he i = 0 ∨ cast he i = 1 := by
        rcases cast he i with ⟨v, hv⟩
        rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases h2 with h | h
      · have hi := tagCast_eq he h; subst hi
        simp only [cast_cast, cast_eq, Fin.val_zero, ↓reduceIte]
      · have hi := tagCast_eq he h; subst hi
        simp only [cast_cast, cast_eq, Fin.val_one, one_ne_zero, ↓reduceIte]
    right_inv := fun _ => by
      simp only [cast_cast, cast_eq, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private def ncAlgMul (S : Type u) [CommRing S] {q : ℕ} (hq : 2 ≤ q) {i j : ℤ} :
    ncAlgPart S q i →ₗ[S] ncAlgPart S q j →ₗ[S] ncAlgPart S q (i + j) :=
  if hi : i = 0 then
    if hj : j = 0 then
      LinearMap.mk₂ S (fun a b =>
        let a₀ := ncAlgZeroToProd S q (castPart hi a)
        let b₀ := ncAlgZeroToProd S q (castPart hj b)
        castPart (by omega : (0 : ℤ) = i + j)
          ((ncAlgZeroToProd S q).symm (a₀.1 * b₀.1, a₀.1 * b₀.2 + a₀.2 * b₀.1)))
        (fun _ _ _ => by
          simp only [castPart_add, map_add, Prod.fst_add, Prod.snd_add]
          rw [← castPart_add, ← map_add]
          exact congrArg (fun p => castPart _ ((ncAlgZeroToProd S q).symm p))
            (Prod.ext (by dsimp only [Prod.fst_add]; ring) (by dsimp only [Prod.snd_add]; ring)))
        (fun _ _ _ => by
          simp only [castPart_smul, map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          rw [← castPart_smul, ← map_smul]
          exact congrArg (fun p => castPart _ ((ncAlgZeroToProd S q).symm p))
            (Prod.ext (by dsimp only [Prod.smul_fst, smul_eq_mul]; ring)
              (by dsimp only [Prod.smul_snd, smul_eq_mul]; ring)))
        (fun _ _ _ => by
          simp only [castPart_add, map_add, Prod.fst_add, Prod.snd_add]
          rw [← castPart_add, ← map_add]
          exact congrArg (fun p => castPart _ ((ncAlgZeroToProd S q).symm p))
            (Prod.ext (by dsimp only [Prod.fst_add]; ring) (by dsimp only [Prod.snd_add]; ring)))
        (fun _ _ _ => by
          simp only [castPart_smul, map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          rw [← castPart_smul, ← map_smul]
          exact congrArg (fun p => castPart _ ((ncAlgZeroToProd S q).symm p))
            (Prod.ext (by dsimp only [Prod.smul_fst, smul_eq_mul]; ring)
              (by dsimp only [Prod.smul_snd, smul_eq_mul]; ring)))
    else if hjq : j = (q : ℤ) then
      LinearMap.mk₂ S (fun a b => castPart (by omega : (q : ℤ) = i + j)
        ((ncAlgQToS S hq).symm
          ((ncAlgZeroToProd S q (castPart hi a)).1 * ncAlgQToS S hq (castPart hjq b))))
        (fun _ _ _ => by simp only [castPart_add, map_add, Prod.fst_add, add_mul])
        (fun _ _ _ => by
          rw [castPart_smul, map_smul, Prod.smul_fst, smul_eq_mul, mul_assoc, ← smul_eq_mul,
            map_smul, castPart_smul])
        (fun _ _ _ => by simp only [castPart_add, map_add, mul_add])
        (fun _ _ _ => by
          rw [castPart_smul, map_smul, smul_eq_mul, mul_left_comm, ← smul_eq_mul, map_smul,
            castPart_smul])
    else 0
  else if hiq : i = (q : ℤ) then
    if hj : j = 0 then
      LinearMap.mk₂ S (fun a b => castPart (by omega : (q : ℤ) = i + j)
        ((ncAlgQToS S hq).symm
          (ncAlgQToS S hq (castPart hiq a) * (ncAlgZeroToProd S q (castPart hj b)).1)))
        (fun _ _ _ => by simp only [castPart_add, map_add, add_mul])
        (fun _ _ _ => by
          rw [castPart_smul, map_smul, smul_eq_mul, mul_assoc, ← smul_eq_mul, map_smul,
            castPart_smul])
        (fun _ _ _ => by simp only [castPart_add, map_add, Prod.fst_add, mul_add])
        (fun _ _ _ => by
          rw [castPart_smul, map_smul, Prod.smul_fst, smul_eq_mul, mul_left_comm, ← smul_eq_mul,
            map_smul, castPart_smul])
    else 0
  else 0

private def ncDGAlg (S : Type u) [CommRing S] {q : ℕ} (hq : 2 ≤ q) : DGAlgebra S where
  part := ncAlgPart S q
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  d _ := 0
  d_sq _ _ := rfl
  one := (ncAlgZeroToProd S q).symm (1, 0)
  d_one := rfl
  mul := ncAlgMul S hq
  one_mul {n} a := by
    have hss : ∀ m : ℤ, m ≠ 0 → m ≠ (q : ℤ) → Subsingleton (ncAlgPart S q m) := fun m h0 hq' =>
      ⟨fun _ _ => funext fun i =>
        Fin.elim0 (cast (by unfold ncAlgTag; rw [if_neg h0, if_neg hq']) i)⟩
    by_cases hn0 : n = 0
    · subst hn0; simp only [ncAlgMul, ↓reduceDIte, LinearMap.mk₂_apply, castPart_rfl,
        LinearEquiv.apply_symm_apply, one_mul, zero_mul, add_zero, Prod.mk.eta,
        LinearEquiv.symm_apply_apply]
    · by_cases hnq : n = (q : ℤ)
      · subst hnq; simp only [ncAlgMul, hn0, ↓reduceDIte, LinearMap.mk₂_apply, castPart_rfl,
          LinearEquiv.apply_symm_apply, one_mul, LinearEquiv.symm_apply_apply, castPart_trans]
      · exact @Subsingleton.elim _ (hss n hn0 hnq) _ _
  mul_one {n} a := by
    have hss : ∀ m : ℤ, m ≠ 0 → m ≠ (q : ℤ) → Subsingleton (ncAlgPart S q m) := fun m h0 hq' =>
      ⟨fun _ _ => funext fun i =>
        Fin.elim0 (cast (by unfold ncAlgTag; rw [if_neg h0, if_neg hq']) i)⟩
    by_cases hn0 : n = 0
    · subst hn0; simp only [ncAlgMul, ↓reduceDIte, LinearMap.mk₂_apply, castPart_rfl,
        LinearEquiv.apply_symm_apply, mul_one, mul_zero, zero_add, Prod.mk.eta,
        LinearEquiv.symm_apply_apply]
    · by_cases hnq : n = (q : ℤ)
      · subst hnq; simp only [ncAlgMul, hn0, ↓reduceDIte, LinearMap.mk₂_apply, castPart_rfl,
          LinearEquiv.apply_symm_apply, mul_one, LinearEquiv.symm_apply_apply]
      · exact @Subsingleton.elim _ (hss n hn0 hnq) _ _
  mul_assoc {i j k} a b c := by
    have hq0 : (q : ℤ) ≠ 0 := by omega
    have hss : ∀ m : ℤ, m ≠ 0 → m ≠ (q : ℤ) → Subsingleton (ncAlgPart S q m) := fun m h0 hq' =>
      ⟨fun _ _ => funext fun i =>
        Fin.elim0 (cast (by unfold ncAlgTag; rw [if_neg h0, if_neg hq']) i)⟩
    have hml : ∀ {l m : ℤ}, l ≠ 0 → l ≠ (q : ℤ) → ∀ (x : ncAlgPart S q l) (y : ncAlgPart S q m),
        ncAlgMul S hq x y = 0 := fun h1 h2 _ _ => by
      unfold ncAlgMul; rw [dif_neg h1, dif_neg h2]; rfl
    have hmr : ∀ {l m : ℤ}, m ≠ 0 → m ≠ (q : ℤ) → ∀ (x : ncAlgPart S q l) (y : ncAlgPart S q m),
        ncAlgMul S hq x y = 0 := fun h1 h2 _ _ => by
      unfold ncAlgMul; split_ifs <;> first | omega | rfl
    by_cases hijk : i + j + k ≠ 0 ∧ i + j + k ≠ (q : ℤ)
    · exact @Subsingleton.elim _ (hss _ (by omega) (by omega)) _ _
    · by_cases hi : i = 0 ∨ i = (q : ℤ)
      · by_cases hj : j = 0 ∨ j = (q : ℤ)
        · by_cases hk : k = 0 ∨ k = (q : ℤ)
          · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
            · simp only [ncAlgMul, zero_add, ↓reduceDIte, LinearMap.mk₂_apply, castPart_rfl,
                LinearEquiv.apply_symm_apply]
              exact congrArg (ncAlgZeroToProd S q).symm
                (Prod.ext (mul_assoc _ _ _) (by dsimp only; ring))
            · simp only [ncAlgMul, zero_add, hq0, ↓reduceDIte, LinearMap.mk₂_apply, castPart_trans,
                castPart_rfl, LinearEquiv.apply_symm_apply, mul_assoc]
            · simp only [ncAlgMul, zero_add, add_zero, hq0, ↓reduceDIte, LinearMap.mk₂_apply,
                castPart_trans, castPart_rfl, LinearEquiv.apply_symm_apply, mul_assoc]
            · exact False.elim (hijk ⟨by omega, by omega⟩)
            · simp only [ncAlgMul, add_zero, hq0, ↓reduceDIte, LinearMap.mk₂_apply, castPart_rfl,
                LinearEquiv.apply_symm_apply, mul_assoc]
            · exact False.elim (hijk ⟨by omega, by omega⟩)
            · exact False.elim (hijk ⟨by omega, by omega⟩)
            · exact False.elim (hijk ⟨by omega, by omega⟩)
          · obtain ⟨h1, h2⟩ := not_or.mp hk
            rw [hmr h1 h2, hmr h1 h2, map_zero, castPart_zero]
        · obtain ⟨h1, h2⟩ := not_or.mp hj
          rw [hmr h1 h2, hml h1 h2, map_zero, LinearMap.zero_apply, map_zero, castPart_zero]
      · obtain ⟨h1, h2⟩ := not_or.mp hi
        rw [hml h1 h2, hml h1 h2, map_zero, LinearMap.zero_apply, castPart_zero]
  leibniz _ _ := by
    simp only [LinearMap.zero_apply, map_zero, castPart_zero, smul_zero, add_zero]

private def ncAlgU (S : Type u) [CommRing S] {q : ℕ} (hq : 2 ≤ q) :
    (ncDGAlg S hq).part 0 :=
  (ncAlgZeroToProd S q).symm (0, 1)

private def ncAlgY (S : Type u) [CommRing S] {q : ℕ} (hq : 2 ≤ q) :
    (ncDGAlg S hq).part (q : ℤ) :=
  (ncAlgQToS S hq).symm 1

private theorem ncDGAlg_props (S : Type u) [CommRing S] [Nontrivial S] {q : ℕ} (hq : 2 ≤ q) :
    let B := ncDGAlg S hq
    B.SupportedIn 0 (q : ℤ) ∧ B.IsBounded ∧ B.IsDegreewiseFree ∧ B.IsDegreewiseFiniteFree ∧
    B.IsGradedCommutative ∧ B.IsStrictlyCommutative ∧ ¬ B.HasScalarDegreeZero := by
  intro B
  have hq0 : (q : ℤ) ≠ 0 := by omega
  have hsupp : B.SupportedIn 0 (q : ℤ) := fun n hn => by
    have he : ncAlgTag q n = Fin 0 := by unfold ncAlgTag; rw [if_neg (by omega), if_neg (by omega)]
    exact ⟨fun f g => funext fun i => Fin.elim0 (cast he i)⟩
  have hff : B.IsDegreewiseFiniteFree := fun n => by
    by_cases h0 : n = 0
    · subst h0; have e := ncAlgZeroToProd S q
      exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩
    · by_cases hqn : n = (q : ℤ)
      · subst hqn; have e := ncAlgQToS S hq
        exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩
      · have _ : Subsingleton (B.part n) := by
          have he : ncAlgTag q n = Fin 0 := by unfold ncAlgTag; rw [if_neg h0, if_neg hqn]
          exact ⟨fun f g => funext fun i => Fin.elim0 (cast he i)⟩
        exact ⟨Module.Free.of_subsingleton S _, Module.Finite.of_surjective (0 : S →ₗ[S] B.part n)
          (fun x => ⟨0, Subsingleton.elim _ x⟩)⟩
  have hmul_zero_of_ne : ∀ {i j : ℤ}, i ≠ 0 → j ≠ 0 →
      ∀ (a : ncAlgPart S q i) (b : ncAlgPart S q j), ncAlgMul S hq a b = 0 := by
    intro i j hi hj a b; unfold ncAlgMul; rw [dif_neg hi]
    by_cases hiq : i = (q : ℤ)
    · rw [dif_pos hiq, dif_neg hj]; rfl
    · rw [dif_neg hiq]; rfl
  have hsc : B.IsStrictlyCommutative := fun {i j} a b => by
    let a' : ncAlgPart S q i := a; let b' : ncAlgPart S q j := b
    change ncAlgMul S hq b' a' = castPart (add_comm i j) (ncAlgMul S hq a' b')
    by_cases hi : i = 0 ∨ i = (q : ℤ)
    · by_cases hj : j = 0 ∨ j = (q : ℤ)
      · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · unfold ncAlgMul; rw [dif_pos rfl, dif_pos rfl, LinearMap.mk₂_apply, LinearMap.mk₂_apply]
          simp only [castPart_rfl]
          exact congrArg (ncAlgZeroToProd S q).symm (Prod.ext (mul_comm _ _) (by ring))
        · unfold ncAlgMul; rw [dif_neg hq0, dif_pos rfl, dif_pos rfl, LinearMap.mk₂_apply,
            dif_pos rfl, dif_neg hq0, dif_pos rfl, LinearMap.mk₂_apply]
          simp only [castPart_rfl, castPart_trans, mul_comm]
        · unfold ncAlgMul; rw [dif_pos rfl, dif_neg hq0, dif_pos rfl, LinearMap.mk₂_apply,
            dif_neg hq0, dif_pos rfl, dif_pos rfl, LinearMap.mk₂_apply]
          simp only [castPart_rfl, mul_comm]
        · rw [hmul_zero_of_ne hq0 hq0 b' a', hmul_zero_of_ne hq0 hq0 a' b', castPart_zero]
      · obtain ⟨h1, h2⟩ := not_or.mp hj
        have hz1 : ncAlgMul S hq b' a' = 0 := by unfold ncAlgMul; rw [dif_neg h1, dif_neg h2]; rfl
        have hz2 : ncAlgMul S hq a' b' = 0 := by unfold ncAlgMul; split_ifs <;> first | omega | rfl
        rw [hz1, hz2, castPart_zero]
    · obtain ⟨h1, h2⟩ := not_or.mp hi
      have hz1 : ncAlgMul S hq b' a' = 0 := by unfold ncAlgMul; split_ifs <;> first | omega | rfl
      have hz2 : ncAlgMul S hq a' b' = 0 := by unfold ncAlgMul; rw [dif_neg h1, dif_neg h2]; rfl
      rw [hz1, hz2, castPart_zero]
  have hgc : B.IsGradedCommutative := by
    refine ⟨fun {i j} a b => ?_, fun {i} hi a => ?_⟩
    · by_cases hi0 : i = 0
      · subst hi0; simp only [Int.natAbs_zero, zero_mul, pow_zero, one_zsmul]; exact hsc a b
      · by_cases hj0 : j = 0
        · subst hj0; simp only [Int.natAbs_zero, mul_zero, pow_zero, one_zsmul]; exact hsc a b
        · have h1 := hmul_zero_of_ne hj0 hi0 b a
          have h2 := hmul_zero_of_ne hi0 hj0 a b
          change ncAlgMul S hq b a = _ • castPart (P := ncAlgPart S q) _ (ncAlgMul S hq a b)
          rw [h1, h2, castPart_zero]; exact (smul_zero _).symm
    · have hi0 : i ≠ 0 := by rintro rfl; rcases hi with ⟨k, hk⟩; omega
      exact hmul_zero_of_ne hi0 hi0 a a
  have hnconn : ¬ B.HasScalarDegreeZero := fun hc => by
    obtain ⟨s, hs⟩ := hc (ncAlgU S hq)
    have h2 : (ncAlgZeroToProd S q (s • (ncAlgZeroToProd S q).symm (1, 0))).2 =
        (ncAlgZeroToProd S q ((ncAlgZeroToProd S q).symm (0, 1))).2 :=
      congrArg (fun z => (ncAlgZeroToProd S q z).2) hs
    rw [map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h2
    change s * 0 = 1 at h2; rw [mul_zero] at h2; exact zero_ne_one h2
  exact ⟨hsupp, ⟨0, (q : ℤ), hsupp⟩, fun n => (hff n).1, hff, hgc, hsc, hnconn⟩

private def ncModTag (n : ℤ) : Type :=
  if n ≤ -1 then Fin 2 else if n = 0 then Fin 1 else Fin 0

private abbrev ncModPart (S : Type u) (n : ℤ) : Type u :=
  TagMod S (ncModTag n)

private def ncModNegEquiv (S : Type u) [CommRing S] {n : ℤ} (hn : n ≤ -1) :
    ncModPart S n ≃ₗ[S] S × S :=
  have he : ncModTag n = Fin 2 := if_pos hn
  { toFun := fun f => (f (cast he.symm 0), f (cast he.symm 1))
    invFun := fun p i => if (cast he i).1 = 0 then p.1 else p.2
    left_inv := fun f => funext fun i => by
      have h2 : cast he i = 0 ∨ cast he i = 1 := by
        rcases cast he i with ⟨v, hv⟩
        rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases h2 with h | h
      · have hi := tagCast_eq he h; subst hi
        simp only [cast_cast, cast_eq, Fin.val_zero, ↓reduceIte]
      · have hi := tagCast_eq he h; subst hi
        simp only [cast_cast, cast_eq, Fin.val_one, one_ne_zero, ↓reduceIte]
    right_inv := fun _ => by
      simp only [cast_cast, cast_eq, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private def ncModZeroEquiv (S : Type u) [CommRing S] : ncModPart S 0 ≃ₗ[S] S :=
  have he : ncModTag 0 = Fin 1 := by unfold ncModTag; rw [if_neg (by omega), if_pos rfl]
  { toFun := fun f => f (cast he.symm 0)
    invFun := fun s _ => s
    left_inv := fun f => funext fun i => by
      have hi : i = cast he.symm 0 := by
        exact tagCast_eq he (Subsingleton.elim (cast he i) 0)
      rw [hi]
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private def ncShift (S : Type u) [CommRing S] {m n : ℤ} (hm : m ≤ -1) (hn : n ≤ -1) :
    ncModPart S m →ₗ[S] ncModPart S n :=
  (ncModNegEquiv S hn).symm.toLinearMap.comp
    ((LinearMap.inr S S S).comp ((LinearMap.fst S S S).comp (ncModNegEquiv S hm).toLinearMap))

private theorem ncShift_comp_zero (S : Type u) [CommRing S] {k m n : ℤ}
    (hk : k ≤ -1) (hm : m ≤ -1) (hn : n ≤ -1) (v : ncModPart S k) :
    ncShift S hm hn (ncShift S hk hm v) = 0 := by
  simp only [ncShift, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearMap.coe_fst, LinearMap.inr_apply, map_zero]

private def ncModYMap (S : Type u) [CommRing S] {q : ℕ} (hq : 2 ≤ q) (j : ℤ) :
    ncModPart S j →ₗ[S] ncModPart S ((q : ℤ) + j) :=
  if hj0 : j = -(q : ℤ) then
    (castLinear S (ncModPart S) (by omega : (0 : ℤ) = (q : ℤ) + j)).comp
      ((ncModZeroEquiv S).symm.toLinearMap.comp
        ((LinearMap.fst S S S).comp (ncModNegEquiv S (by omega : j ≤ -1)).toLinearMap))
  else if hjn : (q : ℤ) + j ≤ -1 ∧ ((q : ℤ) - 1) ∣ (-j - 1) then
    ncShift S (by omega) hjn.1
  else 0

private theorem ncModYMap_on_shift (S : Type u) [CommRing S] {q : ℕ} (hq : 2 ≤ q) {k j : ℤ}
    (hk : k ≤ -1) (hj : j ≤ -1) (v : ncModPart S k) :
    ncModYMap S hq j (ncShift S hk hj v) = 0 := by
  unfold ncModYMap
  split_ifs with h1 h2
  · simp only [ncShift, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.coe_fst, LinearMap.inr_apply, map_zero]
  · exact ncShift_comp_zero S hk hj h2.1 v
  · rfl

private def ncModAct (S : Type u) [CommRing S] {q : ℕ} (hq : 2 ≤ q) {i j : ℤ} :
    ncAlgPart S q i →ₗ[S] ncModPart S j →ₗ[S] ncModPart S (i + j) :=
  if hi0 : i = 0 then
    { toFun := fun a =>
        let a₀ := ncAlgZeroToProd S q (castPart hi0 a)
        a₀.1 • castLinear S (ncModPart S) (by omega : j = i + j) +
          if hj : j ≤ -1 then a₀.2 • ncShift S hj (by omega) else 0
      map_add' := fun a₁ a₂ => by
        by_cases hj : j ≤ -1
        · simp only [hj, ↓reduceDIte, castPart_add, map_add, Prod.fst_add, Prod.snd_add, add_smul]
          exact add_add_add_comm _ _ _ _
        · simp only [hj, ↓reduceDIte, add_zero, castPart_add, map_add, Prod.fst_add, add_smul]
      map_smul' := fun s a => by
        by_cases hj : j ≤ -1
        · simp only [hj, ↓reduceDIte, castPart_smul, map_smul, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]
        · simp only [hj, ↓reduceDIte, add_zero, castPart_smul, map_smul, Prod.smul_fst,
            smul_eq_mul, RingHom.id_apply, mul_smul] }
  else if hiq : i = (q : ℤ) then
    { toFun := fun a =>
        ncAlgQToS S hq (castPart hiq a) •
          (castLinear S (ncModPart S) (by omega : (q : ℤ) + j = i + j)).comp (ncModYMap S hq j)
      map_add' := fun a₁ a₂ => by simp only [castPart_add, map_add, add_smul]
      map_smul' := fun s a => by
        simp only [castPart_smul, map_smul, smul_eq_mul, RingHom.id_apply, mul_smul] }
  else 0

private def ncLadderMod (S : Type u) [CommRing S] {q : ℕ} (hq : 2 ≤ q) :
    DGModule (ncDGAlg S hq) where
  part := ncModPart S
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  d n := if hn : n ≤ -2 then ncShift S (by omega) (by omega) else 0
  d_sq n v := by
    by_cases hn : n ≤ -2
    · rw [dif_pos hn]
      by_cases hn1 : n + 1 ≤ -2
      · rw [dif_pos hn1]; exact ncShift_comp_zero S _ _ _ v
      · rw [dif_neg hn1, LinearMap.zero_apply]
    · rw [dif_neg hn, LinearMap.zero_apply, map_zero]
  act := ncModAct S hq
  one_act {n} v := by
    change castPart (zero_add n) (ncModAct S hq ((ncAlgZeroToProd S q).symm (1, 0)) v) = v
    unfold ncModAct
    rw [dif_pos rfl]
    by_cases hn : n ≤ -1
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, castPart_rfl, LinearEquiv.apply_symm_apply,
        hn, ↓reduceDIte, one_smul, zero_smul, add_zero, castLinear_apply, castPart_trans]
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, castPart_rfl, LinearEquiv.apply_symm_apply,
        hn, ↓reduceDIte, one_smul, add_zero, castLinear_apply, castPart_trans]
  mul_act {i j k} a b v := by
    change ncModAct S hq (ncAlgMul S hq a b) v =
      castPart (add_assoc i j k).symm (ncModAct S hq a (ncModAct S hq b v))
    have hq0 : (q : ℤ) ≠ 0 := by omega
    have hcast_shift : ∀ {m₁ n₁ m₂ n₂ : ℤ} (em : m₁ = m₂) (en : n₁ = n₂)
        (hm₁ : m₁ ≤ -1) (hn₁ : n₁ ≤ -1) (hm₂ : m₂ ≤ -1) (hn₂ : n₂ ≤ -1) (w : ncModPart S m₁),
        castPart en (ncShift S hm₁ hn₁ w) = ncShift S hm₂ hn₂ (castPart em w) := by
      intro m₁ n₁ m₂ n₂ em en _ _ _ _ w; subst em; subst en; rfl
    have hcast_Y : ∀ {j₁ j₂ : ℤ} (ej : j₁ = j₂) (w : ncModPart S j₁),
        castPart (congrArg ((q : ℤ) + ·) ej) (ncModYMap S hq j₁ w) =
          ncModYMap S hq j₂ (castPart ej w) := by
      intro j₁ j₂ ej w; subst ej; rfl
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hj0 : j = 0
      · subst hj0
        have h00 : (0 : ℤ) + 0 = 0 := rfl
        by_cases hk : k ≤ -1
        · have h0k : (0 : ℤ) + k ≤ -1 := by omega
          have hneg : ∀ {m₁ m₂ : ℤ} (em : m₁ = m₂) (h₁ : m₁ ≤ -1) (h₂ : m₂ ≤ -1)
              (w : ncModPart S m₁), ncModNegEquiv S h₂ (castPart em w) = ncModNegEquiv S h₁ w := by
            intro _ _ em _ _ _; subst em; rfl
          have hact0 : ∀ {m : ℤ} (hm : m ≤ -1) (c : ncAlgPart S q 0) (w : ncModPart S m),
              ncModNegEquiv S (by omega : 0 + m ≤ -1) (ncModAct S hq c w) =
                ((ncAlgZeroToProd S q c).1 * (ncModNegEquiv S hm w).1,
                 (ncAlgZeroToProd S q c).1 * (ncModNegEquiv S hm w).2 +
                   (ncAlgZeroToProd S q c).2 * (ncModNegEquiv S hm w).1) := fun {m} hm c w => by
            simp only [ncModAct, hm, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk, castPart_rfl,
              LinearMap.add_apply, LinearMap.smul_apply, castLinear_apply, map_add, map_smul,
              hneg (zero_add m).symm hm (by omega), ncShift, LinearMap.comp_apply,
              LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.coe_fst,
              LinearMap.inr_apply]
            exact Prod.ext (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero,
              add_zero]) (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul])
          let a' : ncAlgPart S q 0 := a; let b' : ncAlgPart S q 0 := b
          have hmul0 : ncAlgZeroToProd S q (ncAlgMul S hq a' b') =
              ((ncAlgZeroToProd S q a').1 * (ncAlgZeroToProd S q b').1,
               (ncAlgZeroToProd S q a').1 * (ncAlgZeroToProd S q b').2 +
                 (ncAlgZeroToProd S q a').2 * (ncAlgZeroToProd S q b').1) := by
            unfold ncAlgMul; rw [dif_pos rfl, dif_pos rfl, LinearMap.mk₂_apply, castPart_rfl,
              LinearEquiv.apply_symm_apply, castPart_rfl, castPart_rfl]
          apply (ncModNegEquiv S (by omega : 0 + 0 + k ≤ -1)).injective
          change ncModNegEquiv S _ (ncModAct S hq (ncAlgMul S hq a' b') v) =
            ncModNegEquiv S _ (castPart (add_assoc 0 0 k).symm
              (ncModAct S hq a' (ncModAct S hq b' v)))
          rw [hact0 hk, hmul0, hneg (add_assoc 0 0 k).symm (by omega) (by omega),
            hact0 h0k, hact0 hk]
          exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
        · have h0k : ¬ ((0 : ℤ) + k ≤ -1) := by omega
          let a' : ncAlgPart S q 0 := a; let b' : ncAlgPart S q 0 := b
          have hmul1 : (ncAlgZeroToProd S q (ncAlgMul S hq a' b')).1 =
              (ncAlgZeroToProd S q a').1 * (ncAlgZeroToProd S q b').1 := by
            unfold ncAlgMul; rw [dif_pos rfl, dif_pos rfl, LinearMap.mk₂_apply, castPart_rfl,
              LinearEquiv.apply_symm_apply, castPart_rfl, castPart_rfl]
          simp only [ncModAct, h00, hk, h0k, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk,
            castPart_rfl, LinearMap.smul_apply, castLinear_apply, add_zero, castPart_smul,
            castPart_trans, smul_smul]; rw [hmul1]
      · by_cases hjq : j = (q : ℤ)
        · subst hjq
          have hsh0 : ∀ hqk : (q : ℤ) + k ≤ -1,
              ncShift S hqk (by omega : 0 + ((q : ℤ) + k) ≤ -1) (ncModYMap S hq k v) = 0 :=
            fun _ => by
              unfold ncModYMap; rw [dif_neg (by omega)]
              split_ifs <;> simp only [ncShift_comp_zero, LinearMap.zero_apply, map_zero]
          let a' : ncAlgPart S q 0 := a; let b' : ncAlgPart S q (q : ℤ) := b
          have h0q : ncAlgQToS S hq (castPart (zero_add (q : ℤ)) (ncAlgMul S hq a' b')) =
              (ncAlgZeroToProd S q a').1 * ncAlgQToS S hq b' := by
            unfold ncAlgMul; rw [dif_pos rfl, dif_neg hq0, dif_pos rfl, LinearMap.mk₂_apply,
              castPart_trans, castPart_rfl, LinearEquiv.apply_symm_apply, castPart_rfl,
              castPart_rfl]
          by_cases hqk : (q : ℤ) + k ≤ -1
          · simp only [ncModAct, hq0, zero_add, hqk, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk,
              castPart_rfl, castPart_trans, LinearMap.add_apply, LinearMap.smul_apply,
              LinearMap.comp_apply, castLinear_apply, map_smul, hsh0, smul_zero, add_zero,
              castPart_smul, smul_smul]; rw [h0q, mul_comm]
          · simp only [ncModAct, hq0, zero_add, hqk, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk,
              castPart_rfl, castPart_trans, LinearMap.smul_apply, LinearMap.comp_apply,
              castLinear_apply, add_zero, map_smul, castPart_smul, smul_smul]; rw [h0q, mul_comm]
        · have h1 : ncAlgMul S hq a b = 0 := by
            unfold ncAlgMul; rw [dif_pos rfl, dif_neg hj0, dif_neg hjq]; rfl
          have h2 : ncModAct S hq b v = 0 := by unfold ncModAct; rw [dif_neg hj0, dif_neg hjq]; rfl
          rw [h1, h2, map_zero, LinearMap.zero_apply, map_zero, castPart_zero]
    · by_cases hiq : i = (q : ℤ)
      · subst hiq
        by_cases hj0 : j = 0
        · subst hj0
          let a' : ncAlgPart S q (q : ℤ) := a; let b' : ncAlgPart S q 0 := b
          have hq0m : ncAlgQToS S hq (castPart (add_zero (q : ℤ)) (ncAlgMul S hq a' b')) =
              (ncAlgZeroToProd S q b').1 * ncAlgQToS S hq a' := by
            unfold ncAlgMul; rw [dif_neg hq0, dif_pos rfl, dif_pos rfl, LinearMap.mk₂_apply,
              castPart_trans, castPart_rfl, LinearEquiv.apply_symm_apply, castPart_rfl,
              castPart_rfl, mul_comm]
          by_cases hk : k ≤ -1
          · simp only [ncModAct, hq0, add_zero, hk, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk,
              castPart_rfl, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
              castLinear_apply, map_add, map_smul, ncModYMap_on_shift, smul_zero, add_zero,
              castPart_smul, smul_smul]
            rw [show ncAlgQToS S hq (ncAlgMul S hq a b) = _ from hq0m,
              ← hcast_Y (zero_add k).symm v, castPart_trans, castPart_rfl]
          · simp only [ncModAct, hq0, add_zero, hk, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk,
              castPart_rfl, LinearMap.smul_apply, LinearMap.comp_apply, castLinear_apply, add_zero,
              map_smul, castPart_smul, smul_smul]
            rw [show ncAlgQToS S hq (ncAlgMul S hq a b) = _ from hq0m,
              ← hcast_Y (zero_add k).symm v, castPart_trans, castPart_rfl]
        · by_cases hjq : j = (q : ℤ)
          · subst hjq
            have h1 : ncAlgMul S hq a b = 0 := by
              unfold ncAlgMul; rw [dif_neg hq0, dif_pos rfl, dif_neg hq0]; rfl
            have hYY : ncModYMap S hq ((q : ℤ) + k) (ncModYMap S hq k v) = 0 := by
              by_cases hk0 : k = -(q : ℤ)
              · unfold ncModYMap
                rw [dif_pos hk0, dif_neg (by omega), dif_neg (by omega), LinearMap.zero_apply]
              · conv_lhs => arg 2; unfold ncModYMap
                rw [dif_neg hk0]; split_ifs
                · exact ncModYMap_on_shift S hq _ _ v
                · rw [LinearMap.zero_apply, map_zero]
            rw [h1, map_zero, LinearMap.zero_apply]
            simp only [ncModAct, hq0, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk,
              LinearMap.smul_apply, LinearMap.comp_apply, castLinear_apply, castPart_rfl, map_smul,
              hYY, smul_zero, castPart_zero]
          · have h1 : ncAlgMul S hq a b = 0 := by
              unfold ncAlgMul; rw [dif_neg hq0, dif_pos rfl, dif_neg hj0]; rfl
            have h2 : ncModAct S hq b v = 0 := by
              unfold ncModAct; rw [dif_neg hj0, dif_neg hjq]; rfl
            rw [h1, h2, map_zero, LinearMap.zero_apply, map_zero, castPart_zero]
      · have h1 : ncAlgMul S hq a b = 0 := by unfold ncAlgMul; rw [dif_neg hi0, dif_neg hiq]; rfl
        have h2 : ncModAct S hq a (ncModAct S hq b v) = 0 := by
          unfold ncModAct; rw [dif_neg hi0, dif_neg hiq]; rfl
        rw [h1, h2, map_zero, LinearMap.zero_apply, castPart_zero]
  leibniz {i j} a v := by
    have hq0 : (q : ℤ) ≠ 0 := by omega
    have h0act : castPart (add_right_comm i 1 j)
        (ncModAct S hq ((ncDGAlg S hq).d i a) v) = 0 := by
      change castPart _ (ncModAct S hq (0 : ncAlgPart S q (i + 1)) v) = 0
      rw [map_zero, LinearMap.zero_apply, castPart_zero]
    suffices hsuff : (if hn : i + j ≤ -2 then ncShift S (by omega) (by omega) else 0)
        (ncModAct S hq a v) = koszulSign i • castPart (add_assoc i j 1).symm
        (ncModAct S hq a ((if hn : j ≤ -2 then ncShift S (by omega) (by omega) else 0) v)) by
      exact hsuff.trans ((congrArg (· + _) h0act).trans (zero_add _)).symm
    have hcast_shift : ∀ {m₁ n₁ m₂ n₂ : ℤ} (em : m₁ = m₂) (en : n₁ = n₂)
        (hm₁ : m₁ ≤ -1) (hn₁ : n₁ ≤ -1) (hm₂ : m₂ ≤ -1) (hn₂ : n₂ ≤ -1) (w : ncModPart S m₁),
        castPart en (ncShift S hm₁ hn₁ w) = ncShift S hm₂ hn₂ (castPart em w) := by
      intro m₁ n₁ m₂ n₂ em en _ _ _ _ w; subst em; subst en; rfl
    by_cases hi0 : i = 0
    · subst hi0
      rw [koszulSign_zero, one_zsmul]
      simp only [ncModAct, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        LinearMap.smul_apply, castLinear_apply]
      by_cases hj2 : j ≤ -2
      · have h0j2 : (0 : ℤ) + j ≤ -2 := by omega
        have hj1 : j ≤ -1 := by omega
        have hj11 : j + 1 ≤ -1 := by omega
        simp only [hj2, h0j2, hj1, hj11, ↓reduceDIte, LinearMap.smul_apply, map_add,
          map_smul, ncShift_comp_zero, smul_zero, add_zero, castPart_smul, castPart_trans]
        congr 1
        exact (hcast_shift (zero_add j).symm (by omega) _ _ _ _ v).symm
      · have h0j2 : ¬ ((0 : ℤ) + j ≤ -2) := by omega
        simp only [hj2, h0j2, ↓reduceDIte, LinearMap.zero_apply, map_zero, smul_zero, add_zero,
          castPart_zero]
    · by_cases hiq : i = (q : ℤ)
      · subst hiq
        simp only [ncModAct, hq0, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, LinearMap.comp_apply, castLinear_apply, castPart_rfl]
        have hlhs : (if hn : (q : ℤ) + j ≤ -2 then
              ncShift S (by omega : (q : ℤ) + j ≤ -1) (by omega : (q : ℤ) + j + 1 ≤ -1) else 0)
            ((ncAlgQToS S hq a) • ncModYMap S hq j v) = 0 := by
          by_cases hn : (q : ℤ) + j ≤ -2
          · rw [dif_pos hn, map_smul]
            unfold ncModYMap
            rw [dif_neg (by omega)]
            split_ifs
            · rw [ncShift_comp_zero, smul_zero]
            · rw [LinearMap.zero_apply, map_zero, smul_zero]
          · rw [dif_neg hn, LinearMap.zero_apply]
        have hrhs : ncModYMap S hq (j + 1)
            ((if hn : j ≤ -2 then ncShift S (by omega) (by omega) else 0) v) = 0 := by
          by_cases hj : j ≤ -2
          · rw [dif_pos hj]; exact ncModYMap_on_shift S hq _ _ v
          · rw [dif_neg hj, LinearMap.zero_apply, map_zero]
        rw [hlhs, hrhs, smul_zero, castPart_zero, smul_zero]
      · have h0 : ∀ {m : ℤ} (w : ncModPart S m), ncModAct S hq a w = 0 := fun w => by
          unfold ncModAct; rw [dif_neg hi0, dif_neg hiq]; rfl
        rw [h0, h0, map_zero, castPart_zero, smul_zero]

private theorem nc_mul_zero {S : Type u} [CommRing S] {q : ℕ} (hq : 2 ≤ q) :
    (ncDGAlg S hq).mul (ncAlgU S hq) (ncAlgU S hq) = 0 ∧
    (ncDGAlg S hq).mul (ncAlgY S hq) (ncAlgU S hq) = 0 ∧
    (ncDGAlg S hq).mul (ncAlgY S hq) (ncAlgY S hq) = 0 := by
  have hq0 : (q : ℤ) ≠ 0 := by omega
  let u : ncAlgPart S q 0 := (ncAlgZeroToProd S q).symm (0, 1)
  let y : ncAlgPart S q (q : ℤ) := (ncAlgQToS S hq).symm 1
  refine ⟨?_, ?_, ?_⟩
  · change ncAlgMul S hq u u = 0
    unfold ncAlgMul; rw [dif_pos rfl, dif_pos rfl, LinearMap.mk₂_apply]
    simp only [u, castPart_rfl, LinearEquiv.apply_symm_apply, mul_zero, zero_mul, add_zero,
      Prod.mk_zero_zero, map_zero]
  · change ncAlgMul S hq y u = 0
    unfold ncAlgMul; rw [dif_neg hq0, dif_pos rfl, dif_pos rfl, LinearMap.mk₂_apply]
    simp only [y, u, castPart_rfl, LinearEquiv.apply_symm_apply, mul_zero, map_zero]
  · change ncAlgMul S hq y y = 0
    unfold ncAlgMul; rw [dif_neg hq0, dif_pos rfl, dif_neg hq0]; rfl

private theorem ncLadder_d_gt {S : Type u} [CommRing S] {q : ℕ} (hq : 2 ≤ q) {n : ℤ}
    (hn : ¬ n ≤ -2) (v : (ncLadderMod S hq).part n) : (ncLadderMod S hq).d n v = 0 := by
  change (if h : n ≤ -2 then ncShift S (by omega) (by omega) else 0) v = 0; rw [dif_neg hn]; rfl

private theorem ncLadder_d_le {S : Type u} [CommRing S] {q : ℕ} (hq : 2 ≤ q) {n : ℤ}
    (hn : n ≤ -2) (v : (ncLadderMod S hq).part n) :
    (ncLadderMod S hq).d n v = ncShift S (by omega) (by omega) v := by
  change (if h : n ≤ -2 then ncShift S (by omega) (by omega) else 0) v = _; rw [dif_pos hn]

private theorem ncMod_beta_neg {q r j : ℕ} (hq : 2 ≤ q) (hj : j < r - 1) :
    -((r : ℤ) * ((q : ℤ) - 1) * ((0 : ℤ) + 1)) + ((j : ℤ) + 1) * ((q : ℤ) - 1) - 1 ≤ -1 := by
  have h1 := Int.mul_le_mul_of_nonneg_right
    (show (j : ℤ) + 1 - (r : ℤ) ≤ -1 by omega) (show (0 : ℤ) ≤ (q : ℤ) - 1 by omega)
  have h2 : -((r : ℤ) * ((q : ℤ) - 1) * ((0 : ℤ) + 1)) + ((j : ℤ) + 1) * ((q : ℤ) - 1) =
      ((j : ℤ) + 1 - (r : ℤ)) * ((q : ℤ) - 1) := by ring
  omega

private theorem ncLadder_steps (S : Type u) [CommRing S] {q : ℕ} (hq : 2 ≤ q) :
    (∀ {m n : ℤ}, m ≤ -2 → ∀ (hn : n ≤ -1) (hm1 : m ≤ -1) (e : m + 1 = n),
      castPart (P := (ncLadderMod S hq).part) e
        ((ncLadderMod S hq).d m ((ncModNegEquiv S hm1).symm (1, 0))) =
        (ncModNegEquiv S hn).symm (0, 1)) ∧
    (∀ {m : ℤ} (hm : m ≤ -1),
      (ncLadderMod S hq).act (ncAlgU S hq) ((ncModNegEquiv S hm).symm (1, 0)) =
        (ncModNegEquiv S (by omega)).symm (0, 1)) ∧
    (∀ {m : ℤ} (hm : m ≤ -1) (hqm : (q : ℤ) + m ≤ -1), ((q : ℤ) - 1) ∣ (-m - 1) →
      (ncLadderMod S hq).act (ncAlgY S hq) ((ncModNegEquiv S hm).symm (1, 0)) =
        (ncModNegEquiv S hqm).symm (0, 1)) ∧
    (∀ {m : ℤ} (hm : m ≤ -1), m = -(q : ℤ) → ∀ (et : (q : ℤ) + m = 0),
      castPart (P := (ncLadderMod S hq).part) et
        ((ncLadderMod S hq).act (ncAlgY S hq) ((ncModNegEquiv S hm).symm (1, 0))) =
        (ncModZeroEquiv S).symm 1) := by
  have hq0 : (q : ℤ) ≠ 0 := by omega
  have hsh : ∀ {m₁ m₂ : ℤ} (em : m₁ = m₂) (h₁ : m₁ ≤ -1) (h₂ : m₂ ≤ -1) (p : S × S),
      castPart em ((ncModNegEquiv S h₁).symm p) = (ncModNegEquiv S h₂).symm p := by
    intro _ _ em _ _ _; subst em; rfl
  refine ⟨fun {m n} hm hn hm1 e => ?_, fun hm => ?_, fun _ hqm hdvd => ?_, fun _ hmq et => ?_⟩
  · let v0 : (ncLadderMod S hq).part m := (ncModNegEquiv S hm1).symm (1, 0)
    have hd : (ncLadderMod S hq).d m v0 =
        (ncModNegEquiv S (by omega : m + 1 ≤ -1)).symm (0, 1) := by
      rw [ncLadder_d_le hq hm v0]
      change (ncModNegEquiv S (by omega : m + 1 ≤ -1)).symm
        (0, (ncModNegEquiv S hm1 ((ncModNegEquiv S hm1).symm (1, 0))).1) = _
      rw [LinearEquiv.apply_symm_apply]
    exact (congrArg (castPart e) hd).trans (hsh e _ hn (0, 1))
  · change ncModAct S hq (ncAlgU S hq) _ = _
    simp only [ncModAct, ncAlgU, hm, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk, castPart_rfl,
      LinearEquiv.apply_symm_apply, zero_smul, one_smul, zero_add, ncShift, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearMap.coe_fst, LinearMap.inr_apply]
  · change ncModAct S hq (ncAlgY S hq) _ = _
    simp only [ncModAct, ncAlgY, hq0, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk, castPart_rfl,
      LinearEquiv.apply_symm_apply, one_smul, LinearMap.comp_apply, castLinear_apply]
    unfold ncModYMap; rw [dif_neg (by omega), dif_pos ⟨hqm, hdvd⟩]
    simp only [ncShift, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.coe_fst, LinearMap.inr_apply]
  · change castPart et (ncModAct S hq (ncAlgY S hq) _) = _
    simp only [ncModAct, ncAlgY, hq0, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk, castPart_rfl,
      LinearEquiv.apply_symm_apply, one_smul, LinearMap.comp_apply, castLinear_apply]
    unfold ncModYMap; rw [dif_pos hmq]
    simp only [LinearMap.comp_apply, castLinear_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearMap.coe_fst, castPart_trans, castPart_rfl]

private theorem ncLadder_has_masseyChain (S : Type u) [CommRing S] [Nontrivial S] {q r : ℕ}
    (hq : 2 ≤ q) (hr : 2 ≤ r) :
    ∃ ξ η, η ≠ 0 ∧ MasseyChain 0 q (ncAlgU S hq : (ncDGAlg S hq).part (-(0 : ℤ)))
      (ncAlgY S hq) (ncLadderMod S hq) r ξ η := by
  let L := ncLadderMod S hq
  obtain ⟨hd10, hu10, hy10, hytop⟩ := ncLadder_steps S hq
  let zL : L.cocycles (-1) :=
    ⟨(ncModNegEquiv S (by omega)).symm (1, 0), ncLadder_d_gt hq (by omega) _⟩
  let αL : ∀ k : ℕ, L.part (-(((k : ℤ) + 1) * ((0 : ℤ) + 1)) - 1) :=
    fun _ => (ncModNegEquiv S (by omega)).symm (1, 0)
  let βL : ∀ j : ℕ, L.part (-((r : ℤ) * ((q : ℤ) - 1) * ((0 : ℤ) + 1)) +
      ((j : ℤ) + 1) * ((q : ℤ) - 1) - 1) :=
    fun j => if hj : j < r - 1 then (ncModNegEquiv S (ncMod_beta_neg hq hj)).symm (1, 0) else 0
  let z0L : L.cocycles 0 := ⟨(ncModZeroEquiv S).symm 1, ncLadder_d_gt hq (by omega) _⟩
  have hηL_ne : L.cohMk z0L ≠ 0 := fun h0 => by
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
    rw [prevDiff_eq L 0 w, ncLadder_d_gt hq (by omega) w, castPart_zero] at hw
    have h01 : ncModZeroEquiv S 0 = ncModZeroEquiv S ((ncModZeroEquiv S).symm 1) :=
      congrArg (ncModZeroEquiv S) hw
    rw [map_zero, LinearEquiv.apply_symm_apply] at h01; exact zero_ne_one h01
  have hsub : (((r * (q - 1) - 1 : ℕ) : ℤ) + 1) = (r : ℤ) * ((q : ℤ) - 1) := by
    rw [Int.ofNat_sub (Nat.mul_pos (by omega) (by omega)), Nat.cast_mul,
      Int.ofNat_sub (by omega : 1 ≤ q)]; ring
  refine ⟨L.cohMk zL, L.cohMk z0L, hηL_ne, zL, αL, βL, rfl,
    ⟨by ring, (hd10 (by dsimp only; omega) (by omega) _ _).trans (hu10 _).symm⟩,
    fun k _ => ⟨by push_cast; ring,
      (hd10 (by dsimp only; push_cast; omega) (by dsimp only; omega) _ _).trans (hu10 _).symm⟩,
    ⟨by dsimp only; rw [hsub]; push_cast; ring, ?_⟩,
    fun j hj => ⟨by push_cast; ring, ?_⟩, ?_⟩
  · have h0lt : 0 < r - 1 := by omega
    have hβ0 : βL 0 = (ncModNegEquiv S (ncMod_beta_neg hq h0lt)).symm (1, 0) := dif_pos h0lt
    have hdeg0 := ncMod_beta_neg hq h0lt
    have heq0 : -((r : ℤ) * ((q : ℤ) - 1) * ((0 : ℤ) + 1)) +
        (((0 : ℕ) : ℤ) + 1) * ((q : ℤ) - 1) - 1 =
        (q : ℤ) + (-((((r * (q - 1) - 1 : ℕ) : ℤ) + 1) * ((0 : ℤ) + 1)) - 1) - 1 := by
      rw [hsub]; push_cast; ring
    have hqm : (q : ℤ) + (-((((r * (q - 1) - 1 : ℕ) : ℤ) + 1) * ((0 : ℤ) + 1)) - 1) ≤ -1 := by
      have := Int.mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ r by omega)
        (show (0 : ℤ) ≤ (q : ℤ) - 1 by omega)
      rw [hsub]; linarith
    rw [hβ0]; exact (hd10 (by linarith) hqm (ncMod_beta_neg hq h0lt) _).trans
      (hy10 _ hqm ⟨(r : ℤ), by rw [hsub]; ring⟩).symm
  · have hj1 : j + 1 < r - 1 := by omega
    have hj0 : j < r - 1 := by omega
    have hβ1 : βL (j + 1) = (ncModNegEquiv S (ncMod_beta_neg hq hj1)).symm (1, 0) := dif_pos hj1
    have hβ0 : βL j = (ncModNegEquiv S (ncMod_beta_neg hq hj0)).symm (1, 0) := dif_pos hj0
    have hdeg1 := ncMod_beta_neg hq hj1
    have heq1 : -((r : ℤ) * ((q : ℤ) - 1) * ((0 : ℤ) + 1)) +
        (((j + 1 : ℕ) : ℤ) + 1) * ((q : ℤ) - 1) - 1 =
        (q : ℤ) + (-((r : ℤ) * ((q : ℤ) - 1) * ((0 : ℤ) + 1)) +
          ((j : ℤ) + 1) * ((q : ℤ) - 1) - 1) - 1 := by push_cast; ring
    have hqm : (q : ℤ) + (-((r : ℤ) * ((q : ℤ) - 1) * ((0 : ℤ) + 1)) +
        ((j : ℤ) + 1) * ((q : ℤ) - 1) - 1) ≤ -1 := by
      have := Int.mul_le_mul_of_nonneg_right (show (j : ℤ) + 2 - (r : ℤ) ≤ -1 by omega)
        (show (0 : ℤ) ≤ (q : ℤ) - 1 by omega)
      linarith
    rw [hβ1, hβ0]; exact (hd10 (by linarith) hqm (ncMod_beta_neg hq hj1) _).trans
      (hy10 _ hqm ⟨(r : ℤ) - ((j : ℤ) + 1), by ring⟩).symm
  · have hr2 : r * (0 + 1) - 2 = r - 2 := by omega
    have hlt2 : r * (0 + 1) - 2 < r - 1 := by omega
    have et : (q : ℤ) + (-((r : ℤ) * ((q : ℤ) - 1) * ((0 : ℤ) + 1)) +
        (((r * (0 + 1) - 2 : ℕ) : ℤ) + 1) * ((q : ℤ) - 1) - 1) = 0 := by
      rw [hr2, Int.ofNat_sub hr]; push_cast; ring
    have hβt : βL (r * (0 + 1) - 2) =
        (ncModNegEquiv S (ncMod_beta_neg hq hlt2)).symm (1, 0) := dif_pos hlt2
    have htop_eq :
        castPart (P := L.part) et (L.act (ncAlgY S hq) (βL (r * (0 + 1) - 2))) = z0L.1 := by
      rw [hβt]; exact hytop (ncMod_beta_neg hq hlt2) (by omega) et
    exact ⟨et, htop_eq.symm ▸ z0L.2, (cohMk_eq_iff L _ z0L).mpr (by
      change castPart et _ - z0L.1 ∈ L.coboundaries 0; rw [htop_eq, sub_self]; exact zero_mem _)⟩

private theorem no_boundedBelow_of_masseyChain {S : Type u} [CommRing S] {A : DGAlgebra S}
    {p q : ℕ} (hq : 2 ≤ q) {x : A.part (-(p : ℤ))} {y : A.part (q : ℤ)}
    (hdx : A.d (-(p : ℤ)) x = 0) (hdy : A.d (q : ℤ) y = 0)
    (hxx : A.mul x x = 0) (hyx : A.mul y x = 0) (hyy : A.mul y y = 0)
    {L N : DGModule A} {lo : ℤ} (hlo : ∀ n : ℤ, n < lo → Subsingleton (N.part n))
    (hder : DerivedIso L N) (htwo : HasTwoTermCohomology L)
    {r : ℕ} (hr_ge : max 1 (Int.toNat (-lo) + 1) ≤ r) (hrt : 2 ≤ r * (p + 1))
    (hex : ∃ ξ η, η ≠ 0 ∧ MasseyChain p q x y L r ξ η) : False := by
  have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hr_ge
  let Pmc : DGModule A → Prop := fun X =>
    HasTwoTermCohomology X ∧ ∃ ξ η, η ≠ 0 ∧ MasseyChain p q x y X r ξ η
  have hqiso : ∀ {X Y : DGModule A} (φ : DGHom X Y), φ.IsQuasiIso → (Pmc X ↔ Pmc Y) :=
    fun {X Y} φ hφ =>
    ⟨fun ⟨hX, ξ, η, hη, hc⟩ =>
      have hY : HasTwoTermCohomology Y := fun n h1 h0 => ⟨fun a b => by
        obtain ⟨x₁, rfl⟩ := (hφ n).2 a; obtain ⟨x₂, rfl⟩ := (hφ n).2 b
        exact congrArg _ (@Subsingleton.elim _ (hX n h1 h0) x₁ x₂)⟩
      ⟨hY, φ.cohomologyMap (-1) ξ, φ.cohomologyMap 0 η,
        fun h0 => hη ((hφ 0).1 (h0.trans (map_zero _).symm)),
        (masseyChain_quasiIso_iff hq hdx hdy hxx hyx hyy hY hφ hr1 hrt ξ η).mp hc⟩,
     fun ⟨hY, ξ, η, hη, hc⟩ => by
      obtain ⟨ξ', rfl⟩ := (hφ (-1)).2 ξ; obtain ⟨η', rfl⟩ := (hφ 0).2 η
      exact ⟨fun n h1 h0 => ⟨fun _ _ => (hφ n).1 (@Subsingleton.elim _ (hY n h1 h0) _ _)⟩,
        ξ', η', fun h0 => hη (by rw [h0, map_zero]),
        (masseyChain_quasiIso_iff hq hdx hdy hxx hyx hyy hY hφ hr1 hrt ξ' η').mpr hc⟩⟩
  have hiff : ∀ {X Y : DGModule A}, DerivedIso X Y → (Pmc X ↔ Pmc Y) := fun h => by
    induction h with
    | rel _ _ h => rcases h with ⟨φ, hφ⟩; exact hqiso φ hφ
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨hNtwo, _, ηN, hηN, hrelN⟩ := (hiff hder).mp ⟨htwo, hex⟩
  exact hηN (masseyChain_eq_zero_of_isBoundedBelow hq hdx hdy hxx hyx hyy
    hNtwo hlo hr_ge hrt hrelN)

private theorem ncLadder_no_boundedBelow (S : Type u) [CommRing S] [Nontrivial S] {q : ℕ}
    (hq : 2 ≤ q) (htwo : HasTwoTermCohomology (ncLadderMod S hq)) :
    ¬ ∃ N : DGModule (ncDGAlg S hq), N.IsBoundedBelow ∧ DerivedIso (ncLadderMod S hq) N := by
  rintro ⟨N, ⟨lo, hlo⟩, hder⟩
  obtain ⟨huu, hyu, hyy⟩ := nc_mul_zero (S := S) hq
  exact no_boundedBelow_of_masseyChain (p := 0) (q := q) hq rfl rfl huu hyu hyy hlo hder htwo
    (max_le (le_trans (by omega) (le_max_left 2 _))
      (by have := le_max_right 2 (Int.toNat (-lo) + 2); omega))
    (by have := le_max_left 2 (Int.toNat (-lo) + 2); omega)
    (ncLadder_has_masseyChain S hq (le_max_left 2 (Int.toNat (-lo) + 2)))

/-- **Theorem 5.1 (Sharpness of degree-zero connectivity `A^0 ≅ S` for every `q ≥ 2`).** For every
nontrivial commutative ring `S : Type u` and every `q ≥ 2`, there exist a cohomological
dg-`S`-algebra `B` concentrated in `[0, q]` (with zero differential, degreewise finitely generated
`S`-free of total `S`-rank `3` with `B^0 ≃ S²` and `B^q ≃ S`, strictly graded-commutative and
strictly commutative, and non-connected `¬ B.HasScalarDegreeZero`) and a left dg-`B`-module `L`
bounded above at `0`, degreewise finitely generated `S`-free of `S`-rank at most `2` in every
degree, and with bounded cohomology concentrated in `{-1, 0}` (`H^0(L) ≃ₗ[S] S`,
`H^{-1}(L) ≃ₗ[S] S`), such that `L` admits no bounded-below (and hence no bounded) derived model
`N` in `D(B)`. -/
theorem nonconnected_nonneg_no_boundedBelow_derivedModel (S : Type u) [CommRing S] [Nontrivial S]
    {q : ℕ} (hq : 2 ≤ q) :
    ∃ (B : DGAlgebra S) (L : DGModule B),
      B.SupportedIn 0 (q : ℤ) ∧ B.IsBounded ∧ B.IsDegreewiseFree ∧ B.IsDegreewiseFiniteFree ∧
      B.IsGradedCommutative ∧ B.IsStrictlyCommutative ∧ ¬ B.HasScalarDegreeZero ∧
      L.IsBoundedAbove ∧ L.HasDegreewiseRankLE 2 ∧ L.IsDegreewiseFree ∧
      L.IsDegreewiseFiniteFree ∧ L.HasBoundedCohomology ∧
      Nonempty (L.cohomology 0 ≃ₗ[S] S) ∧ Nonempty (L.cohomology (-1) ≃ₗ[S] S) ∧
      ¬ ∃ N : DGModule B, N.IsBoundedBelow ∧ DerivedIso L N := by
  let B := ncDGAlg S hq
  let L := ncLadderMod S hq
  obtain ⟨hsB, hbB, hfB, hffB, hgcB, hscB, hncB⟩ := ncDGAlg_props S hq
  have hbaL : L.IsBoundedAbove := ⟨0, fun n hn => by
    have he : ncModTag n = Fin 0 := by unfold ncModTag; rw [if_neg (by omega), if_neg (by omega)]
    exact ⟨fun f g => funext fun i => Fin.elim0 (cast he i)⟩⟩
  have hrkL : L.HasDegreewiseRankLE 2 := fun n => by
    by_cases hn : n ≤ -1
    · refine ⟨2, le_rfl, ⟨(ncModNegEquiv S hn).trans
        { toFun := fun p i => if i.1 = 0 then p.1 else p.2
          invFun := fun f => (f 0, f 1)
          left_inv := fun _ => rfl
          right_inv := fun f => funext fun i => by fin_cases i <;> rfl
          map_add' := fun _ _ => funext fun i => by fin_cases i <;> rfl
          map_smul' := fun _ _ => funext fun i => by fin_cases i <;> rfl }⟩⟩
    · by_cases h0 : n = 0
      · subst h0
        refine ⟨1, by omega, ⟨(ncModZeroEquiv S).trans
          { toFun := fun s _ => s
            invFun := fun f => f 0
            left_inv := fun _ => rfl
            right_inv := fun f => funext fun i => by rw [Subsingleton.elim i 0]
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }⟩⟩
      · have _ : Subsingleton (L.part n) := by
          have he : ncModTag n = Fin 0 := by
            unfold ncModTag; rw [if_neg (by omega), if_neg (by omega)]
          exact ⟨fun f g => funext fun i => Fin.elim0 (cast he i)⟩
        exact ⟨0, by omega, ⟨LinearEquiv.ofBijective 0
          ⟨fun _ _ _ => Subsingleton.elim _ _, fun f => ⟨0, funext fun i => Fin.elim0 i⟩⟩⟩⟩
  have hffL : L.IsDegreewiseFiniteFree := fun n => by
    obtain ⟨k, _, ⟨e⟩⟩ := hrkL n
    exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩
  have htwo : HasTwoTermCohomology L := fun n hn1 hn0 =>
    (cohomology_subsingleton_iff L n).mpr fun x hdx => by
      by_cases hpos : 0 < n
      · have hs : Subsingleton (L.part n) := by
          have he : ncModTag n = Fin 0 := by
            unfold ncModTag; rw [if_neg (by omega), if_neg (by omega)]
          exact ⟨fun f g => funext fun i => Fin.elim0 (cast he i)⟩
        exact ⟨0, by rw [map_zero]; exact @Subsingleton.elim _ hs 0 x⟩
      · have hn2 : n ≤ -2 := by omega
        have hn1' : n ≤ -1 := by omega
        have hfst0 : (ncModNegEquiv S hn1' x).1 = 0 := by
          have hd0 : ncShift S hn1' (by omega : n + 1 ≤ -1) x = 0 := by
            dsimp only [L, ncLadderMod] at hdx; rwa [dif_pos hn2] at hdx
          have h2 : (ncModNegEquiv S (by omega : n + 1 ≤ -1)
              (ncShift S hn1' (by omega) x)).2 = 0 := by rw [hd0, map_zero]; rfl
          change (ncModNegEquiv S (by omega : n + 1 ≤ -1)
            ((ncModNegEquiv S (by omega : n + 1 ≤ -1)).symm
              (0, (ncModNegEquiv S hn1' x).1))).2 = 0 at h2
          rwa [LinearEquiv.apply_symm_apply] at h2
        let s := (ncModNegEquiv S hn1' x).2
        refine ⟨(ncModNegEquiv S (by omega : n - 1 ≤ -1)).symm (s, 0), ?_⟩
        dsimp only [DGModule.prevDiff, LinearMap.comp_apply]; rw [castLinear_apply]
        change castPart (sub_add_cancel n 1)
          ((if h : n - 1 ≤ -2 then ncShift S _ _ else 0) _) = x
        rw [dif_pos (by omega : n - 1 ≤ -2)]
        have hsh : ∀ (m₁ m₂ : ℤ) (em : m₁ = m₂) (h₁ : m₁ ≤ -1) (h₂ : m₂ ≤ -1) (p : S × S),
            castPart em ((ncModNegEquiv S h₁).symm p) = (ncModNegEquiv S h₂).symm p := by
          intro m₁ m₂ em _ _ _; subst em; rfl
        apply (ncModNegEquiv S hn1').injective
        simp only [ncShift, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply, LinearMap.coe_fst, LinearMap.inr_apply]
        rw [hsh _ _ (sub_add_cancel n 1) _ hn1', LinearEquiv.apply_symm_apply]
        exact Prod.ext hfst0.symm rfl
  have hH0 : Nonempty (L.cohomology 0 ≃ₗ[S] S) := by
    let α : L.cocycles 0 →ₗ[S] S := (ncModZeroEquiv S).toLinearMap.comp (L.cocycles 0).subtype
    have hker : LinearMap.ker α = (L.coboundaries 0).comap (L.cocycles 0).subtype := by
      ext z
      change ncModZeroEquiv S z.1 = 0 ↔ z.1 ∈ L.coboundaries 0
      refine ⟨fun h0 => ?_, ?_⟩
      · rw [(ncModZeroEquiv S).injective (h0.trans (map_zero _).symm)]; exact zero_mem _
      rintro ⟨w, hw⟩
      rw [prevDiff_eq L 0 w, ncLadder_d_gt hq (by omega) w, castPart_zero] at hw
      exact hw ▸ (ncModZeroEquiv S).map_zero
    have hsurj : Function.Surjective α := fun s =>
      ⟨⟨(ncModZeroEquiv S).symm s, ncLadder_d_gt hq (by omega) _⟩,
       (ncModZeroEquiv S).apply_symm_apply s⟩
    exact ⟨LinearEquiv.ofBijective (Submodule.liftQ _ α hker.symm.le)
      ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ α hker.symm.le hker.le),
       by rwa [← LinearMap.range_eq_top, Submodule.range_liftQ, LinearMap.range_eq_top]⟩⟩
  have hHm1 : Nonempty (L.cohomology (-1) ≃ₗ[S] S) := by
    have hm1 : (-1 : ℤ) ≤ -1 := le_rfl
    let α : L.cocycles (-1) →ₗ[S] S :=
      (LinearMap.fst S S S).comp ((ncModNegEquiv S hm1).toLinearMap.comp (L.cocycles (-1)).subtype)
    have hsh : ∀ (m₁ m₂ : ℤ) (em : m₁ = m₂) (h₁ : m₁ ≤ -1) (h₂ : m₂ ≤ -1) (p : S × S),
        castPart em ((ncModNegEquiv S h₁).symm p) = (ncModNegEquiv S h₂).symm p := by
      intro _ _ em _ _ _; subst em; rfl
    have hker : LinearMap.ker α = (L.coboundaries (-1)).comap (L.cocycles (-1)).subtype := by
      ext z; change (ncModNegEquiv S hm1 z.1).1 = 0 ↔ z.1 ∈ L.coboundaries (-1)
      refine ⟨fun h0 => ?_, ?_⟩
      · let wm : L.part ((-1 : ℤ) - 1) :=
          (ncModNegEquiv S (by omega : (-1 : ℤ) - 1 ≤ -1)).symm ((ncModNegEquiv S hm1 z.1).2, 0)
        refine ⟨wm, (ncModNegEquiv S hm1).injective ?_⟩
        rw [prevDiff_eq L (-1) wm, ncLadder_d_le hq (by omega) wm]
        change ncModNegEquiv S hm1 (castPart (sub_add_cancel (-1) 1)
          ((ncModNegEquiv S (by omega)).symm
            (0, (ncModNegEquiv S (by omega) ((ncModNegEquiv S (by omega)).symm
              ((ncModNegEquiv S hm1 z.1).2, 0))).1))) = _
        rw [LinearEquiv.apply_symm_apply, hsh _ _ (sub_add_cancel (-1) 1) _ hm1,
          LinearEquiv.apply_symm_apply]
        exact Prod.ext h0.symm rfl
      · rintro ⟨w, hw⟩
        rw [prevDiff_eq L (-1) w, ncLadder_d_le hq (by omega) w] at hw; rw [← hw]
        change (ncModNegEquiv S hm1 (castPart (sub_add_cancel (-1) 1)
          ((ncModNegEquiv S (by omega)).symm (0, (ncModNegEquiv S (by omega) w).1)))).1 = 0
        rw [hsh _ _ (sub_add_cancel (-1) 1) _ hm1, LinearEquiv.apply_symm_apply]
    have hsurj : Function.Surjective α := fun s =>
      ⟨⟨(ncModNegEquiv S hm1).symm (s, 0), ncLadder_d_gt hq (by omega) _⟩,
       by change (ncModNegEquiv S hm1 ((ncModNegEquiv S hm1).symm (s, 0))).1 = s
          rw [LinearEquiv.apply_symm_apply]⟩
    exact ⟨LinearEquiv.ofBijective (Submodule.liftQ _ α hker.symm.le)
      ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ α hker.symm.le hker.le),
       by rwa [← LinearMap.range_eq_top, Submodule.range_liftQ, LinearMap.range_eq_top]⟩⟩
  exact ⟨B, L, hsB, hbB, hfB, hffB, hgcB, hscB, hncB, hbaL, hrkL, fun n => (hffL n).1, hffL,
    ⟨-1, 0, fun n hn => htwo n (by omega) (by omega)⟩, hH0, hHm1,
    ncLadder_no_boundedBelow S hq htwo⟩

end NonconnectedSharpness

section NonregularSharpness

private def baseAlgTag (n : ℤ) : Type :=
  if n = 0 then Fin 1 else Fin 0

private abbrev baseAlgPart (R : Type u) (n : ℤ) : Type u :=
  TagMod R (baseAlgTag n)

private def baseAlgZeroEquiv (R : Type u) [CommRing R] : baseAlgPart R 0 ≃ₗ[R] R :=
  have he : baseAlgTag 0 = Fin 1 := if_pos rfl
  { toFun := fun f => f (cast he.symm 0)
    invFun := fun r _ => r
    left_inv := fun f => funext fun i => by
      have hi : i = cast he.symm 0 := by
        exact tagCast_eq he (Subsingleton.elim (cast he i) 0)
      rw [hi]
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private def baseDGAlg (R : Type u) [CommRing R] : DGAlgebra R where
  part := baseAlgPart R
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  d _ := 0
  d_sq _ _ := rfl
  one := (baseAlgZeroEquiv R).symm 1
  d_one := rfl
  mul {i j} :=
    if hi : i = 0 then
      if hj : j = 0 then
        { toFun := fun a =>
            { toFun := fun b =>
                castPart (P := baseAlgPart R) (by omega : (0 : ℤ) = i + j)
                  ((baseAlgZeroEquiv R).symm
                    (baseAlgZeroEquiv R (castPart hi a) * baseAlgZeroEquiv R (castPart hj b)))
              map_add' := fun _ _ => by simp only [castPart_add, map_add, mul_add]
              map_smul' := fun s _ => by
                simp only [castPart_smul, map_smul, smul_eq_mul, RingHom.id_apply]
                rw [← castPart_smul, ← map_smul]
                exact congrArg (fun t => castPart _ ((baseAlgZeroEquiv R).symm t)) (by ring) }
          map_add' := fun _ _ => LinearMap.ext fun _ => by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, castPart_add, map_add,
              add_mul]
          map_smul' := fun _ _ => LinearMap.ext fun _ => by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, castPart_smul,
              map_smul, smul_eq_mul, RingHom.id_apply]
            rw [← castPart_smul, ← map_smul]
            exact congrArg (fun t => castPart _ ((baseAlgZeroEquiv R).symm t)) (by ring) }
      else 0
    else 0
  one_mul {n} a := by
    by_cases hn : n = 0
    · subst hn; simp only [↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk, castPart_rfl,
        LinearEquiv.apply_symm_apply, one_mul, LinearEquiv.symm_apply_apply]
    · have hs : Subsingleton (baseAlgPart R n) := by
        have he : baseAlgTag n = Fin 0 := if_neg hn
        exact ⟨fun f g => funext fun i => Fin.elim0 (cast he i)⟩
      exact @Subsingleton.elim _ hs _ _
  mul_one {n} a := by
    by_cases hn : n = 0
    · subst hn; simp only [↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk, castPart_rfl,
        LinearEquiv.apply_symm_apply, mul_one, LinearEquiv.symm_apply_apply]
    · have hs : Subsingleton (baseAlgPart R n) := by
        have he : baseAlgTag n = Fin 0 := if_neg hn
        exact ⟨fun f g => funext fun i => Fin.elim0 (cast he i)⟩
      exact @Subsingleton.elim _ hs _ _
  mul_assoc {i j k} a b c := by
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj
        by_cases hk : k = 0
        · subst hk; simp only [zero_add, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk,
            castPart_rfl, LinearEquiv.apply_symm_apply, mul_assoc]
        · simp only [zero_add, hk, ↓reduceDIte, LinearMap.zero_apply, map_zero, castPart_zero]
      · have h0j : (0 : ℤ) + j ≠ 0 := by omega
        simp only [hj, h0j, ↓reduceDIte, LinearMap.zero_apply, map_zero, castPart_zero]
    · simp only [hi, ↓reduceDIte, LinearMap.zero_apply, map_zero, castPart_zero]
  leibniz _ _ := by simp only [LinearMap.zero_apply, map_zero, castPart_zero, smul_zero, add_zero]

private def perModTag (n : ℤ) : Type :=
  if n ≤ 0 then Fin 1 else Fin 0

private abbrev perModPart (R : Type u) (n : ℤ) : Type u :=
  TagMod R (perModTag n)

private def perModEquiv (R : Type u) [CommRing R] {n : ℤ} (hn : n ≤ 0) :
    perModPart R n ≃ₗ[R] R :=
  have he : perModTag n = Fin 1 := if_pos hn
  { toFun := fun f => f (cast he.symm 0)
    invFun := fun r _ => r
    left_inv := fun f => funext fun i => by
      have hi : i = cast he.symm 0 := by
        exact tagCast_eq he (Subsingleton.elim (cast he i) 0)
      rw [hi]
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private def perModAct (R : Type u) [CommRing R] {i j : ℤ} :
    baseAlgPart R i →ₗ[R] perModPart R j →ₗ[R] perModPart R (i + j) :=
  if hi : i = 0 then
    { toFun := fun a => baseAlgZeroEquiv R (castPart hi a) •
        castLinear R (perModPart R) (by omega : j = i + j)
      map_add' := fun _ _ => by simp only [castPart_add, map_add, add_smul]
      map_smul' := fun _ _ => by
        simp only [castPart_smul, map_smul, smul_eq_mul, RingHom.id_apply, mul_smul] }
  else 0

private def periodicMod {R : Type u} [CommRing R] (u : R) (hu : u * u = 0) :
    DGModule (baseDGAlg R) where
  part := perModPart R
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  d n := if hn : n ≤ -1 then
    u • ((perModEquiv R (by omega : n + 1 ≤ 0)).symm.toLinearMap.comp
      (perModEquiv R (by omega : n ≤ 0)).toLinearMap) else 0
  d_sq n m := by
    by_cases hn : n ≤ -1
    · rw [dif_pos hn]
      by_cases hn1 : n + 1 ≤ -1
      · rw [dif_pos hn1]; simp only [LinearMap.smul_apply, LinearMap.comp_apply,
          LinearEquiv.coe_coe, map_smul, LinearEquiv.apply_symm_apply, smul_smul, hu, zero_smul]
      · rw [dif_neg hn1, LinearMap.zero_apply]
    · rw [dif_neg hn, LinearMap.zero_apply, map_zero]
  act := perModAct R
  one_act {n} m := by
    change castPart (zero_add n) (perModAct R ((baseAlgZeroEquiv R).symm 1) m) = m
    unfold perModAct; rw [dif_pos rfl]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, castPart_rfl, LinearEquiv.apply_symm_apply,
      castLinear_apply, one_smul, castPart_trans]
  mul_act {i j k} a b m := by
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj
        change perModAct R ((baseAlgZeroEquiv R).symm
            (baseAlgZeroEquiv R a * baseAlgZeroEquiv R b)) m =
          castPart (add_assoc 0 0 k).symm (perModAct R a (perModAct R b m))
        simp only [perModAct, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk, castPart_rfl,
          LinearEquiv.apply_symm_apply, LinearMap.smul_apply, castLinear_apply, map_smul,
          castPart_smul, castPart_trans, smul_smul, mul_comm]
      · have hab : (baseDGAlg R).mul a b = 0 := by
          dsimp only [baseDGAlg]; rw [dif_pos rfl, dif_neg hj]; rfl
        have hbm : perModAct R b m = 0 := by unfold perModAct; rw [dif_neg hj]; rfl
        have h0m : perModAct R (0 : baseAlgPart R (0 + j)) m = 0 := by
          rw [map_zero, LinearMap.zero_apply]
        have hl : perModAct R ((baseDGAlg R).mul a b) m = 0 :=
          (congrArg (fun z => perModAct R z m) hab).trans h0m
        have hr : castPart (add_assoc 0 j k).symm (perModAct R a (perModAct R b m)) = 0 := by
          rw [hbm, map_zero, castPart_zero]
        exact hl.trans hr.symm
    · have hab : (baseDGAlg R).mul a b = 0 := by dsimp only [baseDGAlg]; rw [dif_neg hi]; rfl
      have ham : perModAct R a (perModAct R b m) = 0 := by unfold perModAct; rw [dif_neg hi]; rfl
      have h0m : perModAct R (0 : baseAlgPart R (i + j)) m = 0 := by
        rw [map_zero, LinearMap.zero_apply]
      have hr : castPart (add_assoc i j k).symm (perModAct R a (perModAct R b m)) = 0 := by
        rw [ham, castPart_zero]
      exact ((congrArg (fun z => perModAct R z m) hab).trans h0m).trans hr.symm
  leibniz {i j} a m := by
    have h0 : castPart (add_right_comm i 1 j) (perModAct R ((baseDGAlg R).d i a) m) = 0 := by
      change castPart _ (perModAct R (0 : baseAlgPart R (i + 1)) m) = 0
      rw [map_zero, LinearMap.zero_apply, castPart_zero]
    suffices hs : (if h : i + j ≤ -1 then
        u • ((perModEquiv R (by omega : i + j + 1 ≤ 0)).symm.toLinearMap.comp
          (perModEquiv R (by omega : i + j ≤ 0)).toLinearMap) else 0) (perModAct R a m) =
        koszulSign i • castPart (add_assoc i j 1).symm (perModAct R a
          ((if h : j ≤ -1 then
            u • ((perModEquiv R (by omega : j + 1 ≤ 0)).symm.toLinearMap.comp
              (perModEquiv R (by omega : j ≤ 0)).toLinearMap) else 0) m)) by
      exact hs.trans ((congrArg (· + _) h0).trans (zero_add _)).symm
    by_cases hi : i = 0
    · subst hi; rw [koszulSign_zero, one_zsmul]
      simp only [perModAct, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
        castLinear_apply, map_smul, castPart_smul, castPart_rfl]
      congr 1
      have hdcast : ∀ (j₁ j₂ : ℤ) (ej : j₁ = j₂) (x : perModPart R j₁),
          (if h : j₂ ≤ -1 then u • ((perModEquiv R (by omega : j₂ + 1 ≤ 0)).symm.toLinearMap.comp
            (perModEquiv R (by omega : j₂ ≤ 0)).toLinearMap) else 0) (castPart ej x) =
          castPart (congrArg (· + 1) ej)
            ((if h : j₁ ≤ -1 then
              u • ((perModEquiv R (by omega : j₁ + 1 ≤ 0)).symm.toLinearMap.comp
                (perModEquiv R (by omega : j₁ ≤ 0)).toLinearMap) else 0) x) := by
        intro j₁ j₂ ej x; subst ej; rfl
      rw [hdcast j (0 + j) (zero_add j).symm m, castPart_trans]
    · have h0a : ∀ {k : ℤ} (w : perModPart R k), perModAct R a w = 0 := fun w => by
        unfold perModAct; rw [dif_neg hi]; rfl
      rw [h0a, h0a, map_zero, castPart_zero, smul_zero]

private theorem dualNum_ker_eq_range (K : Type u) [Field K] :
    let R : Type u := Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ 2}
    let u : R :=
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ 2}) Polynomial.X
    u ≠ 0 ∧ u * u = 0 ∧
    (∀ r : R, u * r = 0 ↔ ∃ s : R, r = u * s) ∧
    (∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P] (x : P),
      u • x = 0 → ∃ y : P, x = u • y) := by
  intro R u
  let I : Ideal (Polynomial K) := Ideal.span {Polynomial.X ^ 2}
  let q : Polynomial K →+* R := Ideal.Quotient.mk I
  have hu_ne : u ≠ 0 := fun h0 => by
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hdeg := congrArg Polynomial.natDegree hg
    by_cases hg0 : g = 0
    · rw [hg0, mul_zero] at hg; exact Polynomial.X_ne_zero hg
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hg0,
        Polynomial.natDegree_X_pow] at hdeg
      omega
  have hu_sq : u * u = 0 := by
    change q Polynomial.X * q Polynomial.X = 0
    rw [← map_mul, ← pow_two]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hker : ∀ r : R, u * r = 0 ↔ ∃ s : R, r = u * s := fun r => by
    constructor
    · intro h0
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
      change q Polynomial.X * q f = 0 at h0
      rw [← map_mul] at h0
      obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      have hmul : Polynomial.X * f = Polynomial.X * (Polynomial.X * g) := by
        rw [← mul_assoc, ← pow_two]; exact hg
      have hf : f = Polynomial.X * g := mul_left_cancel₀ Polynomial.X_ne_zero hmul
      exact ⟨q g, by change q f = q Polynomial.X * q g; rw [hf, map_mul]⟩
    · rintro ⟨s, rfl⟩; rw [← mul_assoc, hu_sq, zero_mul]
  have hproj : ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P] (x : P),
      u • x = 0 → ∃ y : P, x = u • y := fun P _ _ _ x hx => by
    let π : (P →₀ R) →ₗ[R] P := Finsupp.linearCombination R id
    obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id
      (fun z => ⟨Finsupp.single z 1, by simp only [π, Finsupp.linearCombination_single, id_eq,
        one_smul]⟩)
    let v : P →₀ R := σ x
    have huv : u • v = 0 := by rw [← map_smul, hx, map_zero]
    have hlift : ∀ z : P, ∃ s : R, v z = u * s ∧ (v z = 0 → s = 0) := fun z => by
      by_cases hz : v z = 0
      · exact ⟨0, by rw [hz, mul_zero], fun _ => rfl⟩
      · have h0 : u * v z = 0 := by
          have := congrArg (fun f : P →₀ R => f z) huv; exact this
        obtain ⟨s, hs⟩ := (hker (v z)).mp h0
        exact ⟨s, hs, fun h => False.elim (hz h)⟩
    choose s hs hs0 using hlift
    let w : P →₀ R := Finsupp.onFinset v.support s
      (fun z hz => Finsupp.mem_support_iff.mpr fun hv0 => hz (hs0 z hv0))
    have hvw : v = u • w := Finsupp.ext fun z => hs z
    refine ⟨π w, ?_⟩
    rw [← map_smul, ← hvw]
    exact (LinearMap.congr_fun hσ x).symm
  exact ⟨hu_ne, hu_sq, hker, hproj⟩

/-- **Theorem 5.2 (Sharpness of regularity of the local Noetherian base ring `S` for bounded
`S`-free derived models, even for `A = S` in `[0, 0]`).** For every field `K : Type u`, there
exist a commutative local Noetherian ring `R : Type u` with `¬ IsRegularLocalRing R` (namely the
Artinian ring of dual numbers `R = K[X] / (X²)`), a cohomological dg-`R`-algebra `A` supported in
`[0, 0]` (`A^0 = R`, `d_A = 0`, connected, bounded, degreewise finitely generated `R`-free, and
strictly graded-commutative), and a left dg-`A`-module `P` bounded above at `0`, degreewise
finitely generated `R`-free of `R`-rank at most `1`, with bounded cohomology concentrated in degree
`0` (and admitting a bounded derived model supported in `[0, 0]` by Theorem 3.1), such that `P`
admits no bounded degreewise `R`-projective — and in particular no bounded degreewise `R`-free —
derived model `N` in `D(A)`. -/
theorem nonregular_local_base_no_bounded_free_model (K : Type u) [Field K] :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R),
      ¬ IsRegularLocalRing R ∧
      ∃ (A : DGAlgebra R) (P : DGModule A),
        A.SupportedIn 0 0 ∧ A.IsBounded ∧ A.HasScalarDegreeZero ∧
        A.IsDegreewiseFree ∧ A.IsDegreewiseFiniteFree ∧ A.IsGradedCommutative ∧
        P.IsBoundedAbove ∧ P.HasDegreewiseRankLE 1 ∧ P.IsDegreewiseFree ∧
        P.IsDegreewiseFiniteFree ∧ P.HasBoundedCohomology ∧
        (∃ N₀ : DGModule A, N₀.SupportedIn 0 0 ∧ N₀.IsBounded ∧ DerivedIso P N₀) ∧
        (¬ ∃ N : DGModule A, N.IsBounded ∧ N.IsDegreewiseProjective ∧ DerivedIso P N) ∧
        (¬ ∃ N : DGModule A, N.IsBounded ∧ N.IsDegreewiseFree ∧ DerivedIso P N) := by
  let I : Ideal (Polynomial K) := Ideal.span {Polynomial.X ^ 2}
  let R : Type u := Polynomial K ⧸ I
  let q : Polynomial K →+* R := Ideal.Quotient.mk I
  let u : R := q Polynomial.X
  obtain ⟨hu_ne, hu_sq, hker, hproj_div⟩ := dualNum_ker_eq_range K
  let _ : CommRing R := inferInstance; have _ : Nontrivial R := ⟨⟨u, 0, hu_ne⟩⟩
  have hlocal : IsLocalRing R := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun r => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    by_cases hc : f.coeff 0 = 0
    · right
      have hdvd : Polynomial.X ∣ f := Polynomial.X_dvd_iff.mpr hc
      rcases hdvd with ⟨g, rfl⟩
      have hsq0 : (q Polynomial.X * q g) ^ 2 = 0 := by
        rw [mul_pow, pow_two, hu_sq, zero_mul]
      refine ⟨⟨1 - q (Polynomial.X * g), 1 + q (Polynomial.X * g), ?_, ?_⟩, rfl⟩
      · rw [map_mul]; linear_combination -hsq0
      · rw [map_mul]; linear_combination -hsq0
    · left
      let c := f.coeff 0
      have hdvd : Polynomial.X ∣ (f - Polynomial.C c) := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero, sub_self]
      rcases hdvd with ⟨g, hg⟩
      have hfeq : q f = q (Polynomial.C c) + u * q g := by
        rw [eq_add_of_sub_eq' hg, map_add, map_mul]
      let cinv : R := q (Polynomial.C c⁻¹)
      have hcc : q (Polynomial.C c) * cinv = 1 := by
        rw [← map_mul, ← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1, map_one]
      let inv : R := cinv * (1 - cinv * (u * q g))
      have hmul1 : q f * inv = 1 := by
        have h1 : q f * inv = q (Polynomial.C c) * cinv +
            (1 - q (Polynomial.C c) * cinv) * (cinv * (u * q g)) -
            cinv ^ 2 * q g ^ 2 * (u * u) := by dsimp only [inv]; rw [hfeq]; ring
        rw [h1, hcc, hu_sq]; ring
      exact ⟨⟨q f, inv, hmul1, mul_comm inv (q f) ▸ hmul1⟩, rfl⟩
  let _ := hlocal
  have _ : IsNoetherianRing R := Ideal.Quotient.isNoetherianRing I
  have hnot_reg : ¬ IsRegularLocalRing R := fun hreg => by
    let _ := hreg
    let _ : IsDomain R := (auslander_buchsbaum_serre_globalDimLE R).1
    exact hu_ne (mul_self_eq_zero.mp hu_sq)
  let A := baseDGAlg R
  let P := periodicMod u hu_sq
  have hsA : A.SupportedIn 0 0 := fun n hn => by
    have he : baseAlgTag n = Fin 0 := if_neg (by omega)
    exact ⟨fun f g => funext fun i => Fin.elim0 (cast he i)⟩
  have hffA : A.IsDegreewiseFiniteFree := fun n => by
    by_cases h : n = 0
    · subst h; let e := baseAlgZeroEquiv R
      exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩
    · have _ : Subsingleton (A.part n) := hsA n (by omega)
      exact ⟨Module.Free.of_subsingleton R _, Module.Finite.of_surjective (0 : R →ₗ[R] A.part n)
        (fun x => ⟨0, Subsingleton.elim _ x⟩)⟩
  have hconnA : A.HasScalarDegreeZero := fun a =>
    ⟨baseAlgZeroEquiv R a, by
      apply (baseAlgZeroEquiv R).injective
      change baseAlgZeroEquiv R (baseAlgZeroEquiv R a • (baseAlgZeroEquiv R).symm 1) = _
      rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]⟩
  have hgcA : A.IsGradedCommutative := by
    have hm0 : ∀ {i j : ℤ}, (i ≠ 0 ∨ j ≠ 0) → ∀ (a : A.part i) (b : A.part j), A.mul a b = 0 := by
      intro i j h a b; dsimp only [A, baseDGAlg]
      rcases h with hi | hj
      · rw [dif_neg hi]; rfl
      · by_cases hi : i = 0
        · rw [dif_pos hi, dif_neg hj]; rfl
        · rw [dif_neg hi]; rfl
    refine ⟨fun {i j} a b => ?_, fun {i} hi a =>
      hm0 (Or.inl fun h0 => by subst h0; rcases hi with ⟨k, hk⟩; omega) a a⟩
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hj0 : j = 0
      · subst hj0; rw [Int.natAbs_zero, zero_mul, pow_zero, one_zsmul]
        dsimp only [A, baseDGAlg]; rw [dif_pos rfl, dif_pos rfl]
        exact congrArg (baseAlgZeroEquiv R).symm (mul_comm _ _)
      · rw [hm0 (Or.inl hj0), hm0 (Or.inr hj0), castPart_zero, zsmul_zero]
    · rw [hm0 (Or.inr hi0), hm0 (Or.inl hi0), castPart_zero, zsmul_zero]
  have hsuppP : ∀ n : ℤ, 0 < n → Subsingleton (P.part n) := fun n hn => by
    have he : perModTag n = Fin 0 := if_neg (by omega)
    exact ⟨fun f g => funext fun i => Fin.elim0 (cast he i)⟩
  have hbaP : P.IsBoundedAbove := ⟨0, hsuppP⟩
  have hrkP : P.HasDegreewiseRankLE 1 := fun n => by
    by_cases hn : n ≤ 0
    · exact ⟨1, le_rfl, ⟨(perModEquiv R hn).trans
        { toFun := fun r _ => r
          invFun := fun f => f 0
          left_inv := fun _ => rfl
          right_inv := fun f => funext fun i => by rw [Subsingleton.elim i 0]
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }⟩⟩
    · have _ : Subsingleton (P.part n) := hsuppP n (by omega)
      exact ⟨0, by omega, ⟨LinearEquiv.ofBijective 0
        ⟨fun _ _ _ => Subsingleton.elim _ _, fun f => ⟨0, funext fun i => Fin.elim0 i⟩⟩⟩⟩
  have hffP : P.IsDegreewiseFiniteFree := fun n => by
    obtain ⟨k, _, ⟨e⟩⟩ := hrkP n
    exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩
  have hdP_neg : ∀ (n : ℤ) (hn : n ≤ -1) (r : P.part n),
      perModEquiv R (by omega : n + 1 ≤ 0) (P.d n r) =
        u * perModEquiv R (by omega : n ≤ 0) r := fun n hn r => by
    have hd : P.d n r = u • (perModEquiv R (by omega : n + 1 ≤ 0)).symm
        (perModEquiv R (by omega : n ≤ 0) r) := by dsimp only [P, periodicMod]; rw [dif_pos hn]; rfl
    rw [hd, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul]
  have hpcast : ∀ (m₁ m₂ : ℤ) (em : m₁ = m₂) (h₁ : m₁ ≤ 0) (h₂ : m₂ ≤ 0) (y : P.part m₁),
      perModEquiv R h₂ (castPart (P := P.part) em y) = perModEquiv R h₁ y := by
    intro m₁ m₂ em _ _ _; subst em; rfl
  have hcohP : ∀ n : ℤ, (n < 0 ∨ 0 < n) → Subsingleton (P.cohomology n) := fun n hn =>
    (cohomology_subsingleton_iff P n).mpr fun x hdx => by
      rcases hn with hlt | hgt
      · have hur : u * perModEquiv R (by omega : n ≤ 0) x = 0 := by
          rw [← hdP_neg n (by omega) x, hdx]; exact (perModEquiv R _).map_zero
        obtain ⟨s, hs⟩ := (hker _).mp hur
        let wn : P.part (n - 1) := (perModEquiv R (by omega : n - 1 ≤ 0)).symm s
        have hprev : perModEquiv R (by omega : n ≤ 0) (P.prevDiff n wn) =
            perModEquiv R (by omega : n ≤ 0) x := by
          rw [prevDiff_eq P n wn, hpcast _ _ (sub_add_cancel n 1) (by omega) (by omega),
            hdP_neg (n - 1) (by omega), LinearEquiv.apply_symm_apply, hs.symm]
        exact ⟨wn, (perModEquiv R (by omega : n ≤ 0)).injective hprev⟩
      · have hs : Subsingleton (P.part n) := hsuppP n hgt
        exact ⟨0, by rw [map_zero]; exact @Subsingleton.elim _ hs 0 x⟩
  have hH0_ne : ∃ c : P.cohomology 0, c ≠ 0 := by
    have hz1_coc : P.d 0 ((perModEquiv R le_rfl).symm 1) = 0 := by
      dsimp only [P, periodicMod]; rw [dif_neg (by omega)]; rfl
    let z1 : P.cocycles 0 := ⟨(perModEquiv R le_rfl).symm 1, hz1_coc⟩
    refine ⟨P.cohMk z1, fun h0 => ?_⟩
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
    have h1 : perModEquiv R le_rfl (P.prevDiff 0 w) =
        perModEquiv R le_rfl ((perModEquiv R le_rfl).symm 1) := congrArg (perModEquiv R le_rfl) hw
    rw [prevDiff_eq P _, hpcast _ _ (sub_add_cancel 0 1) le_rfl le_rfl,
      hdP_neg (0 - 1) (by omega), LinearEquiv.apply_symm_apply] at h1
    have h2 := congrArg (u * ·) h1
    rw [← mul_assoc, hu_sq, zero_mul, mul_one] at h2
    exact hu_ne h2.symm
  have hH0_ann : ∀ c : P.cohomology 0, u • c = 0 := fun c =>
    Submodule.Quotient.induction_on _ c fun z =>
      (Submodule.Quotient.mk_eq_zero _).mpr (by
        let w0 : P.part (0 - 1) :=
          (perModEquiv R (by omega : (0 : ℤ) - 1 ≤ 0)).symm (perModEquiv R le_rfl z.1)
        have hprev : perModEquiv R le_rfl (P.prevDiff 0 w0) =
            perModEquiv R le_rfl (u • z.1) := by
          rw [prevDiff_eq P 0 w0, hpcast _ _ (sub_add_cancel 0 1) le_rfl le_rfl,
            hdP_neg (0 - 1) (by omega), LinearEquiv.apply_symm_apply, ← smul_eq_mul]
          exact ((perModEquiv R le_rfl).map_smul u (z.1 : perModPart R 0)).symm
        exact ⟨w0, (perModEquiv R le_rfl).injective hprev⟩)
  have hbN0 : ∃ N₀ : DGModule A, N₀.SupportedIn 0 0 ∧ N₀.IsBounded ∧ DerivedIso P N₀ :=
    bounded_derivedModel_of_nonpos (fun i hi => hsA i (Or.inr hi)) P 0 0 hcohP
  have hno_proj : ¬ ∃ N : DGModule A, N.IsBounded ∧ N.IsDegreewiseProjective ∧ DerivedIso P N := by
    rintro ⟨N, ⟨lo, hi, hsuppN⟩, hprojN, hder⟩
    have eH : ∀ n : ℤ, P.cohomology n ≃ₗ[R] N.cohomology n :=
      fun n => (derivedIso_cohomology_linearEquiv hder n).some
    have hN_acyc : ∀ n : ℤ, n ≠ 0 → Subsingleton (N.cohomology n) := fun n hn =>
      ⟨fun a b => (eH n).symm.injective
        (@Subsingleton.elim _ (hcohP n (by omega)) _ _)⟩
    obtain ⟨cP, hcP⟩ := hH0_ne
    have hcN_ne : eH 0 cP ≠ 0 := fun h0 => hcP ((eH 0).injective (h0.trans (map_zero _).symm))
    have hN_ann : ∀ c : N.cohomology 0, u • c = 0 := fun c => by
      have : c = eH 0 ((eH 0).symm c) := ((eH 0).apply_symm_apply c).symm
      rw [this, ← map_smul, hH0_ann, map_zero]
    obtain ⟨z, hz_eq⟩ := Submodule.mkQ_surjective _ (eH 0 cP)
    have hdown : ∀ (K : ℕ) (n : ℤ), n ≤ 0 → n - lo < (K : ℤ) →
        ∀ w : N.part (n - 1), N.d (n - 1) (u • w) = 0 →
          ∃ v : N.part (n - 1), N.prevDiff n w - u • N.prevDiff n v = 0 := by
      intro K
      induction K with
      | zero =>
        intro n _ hK w _
        refine ⟨0, ?_⟩
        have hw0 : w = 0 := @Subsingleton.elim _ (hsuppN (n - 1) (Or.inl (by omega))) w 0
        rw [hw0, map_zero, smul_zero, sub_self]
      | succ K ih =>
        intro n hn0 hK w hdw
        obtain ⟨w₁, hw₁⟩ :=
          (cohomology_subsingleton_iff N (n - 1)).mp (hN_acyc (n - 1) (by omega)) _ hdw
        have hdw₁ : N.d (n - 1 - 1) (u • w₁) = 0 := castPart_inj (sub_add_cancel (n - 1) 1) (by
          rw [map_smul, castPart_smul, ← prevDiff_eq, hw₁, smul_smul, hu_sq, zero_smul R,
            castPart_zero])
        obtain ⟨v₁, hv₁⟩ := ih (n - 1) (by omega) (by omega) w₁ hdw₁
        have huw₁ : u • w = u • N.prevDiff (n - 1) v₁ := by
          rw [← hw₁, sub_eq_zero.mp hv₁]
        have hu0 : u • (w - N.prevDiff (n - 1) v₁) = 0 := by
          rw [smul_sub, huw₁, sub_self]
        have _ := hprojN (n - 1)
        obtain ⟨v, hv⟩ := hproj_div (N.part (n - 1)) _ hu0
        refine ⟨v, ?_⟩
        have hsu : u • N.prevDiff n v = N.prevDiff n (w - N.prevDiff (n - 1) v₁) := by
          rw [← map_smul]; exact congrArg (N.prevDiff n) hv.symm
        rw [hsu, map_sub, prevDiff_eq N n (N.prevDiff (n - 1) v₁),
          d_prevDiff N (n - 1) v₁, castPart_zero, sub_zero, sub_self]
    obtain ⟨w₀, hw₀⟩ := (Submodule.Quotient.mk_eq_zero _).mp (by
      have h0 := hN_ann (eH 0 cP); rwa [← hz_eq] at h0)
    change N.prevDiff 0 w₀ = u • z.1 at hw₀
    have hdw₀ : N.d (0 - 1) (u • w₀) = 0 := castPart_inj (sub_add_cancel 0 1) (by rw [
      map_smul, castPart_smul, ← prevDiff_eq, hw₀, smul_smul, hu_sq, zero_smul R, castPart_zero])
    let Kd : ℕ := Int.toNat (-lo) + 1
    obtain ⟨v₁, hv₁⟩ := hdown Kd 0 le_rfl (by dsimp only [Kd]; push_cast; omega) w₀ hdw₀
    have huz0 : u • (z.1 - N.prevDiff 0 v₁) = 0 := by
      rw [smul_sub, ← hw₀, sub_eq_zero.mp hv₁, sub_self]
    have _ := hprojN 0
    obtain ⟨v₀, hv₀⟩ := hproj_div (N.part 0) _ huz0
    have hup : ∀ (K : ℕ) (m : ℤ), 0 ≤ m → hi - m < (K : ℤ) →
        ∀ y : N.part m, u • N.d m y = 0 →
          ∃ y' : N.part m, N.d m y' = 0 ∧ u • y' = u • y := by
      intro K
      induction K with
      | zero =>
        intro m _ hK y _
        exact ⟨y, @Subsingleton.elim _ (hsuppN (m + 1) (Or.inr (by omega))) _ 0, rfl⟩
      | succ K ih =>
        intro m hm0 hK y hdy
        have _ := hprojN (m + 1)
        obtain ⟨t, ht⟩ := hproj_div (N.part (m + 1)) (N.d m y) hdy
        have hdt : u • N.d (m + 1) t = 0 := by rw [← map_smul, ← ht, N.d_sq]
        obtain ⟨t', hdt', hut'⟩ := ih (m + 1) (by omega) (by omega) t hdt
        obtain ⟨x, hx⟩ :=
          (cohomology_subsingleton_iff N (m + 1)).mp (hN_acyc (m + 1) (by omega)) t' hdt'
        let x₀ : N.part m := castPart (add_sub_cancel_right m 1) x
        have hdx₀ : N.d m x₀ = t' := by
          have h1 : N.prevDiff (m + 1) (castPart (add_sub_cancel_right m 1).symm x₀) = t' := by
            dsimp only [x₀]; rwa [castPart_trans, castPart_rfl]
          rw [prevDiff_eq N (m + 1), d_castPart, castPart_trans, castPart_rfl] at h1
          exact h1
        refine ⟨y - u • x₀, ?_, ?_⟩
        · rw [map_sub, map_smul, hdx₀, hut', ← ht, sub_self]
        · rw [smul_sub, smul_smul, hu_sq, zero_smul R, sub_zero]
    have hdv₀ : u • N.d 0 v₀ = 0 := by
      rw [← map_smul, ← hv₀, map_sub, LinearMap.mem_ker.mp z.2, d_prevDiff, sub_self]
    let Ku : ℕ := Int.toNat hi + 1
    obtain ⟨v₀', hdv₀', huv₀'⟩ := hup Ku 0 le_rfl (by dsimp only [Ku]; push_cast; omega) v₀ hdv₀
    have hc_eq : eH 0 cP = u • N.cohMk ⟨v₀', hdv₀'⟩ := by
      rw [← hz_eq]
      have huv_coc : u • v₀' ∈ N.cocycles 0 := by
        change N.d 0 (u • v₀') = 0; rw [map_smul, hdv₀', smul_zero]
      apply (cohMk_eq_iff N z ⟨u • v₀', huv_coc⟩).mpr
      change z.1 - u • v₀' ∈ N.coboundaries 0
      rw [huv₀', ← hv₀, sub_sub_cancel]
      exact ⟨v₁, rfl⟩
    rw [hN_ann] at hc_eq
    exact hcN_ne hc_eq
  exact ⟨R, inferInstance, hlocal, inferInstance, hnot_reg, A, P, hsA, ⟨0, 0, hsA⟩, hconnA,
    fun n => (hffA n).1, hffA, hgcA, hbaP, hrkP, fun n => (hffP n).1, hffP,
    ⟨0, 0, hcohP⟩, hbN0, hno_proj,
    fun ⟨N, hb, hf, hd⟩ =>
      hno_proj ⟨N, hb, fun n => let _ := hf n; Module.Projective.of_free, hd⟩⟩

end NonregularSharpness

/-- **Theorem 6.1 (Exact support-interval classification on `[-p, q]` over every commutative
regular local Noetherian ring).** For every commutative regular local Noetherian ring `S : Type u`
and every pair of natural numbers `p, q : ℕ`, every connected (`A^0 = S · 1`), degreewise
`S`-free, graded-commutative cohomological dg-`S`-algebra `A` supported in `[-(p : ℤ), (q : ℤ)]`
has the property that every bounded-above degreewise `S`-free left dg-`A`-module `M` with bounded
cohomology admits a bounded derived model `N` in `D(A)` if and only if `p = 0 ∨ q ≤ 1`. (Moreover,
whenever `p = 0` or `q = 0`, `N` can also be chosen degreewise `S`-free by Corollaries 4.3a and
4.4a.) -/
theorem support_interval_bounded_derivedModel_iff (S : Type u) [CommRing S]
    [IsRegularLocalRing S] (p q : ℕ) :
    (∀ A : DGAlgebra S,
      A.SupportedIn (-(p : ℤ)) (q : ℤ) → A.HasScalarDegreeZero →
      A.IsDegreewiseFree → A.IsGradedCommutative →
      ∀ M : DGModule A, M.IsBoundedAbove → M.IsDegreewiseFree → M.HasBoundedCohomology →
        ∃ N : DGModule A, N.IsBounded ∧ DerivedIso M N) ↔
    (p = 0 ∨ q ≤ 1) := by
  constructor
  · intro H
    by_contra hnot
    have hp : 1 ≤ p := by omega
    have hq : 2 ≤ q := by omega
    obtain ⟨hsA, _, hfA, _, hconnA, hgcA, _⟩ :=
      biGenDGAlg_properties S hp (Nat.le_of_succ_le hq)
    obtain ⟨_, hbaM, _, _, hfM, _, _, hbcM, _, _⟩ := ladderDGMod_properties S hp hq
    obtain ⟨N, ⟨lo, _, hsuppN⟩, hder⟩ :=
      H (biGenDGAlg S hp (Nat.le_of_succ_le hq)) hsA hconnA hfA hgcA
        (ladderDGMod S hp hq) hbaM hfM hbcM
    exact no_boundedBelow_derivedModel_of_neg_and_ge_two S hp hq
      ⟨N, ⟨lo, fun n hn => hsuppN n (Or.inl hn)⟩, hder⟩
  · rintro (rfl | hq1) A hsA hconnA _ _ M hbaM hfM hbcM
    · obtain ⟨N, hbN, _, _, hder⟩ :=
        regularLocal_bounded_free_of_nonneg_connected S
          (fun i hi => hsA i (Or.inl (by omega))) hconnA M hfM hbaM hbcM
      exact ⟨N, hbN, hder⟩
    · obtain ⟨D, hD⟩ := hbaM
      obtain ⟨a, _, hcoh⟩ := hbcM
      obtain ⟨N, _, _, hbN, _, _, hder⟩ :=
        bounded_derivedModel_of_le_one_boundedAbove
          (fun i hi => hsA i (Or.inr (by omega))) M a D hD (fun n hn => hcoh n (Or.inl hn))
      exact ⟨N, hbN, hder⟩

/-- **Corollary 6.2 (Exact support-interval classification over every field, simultaneously for
bounded and bounded degreewise free derived models).** Over any field `K : Type u` and for any
`p, q : ℕ`, the following are equivalent: (i) `p = 0 ∨ q ≤ 1`; (ii) for every connected
cohomological dg-`K`-algebra `A` supported in `[-(p : ℤ), (q : ℤ)]` (even noncommutative and with
arbitrary differential) and every bounded-above dg-`A`-module `M` with bounded cohomology, there
exists a bounded degreewise `K`-free dg-`A`-module `N` with `DerivedIso M N`; (iii) the same holds
without `K`-freeness of `N` for degreewise `K`-free graded-commutative `A` and degreewise `K`-free
`M`. -/
theorem field_support_interval_bounded_derivedModel_iff (K : Type u) [Field K] (p q : ℕ) :
    ((∀ A : DGAlgebra K, A.SupportedIn (-(p : ℤ)) (q : ℤ) → A.HasScalarDegreeZero →
        ∀ M : DGModule A, M.IsBoundedAbove → M.HasBoundedCohomology →
          ∃ N : DGModule A, N.IsBounded ∧ N.IsDegreewiseFree ∧ DerivedIso M N) ↔
      (p = 0 ∨ q ≤ 1)) ∧
    ((∀ A : DGAlgebra K, A.SupportedIn (-(p : ℤ)) (q : ℤ) → A.HasScalarDegreeZero →
        A.IsDegreewiseFree → A.IsGradedCommutative →
        ∀ M : DGModule A, M.IsBoundedAbove → M.HasBoundedCohomology →
          ∃ N : DGModule A, N.IsBounded ∧ DerivedIso M N) ↔
      (p = 0 ∨ q ≤ 1)) := by
  have hfwd : ∀ A : DGAlgebra K, (p = 0 ∨ q ≤ 1) →
      A.SupportedIn (-(p : ℤ)) (q : ℤ) → A.HasScalarDegreeZero →
      ∀ M : DGModule A, M.IsBoundedAbove → M.HasBoundedCohomology →
        ∃ N : DGModule A, N.IsBounded ∧ N.IsDegreewiseFree ∧ DerivedIso M N := by
    intro A hpq hsA hconnA M ⟨D, hD⟩ ⟨a, _, hcoh⟩
    rcases hpq with rfl | hq1
    · obtain ⟨N, _, _, hbN, _, _, _, _, _, hder⟩ :=
        bounded_free_derivedModel_of_nonneg_connected
          (g := 0) (fun V _ _ => HasProjDimLE.zero V Module.Projective.of_free)
          (fun i hi => hsA i (Or.inl (by omega))) hconnA M
          (fun _ => Module.Projective.of_free) a D hD (fun n hn => hcoh n (Or.inl hn))
      exact ⟨N, hbN, fun _ => inferInstance, hder⟩
    · obtain ⟨N, _, _, hbN, _, _, hder⟩ :=
        bounded_derivedModel_of_le_one_boundedAbove
          (fun i hi => hsA i (Or.inr (by omega))) M a D hD (fun n hn => hcoh n (Or.inl hn))
      exact ⟨N, hbN, fun _ => inferInstance, hder⟩
  have hbwd : (∀ A : DGAlgebra K, A.SupportedIn (-(p : ℤ)) (q : ℤ) → A.HasScalarDegreeZero →
      A.IsDegreewiseFree → A.IsGradedCommutative →
      ∀ M : DGModule A, M.IsBoundedAbove → M.IsDegreewiseFree → M.HasBoundedCohomology →
        ∃ N : DGModule A, N.IsBounded ∧ DerivedIso M N) → (p = 0 ∨ q ≤ 1) :=
    (support_interval_bounded_derivedModel_iff K p q).mp
  refine ⟨⟨fun H => hbwd fun A hs hc _ _ M hba _ hbc =>
      let ⟨N, hb, _, hd⟩ := H A hs hc M hba hbc; ⟨N, hb, hd⟩,
    fun hpq A hs hc M hba hbc => hfwd A hpq hs hc M hba hbc⟩,
    ⟨fun H => hbwd fun A hs hc hf hgc M hba _ hbc => H A hs hc hf hgc M hba hbc,
     fun hpq A hs hc _ _ M hba hbc =>
      let ⟨N, hb, _, hd⟩ := hfwd A hpq hs hc M hba hbc; ⟨N, hb, hd⟩⟩⟩

/-- **Theorem 6.3 (Exact support-interval classification on `[-p, q]` without connectivity, over
every nontrivial commutative ring).** For every nontrivial commutative ring `S : Type u` and every
`p, q : ℕ`, dropping degree-zero connectivity `A^0 = S · 1`, both the bounded-above
degreewise-`S`-free graded-commutative bounded-model property on `[-(p : ℤ), (q : ℤ)]` and the
unrestricted (not necessarily commutative, two-sided-unbounded `M`) bounded-model property on
`[-(p : ℤ), (q : ℤ)]` hold if and only if `q ≤ 1`. -/
theorem unconnected_support_interval_bounded_derivedModel_iff (S : Type u) [CommRing S]
    [Nontrivial S] (p q : ℕ) :
    ((∀ A : DGAlgebra S, A.SupportedIn (-(p : ℤ)) (q : ℤ) →
        A.IsDegreewiseFree → A.IsGradedCommutative →
        ∀ M : DGModule A, M.IsBoundedAbove → M.IsDegreewiseFree → M.HasBoundedCohomology →
          ∃ N : DGModule A, N.IsBounded ∧ DerivedIso M N) ↔ q ≤ 1) ∧
    ((∀ A : DGAlgebra S, A.SupportedIn (-(p : ℤ)) (q : ℤ) →
        ∀ M : DGModule A, M.HasBoundedCohomology →
          ∃ N : DGModule A, N.IsBounded ∧ DerivedIso M N) ↔ q ≤ 1) := by
  have hbwd : (∀ A : DGAlgebra S, A.SupportedIn (-(p : ℤ)) (q : ℤ) →
      A.IsDegreewiseFree → A.IsGradedCommutative →
      ∀ M : DGModule A, M.IsBoundedAbove → M.IsDegreewiseFree → M.HasBoundedCohomology →
        ∃ N : DGModule A, N.IsBounded ∧ DerivedIso M N) → q ≤ 1 := fun H => by
    by_contra hnot
    have hq : 2 ≤ q := by omega
    obtain ⟨B, L, hsB, _, hfB, _, hgcB, _, _, hbaL, _, hfL, _, hbcL, _, _, hno⟩ :=
      nonconnected_nonneg_no_boundedBelow_derivedModel S hq
    have hsB' : B.SupportedIn (-(p : ℤ)) (q : ℤ) := fun n hn =>
      hsB n (hn.elim (fun h => Or.inl (by omega)) Or.inr)
    obtain ⟨N, ⟨lo, _, hsN⟩, hder⟩ := H B hsB' hfB hgcB L hbaL hfL hbcL
    exact hno ⟨N, ⟨lo, fun n hn => hsN n (Or.inl hn)⟩, hder⟩
  have hfwd : q ≤ 1 → ∀ A : DGAlgebra S, A.SupportedIn (-(p : ℤ)) (q : ℤ) →
      ∀ M : DGModule A, M.HasBoundedCohomology →
        ∃ N : DGModule A, N.IsBounded ∧ DerivedIso M N := by
    intro hq1 A hsA M ⟨a, b, hcoh⟩
    obtain ⟨N, _, hbN, hder⟩ :=
      bounded_derivedModel_of_le_one (fun i hi => hsA i (Or.inr (by omega))) M a b hcoh
    exact ⟨N, hbN, hder⟩
  exact ⟨⟨hbwd, fun hq A hs _ _ M _ _ hbc => hfwd hq A hs M hbc⟩,
    ⟨fun H => hbwd fun A hs _ _ M _ _ hbc => H A hs M hbc, hfwd⟩⟩

/-- **Proposition 6.4 (Realization of commutative regular local Noetherian rings in every finite
Krull dimension `d ≥ 0`).** For every field `K : Type u` and every `d : ℕ`, there exists a
commutative regular local Noetherian ring `S : Type u` of Krull dimension `d`, maximal-ideal
generator rank `d`, and global dimension at most `d` (obtained by iterated localization of `S[X]`
at `(𝔪_S, X)`). -/
theorem exists_regularLocalRing_of_krullDim (K : Type u) [Field K] (d : ℕ) :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsRegularLocalRing S),
      ringKrullDim S = (d : WithBot ℕ∞) ∧
      (IsLocalRing.maximalIdeal S).spanFinrank = d ∧
      HasGlobalDimLE S d := by
  induction d with
  | zero =>
    refine ⟨K, inferInstance, inferInstance, ?_, ?_,
      fun M _ _ => HasProjDimLE.zero M Module.Projective.of_free⟩
    · rw [ringKrullDim_eq_zero_of_field, Nat.cast_zero]
    · rw [IsLocalRing.maximalIdeal_eq_bot, Submodule.spanFinrank_bot]
  | succ d ih =>
    obtain ⟨S, iCR, iReg, hdim, hspan, _⟩ := ih
    let _ := iCR; let _ := iReg
    let 𝔪 := IsLocalRing.maximalIdeal S
    let k := S ⧸ 𝔪
    let ev : Polynomial S →+* k := Polynomial.eval₂RingHom (Ideal.Quotient.mk 𝔪) 0
    have hev_surj : Function.Surjective ev := fun c => by
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact ⟨Polynomial.C s, Polynomial.eval₂_C (Ideal.Quotient.mk 𝔪) 0⟩
    let p : Ideal (Polynomial S) := RingHom.ker ev
    have hkf : IsField k := @Field.toIsField k (Ideal.Quotient.field 𝔪)
    have hp_max : p.IsMaximal :=
      Ideal.Quotient.maximal_of_isField p
        ((RingHom.quotientKerEquivOfSurjective hev_surj).toMulEquiv.isField hkf)
    have _ : p.IsPrime := hp_max.isPrime
    have hcomap : p.comap Polynomial.C = 𝔪 := by
      ext s; change Polynomial.eval₂ (Ideal.Quotient.mk 𝔪) 0 (Polynomial.C s) = 0 ↔ s ∈ 𝔪
      rw [Polynomial.eval₂_C, Ideal.Quotient.eq_zero_iff_mem]
    have hXp : (Polynomial.X : Polynomial S) ∈ p :=
      Polynomial.eval₂_X (Ideal.Quotient.mk 𝔪) 0
    have hreg' : IsRegularLocalRing (Localization.AtPrime p) :=
      @Polynomial.isRegularLocalRing_localization_atPrime_of_comap_eq_maximalIdeal
        S iCR iReg p _ hcomap
    let _ := hreg'
    let q : Ideal (Polynomial S) := 𝔪.map Polynomial.C
    have hq_lt : q < p := lt_of_le_of_ne
      (Ideal.map_le_iff_le_comap.mpr hcomap.symm.le)
      (fun heq => by
        have hXq : (Polynomial.X : Polynomial S) ∈ q := heq.symm ▸ hXp
        have hc1 : (Polynomial.X : Polynomial S).coeff 1 ∈ 𝔪 := (Ideal.mem_map_C_iff.mp hXq) 1
        rw [Polynomial.coeff_X_one] at hc1
        exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top
          (Ideal.eq_top_of_isUnit_mem 𝔪 hc1 isUnit_one))
    have hp_eq : p = q ⊔ Ideal.span {Polynomial.X} := le_antisymm
      (fun f hf => by
        have hevf : Polynomial.eval₂ (Ideal.Quotient.mk 𝔪) 0 f = 0 := hf
        rw [Polynomial.eval₂_at_zero] at hevf
        have hc0 : f.coeff 0 ∈ 𝔪 := Ideal.Quotient.eq_zero_iff_mem.mp hevf
        have hdvd : Polynomial.X ∣ (f - Polynomial.C (f.coeff 0)) := by
          rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero, sub_self]
        rcases hdvd with ⟨g, hg⟩
        rw [eq_add_of_sub_eq' hg]
        exact Submodule.add_mem_sup (Ideal.mem_map_of_mem Polynomial.C hc0)
          (Ideal.mem_span_singleton.mpr ⟨g, rfl⟩))
      (sup_le hq_lt.le ((Submodule.span_singleton_le_iff_mem _ _).mpr hXp))
    have hdim_ge : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime p) := by
      rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
        ← IsLocalization.height_under p.primeCompl,
        IsLocalization.AtPrime.under_maximalIdeal _ p]
      have h1 : q.height + 1 ≤ p.height := Ideal.height_add_one_le_of_lt_of_isPrime hq_lt
      have h2 : q.height = 𝔪.height := Polynomial.height_map_C 𝔪
      have h3 : (𝔪.height : WithBot ℕ∞) = (d : WithBot ℕ∞) := by
        rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hdim]
      have h3' : 𝔪.height = (d : ℕ∞) := WithBot.coe_injective h3
      rw [h2, h3'] at h1
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast h1)
    have hspan_le : (IsLocalRing.maximalIdeal (Localization.AtPrime p)).spanFinrank ≤ d + 1 := by
      have hfg' : 𝔪.FG := IsNoetherian.noetherian 𝔪
      have hfg : 𝔪.generators.Finite := Submodule.FG.finite_generators hfg'
      have hpeq : p = Ideal.span ((Polynomial.C '' 𝔪.generators) ∪ {Polynomial.X}) := by
        rw [hp_eq, Ideal.span_union, ← Ideal.map_span]
        exact congrArg (· ⊔ _) (congrArg (Ideal.map Polynomial.C) 𝔪.span_generators.symm)
      have hmap_eq : Ideal.map (algebraMap (Polynomial S) (Localization.AtPrime p))
          (Ideal.span ((Polynomial.C '' 𝔪.generators) ∪ {Polynomial.X})) =
          IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
        rw [← hpeq, Localization.AtPrime.map_eq_maximalIdeal]
      rw [← hmap_eq, Ideal.map_span]
      have hfin := (hfg.image Polynomial.C).union (Set.finite_singleton Polynomial.X)
      refine (Submodule.spanFinrank_span_le_ncard_of_finite (hfin.image _)).trans ?_
      refine (Set.ncard_image_le hfin).trans ((Set.ncard_union_le _ _).trans ?_)
      rw [Set.ncard_singleton]
      have hgen : 𝔪.generators.ncard = d := by rw [Submodule.FG.generators_ncard hfg', hspan]
      have himg : (Polynomial.C '' 𝔪.generators).ncard ≤ d := hgen ▸ Set.ncard_image_le hfg
      omega
    have hreg_eq := (isRegularLocalRing_iff (Localization.AtPrime p)).mp hreg'
    have hspan_eq : (IsLocalRing.maximalIdeal (Localization.AtPrime p)).spanFinrank = d + 1 := by
      refine le_antisymm hspan_le ?_
      rw [← hreg_eq] at hdim_ge
      exact_mod_cast hdim_ge
    have hdim_eq : ringKrullDim (Localization.AtPrime p) = ((d + 1 : ℕ) : WithBot ℕ∞) := by
      rw [← hreg_eq, hspan_eq]
    have hgldim : HasGlobalDimLE (Localization.AtPrime p) (d + 1) :=
      hspan_eq ▸ (auslander_buchsbaum_serre_globalDimLE (Localization.AtPrime p)).2
    exact ⟨Localization.AtPrime p, inferInstance, hreg', hdim_eq, hspan_eq, hgldim⟩

end OMA.S_mo_50236

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50236.main) :=
  OMA.S_mo_50236.not_bounded_derived_model.{0}
