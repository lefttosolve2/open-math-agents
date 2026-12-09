import Mathlib

/-!
# MathOverflow 331236: Homotopy quotient of group algebras in differential graded algebras

Source: https://mathoverflow.net/questions/331236

Given a short exact sequence of groups `1 → A →[ι] B →[π] C → 1` and a field `k`, consider the
pair of differential graded `k`-algebra homomorphisms `k[ι], 1 : k[A] ⇉ k[B]`, where `k[ι]` is
induced by `ι` and `1` sends every `a ∈ A` to `1 ∈ B` (equivalently, factors as the augmentation
`ε : k[A] → k` followed by the unique unit map `η : k → k[B]`).

Since `k` is the initial object of the category `DGA k` of `ℤ`-graded associative unital
differential graded `k`-algebras (equipped with the projective / Hinich model structure, whose
weak equivalences are quasi-isomorphisms, trivial fibrations are degreewise-surjective
quasi-isomorphisms, and cofibrations have the left lifting property against trivial fibrations),
the homotopy coequalizer of `(k[ι], 1)` is realized by the homotopy pushout `k[B] ⨿^L_{k[A]} k`,
i.e. the strict pushout `k[B] ⨿_{k[A]} W` for a cofibrant factorization `k[A] ↣ W →[~] k` of `ε`.

The main theorem establishes:
1. **Model-independence**: any two homotopy quotients of `k[B]` by `k[A]` are directly
   quasi-isomorphic in `DGA k`.
2. **Complete answer when `A = FreeGroup S` is free**: a homotopy quotient `Q` always exists
   (realized explicitly by adjoining degree-1 generators `h_s` with `d(h_s) = ι(s) - 1` to `k[B]`),
   satisfies `H_0(Q) ≃ₗ[k] k[C]`, has `Nontrivial (Homology Q 1)` whenever `Nonempty S` and
   `Nontrivial C`, and is quasi-isomorphism equivalent to `k[C]` if and only if `A` is trivial
   (`IsEmpty S`) or `C` is trivial (`Subsingleton C`).
3. **Affirmative contrast for non-free kernels (Maschke case)**: when `A` is finite with
   `(|A| : k) ≠ 0`, a homotopy quotient exists and every homotopy quotient is quasi-isomorphism
   equivalent to `k[C]`.
-/

namespace OMA.S_mo_331236

/-- A `ℤ`-graded associative unital differential graded `k`-algebra (homological convention,
`deg d = -1`). -/
structure DGA (k : Type) [Field k] where
  /-- Underlying `k`-algebra. -/
  carrier : Type
  [ringInst : Ring carrier]
  [algInst : Algebra k carrier]
  /-- Homogeneous components indexed by `ℤ`. -/
  grade : ℤ → Submodule k carrier
  /-- The homogeneous components form an internal direct sum. -/
  isInternal : DirectSum.IsInternal grade
  /-- The unit lies in degree `0`. -/
  one_mem : (1 : carrier) ∈ grade 0
  /-- Multiplication is additive in degree. -/
  mul_mem : ∀ {p q : ℤ} {x y : carrier}, x ∈ grade p → y ∈ grade q → x * y ∈ grade (p + q)
  /-- The differential `d`. -/
  d : carrier →ₗ[k] carrier
  /-- The differential lowers degree by `1`. -/
  d_mem : ∀ {n : ℤ} {x : carrier}, x ∈ grade n → d x ∈ grade (n - 1)
  /-- `d ∘ d = 0`. -/
  d_comp_d : ∀ x : carrier, d (d x) = 0
  /-- Graded Leibniz rule. -/
  leibniz : ∀ {n : ℤ} {x y : carrier},
    x ∈ grade n → d (x * y) = d x * y + (-1 : k) ^ n • (x * d y)

instance instRingDGA {k : Type} [Field k] (A : DGA k) : Ring A.carrier := A.ringInst
instance instAlgebraDGA {k : Type} [Field k] (A : DGA k) : Algebra k A.carrier := A.algInst

/-- Homomorphism of differential graded `k`-algebras. -/
structure DGAHom {k : Type} [Field k] (A B : DGA k) where
  /-- Underlying `k`-algebra homomorphism. -/
  toAlgHom : A.carrier →ₐ[k] B.carrier
  /-- Preserves homogeneous degrees. -/
  map_grade : ∀ {n : ℤ} {x : A.carrier}, x ∈ A.grade n → toAlgHom x ∈ B.grade n
  /-- Commutes with differentials. -/
  map_d : ∀ x : A.carrier, toAlgHom (A.d x) = B.d (toAlgHom x)

/-- Identity homomorphism of DGAs. -/
def DGAHom.id {k : Type} [Field k] (A : DGA k) : DGAHom A A where
  toAlgHom := AlgHom.id k A.carrier
  map_grade := fun hx => hx
  map_d := fun _ => rfl

/-- Composition of DGA homomorphisms. -/
def DGAHom.comp {k : Type} [Field k] {A B C : DGA k}
    (g : DGAHom B C) (f : DGAHom A B) : DGAHom A C where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  map_grade := fun hx => g.map_grade (f.map_grade hx)
  map_d := fun x => Eq.trans (congrArg g.toAlgHom (f.map_d x)) (g.map_d (f.toAlgHom x))

/-- `n`-cycles of a DGA, as a `k`-submodule of `A.carrier`. -/
abbrev cycles {k : Type} [Field k] (A : DGA k) (n : ℤ) : Submodule k A.carrier :=
  A.grade n ⊓ LinearMap.ker A.d

/-- `n`-boundaries of a DGA, as a `k`-submodule of `A.carrier`. -/
abbrev boundaries {k : Type} [Field k] (A : DGA k) (n : ℤ) : Submodule k A.carrier :=
  Submodule.map A.d (A.grade (n + 1))

/-- `n`-boundaries viewed as a submodule of `n`-cycles. -/
abbrev boundariesInCycles {k : Type} [Field k] (A : DGA k) (n : ℤ) : Submodule k ↥(cycles A n) :=
  Submodule.comap (cycles A n).subtype (boundaries A n)

/-- Degree-`n` homology of a DGA. -/
abbrev Homology {k : Type} [Field k] (A : DGA k) (n : ℤ) : Type :=
  ↥(cycles A n) ⧸ boundariesInCycles A n

/-- Map induced on `n`-cycles by a DGA homomorphism. -/
def mapCycles {k : Type} [Field k] {A B : DGA k} (f : DGAHom A B) (n : ℤ) :
    cycles A n →ₗ[k] cycles B n :=
  LinearMap.codRestrict (cycles B n) (f.toAlgHom.toLinearMap.comp (cycles A n).subtype)
    (fun x => ⟨f.map_grade x.2.1,
      Eq.trans (f.map_d x.1).symm (Eq.trans (congrArg f.toAlgHom x.2.2) (map_zero f.toAlgHom))⟩)

/-- Map induced on degree-`n` homology by a DGA homomorphism. -/
noncomputable def mapHomology {k : Type} [Field k] {A B : DGA k} (f : DGAHom A B) (n : ℤ) :
    Homology A n →ₗ[k] Homology B n :=
  Submodule.mapQ (boundariesInCycles A n) (boundariesInCycles B n) (mapCycles f n)
    (fun _ hx => match hx with
      | ⟨y, hy, hyd⟩ => ⟨f.toAlgHom y, f.map_grade hy,
          Eq.trans (f.map_d y).symm (congrArg f.toAlgHom hyd)⟩)

/-- A DGA homomorphism is a quasi-isomorphism if it induces a bijection on `H_n` for all `n`. -/
def IsQuasiIso {k : Type} [Field k] {A B : DGA k} (f : DGAHom A B) : Prop :=
  ∀ n : ℤ, Function.Bijective (mapHomology f n)

/-- Equivalence of DGAs in the homotopy category (zigzag of quasi-isomorphisms). -/
def QuasiEquiv {k : Type} [Field k] (A B : DGA k) : Prop :=
  Relation.EqvGen (fun X Y : DGA k => ∃ f : DGAHom X Y, IsQuasiIso f) A B

/-- Trivial fibrations in the projective model structure on `DGA k`:
degreewise-surjective quasi-isomorphisms. -/
def IsTrivialFibration {k : Type} [Field k] {X Y : DGA k} (p : DGAHom X Y) : Prop :=
  IsQuasiIso p ∧ ∀ n : ℤ, ∀ y ∈ Y.grade n, ∃ x ∈ X.grade n, p.toAlgHom x = y

/-- Cofibrations in the projective model structure on `DGA k`:
left lifting property against all trivial fibrations. -/
def IsCofibration {k : Type} [Field k] {R S : DGA k} (j : DGAHom R S) : Prop :=
  ∀ {X Y : DGA k} (p : DGAHom X Y), IsTrivialFibration p →
    ∀ (u : DGAHom R X) (v : DGAHom S Y),
      DGAHom.comp p u = DGAHom.comp v j →
      ∃ l : DGAHom S X, DGAHom.comp l j = u ∧ DGAHom.comp p l = v

/-- Strict pushout of a span `A ←[f] R →[g] B` in `DGA k`. -/
def IsPushout {k : Type} [Field k] {R A B Q : DGA k}
    (f : DGAHom R A) (g : DGAHom R B)
    (iA : DGAHom A Q) (iB : DGAHom B Q) : Prop :=
  DGAHom.comp iA f = DGAHom.comp iB g ∧
  ∀ {T : DGA k} (u : DGAHom A T) (v : DGAHom B T),
    DGAHom.comp u f = DGAHom.comp v g →
    ∃! h : DGAHom Q T, DGAHom.comp h iA = u ∧ DGAHom.comp h iB = v

/-- Helper: the degree-0 concentrated grading. -/
abbrev deg0Grade (k M : Type) [Field k] [AddCommGroup M] [Module k M] : ℤ → Submodule k M :=
  fun n => if n = 0 then ⊤ else ⊥

/-- Any `k`-algebra viewed as a DGA concentrated in degree `0` with zero differential. -/
abbrev algDGA (k U : Type) [Field k] [Ring U] [Algebra k U] : DGA k where
  carrier := U
  grade := deg0Grade k U
  isInternal :=
    let coeEq : ∀ f : DirectSum ℤ (fun n => ↥(deg0Grade k U n)),
        DirectSum.coeLinearMap (deg0Grade k U) f = (f 0).1 := fun f =>
      Eq.trans
        (congrArg (DirectSum.coeLinearMap (deg0Grade k U))
          (DFinsupp.ext (fun m =>
            if hm : m = 0 then
              Eq.rec (motive := fun x _ =>
                f x = DirectSum.of (fun n : ℤ => ↥(deg0Grade k U n)) 0 (f 0) x)
                (@DirectSum.of_eq_same ℤ (fun n : ℤ => ↥(deg0Grade k U n)) _ _ (0 : ℤ) (f 0)).symm
                hm.symm
            else
              Eq.trans
                (Subtype.ext ((Submodule.mem_bot k).mp
                  (Eq.mp (congrArg ((f m).1 ∈ ·) (if_neg hm)) (f m).2)) : f m = 0)
                (@DirectSum.of_eq_of_ne ℤ (fun n : ℤ => ↥(deg0Grade k U n)) _ _ (0 : ℤ) m
                  (f 0) hm).symm)))
        (DirectSum.coeLinearMap_of (deg0Grade k U) 0 (f 0))
    ⟨fun f g hfg =>
      DFinsupp.ext (fun n =>
        if hn : n = 0 then
          Eq.rec (motive := fun x _ => f x = g x)
            (Subtype.ext (Eq.trans (coeEq f).symm (Eq.trans hfg (coeEq g))))
            hn.symm
        else
          Subtype.ext (Eq.trans
            ((Submodule.mem_bot k).mp (Eq.mp (congrArg ((f n).1 ∈ ·) (if_neg hn)) (f n).2))
            ((Submodule.mem_bot k).mp (Eq.mp (congrArg ((g n).1 ∈ ·) (if_neg hn)) (g n).2)).symm)),
     fun x => ⟨DirectSum.of (fun n : ℤ => ↥(deg0Grade k U n)) (0 : ℤ)
         ⟨x, Eq.mpr (congrArg (x ∈ ·) (if_pos rfl)) Submodule.mem_top⟩,
       DirectSum.coeLinearMap_of (deg0Grade k U) (0 : ℤ)
         ⟨x, Eq.mpr (congrArg (x ∈ ·) (if_pos rfl)) Submodule.mem_top⟩⟩⟩
  one_mem := Eq.mpr (congrArg ((1 : U) ∈ ·) (if_pos rfl)) Submodule.mem_top
  mul_mem := fun {p q x y} hx hy =>
    if hp : p = 0 then
      if hq : q = 0 then
        Eq.mpr (congrArg (x * y ∈ deg0Grade k U ·) (Eq.trans (congrArg₂ (· + ·) hp hq)
          (add_zero 0)))
          (Eq.mpr (congrArg (x * y ∈ ·) (if_pos rfl)) Submodule.mem_top)
      else
        Eq.mpr (congrArg (· ∈ deg0Grade k U (p + q))
          (Eq.trans (congrArg (x * ·) ((Submodule.mem_bot k).mp
            (Eq.mp (congrArg (y ∈ ·) (if_neg hq)) hy))) (mul_zero x)))
          (Submodule.zero_mem (deg0Grade k U (p + q)))
    else
      Eq.mpr (congrArg (· ∈ deg0Grade k U (p + q))
        (Eq.trans (congrArg (· * y) ((Submodule.mem_bot k).mp
          (Eq.mp (congrArg (x ∈ ·) (if_neg hp)) hx))) (zero_mul y)))
        (Submodule.zero_mem (deg0Grade k U (p + q)))
  d := 0
  d_mem := fun _ => Submodule.zero_mem _
  d_comp_d := fun _ => rfl
  leibniz := fun {n x y} _ =>
    Eq.symm (Eq.trans
      (congrArg₂ (· + ·) (zero_mul y)
        (Eq.trans (congrArg (((-1 : k) ^ n) • ·) (mul_zero x)) (smul_zero ((-1 : k) ^ n))))
      (add_zero (0 : U)))

/-- Any `k`-algebra homomorphism lifts to a DGA homomorphism between degree-0 DGAs. -/
def algDGAHom {k U V : Type} [Field k] [Ring U] [Algebra k U] [Ring V] [Algebra k V]
    (φ : U →ₐ[k] V) : DGAHom (algDGA k U) (algDGA k V) where
  toAlgHom := φ
  map_grade := fun {n x} hx =>
    if hn : n = 0 then
      Eq.mpr (congrArg (φ x ∈ deg0Grade k V ·) hn)
        (Eq.mpr (congrArg (φ x ∈ ·) (if_pos rfl)) Submodule.mem_top)
    else
      Eq.mpr (congrArg (· ∈ deg0Grade k V n)
        (Eq.trans (congrArg φ ((Submodule.mem_bot k).mp
          (Eq.mp (congrArg (x ∈ ·) (if_neg hn)) hx))) (map_zero φ)))
        (Submodule.zero_mem (deg0Grade k V n))
  map_d := fun _ => map_zero φ

/-- The base field `k` as a DGA concentrated in degree `0`. -/
abbrev baseDGA (k : Type) [Field k] : DGA k := algDGA k k

/-- The group algebra `k[G]` as a DGA concentrated in degree `0`. -/
noncomputable abbrev groupDGA (k G : Type) [Field k] [Group G] : DGA k :=
  algDGA k (MonoidAlgebra k G)

/-- Group algebra homomorphism `k[φ] : k[G] → k[H]` induced by `φ : G →* H`. -/
noncomputable def groupDGAHom (k : Type) [Field k] {G H : Type} [Group G] [Group H]
    (φ : G →* H) : DGAHom (groupDGA k G) (groupDGA k H) :=
  algDGAHom (MonoidAlgebra.mapDomainAlgHom k k φ)

/-- Augmentation `ε : k[G] → k` sending every `g ∈ G` to `1 : k`. -/
noncomputable def augDGA (k G : Type) [Field k] [Group G] : DGAHom (groupDGA k G) (baseDGA k) :=
  algDGAHom (MonoidAlgebra.lift k k G (1 : G →* k))

/-- Short exact sequence of groups `1 → A →[ι] B →[π] C → 1`. -/
def IsShortExact {A B C : Type} [Group A] [Group B] [Group C]
    (ι : A →* B) (π : B →* C) : Prop :=
  Function.Injective ι ∧ Function.Surjective π ∧ MonoidHom.ker π = MonoidHom.range ι

/-- `Q` is a homotopy quotient (homotopy coequalizer of `(k[ι], 1) : k[A] ⇉ k[B]`, equivalently
homotopy pushout `k[B] ⨿^L_{k[A]} k`) in `DGA k` if there is a cofibrant resolution
`k[A] ↣[j] W →[q] k` of `augDGA k A` whose strict pushout along `k[ι]` is `Q`. -/
def IsHomotopyQuotient (k : Type) [Field k] {A B : Type} [Group A] [Group B]
    (ι : A →* B) (Q : DGA k) : Prop :=
  ∃ (W : DGA k) (j : DGAHom (groupDGA k A) W) (q : DGAHom W (baseDGA k))
    (iB : DGAHom (groupDGA k B) Q) (iW : DGAHom W Q),
    IsCofibration j ∧ IsQuasiIso q ∧ DGAHom.comp q j = augDGA k A ∧
    IsPushout (groupDGAHom k ι) j iB iW

theorem main :
    (∀ {k : Type} [Field k] {A B : Type} [Group A] [Group B] (ι : A →* B)
        {Q₁ Q₂ : DGA k},
        IsHomotopyQuotient k ι Q₁ → IsHomotopyQuotient k ι Q₂ →
        ∃ f : DGAHom Q₁ Q₂, IsQuasiIso f) ∧
    (∀ {k : Type} [Field k] {S B C : Type} [Group B] [Group C]
        (ι : FreeGroup S →* B) (π : B →* C),
        IsShortExact ι π →
        (∃ Q : DGA k, IsHomotopyQuotient k ι Q) ∧
        (∀ Q : DGA k, IsHomotopyQuotient k ι Q →
          Nonempty (Homology Q 0 ≃ₗ[k] MonoidAlgebra k C) ∧
          (Nonempty S → Nontrivial C → Nontrivial (Homology Q 1)) ∧
          (QuasiEquiv Q (groupDGA k C) ↔ IsEmpty S ∨ Subsingleton C))) ∧
    (∀ {k : Type} [Field k] {A B C : Type} [Group A] [Fintype A] [Group B] [Group C]
        (ι : A →* B) (π : B →* C),
        IsShortExact ι π → (Fintype.card A : k) ≠ 0 →
        (∃ Q : DGA k, IsHomotopyQuotient k ι Q) ∧
        (∀ Q : DGA k, IsHomotopyQuotient k ι Q →
          QuasiEquiv Q (groupDGA k C))) := by
  sorry

end OMA.S_mo_331236
