import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Independence of Cech Cohomology from Cover Labelling (MO-159396)

Formalization of the dependence and independence of the Cech-to-derived-functor
comparison isomorphism `θ_L : H^i_Cech(X, F) ≅ H^i_Zar(X, F)` on the choice of
total ordering / labelling `L : Fin n ≃ Λ` of a finite open cover `{U_λ}_{λ ∈ Λ}`.

We formalize for an arbitrary presheaf of abelian groups `F` on the finite
intersections of a cover indexed by `Λ`:
1. Both the ordered Cech complex `C^•_ord(U, L, F)` and the labelling-independent
   alternating Cech complex `C^•_alt(U, F)` are cochain complexes (`d ∘ d = 0`),
   and `d` preserves alternating cochains.
2. For every labelling `L : Fin n ≃ Λ`, there is a canonical cochain isomorphism
   `toAlt F L : C^•_ord(U, L, F) ≃ C^•_alt(U, F)` with inverse `ofAlt F L`.
3. For any two labellings `L, L' : Fin n ≃ Λ`, the canonical transition map
   `relabelSigned F L L' := ofAlt F L' ∘ toAlt F L` is a strict cochain
   isomorphism satisfying `toAlt F L' (relabelSigned F L L' c) = toAlt F L c`,
   which multiplies each `(p + 1)`-tuple component by the exact sign
   `Equiv.Perm.sign (Tuple.sort (L.symm ∘ L' ∘ s')) ∈ {±1}`.
4. In degree `p = 0`, every sorting permutation on `Fin 1` has sign `+1`, so
   naive unsigned relabelling preserves the class in `C^0_alt` unconditionally.
5. In degree `p = 1`, naive unsigned relabelling does NOT preserve the cohomology
   class: on the standard 2-open affine cover of `P^1_Z` with the sheaf `O(-2)`
   and the 1-cocycle `x = t^{-1}`, swapping the two open sets negates the image
   in `C^1_alt` (`toAlt L' x = - toAlt L x`), yielding strictly distinct classes
   in `H^1_alt(U, O(-2)) ≅ H^1_Zar(P^1_Z, O(-2))`.
-/

namespace OMA.S_mo_159396

/-- A presheaf of abelian groups on the finite intersections of an open cover
indexed by `Λ`. For `I ⊆ J` (corresponding to `U_J ⊆ U_I`), `res` is the
restriction homomorphism `F(U_I) →+ F(U_J)`. -/
structure CoverPresheaf (Λ : Type*) [DecidableEq Λ] where
  sec : Finset Λ → Type*
  instAddCommGroup : ∀ I : Finset Λ, AddCommGroup (sec I)
  res : ∀ {I J : Finset Λ}, I ⊆ J → sec I →+ sec J
  res_refl : ∀ {I : Finset Λ} (x : sec I), res (Finset.Subset.refl I) x = x
  res_trans : ∀ {I J K : Finset Λ} (hIJ : I ⊆ J) (hJK : J ⊆ K) (x : sec I),
    res hJK (res hIJ x) = res (hIJ.trans hJK) x

instance {Λ : Type*} [DecidableEq Λ] (F : CoverPresheaf Λ) (I : Finset Λ) :
    AddCommGroup (F.sec I) :=
  F.instAddCommGroup I

/-- A Cech `p`-cochain on the cover indexed by `Λ` (without choosing any ordering on `Λ`). -/
abbrev Cochain {Λ : Type*} [DecidableEq Λ] (F : CoverPresheaf Λ) (p : ℕ) : Type _ :=
  ∀ t : Fin (p + 1) → Λ, F.sec (Finset.image t Finset.univ)

/-- A Cech `p`-cochain is alternating if it vanishes on non-injective tuples and
transforms by the permutation sign under reindexing. -/
def IsAlt {Λ : Type*} [DecidableEq Λ] (F : CoverPresheaf Λ) (p : ℕ)
    (ω : Cochain F p) : Prop :=
  (∀ t : Fin (p + 1) → Λ, ¬ Function.Injective t → ω t = 0) ∧
  (∀ (t : Fin (p + 1) → Λ) (π : Equiv.Perm (Fin (p + 1))),
    ω (t ∘ π) =
      (Equiv.Perm.sign π : ℤ) •
        F.res
          (Finset.image_subset_iff.mpr fun a _ =>
            Finset.mem_image.mpr
              ⟨π.symm a, Finset.mem_univ _,
                show (t ∘ π) (π.symm a) = t a from congrArg t (π.apply_symm_apply a)⟩)
          (ω t))

/-- The Cech coboundary operator on full / alternating cochains. -/
def dCochain {Λ : Type*} [DecidableEq Λ] (F : CoverPresheaf Λ) (p : ℕ)
    (ω : Cochain F p) : Cochain F (p + 1) :=
  fun t =>
    ∑ j : Fin (p + 2),
      ((-1 : ℤ) ^ (j : ℕ)) •
        F.res
          (Finset.image_subset_iff.mpr fun a _ =>
            Finset.mem_image_of_mem t (Finset.mem_univ (Fin.succAbove j a)))
          (ω (t ∘ Fin.succAbove j))

/-- An ordered Cech `p`-cochain with respect to a labelling `L : Fin n ≃ Λ`,
indexed by strictly increasing `(p + 1)`-tuples `s : Fin (p + 1) ↪o Fin n`. -/
abbrev OrdCochain {Λ : Type*} [DecidableEq Λ] (F : CoverPresheaf Λ)
    {n : ℕ} (L : Fin n ≃ Λ) (p : ℕ) : Type _ :=
  ∀ s : Fin (p + 1) ↪o Fin n, F.sec (Finset.image (L ∘ s) Finset.univ)

/-- The Cech coboundary operator on ordered cochains with respect to `L`. -/
def dOrd {Λ : Type*} [DecidableEq Λ] (F : CoverPresheaf Λ)
    {n : ℕ} (L : Fin n ≃ Λ) (p : ℕ) (c : OrdCochain F L p) : OrdCochain F L (p + 1) :=
  fun s =>
    ∑ j : Fin (p + 2),
      ((-1 : ℤ) ^ (j : ℕ)) •
        F.res
          (Finset.image_subset_iff.mpr fun a _ =>
            Finset.mem_image_of_mem (L ∘ s) (Finset.mem_univ (Fin.succAbove j a)))
          (c ((Fin.succAboveOrderEmb j).trans s))

/-- The strictly increasing order embedding obtained by sorting an injective tuple `L.symm ∘ t`. -/
noncomputable def sortedEmb {Λ : Type*} {n p : ℕ} (L : Fin n ≃ Λ)
    (t : Fin (p + 1) → Λ) (ht : Function.Injective t) : Fin (p + 1) ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    ((L.symm ∘ t) ∘ Tuple.sort (L.symm ∘ t))
    ((Tuple.monotone_sort (L.symm ∘ t)).strictMono_of_injective
      (L.symm.injective.comp (ht.comp (Tuple.sort (L.symm ∘ t)).injective)))

/-- Canonical comparison map from ordered Cech cochains (for labelling `L`) into
alternating Cech cochains, weighting each injective tuple by its sorting sign. -/
noncomputable def toAlt {Λ : Type*} [DecidableEq Λ] (F : CoverPresheaf Λ)
    {n : ℕ} (L : Fin n ≃ Λ) (p : ℕ) (c : OrdCochain F L p) : Cochain F p :=
  open Classical in
  fun t =>
    if ht : Function.Injective t then
      (Equiv.Perm.sign (Tuple.sort (L.symm ∘ t)) : ℤ) •
        F.res
          (Finset.image_subset_iff.mpr fun i _ =>
            Finset.mem_image.mpr
              ⟨Tuple.sort (L.symm ∘ t) i, Finset.mem_univ _,
                (L.apply_symm_apply (t (Tuple.sort (L.symm ∘ t) i))).symm⟩)
          (c (sortedEmb L t ht))
    else 0

/-- Canonical restriction map from alternating Cech cochains to ordered Cech cochains
with respect to a labelling `L`. -/
def ofAlt {Λ : Type*} [DecidableEq Λ] (F : CoverPresheaf Λ)
    {n : ℕ} (L : Fin n ≃ Λ) (p : ℕ) (ω : Cochain F p) : OrdCochain F L p :=
  fun s => ω (L ∘ s)

/-- The signed canonical transition map between ordered Cech complexes for two
labellings `L` and `L'`, factoring through the labelling-independent alternating complex. -/
noncomputable def relabelSigned {Λ : Type*} [DecidableEq Λ] (F : CoverPresheaf Λ)
    {n : ℕ} (L L' : Fin n ≃ Λ) (p : ℕ) (c : OrdCochain F L p) : OrdCochain F L' p :=
  ofAlt F L' p (toAlt F L p c)

/-- Naive unsigned relabelling in degree `0`. -/
def relabelUnsigned0 {Λ : Type*} [DecidableEq Λ] (F : CoverPresheaf Λ)
    {n : ℕ} (L L' : Fin n ≃ Λ) (c : OrdCochain F L 0) : OrdCochain F L' 0 :=
  fun s' =>
    F.res
      (Finset.image_subset_iff.mpr fun _ _ =>
        Finset.mem_image.mpr ⟨0, Finset.mem_univ _, (L.apply_symm_apply (L' (s' 0))).symm⟩)
      (c (OrderEmbedding.ofStrictMono (fun _ => L.symm (L' (s' 0)))
        (fun a b hab => absurd ((Fin.eq_zero a).trans (Fin.eq_zero b).symm) (ne_of_lt hab))))

/-- Sections of the sheaf `O(-2)` on the standard 2-open affine cover `{U_0, U_1}`
of `P^1_Z`, modeled as integer-indexed coefficient functions supported on `k ≥ 0`
over `U_0`, on `k ≤ -2` over `U_1`, unrestricted on `U_0 ∩ U_1`, and `0` on `∅`. -/
def p1Ominus2Subgroup (I : Finset (Fin 2)) : AddSubgroup (ℤ → ℤ) where
  carrier :=
    { f : ℤ → ℤ |
      (0 ∈ I → 1 ∉ I → ∀ k : ℤ, k < 0 → f k = 0) ∧
      (1 ∈ I → 0 ∉ I → ∀ k : ℤ, -2 < k → f k = 0) ∧
      (0 ∉ I → 1 ∉ I → ∀ k : ℤ, f k = 0) }
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := fun ha hb =>
    ⟨fun h0 h1 k hk => (congrArg₂ (· + ·) (ha.1 h0 h1 k hk) (hb.1 h0 h1 k hk)).trans (add_zero 0),
     fun h1 h0 k hk =>
       (congrArg₂ (· + ·) (ha.2.1 h1 h0 k hk) (hb.2.1 h1 h0 k hk)).trans (add_zero 0),
     fun h0 h1 k => (congrArg₂ (· + ·) (ha.2.2 h0 h1 k) (hb.2.2 h0 h1 k)).trans (add_zero 0)⟩
  neg_mem' := fun ha =>
    ⟨fun h0 h1 k hk => (congrArg Neg.neg (ha.1 h0 h1 k hk)).trans neg_zero,
     fun h1 h0 k hk => (congrArg Neg.neg (ha.2.1 h1 h0 k hk)).trans neg_zero,
     fun h0 h1 k => (congrArg Neg.neg (ha.2.2 h0 h1 k)).trans neg_zero⟩

/-- The presheaf `O_{P^1}(-2)` on the standard 2-open affine cover of `P^1_Z`. -/
def p1Ominus2 : CoverPresheaf (Fin 2) where
  sec := fun I => p1Ominus2Subgroup I
  instAddCommGroup := fun _ => inferInstance
  res := fun {I _} hIJ =>
    { toFun := fun f =>
        ⟨f.1,
          ⟨fun _ h1J k hk =>
              if h0I : (0 : Fin 2) ∈ I then f.2.1 h0I (fun h1I => h1J (hIJ h1I)) k hk
              else f.2.2.2 h0I (fun h1I => h1J (hIJ h1I)) k,
           fun _ h0J k hk =>
              if h1I : (1 : Fin 2) ∈ I then f.2.2.1 h1I (fun h0I => h0J (hIJ h0I)) k hk
              else f.2.2.2 (fun h0I => h0J (hIJ h0I)) h1I k,
           fun h0J h1J k => f.2.2.2 (fun h0I => h0J (hIJ h0I)) (fun h1I => h1J (hIJ h1I)) k⟩⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  res_refl := fun _ => rfl
  res_trans := fun _ _ _ => rfl

/-- The 1-cocycle `t^{-1}` viewed naively as an unsigned ordered 1-cochain on
`p1Ominus2` for any labelling `L : Fin 2 ≃ Fin 2`. -/
def p1Cocycle (L : Fin 2 ≃ Fin 2) : OrdCochain p1Ominus2 L 1 :=
  fun s =>
    ⟨fun k =>
      if (0 : Fin 2) ∈ Finset.image (L ∘ s) Finset.univ ∧
          (1 : Fin 2) ∈ Finset.image (L ∘ s) Finset.univ ∧ k = -1 then 1 else 0,
      ⟨fun _ h1 _ _ => if_neg (fun h => h1 h.2.1),
       fun _ h0 _ _ => if_neg (fun h => h0 h.1),
       fun h0 _ _ => if_neg (fun h => h0 h.1)⟩⟩

theorem main :
    (∀ {Λ : Type*} [DecidableEq Λ] (F : CoverPresheaf Λ) {n : ℕ} (L : Fin n ≃ Λ) (p : ℕ),
      (∀ c : OrdCochain F L p, dOrd F L (p + 1) (dOrd F L p c) = 0) ∧
      (∀ ω : Cochain F p, dCochain F (p + 1) (dCochain F p ω) = 0) ∧
      (∀ ω : Cochain F p, IsAlt F p ω → IsAlt F (p + 1) (dCochain F p ω))) ∧
    (∀ {Λ : Type*} [DecidableEq Λ] (F : CoverPresheaf Λ) {n : ℕ} (L : Fin n ≃ Λ) (p : ℕ),
      (∀ c : OrdCochain F L p, IsAlt F p (toAlt F L p c)) ∧
      (∀ c : OrdCochain F L p, ofAlt F L p (toAlt F L p c) = c) ∧
      (∀ ω : Cochain F p, IsAlt F p ω → toAlt F L p (ofAlt F L p ω) = ω) ∧
      (∀ c : OrdCochain F L p, dCochain F p (toAlt F L p c) = toAlt F L (p + 1) (dOrd F L p c)) ∧
      (∀ ω : Cochain F p, IsAlt F p ω →
        dOrd F L p (ofAlt F L p ω) = ofAlt F L (p + 1) (dCochain F p ω))) ∧
    (∀ {Λ : Type*} [DecidableEq Λ] (F : CoverPresheaf Λ) {n : ℕ} (L L' : Fin n ≃ Λ) (p : ℕ),
      (∀ c : OrdCochain F L p, relabelSigned F L' L p (relabelSigned F L L' p c) = c) ∧
      (∀ c : OrdCochain F L p,
        dOrd F L' p (relabelSigned F L L' p c) = relabelSigned F L L' (p + 1) (dOrd F L p c)) ∧
      (∀ c : OrdCochain F L p, toAlt F L' p (relabelSigned F L L' p c) = toAlt F L p c) ∧
      (∀ (c : OrdCochain F L p) (s' : Fin (p + 1) ↪o Fin n),
        relabelSigned F L L' p c s' =
          (Equiv.Perm.sign (Tuple.sort (L.symm ∘ L' ∘ s')) : ℤ) •
            F.res
              (Finset.image_subset_iff.mpr fun i _ =>
                Finset.mem_image.mpr
                  ⟨Tuple.sort (L.symm ∘ L' ∘ s') i, Finset.mem_univ _,
                    (L.apply_symm_apply (L' (s' (Tuple.sort (L.symm ∘ L' ∘ s') i)))).symm⟩)
              (c (sortedEmb L (L' ∘ s') (L'.injective.comp s'.injective))))) ∧
    (∀ {Λ : Type*} [DecidableEq Λ] (F : CoverPresheaf Λ) {n : ℕ} (L L' : Fin n ≃ Λ)
      (c : OrdCochain F L 0),
      toAlt F L' 0 (relabelUnsigned0 F L L' c) = toAlt F L 0 c) ∧
    (let L : Fin 2 ≃ Fin 2 := Equiv.refl (Fin 2)
     let L' : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
     let cL : OrdCochain p1Ominus2 L 1 := p1Cocycle L
     let cL' : OrdCochain p1Ominus2 L' 1 := p1Cocycle L'
     toAlt p1Ominus2 L' 1 cL' = - toAlt p1Ominus2 L 1 cL ∧
     (∀ ω0 : Cochain p1Ominus2 0, dCochain p1Ominus2 0 ω0 ≠ toAlt p1Ominus2 L 1 cL) ∧
     (∀ ω0 : Cochain p1Ominus2 0,
       dCochain p1Ominus2 0 ω0 ≠ toAlt p1Ominus2 L 1 cL - toAlt p1Ominus2 L' 1 cL')) := by
  sorry

end OMA.S_mo_159396
