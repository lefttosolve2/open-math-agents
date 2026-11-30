import OMAStatements.S_arxiv_1810_02015

open scoped Classical LaurentPolynomial
open Set Module HahnSeries
open OMA.S_arxiv_1810_02015

namespace TorusCounterexample

noncomputable section

/-- The rank-zero root datum, corresponding to the trivial split reductive group. -/
def roots : RootPairing PEmpty ℤ PUnit PUnit := by
  letI : Subsingleton (Module.Dual ℤ PUnit) := ⟨by
    intro f g
    ext x
    have hx : x = 0 := Subsingleton.elim _ _
    rw [hx, f.map_zero, g.map_zero]⟩
  exact {
    toLinearMap := 0
    isPerfPair_toLinearMap := {
      bijective_left := ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
      bijective_right := ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩ }
    root := ⟨PEmpty.elim, fun i ↦ i.elim⟩
    coroot := ⟨PEmpty.elim, fun i ↦ i.elim⟩
    root_coroot_two := fun i ↦ i.elim
    reflectionPerm := PEmpty.elim
    reflectionPerm_root := fun i ↦ i.elim
    reflectionPerm_coroot := fun i ↦ i.elim }

local instance reducedRoots : roots.IsReduced := ⟨fun i ↦ i.elim⟩

def base : roots.Base where
  support := ∅
  linearIndepOn_root := by simp
  linearIndepOn_coroot := by simp
  root_mem_or_neg_mem := fun i ↦ i.elim
  coroot_mem_or_neg_mem := fun i ↦ i.elim

local instance oneWeyl : Subsingleton roots.weylGroup :=
  ⟨fun x y ↦ Subtype.ext <| (RootPairing.Equiv.weightHom_injective roots) <|
    by ext v⟩

local instance : Unique (ExtendedWeyl roots) where
  default := WeylOne roots
  uniq _ := Subsingleton.elim _ _

local instance : Unique roots.weylGroup where
  default := 1
  uniq _ := Subsingleton.elim _ _

private theorem length_zero (w : ExtendedWeyl roots) : Length roots base w = 0 := by
  simp [Length]

private def singleBasis : Basis (ExtendedWeyl roots) Coeff Coeff :=
  Basis.singleton _ _

private theorem basis_one (x : ExtendedWeyl roots) : singleBasis x = 1 := by
  exact Basis.singleton_apply _ _ _

private theorem repr_one (x : ExtendedWeyl roots) : singleBasis.repr 1 x = 1 := by
  calc
    singleBasis.repr 1 x = singleBasis.repr (singleBasis x) x :=
      congrArg (fun h ↦ singleBasis.repr h x) (basis_one x).symm
    _ = 1 := by simp

private theorem coeff_one (n : ℤ) :
    (1 : Coeff).coeff n = if n = 0 then 1 else 0 := by
  change Finsupp.single 0 1 n = _
  simp [Finsupp.single_apply, eq_comm]

def hecke : HeckeDatum roots base Coeff where
  T := singleBasis
  Tunit := fun _ ↦ 1
  Tunit_eq := fun x ↦ (basis_one x).symm
  T_identity := basis_one _
  T_mul := by intros; simp [basis_one]
  T_quadratic := by
    intro s hs
    have := hs.1
    simp [length_zero] at this
  kl := fun x ↦ Finsupp.single x 1
  kl_diagonal := by simp
  kl_lower := by
    intro x y h
    exact (h (Subsingleton.elim _ _)).elim
  kl_bar := by simp [basis_one, length_zero]
  C := singleBasis
  C_eq := by simp [basis_one, length_zero, signed, sign]
  a := fun _ ↦ 0
  a_def := by
    intro z
    refine ⟨?_, fun _ _ ↦ Nat.zero_le _⟩
    intro x y n hn
    have hn' : n ≠ 0 := by omega
    simp [basis_one, repr_one, coeff_one, hn']

private theorem distinguished_identity : Distinguished hecke (WeylOne roots) := by
  constructor
  · simp [hecke]
  · intro n hn
    have hn' : n ≠ 0 := by change -(0 : ℤ) < n at hn; omega
    simp [hecke, coeff_one, hn']

private theorem phi_identity :
    phiCoordinate hecke (WeylOne roots) (WeylOne roots) = 1 := by
  rw [phiCoordinate, finsum_eq_single _ (WeylOne roots)]
  · have h := distinguished_identity
    simp only [h, and_self, if_true]
    simp [hecke, basis_one, repr_one]
  · intro x hx
    exact (hx (Subsingleton.elim _ _)).elim

private theorem toSeries_one : toSeries (1 : Coeff) = 1 := by
  ext n
  simp [toSeries, coeff_one]

end

end TorusCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1810_02015.main) := by
  intro h
  let := TorusCounterexample.reducedRoots
  let := TorusCounterexample.oneWeyl
  let e := WeylOne TorusCounterexample.roots
  obtain ⟨c, _, _, hphi, _, hsign, _⟩ :=
    h TorusCounterexample.roots TorusCounterexample.base TorusCounterexample.hecke
      (Fintype.ofSubsingleton 1) e
  have hOne := hphi e 0
  rw [finsum_eq_single _ e] at hOne
  · simp [e, TorusCounterexample.phi_identity, TorusCounterexample.toSeries_one] at hOne
    have hNonpos := (hsign e).2 0
    change (c e).coeff 0 = 1 at hOne
    omega
  · intro x hx
    exact (hx (Subsingleton.elim _ _)).elim
