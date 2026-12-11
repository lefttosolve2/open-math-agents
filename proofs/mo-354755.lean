import OMAStatements.S_mo_354755
import Mathlib

open OMA.S_mo_354755
open scoped BigOperators

namespace OMA.P_mo_354755

abbrev groupOf (G : Grp) : Group G.Carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.inv_mul

abbrev commGroupOf (A : AbGrp) : CommGroup A.grp.Carrier :=
  { groupOf A.grp with mul_comm := A.mul_comm }

lemma uniqueParts (G : JordanGrp) (g s u : G.grp.Carrier)
    (h : IsJordanDecomp G g s u) : s = G.sPart g ∧ u = G.uPart g := by
  letI := groupOf G.grp
  rcases h with ⟨hs, hu, hm, hc⟩
  change s * u = g at hm
  change s * u = u * s at hc
  have hgs : g * s = s * g := by rw [← hm, mul_assoc, ← hc]
  have hgu : g * u = u * g := by rw [← hm, ← mul_assoc u s u, ← hc]
  have hsc : Commute (G.sPart g) s := G.sPart_comm_centralizer g s hgs
  have huc : Commute (G.uPart g) u := G.uPart_comm_centralizer g u hgu
  have he : (G.sPart g)⁻¹ * s = G.uPart g * u⁻¹ := by
    have hj : G.sPart g * G.uPart g = g := G.jordan_mul g
    calc
      _ = (G.sPart g)⁻¹ * (s * u) * u⁻¹ := by group
      _ = (G.sPart g)⁻¹ * (G.sPart g * G.uPart g) * u⁻¹ := by rw [hm, hj]
      _ = _ := by group
  have hss : G.isSemisimple ((G.sPart g)⁻¹ * s) :=
    G.ss_mul_comm _ _ (G.ss_inv _ (G.sPart_ss g)) hs hsc.inv_left.eq
  have huu : G.isUnipotent (G.uPart g * u⁻¹) :=
    G.unip_mul_comm _ _ (G.uPart_unip g) (G.unip_inv _ hu) huc.inv_right.eq
  have h1 : (G.sPart g)⁻¹ * s = 1 :=
    G.ss_and_unip_eq_one _ hss (he ▸ huu)
  have h2 : s = G.sPart g := (eq_of_inv_mul_eq_one h1).symm
  have hj : G.sPart g * G.uPart g = g := G.jordan_mul g
  exact ⟨h2, mul_left_cancel (show G.sPart g * u = G.sPart g * G.uPart g by rw [← h2, hm, h2, hj])⟩

lemma canonical (G : JordanGrp) (g : G.grp.Carrier) :
    IsJordanDecomp G g (G.sPart g) (G.uPart g) :=
  ⟨G.sPart_ss g, G.uPart_unip g, G.jordan_mul g, G.jordan_comm g⟩

lemma mapDecomp (G H : JordanGrp) (ψ : JordanHom G H) (g s u : G.grp.Carrier)
    (h : IsJordanDecomp G g s u) :
    IsJordanDecomp H (ψ.hom.toFun g) (ψ.hom.toFun s) (ψ.hom.toFun u) := by
  rcases h with ⟨hs, hu, hm, hc⟩
  exact ⟨ψ.map_ss s hs, ψ.map_unip u hu,
    by rw [← ψ.hom.map_mul, hm], by rw [← ψ.hom.map_mul, ← ψ.hom.map_mul, hc]⟩

lemma mapParts (G H : JordanGrp) (ψ : JordanHom G H) (g : G.grp.Carrier) :
    ψ.hom.toFun (G.sPart g) = H.sPart (ψ.hom.toFun g) ∧
    ψ.hom.toFun (G.uPart g) = H.uPart (ψ.hom.toFun g) :=
  uniqueParts H _ _ _ (mapDecomp G H ψ g _ _ (canonical G g))

lemma ssPartOne (G : JordanGrp) (g : G.grp.Carrier) :
    G.isSemisimple g ↔ G.uPart g = G.grp.one := by
  constructor
  · intro h
    exact (uniqueParts G g g G.grp.one
      ⟨h, G.unip_one, G.grp.mul_one _, by rw [G.grp.mul_one, G.grp.one_mul]⟩).2.symm
  · intro h
    have hj := G.jordan_mul g
    rw [h, G.grp.mul_one] at hj
    exact hj ▸ G.sPart_ss g

lemma unipPartOne (G : JordanGrp) (g : G.grp.Carrier) :
    G.isUnipotent g ↔ G.sPart g = G.grp.one := by
  constructor
  · intro h
    exact (uniqueParts G g G.grp.one g
      ⟨G.ss_one, h, G.grp.one_mul _, by rw [G.grp.mul_one, G.grp.one_mul]⟩).1.symm
  · intro h
    have hj := G.jordan_mul g
    rw [h, G.grp.one_mul] at hj
    exact hj ▸ G.uPart_unip g

lemma centralParts (G : ReductiveGrp) (g z x : G.base.grp.Carrier)
    (hz : G.inZ z) (hm : G.base.grp.mul z x = g) :
    G.base.sPart g = G.base.grp.mul z (G.base.sPart x) ∧ G.base.uPart g = G.base.uPart x := by
  letI := groupOf G.base.grp
  have hzc (y : G.base.grp.Carrier) : Commute z y := G.Z_central z y hz
  have hc : Commute (G.base.sPart x) (G.base.uPart x) := G.base.jordan_comm x
  have h : IsJordanDecomp G.base g (z * G.base.sPart x) (G.base.uPart x) :=
    ⟨G.base.ss_mul_comm _ _ (G.Z_ss _ hz) (G.base.sPart_ss x) (hzc _).eq,
    G.base.uPart_unip x, by
      change (z * G.base.sPart x) * G.base.uPart x = g
      have hj : G.base.sPart x * G.base.uPart x = x := G.base.jordan_mul x
      rw [mul_assoc, hj]; exact hm,
    ((hzc _).mul_left hc).eq⟩
  exact ⟨(uniqueParts G.base _ _ _ h).1.symm, (uniqueParts G.base _ _ _ h).2.symm⟩

lemma abPow_eq (A : AbGrp) (a : A.grp.Carrier) (n : Nat) :
    letI := commGroupOf A
    abPow A a n = a ^ n := by
  letI := commGroupOf A
  induction n with
  | zero => rfl
  | succ n ih =>
    change abPow A a n * a = a ^ (n+1)
    rw [ih, pow_succ]

lemma abZPow_eq (A : AbGrp) (a : A.grp.Carrier) (n : Int) :
    letI := commGroupOf A
    abZPow A a n = a ^ n := by
  letI := commGroupOf A
  cases n with
  | ofNat n => exact abPow_eq A a n
  | negSucc n =>
    change (abPow A a (n+1))⁻¹ = (_ : A.grp.Carrier)
    rw [abPow_eq]
    rfl

lemma finProd_eq (A : AbGrp) {n : Nat} (f : Fin n → A.grp.Carrier) :
    letI := commGroupOf A
    finProd A f = ∏ i, f i := by
  letI := commGroupOf A
  induction n with
  | zero => simp [finProd]; rfl
  | succ n ih =>
    change finProd A (fun i => f i.castSucc) * f (Fin.last n) = _
    rw [ih, Fin.prod_univ_castSucc]

lemma pow_sum (A : AbGrp) (a : A.grp.Carrier) {n : Nat} (f : Fin n → Int) :
    letI := commGroupOf A
    a ^ intSum f = ∏ j, a ^ f j := by
  letI := commGroupOf A
  induction n with
  | zero => simp [intSum]
  | succ n ih => rw [intSum, zpow_add, ih, Fin.prod_univ_castSucc]

def monoHom (A : AbGrp) {n : Nat} (M : Fin n → Fin n → Int) :
    GrpHom (torusGrp A n) (torusGrp A n) where
  toFun := monomialMap A M
  map_one := by
    letI := commGroupOf A
    funext i
    change monomialMap A M (fun _ => 1) i = 1
    simp [monomialMap, finProd_eq, abZPow_eq]
  map_mul := by
    letI := commGroupOf A
    intro z w
    funext i
    change monomialMap A M (fun j => z j * w j) i =
      monomialMap A M z i * monomialMap A M w i
    simp only [monomialMap, finProd_eq, abZPow_eq, mul_zpow, Finset.prod_mul_distrib]

lemma monoComp (A : AbGrp) {n : Nat} (M N : Fin n → Fin n → Int)
    (z : Fin n → A.grp.Carrier) :
    monomialMap A M (monomialMap A N z) = monomialMap A (matMul M N) z := by
  letI := commGroupOf A
  funext i
  simp only [monomialMap, finProd_eq, abZPow_eq, matMul]
  simp_rw [← Finset.prod_zpow, ← zpow_mul']
  rw [Finset.prod_comm]
  simp_rw [pow_sum]

lemma monoId (A : AbGrp) {n : Nat} (z : Fin n → A.grp.Carrier) :
    monomialMap A (matId n) z = z := by
  letI := commGroupOf A
  funext i
  simp only [monomialMap, finProd_eq, abZPow_eq, matId]
  rw [Fintype.prod_eq_single i]
  · simp
  · intro j hj
    simp [Ne.symm hj]

abbrev asGrp (B : Type) [Group B] : Grp :=
  ⟨B, 1, (· * ·), Inv.inv, mul_assoc, one_mul, mul_one, inv_mul_cancel, mul_inv_cancel⟩

def pureU (B : Type) [Group B] : JordanGrp := by
  refine {
    grp := asGrp B
    isSemisimple := (· = 1)
    isUnipotent := fun _ => True
    sPart := fun _ => 1
    uPart := id
    ss_one := ?_
    unip_one := ?_
    ss_inv := ?_
    unip_inv := ?_
    ss_mul_comm := ?_
    unip_mul_comm := ?_
    ss_and_unip_eq_one := ?_
    sPart_ss := ?_
    uPart_unip := ?_
    jordan_mul := ?_
    jordan_comm := ?_
    sPart_comm_centralizer := ?_
    uPart_comm_centralizer := ?_ }
  all_goals simp [asGrp]

def pureS (B : Type) [Group B] : JordanGrp := by
  refine {
    grp := asGrp B
    isSemisimple := fun _ => True
    isUnipotent := (· = 1)
    sPart := id
    uPart := fun _ => 1
    ss_one := ?_
    unip_one := ?_
    ss_inv := ?_
    unip_inv := ?_
    ss_mul_comm := ?_
    unip_mul_comm := ?_
    ss_and_unip_eq_one := ?_
    sPart_ss := ?_
    uPart_unip := ?_
    jordan_mul := ?_
    jordan_comm := ?_
    sPart_comm_centralizer := ?_
    uPart_comm_centralizer := ?_ }
  all_goals simp [asGrp]

end OMA.P_mo_354755

open OMA.P_mo_354755

theorem OMA.solution : type_of% @OMA.S_mo_354755.main := by
  refine ⟨uniqueParts, mapParts, ?_, ?_, ?_, ?_⟩
  · intro A n M
    refine ⟨⟨monoHom A M.mat, monoHom A M.invMat, ?_, ?_⟩, fun _ => rfl, fun _ => rfl⟩
    · intro z
      change Fin n → A.grp.Carrier at z
      change monomialMap A M.invMat (monomialMap A M.mat z) = z
      rw [monoComp, M.inv_mul, monoId]
    · intro z
      change Fin n → A.grp.Carrier at z
      change monomialMap A M.mat (monomialMap A M.invMat z) = z
      rw [monoComp, M.mul_inv, monoId]
  · intro G H φ hz hs hu
    let ψ : JordanHom G.base H.base := {
      hom := φ.toHom
      map_ss := by
        intro g hg
        obtain ⟨z,x,hz',hx,hm⟩ := G.decomp g
        have hp := (centralParts G g z x hz' hm).1
        have he : G.base.sPart g = g := by
          have hj := G.base.jordan_mul g
          rw [(ssPartOne G.base g).mp hg, G.base.grp.mul_one] at hj
          exact hj
        rw [← he, hp, φ.toHom.map_mul]
        exact H.base.ss_mul_comm _ _ (H.Z_ss _ (hz _ hz'))
          (hs _ (G.S_closed_sPart _ hx) (G.base.sPart_ss _)) (H.Z_central _ _ (hz _ hz'))
      map_unip := by
        intro g hg
        obtain ⟨z,x,hz',hx,hm⟩ := G.decomp g
        have hp := (centralParts G g z x hz' hm).2
        have he : G.base.uPart g = g := by
          have hj := G.base.jordan_mul g
          rw [(unipPartOne G.base g).mp hg, G.base.grp.one_mul] at hj
          exact hj
        rw [← he, hp]
        exact hu _ (G.S_closed_uPart _ hx) (G.base.uPart_unip _) }
    have inj : Function.Injective φ.toHom.toFun := fun a b h => by
      rw [← φ.left_inv a, ← φ.left_inv b, h]
    refine ⟨?_, ?_, mapDecomp G.base H.base ψ⟩
    · intro g
      rw [ssPartOne, ssPartOne, ← (mapParts G.base H.base ψ g).2, ← φ.toHom.map_one]
      exact ⟨congrArg _, fun h => inj h⟩
    · intro g
      rw [unipPartOne, unipPartOne, ← (mapParts G.base H.base ψ g).1, ← φ.toHom.map_one]
      exact ⟨congrArg _, fun h => inj h⟩
  · intro G g z x hz hx hm
    have hp := centralParts G g z x hz hm
    refine ⟨hp.1, hp.2, ?_⟩
    intro hg
    have hj := G.base.jordan_mul g
    rw [(unipPartOne G.base g).mp hg, G.base.grp.one_mul, hp.2] at hj
    exact hj ▸ G.S_closed_uPart x hx
  · let G := pureU (Multiplicative (ℤ × ℤ))
    let H := pureS (Multiplicative ℤ)
    let φ : GrpHom G.grp H.grp := ⟨fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).1, rfl, fun _ _ => rfl⟩
    refine ⟨G, H, φ, Multiplicative.ofAdd (0,1), Multiplicative.ofAdd (1,0), ?_, ?_⟩
    · intro y
      exact ⟨Multiplicative.ofAdd (Multiplicative.toAdd y, 0), rfl⟩
    · change ((0,1) : ℤ × ℤ) ≠ (0,0) ∧ (0 : ℤ) = 0 ∧ True ∧
        ((1,0) : ℤ × ℤ) ≠ (0,0) ∧ True ∧ (1 : ℤ) ≠ 0 ∧ ¬ ((1 : ℤ) = 0)
      decide
