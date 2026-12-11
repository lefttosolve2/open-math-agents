import OMAStatements.S_mo_279384
import Mathlib

-- Problem: mo-279384
-- Upstream: https://mathoverflow.net/questions/279384
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_279384
open OMA.S_mo_279384
open scoped BigOperators

lemma sum_eq {R : Type} [AddCommMonoid R] (n : Nat) (f : Fin n → R) :
    finSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum, Fin.sum_univ_castSucc, ih]
    rfl

def ringHomOf {k K : Type} [CommRing k] [CommRing K] (ι : RingMap k K) : k →+* K where
  toFun := ι.toFun
  map_zero' := ι.map_zero
  map_one' := ι.map_one
  map_add' := ι.map_add
  map_mul' := ι.map_mul

lemma integralOf {k K : Type} [CommRing k] [CommRing K] (ι : RingMap k K)
    (x : K) (hx : IsAlgOver ι x) :
    let := (ringHomOf ι).toAlgebra
    IsIntegral k x := by
  let := (ringHomOf ι).toAlgebra
  obtain ⟨d, c, hd, he⟩ := hx
  refine ⟨Polynomial.X ^ d - ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : Nat), ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt c)
  · rw [sum_eq] at he
    change Polynomial.aeval x
      (Polynomial.X ^ d - ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : Nat)) = 0
    simp only [map_sub, map_pow, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      show ∀ a : k, algebraMap k K a = ι.toFun a from fun _ => rfl]
    exact sub_eq_zero.mpr he

lemma familySpan {k K I : Type} [CommRing k] [CommRing K] [Finite I]
    (ι : RingMap k K) (f : I → K) (hf : ∀ i, IsAlgOver ι (f i)) :
    ∃ S : K → Prop, FinSpanSubalg ι S ∧ ∀ i, S (f i) := by
  let := (ringHomOf ι).toAlgebra
  let A := Algebra.adjoin k (Set.range f)
  have hA : A.toSubmodule.FG :=
    fg_adjoin_of_finite (Set.finite_range f) (by
      rintro x ⟨i, rfl⟩
      exact integralOf ι _ (hf i))
  obtain ⟨n, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hA
  refine ⟨fun x => x ∈ A, ⟨⟨fun a => A.algebraMap_mem a, fun _ _ => A.add_mem,
    fun _ => A.neg_mem, fun _ _ => A.mul_mem⟩, n, b, ?_, ?_⟩, ?_⟩
  · intro i
    change b i ∈ A.toSubmodule
    rw [← hb]
    exact Submodule.subset_span (Set.mem_range_self i)
  · intro x hx
    change x ∈ A.toSubmodule at hx
    rw [← hb] at hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hx
    refine ⟨c, ?_⟩
    rw [sum_eq]
    simpa only [Algebra.smul_def, show ∀ a : k, algebraMap k K a = ι.toFun a from fun _ => rfl] using hc.symm
  · intro i
    exact Algebra.subset_adjoin (Set.mem_range_self i)

lemma inverseClosed {k K : Type} [Field k] [Field K] (ι : RingMap k K)
    (S : K → Prop) (x : K) (hS : IsSubalg ι S) (hx : S x)
    (hp : HasNonzeroConstPoly ι x) : S x⁻¹ := by
  classical
  obtain ⟨d, c, hc, he⟩ := hp
  have hz : S 0 := ι.map_zero ▸ hS.1 0
  have ho : S 1 := ι.map_one ▸ hS.1 1
  have hpow (n : Nat) : S (x ^ n) := by
    induction n with
    | zero => simpa using ho
    | succ n ih => rw [pow_succ]; exact hS.2.2.2 _ _ ih hx
  rw [sum_eq, Fin.sum_univ_succ] at he
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at he
  let y := x ^ d + ∑ i : Fin d, ι.toFun (c i.succ) * x ^ (i : Nat)
  have hy : S y := by
    apply hS.2.1 _ _ (hpow d)
    apply Finset.sum_induction _ _ (fun a b ha hb => hS.2.1 a b ha hb) hz
    intro i hi
    exact hS.2.2.2 _ _ (hS.1 _) (hpow _)
  have hrel : y * x + ι.toFun (c 0) = 0 := by
    dsimp [y]
    rw [add_mul, Finset.sum_mul]
    convert he using 1
    simp only [mul_assoc]
    ring
  have ha : ι.toFun (c 0) ≠ 0 := hc
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_add] at hrel
    exact ha hrel
  have hinv : ι.toFun ((c 0)⁻¹) = (ι.toFun (c 0))⁻¹ :=
    map_inv₀ (ringHomOf ι) _
  have heq : x⁻¹ = -(ι.toFun ((c 0)⁻¹) * y) := by
    rw [hinv]
    apply (eq_inv_of_mul_eq_one_right ?_).symm
    calc
      x * -((ι.toFun (c 0))⁻¹ * y) = -((ι.toFun (c 0))⁻¹ * (y * x)) := by ring
      _ = 1 := by
        rw [show y * x = -ι.toFun (c 0) by linear_combination hrel, mul_neg, neg_neg,
          inv_mul_cancel₀ ha]
  rw [heq]
  exact hS.2.2.1 _ (hS.2.2.2 _ _ (hS.1 _) hy)

lemma partOne : Part1 := by
  constructor
  · intro k K hk hK ι s f hf
    exact familySpan ι f hf
  · intro k K hk hK ι S x hS hx hp
    exact inverseClosed ι S x hS hx hp

lemma partTwo : Part2 := by
  intro k K hk hK ι r m p M hM
  let f : Fin r × Fin m × Fin p → K := fun z => M z.1 z.2.1 z.2.2
  obtain ⟨S, hS, hf⟩ := familySpan ι f (fun z => hM z.1 z.2.1 z.2.2)
  exact ⟨S, fun i j l => ⟨M i j l, hf (i,j,l)⟩, hS, fun _ _ _ => rfl⟩

lemma partFour : Part4 := by
  intro k K hk hK ι N r m M g hM hg hid hmul
  let f : (Fin N × Fin r × Fin m) ⊕ (Fin N × Fin N × Fin r × Fin r) → K :=
    Sum.elim (fun z => M z.1 z.2.1 z.2.2) (fun z => g z.1 z.2.1 z.2.2.1 z.2.2.2)
  obtain ⟨S, hS, hf⟩ := familySpan ι f (by
    intro z
    cases z with
    | inl z => exact hM z.1 z.2.1 z.2.2
    | inr z => exact hg z.1 z.2.1 z.2.2.1 z.2.2.2)
  refine ⟨S, fun a i j => ⟨M a i j, hf (Sum.inl (a,i,j))⟩,
    fun a b i j => ⟨g a b i j, hf (Sum.inr (a,b,i,j))⟩, hS,
    fun _ _ _ => rfl, fun _ _ _ _ => rfl, ?_, ?_⟩
  · intro a i j
    exact congrFun (congrFun (hid a) i) j
  · intro a b c i j
    exact congrFun (congrFun (hmul a b c) i) j

end OMA.Aux_mo_279384

namespace OMA.Aux_mo_279384
open OMA.S_mo_279384
open scoped BigOperators

def basisVec (R : Type) [CommRing R] {r : Nat} (i : Fin r) : Fin r → R :=
  fun j => if j = i then 1 else 0

def onVec {R N : Type} [CommRing R] [AddCommGroup N]
    {act : ModAction R N} {r m : Nat} {M : Fin r → Fin m → R}
    (f : CokerHom act M) : (Fin r → R) →+ N where
  toFun v := f.toFun (cokerMk M v)
  map_zero' := by
    have h := f.map_smul 0 (cokerMk M (fun _ => 0))
    change f.toFun (cokerMk M (fun _ => 0 * 0)) =
      act.smul 0 (f.toFun (cokerMk M (fun _ => 0))) at h
    change f.toFun (cokerMk M (fun _ => 0)) = 0
    simpa [act.zero_smul] using h
  map_add' v w := f.map_add (cokerMk M v) (cokerMk M w)

lemma onVec_repr {R N : Type} [CommRing R] [AddCommGroup N]
    {act : ModAction R N} {r m : Nat} {M : Fin r → Fin m → R}
    (f : CokerHom act M) (v : Fin r → R) :
    onVec f v = ∑ i, act.smul (v i) (onVec f (basisVec R i)) := by
  classical
  have hv : v = ∑ i : Fin r, fun j => v i * basisVec R i j := by
    funext j
    simp [Finset.sum_apply, basisVec, mul_ite]
  calc
    onVec f v = onVec f (∑ i : Fin r, fun j => v i * basisVec R i j) :=
      congrArg (onVec f) hv
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      exact f.map_smul (v i) (cokerMk M (basisVec R i))

def actionHom {R N : Type} [CommRing R] [AddCommGroup N]
    (act : ModAction R N) (a : R) : N →+ N where
  toFun := act.smul a
  map_zero' := act.smul_zero a
  map_add' := act.smul_add a

def vecSum {R N : Type} [CommRing R] [AddCommGroup N]
    {r : Nat} (act : ModAction R N) (b : Fin r → N) : (Fin r → R) →+ N where
  toFun v := ∑ i, act.smul (v i) (b i)
  map_zero' := by simp [act.zero_smul]
  map_add' v w := by simp only [Pi.add_apply, act.add_smul, Finset.sum_add_distrib]

lemma vecSum_smul {R N : Type} [CommRing R] [AddCommGroup N]
    {r : Nat} (act : ModAction R N) (b : Fin r → N) (a : R) (v : Fin r → R) :
    vecSum act b (fun i => a * v i) = act.smul a (vecSum act b v) := by
  change (∑ i, act.smul (a * v i) (b i)) = act.smul a (∑ i, act.smul (v i) (b i))
  simp only [act.mul_smul]
  exact (map_sum (actionHom act a) _ _).symm

lemma coker_col_zero {R : Type} [CommRing R] {r m : Nat} (M : Fin r → Fin m → R)
    (j : Fin m) : cokerMk M (fun i => M i j) = cokerMk M 0 := by
  classical
  apply Quotient.sound
  change CokerRel M (fun i => M i j) 0
  refine ⟨basisVec R j, fun i => ?_⟩
  rw [sum_eq]
  simp [basisVec, mul_ite]

lemma basis_map {L K : Type} [CommRing L] [CommRing K] (φ : RingMap L K)
    {r : Nat} (i : Fin r) :
    (fun j => φ.toFun (basisVec L i j)) = basisVec K i := by
  funext j
  by_cases h : j = i <;> simp [basisVec, h, φ.map_zero, φ.map_one]

lemma cokerHom_eq {R N : Type} [CommRing R] [AddCommGroup N]
    {act : ModAction R N} {r m : Nat} {M : Fin r → Fin m → R}
    (f g : CokerHom act M) (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

lemma partThree : Part3 := by
  classical
  intro L K N hL hK hN φ act r m M_L
  dsimp only
  intro f
  let M_K : Fin r → Fin m → K := fun i j => φ.toFun (M_L i j)
  let b : Fin r → N := fun i => onVec f (basisVec L i)
  let F := vecSum act b
  have hcompat (v : Fin r → L) :
      F (fun i => φ.toFun (v i)) = onVec f v := (onVec_repr f v).symm
  have hcol (j : Fin m) : F (fun i => M_K i j) = 0 := by
    rw [show F (fun i => M_K i j) = onVec f (fun i => M_L i j) from hcompat _]
    change f.toFun (cokerMk M_L (fun i => M_L i j)) = 0
    rw [coker_col_zero]
    exact map_zero (onVec f)
  have hrel (v w : Fin r → K) (h : CokerRel M_K v w) : F v = F w := by
    obtain ⟨u, hu⟩ := h
    have he : v - w = ∑ j : Fin m, fun i => u j * M_K i j := by
      funext i
      simp only [Pi.sub_apply, Finset.sum_apply]
      rw [hu i, sum_eq]
      simp only [mul_comm]
    have hz : F (v - w) = 0 := by
      rw [he, map_sum]
      apply Finset.sum_eq_zero
      intro j hj
      change vecSum act b (fun i => u j * M_K i j) = 0
      rw [vecSum_smul, show vecSum act b (fun i => M_K i j) = 0 from hcol j,
        act.smul_zero]
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  let g : CokerHom act M_K :=
    { toFun := Quotient.lift F (fun v w h => hrel v w h)
      map_add := by
        intro x y
        refine Quotient.inductionOn₂ x y ?_
        intro v w
        change F (v + w) = F v + F w
        exact map_add F v w
      map_smul := by
        intro a x
        refine Quotient.inductionOn x ?_
        intro v
        exact vecSum_smul act b a v }
  have hg (x : Coker L r m M_L) : g.toFun (baseChangeMap φ M_L x) = f.toFun x := by
    refine Quotient.inductionOn x ?_
    intro v
    exact hcompat v
  refine ⟨g, hg, ?_⟩
  intro g' hg'
  apply cokerHom_eq
  funext x
  refine Quotient.inductionOn x ?_
  intro v
  change onVec g' v = F v
  rw [onVec_repr]
  change (∑ i, act.smul (v i) (onVec g' (basisVec K i))) =
    ∑ i, act.smul (v i) (b i)
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  change g'.toFun (cokerMk M_K (basisVec K i)) = f.toFun (cokerMk M_L (basisVec L i))
  have hh := hg' (cokerMk M_L (basisVec L i))
  change g'.toFun (cokerMk M_K (fun j => φ.toFun (basisVec L i j))) =
    f.toFun (cokerMk M_L (basisVec L i)) at hh
  rwa [basis_map φ i] at hh

end OMA.Aux_mo_279384

theorem OMA.solution : type_of% @OMA.S_mo_279384.main := by
  exact ⟨OMA.Aux_mo_279384.partOne, OMA.Aux_mo_279384.partTwo,
    OMA.Aux_mo_279384.partThree, OMA.Aux_mo_279384.partFour⟩
