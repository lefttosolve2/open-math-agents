import OMAStatements.S_mo_439747
import Mathlib

/-!
# Splitting the inverse norm system after removing transient torsion

Change a lift by a torsion element and the next lower norm is
unchanged. This gives an exact inverse on compatible sequences.
Taking differences from chosen sections gives the product coordinates.
Continuity of the inverse follows from compactness and Hausdorffness.
-/

namespace OMA.P439747
open OMA.S_mo_439747

variable {U V : ℕ → Type} [∀ n, AddCommGroup (U n)] [∀ n, AddCommGroup (V n)]
    (N : ∀ n, U (n+1) →+ U n) (f : ∀ n, V (n+1) →+ V n)
    (q : ∀ n, U n →+ V n) (s : ∀ n, V n →+ V (n+1))
    (hr : ∀ n x, f n (s n x) = x)
    (hc : ∀ n x, f n (q (n+1) x) = q n (N n x))

def quotMap (hc : ∀ n x, f n (q (n+1) x) = q n (N n x)) :
    limit N →+ limit f where
  toFun x := ⟨fun n => q n (x.val n),fun n => (hc _ _).trans (congrArg (q n) (x.property n))⟩
  map_zero' := by apply Subtype.ext; funext n; exact map_zero _
  map_add' := by intro x y; apply Subtype.ext; funext n; exact map_add _ _ _

include hc in
lemma quotientBijection (hs : ∀ n, Function.Surjective (q n))
    (hz : ∀ n x, q (n+1) x = 0 → N n x = 0) :
    Function.Bijective (quotMap N f q hc) := by
  have eq (n) (x y : U (n+1)) (h : q (n+1) x = q (n+1) y) : N n x = N n y := by
    have hh := hz n (x-y) (by rw [map_sub,h,sub_self])
    rwa [map_sub,sub_eq_zero] at hh
  constructor
  · intro x y h
    apply Subtype.ext
    funext n
    rw [← x.property n,← y.property n]
    exact eq n _ _ (congrArg (fun a : limit f => a.val (n+1)) h)
  · intro v
    choose y hy using fun n => hs n (v.val n)
    let z := fun n => N n (y (n+1))
    have hq (n) : q n (z n) = v.val n := by
      unfold z
      rw [← hc,hy,v.property n]
    have hz' : z ∈ limit N := by
      intro n
      exact eq n (z (n+1)) (y (n+1)) ((hq _).trans (hy _).symm)
    exact ⟨⟨z,hz'⟩,Subtype.ext (funext hq)⟩

def coords (hr : ∀ n x, f n (s n x) = x) :
    limit f →+ (V 0 × ∀ n, (f n).ker) where
  toFun v := (v.val 0, fun n => ⟨v.val (n+1)-s n (v.val n),by
    rw [AddMonoidHom.mem_ker,map_sub,hr,v.property n,sub_self]⟩)
  map_zero' := by
    refine Prod.ext rfl ?_
    funext n
    apply Subtype.ext
    change 0 - s n 0 = 0
    simp
  map_add' := by
    intro x y
    refine Prod.ext rfl ?_
    funext n
    apply Subtype.ext
    change (x.val (n+1)+y.val (n+1)) - s n (x.val n+y.val n) = _ + _
    rw [map_add]
    dsimp
    abel

include hr in
lemma coordBijection : Function.Bijective (coords f s hr) := by
  constructor
  · intro x y he
    apply Subtype.ext
    funext n
    induction n with
    | zero => exact congrArg Prod.fst he
    | succ n ih =>
      have h : x.val (n+1)-s n (x.val n) = y.val (n+1)-s n (y.val n) :=
        congrArg (fun a : V 0 × ∀ k, (f k).ker => (a.2 n).val) he
      rw [ih] at h
      exact sub_left_inj.mp h
  · rintro ⟨a,b⟩
    let y : ∀ n, V n := Nat.rec (motive:=V) a (fun n z => (b n).val + s n z)
    have hy (n) : y (n+1) = (b n).val + s n (y n) := rfl
    have h : y ∈ limit f := by
      intro n
      have hn : f n (b n).val = 0 := (b n).property
      rw [hy,map_add,hr,hn,zero_add]
    refine ⟨⟨y,h⟩,Prod.ext rfl ?_⟩
    funext n
    apply Subtype.ext
    exact add_sub_cancel_right _ _

end OMA.P439747

open OMA.S_mo_439747 OMA.P439747

theorem OMA.solution : type_of% @OMA.S_mo_439747.main := by
  intro U V _ _ _ _ _ _ _ _ N f q s cN cq cs hq hr hc hz
  have hclosed : IsClosed (limit N : Set (∀ n, U n)) := by
    change IsClosed {x : ∀ n, U n | ∀ i, N i (x (i+1)) = x i}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_eq ((cN i).comp (continuous_apply _)) (continuous_apply _)
  let _ : CompactSpace (limit N) := isCompact_iff_compactSpace.mp hclosed.isCompact
  let e := (AddEquiv.ofBijective (quotMap N f q hc)
    (quotientBijection N f q hc hq hz)).trans
      (AddEquiv.ofBijective (coords f s hr) (coordBijection f s hr))
  have cq' (n) : Continuous (fun x : limit N => q n (x.val n)) :=
    (cq n).comp ((continuous_apply n).comp continuous_subtype_val)
  have he : Continuous e.toEquiv := by
    refine (cq' 0).prodMk ?_
    refine continuous_pi fun i => ?_
    exact ((cq' (i+1)).sub ((cs i).comp (cq' i))).subtype_mk _
  let r := he.homeoOfEquivCompactToT2
  let d : limit N ≃ₜ+ (V 0 × ∀ n, (f n).ker) :=
    { toAddEquiv := e
      continuous_toFun := he
      continuous_invFun := r.continuous_invFun }
  exact ⟨d,fun _ => ⟨rfl,fun _ => rfl⟩⟩
