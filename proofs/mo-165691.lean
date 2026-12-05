import OMAStatements.S_mo_165691
import Mathlib

namespace OMA.S_mo_165691
noncomputable section

private lemma prepend_single {ι M : Type*} [AddCommGroup M] (i : ι) (w : List ι) (m : M) :
    prepend i (Finsupp.single w m) = Finsupp.single (i :: w) m := by
  simp [prepend, Finsupp.embDomain_single]

private lemma differential_zero {ι M : Type*} [AddCommGroup M] (act : ι → M →+ M) :
    ∀ w : List ι, differential act w 0 = 0
  | [] => rfl
  | i :: w => by
      simp [differential, differential_zero act w]

private lemma differential_add {ι M : Type*} [AddCommGroup M] (act : ι → M →+ M) :
    ∀ (w : List ι) (m1 m2 : M),
      differential act w (m1 + m2) = differential act w m1 + differential act w m2
  | [], _, _ => by simp [differential]
  | i :: w, m1, m2 => by
      simp only [differential, map_add, Finsupp.single_add, differential_add act w m1 m2]
      abel

private def diffHom {ι M : Type*} [AddCommGroup M] (act : ι → M →+ M) (w : List ι) :
    M →+ (List ι →₀ M) where
  toFun := differential act w
  map_zero' := differential_zero act w
  map_add' := differential_add act w

private def prependList {ι M : Type*} [AddCommGroup M] :
    List ι → (List ι →₀ M) →+ (List ι →₀ M)
  | [] => AddMonoidHom.id _
  | a :: p => (prepend a).comp (prependList p)

private lemma prependList_append_singleton {ι M : Type*} [AddCommGroup M] (j : ι) :
    ∀ (p : List ι) (z : List ι →₀ M),
      prependList (p ++ [j]) z = prependList p (prepend j z)
  | [], _ => rfl
  | a :: p, z => by
      simp only [List.cons_append, prependList, AddMonoidHom.comp_apply,
        prependList_append_singleton j p z]

private lemma lodayFace_zero {k ι M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (act : ι → M →+ M) (j : ι) (s : List ι) :
    ∀ (p : List ι) (m : M),
      lodayFace (fun _ _ => (0 : ι →₀ k)) act j s p m =
        prependList p (Finsupp.single s (act j m))
  | [], _ => rfl
  | a :: p, m => by
      simp only [lodayFace, Finsupp.sum_zero_index, add_zero, lodayFace_zero act j s p m,
        prependList, AddMonoidHom.comp_apply]

private lemma lodayBoundary_zero {k ι M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (act : ι → M →+ M) :
    ∀ (w p : List ι) (m : M),
      lodayBoundary (fun _ _ => (0 : ι →₀ k)) act p w m =
        prependList p (differential act w m)
  | [], p, _ => by
      simp [lodayBoundary, differential]
  | j :: s, p, m => by
      simp only [lodayBoundary, lodayFace_zero, lodayBoundary_zero act s (p ++ [j]) m,
        prependList_append_singleton, differential, map_sub]

private lemma prepend_mapRange {ι M : Type*} [AddCommGroup M] (f : M →+ M) (j : ι)
    (z : List ι →₀ M) :
    prepend j (Finsupp.mapRange f (map_zero f) z) =
      Finsupp.mapRange f (map_zero f) (prepend j z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
      change prepend j (Finsupp.mapRange.addMonoidHom f (x + y)) =
        Finsupp.mapRange.addMonoidHom f (prepend j (x + y))
      simp only [map_add]
      exact congrArg₂ (· + ·) hx hy
  | single w m =>
      rw [Finsupp.mapRange_single, prepend_single, prepend_single, Finsupp.mapRange_single]

private lemma differential_comm {ι M : Type*} [AddCommGroup M] (act : ι → M →+ M)
    (hcomm : ∀ i j m, act i (act j m) = act j (act i m)) (i : ι) :
    ∀ (w : List ι) (m : M),
      differential act w (act i m) =
        Finsupp.mapRange (act i) (map_zero _) (differential act w m)
  | [], _ => by simp [differential]
  | j :: w, m => by
      simp only [differential, hcomm j i m, differential_comm act hcomm i w m, prepend_mapRange]
      change Finsupp.single w (act i (act j m)) -
          Finsupp.mapRange.addMonoidHom (act i) (prepend j (differential act w m)) =
        Finsupp.mapRange.addMonoidHom (act i)
          (Finsupp.single w (act j m) - prepend j (differential act w m))
      rw [map_sub]
      change Finsupp.single w (act i (act j m)) - _ =
        Finsupp.mapRange (act i) (map_zero _) (Finsupp.single w (act j m)) - _
      rw [Finsupp.mapRange_single]

end
end OMA.S_mo_165691

theorem OMA.solution : type_of% @OMA.S_mo_165691.main := by
  intro k ι M _ _ _ action comm
  dsimp only
  set act : ι → M →+ M := fun i => (action i).toAddMonoidHom
  have hcomm : ∀ i j m, act i (act j m) = act j (act i m) := fun i j m => comm i j m
  let D : (List ι →₀ M) →+ (List ι →₀ M) := Finsupp.liftAddHom (OMA.S_mo_165691.diffHom act)
  have hD_single : ∀ w m, D (Finsupp.single w m) = OMA.S_mo_165691.differential act w m := by
    intro w m
    exact Finsupp.liftAddHom_apply_single (OMA.S_mo_165691.diffHom act) w m
  have hhomotopy : ∀ i z, D (OMA.S_mo_165691.prepend i z) + OMA.S_mo_165691.prepend i (D z) =
      Finsupp.mapRange (act i) (map_zero _) z := by
    intro i z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      change D (OMA.S_mo_165691.prepend i (x + y)) + OMA.S_mo_165691.prepend i (D (x + y)) =
        Finsupp.mapRange.addMonoidHom (act i) (x + y)
      simp only [map_add]
      calc D (OMA.S_mo_165691.prepend i x) + D (OMA.S_mo_165691.prepend i y) +
            (OMA.S_mo_165691.prepend i (D x) + OMA.S_mo_165691.prepend i (D y))
          = (D (OMA.S_mo_165691.prepend i x) + OMA.S_mo_165691.prepend i (D x)) +
            (D (OMA.S_mo_165691.prepend i y) + OMA.S_mo_165691.prepend i (D y)) := by abel
        _ = Finsupp.mapRange.addMonoidHom (act i) x + Finsupp.mapRange.addMonoidHom (act i) y :=
            congrArg₂ (· + ·) hx hy
    | single w m =>
      rw [OMA.S_mo_165691.prepend_single, hD_single, hD_single, Finsupp.mapRange_single]
      simp only [OMA.S_mo_165691.differential, sub_add_cancel]
  have hDD_single : ∀ w m, D (D (Finsupp.single w m)) = 0 := by
    intro w
    induction w with
    | nil =>
      intro m
      rw [hD_single]
      simp [OMA.S_mo_165691.differential]
    | cons i w ih =>
      intro m
      rw [hD_single]
      simp only [OMA.S_mo_165691.differential, map_sub]
      rw [← hD_single w m]
      have hh := hhomotopy i (D (Finsupp.single w m))
      rw [ih m, map_zero, add_zero] at hh
      rw [hh, hD_single, hD_single, OMA.S_mo_165691.differential_comm act hcomm i w m, sub_self]
  have hDD : ∀ z, D (D z) = 0 := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single w m => exact hDD_single w m
  refine ⟨D, hD_single, ?_, hDD, hhomotopy⟩
  intro w m
  rw [hD_single, OMA.S_mo_165691.lodayBoundary_zero act w [] m]
  rfl
