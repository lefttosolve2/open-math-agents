import OMAStatements.S_mo_165691
import Mathlib

namespace OMA.S_mo_165691
namespace Sol

variable {ι M : Type*} [AddCommGroup M]

lemma prepend_eq (i : ι) (z : List ι →₀ M) :
    prepend i z = Finsupp.mapDomain (List.cons i) z := by
  have h : prepend i z = Finsupp.embDomain ⟨List.cons i, List.cons_injective⟩ z := rfl
  rw [h, Finsupp.embDomain_eq_mapDomain]
  rfl

lemma prepend_single (i : ι) (w : List ι) (m : M) :
    prepend i (Finsupp.single w m) = Finsupp.single (i :: w) m := by
  rw [prepend_eq, Finsupp.mapDomain_single]

noncomputable def diffHom (act : ι → M →+ M) : List ι → (M →+ (List ι →₀ M))
  | [] => 0
  | i :: w => (Finsupp.singleAddHom w).comp (act i) - (prepend i).comp (diffHom act w)

lemma diffHom_apply (act : ι → M →+ M) (w : List ι) (m : M) :
    diffHom act w m = differential act w m := by
  induction w generalizing m with
  | nil => simp [diffHom, differential]
  | cons i w ih => simp [diffHom, differential, ih]

noncomputable def D (act : ι → M →+ M) : (List ι →₀ M) →+ (List ι →₀ M) :=
  Finsupp.liftAddHom (diffHom act)

lemma D_single (act : ι → M →+ M) (w : List ι) (m : M) :
    D act (Finsupp.single w m) = differential act w m := by
  rw [D, Finsupp.liftAddHom_apply_single, diffHom_apply]

lemma D_prepend (act : ι → M →+ M) (i : ι) (z : List ι →₀ M) :
    D act (prepend i z) + prepend i (D act z) = Finsupp.mapRange (act i) (map_zero _) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.mapRange_add', ← hf, ← hg]
    simp only [map_add]
    abel
  | single w m =>
    rw [prepend_single, D_single, D_single, differential, Finsupp.mapRange_single]
    abel

lemma differential_act (act : ι → M →+ M)
    (comm : ∀ i j m, act i (act j m) = act j (act i m)) (i : ι) (w : List ι) (m : M) :
    differential act w (act i m) = Finsupp.mapRange (act i) (map_zero _) (differential act w m) := by
  induction w generalizing m with
  | nil => simp [differential]
  | cons j w ih =>
    rw [differential, differential, Finsupp.mapRange_sub', Finsupp.mapRange_single, ih,
      prepend_eq, prepend_eq, Finsupp.mapDomain_mapRange _ _ _ _ (map_add (act i)), comm j i m]

lemma D_differential (act : ι → M →+ M)
    (comm : ∀ i j m, act i (act j m) = act j (act i m)) (w : List ι) (m : M) :
    D act (differential act w m) = 0 := by
  induction w generalizing m with
  | nil => simp [differential]
  | cons i w ih =>
    have h := D_prepend act i (differential act w m)
    rw [ih, map_zero, add_zero] at h
    rw [differential, map_sub, D_single, h, differential_act act comm, sub_self]

lemma D_D (act : ι → M →+ M)
    (comm : ∀ i j m, act i (act j m) = act j (act i m)) (z : List ι →₀ M) :
    D act (D act z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | single w m => rw [D_single, D_differential act comm]

variable {k : Type*} [Field k] [Module k M]

lemma lodayFace_zero (act : ι → M →+ M) (j : ι) (s p : List ι) (m : M) :
    lodayFace (fun _ _ => (0 : ι →₀ k)) act j s p m = Finsupp.single (p ++ s) (act j m) := by
  induction p with
  | nil => simp [lodayFace]
  | cons a p ih => simp [lodayFace, ih, prepend_single]

lemma lodayBoundary_zero (act : ι → M →+ M) (p w : List ι) (m : M) :
    lodayBoundary (fun _ _ => (0 : ι →₀ k)) act p w m
      = Finsupp.mapDomain (fun x => p ++ x) (differential act w m) := by
  induction w generalizing p with
  | nil => rw [lodayBoundary, differential, Finsupp.mapDomain_zero]
  | cons j s ih =>
    rw [lodayBoundary, lodayFace_zero, ih, differential, Finsupp.mapDomain_sub,
      Finsupp.mapDomain_single, prepend_eq, ← Finsupp.mapDomain_comp]
    congr 2
    funext x
    simp

end Sol
end OMA.S_mo_165691

theorem OMA.solution : type_of% @OMA.S_mo_165691.main := by
  intro k ι M _ _ _ action comm act
  refine ⟨OMA.S_mo_165691.Sol.D act, ?_, ?_, ?_, ?_⟩
  · intro w m
    exact OMA.S_mo_165691.Sol.D_single act w m
  · intro w m
    rw [OMA.S_mo_165691.Sol.D_single, OMA.S_mo_165691.Sol.lodayBoundary_zero]
    exact Finsupp.mapDomain_id.symm
  · intro z
    exact OMA.S_mo_165691.Sol.D_D act (fun i j m => comm i j m) z
  · intro i z
    exact OMA.S_mo_165691.Sol.D_prepend act i z
