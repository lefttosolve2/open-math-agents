import OMAStatements.S_mo_181188
import Mathlib

open CategoryTheory

namespace G5aux181188

open OMA.S_mo_181188

/-- Tuples of naturals with pairwise distance at most one. -/
def X0 : SSet.{0} where
  obj k := {f : Fin (k.unop.len + 1) → ℕ // ∀ i j, f i ≤ f j + 1}
  map g := TypeCat.ofHom (fun f => ⟨fun i => f.1 (g.unop.toOrderHom i), fun i j => f.2 _ _⟩)
  map_id k := by
    ext
    rfl
  map_comp f g := by
    ext
    rfl

abbrev V0 : Type := X0.obj (Opposite.op (SimplexCategory.mk 0))

def phi (v : V0) : ℕ := v.1 0

def vtx (n : ℕ) : V0 := ⟨fun _ => n, fun _ _ => Nat.le_succ n⟩

lemma phi_vtx (n : ℕ) : phi (vtx n) = n := rfl

lemma edge_phi {a b : V0} (h : Edge X0 a b) : phi a ≤ phi b + 1 ∧ phi b ≤ phi a + 1 := by
  obtain ⟨e, rfl, rfl⟩ := h
  exact ⟨e.2 _ _, e.2 _ _⟩

def edg (n : ℕ) : X0.obj (Opposite.op (SimplexCategory.mk 1)) :=
  ⟨fun i => n + i.val, fun i j => by
    have h1 : i.val < 2 := i.isLt
    have h2 : j.val < 2 := j.isLt
    show n + i.val ≤ n + j.val + 1
    omega⟩

lemma edge_vtx (n : ℕ) : Edge X0 (vtx n) (vtx (n + 1)) := by
  refine ⟨edg n, ?_, ?_⟩
  · apply Subtype.ext
    funext i
    obtain ⟨i, hi⟩ := i
    have h0 : i = 0 := Nat.lt_one_iff.mp hi
    subst h0
    first | rfl | decide
  · apply Subtype.ext
    funext i
    obtain ⟨i, hi⟩ := i
    have h0 : i = 0 := Nat.lt_one_iff.mp hi
    subst h0
    first | rfl | decide

lemma conn (n : ℕ) : ConnectedByEdges X0 (vtx 0) (vtx n) := by
  induction n with
  | zero => exact Relation.EqvGen.refl _
  | succ n ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (edge_vtx n))

abbrev PV : Type := (degreewiseProduct (fun _ : ℕ => X0)).obj (Opposite.op (SimplexCategory.mk 0))

def toFam (a : PV) : ℕ → V0 := a

lemma edge_prod {a b : PV} (h : Edge (degreewiseProduct (fun _ : ℕ => X0)) a b) (n : ℕ) :
    Edge X0 (toFam a n) (toFam b n) := by
  obtain ⟨e, h1, h2⟩ := h
  exact ⟨e n, congrFun h1 n, congrFun h2 n⟩

lemma bounded {a b : PV} (h : ConnectedByEdges (degreewiseProduct (fun _ : ℕ => X0)) a b) :
    ∃ L : ℕ, ∀ n, phi (toFam a n) ≤ phi (toFam b n) + L ∧ phi (toFam b n) ≤ phi (toFam a n) + L := by
  induction h with
  | rel x y hxy => exact ⟨1, fun n => edge_phi (edge_prod hxy n)⟩
  | refl x => exact ⟨0, fun n => ⟨le_rfl, le_rfl⟩⟩
  | symm x y _ ih =>
    obtain ⟨L, hL⟩ := ih
    exact ⟨L, fun n => ⟨(hL n).2, (hL n).1⟩⟩
  | trans x y z _ _ ih1 ih2 =>
    obtain ⟨L1, h1⟩ := ih1
    obtain ⟨L2, h2⟩ := ih2
    refine ⟨L1 + L2, fun n => ⟨?_, ?_⟩⟩
    · have := (h1 n).1
      have := (h2 n).1
      omega
    · have := (h1 n).2
      have := (h2 n).2
      omega

theorem contra : ¬ (type_of% @OMA.S_mo_181188.main) := by
  intro h
  have hc := h (fun _ : ℕ => X0) (fun _ => vtx 0) (fun n => vtx n) (fun n => conn n)
  obtain ⟨L, hL⟩ := bounded hc
  have h1 := (hL (L + 1)).2
  have h2 : phi (vtx (L + 1)) ≤ phi (vtx 0) + L := h1
  rw [phi_vtx, phi_vtx] at h2
  omega

end G5aux181188

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181188.main) := G5aux181188.contra
