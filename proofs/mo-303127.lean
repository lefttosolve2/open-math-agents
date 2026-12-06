import OMAStatements.S_mo_303127
import Mathlib

/-!
# Proof of mo-303127

Proves the Yoneda equivalence `ClassicalRep K G V ≃ PointsRep K G V` between
jointly continuous linear representations of a topological group `G` on `V`
and natural transformations of `G`-points on `V`-points over topological spaces.
-/

namespace OMA.P_mo_303127

open OMA.S_mo_303127

universe u

variable {K G V : Type u} [NontriviallyNormedField K] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [NormedAddCommGroup V] [NormedSpace K V] [CompleteSpace V]

private def toPoints (r : ClassicalRep K G V) : PointsRep K G V where
  act X _ g v := ⟨fun x => r.act (g x, v x), r.act.continuous.comp (g.continuous.prodMk v.continuous)⟩
  naturality f g v := by
    ext y
    rfl
  unit_act X _ v := by
    ext x
    exact r.unit_act (v x)
  mul_act X _ g h v := by
    ext x
    exact r.mul_act (g x) (h x) (v x)
  add_act X _ g v w := by
    ext x
    exact r.add_act (g x) (v x) (w x)
  scalar_act X _ g c v := by
    ext x
    exact r.scalar_act (g x) (c x) (v x)

omit [CompleteSpace V] in
private lemma points_eval (p : PointsRep K G V) {X : Type u} [TopologicalSpace X]
    (g : C(X, G)) (v : C(X, V)) (x : X) :
    (p.act (G × V) ContinuousMap.fst ContinuousMap.snd) (g x, v x) = p.act X g v x := by
  have hnat := p.naturality (g.prodMk v) ContinuousMap.fst ContinuousMap.snd
  have hf : ContinuousMap.fst.comp (g.prodMk v) = g := by
    ext y
    rfl
  have hs : ContinuousMap.snd.comp (g.prodMk v) = v := by
    ext y
    rfl
  rw [hf, hs] at hnat
  exact congrArg (fun f : C(X, V) => f x) hnat

omit [CompleteSpace V] in
private lemma act_const (p : PointsRep K G V) (g : G) (v : V) :
    (p.act (G × V) ContinuousMap.fst ContinuousMap.snd) (g, v) =
      p.act G (ContinuousMap.const G g) (ContinuousMap.const G v) 1 :=
  points_eval p (ContinuousMap.const G g) (ContinuousMap.const G v) 1

private def ofPoints (p : PointsRep K G V) : ClassicalRep K G V where
  act := p.act (G × V) ContinuousMap.fst ContinuousMap.snd
  unit_act v := by
    rw [show (1 : G) = (1 : C(G, G)) (1 : G) from rfl,
      show v = (ContinuousMap.const G v) (1 : G) from rfl,
      points_eval p (1 : C(G, G)) (ContinuousMap.const G v) 1,
      p.unit_act G (ContinuousMap.const G v)]
  mul_act g h v := by
    rw [act_const p (g * h) v, act_const p h v]
    have hact := points_eval p (ContinuousMap.const G g)
      (p.act G (ContinuousMap.const G h) (ContinuousMap.const G v)) 1
    dsimp only [ContinuousMap.const_apply] at hact
    change (p.act G (ContinuousMap.const G (g * h)) (ContinuousMap.const G v)) 1 =
      (p.act (G × V) ContinuousMap.fst ContinuousMap.snd)
        (g, (p.act G (ContinuousMap.const G h) (ContinuousMap.const G v)) 1)
    rw [hact]
    have hmul : ContinuousMap.const G (g * h) =
        ContinuousMap.const G g * ContinuousMap.const G h := by
      ext y
      rfl
    rw [hmul]
    exact congrArg (fun f : C(G, V) => f 1)
      (p.mul_act G (ContinuousMap.const G g) (ContinuousMap.const G h)
        (ContinuousMap.const G v))
  add_act g v w := by
    rw [act_const p g (v + w), act_const p g v, act_const p g w]
    have hsum : ContinuousMap.const G (v + w) =
        ContinuousMap.const G v + ContinuousMap.const G w := by
      ext y
      rfl
    rw [hsum]
    exact congrArg (fun f : C(G, V) => f 1)
      (p.add_act G (ContinuousMap.const G g) (ContinuousMap.const G v) (ContinuousMap.const G w))
  scalar_act g c v := by
    rw [act_const p g (c • v), act_const p g v]
    have hsc : ContinuousMap.const G (c • v) =
        scale K V (ContinuousMap.const G c) (ContinuousMap.const G v) := by
      ext y
      rfl
    rw [hsc]
    exact congrArg (fun f : C(G, V) => f 1)
      (p.scalar_act G (ContinuousMap.const G g) (ContinuousMap.const G c) (ContinuousMap.const G v))

omit [CompleteSpace V] in
private lemma pointsRep_ext {p q : PointsRep K G V} (h : p.act = q.act) : p = q := by
  rcases p with ⟨a1, _, _, _, _, _⟩
  rcases q with ⟨a2, _, _, _, _, _⟩
  dsimp only at h
  subst h
  rfl

omit [CompleteSpace V] in
theorem main_proof : ∃ e : ClassicalRep K G V ≃ PointsRep K G V,
    ∀ r (X : Type u) [TopologicalSpace X] (g : C(X, G)) (v : C(X, V)) (x : X),
      (e r).act X g v x = r.act (g x, v x) := by
  refine ⟨⟨toPoints, ofPoints, ?_, ?_⟩, fun r X _ g v x => rfl⟩
  · intro r
    cases r
    congr
  · intro p
    refine pointsRep_ext ?_
    funext X _ g v
    ext x
    exact points_eval p g v x

end OMA.P_mo_303127

theorem OMA.solution : type_of% @OMA.S_mo_303127.main := fun _K _G _V _ _ _ _ _ _ _ =>
  OMA.P_mo_303127.main_proof
