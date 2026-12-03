import OMAStatements.S_arxiv_1906_09006
import Mathlib

namespace OMA.Aux190609006

open OMA.S_arxiv_1906_09006

def P : Operad :=
  ⟨fun _ => Unit, (), fun _ _ => (), fun _ _ => (), fun _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

def A : OpAlgebra P :=
  ⟨ℕ, fun {n} _ x => ∑ i : Fin n, x i, fun x => by simp,
    fun {k j} c d x => by
      rw [← Equiv.sum_comp finSigmaFinEquiv x, Fintype.sum_sigma],
    fun e c x => (Equiv.sum_comp e x).symm⟩

def u2 : P.ops 2 := ()

def dbl : EndOp P 1 where
  app := fun B x => B.act u2 (fun _ => x 0)
  naturality := fun B C f x => f.map_act u2 (fun _ => x 0)

end OMA.Aux190609006

open OMA.S_arxiv_1906_09006 OMA.Aux190609006 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1906_09006.main) := by
  intro h
  obtain ⟨c, hc⟩ := (h P 1).2 dbl
  have h1 := congrArg (fun e : EndOp P 1 => e.app A (fun _ => (1 : ℕ))) hc
  change (∑ i : Fin 1, (1 : ℕ)) = ∑ i : Fin 2, (1 : ℕ) at h1
  simp at h1
