import OMAReductions.R_arxiv_2303_15610_R2
import Mathlib

/-! The two orders of the boundary arcs give explicit endpoint-prescribed permutations.
Credit: @billylubanski -/
namespace BoundaryPath
open OMA.S_arxiv_2303_15610 OMA.R_arxiv_2303_15610_R2
variable {n : ℕ}

abbrev Relation (B : Set (Edge n)) (u v : Fin n) : Prop :=
  ∀ e : Edge n, e.val = s(u,v) → e ∈ B

/-- The boundary together with the joining edge fits into a crossing-free edge set. -/
def BridgeOK (D : Drawing n) (B : Set (Edge n)) (a b : Fin n) (U V : List (Fin n)) : Prop :=
  ∃ C : Set (Edge n), B ⊆ C ∧ CrossingFree D C ∧
    ∀ x ∈ (a :: U).getLast?, ∀ y ∈ (V ++ [b]).head?, Relation C x y

theorem path_of_chain (D : Drawing n) (B : Set (Edge n)) (hB : CrossingFree D B)
    (l : List (Fin n)) (size : l.length = n) (nd : l.Nodup) (hn : 0 < n)
    (hc : l.IsChain (Relation B)) :
    ∃ p : Equiv.Perm (Fin n),
      p ⟨0, hn⟩ = l[0]'(by omega) ∧
      p ⟨n-1, by omega⟩ = l[n-1]'(by omega) ∧ CrossingFree D (PathEdges p) := by
  let f : Fin n → Fin n := fun i => l.get (Fin.cast size.symm i)
  have inj : Function.Injective f := l.nodup_iff_injective_get.mp nd |>.comp (Fin.cast_injective _)
  let p := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj)
  refine ⟨p, rfl, rfl, ?_⟩
  have sub : PathEdges p ⊆ B := by
    rintro e ⟨i, hi, he⟩
    exact (List.isChain_iff_getElem.mp hc i (by omega)) e he
  exact fun e he f hf => hB e (sub he) f (sub hf)

private theorem joinArcs (D : Drawing n) (B : Set (Edge n)) (a b : Fin n) (U V : List (Fin n))
    (hu : ((a :: U) ++ [b]).IsChain (Relation B))
    (hv : ((a :: V) ++ [b]).IsChain (Relation B))
    (size : ((a :: U) ++ (V ++ [b])).length = n)
    (nd : ((a :: U) ++ (V ++ [b])).Nodup)
    (bridge : BridgeOK D B a b U V) :
    ∃ (hn : 0 < n) (p : Equiv.Perm (Fin n)), p ⟨0,hn⟩ = a ∧
      p ⟨n-1,by omega⟩ = b ∧ CrossingFree D (PathEdges p) := by
  obtain ⟨C, sub, clean, hc⟩ := bridge
  let l := (a :: U) ++ (V ++ [b])
  have hn : 0 < n := by simp at size; omega
  have liftR : ∀ {u v}, Relation B u v → Relation C u v := fun h e he => sub (h e he)
  have chain : l.IsChain (Relation C) := by
    apply List.isChain_append.mpr
    exact ⟨(List.isChain_append.mp hu).1.imp (fun _ _ h => liftR h),
      hv.tail.imp (fun _ _ h => liftR h), hc⟩
  obtain ⟨p,hp,hq,good⟩ := path_of_chain D C clean l size nd hn chain
  refine ⟨hn,p,hp,?_,good⟩
  rw [hq]
  have last : n-1 = ((a :: U) ++ V).length := by simp at size ⊢; omega
  simp [l,last]

theorem eitherBridge (D : Drawing n) (B : Set (Edge n)) (a b : Fin n) (U V : List (Fin n))
    (hu : ((a :: U) ++ [b]).IsChain (Relation B))
    (hv : ((a :: V) ++ [b]).IsChain (Relation B))
    (size : ((a :: U) ++ (V ++ [b])).length = n)
    (nd : ((a :: U) ++ (V ++ [b])).Nodup)
    (clean : BridgeOK D B a b U V ∨ BridgeOK D B a b V U) :
    ∃ (hn : 0 < n) (p : Equiv.Perm (Fin n)), p ⟨0,hn⟩ = a ∧
      p ⟨n-1,by omega⟩ = b ∧ CrossingFree D (PathEdges p) := by
  obtain left|right := clean
  · exact joinArcs D B a b U V hu hv size nd left
  · have perm : (((a :: U) ++ (V ++ [b]))).Perm ((a :: V) ++ (U ++ [b])) := by
      simpa [List.append_assoc] using
        (((List.perm_append_comm (l₁ := U) (l₂ := V)).append_right [b]).cons a)
    exact joinArcs D B a b V U hv hu (perm.length_eq.symm.trans size) (perm.nodup_iff.mp nd) right
end BoundaryPath

theorem OMA.solution : OMA.R_arxiv_2303_15610_R2.H1 := by
  intro n hn D a b
  dsimp only
  intro h
  obtain ⟨B,U,V,hu,hv,size,nd,clean⟩ := h
  obtain ⟨_,p,hp,hq,good⟩ := BoundaryPath.eitherBridge D B a b U V hu hv size nd clean
  exact ⟨p,hp,hq,good⟩



