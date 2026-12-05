import OMAStatements.S_arxiv_2604_07237
import Mathlib

open OMA.S_arxiv_2604_07237 SimpleGraph

/- Kitsios, arXiv:2604.07237, Lemma 3.4. Use twice the requested scale
so that distinct components have a common separation bound strictly above r. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_07237.main := by
  classical
  intro X _ d _ covers r hr
  obtain ⟨U, N, hcover, hcard⟩ := covers (2*r) (by positivity)
  let G (i : Fin (d+1)) := stepGraph (2*r) (U i)
  let tile (i) (C : (G i).ConnectedComponent) : Set X := Subtype.val '' C.supp
  refine ⟨fun i => Set.range (tile i), (N:ℝ) * (2*r), ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i,hi⟩ := hcover x
    let u : U i := ⟨x,hi⟩
    let C := (G i).connectedComponentMk u
    exact ⟨i, tile i C, ⟨C,rfl⟩, u, rfl, rfl⟩
  · rintro i _ ⟨C,rfl⟩ _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have hc := hcard i C
    have hfin : C.supp.Finite := Set.encard_lt_top_iff.mp (hc.trans_lt (WithTop.coe_lt_top _))
    let _ : Fintype C := hfin.fintype
    have bound : Fintype.card C ≤ N := by
      change ENat.card C ≤ _ at hc
      rw [ENat.card_eq_coe_fintype_card] at hc
      exact_mod_cast hc
    let P := (C.reachable_toSimpleGraph hx hy).some.toPath
    have distWalk {a b : C} (w : C.toSimpleGraph.Walk a b) :
        dist a.val.val b.val.val ≤ (w.length : ℝ) * (2*r) := by
      induction w with
      | nil => simp
      | @cons a b c edge w ih =>
        have he : dist a.val.val b.val.val ≤ 2*r := edge.2
        calc
          _ ≤ dist a.val.val b.val.val + dist b.val.val c.val.val := dist_triangle _ _ _
          _ ≤ _ := by simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]; linarith
    exact (distWalk P.val).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (P.property.length_lt.le.trans bound)) (by positivity))
  · rintro i _ _ ⟨C,rfl⟩ ⟨D,rfl⟩ hne
    refine ⟨2*r, by linarith, ?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have hCD : C ≠ D := fun h => hne (congrArg (tile i) h)
    have hxy : x ≠ y := by
      rintro rfl
      exact hCD (((C.mem_supp_iff _).mp hx).symm.trans ((D.mem_supp_iff _).mp hy))
    by_contra! hdist
    have edge : (G i).Adj x y := ⟨hxy,hdist.le⟩
    have hyC := C.mem_supp_of_adj_mem_supp hx edge
    exact hCD (((C.mem_supp_iff _).mp hyC).symm.trans ((D.mem_supp_iff _).mp hy))
