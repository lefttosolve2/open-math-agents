import FullEdgeCounting
import PhysicalLatticeTable
import RealDissections

open Fig8 OMA.S_oeis_a290653 TriLower.LatticeTable
namespace TriLower.FullMatch

/-- All oppositely signed pairs with the same side length, indexed from upright to inverted. -/
def pairs {n : ℕ} (T : Fin n → Tile) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => 0 < (T p.1).d ∧ (T p.1).d = -(T p.2).d

@[simp] theorem mem_pairs {n : ℕ} {T : Fin n → Tile} {i j : Fin n} :
    (i,j) ∈ pairs T ↔ 0 < (T i).d ∧ (T i).d = -(T j).d := by simp [pairs]

/-- Equal and opposite widths leave at least two tiles unmatched in every nontrivial
certified dissection. Geometric full-edge matches are a subset of these pairs. -/
theorem pairs_budget {D n : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T) (hn : 2≤n) :
    2*(pairs T).card+2 ≤ n := by
  classical
  let E := pairs T
  have distinct : Function.Injective (fun i => (T i).d) := fun _ _ h => by
    by_contra ne; exact C.unique _ _ ne h
  have edge (p : Fin n × Fin n) (h : p∈E) : 0<(T p.1).d ∧ (T p.1).d = -(T p.2).d :=
    mem_pairs.mp h
  have fi : Set.InjOn Prod.fst (E : Set (Fin n × Fin n)) := by
    intro x hx y hy eq
    have l := edge x hx; have r := edge y hy
    have same : (T x.1).d=(T y.1).d := congrArg (fun i => (T i).d) eq
    exact Prod.ext eq (distinct (show (T x.2).d=(T y.2).d by omega))
  have si : Set.InjOn Prod.snd (E : Set (Fin n × Fin n)) := by
    intro x hx y hy eq
    have l := edge x hx; have r := edge y hy
    have same : (T x.2).d=(T y.2).d := congrArg (fun i => (T i).d) eq
    exact Prod.ext (distinct (show (T x.1).d=(T y.1).d by omega)) eq
  let U := E.image Prod.fst
  let V := E.image Prod.snd
  have dv : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp hi
    obtain ⟨y,hy,g⟩ := Finset.mem_image.mp hj
    have l := edge x hx; have r := edge y hy
    have same := congrArg (fun i => (T i).d) (e.trans g.symm)
    omega
  have pos : 0<D := by
    let i : Fin n := ⟨0,by omega⟩
    obtain ⟨a,b,sum⟩ := C.bounded i
    have nz := C.nonzero i
    omega
  obtain ⟨outer,shape,cover,apart,per⟩ := C.physical pos
  obtain ⟨P,metric⟩ := real_dissection_profile outer shape cover apart per
  have scale : (D:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  have opposite (x : Fin n × Fin n) (hx : x∈E) : P.p x.1 + P.p x.2 = 0 := by
    obtain ⟨up,e⟩ := edge x hx
    have ne : x.1≠x.2 := by intro h; rw [h] at e up; omega
    have absw := mul_right_cancel₀ scale ((metric x.1).trans (by
      rw [e,Int.natAbs_neg]; exact (metric x.2).symm))
    rcases abs_eq_abs.mp absw with eq|eq
    · exact (ne (P.distinct eq)).elim
    · linarith
  have sums : (∑ i ∈ U,P.p i)+(∑ i ∈ V,P.p i)=0 := by
    dsimp [U,V]
    rw [Finset.sum_image fi,Finset.sum_image si,←Finset.sum_add_distrib]
    exact Finset.sum_eq_zero opposite
  have rem : ∑ i ∈ Finset.univ \ (U∪V),P.p i = 1 := by
    have h := Finset.sum_sdiff (f:=P.p) (Finset.subset_univ (U ∪ V))
    rw [Finset.sum_union dv,sums,add_zero,P.total_signed] at h
    exact h
  have small (i) : P.p i<1 := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨j,ne⟩ := exists_ne i
    have rest := Finset.single_le_sum (f:=fun r => (P.p r)^2) (fun r _ => sq_nonneg _)
      (show j ∈ Finset.univ.erase i from Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)
    have sum := Finset.sum_erase_add (s:=Finset.univ) (fun r => (P.p r)^2) (Finset.mem_univ i)
    have plus := sq_pos_of_ne_zero (P.nonzero j)
    nlinarith only [rest,sum,plus,P.area,sq_nonneg (P.p i-1)]
  have two := two_unmatched_widths (by norm_num : (0:ℝ)<1) (fun i _ => small i) rem
  have count := Finset.card_sdiff_of_subset (Finset.subset_univ (U ∪ V))
  have pair_count := Finset.card_union_of_disjoint dv
  have ucard : U.card=E.card := Finset.card_image_of_injOn fi
  have vcard : V.card=E.card := Finset.card_image_of_injOn si
  have contained : (U ∪ V).card ≤ n := by simpa using Finset.card_le_card (Finset.subset_univ (U ∪ V))
  simp only [Finset.card_univ,Fintype.card_fin] at count
  change 2*E.card+2 ≤ n
  omega

end TriLower.FullMatch
#print axioms TriLower.FullMatch.pairs_budget
