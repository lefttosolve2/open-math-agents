import LowLevelFaces
import ProfileTile
open Set OMA.S_oeis_a290653 Classical
namespace TriLower

theorem EntireMatch.has_opposite {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {T : Fin n→Set Plane}
    (tile : ∀ z,OrientedTile b (T z)) {d : Fin n} {D : DownTriangle b (T d)} {k : Fin 3}
    (match_ : EntireMatch D k) : (tile d).signedWidth<0 ∧ ∃ u,(tile u).signedWidth = -(tile d).signedWidth := by
  obtain ⟨u,U,uk,um⟩ := match_
  obtain ⟨l,lk⟩ := exists_ne k
  obtain ⟨a,c⟩ := base_widths U D lk uk um
  have w : U.g=D.g := by linarith
  have dh : (tile d).signedWidth= -D.g := by
    cases e : tile d with
    | inl V => exact (D.not_upright ⟨V⟩).elim
    | inr E => exact congrArg Neg.neg (same_down_parameters E D).2
  have uh : (tile u).signedWidth=U.g := by
    cases e : tile u with
    | inl V =>
      have eq : U.a=V.a := funext (U.lower_unique V)
      change V.g=U.g
      linarith [U.sum_lower,eq ▸ V.sum_lower]
    | inr E => exact (E.not_upright ⟨U⟩).elim
  rw [dh]
  refine ⟨neg_neg_of_pos D.pos,u,?_⟩
  simpa only [neg_neg] using uh.trans w

theorem physical_match_count {b : AffineBasis (Fin 3) ℝ Plane} {T : Fin 14→Set Plane}
    {side : Fin 14→ℕ} (shape : ∀ z,IsEquilateralTriangle (side z : ℝ) (T z))
    (cov : (⋃ z,T z)=convexHull ℝ (range b)) (dis : ∀ u v,u≠v → Disjoint (interior (T u)) (interior (T v)))
    (per : ∀ u v,u≠v → ∀ w : Plane,T v≠(fun x=>x+w) '' T u)
    (tile : ∀ z,OrientedTile b (T z))
    (D : ∀ z : {z : Fin 14 // ¬Nonempty (UpTriangle b (T z))}, DownTriangle b (T z.val))
    (owner : Fin 3 ↪ Fin 14) (corner : ∀ j,b j∈T (owner j))
    (S : Finset (Fin 3)) (high : ∀ i∈S,5≤((Finset.univ.image fun z=>(tile z).level i).erase 0).card) :
    3*S.card≤(Finset.univ.filter fun v=>(tile v).signedWidth<0 ∧ ∃u,(tile u).signedWidth= -(tile v).signedWidth).card := by
  classical
  have sub (v) : T v⊆convexHull ℝ (range b) := cov ▸ subset_iUnion T v
  have source (i : Fin 3) : 2≤(Finset.univ.filter fun z=>(tile z).level i=0).card := by
    obtain ⟨j,k,ij,ik,jk⟩ : ∃ j k : Fin 3,i≠j ∧ i≠k ∧ j≠k := by fin_cases i <;> decide
    have z (l) (il : i≠l) := ((tile _).corner_iff (sub _) l).mp (corner l) i il
    have inc : {owner j,owner k}⊆Finset.univ.filter (fun v=>(tile v).level i=0) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · simp [z j ij]
      · obtain rfl := Finset.mem_singleton.mp hx
        simp [z k ik]
    simpa [owner.injective.ne jk] using Finset.card_le_card inc
  have upper (i : Fin 3) (v : Fin 14) : (tile v).level i<1 := by
    have bound := ((tile v).level_bounds (sub v) i).2.2
    cases eq : tile v with
    | inl U =>
      rw [eq] at bound
      change U.a i+U.g≤1 at bound
      change U.a i<1
      linarith [U.pos]
    | inr V => exact (V.upper_inside (sub v) i).2
  choose h hi domain using fun k : S=>three_doubleton_levels
    (fun z=>(tile z).level k.val) (fun z=>(tile z).signedWidth) (fun z=>(tile z).signed_ne_zero)
    (fun z=>(tile z).level_nonneg (sub _) _) (upper k.val)
    (fun l=>signed_edge_balance b shape cov dis tile k.val l) (source k.val) (high k.val k.property)
  choose d de match_ using fun (k : S) l=>entire_match_of_two shape cov dis tile D
    (k:=k.val) (h:=h k l) (domain k l).1 (domain k l).2.1 (domain k l).2.2
  let E := {z : Fin 14 // ¬Nonempty (UpTriangle b (T z))}
  let P := Finset.univ.filter fun v=>(tile v).signedWidth<0 ∧ ∃u,(tile u).signedWidth= -(tile v).signedWidth
  let F (p : S × Fin 3) : P := ⟨(d p.1 p.2).val, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(match_ p.1 p.2).has_opposite tile⟩⟩
  have inj : Function.Injective F := by
    rintro ⟨k,l⟩ ⟨j,m⟩ eq
    have dd : d k l=d j m := Subtype.ext (congrArg (fun a : P=>a.val) eq)
    have kj : k=j := Subtype.ext ((match_ k l).same_axis per (dd.symm ▸ match_ j m))
    subst j
    have lm : l=m := hi k ((de k l).symm.trans ((congrArg (fun v:E=>(D v).a k.val) dd).trans (de k m)))
    exact lm ▸ rfl
  have many := Fintype.card_le_of_injective F inj
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.mul_comm _ 3,P] using many

end TriLower
