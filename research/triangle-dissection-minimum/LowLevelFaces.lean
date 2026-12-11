import LowLevelCard
import FourSealedDown
import NineMiddle
import FiveDownEdges
open Set OMA.S_oeis_a290653 Classical
namespace TriLower

def EntireMatch {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {T : Fin n→Set Plane}
    {d : Fin n} (D : DownTriangle b (T d)) (k : Fin 3) : Prop :=
  ∃ u, ∃ U : UpTriangle b (T u), U.a k = D.a k ∧
    T u ∩ {p | b.coord k p=U.a k}=T d ∩ {p | b.coord k p=U.a k}

theorem EntireMatch.same_axis {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {T : Fin n→Set Plane}
    (per : ∀ e d,e≠d → ∀ w : Plane,T d≠(fun x=>x+w) '' T e)
    {d : Fin n} {D : DownTriangle b (T d)} {k l : Fin 3}
    (K : EntireMatch D k) (L : EntireMatch D l) : k=l := by
  by_contra ne
  obtain ⟨u,U,uk,um⟩ := K
  obtain ⟨v,V,vl,vm⟩ := L
  obtain ⟨a,b'⟩ := base_widths U D (Ne.symm ne) uk um
  obtain ⟨c,d'⟩ := base_widths V D ne vl vm
  have uv : u=v := by
    by_contra neq
    obtain ⟨w,eq⟩ := U.translate_of_equal_width V (by linarith)
    exact per u v neq w eq
  subst v
  linarith [U.lower_unique V l,D.pos]

theorem entire_match_of_two {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {T : Fin n→Set Plane}
    {side : Fin n→ℕ} (shape : ∀ z,IsEquilateralTriangle (side z : ℝ) (T z))
    (cov : (⋃ z,T z)=convexHull ℝ (range b)) (dis : ∀ u v,u≠v → Disjoint (interior (T u)) (interior (T v)))
    (tile : ∀ z,OrientedTile b (T z))
    (D : ∀ z : {z : Fin n // ¬Nonempty (UpTriangle b (T z))},DownTriangle b (T z.val))
    {k : Fin 3} {h : ℝ} (pos : 0<h) (small : h<1)
    (two : (Finset.univ.filter fun z=>(tile z).level k=h).card=2) :
    ∃ d, (D d).a k=h ∧ EntireMatch (D d) k := by
  have Ulev {z} (U : UpTriangle b (T z)) : (tile z).level k=U.a k := by
    cases e : tile z with
    | inl V => exact V.lower_unique U k
    | inr E => exact (E.not_upright ⟨U⟩).elim
  have Dlev {z} (V : DownTriangle b (T z)) : (tile z).level k=V.a k := by
    cases e : tile z with
    | inl U => exact (V.not_upright ⟨U⟩).elim
    | inr E => exact congrFun (same_down_parameters E V).1 k
  obtain ⟨u,v,uv,eq⟩ := Finset.card_eq_two.mp two
  have both (z) : (tile z).level k=h ↔ z=u ∨ z=v := by
    have H := Finset.ext_iff.mp eq z
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton] using H
  have qu := (both u).mpr (Or.inl rfl)
  have qv := (both v).mpr (Or.inr rfl)
  have bal := signed_edge_balance b shape cov dis tile k h
  rw [←Finset.sum_filter,eq,Finset.sum_pair uv,if_neg pos.ne'] at bal
  suffices pair : ∃ u d, ∃ U : UpTriangle b (T u), ∃ E : DownTriangle b (T d),
      U.a k=h ∧ E.a k=h ∧ ∀ z, (tile z).level k=h → z=u ∨ z=d by
    obtain ⟨u,d,U,E,uke,eke,only⟩ := pair
    let ds : {z : Fin n // ¬Nonempty (UpTriangle b (T z))} := ⟨d,E.not_upright⟩
    have gh : (D ds).a k=h := (congrFun (same_down_parameters (D ds) E).1 k).trans eke
    refine ⟨ds,gh,u,U,uke.trans gh.symm,?_⟩
    rw [uke]
    apply match_upright_level b k pos small shape cov dis u d U uke (gh ▸ (D ds).capContact k)
    · intro z V ve
      rcases only z ((Ulev V).trans ve) with hh|rfl
      · exact hh
      · exact (E.not_upright ⟨V⟩).elim
    · intro z nd; exact ⟨_,(D ⟨z,nd⟩).capContact k⟩
    · intro z nd con
      have dh := upperContact_unique ((D ⟨z,nd⟩).capContact k) con
      exact (only z ((Dlev (D ⟨z,nd⟩)).trans dh)).resolve_left fun he => nd (he.symm ▸ Nonempty.intro U)
  cases tu : tile u with
  | inl U =>
    cases tv : tile v with
    | inl V =>
      simp [tu,tv] at bal
      change U.g+V.g=0 at bal
      linarith [U.pos,V.pos]
    | inr E =>
      exact ⟨u,v,U,E,(Ulev U).symm.trans qu,(Dlev E).symm.trans qv,fun z hz=>(both z).mp hz⟩
  | inr E =>
    cases tv : tile v with
    | inl V =>
      exact ⟨v,u,V,E,(Ulev V).symm.trans qv,(Dlev E).symm.trans qu,fun z hz=>((both z).mp hz).symm⟩
    | inr F =>
      simp [tu,tv] at bal
      change -E.g + -F.g=0 at bal
      linarith [E.pos,F.pos]

end TriLower
