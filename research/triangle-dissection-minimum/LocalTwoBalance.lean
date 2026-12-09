import ProfileTile
import SealedGapOwners
open Set OMA.S_oeis_a290653
namespace TriLower

theorem unique_caps_on_levels {m : ℕ} {D : Type*} [Fintype D]
    (card : Fintype.card D=m) {levels : Fin m → ℝ} (inj : Function.Injective levels)
    (v : D → ℝ) (hit : ∀ r,∃ d,v d=levels r) :
    ∃ g : Fin m ≃ D, (∀ r,v (g r)=levels r) ∧ ∀ r d,v d=levels r → d=g r := by
  classical
  choose g hg using hit
  have gi : Function.Injective g := fun r s h => inj ((hg r).symm.trans ((congrArg v h).trans (hg s)))
  have gs := (Fintype.bijective_iff_injective_and_card g).2 ⟨gi,by simpa using card.symm⟩
  refine ⟨Equiv.ofBijective g gs,hg,?_⟩
  intro r d dh
  obtain ⟨s,rfl⟩ := gs.2 d
  exact congrArg g (inj ((hg s).symm.trans dh))

theorem two_up_one_down {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) {T : Fin n → Set Plane}
    {s : Fin n → ℝ} (shape : ∀ v,IsEquilateralTriangle (s v) (T v))
    (cov : (⋃ v,T v)=convexHull ℝ (range b)) (dis : ∀ u v,u≠v → Disjoint (interior (T u)) (interior (T v)))
    (D : ∀ d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))}, DownTriangle b (T d.val))
    {k : Fin 3} {h : ℝ} (hp : 0<h) {p q : Fin n} (pq : p≠q) (P : UpTriangle b (T p)) (Q : UpTriangle b (T q))
    (pk : P.a k=h) (qk : Q.a k=h) (ups : ∀ z (U : UpTriangle b (T z)),U.a k=h → z=p ∨ z=q)
    (d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))}) (dk : (D d).a k=h)
    (alone : ∀ e, (D e).a k=h → e=d) : P.g+Q.g=(D d).g := by
  classical
  let tile (v : Fin n) : OrientedTile b (T v) :=
    if h : Nonempty (UpTriangle b (T v)) then Sum.inl h.some else Sum.inr (D ⟨v,h⟩)
  let val (v : Fin n) := if (tile v).level k=h then (tile v).signedWidth else 0
  have total : ∑ v,val v=0 := by simpa [val,OrientedTile.signedWidth,hp.ne'] using signed_edge_balance b shape cov dis tile k h
  have u {z : Fin n} (U : UpTriangle b (T z)) : val z=if U.a k=h then U.g else 0 := by
    have hu : Nonempty (UpTriangle b (T z)) := ⟨U⟩
    let V := hu.some
    have ha : V.a=U.a := funext (V.lower_unique U)
    have hg : V.g=U.g := by linarith [V.sum_lower,ha ▸ U.sum_lower]
    dsimp only [val]
    rw [show tile z=Sum.inl V by simp [tile,hu,V]]
    change (if V.a k=h then V.g else 0)=_
    rw [ha,hg]
  have dn (e : {z : Fin n // ¬Nonempty (UpTriangle b (T z))}) : val e.val=if (D e).a k=h then -(D e).g else 0 := by
    dsimp only [val]
    rw [show tile e.val=Sum.inr (D e) by simp [tile,e.property]]
    rfl
  have pd : p≠d.val := fun eq => d.property (eq ▸ (show Nonempty (UpTriangle b (T p)) from ⟨P⟩))
  have qd : q≠d.val := fun eq => d.property (eq ▸ (show Nonempty (UpTriangle b (T q)) from ⟨Q⟩))
  have eq : ∑ z ∈ ({p,q,d.val} : Finset (Fin n)),val z=∑ z,val z := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ zout
    by_cases hu : Nonempty (UpTriangle b (T z))
    · rw [u hu.some,if_neg]
      intro hh
      rcases ups z hu.some hh with hh|hh <;> exact zout (by simp [hh])
    · let e : {z : Fin n // ¬Nonempty (UpTriangle b (T z))} := ⟨z,hu⟩
      rw [show val z=val e.val from rfl,dn,if_neg]
      exact fun hh => zout (by simp [show z=d.val from congrArg Subtype.val (alone e hh)])
  simp [pq,pd,qd,u P,u Q,pk,qk,dn d,dk,total] at eq
  linarith

end TriLower
