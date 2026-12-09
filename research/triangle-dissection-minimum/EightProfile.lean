import EightConfig
import EightReflection

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem UpTriangle.lower_unique {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (U V : UpTriangle b T) (k : Fin 3) : U.a k=V.a k := by
  obtain ⟨i,hi⟩ := exists_ne k
  have le (W X : UpTriangle b T) : W.a k ≤ X.a k := by
    have mem := (Set.ext_iff.mp X.hull _).mpr (subset_convexHull ℝ _ (mem_range_self i))
    simpa [X.coords,Ne.symm hi] using (W.mem_iff _).mp mem k
  exact le_antisymm (le U V) (le V U)

noncomputable def UpTriangle.castSet {b : AffineBasis (Fin 3) ℝ Plane} {S T : Set Plane}
    (U : UpTriangle b S) (h : S=T) : UpTriangle b T := h ▸ U

theorem UpTriangle.castSet_a {b : AffineBasis (Fin 3) ℝ Plane} {S T : Set Plane}
    (U : UpTriangle b S) (h : S=T) (k : Fin 3) : (U.castSet h).a k=U.a k := by cases h; rfl

theorem UpTriangle.castSet_g {b : AffineBasis (Fin 3) ℝ Plane} {S T : Set Plane}
    (U : UpTriangle b S) (h : S=T) : (U.castSet h).g=U.g := by cases h; rfl

/-- The upright edges at positive height in the direction normal to the sealed side. -/
theorem eight_profile {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin 8} {T : Fin 8 → Set Plane} (G : EightBoundaryConfig b t f T)
    (corn : ∀ i, 0<t i ∧ t i≤1 ∧ T (f i)=homothety (b i) (t i) '' convexHull ℝ (range b))
    (hi : Function.Injective t) (small : ∀ i, t i<1)
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i) :
    ∃ (z : Fin 3 → Fin 8) (W : ∀ r, UpTriangle b (T (z r))),
      (∀ r, 0 < (W r).a G.k ∧ (W r).a G.k < 1) ∧
      Function.Injective (fun r => (W r).a G.k) ∧
      (∀ r j (V : UpTriangle b (T j)), V.a G.k=(W r).a G.k → j=z r) ∧
      (∀ r, (W r).a G.k ≠ (W r).g) := by
  let C (i) := (UpTriangle.corner b i (t i) (corn i).1).castSet (corn i).2.2.symm
  have ca (i a) : (C i).a a=(1-t i)*(if a=i then 1 else 0) := UpTriangle.castSet_a .. 
  have cg (i) : (C i).g=t i := UpTriangle.castSet_g ..
  let z : Fin 3 → Fin 8 := ![f G.k,G.p,G.q]
  let W : (r : Fin 3) → UpTriangle b (T (z r)) := Fin.cases (C G.k)
    (Fin.cases G.U (Fin.cases G.V (fun j => Fin.elim0 j)))
  have h0 : (W 0).a G.k=1-t G.k := by change (C G.k).a G.k=_; simp [ca]
  have h1 : (W 1).a G.k=t G.i := G.p_coords.2.1
  have h2 : (W 2).a G.k=t G.j := G.q_coords.2.1
  have w0 : (W 0).g=t G.k := cg G.k
  have gi := G.gapIK
  have gj := G.gapJK
  have eq := G.sealed
  have ti := (corn G.i).1
  have tj := (corn G.j).1
  have tk := (corn G.k).1
  have ij := hi.ne G.ij
  have vals (r : Fin 3) : r=0 ∨ r=1 ∨ r=2 := by omega
  have pos (r : Fin 3) : 0 < (W r).a G.k ∧ (W r).a G.k < 1 := by
    rcases vals r with rfl|rfl|rfl
    · exact h0 ▸ ⟨by linarith [small G.k],by linarith⟩
    · exact h1 ▸ ⟨ti,small G.i⟩
    · exact h2 ▸ ⟨tj,small G.j⟩
  have inject : Function.Injective (fun r => (W r).a G.k) := by
    intro r u hh
    rcases vals r with rfl|rfl|rfl <;> rcases vals u with rfl|rfl|rfl <;> first | rfl |
      (simp only [h0,h1,h2] at hh; exfalso; apply ij; linarith)
  refine ⟨z,W,pos,inject,?_,?_⟩
  · intro r j V he
    rcases G.exhaust j ⟨V⟩ with ⟨a,rfl⟩ | rfl | rfl
    · have hx := V.lower_unique (C a) G.k
      rw [ca] at hx
      by_cases h : G.k=a
      · subst a
        have rr : r=0 := inject (he.symm.trans (hx.trans (by simpa [h0])))
        exact rr ▸ rfl
      · simp [h] at hx
        linarith [(pos r).1]
    · have hh : r=1 := inject (he.symm.trans (V.lower_unique G.U G.k))
      exact hh ▸ rfl
    · have hh : r=2 := inject (he.symm.trans (V.lower_unique G.V G.k))
      exact hh ▸ rfl
  · intro r
    rcases vals r with rfl|rfl|rfl
    · rw [h0,w0]; intro e; linarith
    · intro h
      obtain ⟨v,hv⟩ := G.U.translate_of_equal_width (C G.i) (by
        rw [cg]
        change (W 1).g=t G.i
        exact h.symm.trans h1)
      exact per G.p (f G.i) (fun e => G.p_out ⟨_,e.symm⟩) v hv
    · intro h
      obtain ⟨v,hv⟩ := G.V.translate_of_equal_width (C G.j) (by
        rw [cg]
        change (W 2).g=t G.j
        exact h.symm.trans h2)
      exact per G.q (f G.j) (fun e => G.q_out ⟨_,e.symm⟩) v hv

end TriLower
