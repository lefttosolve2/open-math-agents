import FiveBoundaryConfig
import EightProfile

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem five_boundary_profile {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane} (G : FiveBoundaryConfig b t f T)
    (corn : ∀ i, 0<t i ∧ t i≤1 ∧ T (f i)=homothety (b i) (t i) '' convexHull ℝ (range b))
    (hi : Function.Injective t) (small : ∀ i, t i<1)
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (res : clipped b t = ⋃ j : {z : Fin n // z ∉ range f}, T j.val) :
    ∃ (z : Fin 3 → Fin n) (W : ∀ r, UpTriangle b (T (z r))),
      (∀ r, 0 < (W r).a G.k ∧ (W r).a G.k < 1) ∧
      Function.Injective (fun r => (W r).a G.k) ∧
      (∀ r j (V : UpTriangle b (T j)), V.a G.k=(W r).a G.k → j=z r) ∧
      (∀ r, (W r).g < (W r).a G.k) ∧
      (∀ j (V : UpTriangle b (T j)), 0<V.a G.k → ∃ r, j=z r) := by
  let C (i) := (UpTriangle.corner b i (t i) (corn i).1).castSet (corn i).2.2.symm
  have ca (i a) : (C i).a a=(1-t i)*(if a=i then 1 else 0) := UpTriangle.castSet_a .. 
  have cg (i) : (C i).g=t i := UpTriangle.castSet_g ..
  let z : Fin 3 → Fin n := ![f G.k,G.p,G.q]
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
  refine ⟨z,W,pos,inject,?_,?_,?_⟩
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
  · have upper {z : Fin n} (h : z ∉ range f) (V : UpTriangle b (T z)) (a : Fin 3) : V.a a+V.g ≤ 1-t a := by
      have mem := (Set.ext_iff.mp V.hull _).mpr (subset_convexHull ℝ _ (mem_range_self a))
      have hc : V.v a ∈ clipped b t := res ▸ mem_iUnion.mpr ⟨⟨z,h⟩,mem⟩
      simpa [V.coords] using (hc a).2
    intro r
    rcases vals r with rfl|rfl|rfl
    · rw [h0,w0]; linarith
    · change G.U.g < (W 1).a G.k
      rw [h1]
      apply lt_of_le_of_ne
      · have u := upper G.p_out G.U G.j
        rw [G.p_coords.1] at u
        linarith
      · intro h
        obtain ⟨v,hv⟩ := G.U.translate_of_equal_width (C G.i) (h.trans (cg _).symm)
        exact per G.p (f G.i) (fun e => G.p_out ⟨_,e.symm⟩) v hv
    · change G.V.g < (W 2).a G.k
      rw [h2]
      apply lt_of_le_of_ne
      · have u := upper G.q_out G.V G.i
        rw [G.q_coords.1] at u
        linarith
      · intro h
        obtain ⟨v,hv⟩ := G.V.translate_of_equal_width (C G.j) (h.trans (cg _).symm)
        exact per G.q (f G.j) (fun e => G.q_out ⟨_,e.symm⟩) v hv
  · intro j V hp
    rcases G.exhaust j ⟨V⟩ with ⟨a,rfl⟩ | rfl | rfl
    · have hx := V.lower_unique (C a) G.k
      rw [ca] at hx
      by_cases h : G.k=a
      · subst a; exact ⟨0,rfl⟩
      · simp [h] at hx
        linarith
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

end TriLower
