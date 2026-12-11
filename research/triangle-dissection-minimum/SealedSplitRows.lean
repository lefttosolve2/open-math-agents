import SealedSevenSplitConfig
import SealedWitness
import FourCapRows
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

set_option maxHeartbeats 1600000 in
theorem sealed_split_row_data {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane} {side : Fin n → ℕ}
    (shape : ∀ z,IsEquilateralTriangle (side z : ℝ) (T z)) (cov : (⋃ z,T z)=convexHull ℝ (range b))
    (dis : ∀ x y,x≠y → Disjoint (interior (T x)) (interior (T y)))
    (per : ∀ x y,x≠y → ∀ w : Plane,T y≠(fun x=>x+w) '' T x)
    (corn : ∀ l,0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (inj : Function.Injective t) (gik : t i+t k<1) (gjk : t j+t k<1)
    (G : SealedSevenSplitConfig b t f T i j k) (card : Fintype.card {v : Fin n // ¬Nonempty (UpTriangle b (T v))}=4)
    (D : ∀ d : {v : Fin n // ¬Nonempty (UpTriangle b (T v))},DownTriangle b (T d.val)) :
    ∃ (g : Fin 4 ≃ {v : Fin n // ¬Nonempty (UpTriangle b (T v))})
      (z : Fin 4 → Fin n) (U : ∀ r,UpTriangle b (T (z r))),
      z=![f k,G.p,G.q,G.r] ∧ (∀ r,(U r).a k=(![1-t k,t i,t j,t j+G.Q.g] : Fin 4→ℝ) r) ∧
      (∀ r, (D (g r)).a k=(U r).a k) ∧
      (∀ r,∀ e,(D e).a k=(U r).a k → e=g r) ∧
      (∀ r v (V : UpTriangle b (T v)), V.a k=(U r).a k → v=z r ∨ v=G.e) ∧
      (∀ r l,l≠k → G.E.a k≠(U r).a k → (D (g r)).a l=(U r).a l+(U r).g) := by
  classical
  let C (l) := (UpTriangle.corner b l (t l) (corn l).1).castSet (corn l).2.2.symm
  have ca (l r) : (C l).a r=(1-t l)*(if r=l then 1 else 0) := UpTriangle.castSet_a ..
  let z : Fin 4 → Fin n := ![f k,G.p,G.q,G.r]
  let U : ∀ r : Fin 4,UpTriangle b (T (z r)) := Fin.cases (C k)
    (Fin.cases G.P (Fin.cases G.Q (Fin.cases G.R (fun v => Fin.elim0 v))))
  let H : Fin 4 → ℝ := ![1-t k,t i,t j,t j+G.Q.g]
  have levels (r : Fin 4) : (U r).a k=H r := by
    fin_cases r
    · change (C k).a k=1-t k
      simpa using ca k k
    · exact G.p_base
    · exact G.q_base
    · exact G.r_base
  have last : t j+G.Q.g<1-t k := by linarith [G.r_base,G.r_end,G.R.pos]
  have ne : t i ≠ t j+G.Q.g := by
    intro h
    have e : G.P.g=G.R.g := by linarith [G.r_base,G.r_end,G.p_width]
    obtain ⟨w,hw⟩ := G.P.translate_of_equal_width G.R e
    exact per _ _ G.pr w hw
  have hi : Function.Injective H := by
    intro r s h
    have tn := inj.ne ij
    fin_cases r <;> fin_cases s <;> first | rfl | (exfalso; simp [H] at h; grind [G.Q.pos])
  have pos (r : Fin 4) : 0<H r ∧ H r<1 := by
    fin_cases r <;> simp [H] <;> constructor <;> linarith [(corn i).1,(corn j).1,(corn k).1,(corn k).2.1,G.Q.pos]
  have hit (r : Fin 4) : ∃ d, (D d).a k=H r := by
    obtain ⟨d,hd⟩ := up_opposite_exists b T side shape cov dis (U r) (by rw [levels]; exact (pos r).1)
    exact ⟨d,(upperContact_unique ((D d).capContact k) hd).trans (levels r)⟩
  obtain ⟨g,caps,alone⟩ := unique_caps_on_levels card hi (fun d => (D d).a k) hit
  have only (r v) (V : UpTriangle b (T v)) (hv : V.a k=(U r).a k) : v=z r ∨ v=G.e := by
    rw [levels] at hv
    rcases G.exhaust v ⟨V⟩ with ⟨l,rfl⟩|rfl|rfl|rfl|eq
    · have h := V.lower_unique (C l) k
      rw [ca] at h
      by_cases eq : k=l
      · subst l; simp at h
        have r0 := hi (show H r=H 0 by simpa [H] using hv.symm.trans h)
        exact Or.inl (by subst r; rfl)
      · simp [eq] at h; linarith [(pos r).1]
    · have h := hi (show H r=H 1 from hv.symm.trans ((V.lower_unique G.P k).trans G.p_base))
      exact Or.inl (by subst r; rfl)
    · have h := hi (show H r=H 2 from hv.symm.trans ((V.lower_unique G.Q k).trans G.q_base))
      exact Or.inl (by subst r; rfl)
    · have h := hi (show H r=H 3 from hv.symm.trans ((V.lower_unique G.R k).trans G.r_base))
      exact Or.inl (by subst r; rfl)
    · exact Or.inr eq
  refine ⟨g,z,U,rfl,levels,fun r => (caps r).trans (levels r).symm,
    fun r e h => alone r e (h.trans (levels r)),only,?_⟩
  intro r l lk good
  apply cap_formula_at_single shape cov dis D (U r) (by rw [levels]; exact (pos r).1)
    (by rw [levels]; exact (pos r).2) (g r) ((caps r).trans (levels r).symm) _ (fun e h => alone r e (h.trans (levels r))) lk
  intro v V hv
  rcases only r v V hv with eq|rfl
  · exact eq
  · exact (good ((G.E.lower_unique V k).trans hv)).elim
end TriLower
