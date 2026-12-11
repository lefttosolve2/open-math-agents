import TenStrictConfig
import EightProfile

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem strict_levels_every_axis {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane} (G : AnyStrictBoundaryConfig b t f T)
    (corn : ∀ i, 0<t i ∧ t i≤1 ∧ T (f i)=homothety (b i) (t i) '' convexHull ℝ (range b))
    (hi : Function.Injective t) (small : ∀ i, t i<1) (k : Fin 3) :
    ∃ (z : Fin 3 → Fin n) (W : ∀ r, UpTriangle b (T (z r))),
      (∀ r, 0<(W r).a k ∧ (W r).a k<1) ∧ Function.Injective (fun r => (W r).a k) ∧
      (∀ r j (V : UpTriangle b (T j)), V.a k=(W r).a k → j=z r) := by
  obtain ⟨i,j,hki,hkj,hij⟩ : ∃ i j : Fin 3, k ≠ i ∧ k ≠ j ∧ i ≠ j := by fin_cases k <;> decide
  let p := G.p
  let U := G.U
  have lower (l m n : Fin 3) (lm : l≠m) (ln : l≠n) (mn : m≠n) : (U l).a l=0 ∧ (U l).a n=t m := ⟨(G.dims l m n lm ln mn).1,(G.dims l m n lm ln mn).2.1⟩
  have strict := G.strict
  have exhaust := G.exhaust
  let C (i) := (UpTriangle.corner b i (t i) (corn i).1).castSet (corn i).2.2.symm
  have ca (i a) : (C i).a a=(1-t i)*(if a=i then 1 else 0) := UpTriangle.castSet_a ..
  have cg (i) : (C i).g=t i := UpTriangle.castSet_g ..
  let z : Fin 3 → Fin n := ![f k,p j,p i]
  let W : (r : Fin 3) → UpTriangle b (T (z r)) := Fin.cases (C k)
    (Fin.cases (U j) (Fin.cases (U i) (fun r => Fin.elim0 r)))
  have h0 : (W 0).a k=1-t k := by change (C k).a k=_; simp [ca]
  have h1 : (W 1).a k=t i := (lower j i k hij.symm hkj.symm hki.symm).2
  have h2 : (W 2).a k=t j := (lower i j k hij hki.symm hkj.symm).2

  have vals (r : Fin 3) : r=0 ∨ r=1 ∨ r=2 := by omega
  have pos (r : Fin 3) : 0<(W r).a k ∧ (W r).a k<1 := by
    rcases vals r with rfl|rfl|rfl
    · exact h0 ▸ ⟨by linarith [small k],by linarith [(corn k).1]⟩
    · exact h1 ▸ ⟨(corn i).1,small i⟩
    · exact h2 ▸ ⟨(corn j).1,small j⟩
  have a := strict i k hki.symm
  have c := strict j k hkj.symm
  have ij := hi.ne hij
  have uniq : Function.Injective (fun r => (W r).a k) := by
    intro u r eq
    rcases vals u with rfl|rfl|rfl <;> rcases vals r with rfl|rfl|rfl <;> first | rfl |
      (simp only [h0,h1,h2] at eq; exfalso; apply ij; linarith)
  refine ⟨z,W,pos,uniq,?_⟩
  · intro r v V eq
    rcases exhaust v ⟨V⟩ with ⟨m,rfl⟩ | ⟨m,rfl⟩
    · have hh := V.lower_unique (C m) k
      rw [ca] at hh
      by_cases h : k=m
      · subst m
        have rr : r=0 := uniq (eq.symm.trans (hh.trans (by simpa [h0])))
        exact rr ▸ rfl
      · simp [h] at hh
        linarith [(pos r).1]
    · have hh := V.lower_unique (U m) k
      have cases : m=k ∨ m=i ∨ m=j := by omega
      rcases cases with rfl|rfl|rfl
      · have z0 := (lower m i j hki hkj hij).1
        linarith [(pos r).1]
      · have rr : r=2 := uniq (eq.symm.trans hh)
        exact rr ▸ rfl
      · have rr : r=1 := uniq (eq.symm.trans hh)
        exact rr ▸ rfl

end TriLower
