import EightReflection
import EightUpOpposite
import EightSide
import MatchUpright
import SevenBreaks

open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

/-- Three different base heights force a unique reflected neighbor at each height.
A reflected neighbor that touches the outer side must have width equal to its base height. -/
theorem three_levels_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (k : Fin 3)
    (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ j, IsEquilateralTriangle (side j : ℝ) (T j))
    (cov : (⋃ j, T j) = convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (hc : Fintype.card {j : Fin n // ¬ Nonempty (UpTriangle b (T j))}=3)
    (touch : ∃ d : {j : Fin n // ¬ Nonempty (UpTriangle b (T j))}, FaceTouch b (T d.val) k)
    (z : Fin 3 → Fin n) (W : ∀ r, UpTriangle b (T (z r)))
    (h01 : ∀ r, 0 < (W r).a k ∧ (W r).a k < 1)
    (inj : Function.Injective (fun r => (W r).a k))
    (uniqueUp : ∀ r j (V : UpTriangle b (T j)), V.a k=(W r).a k → j=z r)
    (neq : ∀ r, (W r).a k ≠ (W r).g) : False := by
  classical
  let D := {j : Fin n // ¬ Nonempty (UpTriangle b (T j))}
  let level (r : Fin 3) := (W r).a k
  obtain ⟨e,he⟩ := upperContact_three_levels (D:=D) hc
    (T:=fun d => T d.val) (level:=level) inj
    (fun r => up_opposite_exists b T side shape cov dis (W r) (h01 r).1)
  obtain ⟨d,ht⟩ := touch
  obtain ⟨r,rfl⟩ := e.surjective d
  have hasU (j : Fin n) (hn : ¬ Nonempty (UpTriangle b (T j))) :
      ∃ h, UpperContact b k (T j) h := by
    obtain ⟨w,hw⟩ := e.surjective (⟨j,hn⟩ : D)
    have jv : (e w).val=j := congrArg Subtype.val hw
    exact ⟨level w, jv ▸ he w⟩
  have unU (j : Fin n) (hn : ¬ Nonempty (UpTriangle b (T j)))
      (c : UpperContact b k (T j) (level r)) : j=(e r).val := by
    obtain ⟨w,hw⟩ := e.surjective (⟨j,hn⟩ : D)
    have jv : (e w).val=j := congrArg Subtype.val hw
    have wr : w=r := inj (upperContact_unique (jv ▸ he w) c)
    exact jv.symm.trans (congrArg (fun x => (e x).val) wr)
  have eq := match_upright_level b k (h01 r).1 (h01 r).2 shape cov dis
    (z r) (e r).val (W r) rfl (he r) (uniqueUp r) hasU unU
  have ne : T (z r) ≠ T (e r).val := fun h => (e r).property ((congrArg (fun S => Nonempty (UpTriangle b S)) h).mp ⟨W r⟩)
  obtain ⟨_,A,_,B,_,hA,hB,_,ref⟩ := reflect_of_equal_faces (shape (z r)) (shape (e r).val)
    (he r) (fun x hx => ((W r).mem_iff x).mp hx k) ne eq
  exact neq r (level_eq_width_of_reflected_touch (W r) k hA hB ref
    (cov ▸ subset_iUnion _ (e r).val) ht)

/-- Every outer side contains an endpoint of a corner cut and therefore meets a non-upright tile. -/
theorem nonup_touches_face {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (T : Fin n → Set Plane) (f : Fin 3 ↪ Fin n) (closed : ∀ j, IsClosed (T j))
    (cov : (⋃ j, T j) = convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (corn : ∀ i, 0<t i ∧ t i<1 ∧ T (f i)=homothety (b i) (t i) '' convexHull ℝ (range b))
    (k : Fin 3) : ∃ d : {j : Fin n // ¬ Nonempty (UpTriangle b (T j))}, FaceTouch b (T d.val) k := by
  obtain ⟨i,j,hki,hkj,hij⟩ : ∃ i j : Fin 3, k≠i ∧ k≠j ∧ i≠j := by fin_cases k <;> decide
  obtain ⟨d,hd,hm⟩ := cutPoint_in_nonup b t T f closed cov dis corn i j hij
  exact ⟨⟨d,hd⟩,_,hm,by simp [cut_coord,hki,hkj]⟩

end TriLower
