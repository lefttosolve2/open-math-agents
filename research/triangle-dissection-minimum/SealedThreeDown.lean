import NineSealedDown
import SevenBreaks

open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem tiling_sealed_three_down {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ j, T j) = convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i ≠ j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (corn : ∀ i, 0 < t i ∧ t i < 1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (card : Fintype.card {j : Fin n // ¬ Nonempty (UpTriangle b (T j))} = 3)
    (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (sealed : t i+t j=1) (larger : t j<t i) (gik : t i+t k<1) (gjk : t j+t k<1) :
    ∃ W : ∀ j : {j : Fin n // ¬ Nonempty (UpTriangle b (T j))}, DownTriangle b (T j.val),
      Nonempty (SealedDownProfile W t i j k) := by
  classical
  let D := {d : Fin n // ¬ Nonempty (UpTriangle b (T d))}
  have ex (d : D) : Nonempty (DownTriangle b (T d.val)) :=
    (orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2 d.val).resolve_left d.property
  let W (d : D) := Classical.choice (ex d)
  refine ⟨W,sealed_down_profile card b t (fun d : D => T d.val) W (fun d => cov ▸ subset_iUnion T d.val)
    (fun a b hab => per a.val b.val (fun e => hab (Subtype.ext e))) ?_ i j k ij ik jk sealed larger gik gjk⟩
  intro a c ac
  obtain ⟨d,nd,hd⟩ := cutPoint_in_nonup b t T f (fun v => equilateral_closed (shape v)) cov dis corn a c ac
  exact ⟨⟨d,nd⟩,hd⟩

end TriLower
