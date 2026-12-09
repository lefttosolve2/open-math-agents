import StrictDownGap

open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem three_down_strict_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ l, IsEquilateralTriangle (side l : ℝ) (T l))
    (cov : (⋃ l, T l) = convexHull ℝ (range b))
    (dis : ∀ e d, e ≠ d → Disjoint (interior (T e)) (interior (T d)))
    (per : ∀ e d, e ≠ d → ∀ v : Plane, T d ≠ (fun x => x+v) '' T e)
    (corn : ∀ l, 0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (card : Fintype.card {d : Fin n // ¬Nonempty (UpTriangle b (T d))}=3)
    (tin : Function.Injective t) (strict : ∀ i j, i≠j → t i+t j<1) : False := by
  classical
  have sorted : ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ t j < t i ∧ t k < t j := by
    have h01 := lt_or_gt_of_ne (tin.ne (by decide : (0:Fin 3) ≠ 1))
    have h02 := lt_or_gt_of_ne (tin.ne (by decide : (0:Fin 3) ≠ 2))
    have h12 := lt_or_gt_of_ne (tin.ne (by decide : (1:Fin 3) ≠ 2))
    rcases h01 with h01|h01 <;> rcases h02 with h02|h02 <;> rcases h12 with h12|h12 <;>
      first | exact ⟨0,1,2,by decide,by decide,by decide,by linarith,by linarith⟩
            | exact ⟨0,2,1,by decide,by decide,by decide,by linarith,by linarith⟩
            | exact ⟨1,0,2,by decide,by decide,by decide,by linarith,by linarith⟩
            | exact ⟨1,2,0,by decide,by decide,by decide,by linarith,by linarith⟩
            | exact ⟨2,0,1,by decide,by decide,by decide,by linarith,by linarith⟩
            | exact ⟨2,1,0,by decide,by decide,by decide,by linarith,by linarith⟩
  obtain ⟨i,j,k,ij,ik,jk,ba,cb⟩ := sorted
  let D := {d : Fin n // ¬ Nonempty (UpTriangle b (T d))}
  have ex (d : D) : Nonempty (DownTriangle b (T d.val)) :=
    (orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2 d.val).resolve_left d.property
  let W (d : D) := Classical.choice (ex d)
  obtain ⟨G⟩ := strict_down_profile card b t (fun d : D => T d.val) W
    (fun d => cov ▸ subset_iUnion T d.val)
    (fun a c ac => by
      obtain ⟨d,nd,hd⟩ := cutPoint_in_nonup b t T f (fun z => equilateral_closed (shape z)) cov dis corn a c ac
      exact ⟨⟨d,nd⟩,hd⟩) i j k ij ik jk ba cb strict
  exact strict_down_gap_impossible b t f T side shape cov dis per corn i j k ij ik jk ba cb strict W G

end TriLower
