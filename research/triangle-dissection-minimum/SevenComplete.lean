import SevenCount
import SevenNoTriple
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem upright_counts {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ j, T j) = convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (corn : ∀ i, 0<t i ∧ t i≤1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i ∈ T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L) :
    5 ≤ (Finset.univ.filter (fun i => Nonempty (UpTriangle b (T i)))).card ∧
    3 ≤ (Finset.univ.filter (fun i => ¬Nonempty (UpTriangle b (T i)))).card := by
  classical
  obtain ⟨inj,small,pair⟩ := corner_scales b T f t dis per corn
  have h0 (i) := (corn i).1
  have sub (j) : T j ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ j
  have res := clipped_eq_residual b t f T side shape cov dis corn small pair
  refine ⟨five_upright b t f T side shape sub L hL sides corn unique small pair inj res,?_⟩
  obtain ⟨v,vi,vc⟩ := five_distinct_cuts b t h0 small inj pair
  apply three_nonup_of_cut_capacity b t T v vi vc
  · intro i
    obtain ⟨j,k,hjk,he⟩ := vc i
    rw [he]
    exact cutPoint_in_nonup b t T f (fun z => equilateral_closed (shape z)) cov dis
      (fun z => ⟨h0 z,small z,(corn z).2.2⟩) j k hjk
  · intro z nu
    have miss (i) : b i ∉ T z := by
      intro h
      have e := unique i z h
      apply nu
      rw [e,(corn i).2.2]
      exact ⟨UpTriangle.corner _ _ _ (h0 i)⟩
    intro P Q R cp cq cr pq pr qr mp mq mr
    exact no_three_cuts_on_nonup b t h0 small inj hL sides (shape _) (sub _) miss nu cp cq cr pq pr qr mp mq mr

/-- Each perfect dissection has at least five upright and three other tiles. -/
theorem eight_le_of_dissection {n : ℕ} (hn : 2 ≤ n) (h : HasPerfectDissection n) : 8 ≤ n := by
  classical
  obtain ⟨b,side,T,f,t,shape,cov,dis,per,corn,un,L,hL,sides⟩ := dissection_corners_equilateral hn h
  obtain ⟨hu,hd⟩ := upright_counts b t f T side shape cov dis per corn un hL sides
  have total := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i => Nonempty (UpTriangle b (T i)))
  simp only [Finset.card_univ,Fintype.card_fin] at total
  omega

theorem not_seven : ¬ HasPerfectDissection 7 := fun h => by
  have := eight_le_of_dissection (by decide : 2 ≤ 7) h
  omega

end TriLower
