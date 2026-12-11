import GlobalSealedDown
import TenStrictConfig
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

structure SealedSixOwners {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (f : Fin 3 ↪ Fin n)
    (T : Fin n → Set Plane) (i j : Fin 3) where
  p : Fin n
  q : Fin n
  r : Fin n
  P : UpTriangle b (T p)
  Q : UpTriangle b (T q)
  R : UpTriangle b (T r)
  pout : p ∉ range f
  qout : q ∉ range f
  rout : r ∉ range f
  pq : p ≠ q
  pr : p ≠ r
  qr : q ≠ r
  pface : P.a j=0
  qface : Q.a i=0
  exhaust : ∀ z, Nonempty (UpTriangle b (T z)) → z∈range f ∨ z=p ∨ z=q ∨ z=r

set_option maxHeartbeats 1200000 in
theorem sealed_six_owners {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ j, T j)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (corn : ∀ i, 0<t i ∧ t i≤1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i ∈ T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (gik : t i+t k<1) (gjk : t j+t k<1)
    (num : (Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card=6) :
    Nonempty (SealedSixOwners b f T i j) := by
  classical
  obtain ⟨_,small,pair⟩ := corner_scales b T f t dis per corn
  have h0 (i) := (corn i).1
  have sub (z) : T z ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ z
  have res := clipped_eq_residual b t f T side shape cov dis corn small pair
  obtain ⟨p,hp⟩ := gap_owner b t f T h0 small pair res ij.symm jk ik gik
  obtain ⟨q,hq⟩ := gap_owner b t f T h0 small pair res ij ik jk gjk
  obtain ⟨P⟩ := upright_of_contact b hL sides (shape _) (sub _) hp
  obtain ⟨Q⟩ := upright_of_contact b hL sides (shape _) (sub _) hq
  have zero {z : Fin n} {l : Fin 3} (V : UpTriangle b (T z)) (contact : FaceContact b (T z) l) : V.a l=0 := by
    obtain ⟨x,hx,_,_,hz,_,_⟩ := contact
    have ge := (V.mem_iff x).mp hx l
    obtain ⟨m,hm⟩ := exists_ne l
    have mem := sub z ((Set.ext_iff.mp V.hull _).mpr (subset_convexHull ℝ _ (mem_range_self m)))
    rw [b.convexHull_eq_nonneg_coord] at mem
    have le : 0≤V.a l := by simpa [V.coords,Ne.symm hm] using mem l
    linarith
  have pq : p.val ≠ q.val := by
    intro eq
    have se := contact_excludes_other_face b hL sides (shape p.val) (sub _)
      (fun l h => p.property ⟨l,(unique l _ h).symm⟩) ij.symm hp
    obtain ⟨x,hx,_,_,xz,_,_⟩ := hq
    exact se ⟨x,eq ▸ hx,xz⟩
  let F := insert p.val (insert q.val (Finset.univ.image f))
  let A := Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))
  have fcard : F.card=5 := by
    dsimp [F]
    rw [Finset.card_insert_of_notMem (by simpa [pq] using p.property),
      Finset.card_insert_of_notMem (by simpa using q.property), Finset.card_image_of_injective _ f.injective]
    decide
  have inc : F ⊆ A := by
    intro z hz
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp hz with e|hz
    · exact e ▸ ⟨P⟩
    rcases Finset.mem_insert.mp hz with e|hz
    · exact e ▸ ⟨Q⟩
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hz
    rw [(corn l).2.2]
    exact ⟨UpTriangle.corner b l _ (h0 l)⟩
  have one : (A \ F).card=1 := by rw [Finset.card_sdiff_of_subset inc,fcard,show A.card=6 from num]
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp one
  have rmem : r ∈ A \ F := by rw [hr]; simp
  obtain ⟨ra,rf⟩ := Finset.mem_sdiff.mp rmem
  obtain ⟨R⟩ := (Finset.mem_filter.mp ra).2
  have rst : r≠p.val ∧ r≠q.val ∧ r∉range f := by simpa [F,not_or] using rf
  refine ⟨⟨p.val,q.val,r,P,Q,R,p.property,q.property,rst.2.2,pq,rst.1.symm,rst.2.1.symm,
    zero P hp,zero Q hq,?_⟩⟩
  intro z hu
  by_cases mem : z∈F
  · have := (show z=p.val ∨ z=q.val ∨ z∈range f by simpa [F] using mem)
    tauto
  · have zm : z∈A \ F := Finset.mem_sdiff.mpr (And.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ z) hu)) mem)
    rw [hr] at zm
    exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp zm)))

theorem clipped_up_bounds {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane}
    (res : clipped b t = ⋃ z : {z : Fin n // z ∉ range f}, T z.val)
    {v : Fin n} (out : v ∉ range f) (U : UpTriangle b (T v)) (l : Fin 3) :
    0≤U.a l ∧ U.a l+U.g≤1-t l := by
  have vertex (m : Fin 3) : U.v m∈clipped b t := by
    rw [res]
    exact mem_iUnion.mpr ⟨⟨v,out⟩,(Set.ext_iff.mp U.hull _).mpr (subset_convexHull ℝ _ (mem_range_self m))⟩
  obtain ⟨m,hm⟩ := exists_ne l
  exact ⟨by simpa [U.coords,Ne.symm hm] using ((vertex m) l).1,
    by simpa [U.coords] using ((vertex l) l).2⟩

end TriLower
