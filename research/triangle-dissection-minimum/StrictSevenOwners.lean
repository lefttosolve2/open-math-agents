import SevenComplete
import EightGap
import EightGapCover

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

structure StrictSevenOwners {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) where
  p : Fin 3 → Fin n
  p_out : ∀ i, p i ∉ range f
  p_inj : Function.Injective p
  U : ∀ i, UpTriangle b (T (p i))
  contact : ∀ i, FaceContact b (T (p i)) i
  e : Fin n
  E : UpTriangle b (T e)
  eout : e ∉ range f
  eother : e ∉ range p
  dims : ∀ i j k, i≠j → i≠k → j≠k → 0<E.a i →
    (U i).a i=0 ∧ (U i).a k=t j ∧ (U i).a j=t k ∧ (U i).g=1-t j-t k
  strict : ∀ i j, i≠j → t i+t j<1
  exhaust : ∀ z, Nonempty (UpTriangle b (T z)) → z∈range f ∨ z∈range p ∨ z=e

open Classical in
theorem strict_seven_owners {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ j, T j)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (corn : ∀ i, 0<t i ∧ t i≤1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i ∈ T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L)
    (strict : ∀ i j, i≠j → t i+t j<1)
    (upCard : (Finset.univ.filter (fun i => Nonempty (UpTriangle b (T i)))).card = 7) : Nonempty (StrictSevenOwners b t f T) := by
  classical
  let G := Finset.univ.filter (fun i : Fin n => Nonempty (UpTriangle b (T i)))
  have card : G.card = 7 := upCard
  obtain ⟨_,small,pair⟩ := corner_scales b T f t dis per corn
  have h0 (i) := (corn i).1
  have sub (z) : T z ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ z
  have res := clipped_eq_residual b t f T side shape cov dis corn small pair
  have rise {z : Fin n} {i : Fin 3} (hz : FaceContact b (T z) i) :=
    upright_of_contact b hL sides (shape z) (sub z) hz
  have sep (z : {z : Fin n // z ∉ range f}) {i j : Fin 3} (ij : i≠j) (h : FaceContact b (T z.val) i) :
      ¬ FaceTouch b (T z.val) j := contact_excludes_other_face b hL sides (shape _) (sub _)
        (fun i H => z.property ⟨i,(unique i _ H).symm⟩) ij h
  have touch {D : Set Plane} {i : Fin 3} (h : FaceContact b D i) : FaceTouch b D i := by
    obtain ⟨x,hx,_,_,xz,_,_⟩ := h
    exact ⟨x,hx,xz⟩
  have owners (i : Fin 3) : ∃ z : {z : Fin n // z ∉ range f}, FaceContact b (T z.val) i := by
    obtain ⟨j,k,ij,ik,jk⟩ : ∃ j k : Fin 3, i≠j ∧ i≠k ∧ j≠k := by fin_cases i <;> decide
    exact gap_owner b t f T h0 small pair res ij ik jk (strict j k jk)
  choose owner contact using owners
  let p (i : Fin 3) : Fin n := (owner i).val
  have inj : Function.Injective p := by
    intro i j eq
    by_contra h
    have Q : owner i = owner j := Subtype.ext eq
    exact sep (owner i) h (contact i) (Q ▸ touch (contact j))
  have nu (i) : Nonempty (UpTriangle b (T (p i))) := rise (contact i)
  let U (i : Fin 3) := Classical.choice (nu i)
  have fc (i) : Nonempty (UpTriangle b (T (f i))) := by
    rw [(corn i).2.2]; exact ⟨UpTriangle.corner b i _ (h0 i)⟩
  let F := Finset.univ.image f
  let P := Finset.univ.image p
  have disj : Disjoint F P := by
    apply Finset.disjoint_left.mpr
    intro z hz hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact (owner i).property (by simpa [F] using hz)
  have Fcard : F.card=3 := by simp [F,Finset.card_image_of_injective _ f.injective]
  have Pcard : P.card=3 := by simp [P,Finset.card_image_of_injective _ inj]
  have fpcard : (F ∪ P).card=6 := by rw [Finset.card_union_of_disjoint disj,Fcard,Pcard]
  have inc : F ∪ P ⊆ G := by
    intro z hz
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hz with hz|hz
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact fc i
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨U i⟩
  obtain ⟨e,eg,egap⟩ := Finset.exists_mem_notMem_of_card_lt_card (show (F∪P).card<G.card by omega)
  have ee : Nonempty (UpTriangle b (T e)) := (Finset.mem_filter.mp eg).2
  let E := ee.some
  have ef : e∉range f := by intro h; exact egap (Finset.mem_union_left _ (by simpa [F] using h))
  have ep : e∉range p := by intro h; exact egap (Finset.mem_union_right _ (by simpa [P] using h))
  have full : insert e (F∪P)=G := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset eg inc)
    rw [Finset.card_insert_of_notMem egap,fpcard,card]
  have exhaust (z) (h : Nonempty (UpTriangle b (T z))) : z∈range f ∨ z∈range p ∨ z=e := by
    have hz : z∈G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [←full] at hz
    rcases Finset.mem_insert.mp hz with rfl|hh
    · exact Or.inr (Or.inr rfl)
    · have H : z∈range f ∨ z∈range p := by simpa [F,P] using hh
      tauto
  refine ⟨⟨p,fun i => (owner i).property,inj,U,contact,e,E,ef,ep,?_,strict,exhaust⟩⟩
  intro i j k ij ik jk interior
  have uniq (z : {z : Fin n // z ∉ range f}) (ne : z≠owner i) (hz : FaceContact b (T z.val) i) : False := by
    rcases (exhaust z.val (rise hz)).resolve_left z.property with ⟨l,le⟩ | ze
    · have eq : owner l = z := Subtype.ext le
      have li : l ≠ i := fun h => ne (h ▸ eq.symm)
      exact sep (owner l) li (contact l) (eq ▸ touch hz)
    · obtain ⟨x,hx,zx⟩ := touch hz
      have bound := (E.mem_iff x).mp (ze ▸ hx) i
      linarith
  have ends := unique_gap_owner_ends b t f T (owner i) h0 small pair res (equilateral_closed (shape _))
    ij ik jk (strict j k jk) uniq
  apply gap_owner_dimensions b t h0 (U i) (sub _) ij ik jk ends.1 ends.2
  intro a
  rw [←(corn a).2.2]
  exact dis _ _ fun eq => (owner i).property ⟨a,eq.symm⟩

end TriLower
