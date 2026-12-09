import SquaredRectangleProfile
import SquaredRectangleGraph
import Mathlib.Data.Finset.Sort

/-! Relabel the occupied heights of a squared rectangle in ascending order and
apply the finite network classification. -/
namespace TriLower.SquareProfile

private theorem filterImage {S : Finset Edge} {F : Edge → Edge} {p q : Edge → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ e ∈ S, p (F e) ↔ q e) :
    (S.image F).filter p = (S.filter q).image F := by
  ext e
  simp only [Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨⟨f,hf,rfl⟩,hp⟩
    exact ⟨f,⟨hf,(h f hf).mp hp⟩,rfl⟩
  · rintro ⟨f,⟨hf,hq⟩,rfl⟩
    exact ⟨⟨f,hf,rfl⟩,(h f hf).mpr hq⟩

/-- A rectangle with at least two integer-sided squares of pairwise different
widths has at least nine squares. Only the widths of its horizontal strips are used. -/
theorem Profile.nine_le_card {S : Finset Edge} {H W : ℕ} (P : Profile S H W)
    (count : 2 ≤ S.card) : 9 ≤ S.card := by
  classical
  by_contra! small
  have hsmall : S.card ≤ 8 := by omega
  let L := levels S
  let v := L.card
  let o : Fin v ≃o L := L.orderIsoOfFin rfl
  let rank := fun x : ℕ => if hx : x ∈ L then (o.symm ⟨x,hx⟩).val else 0
  let ht := fun k : ℕ => if hk : k < v then (o ⟨k,hk⟩).val else 0
  have rlt {x} (hx : x ∈ L) : rank x < v := by
    simp only [rank,dif_pos hx]
    exact (o.symm ⟨x,hx⟩).isLt
  have memht {k} (hk : k < v) : ht k ∈ L := by
    simp only [ht,dif_pos hk]
    exact (o ⟨k,hk⟩).2
  have ht_rank {x} (hx : x ∈ L) : ht (rank x) = x := by
    unfold ht
    rw [dif_pos (rlt hx)]
    simp only [rank,dif_pos hx]
    exact congrArg Subtype.val (o.apply_symm_apply ⟨x,hx⟩)
  have rank_ht {k} (hk : k < v) : rank (ht k) = k := by
    unfold rank
    rw [dif_pos (memht hk)]
    simp only [ht,dif_pos hk]
    exact congrArg Fin.val (o.symm_apply_apply ⟨k,hk⟩)
  have strict {x y} (hx : x∈L) (hy : y∈L) (e : x<y) : rank x < rank y := by
    simp only [rank,dif_pos hx,dif_pos hy]
    exact o.symm.strictMono (show (⟨x,hx⟩ : L) < ⟨y,hy⟩ from e)
  have zeroM : 0 ∈ L := mem_levels_iff.mpr (.inl P.bottom)
  have topM : H ∈ L := mem_levels_iff.mpr (.inr P.top)
  have v2 : 2 ≤ v := P.levels_card_ge_two
  have vz : 0 < v := by omega
  have near : v-1 < v := by omega
  have r0 : rank 0 = 0 := by
    have z := rank_ht vz
    by_cases e : ht 0 = 0
    · simpa [e] using z
    · have h := strict zeroM (memht vz) (show 0 < ht 0 by omega)
      omega
  have rH : rank H + 1 = v := by
    have z := rank_ht near
    have h := rlt topM
    have b := P.level_le (memht near)
    by_cases e : ht (v-1) = H
    · rw [e] at z
      omega
    · have y := strict (memht near) topM (show ht (v-1) < H by omega)
      omega
  have lo (e : Edge) (he : e∈S) : e.1 ∈ L := Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
  have hi (e : Edge) (he : e∈S) : e.2 ∈ L := Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
  let F := fun e : Edge => (rank e.1,rank e.2)
  let E := S.image F
  have inj : Set.InjOn F (↑S : Set Edge) := by
    intro a ha b hb he
    have l := congrArg (fun e : Edge => ht e.1) he
    have r := congrArg (fun e : Edge => ht e.2) he
    exact Prod.ext (by simpa [F,ht_rank (lo a ha),ht_rank (lo b hb)] using l)
      (by simpa [F,ht_rank (hi a ha),ht_rank (hi b hb)] using r)
  have card : E.card = S.card := Finset.card_image_of_injOn inj
  have cardPart (T : Finset Edge) (hs : T ⊆ S) : (T.image F).card = T.card :=
    Finset.card_image_of_injOn (inj.mono hs)
  have matching {x k : ℕ} (hx : x ∈ L) (hk : k<v) : rank x = k ↔ x = ht k := by
    constructor
    · intro he
      rw [←he,ht_rank hx]
    · rintro rfl
      exact rank_ht hk
  have lower (k : ℕ) (hk : k<v) : E.filter (fun e => e.1=k) = (starts S (ht k)).image F :=
    filterImage (fun e he => matching (lo e he) hk)
  have upper (k : ℕ) (hk : k<v) : E.filter (fun e => e.2=k) = (ends S (ht k)).image F :=
    filterImage (fun e he => matching (hi e he) hk)
  have inside (k : ℕ) (h1 : 0<k) (h2 : k+1<v) : 0<ht k ∧ ht k<H := by
    have hk : k<v := by omega
    have z := rank_ht hk
    have b := P.level_le (memht hk)
    constructor
    · by_contra! hh
      have he : ht k = 0 := by omega
      rw [he,r0] at z
      omega
    · by_contra! hh
      have he : ht k = H := by omega
      rw [he] at z
      omega
  let h := fun i : ℕ => (ht i : ℝ)
  have drop (e : Edge) (he : e∈S) : h (F e).2 - h (F e).1 = (width e : ℝ) := by
    simp [h,F,ht_rank (lo e he),ht_rank (hi e he),width,Nat.cast_sub (P.bounded e he).1.le]
  have sum_image (T : Finset Edge) (s : T ⊆ S) :
      (∑ e ∈ T.image F, (h e.2 - h e.1)) = ((∑ e ∈ T, width e : ℕ) : ℝ) := by
    rw [Finset.sum_image (inj.mono s)]
    push_cast
    exact Finset.sum_congr rfl (fun e he => drop e (s he))
  apply False.elim
  obtain ⟨x,hx,y,hy,neq,eq⟩ := @TriLower.SquareNetwork.ordered_graph_repeats E v h
    ⟨v2,P.levels_card_le_six hsmall⟩ (card ▸ ⟨count,hsmall⟩)
    (by
      intro e he
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
      exact ⟨strict (lo f hf) (hi f hf) (P.bounded f hf).1,rlt (hi f hf)⟩)
    (by
      obtain ⟨e,he⟩ := P.bottom
      obtain ⟨he,ez⟩ := Finset.mem_filter.mp he
      exact ⟨F e,Finset.mem_image_of_mem _ he,by change rank e.1 = 0; rw [ez,r0]⟩)
    (by
      obtain ⟨e,he⟩ := P.top
      obtain ⟨he,ez⟩ := Finset.mem_filter.mp he
      exact ⟨F e,Finset.mem_image_of_mem _ he,by change rank e.2+1 = v; rw [ez,rH]⟩)
    (by
      intro k k1 k2
      have hk : k<v := by omega
      obtain ⟨h1,h2⟩ := inside k k1 k2
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩,degree⟩ := P.internal (memht hk) h1 h2
      obtain ⟨as,ak⟩ := Finset.mem_filter.mp ha
      obtain ⟨bs,bk⟩ := Finset.mem_filter.mp hb
      refine ⟨⟨F a,Finset.mem_image_of_mem _ as,(matching (lo a as) hk).mpr ak⟩,
        ⟨F b,Finset.mem_image_of_mem _ bs,(matching (hi b bs) hk).mpr bk⟩,?_⟩
      rw [lower k hk,upper k hk,
        cardPart (starts S (ht k)) (Finset.filter_subset _ _),
        cardPart (ends S (ht k)) (Finset.filter_subset _ _)]
      exact degree)
    (by
      intro k k1 k2
      have hk : k<v := by omega
      obtain ⟨h1,h2⟩ := inside k k1 k2
      rw [lower k hk,upper k hk,sum_image (starts S (ht k)) (Finset.filter_subset _ _),
        sum_image (ends S (ht k)) (Finset.filter_subset _ _),P.balance h1 h2])
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hy
  rw [drop e he,drop f hf] at eq
  exact neq (congrArg F (P.distinct e he f hf (by exact_mod_cast eq)))

end TriLower.SquareProfile
