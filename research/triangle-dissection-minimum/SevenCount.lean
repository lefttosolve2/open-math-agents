import FiveClipped
import SixUpContact
import GapOwners
import SevenBreaks
import CutSamples

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower
open Classical

theorem five_upright {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (s : Fin n → ℕ)
    (shape : ∀ i, IsEquilateralTriangle (s i : ℝ) (T i))
    (sub : ∀ i, T i ⊆ convexHull ℝ (range b)) (L : ℝ) (hL : 0<L)
    (sides : ∀ i j, i≠j → dist (b i) (b j)=L)
    (corn : ∀ i, 0<t i ∧ t i≤1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i ∈ T j → j=f i)
    (small : ∀ i, t i < 1) (pair : ∀ i j, i≠j → t i+t j ≤ 1) (hinj : Function.Injective t)
    (hc : clipped b t = ⋃ j : {j : Fin n // j ∉ range f}, T j.val) :
    5 ≤ (Finset.univ.filter (fun i => Nonempty (UpTriangle b (T i)))).card := by
  classical
  have sep (z : {j : Fin n // j ∉ range f}) (i j : Fin 3) (hij : i≠j)
      (hi : FaceContact b (T z.val) i) : ¬FaceTouch b (T z.val) j :=
    contact_excludes_other_face b hL sides (shape _) (sub _)
      (fun k hk => z.property ⟨k,(unique k _ hk).symm⟩) hij hi
  obtain ⟨e,d,hed,⟨i,hi⟩,⟨j,hj⟩⟩ :=
    two_gap_owners b t f T (fun k => (corn k).1) small pair hinj hc sep
  let F := Finset.univ.image f
  have hf : F.card = 3 := by simp [F,Finset.card_image_of_injective _ f.injective]
  have ne : e.val ∉ F := by simpa [F] using e.property
  have nd : d.val ∉ F := by simpa [F] using d.property
  have ed : e.val ≠ d.val := fun h => hed (Subtype.ext h)
  have ned : e.val ∉ insert d.val F := by simp [ed,ne]
  have card : (insert e.val (insert d.val F)).card=5 := by
    rw [Finset.card_insert_of_notMem ned,Finset.card_insert_of_notMem nd,hf]
  rw [← card]
  apply Finset.card_le_card
  intro z hz
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rcases Finset.mem_insert.mp hz with rfl|hz
  · exact upright_of_contact b hL sides (shape _) (sub _) hi
  rcases Finset.mem_insert.mp hz with rfl|hz
  · exact upright_of_contact b hL sides (shape _) (sub _) hj
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hz
  rw [(corn k).2.2]
  exact ⟨UpTriangle.corner b k _ (corn k).1⟩

theorem three_nonup_of_cut_capacity {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (T : Fin n → Set Plane)
    (v : Fin 5 → Plane) (vinj : Function.Injective v) (cuts : ∀ i, IsCut b t (v i))
    (cover : ∀ i, ∃ z : Fin n, ¬Nonempty (UpTriangle b (T z)) ∧ v i ∈ T z)
    (cap : ∀ z, ¬Nonempty (UpTriangle b (T z)) → ∀ P Q R : Plane,
      IsCut b t P → IsCut b t Q → IsCut b t R → P≠Q → P≠R → Q≠R →
      P∈T z → Q∈T z → R∈T z → False) :
    3 ≤ (Finset.univ.filter (fun i => ¬Nonempty (UpTriangle b (T i)))).card := by
  classical
  choose o ho hm using cover
  let F := Finset.univ.filter (fun i => ¬Nonempty (UpTriangle b (T i)))
  have hF (i) : o i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho i⟩
  let g (i : Fin 5) : F := ⟨o i,hF i⟩
  change 3 ≤ F.card
  by_contra hn
  have lt := lt_of_not_ge hn
  have hc : Fintype.card F * 2 < Fintype.card (Fin 5) := by
    rw [Fintype.card_coe,Fintype.card_fin]; omega
  obtain ⟨z,hz⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card g hc
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp hz
  have mem (a : Fin 5) (ha : g a = z) : v a ∈ T z.val :=
    (congrArg Subtype.val ha : o a=z.val) ▸ hm a
  exact cap z.val (Finset.mem_filter.mp z.property).2 _ _ _ (cuts i) (cuts j) (cuts k)
    (vinj.ne ij) (vinj.ne ik) (vinj.ne jk)
    (mem i (Finset.mem_filter.mp hi).2) (mem j (Finset.mem_filter.mp hj).2) (mem k (Finset.mem_filter.mp hk).2)

end TriLower
