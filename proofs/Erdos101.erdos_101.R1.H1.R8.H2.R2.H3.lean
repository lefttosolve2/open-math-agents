import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8_H2_R2
/-! Hyperplane concentration for singular ordered samples. -/

open scoped Matrix
open Matrix
namespace SingularRows

variable {ι W : Type} [DecidableEq ι] [Fintype ι] (v : W → ι → ℝ)

def erased (i : ι) (y : {j : ι // j ≠ i} → W) : Matrix ι ι ℝ :=
  Matrix.of fun j => if h : j = i then 0 else v (y ⟨j,h⟩)

lemma erased_singular (i : ι) (y : {j : ι // j ≠ i} → W) :
    (erased v i y).det = 0 :=
  det_eq_zero_of_row_eq_zero i (by simp [erased])

noncomputable def normal (i : ι) (y : {j : ι // j ≠ i} → W) : ι → ℝ :=
  (Matrix.exists_mulVec_eq_zero_iff.mpr (erased_singular v i y)).choose

lemma pivot (x : ι → W) (h : (Matrix.of fun i j => v (x i) j).det = 0) :
    ∃ i, dotProduct (v (x i)) (normal v i fun j => x j.val) = 0 := by
  let A := Matrix.of fun i j => v (x i) j
  obtain ⟨c, hc, hleft⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! hz
    exact hc (funext hz)
  let y : {j : ι // j ≠ i} → W := fun j => x j.val
  let a := normal v i y
  have hz : erased v i y *ᵥ a = 0 :=
    (Matrix.exists_mulVec_eq_zero_iff.mpr (erased_singular v i y)).choose_spec.2
  have hoff (j : ι) (hj : j ≠ i) : (A *ᵥ a) j = 0 := by
    simpa [Matrix.mulVec, erased, hj, A, y] using congrFun hz j
  have hsum : ∑ j, c j * (A *ᵥ a) j = 0 := by
    change c ⬝ᵥ (A *ᵥ a) = 0
    rw [dotProduct_mulVec, show c ᵥ* A = 0 from hleft, zero_dotProduct]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hoff j hj]) (by simp)] at hsum
  exact ⟨i,(mul_eq_zero.mp hsum).resolve_left hi⟩
end SingularRows

namespace SingularRows
open scoped Matrix
open Matrix Finset
variable {ι W : Type} [DecidableEq ι] [Fintype ι] [Nonempty ι] [Fintype W]
variable (v : W → ι → ℝ)
open scoped Classical in
lemma packing (δ : ℝ) (hδ : 0 < δ)
    (mass : δ * (Fintype.card W : ℝ) ^ Fintype.card ι ≤
        ((univ.filter (fun x : ι → W => (Matrix.of fun i j => v (x i) j).det = 0)).card : ℝ)) :
    ∃ a : ι → ℝ, a ≠ 0 ∧
      δ / Fintype.card ι * Fintype.card W ≤
       ((univ.filter fun p => dotProduct (v p) a = 0).card : ℝ) := by
  classical
  let n := Fintype.card ι
  let m := Fintype.card W
  let T := δ / n * m
  let E (i : ι) := univ.filter fun x : ι → W =>
    dotProduct (v (x i)) (normal v i fun j => x j.val) = 0
  by_contra! hn
  by_cases hm : m = 0
  · obtain ⟨i⟩ := ‹Nonempty ι›
    have ha : (fun _ : ι => (1:ℝ)) ≠ 0 := fun h => by simpa using congrFun h i
    have hh := hn _ ha
    change Fintype.card W = 0 at hm
    simp [hm] at hh
    exact (Nat.cast_nonneg _).not_gt hh
  have hmain : (univ.filter (fun x : ι → W => (Matrix.of fun i j => v (x i) j).det = 0)) ⊆ univ.biUnion E := by
    intro x hx
    obtain ⟨i, hi⟩ := pivot v x (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hcard := (card_le_card hmain).trans (card_biUnion_le)
  have each (i : ι) : ((E i).card : ℝ) < m ^ (n-1) * T := by
    let r (x : ι → W) (j : {j : ι // j ≠ i}) := x j.val
    let F (y : {j : ι // j ≠ i} → W) := univ.filter fun p => dotProduct (v p) (normal v i y) = 0
    have hf (y : {j : ι // j ≠ i} → W) :
        (((E i).filter fun x => r x = y).card : ℝ) < T := by
      have hle : ((E i).filter fun x => r x = y).card ≤ (F y).card := by
        apply card_le_card_of_injOn (fun x => x i)
        · intro x hx
          obtain ⟨hx, hy⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨mem_univ _, hy ▸ (mem_filter.mp hx).2⟩
        · intro x hx z hz h
          apply (Equiv.funSplitAt i W).injective
          exact Prod.ext h ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)
      exact (Nat.cast_le.mpr hle).trans_lt (hn _ (Matrix.exists_mulVec_eq_zero_iff.mpr (erased_singular v i y)).choose_spec.1)
    have hcount := card_eq_sum_card_fiberwise (s := E i) (t := univ) (f := r) (fun _ _ => mem_univ _)
    have : Nonempty W := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hm)
    rw [hcount, Nat.cast_sum]
    calc
      _ < ∑ _y : {j : ι // j ≠ i} → W, T :=
        sum_lt_sum_of_nonempty univ_nonempty fun y _ => hf y
      _ = _ := by simp [m,n,Fintype.card_subtype_compl]
  have H : δ * (m : ℝ)^n < ∑ _i : ι, (m:ℝ)^(n-1)*T :=
    (mass.trans (show _ ≤ ∑ i, ((E i).card : ℝ) by exact_mod_cast hcard)).trans_lt
      (by simpa using sum_lt_sum_of_nonempty univ_nonempty (fun i _ => each i))
  have hnpos : 0 < n := Fintype.card_pos
  have hnreal : (n:ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
  have hexp : (m:ℝ) ^ n = (m:ℝ)^(n-1)*m := by
    conv_lhs => rw [show n = (n-1)+1 by omega, pow_succ]
  rw [hexp] at H
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at H
  change δ * ((m:ℝ)^(n-1)*m) < (n:ℝ)*((m:ℝ)^(n-1)*(δ/n*m)) at H
  have heq : (n:ℝ)*((m:ℝ)^(n-1)*(δ/n*m)) = δ * ((m:ℝ)^(n-1)*m) := by
    field_simp
  rw [heq] at H
  exact (lt_irrefl _ H)
end SingularRows

-- Uses the singular-sample counting argument of @proxical in #69165.
-- Rescale its density to the external reference size n in @bennybuoy's #74805.
open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R2.H3 := by
  classical
  intro I _ _ _ U v n β hun hb mass
  let k := Fintype.card I
  have hk : 0 < k := Fintype.card_pos
  have hkr : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hn0 : ∃ a : I → ℝ, a ≠ 0 := ⟨fun _ => 1, fun h => by
    obtain ⟨i⟩ := ‹Nonempty I›
    simpa using congrFun h i⟩
  by_cases hn : n = 0
  · obtain ⟨a,ha⟩ := hn0
    exact ⟨a,ha,by simp [hn]; positivity⟩
  have hnp : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hu : 0 < U.card := by
    by_contra! hz
    have he : U = ∅ := Finset.card_eq_zero.mp (by omega)
    subst U
    haveI : IsEmpty ↥(∅ : Finset ℝ²) := ⟨fun p => Finset.notMem_empty _ p.property⟩
    have he' : (Finset.univ : Finset (I → ↥(∅ : Finset ℝ²))) = ∅ := Finset.univ_eq_empty
    rw [he',Finset.filter_empty, Finset.card_empty, Nat.cast_zero] at mass
    exact (mul_pos hb (pow_pos hnp _)).not_ge mass
  have hp : (0:ℝ) < U.card := Nat.cast_pos.mpr hu
  have hur : (U.card:ℝ) ≤ n := by exact_mod_cast hun
  let δ := β * n / U.card
  have hδ : 0 < δ := div_pos (mul_pos hb hnp) hp
  have heq (u : ℝ) : u ^ k = u^(k-1)*u := by
    conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ]
  have hscale : δ * (U.card:ℝ)^k ≤ β * (n:ℝ)^k := by
    rw [heq,heq (n:ℝ)]
    calc
      _ = β * n * (U.card:ℝ)^(k-1) := by dsimp [δ]; field_simp
      _ ≤ β * n * (n:ℝ)^(k-1) := by gcongr
      _ = _ := by ring
  have hh := hscale.trans mass
  obtain ⟨a,ha,h⟩ := SingularRows.packing (W := ↥U) (fun p => v p.val) δ hδ
    (by rw [Fintype.card_coe]; apply hh.trans_eq; congr 2)
  let P := fun p : ℝ² => ∑ j, a j * v p j = 0
  have hc := congrArg Finset.card (Finset.filter_attach P U)
  simp only [Finset.card_map, Finset.card_attach] at hc
  have h' : δ / k * U.card ≤ ((U.filter P).card:ℝ) := by
    rw [← hc, ← Fintype.card_coe] 
    apply h.trans_eq
    congr 2
    ext p
    constructor
    · intro hp'
      exact Finset.mem_filter.mpr ⟨Finset.mem_attach ..,by simpa only [dotProduct,P,mul_comm] using (Finset.mem_filter.mp hp').2⟩
    · intro hp'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [dotProduct,P,mul_comm] using (Finset.mem_filter.mp hp').2⟩
  refine ⟨a,ha,?_⟩
  calc
    β * n = (k:ℝ) * (δ / k * U.card) := by dsimp [δ]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h' hkr.le
