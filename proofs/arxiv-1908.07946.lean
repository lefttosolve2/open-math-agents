import OMAStatements.S_arxiv_1908_07946

open Finset Finsupp OMA.S_arxiv_1908_07946

namespace OMA.X_arxiv_1908_07946

private theorem nonneg {Y : Type*} (u : Y →₀ ℚ) : 0 ≤ l1 u :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem triangle {Y : Type*} (u v : Y →₀ ℚ) : l1 (u+v) ≤ l1 u+l1 v := by
  classical
  unfold l1
  let S := u.support ∪ v.support
  have h0 (i : Y) (_ : i ∈ S) : |(0:ℚ)| = 0 := abs_zero
  rw [sum_of_support_subset _ (show (u+v).support ⊆ S from Finsupp.support_add) _ h0,
    sum_of_support_subset _ (show u.support ⊆ S from subset_union_left) _ h0,
    sum_of_support_subset _ (show v.support ⊆ S from subset_union_right) _ h0,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => abs_add_le (u i) (v i))

private theorem scale_l1 {Y : Type*} (a : ℚ) (v : Y →₀ ℚ) : l1 (a • v) = |a| * l1 v := by
  unfold l1
  rw [Finsupp.sum_smul_index (fun _ => abs_zero)]
  simp only [abs_mul,Finsupp.sum,Finset.mul_sum]

private theorem perm_l1 {Y : Type*} (e : Y ≃ Y) (v : Y →₀ ℚ) :
    l1 (v.equivMapDomain e) = l1 v := by
  simp [l1,Finsupp.sum,equivMapDomain,Finset.sum_map]

set_option maxHeartbeats 800000 in
private theorem finite_triangle {Y I : Type*} (S : Finset I) (v : I → Y →₀ ℚ) :
    l1 (∑ i ∈ S, v i) ≤ ∑ i ∈ S, l1 (v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [l1]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (triangle _ _).trans (add_le_add_right ih _)

end OMA.X_arxiv_1908_07946

open OMA.X_arxiv_1908_07946

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_07946.main := by
  classical
  intro G X Y _ _ _ R S hR hS φ hφ
  let w (i : X) := l1 (φ (Finsupp.single i 1))
  let C := 1+∑ i ∈ R, w i
  have hC : 0 < C := by dsimp [C]; linarith [Finset.sum_nonneg (fun i _ => nonneg (φ (Finsupp.single i 1))) (s := R)]
  have hbound (i : X) : w i ≤ C := by
    obtain ⟨r,hr,g,rfl⟩ := hR i
    have he := hφ g (Finsupp.single r 1)
    rw [Finsupp.equivMapDomain_single] at he
    have hs : w (g • r) = w r := by
      change l1 (φ (Finsupp.single ((MulAction.toPerm g) r) 1)) = _
      rw [he,perm_l1]
    rw [hs]
    exact (single_le_sum (fun j _ => nonneg (φ (Finsupp.single j 1))) hr).trans
      (by dsimp [C]; linarith)
  refine ⟨C,hC,?_⟩
  intro v
  have hsum : ∑ i ∈ v.support, v i • Finsupp.single i 1 = v := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact Finsupp.sum_single v
  have hv : φ v = ∑ i ∈ v.support, v i • φ (Finsupp.single i 1) := by
    calc
      φ v = φ (∑ i ∈ v.support, v i • Finsupp.single i 1) := congrArg φ hsum.symm
      _ = _ := by simp only [map_sum,map_smul]
  rw [hv]
  calc
    _ ≤ ∑ i ∈ v.support, l1 (v i • φ (Finsupp.single i 1)) := finite_triangle _ _
    _ = ∑ i ∈ v.support, |v i| * w i := by simp only [scale_l1,w]
    _ ≤ ∑ i ∈ v.support, C * |v i| := by
      apply Finset.sum_le_sum
      intro i _
      exact (mul_le_mul_of_nonneg_left (hbound i) (abs_nonneg _)).trans_eq (mul_comm _ _)
    _ = _ := by rw [l1,Finsupp.sum,Finset.mul_sum]
