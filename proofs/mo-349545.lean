import OMAStatements.S_mo_349545

open OMA.S_mo_349545
open scoped BigOperators

lemma oma_mo349545_point {v k : ℕ} {B : Finset (Finset (Fin v))}
    (hk : 2 ≤ k) (hB : IsPacking v k B) (x : Fin v) :
    (B.filter (fun b => x ∈ b)).card ≤ (v - 1) / (k - 1) := by
  classical
  let F := B.filter (fun b => x ∈ b)
  have hdis : (↑F : Set (Finset (Fin v))).PairwiseDisjoint (fun b => b.erase x) := by
    intro b hb c hc hbc
    have hb' : b ∈ B ∧ x ∈ b := Finset.mem_filter.mp (show b ∈ F from hb)
    have hc' : c ∈ B ∧ x ∈ c := Finset.mem_filter.mp (show c ∈ F from hc)
    apply Finset.disjoint_left.mpr
    intro y hyb hyc
    have hyb' := Finset.mem_erase.mp hyb
    have hyc' := Finset.mem_erase.mp hyc
    exact hbc (hB.2 x y hyb'.1.symm b hb'.1 c hc'.1 hb'.2 hyb'.2 hc'.2 hyc'.2)
  have hsub : F.biUnion (fun b => b.erase x) ⊆ Finset.univ.erase x := by
    intro y hy
    obtain ⟨b, _, hyb⟩ := Finset.mem_biUnion.mp hy
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyb).1, Finset.mem_univ _⟩
  have hcount : (F.biUnion (fun b => b.erase x)).card = F.card * (k - 1) := by
    rw [Finset.card_biUnion hdis]
    calc
      (∑ b ∈ F, (b.erase x).card) = ∑ _b ∈ F, (k - 1) := by
        apply Finset.sum_congr rfl
        intro b hb
        obtain ⟨hbB, hxb⟩ := Finset.mem_filter.mp (show b ∈ B.filter (fun b => x ∈ b) from hb)
        rw [Finset.card_erase_of_mem hxb, hB.1 b hbB]
      _ = F.card * (k - 1) := by simp
  have hcard := Finset.card_le_card hsub
  rw [hcount, Finset.card_erase_of_mem (Finset.mem_univ x)] at hcard
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  exact (Nat.le_div_iff_mul_le (by omega : 0 < k - 1)).mpr hcard

lemma oma_mo349545_bound (v k : ℕ) (hk : 2 ≤ k)
    (B : Finset (Finset (Fin v))) (hB : IsPacking v k B) :
    B.card ≤ v * ((v - 1) / (k - 1)) / k := by
  classical
  have hcount :
      (∑ x : Fin v, (B.filter (fun b => x ∈ b)).card) = B.card * k := by
    calc
      (∑ x : Fin v, (B.filter (fun b => x ∈ b)).card) =
          ∑ x : Fin v, ∑ b ∈ B, (if x ∈ b then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.sum_filter]
        simp
      _ = ∑ b ∈ B, ∑ x : Fin v, (if x ∈ b then 1 else 0 : ℕ) :=
        Finset.sum_comm
      _ = B.card * k := by
        calc
          (∑ b ∈ B, ∑ x : Fin v, (if x ∈ b then 1 else 0 : ℕ)) = ∑ _b ∈ B, k := by
            apply Finset.sum_congr rfl
            intro b hb
            rw [← Finset.sum_filter]
            have hf : (Finset.univ.filter (fun x => x ∈ b)) = b := by
              ext x
              simp
            rw [hf]
            simpa using hB.1 b hb
          _ = B.card * k := by simp
  apply (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr
  rw [← hcount]
  calc
    (∑ x : Fin v, (B.filter (fun b => x ∈ b)).card) ≤
        ∑ _x : Fin v, (v - 1) / (k - 1) := by
      exact Finset.sum_le_sum (fun x _ => oma_mo349545_point hk hB x)
    _ = v * ((v - 1) / (k - 1)) := by simp

theorem OMA.solution : type_of% @OMA.S_mo_349545.main := by
  constructor
  · exact oma_mo349545_bound
  · intro v hv B hB
    have h := oma_mo349545_bound v 6 (by omega) B hB
    have hd : (v - 1) / 5 ≤ 10 := by omega
    have hm : v * ((v - 1) / 5) ≤ 55 * 10 := Nat.mul_le_mul hv hd
    change B.card ≤ v * ((v - 1) / 5) / 6 at h
    omega
