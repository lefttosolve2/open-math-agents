import OMAStatements.S_mo_134092

open OMA.S_mo_134092 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_134092.main := by
  classical
  intro D r b a y
  have flipEq (z v : Bool) : bit (flip z v) = (if z then -1 else 1)*(bit v-bit z) := by
    cases z <;> cases v <;> norm_num [bit,OMA.S_mo_134092.flip]
  have cancel (i) (c : Fin r → ℝ) :
      bit (y i) = bit (b i) + ∑ j, c j*(bit (a j i)-bit (b i)) ↔
      bit (flip (b i) (y i)) = ∑ j, c j * bit (profile b a i j) := by
    simp only [profile,flipEq]
    by_cases e : b i = true
    · simp only [e,if_true,neg_one_mul,mul_neg,Finset.sum_neg_distrib]
      constructor <;> intro h <;> linarith
    · simp [e,bit]
  constructor
  · rintro ⟨c,hc⟩
    let t (v : Fin r → Bool) := decide ((∑ j, c j*bit (v j))=1)
    have ht (i) : t (profile b a i) = flip (b i) (y i) := by
      have h := (cancel i c).mp (hc i)
      dsimp [t]
      rw [← h]
      cases flip (b i) (y i) <;> norm_num [bit]
    exact ⟨t,c,ht,fun _ ⟨i,hi⟩ => hi ▸ (by rw [ht]; exact (cancel i c).mp (hc i))⟩
  · rintro ⟨t,c,ht,hc⟩
    exact ⟨c,fun i => (cancel i c).mpr (by rw [← ht]; exact hc _ ⟨i,rfl⟩)⟩
