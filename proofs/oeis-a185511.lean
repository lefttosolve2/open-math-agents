import OMAStatements.S_oeis_a185511

open Set OMA.S_oeis_a185511

namespace OMA.X_oeis_a185511

def tri (d : ℕ) : ℕ := (d + 1).choose 2

lemma tri_succ (d : ℕ) : tri (d + 1) = tri d + (d + 1) := by
  unfold tri
  rw [Nat.choose_succ_succ' (d + 1) 1, Nat.choose_one_right, add_comm]

lemma tri_mono : Monotone tri := by
  apply monotone_nat_of_le_succ
  intro d
  rw [tri_succ]
  omega

lemma cell_expr {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    T i j = tri (i + j - 2) + i := by
  unfold T tri
  rw [show i + j - 2 + 1 = i + j - 1 by omega, Nat.choose_two_right,
    show i + j - 1 - 1 = i + j - 2 by omega]

lemma cell_bounds {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    tri (i + j - 2) < T i j ∧ T i j ≤ tri (i + j - 2 + 1) := by
  rw [cell_expr hi hj, tri_succ]
  omega

lemma cell_inj {i j k l : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (h : T i j = T k l) : i = k ∧ j = l := by
  have h₁ := cell_bounds hi hj
  have h₂ := cell_bounds hk hl
  have hd : i + j - 2 = k + l - 2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hm : tri (i + j - 2 + 1) ≤ tri (k + l - 2) := tri_mono (by omega)
      omega
    · have hm : tri (k + l - 2 + 1) ≤ tri (i + j - 2) := tri_mono (by omega)
      omega
  rw [cell_expr hi hj, cell_expr hk hl, hd] at h
  exact ⟨by omega, by omega⟩

lemma cell_surj (m : ℕ) : ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ T i j = m + 1 := by
  induction m with
  | zero => exact ⟨1, 1, by decide, by decide, by decide⟩
  | succ m ih =>
    obtain ⟨i, j, hi, hj, he⟩ := ih
    by_cases hj' : j = 1
    · subst j
      refine ⟨1, i + 1, by omega, by omega, ?_⟩
      rw [cell_expr hi (by omega)] at he
      rw [cell_expr (by omega) (by omega), show 1 + (i + 1) - 2 = (i + 1 - 2) + 1 by omega,
        tri_succ]
      omega
    · refine ⟨i + 1, j - 1, by omega, by omega, ?_⟩
      rw [cell_expr (by omega) (by omega), show i + 1 + (j - 1) - 2 = i + j - 2 by omega,
        ← add_assoc, ← cell_expr hi hj, he]

lemma row_infinite (hc : A185510Conjecture) {i : ℕ} (hi : 1 ≤ i) : (S i).Infinite := by
  have hinj : Set.InjOn (T i) {j : ℕ | 1 ≤ j ∧ (T i j).Prime} :=
    fun _ hx _ hy he => (cell_inj hi hx.1 hi hy.1 he).2
  have hinf : (T i '' {j : ℕ | 1 ≤ j ∧ (T i j).Prime}).Infinite :=
    (hc i hi).image hinj
  apply Infinite.of_image prime
  apply hinf.mono
  rintro _ ⟨j, hj, rfl⟩
  obtain ⟨m, hm⟩ := Nat.subset_range_nth (p := Nat.Prime) hj.2
  have he : prime (m + 1) = T i j := by simpa [prime] using hm
  exact ⟨m + 1, ⟨by omega, j, hj.1, he.symm⟩, he⟩

end OMA.X_oeis_a185511

open OMA.X_oeis_a185511

theorem OMA.solution : type_of% @OMA.S_oeis_a185511.main := by
  intro hc a ha
  have hu (i j : ℕ) (hi : 1 ≤ i) : U i j ∈ S i :=
    Nat.nth_mem_of_infinite (row_infinite hc hi) _
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨i, j, hi, hj, he⟩ := cell_surj (m - 1)
    rw [Nat.sub_add_cancel hm] at he
    rw [← he, ha i j hi hj]
    exact (hu i j hi).1
  · intro m hm m' hm' h
    obtain ⟨i, j, hi, hj, he⟩ := cell_surj (m - 1)
    obtain ⟨k, l, hk, hl, he'⟩ := cell_surj (m' - 1)
    rw [Nat.sub_add_cancel hm] at he
    rw [Nat.sub_add_cancel hm'] at he'
    rw [← he, ← he', ha i j hi hj, ha k l hk hl] at h
    obtain ⟨c, hc₁, hc₂⟩ := (hu i j hi).2
    obtain ⟨d, hd₁, hd₂⟩ := (hu k l hk).2
    rw [h] at hc₂
    have hik := (cell_inj hi hc₁ hk hd₁ (hc₂.trans hd₂.symm)).1
    subst k
    have hjl := Nat.nth_injective (row_infinite hc hi) h
    have : j = l := by omega
    subst l
    exact he.symm.trans he'
  · intro m hm
    have hp : (prime m).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (m - 1)
    obtain ⟨i, j, hi, hj, he⟩ := cell_surj (prime m - 1)
    rw [Nat.sub_add_cancel hp.one_le] at he
    have hmem : m ∈ S i := ⟨hm, j, hj, he⟩
    obtain ⟨k, hk⟩ := Nat.subset_range_nth (p := fun m => m ∈ S i) hmem
    have hcell : 1 ≤ T i (k + 1) := by rw [cell_expr hi (by omega)]; omega
    refine ⟨T i (k + 1), hcell, ?_⟩
    rw [ha i _ hi (by omega)]
    simpa [U] using hk
