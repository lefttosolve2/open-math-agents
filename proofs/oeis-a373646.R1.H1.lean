import OMAReductions.R_oeis_a373646_R1

open OMA.S_oeis_a373646

namespace OMA.Solution_a373646

private def divSumGo (p : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | d + 1, acc => divSumGo p d (if p % (d + 1) = 0 then acc + (d + 1) else acc)

private lemma divSumGo_eq (p d acc : ℕ) :
    divSumGo p d acc = acc + ∑ i ∈ (Finset.Ico 1 (d + 1)).filter (· ∣ p), i := by
  induction d generalizing acc with
  | zero =>
    simp [divSumGo]
  | succ d ih =>
    rw [divSumGo, ih]
    have hmem : d + 1 ∉ Finset.Ico 1 (d + 1) := by simp
    have hico : Finset.Ico 1 (d + 2) = insert (d + 1) (Finset.Ico 1 (d + 1)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hico, Finset.filter_insert]
    by_cases hm : p % (d + 1) = 0
    · have hd : d + 1 ∣ p := Nat.dvd_of_mod_eq_zero hm
      have hnf : d + 1 ∉ (Finset.Ico 1 (d + 1)).filter (· ∣ p) := by simp [hmem]
      simp only [hm, ↓reduceIte, hd, Finset.sum_insert hnf]
      omega
    · have hnd : ¬ (d + 1 ∣ p) := fun h => hm (Nat.mod_eq_zero_of_dvd h)
      simp only [hm, ↓reduceIte, hnd]

private lemma not_isPractical_of_odd {p : ℕ} (hp1 : 1 < p) (hodd : p % 2 = 1) :
    ¬ IsPractical p := by
  rintro ⟨_, h⟩
  obtain ⟨s, hs, hsum⟩ := h 2 hp1
  have hsub : s ⊆ {1} := by
    intro i hi
    have hid : i ∈ p.divisors := hs hi
    have hip : i ∣ p := Nat.dvd_of_mem_divisors hid
    have hi_pos : 0 < i := Nat.pos_of_mem_divisors hid
    have hi_le : i ≤ 2 := by
      calc i ≤ ∑ x ∈ s, x := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hi
        _ = 2 := hsum
    have hi_ne2 : i ≠ 2 := by
      intro heq
      rw [heq] at hip
      omega
    simp only [Finset.mem_singleton]
    omega
  have hle : ∑ x ∈ s, x ≤ ∑ x ∈ ({1} : Finset ℕ), x :=
    Finset.sum_le_sum_of_subset hsub
  simp only [Finset.sum_singleton] at hle
  omega

private lemma not_isPractical_of_witness {p m : ℕ} (hm1 : 1 ≤ m) (hmp : m ≤ p)
    (hdvd : p % m ≠ 0) (hsum : divSumGo p (m - 1) 0 < m) : ¬ IsPractical p := by
  rintro ⟨_, h⟩
  obtain ⟨s, hs, hs_sum⟩ := h m hmp
  have hsub : s ⊆ (Finset.Ico 1 m).filter (· ∣ p) := by
    intro i hi
    have hid : i ∈ p.divisors := hs hi
    have hip : i ∣ p := Nat.dvd_of_mem_divisors hid
    have hi_pos : 0 < i := Nat.pos_of_mem_divisors hid
    have hi_le : i ≤ m := by
      calc i ≤ ∑ x ∈ s, x := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hi
        _ = m := hs_sum
    have hi_ne : i ≠ m := by
      intro heq
      rw [heq] at hip
      exact hdvd (Nat.mod_eq_zero_of_dvd hip)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi_pos, by omega⟩, hip⟩
  have hle : ∑ x ∈ s, x ≤ ∑ x ∈ (Finset.Ico 1 m).filter (· ∣ p), x :=
    Finset.sum_le_sum_of_subset hsub
  have heq := divSumGo_eq p (m - 1) 0
  have hm1' : m - 1 + 1 = m := Nat.sub_add_cancel hm1
  rw [hm1', zero_add] at heq
  omega

private def witnesses : List ℕ := [16, 4, 8, 4, 64, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 128, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 64, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 512, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 64, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 128, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 64, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 256, 4, 8, 4, 16, 4, 8, 4, 559, 4, 8, 4, 16, 4, 8, 4, 64, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 128, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 64, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 2048, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 64, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 128, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 64, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 256, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 1135, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 128, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 64, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 512, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 64, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 128, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 64, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 256, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 64, 4, 8, 4, 16, 4, 8, 4, 559, 4, 8, 4, 16, 4, 8, 4, 128, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 64, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 1024, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 64, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 128, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 64, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 256, 4, 8, 4, 16, 4, 8, 4, 32, 4, 8, 4, 16, 4, 8, 4, 64]

private def checkOne (j w : ℕ) : Bool :=
  let p := 8541224 - polygonal (2 * j)
  decide (1 ≤ w) && decide (w ≤ p) && decide (p % w ≠ 0) && decide (divSumGo p (w - 1) 0 < w)

private def checkList (j : ℕ) : List ℕ → Bool
  | [] => true
  | w :: ws => checkOne j w && checkList (j + 1) ws

private theorem witnesses_len : witnesses.length = 517 := by decide +kernel

private theorem checkList_ok : checkList 0 witnesses = true := by decide +kernel

private lemma checkList_get (j : ℕ) (l : List ℕ) (h : checkList j l = true)
    (i : ℕ) (hi : i < l.length) : checkOne (j + i) l[i] = true := by
  induction l generalizing j i with
  | nil => simp at hi
  | cons w ws ih =>
    simp only [checkList, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := ih (j + 1) h.2 i (by simpa using hi)
      rw [Nat.add_assoc, Nat.add_comm 1 i] at this
      exact this

end OMA.Solution_a373646

theorem OMA.solution : OMA.R_oeis_a373646_R1.H1 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨p, k, hp_prac, hpk⟩
  have hk_lt : k < 1034 := by
    by_contra! hge
    have h16 : 16530 ≤ 16 * k - 14 := by omega
    have hmul : 1034 * 16530 ≤ k * (16 * k - 14) := Nat.mul_le_mul hge h16
    have hpoly : 8546010 ≤ polygonal k := by
      unfold polygonal
      omega
    omega
  by_cases hodd : k % 2 = 1
  · have hpoly_le : polygonal k ≤ 8529481 := by
      unfold polygonal
      have hk1 : k ≤ 1033 := by omega
      have h16 : 16 * k - 14 ≤ 16514 := by omega
      have hmul : k * (16 * k - 14) ≤ 1033 * 16514 := Nat.mul_le_mul hk1 h16
      omega
    have hp_gt1 : 1 < p := by omega
    have hpoly_odd : polygonal k % 2 = 1 := by
      unfold polygonal
      have hpos : 1 ≤ k := by omega
      have h16 : 16 * k - 14 = 2 * (8 * k - 7) := by omega
      rw [h16, show k * (2 * (8 * k - 7)) = 2 * (k * (8 * k - 7)) by ring, Nat.mul_div_right _ (by decide)]
      have hmod : (8 * k - 7) % 2 = 1 := by omega
      rw [Nat.mul_mod, hodd, hmod]
    have hp_odd : p % 2 = 1 := by omega
    exact OMA.Solution_a373646.not_isPractical_of_odd hp_gt1 hp_odd hp_prac
  · have hj_lt : k / 2 < OMA.Solution_a373646.witnesses.length := by
      rw [OMA.Solution_a373646.witnesses_len]
      omega
    have hchk := OMA.Solution_a373646.checkList_get 0 OMA.Solution_a373646.witnesses
      OMA.Solution_a373646.checkList_ok (k / 2) hj_lt
    simp only [zero_add, OMA.Solution_a373646.checkOne, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hk_eq : 2 * (k / 2) = k := by omega
    rw [hk_eq] at hchk
    have hp_eq : 8541224 - polygonal k = p := by omega
    rw [hp_eq] at hchk
    exact OMA.Solution_a373646.not_isPractical_of_witness hchk.1.1.1 hchk.1.1.2 hchk.1.2 hchk.2 hp_prac
