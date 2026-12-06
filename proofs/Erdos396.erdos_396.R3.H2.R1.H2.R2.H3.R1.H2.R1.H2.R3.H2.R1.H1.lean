import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R3_H2_R1

theorem L1 : ∀ (T D b p i : ℕ), p.Prime → T ≤ p → (¬ p ∣ D) → ((Finset.range T).filter (fun t => D * (b + t) ≡ i + 1 [MOD p])).card ≤ 1 := by
  intro T D b p i hp hTp hD
  apply Finset.card_le_one.mpr
  intro u hu v hv
  obtain ⟨hu, heu⟩ := Finset.mem_filter.mp hu
  obtain ⟨hv, hev⟩ := Finset.mem_filter.mp hv
  have hm : b + u ≡ b + v [MOD p] :=
    (heu.trans hev.symm).cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hD)
  have huv : u % p = v % p := Nat.ModEq.add_left_cancel' b hm
  have hup : u < p := (Finset.mem_range.mp hu).trans_le hTp
  have hvp : v < p := (Finset.mem_range.mp hv).trans_le hTp
  simpa only [Nat.mod_eq_of_lt hup, Nat.mod_eq_of_lt hvp] using huv

theorem L2 : ∀ (k T D b p : ℕ), p.Prime → T ≤ p → (¬ p ∣ D) → ((Finset.range (k + 1)).biUnion (fun i => (Finset.range T).filter (fun t => D * (b + t) ≡ i + 1 [MOD p]))).card ≤ k + 1 := by
  intro k T D b p hp hTp hD
  classical
  calc
    _ ≤ (Finset.range (k + 1)).sum
        (fun i => ((Finset.range T).filter (fun t => D * (b + t) ≡ i + 1 [MOD p])).card) := by
      apply Finset.card_biUnion_le
    _ ≤ (Finset.range (k + 1)).sum (fun _ => (1 : ℕ)) :=
      Finset.sum_le_sum (fun i _ => L1 T D b p i hp hTp hD)
    _ = k + 1 := by simp

theorem L3 : ∀ (k T D b : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ T ≤ p ∧ ¬ p ∣ D) → (S.biUnion (fun p => (Finset.range (k + 1)).biUnion (fun i => (Finset.range T).filter (fun t => D * (b + t) ≡ i + 1 [MOD p])))).card ≤ S.card * (k + 1) := by
  intro k T D b S hS
  let F (p : ℕ) : Finset ℕ :=
    (Finset.range (k + 1)).biUnion (fun i =>
      (Finset.range T).filter (fun t => D * (b + t) ≡ i + 1 [MOD p]))
  change (S.biUnion F).card ≤ S.card * (k + 1)
  calc
    (S.biUnion F).card ≤ S.sum (fun p => (F p).card) := by
      apply Finset.card_biUnion_le
    _ ≤ S.sum (fun _ => k + 1) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hprime, hT, hD⟩ := hS p hp
      exact L2 k T D b p hprime hT hD
    _ = S.card * (k + 1) := by simp [Nat.mul_comm]

theorem L4 : ∀ (T : ℕ) (bad : Finset ℕ), bad.card < T → ∃ t : ℕ, t ∈ Finset.range T ∧ t ∉ bad := by
  intro T bad hcard
  have hsub : ¬ Finset.range T ⊆ bad := by
    intro h
    have hle : T ≤ bad.card := by
      simpa only [Finset.card_range] using Finset.card_le_card h
    omega
  exact Finset.not_subset.mp hsub

theorem L5 : ∀ (k T D b : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ T ≤ p ∧ ¬ p ∣ D) → S.card * (k + 1) < T → ∃ t < T, ∀ p ∈ S, ∀ i ≤ k, ¬ (D * (b + t) ≡ i + 1 [MOD p]) := by
  intro k T D b S hS hT
  let bad := S.biUnion (fun p =>
    (Finset.range (k + 1)).biUnion (fun i =>
      (Finset.range T).filter (fun t => D * (b + t) ≡ i + 1 [MOD p])))
  have hbad : bad.card ≤ S.card * (k + 1) := L3 k T D b S hS
  obtain ⟨t, ht, hout⟩ := L4 T bad (hbad.trans_lt hT)
  refine ⟨t, Finset.mem_range.mp ht, ?_⟩
  intro p hp i hi hc
  apply hout
  dsimp only [bad]
  exact Finset.mem_biUnion.mpr ⟨p, hp,
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨ht, hc⟩⟩⟩

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R3_H2_R1.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R3_H2_R1.H1
  exact L5
