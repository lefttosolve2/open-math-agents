import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.H2 := by
  classical
  intro B q hq
  let e := fun p : ℕ => (p + 1).factorization q
  let c := fun p : ℕ => (p + 1) / q ^ e p
  have split (p : ℕ) : c p * q ^ e p = p + 1 :=
    Nat.div_mul_cancel (Nat.ordProj_dvd _ _)
  have rep (v : ℕ) (hv : v ∈ B.image c) :
      ∃ t ∈ B, c t = v ∧ ∀ p ∈ B, c p = v → e p ≤ e t := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    let F := B.filter (fun t => c t = c p)
    have hpF : p ∈ F := Finset.mem_filter.mpr ⟨hp, rfl⟩
    obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image F e ⟨p, hpF⟩
    obtain ⟨htB, heq⟩ := Finset.mem_filter.mp ht
    exact ⟨t, htB, heq, fun x hx hc => hmax x (Finset.mem_filter.mpr ⟨hx, hc⟩)⟩
  let pick (v : ℕ) := if hv : v ∈ B.image c then (rep v hv).choose else 0
  have spec (v : ℕ) (hv : v ∈ B.image c) :
      pick v ∈ B ∧ c (pick v) = v ∧ ∀ p ∈ B, c p = v → e p ≤ e (pick v) := by
    simpa only [pick, dif_pos hv] using (rep v hv).choose_spec
  refine ⟨(B.image c).image pick, ?_, Finset.card_image_le, ?_⟩
  · intro t ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
    exact (spec v hv).1
  · intro p hp
    have hv := Finset.mem_image_of_mem c hp
    obtain ⟨_, hc, hmax⟩ := spec (c p) hv
    refine ⟨pick (c p), Finset.mem_image_of_mem pick hv, ?_⟩
    rw [← split p, ← split (pick (c p)), hc]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow q (hmax p hp rfl))
