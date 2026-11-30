import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R1.H2 := by
  intro k p hk hp B hB w
  have : NeZero p := ⟨hp.ne_zero⟩
  classical
  let A : ZMod p → Finset ℕ := fun t => (Finset.Icc 1 p).filter (fun n => ((n : ZMod p) - t) ∈ B)
  -- each translate is AP-free
  have hfree : ∀ t, ((A t : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
    intro t S hS hAP
    exfalso
    obtain ⟨a, d, hcard, hSeq⟩ := hAP
    let f : ℕ → ZMod p := fun x => (x : ZMod p) - t
    have hinj : Set.InjOn f S := by
      intro x hx y hy hxy
      have hx' := hS hx
      have hy' := hS hy
      simp only [A, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hx' hy'
      have h1 : ((x : ℕ) : ZMod p) = (y : ZMod p) := by
        simpa [f] using hxy
      rw [ZMod.natCast_eq_natCast_iff'] at h1
      have hx2 : x % p = if x = p then 0 else x := by
        split_ifs with h
        · subst h; simp
        · exact Nat.mod_eq_of_lt (lt_of_le_of_ne hx'.1.2 h)
      have hy2 : y % p = if y = p then 0 else y := by
        split_ifs with h
        · subst h; simp
        · exact Nat.mod_eq_of_lt (lt_of_le_of_ne hy'.1.2 h)
      rw [hx2, hy2] at h1
      split_ifs at h1 with h3 h4 h4 <;> omega
    have hsub : f '' S ⊆ (B : Set (ZMod p)) := by
      rintro _ ⟨x, hx, rfl⟩
      have hx' := hS hx
      simp only [A, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hx'
      exact hx'.2
    have hAP' : (f '' S).IsAPOfLength k := by
      refine ⟨(a : ZMod p) - t, (d : ZMod p), ?_, ?_⟩
      · rw [← hcard]
        exact hinj.encard_image
      · rw [hSeq]
        ext z
        simp only [Set.mem_image, Set.mem_ofPred_eq, f]
        constructor
        · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
          exact ⟨n, hn, by push_cast; simp [nsmul_eq_mul]; ring⟩
        · rintro ⟨n, hn, rfl⟩
          exact ⟨_, ⟨n, hn, rfl⟩, by push_cast; simp [nsmul_eq_mul]; ring⟩
    have := hB _ hsub hAP'
    have hk' : (3 : ℕ∞) ≤ k := by exact_mod_cast hk
    have : (3 : ℕ∞) ≤ 1 := hk'.trans this
    exact absurd this (by decide)
  -- averaging
  have hcount : ∀ n : ℕ, (Finset.univ.filter (fun t : ZMod p => ((n : ZMod p) - t) ∈ B)).card = B.card := by
    intro n
    have : Finset.univ.filter (fun t : ZMod p => ((n : ZMod p) - t) ∈ B) = B.image (fun b => (n : ZMod p) - b) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h; exact ⟨_, h, by ring⟩
      · rintro ⟨b, hb, rfl⟩; simpa using hb
    rw [this, Finset.card_image_of_injective _ (sub_right_injective)]
  have htotal : ∑ t : ZMod p, ∑ n ∈ A t, w n = (B.card : ℝ) * ∑ n ∈ Finset.Icc 1 p, w n := by
    simp only [A, Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, hcount, nsmul_eq_mul]
  have hle : ∑ t : ZMod p, ((B.card : ℝ) * ∑ n ∈ Finset.Icc 1 p, w n)
      ≤ ∑ t : ZMod p, ((p : ℝ) * ∑ n ∈ A t, w n) := by
    rw [Finset.sum_const, ← Finset.mul_sum, htotal, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  obtain ⟨t, -, ht⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hle
  exact ⟨A t, hfree t, ht⟩
