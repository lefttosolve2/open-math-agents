import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R1_H1_R1

/-! For each exponent, successive cancellations force the prime three twice. -/

private lemma peel {S : Finset ℕ} {q a b : ℕ}
    (hp : ∀ p ∈ S, Nat.Prime p) (hq : Nat.Prime q) (hb : ¬ q ∣ b)
    (he : q * a * (∏ p ∈ S, (p + 1)) = b * (∏ p ∈ S, p)) :
    q ∈ S ∧ (∀ p ∈ S.erase q, Nat.Prime p) ∧
    a * (q + 1) * (∏ p ∈ S.erase q, (p + 1)) = b * (∏ p ∈ S.erase q, p) := by
  have hd : q ∣ b * (∏ p ∈ S, p) := by
    rw [← he, mul_assoc]
    exact dvd_mul_right _ _
  obtain ⟨p, hmem, hdiv⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp
    ((hq.dvd_mul.mp hd).resolve_left hb)
  have eq : q = p := ((Nat.dvd_prime (hp p hmem)).mp hdiv).resolve_left hq.ne_one
  subst p
  refine ⟨hmem, fun p h => hp p (Finset.mem_of_mem_erase h), ?_⟩
  rw [← Finset.prod_erase_mul S (fun p => p + 1) hmem,
      ← Finset.prod_erase_mul S (fun p => p) hmem] at he
  apply Nat.eq_of_mul_eq_mul_left hq.pos
  simpa only [mul_assoc, mul_comm, mul_left_comm] using he

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R1_H1_R1.H2 := by
  intro m S hlo hhi hs he
  have h0 : ∀ p ∈ S, Nat.Prime p := fun p h => (hs p h).1
  interval_cases m
  · obtain ⟨m1, h1, e1⟩ := peel (q := 3) (a := 43) (b := 256) h0
      (by norm_num) (by decide) he
    obtain ⟨m2, h2, e2⟩ := peel (q := 43) (a := 4) (b := 256) h1
      (by norm_num) (by decide) e1
    obtain ⟨m3, h3, e3⟩ := peel (q := 11) (a := 16) (b := 256) h2
      (by norm_num) (by decide) e2
    obtain ⟨m4, h4, e4⟩ := peel (q := 3) (a := 64) (b := 256) h3
      (by norm_num) (by decide) e3
    simp at m4
  · obtain ⟨m1, h1, e1⟩ := peel (q := 257) (a := 1) (b := 512) h0
      (by norm_num) (by decide) he
    obtain ⟨m2, h2, e2⟩ := peel (q := 3) (a := 86) (b := 512) h1
      (by norm_num) (by decide) e1
    obtain ⟨m3, h3, e3⟩ := peel (q := 43) (a := 8) (b := 512) h2
      (by norm_num) (by decide) e2
    obtain ⟨m4, h4, e4⟩ := peel (q := 11) (a := 32) (b := 512) h3
      (by norm_num) (by decide) e3
    obtain ⟨m5, h5, e5⟩ := peel (q := 3) (a := 128) (b := 512) h4
      (by norm_num) (by decide) e4
    simp at m5
  · obtain ⟨m1, h1, e1⟩ := peel (q := 3) (a := 171) (b := 1024) h0
      (by norm_num) (by decide) he
    obtain ⟨m2, h2, e2⟩ := peel (q := 3) (a := 228) (b := 1024) h1
      (by norm_num) (by decide) e1
    simp at m2
