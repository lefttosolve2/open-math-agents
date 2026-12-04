import OMAStatements.S_mo_410630

-- Problem: Clifford Algebra - axiomatic definition by Hestenes
-- Upstream: formal-conjectures statements/mo-410630.lean:0 (declaration OMA.S_mo_410630.main)
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Disproof: all three disjuncts are false.
-- System 1 (g1): g1 0 = 2×, g1 1 = -id, satisfies A6 but not Unique.
-- System 2 (g2): g2 0 = 0, g2 1 = id, satisfies A6 and Unique,
--   but 1 ∉ Grade 0 and Q3 fails (1 ∈ Grade 1 is a nonzero "scalar").

open OMA.S_mo_410630

private def g2 : ℕ → ℤ →+ ℤ
  | 0 => 0
  | 1 => AddMonoidHom.id ℤ
  | _ => 0

private def g1 : ℕ → ℤ →+ ℤ
  | 0 => (2 : ℤ) • AddMonoidHom.id ℤ
  | 1 => -(AddMonoidHom.id ℤ)
  | _ => 0

@[simp] private lemma g2_zero_apply (A : ℤ) : g2 0 A = 0 := rfl
@[simp] private lemma g2_one_apply (A : ℤ) : g2 1 A = A := rfl
@[simp] private lemma g2_ge2_apply {r : ℕ} (hr : 2 ≤ r) (A : ℤ) : g2 r A = 0 := by
  conv_lhs => rw [show r = (r - 2) + 2 from by omega]
  rfl

@[simp] private lemma g1_zero_apply (A : ℤ) : g1 0 A = 2 * A := by simp [g1]
@[simp] private lemma g1_one_apply (A : ℤ) : g1 1 A = -A := by simp [g1]
@[simp] private lemma g1_ge2_apply {r : ℕ} (hr : 2 ≤ r) (A : ℤ) : g1 r A = 0 := by
  conv_lhs => rw [show r = (r - 2) + 2 from by omega]
  rfl

private lemma g2_sum_range (A : ℤ) {N : ℕ} (hN : 2 ≤ N) :
    ∑ r ∈ Finset.range N, g2 r A = A := by
  have hsplit := Finset.sum_range_add_sum_Ico (fun r => g2 r A) hN
  have h2 : ∑ r ∈ Finset.range 2, g2 r A = A := by simp [Finset.sum_range_succ]
  have hIco : ∑ r ∈ Finset.Ico 2 N, g2 r A = 0 :=
    Finset.sum_eq_zero fun r hr => g2_ge2_apply (by simp [Finset.mem_Ico] at hr; omega) A
  linarith

private lemma g1_sum_range (A : ℤ) {N : ℕ} (hN : 2 ≤ N) :
    ∑ r ∈ Finset.range N, g1 r A = A := by
  have hsplit := Finset.sum_range_add_sum_Ico (fun r => g1 r A) hN
  have h2 : ∑ r ∈ Finset.range 2, g1 r A = A := by simp [Finset.sum_range_succ]; ring
  have hIco : ∑ r ∈ Finset.Ico 2 N, g1 r A = 0 :=
    Finset.sum_eq_zero fun r hr => g1_ge2_apply (by simp [Finset.mem_Ico] at hr; omega) A
  linarith

private lemma a6_g2 : A6 ℤ g2 := by
  refine ⟨fun A => ⟨2, fun r hr => g2_ge2_apply hr A⟩, fun A N hN => ?_, fun lam hlam A r => ?_⟩
  · suffices h : ∑ r ∈ Finset.range N, g2 r A = A from h.symm
    by_cases hlt : N < 2
    · have hA : A = 0 := by
        have := hN 1 (by omega); simp only [g2_one_apply] at this; exact this
      subst hA; simp
    · exact g2_sum_range A (by omega)
  · have hlam0 : lam = 0 := by
      have := hlam; simp only [g2_zero_apply] at this; linarith
    subst hlam0; simp

private lemma a6_g1 : A6 ℤ g1 := by
  refine ⟨fun A => ⟨2, fun r hr => g1_ge2_apply hr A⟩, fun A N hN => ?_, fun lam hlam A r => ?_⟩
  · suffices h : ∑ r ∈ Finset.range N, g1 r A = A from h.symm
    by_cases hlt : N < 2
    · have hA : A = 0 := by
        have := hN 1 (by omega); simp only [g1_one_apply] at this; linarith
      subst hA; simp
    · exact g1_sum_range A (by omega)
  · have : lam = 0 := by simp only [g1_zero_apply] at hlam; linarith
    subst this; simp

private lemma sum_g2_B_eq {N : ℕ} (B : ℕ → ℤ) (hB : ∀ r, B r ∈ Grade ℤ g2 r)
    (hge : 2 ≤ N) : ∑ r ∈ Finset.range N, B r = B 1 := by
  have h0 : B 0 = 0 := by
    obtain ⟨x, hx⟩ := hB 0; simp only [g2_zero_apply] at hx; linarith
  have hge2 : ∀ s, 2 ≤ s → B s = 0 := fun s hs => by
    obtain ⟨x, hx⟩ := hB s
    linarith [g2_ge2_apply hs x, hx.symm]
  have hsplit := Finset.sum_range_add_sum_Ico (fun r => B r) hge
  have h2 : ∑ r ∈ Finset.range 2, B r = B 1 := by simp [Finset.sum_range_succ, h0]
  have hIco : ∑ r ∈ Finset.Ico 2 N, B r = 0 :=
    Finset.sum_eq_zero fun s hs => hge2 s (by simp [Finset.mem_Ico] at hs; omega)
  linarith

private lemma unique_g2 : Unique ℤ g2 := by
  intro A N B hB hAB r hr
  have h0 : B 0 = 0 := by
    obtain ⟨x, hx⟩ := hB 0; simp only [g2_zero_apply] at hx; linarith
  have hge2 : ∀ s, 2 ≤ s → B s = 0 := fun s hs => by
    obtain ⟨x, hx⟩ := hB s; linarith [g2_ge2_apply hs x, hx.symm]
  match r with
  | 0 => simp [h0]
  | 1 =>
    simp only [g2_one_apply]
    linarith [hAB.symm, sum_g2_B_eq B hB (by omega : 2 ≤ N)]
  | (n + 2) =>
    rw [hge2 (n + 2) (by omega), g2_ge2_apply (by omega)]

private lemma not_unique_g1 : ¬ Unique ℤ g1 := by
  intro h
  let B : ℕ → ℤ := fun r => if r = 1 then 1 else 0
  have hB : ∀ r, B r ∈ Grade ℤ g1 r := fun r => by
    simp only [B, Grade, Set.mem_range]
    match r with
    | 0 => exact ⟨0, by simp⟩
    | 1 => exact ⟨-1, by simp⟩
    | (n + 2) => exact ⟨0, by simp [g1_ge2_apply (show 2 ≤ n + 2 by omega)]⟩
  have hAB : (1 : ℤ) = ∑ r ∈ Finset.range 2, B r := by simp [B]
  have key := h 1 2 B hB hAB 0 (by omega)
  simp [B] at key

private lemma one_not_in_grade_g2_zero : (1 : ℤ) ∉ Grade ℤ g2 0 := by
  simp [Grade, g2]

private lemma not_q3_g2 : ¬ Q3 ℤ g2 := by
  intro h
  exact one_ne_zero (h 1 one_ne_zero (1 : ℤ) ⟨1, rfl⟩ (fun A s => ⟨by simp, by ring⟩))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410630.main) := by
  intro h
  rcases h with h1 | h2 | h3
  · exact not_unique_g1 (h1 ℤ g1 a6_g1)
  · exact one_not_in_grade_g2_zero (h2 ℤ g2 a6_g2 unique_g2)
  · exact not_q3_g2 (h3 ℤ g2 a6_g2 unique_g2)
