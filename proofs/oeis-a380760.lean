import OMAStatements.S_oeis_a380760

namespace A380760Disproof

open OMA.S_oeis_a380760

def sumSq (M : Multiset ℕ) : ℕ :=
  (M.map (fun f => f ^ 2)).sum

def step (M : Multiset ℕ) : Multiset ℕ :=
  (M.prod - 1) ::ₘ M

lemma step_prod (M : Multiset ℕ) :
    (step M).prod = (M.prod - 1) * M.prod := by
  simp [step]

lemma step_sumSq (M : Multiset ℕ) :
    sumSq (step M) = (M.prod - 1) ^ 2 + sumSq M := by
  simp [step, sumSq]

lemma step_inv (M : Multiset ℕ) (hP : 4 ≤ M.prod) (hcard : 2 ≤ M.card)
    (hge : ∀ x ∈ M, 2 ≤ x) (hdvd : 3 ∣ M.prod) (hndvd : ¬ 9 ∣ M.prod)
    (hle : sumSq M + 1 ≤ M.prod) :
    4 ≤ (step M).prod ∧
    2 ≤ (step M).card ∧
    (∀ x ∈ step M, 2 ≤ x) ∧
    3 ∣ (step M).prod ∧
    ¬ 9 ∣ (step M).prod ∧
    sumSq (step M) ≤ (step M).prod ∧
    (step M).prod - sumSq (step M) = (M.prod - sumSq M) - 1 := by
  have hprod : (step M).prod = (M.prod - 1) * M.prod := step_prod M
  have hsum : sumSq (step M) = (M.prod - 1) ^ 2 + sumSq M := step_sumSq M
  have hP1 : 3 ≤ M.prod - 1 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hprod]; nlinarith
  · simp [step]; omega
  · intro x hx
    simp only [step, Multiset.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact hge x hx
  · rw [hprod]; exact dvd_mul_of_dvd_right hdvd _
  · rw [hprod]
    intro h9
    rcases hdvd with ⟨q, hq⟩
    have hq3 : ¬ 3 ∣ q := by
      intro ⟨r, hr⟩
      apply hndvd
      exact ⟨r, by omega⟩
    have hmul : 9 ∣ (3 * q - 1) * (3 * q) := by simpa [hq] using h9
    have h3 : 3 ∣ (3 * q - 1) * q := by
      rcases hmul with ⟨t, ht⟩
      exact ⟨t, by linarith⟩
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h3a | h3b
    · rcases h3a with ⟨t, ht⟩; omega
    · exact hq3 h3b
  · rw [hprod, hsum]
    have h1 : (M.prod - 1) * M.prod = (M.prod - 1) ^ 2 + (M.prod - 1) := by
      have : M.prod = (M.prod - 1) + 1 := by omega
      conv_lhs => rhs; rw [this]
      ring
    omega
  · rw [hprod, hsum]
    have h1 : (M.prod - 1) * M.prod = (M.prod - 1) ^ 2 + (M.prod - 1) := by
      have : M.prod = (M.prod - 1) + 1 := by omega
      conv_lhs => rhs; rw [this]
      ring
    omega

lemma iter_props :
    ∀ k : ℕ, ∀ M N : Multiset ℕ,
      4 ≤ M.prod →
      M.prod = N.prod →
      sumSq M = sumSq N →
      2 ≤ M.card →
      2 ≤ N.card →
      (∀ x ∈ M, 2 ≤ x) →
      (∀ x ∈ N, 2 ≤ x) →
      3 ∣ M.prod →
      ¬ 9 ∣ M.prod →
      sumSq M + k ≤ M.prod →
      3 ∈ M →
      3 ∉ N →
      4 ≤ (step^[k] M).prod ∧
      (step^[k] M).prod = (step^[k] N).prod ∧
      sumSq (step^[k] M) = sumSq (step^[k] N) ∧
      2 ≤ (step^[k] M).card ∧
      2 ≤ (step^[k] N).card ∧
      (∀ x ∈ step^[k] M, 2 ≤ x) ∧
      (∀ x ∈ step^[k] N, 2 ≤ x) ∧
      3 ∣ (step^[k] M).prod ∧
      ¬ 9 ∣ (step^[k] M).prod ∧
      sumSq (step^[k] M) ≤ (step^[k] M).prod ∧
      (step^[k] M).prod - sumSq (step^[k] M) = M.prod - sumSq M - k ∧
      3 ∈ step^[k] M ∧
      3 ∉ step^[k] N := by
  intro k
  induction k with
  | zero =>
    intro M N hP hPN hS hcM hcN hgM hgN hd3 hnd9 hle h3M h3N
    simp only [Function.iterate_zero, id_eq]
    refine ⟨hP, hPN, hS, hcM, hcN, hgM, hgN, hd3, hnd9, by omega, by omega, h3M, h3N⟩
  | succ k ih =>
    intro M N hP hPN hS hcM hcN hgM hgN hd3 hnd9 hle h3M h3N
    simp only [Function.iterate_succ_apply]
    have hM := step_inv M hP hcM hgM hd3 hnd9 (by omega)
    have hN := step_inv N (by omega) hcN hgN (by rwa [← hPN]) (by rwa [← hPN]) (by omega)
    have hPN' : (step M).prod = (step N).prod := by
      rw [step_prod, step_prod, hPN]
    have hS' : sumSq (step M) = sumSq (step N) := by
      rw [step_sumSq, step_sumSq, hPN, hS]
    have h3M' : 3 ∈ step M := by
      simp [step, h3M]
    have h3N' : 3 ∉ step N := by
      simp only [step, Multiset.mem_cons, not_or]
      exact ⟨by omega, h3N⟩
    have hres := ih (step M) (step N) hM.1 hPN' hS' hM.2.1 hN.2.1 hM.2.2.1 hN.2.2.1
      hM.2.2.2.1 hM.2.2.2.2.1 (by omega) h3M' h3N'
    rcases hres with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩
    exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, by omega, r12, r13⟩

lemma not_b_pow_b_pow (x : ℕ) (hd3 : 3 ∣ x) (hnd9 : ¬ 9 ∣ x) :
    ¬ ∃ b e : ℕ, 2 ≤ b ∧ 1 ≤ e ∧ x = b ^ (b ^ e) := by
  rintro ⟨b, e, hb, he, rfl⟩
  have hbe : 2 ≤ b ^ e := by
    calc 2 ≤ b := hb
    _ = b ^ 1 := (pow_one b).symm
    _ ≤ b ^ e := Nat.pow_le_pow_right (by omega) he
  have h3b : 3 ∣ b := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd3
  have h9 : 9 ∣ b ^ 2 := by
    rcases h3b with ⟨q, rfl⟩
    exact ⟨q ^ 2, by ring⟩
  exact hnd9 (dvd_trans h9 (Nat.pow_dvd_pow b hbe))

lemma mk_counterexample (k : ℕ) (M0 N0 : Multiset ℕ)
    (hP : 4 ≤ M0.prod) (hPN0 : M0.prod = N0.prod) (hS0 : sumSq M0 = sumSq N0)
    (hcM0 : 2 ≤ M0.card) (hcN0 : 2 ≤ N0.card)
    (hgM0 : ∀ x ∈ M0, 2 ≤ x) (hgN0 : ∀ x ∈ N0, 2 ≤ x)
    (hd30 : 3 ∣ M0.prod) (hnd90 : ¬ 9 ∣ M0.prod)
    (hk : sumSq M0 + k = M0.prod) (h3M0 : 3 ∈ M0) (h3N0 : 3 ∉ N0) :
    ∃ x : ℕ, (∃ f g : Multiset ℕ, f ≠ g ∧ Matching x f ∧ Matching x g) ∧
      ¬ ∃ b c e f : ℕ, 2 ≤ b ∧ 2 ≤ c ∧ b ≠ c ∧ 1 ≤ e ∧ 1 ≤ f ∧
        x = b ^ (b ^ e) ∧ x = c ^ (c ^ f) := by
  have hres := iter_props k M0 N0 hP hPN0 hS0 hcM0 hcN0 hgM0 hgN0 hd30 hnd90 (by omega) h3M0 h3N0
  rcases hres with ⟨_, hPN, hS, hcM, hcN, hgM, hgN, hd3, hnd9, hle, hdiff, h3M, h3N⟩
  refine ⟨(step^[k] M0).prod, ?_, ?_⟩
  · refine ⟨step^[k] M0, step^[k] N0, fun h => h3N (h ▸ h3M), ?_, ?_⟩
    · refine ⟨hcM, hgM, rfl, 2, le_rfl, ?_⟩
      change sumSq (step^[k] M0) = (step^[k] M0).prod
      omega
    · refine ⟨hcN, hgN, hPN.symm, 2, le_rfl, ?_⟩
      change sumSq (step^[k] N0) = (step^[k] M0).prod
      omega
  · rintro ⟨b, _, e, _, hb, _, _, he, _, hxb, _⟩
    exact not_b_pow_b_pow (step^[k] M0).prod hd3 hnd9 ⟨b, e, hb, he, hxb⟩

end A380760Disproof

open OMA.S_oeis_a380760 A380760Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a380760.main) := by
  intro hmain
  let M0 : Multiset ℕ := {3, 16, 20}
  let N0 : Multiset ℕ := {5, 8, 24}
  have hM0_prod : M0.prod = 960 := by decide
  have hN0_prod : N0.prod = 960 := by decide
  have hM0_sum : sumSq M0 = 665 := by decide
  have hN0_sum : sumSq N0 = 665 := by decide
  have hM0_card : 2 ≤ M0.card := by decide
  have hN0_card : 2 ≤ N0.card := by decide
  have hM0_ge : ∀ x ∈ M0, 2 ≤ x := by decide
  have hN0_ge : ∀ x ∈ N0, 2 ≤ x := by decide
  have h3M0 : 3 ∈ M0 := by decide
  have h3N0 : 3 ∉ N0 := by decide
  obtain ⟨x, hmatch, hnot⟩ := mk_counterexample 295 M0 N0
    (by omega) (by omega) (by omega) hM0_card hN0_card hM0_ge hN0_ge
    (by omega) (by omega) (by omega) h3M0 h3N0
  exact hnot ((hmain x).mp hmatch)
