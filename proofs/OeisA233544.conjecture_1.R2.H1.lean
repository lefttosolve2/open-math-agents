import OMAReductions.R_OeisA233544_conjecture_1_R2

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private def sigmaSqB (k : ℕ) : ℕ :=
  ((List.range (k ^ 2 + 1)).filter (fun d => decide (0 < d ∧ k ^ 2 % d = 0))).sum

private lemma sigmaSqB_eq (k : ℕ) (hk : 1 ≤ k) : sigmaSqB k = σ 1 (k ^ 2) := by
  unfold sigmaSqB
  rw [ArithmeticFunction.sigma_apply]
  have hnodup : ((List.range (k ^ 2 + 1)).filter (fun d => decide (0 < d ∧ k ^ 2 % d = 0))).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hsum : ((List.range (k ^ 2 + 1)).filter (fun d => decide (0 < d ∧ k ^ 2 % d = 0))).sum =
      ∑ d ∈ ((List.range (k ^ 2 + 1)).filter (fun d => decide (0 < d ∧ k ^ 2 % d = 0))).toFinset, d := by
    simpa using (List.sum_toFinset id hnodup).symm
  rw [hsum]
  simp only [pow_one]
  congr 1
  ext d
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.mem_divisors]
  have hk2 : 0 < k ^ 2 := by positivity
  constructor
  · rintro ⟨_, _, hmod⟩
    exact ⟨Nat.dvd_of_mod_eq_zero hmod, by omega⟩
  · rintro ⟨hdvd, _⟩
    exact ⟨by have := Nat.le_of_dvd hk2 hdvd; omega, Nat.pos_of_dvd_of_pos hdvd hk2,
      Nat.mod_eq_zero_of_dvd hdvd⟩

private def sigTable : List ℕ := [0, 1, 7, 13, 31, 31, 91, 57, 127, 121, 217, 133, 403]

private lemma sigTable_ok :
    (List.range 12).all (fun i => decide (sigmaSqB (i + 1) = sigTable.getD (i + 1) 0)) = true := by
  decide +kernel

private lemma sigTable_eq (k : ℕ) (hk1 : 1 ≤ k) (hk12 : k ≤ 12) :
    sigTable.getD k 0 = σ 1 (k ^ 2) := by
  have h := List.all_eq_true.mp sigTable_ok (k - 1) (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq, show k - 1 + 1 = k by omega] at h
  rw [← h, sigmaSqB_eq k hk1]

private def totientB (n : ℕ) : ℕ :=
  ((List.range n).filter (fun k => decide (Nat.Coprime n k))).length

private lemma totientB_eq (n : ℕ) : totientB n = Nat.totient n := by
  unfold totientB Nat.totient
  have hnodup : ((List.range n).filter (fun k => decide (Nat.Coprime n k))).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext k
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Finset.mem_filter, Finset.mem_range]

private def phiTable : List ℕ := [
  0, 1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4, 12, 6, 8, 8, 16, 6, 18, 8, 12, 10, 22, 8,
  20, 12, 18, 12, 28, 8, 30, 16, 20, 16, 24, 12, 36, 18, 24, 16, 40, 12, 42, 20, 24, 22, 46, 16, 42,
  20, 32, 24, 52, 18, 40, 24, 36, 28, 58, 16, 60, 30, 36, 32, 48, 20, 66, 32, 44, 24, 70, 24, 72, 36,
  40, 36, 60, 24, 78, 32, 54, 40, 82, 24, 64, 42, 56, 40, 88, 24, 72, 44, 60, 46, 72, 32, 96, 42, 60,
  40, 100, 32, 102, 48, 48, 52, 106, 36, 108, 40, 72, 48, 112, 36, 88, 56, 72, 58, 96, 32, 110, 60, 80, 60,
  100, 36, 126, 64, 84, 48, 130, 40, 108, 66, 72, 64, 136, 44, 138, 48, 92, 70, 120, 48, 112, 72, 84, 72, 148,
  40, 150, 72, 96, 60, 120, 48, 156, 78, 104, 64, 132, 54, 162, 80, 80, 82, 166, 48, 156, 64, 108, 84, 172, 56,
  120, 80, 116, 88, 178, 48, 180, 72, 120, 88, 144, 60, 160, 92, 108, 72, 190, 64, 192, 96, 96, 84, 196, 60, 198,
  80, 132, 100, 168, 64, 160, 102, 132, 96, 180, 48, 210, 104, 140, 106, 168, 72, 180, 108, 144, 80, 192, 72, 222, 96,
  120, 112, 226, 72, 228, 88, 120, 112, 232, 72, 184, 116, 156, 96, 238, 64, 240, 110, 162, 120, 168, 80, 216, 120, 164,
  100, 250, 72, 220, 126, 128, 128
]

private def checkPhi : ℕ → List ℕ → Bool
  | _, [] => true
  | m, v :: rest => decide (totientB m = v) && checkPhi (m + 1) rest

private lemma checkPhi_sound : ∀ (i : ℕ) (L : List ℕ),
    checkPhi i L = true →
    ∀ m : ℕ, i ≤ m → m < i + L.length → L.getD (m - i) 0 = Nat.totient m := by
  intro i L
  induction L generalizing i with
  | nil => intro _ m h1 h2; simp at h2; omega
  | cons v tl ih =>
    intro h m h1 h2
    simp only [checkPhi, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hmi : m = i
    · subst hmi; simp only [Nat.sub_self, List.getD_cons_zero]; rw [← h.1, totientB_eq]
    · have hsub : m - i = (m - (i + 1)) + 1 := by omega
      rw [hsub, List.getD_cons_succ]
      simp only [List.length_cons] at h2
      exact ih (i + 1) h.2 m (by omega) (by omega)

private lemma phiTable_ok : checkPhi 0 phiTable = true := by decide +kernel
private lemma phiTable_len : phiTable.length = 257 := by decide +kernel

private lemma phiTable_eq (m : ℕ) (hm : m ≤ 256) : phiTable.getD m 0 = Nat.totient m := by
  have h := checkPhi_sound 0 phiTable phiTable_ok m (Nat.zero_le m)
  rw [phiTable_len, Nat.sub_zero] at h
  exact h (by omega)

private def witnesses : List ℕ := [
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 2, 1, 1, 1, 2, 2,
  1, 1, 1, 1, 3, 1, 1, 4, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 2,
  2, 4, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 3, 3, 2, 1, 4, 1, 1, 1,
  1, 1, 2, 1, 2, 2, 1, 1, 2, 2, 1, 2, 1, 1, 3, 1, 3, 1, 1, 1, 2, 1, 1, 1, 1,
  1, 2, 1, 2, 3, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 1, 2, 4, 1, 3, 1, 1,
  1, 1, 2, 2, 3, 1, 1, 1, 1, 1, 5, 1, 2, 1, 3, 4, 1, 5, 6, 1, 1, 3, 1, 1, 1,
  1, 1, 1, 1, 2, 2, 1, 1, 3, 2, 3, 3, 1, 2, 2, 1, 1, 4, 1, 2, 1, 2, 1, 5, 3,
  2, 5, 1, 1, 3, 1, 1, 4, 1, 2, 1, 3, 2, 1, 1, 1, 3, 1, 1, 1, 2, 1, 1, 1, 8,
  2, 1, 3, 2, 2, 1, 2, 1, 1, 2, 1, 4, 3, 1, 6, 1, 1, 1, 2, 4, 1, 1, 1, 1, 2,
  1, 1, 1, 1, 1, 2, 1, 1, 1, 3, 2, 1, 1, 1, 2, 1, 4, 1, 6, 5, 3, 2, 4, 4, 1,
  1, 1, 2, 1, 2
]

private def checkFrom : ℕ → List ℕ → List ℕ → List ℕ → Bool
  | _, [], _, _ => true
  | n, k :: rest, S, P =>
    decide (1 ≤ k ∧ k ≤ 12 ∧ 2 * k ^ 2 ≤ n ∧ n - k ^ 2 ≤ 256 ∧
      (S.getD k 0 + P.getD (n - k ^ 2) 0).Prime) && checkFrom (n + 1) rest S P

private lemma checkFrom_sound : ∀ (i : ℕ) (L S P : List ℕ),
    (∀ k, 1 ≤ k → k ≤ 12 → S.getD k 0 = σ 1 (k ^ 2)) →
    (∀ m ≤ 256, P.getD m 0 = Nat.totient m) →
    checkFrom i L S P = true →
    ∀ n : ℕ, i ≤ n → n < i + L.length → 0 < OeisA233544.a n := by
  intro i L S P hS hP
  induction L generalizing i with
  | nil => intro _ n h1 h2; simp at h2; omega
  | cons k tl ih =>
    intro h n h1 h2
    simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hk1, hk12, h2k, hsub, hpr⟩, hrest⟩
    by_cases hni : n = i
    · subst hni
      rw [hS k hk1 hk12, hP (n - k ^ 2) hsub] at hpr
      unfold OeisA233544.a
      apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, by nlinarith⟩, h2k⟩, ?_⟩
      simp [hpr]
    · simp only [List.length_cons] at h2
      exact ih (i + 1) hrest n (by omega) (by omega)

private lemma witnesses_ok : checkFrom 2 witnesses sigTable phiTable = true := by decide +kernel
private lemma witnesses_len : witnesses.length = 255 := by decide +kernel

theorem OMA.solution : OMA.R_OeisA233544_conjecture_1_R2.H1 := by
  intro n hgt hle
  have h := checkFrom_sound 2 witnesses sigTable phiTable sigTable_eq phiTable_eq witnesses_ok n (by omega)
  rw [witnesses_len] at h
  exact h (by omega)
