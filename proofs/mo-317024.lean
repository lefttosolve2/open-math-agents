import OMAStatements.S_mo_317024

open OMA.S_mo_317024

namespace MO317024

lemma not_reflects {N : ℕ} {μ ν : Finset ℕ} (hμ : ∀ x ∈ μ, x ≤ N) (y : ℕ) (hy : y ∈ ν)
    (h1 : y ∉ μ) (h2 : N - y ∉ μ) : ¬ Reflects N μ ν := by
  rintro ⟨R, hR, rfl⟩
  rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image] at hy
  rcases hy with ⟨h, _⟩ | ⟨r, hr, rfl⟩
  · exact h1 h
  · apply h2
    rw [Nat.sub_sub_self (hμ r (hR hr))]
    exact hR hr

lemma motif_le {N : ℕ} {μ : Finset ℕ} (h : IsMotif N μ) : ∀ x ∈ μ, x ≤ N :=
  fun x hx => le_trans (h.1 x hx).2 (Nat.sub_le N 1)

lemma acc_of {N : ℕ} {μ ν : Finset ℕ} (hμ : IsMotif N μ) (hν : IsMotif N ν)
    (he : energy N μ = energy N ν) (y : ℕ) (hy : y ∈ ν) (hy1 : y ∉ μ) (hy2 : N - y ∉ μ)
    (z : ℕ) (hz : z ∈ μ) (hz1 : z ∉ ν) (hz2 : N - z ∉ ν) : Accidental N (energy N μ) :=
  ⟨μ, ν, hμ, hν, rfl, he.symm, not_reflects (motif_le hμ) y hy hy1 hy2,
    not_reflects (motif_le hν) z hz hz1 hz2⟩

set_option maxRecDepth 100000 in
lemma small_case (N : ℕ) (hN : N ≤ 6) :
    ∀ μ ∈ (Finset.Icc 1 5).powerset, ∀ ν ∈ (Finset.Icc 1 5).powerset,
      (∀ x ∈ μ, x ≤ N - 1) → (∀ x ∈ ν, x ≤ N - 1) →
      (∀ x ∈ μ, ∀ y ∈ μ, x < y → x + 2 ≤ y) → (∀ x ∈ ν, ∀ y ∈ ν, x < y → x + 2 ≤ y) →
      energy N μ = energy N ν →
      ∃ R ∈ μ.powerset, ν = (μ \ R) ∪ R.image (fun x => N - x) := by
  interval_cases N <;> decide

lemma part1 (N : ℕ) (hN : N ≤ 6) (e : ℕ) : ¬ Accidental N e := by
  rintro ⟨μ, ν, hμ, hν, he1, he2, hn1, _⟩
  apply hn1
  have hμs : μ ∈ (Finset.Icc 1 5).powerset := by
    rw [Finset.mem_powerset]
    intro x hx
    have := hμ.1 x hx
    rw [Finset.mem_Icc]
    omega
  have hνs : ν ∈ (Finset.Icc 1 5).powerset := by
    rw [Finset.mem_powerset]
    intro x hx
    have := hν.1 x hx
    rw [Finset.mem_Icc]
    omega
  obtain ⟨R, hR, h⟩ := small_case N hN μ hμs ν hνs (fun x hx => (hμ.1 x hx).2)
    (fun x hx => (hν.1 x hx).2) hμ.2 hν.2 (he1.trans he2.symm)
  exact ⟨R, Finset.mem_powerset.mp hR, h⟩

lemma small_exist (N : ℕ) (h1 : 7 ≤ N) (h2 : N ≤ 17) : ∃ e, Accidental N e := by
  interval_cases N
  · exact ⟨_, acc_of (μ := {4}) (ν := {1, 6}) (by unfold IsMotif; decide)
      (by unfold IsMotif; decide) (by decide) 1 (by decide) (by decide) (by decide)
      4 (by decide) (by decide) (by decide)⟩
  · exact ⟨_, acc_of (μ := {3, 5}) (ν := {1, 4, 7}) (by unfold IsMotif; decide)
      (by unfold IsMotif; decide) (by decide) 1 (by decide) (by decide) (by decide)
      3 (by decide) (by decide) (by decide)⟩
  · exact ⟨_, acc_of (μ := {1, 5}) (ν := {2, 7}) (by unfold IsMotif; decide)
      (by unfold IsMotif; decide) (by decide) 2 (by decide) (by decide) (by decide)
      1 (by decide) (by decide) (by decide)⟩
  · exact ⟨_, acc_of (μ := {5}) (ν := {2, 9}) (by unfold IsMotif; decide)
      (by unfold IsMotif; decide) (by decide) 2 (by decide) (by decide) (by decide)
      5 (by decide) (by decide) (by decide)⟩
  · exact ⟨_, acc_of (μ := {4}) (ν := {1, 9}) (by unfold IsMotif; decide)
      (by unfold IsMotif; decide) (by decide) 1 (by decide) (by decide) (by decide)
      4 (by decide) (by decide) (by decide)⟩
  · exact ⟨_, acc_of (μ := {6, 11}) (ν := {3, 10}) (by unfold IsMotif; decide)
      (by unfold IsMotif; decide) (by decide) 3 (by decide) (by decide) (by decide)
      6 (by decide) (by decide) (by decide)⟩
  · exact ⟨_, acc_of (μ := {7}) (ν := {3, 12}) (by unfold IsMotif; decide)
      (by unfold IsMotif; decide) (by decide) 3 (by decide) (by decide) (by decide)
      7 (by decide) (by decide) (by decide)⟩
  · exact ⟨_, acc_of (μ := {6}) (ν := {2, 12}) (by unfold IsMotif; decide)
      (by unfold IsMotif; decide) (by decide) 2 (by decide) (by decide) (by decide)
      6 (by decide) (by decide) (by decide)⟩
  · exact ⟨_, acc_of (μ := {5}) (ν := {3, 14}) (by unfold IsMotif; decide)
      (by unfold IsMotif; decide) (by decide) 3 (by decide) (by decide) (by decide)
      5 (by decide) (by decide) (by decide)⟩
  · exact ⟨_, acc_of (μ := {9}) (ν := {1, 12}) (by unfold IsMotif; decide)
      (by unfold IsMotif; decide) (by decide) 1 (by decide) (by decide) (by decide)
      9 (by decide) (by decide) (by decide)⟩
  · exact ⟨_, acc_of (μ := {12}) (ν := {2, 15}) (by unfold IsMotif; decide)
      (by unfold IsMotif; decide) (by decide) 2 (by decide) (by decide) (by decide)
      12 (by decide) (by decide) (by decide)⟩

/-- The energy of the motif `{3a - N - 5, a}` of the family. -/
def fam (N a : ℕ) : ℕ := energy N {3 * a - N - 5, a}

lemma fam_acc (N a : ℕ) (hlo : (N + 8) / 3 ≤ a) (hhi : a ≤ (N - 1) / 2) :
    Accidental N (fam N a) := by
  unfold fam
  set b := 3 * a - N - 5 with hb
  have hb1 : 1 ≤ b := by omega
  have hab : b + 6 ≤ a := by omega
  have h2a : 2 * a + 1 ≤ N := by omega
  have hNb : N + b + 5 = 3 * a := by omega
  refine acc_of (ν := {b + 1, a - 3}) ?_ ?_ ?_ (b + 1) (by simp) ?_ ?_ a (by simp) ?_ ?_
  · refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
  · refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
  · unfold energy
    rw [Finset.sum_pair (by omega), Finset.sum_pair (by omega)]
    have f1 : b ≤ N := by omega
    have f2 : a ≤ N := by omega
    have f3 : b + 1 ≤ N := by omega
    have f4 : 3 ≤ a := by omega
    have f5 : a - 3 ≤ N := by omega
    have hz : (N : ℤ) + b + 5 = 3 * a := by exact_mod_cast hNb
    zify [f1, f2, f3, f4, f5]
    linear_combination 2 * hz
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega

lemma e_lt (N x y : ℕ) (hxy : x < y) (hs : x + y < N) : x * (N - x) < y * (N - y) := by
  obtain ⟨c, rfl⟩ : ∃ c, N = x + y + c + 1 := ⟨N - x - y - 1, by omega⟩
  rw [show x + y + c + 1 - x = y + c + 1 by omega, show x + y + c + 1 - y = x + c + 1 by omega]
  nlinarith

lemma fam_lt (N a a' : ℕ) (hlo : (N + 8) / 3 ≤ a) (haa : a < a') (hhi : a' ≤ (N - 1) / 2) :
    fam N a < fam N a' := by
  unfold fam energy
  rw [Finset.sum_pair (by omega), Finset.sum_pair (by omega)]
  exact add_lt_add (e_lt N _ _ (by omega) (by omega)) (e_lt N _ _ haa (by omega))

lemma part2 (N : ℕ) (hN : 7 ≤ N) : ∃ S : Finset ℕ, 1 ≤ S.card ∧ N / 6 - 2 ≤ S.card ∧
    ∀ e ∈ S, Accidental N e := by
  by_cases hs : N ≤ 17
  · obtain ⟨e, he⟩ := small_exist N hN hs
    refine ⟨{e}, by simp, ?_, ?_⟩
    · rw [Finset.card_singleton]
      omega
    · intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx]
      exact he
  · push Not at hs
    have hinj : Set.InjOn (fam N) (Finset.Icc ((N + 8) / 3) ((N - 1) / 2) : Set ℕ) := by
      intro a ha a' ha' h
      simp only [Finset.coe_Icc, Set.mem_Icc] at ha ha'
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := fam_lt N a a' ha.1 hlt ha'.2
        omega
      · have := fam_lt N a' a ha'.1 hlt ha.2
        omega
    refine ⟨(Finset.Icc ((N + 8) / 3) ((N - 1) / 2)).image (fam N), ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
      omega
    · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
      omega
    · intro e he
      rw [Finset.mem_image] at he
      obtain ⟨a, ha, rfl⟩ := he
      rw [Finset.mem_Icc] at ha
      exact fam_acc N a ha.1 ha.2

end MO317024

theorem OMA.solution : type_of% @OMA.S_mo_317024.main :=
  ⟨MO317024.part1, MO317024.part2⟩
