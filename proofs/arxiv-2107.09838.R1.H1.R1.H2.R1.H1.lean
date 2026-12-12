import OMAReductions.R_arxiv_2107_09838_R1_H1_R1_H2_R1

namespace OMA.Step_arxiv_2107_09838_R1_H1_R1_H2_R1_H1

open OMA.S_arxiv_2107_09838 Finset

abbrev X := Fin 3 → Bool

def code (b : X) : ℕ := (if b 0 then 1 else 0) + (if b 1 then 2 else 0) + (if b 2 then 4 else 0)

def ofMask (m : ℕ) : Finset X := univ.filter fun b => m.testBit (code b)

def L : List (Finset X) :=
  [0, 1, 3, 5, 7, 15, 17, 19, 21, 23, 31, 51, 55, 63, 85, 87, 95, 119, 127, 255].map ofMask

theorem lower_mem : ∀ t : Finset X, (∀ a ∈ t, ∀ b : X, (∀ i, b i ≤ a i) → b ∈ t) → t ∈ L := by
  decide +kernel

noncomputable def Q {n : ℕ} (s : Fin n → Finset X) : ℚ :=
  ∑ σ : Equiv.Perm (Fin n), (-1 : ℚ) ^ ((cycles σ).card - 1) *
    ∏ c ∈ cycles σ, ((univ.filter fun b => ∀ i ∈ c, b ∈ s i).card : ℚ) / 8

theorem real_eq {n : ℕ} (s : Fin n → Finset X) :
    (∑ σ : Equiv.Perm (Fin n), (-1 : ℝ) ^ ((cycles σ).card - 1) *
      ∏ c ∈ cycles σ, (∑ b : X, ∏ i ∈ c, (↑(s i) : Set X).indicator (fun _ => (1 : ℝ)) b) / (2 : ℝ) ^ 3)
    = ((Q s : ℚ) : ℝ) := by
  classical
  unfold Q
  push_cast
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun c _ => ?_
  norm_num only
  congr 1
  simp only [Set.indicator_apply, Finset.prod_boole]
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Finset.mem_coe]


set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 0 in
theorem key3 : ∀ s1 ∈ L, ∀ s2 ∈ L, ¬ s1 ⊆ s2 → ¬ s2 ⊆ s1 → ∀ s3 ∈ L,
    ¬ s1 ⊆ s3 → ¬ s3 ⊆ s1 → ¬ s2 ⊆ s3 → ¬ s3 ⊆ s2 → 0 ≤ Q ![s1, s2, s3] := by
  decide +kernel

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 0 in
theorem key4 : ∀ s1 ∈ L, ∀ s2 ∈ L, ¬ s1 ⊆ s2 → ¬ s2 ⊆ s1 → ∀ s3 ∈ L,
    ¬ s1 ⊆ s3 → ¬ s3 ⊆ s1 → ¬ s2 ⊆ s3 → ¬ s3 ⊆ s2 → ∀ s4 ∈ L,
    ¬ s1 ⊆ s4 → ¬ s4 ⊆ s1 → ¬ s2 ⊆ s4 → ¬ s4 ⊆ s2 → ¬ s3 ⊆ s4 → ¬ s4 ⊆ s3 →
    0 ≤ Q ![s1, s2, s3, s4] := by
  decide +kernel

end OMA.Step_arxiv_2107_09838_R1_H1_R1_H2_R1_H1

open OMA.S_arxiv_2107_09838 OMA.Step_arxiv_2107_09838_R1_H1_R1_H2_R1_H1 Finset in
theorem OMA.solution : OMA.R_arxiv_2107_09838_R1_H1_R1_H2_R1.H1 := by
  classical
  intro n A h3 h4 hA hInc
  let s : Fin n → Finset X := fun i => univ.filter fun b => b ∈ A i
  have hAs : A = fun i => (↑(s i) : Set X) := by
    funext i; ext b; simp [s]
  have hL : ∀ i, s i ∈ L := fun i => lower_mem _ fun a ha b hb => by
    simp only [s, mem_filter, mem_univ, true_and] at ha ⊢
    exact hA i (fun j => hb j) ha
  have hs : ∀ i j, i ≠ j → ¬ s i ⊆ s j := fun i j hij h => hInc i j hij (by
    rw [hAs]; exact_mod_cast h)
  rw [hAs, real_eq s]
  exact_mod_cast (show 0 ≤ Q s by
    obtain rfl | rfl : n = 3 ∨ n = 4 := by omega
    · have e : s = ![s 0, s 1, s 2] := by funext i; fin_cases i <;> rfl
      rw [e]
      exact key3 _ (hL 0) _ (hL 1) (hs 0 1 (by decide)) (hs 1 0 (by decide)) _ (hL 2)
        (hs 0 2 (by decide)) (hs 2 0 (by decide)) (hs 1 2 (by decide)) (hs 2 1 (by decide))
    · have e : s = ![s 0, s 1, s 2, s 3] := by funext i; fin_cases i <;> rfl
      rw [e]
      exact key4 _ (hL 0) _ (hL 1) (hs 0 1 (by decide)) (hs 1 0 (by decide)) _ (hL 2)
        (hs 0 2 (by decide)) (hs 2 0 (by decide)) (hs 1 2 (by decide)) (hs 2 1 (by decide))
        _ (hL 3) (hs 0 3 (by decide)) (hs 3 0 (by decide)) (hs 1 3 (by decide))
        (hs 3 1 (by decide)) (hs 2 3 (by decide)) (hs 3 2 (by decide)))
