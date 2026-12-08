import OMAStatements.S_mo_53542
import Mathlib

-- Problem: mo-53542
-- Upstream: https://mathoverflow.net/questions/53542
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux53542
open OMA.S_mo_53542

lemma cut_le {n : ℕ} (M : Fin n → Fin n → ℝ) (P Q : Finset (Fin n)) :
    |∑ i ∈ P, ∑ j ∈ Q, M i j| ≤ cutNorm M :=
  le_csSup (Set.finite_range _).bddAbove ⟨(P, Q), rfl⟩

noncomputable def Ax {n : ℕ} (x : Finset (Fin n)) : Fin n → Fin n → ℝ :=
  fun i _ => if i ∈ x then 1 else 0

lemma diff_bound {n : ℕ} (ε : ℝ) (B : Fin n → Fin n → ℝ) (x y : Finset (Fin n))
    (hx : cutNorm (fun i j => Ax x i j - B i j) ≤ ε)
    (hy : cutNorm (fun i j => Ax y i j - B i j) ≤ ε) :
    (n : ℝ) * (x \ y).card ≤ 2 * ε := by
  have h1 := cut_le (fun i j => Ax x i j - B i j) (x \ y) Finset.univ
  have h2 := cut_le (fun i j => Ax y i j - B i j) (x \ y) Finset.univ
  have key : ∑ i ∈ x \ y, ∑ j ∈ (Finset.univ : Finset (Fin n)), (Ax x i j - B i j)
      - ∑ i ∈ x \ y, ∑ j ∈ (Finset.univ : Finset (Fin n)), (Ax y i j - B i j)
      = (n : ℝ) * (x \ y).card := by
    rw [← Finset.sum_sub_distrib]
    have : ∀ i ∈ x \ y, (∑ j ∈ (Finset.univ : Finset (Fin n)), (Ax x i j - B i j)
        - ∑ j ∈ (Finset.univ : Finset (Fin n)), (Ax y i j - B i j)) = (n : ℝ) := by
      intro i hi
      rw [Finset.mem_sdiff] at hi
      rw [← Finset.sum_sub_distrib]
      simp [Ax, hi.1, hi.2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have a1 := le_abs_self (∑ i ∈ x \ y, ∑ j ∈ (Finset.univ : Finset (Fin n)), (Ax x i j - B i j))
  have a2 := neg_abs_le (∑ i ∈ x \ y, ∑ j ∈ (Finset.univ : Finset (Fin n)), (Ax y i j - B i j))
  linarith

end OMA.Aux53542

theorem OMA.solution : type_of% @OMA.S_mo_53542.main := by
  intro n ε S hS
  classical
  have hA : ∀ x : Finset (Fin n), ∃ B ∈ S,
      OMA.S_mo_53542.cutNorm (fun i j => OMA.Aux53542.Ax x i j - B i j) ≤ ε := by
    intro x
    apply hS
    intro i j
    unfold OMA.Aux53542.Ax
    split_ifs <;> norm_num
  choose B hBS hB using hA
  set r := ⌊4 * ε / n⌋₊
  set m := ∑ i ∈ Finset.range (r + 1), n.choose i
  have hdist : ∀ x y, B x = B y → (symmDiff x y).card ≤ r := by
    intro x y hxy
    rcases Nat.eq_zero_or_pos n with hn | hn
    · have h := Finset.card_le_univ (symmDiff x y)
      rw [Fintype.card_fin] at h
      omega
    · have hx' : OMA.S_mo_53542.cutNorm (fun i j => OMA.Aux53542.Ax x i j - B y i j) ≤ ε := by
        rw [← hxy]; exact hB x
      have e1 := OMA.Aux53542.diff_bound ε (B y) x y hx' (hB y)
      have e2 := OMA.Aux53542.diff_bound ε (B y) y x (hB y) hx'
      apply Nat.le_floor
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      rw [le_div_iff₀ hn']
      have hc : (symmDiff x y).card ≤ (x \ y).card + (y \ x).card := by
        rw [symmDiff_def]
        exact Finset.card_union_le _ _
      have hc' : ((symmDiff x y).card : ℝ) ≤ (x \ y).card + (y \ x).card := by
        exact_mod_cast hc
      nlinarith
  have hfib : ∀ b ∈ (Finset.univ : Finset (Finset (Fin n))).image B,
      ((Finset.univ : Finset (Finset (Fin n))).filter fun x => B x = b).card ≤ m := by
    intro b _
    by_cases hne : ((Finset.univ : Finset (Finset (Fin n))).filter fun x => B x = b).Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have hx0b : B x0 = b := (Finset.mem_filter.1 hx0).2
      let D := (Finset.range (r+1)).biUnion
        (fun i => Finset.powersetCard i (Finset.univ : Finset (Fin n)))
      have hD : D.card ≤ m := by
        refine (Finset.card_biUnion_le).trans (le_of_eq ?_)
        apply Finset.sum_congr rfl
        intro i _
        simp [Finset.card_powersetCard]
      refine le_trans ?_ hD
      apply Finset.card_le_card_of_injOn (fun x => symmDiff x x0)
      · intro x hx
        have hxb : B x = b := by simpa using hx
        simp only [D, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_powersetCard]
        refine ⟨(symmDiff x x0).card, ?_, Finset.subset_univ _, rfl⟩
        have := hdist x x0 (hxb.trans hx0b.symm)
        omega
      · intro x _ y _ hxy
        exact symmDiff_left_injective x0 hxy
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  have h1 := Finset.card_le_mul_card_image _ m hfib
  have h2 : ((Finset.univ : Finset (Finset (Fin n))).image B).card ≤ S.card := by
    apply Finset.card_le_card
    intro b hb
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hb
    exact hBS x
  have h3 : (Finset.univ : Finset (Finset (Fin n))).card = 2 ^ n := by simp
  rw [h3] at h1
  calc 2 ^ n ≤ m * _ := h1
    _ ≤ m * S.card := Nat.mul_le_mul_left _ h2
    _ = S.card * m := mul_comm _ _
