import OMAStatements.S_mo_288082
import Mathlib.Tactic

namespace OMA.S_mo_288082_Proof

open OMA.S_mo_288082
open scoped BigOperators

lemma weight_defect_id {N : ℕ} (h : WeightTable N) :
    ∑ j : Fin (N + 1), (j.val : ℤ) * (compactPoincare h j - virtPoincare h j) =
      ∑ k : Fin (N + 1), ∑ j : Fin (N + 1),
        ((k.val : ℤ) - (j.val : ℤ) * (-1 : ℤ) ^ (k.val + j.val)) * (h k j : ℤ) := by
  have h1 :
      ∑ j : Fin (N + 1), (j.val : ℤ) * compactPoincare h j =
        ∑ k : Fin (N + 1), ∑ j : Fin (N + 1), (k.val : ℤ) * (h k j : ℤ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [compactPoincare, Finset.mul_sum]
  have h2 :
      ∑ j : Fin (N + 1), (j.val : ℤ) * virtPoincare h j =
        ∑ k : Fin (N + 1), ∑ j : Fin (N + 1),
          (j.val : ℤ) * (-1 : ℤ) ^ (k.val + j.val) * (h k j : ℤ) := by
    calc
      ∑ j : Fin (N + 1), (j.val : ℤ) * virtPoincare h j
          = ∑ j : Fin (N + 1), ∑ k : Fin (N + 1),
              (j.val : ℤ) * (-1 : ℤ) ^ (k.val + j.val) * (h k j : ℤ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [virtPoincare, Finset.mul_sum, mul_assoc]
      _ = ∑ k : Fin (N + 1), ∑ j : Fin (N + 1),
            (j.val : ℤ) * (-1 : ℤ) ^ (k.val + j.val) * (h k j : ℤ) :=
          Finset.sum_comm
  calc
    ∑ j : Fin (N + 1), (j.val : ℤ) * (compactPoincare h j - virtPoincare h j)
        = (∑ j : Fin (N + 1), (j.val : ℤ) * compactPoincare h j) -
          (∑ j : Fin (N + 1), (j.val : ℤ) * virtPoincare h j) := by
          simp only [mul_sub, Finset.sum_sub_distrib]
    _ = (∑ k : Fin (N + 1), ∑ j : Fin (N + 1), (k.val : ℤ) * (h k j : ℤ)) -
          (∑ k : Fin (N + 1), ∑ j : Fin (N + 1),
            (j.val : ℤ) * (-1 : ℤ) ^ (k.val + j.val) * (h k j : ℤ)) := by
          rw [h1, h2]
    _ = ∑ k : Fin (N + 1), ∑ j : Fin (N + 1),
          ((k.val : ℤ) - (j.val : ℤ) * (-1 : ℤ) ^ (k.val + j.val)) * (h k j : ℤ) := by
          simp only [← Finset.sum_sub_distrib, sub_mul]

lemma pure_imp_eq {N : ℕ} {h : WeightTable N} (hp : IsPure h) :
    virtPoincare h = compactPoincare h := by
  funext j
  unfold virtPoincare compactPoincare
  rw [Finset.sum_eq_single j
    (fun k _ hk => by simp [hp k j hk])
    (fun hj => absurd (Finset.mem_univ j) hj)]
  rw [Finset.sum_eq_single j
    (fun i _ hi => by simp [hp j i (Ne.symm hi)])
    (fun hj => absurd (Finset.mem_univ j) hj)]
  have heven : (-1 : ℤ) ^ (j.val + j.val) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  simp [heven]

lemma term_nonneg {N : ℕ} {h : WeightTable N} (hd : SatisfiesDeligneBound h)
    (k j : Fin (N + 1)) :
    0 ≤ ((k.val : ℤ) - (j.val : ℤ) * (-1 : ℤ) ^ (k.val + j.val)) * (h k j : ℤ) := by
  by_cases hlt : k.val < j.val
  · simp [hd k j hlt]
  · have hsign : (-1 : ℤ) ^ (k.val + j.val) = 1 ∨ (-1 : ℤ) ^ (k.val + j.val) = -1 :=
      neg_one_pow_eq_or ℤ (k.val + j.val)
    have hcoeff : 0 ≤ (k.val : ℤ) - (j.val : ℤ) * (-1 : ℤ) ^ (k.val + j.val) := by
      rcases hsign with hs | hs <;> rw [hs] <;> omega
    exact mul_nonneg hcoeff (Int.natCast_nonneg _)

lemma deligne_eq_imp_pure {N : ℕ} {h : WeightTable N}
    (hd : SatisfiesDeligneBound h) (heq : virtPoincare h = compactPoincare h) :
    IsPure h := by
  have hsum :
      ∑ k : Fin (N + 1), ∑ j : Fin (N + 1),
        ((k.val : ℤ) - (j.val : ℤ) * (-1 : ℤ) ^ (k.val + j.val)) * (h k j : ℤ) = 0 := by
    rw [← weight_defect_id]
    simp [heq]
  have hrow :
      ∀ k ∈ (Finset.univ : Finset (Fin (N + 1))),
        ∑ j : Fin (N + 1),
          ((k.val : ℤ) - (j.val : ℤ) * (-1 : ℤ) ^ (k.val + j.val)) * (h k j : ℤ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      Finset.sum_nonneg fun j _ => term_nonneg hd k j).mp hsum
  intro k j hkj
  by_cases hlt : k.val < j.val
  · exact hd k j hlt
  · have hgt : j.val < k.val := by
      have hne : k.val ≠ j.val := fun hval => hkj (Fin.ext hval)
      omega
    have hterm :
        ((k.val : ℤ) - (j.val : ℤ) * (-1 : ℤ) ^ (k.val + j.val)) * (h k j : ℤ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => term_nonneg hd k j').mp
        (hrow k (Finset.mem_univ k)) j (Finset.mem_univ j)
    have hsign : (-1 : ℤ) ^ (k.val + j.val) = 1 ∨ (-1 : ℤ) ^ (k.val + j.val) = -1 :=
      neg_one_pow_eq_or ℤ (k.val + j.val)
    have hcoeff_ne : (k.val : ℤ) - (j.val : ℤ) * (-1 : ℤ) ^ (k.val + j.val) ≠ 0 := by
      rcases hsign with hs | hs <;> rw [hs] <;> omega
    rcases mul_eq_zero.mp hterm with hc | hh
    · exact absurd hc hcoeff_ne
    · exact_mod_cast hh

lemma kunneth_deligne {N₁ N₂ : ℕ} {h₁ : WeightTable N₁} {h₂ : WeightTable N₂}
    (hd₁ : SatisfiesDeligneBound h₁) (hd₂ : SatisfiesDeligneBound h₂) :
    SatisfiesDeligneBound (kunnethTable h₁ h₂) := by
  intro k j hkj
  unfold kunnethTable
  refine Finset.sum_eq_zero fun k₁ _ => Finset.sum_eq_zero fun k₂ _ =>
    Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun j₂ _ => ?_
  split_ifs with hcond
  · have hcases : k₁.val < j₁.val ∨ k₂.val < j₂.val := by omega
    rcases hcases with h1 | h2
    · simp [hd₁ k₁ j₁ h1]
    · simp [hd₂ k₂ j₂ h2]
  · rfl

lemma kunneth_pure {N₁ N₂ : ℕ} {h₁ : WeightTable N₁} {h₂ : WeightTable N₂}
    (hp₁ : IsPure h₁) (hp₂ : IsPure h₂) :
    IsPure (kunnethTable h₁ h₂) := by
  intro k j hkj
  unfold kunnethTable
  refine Finset.sum_eq_zero fun k₁ _ => Finset.sum_eq_zero fun k₂ _ =>
    Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun j₂ _ => ?_
  split_ifs with hcond
  · have hne : k.val ≠ j.val := fun hval => hkj (Fin.ext hval)
    have hcases : k₁ ≠ j₁ ∨ k₂ ≠ j₂ := by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      rcases hcon with ⟨rfl, rfl⟩
      omega
    rcases hcases with h1 | h2
    · simp [hp₁ k₁ j₁ h1]
    · simp [hp₂ k₂ j₂ h2]
  · rfl

lemma swap4 {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℤ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma swap5 {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (f : A → B → C → D → E → ℤ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ b, ∑ c, ∑ d, ∑ e, ∑ a, f a b c d e := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]

lemma kunneth_virt {N₁ N₂ : ℕ} (h₁ : WeightTable N₁) (h₂ : WeightTable N₂) :
    virtPoincare (kunnethTable h₁ h₂) = polyMul (virtPoincare h₁) (virtPoincare h₂) := by
  funext j
  unfold virtPoincare kunnethTable polyMul
  simp only [Nat.cast_sum, Finset.mul_sum]
  rw [swap5]
  have hinner : ∀ (k₁ : Fin (N₁ + 1)) (k₂ : Fin (N₂ + 1)) (j₁ : Fin (N₁ + 1)) (j₂ : Fin (N₂ + 1)),
      ∑ k : Fin (N₁ + N₂ + 1), (-1 : ℤ) ^ (k.val + j.val) *
        (((if k₁.val + k₂.val = k.val ∧ j₁.val + j₂.val = j.val then h₁ k₁ j₁ * h₂ k₂ j₂ else 0 : ℕ)) : ℤ)
      = if j₁.val + j₂.val = j.val then
          ((-1 : ℤ) ^ (k₁.val + j₁.val) * (h₁ k₁ j₁ : ℤ)) * ((-1 : ℤ) ^ (k₂.val + j₂.val) * (h₂ k₂ j₂ : ℤ))
        else 0 := by
    intro k₁ k₂ j₁ j₂
    rw [Finset.sum_eq_single ⟨k₁.val + k₂.val, by omega⟩]
    · by_cases hc : j₁.val + j₂.val = j.val
      · rw [if_pos hc, if_pos ⟨rfl, hc⟩, ← hc]
        rw [show k₁.val + k₂.val + (j₁.val + j₂.val) = (k₁.val + j₁.val) + (k₂.val + j₂.val) by ring,
          pow_add]
        push_cast; ring
      · rw [if_neg hc, if_neg (fun h => hc h.2)]
        simp
    · intro b _ hb
      rw [if_neg]
      · simp
      · rintro ⟨hb1, _⟩
        exact hb (Fin.ext (by simp; omega))
    · intro hn; exact absurd (Finset.mem_univ _) hn
  simp only [hinner]
  rw [swap4]
  refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  split_ifs
  · rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  · simp

lemma affine_pure {r N : ℕ} (d : Fin r → ℕ) : IsPure (affinePavingTable (N := N) d) := by
  intro k j hkj
  unfold affinePavingTable
  apply Finset.sum_eq_zero
  intro i _
  rw [if_neg]
  rintro ⟨h1, h2⟩
  exact hkj (Fin.ext (by omega))

end OMA.S_mo_288082_Proof

open OMA.S_mo_288082 OMA.S_mo_288082_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_288082.main := by
  refine ⟨fun N h => ⟨weight_defect_id h, fun hd => ⟨deligne_eq_imp_pure hd, pure_imp_eq⟩⟩,
    ?_, ?_, fun N₁ N₂ h₁ h₂ => ⟨kunneth_deligne, kunneth_pure, kunneth_virt h₁ h₂⟩,
    fun r N d => ⟨affine_pure d, pure_imp_eq (affine_pure d)⟩, ?_, ?_⟩
  · intro d h hp
    rw [pure_imp_eq hp]
  · intro d hd
    dsimp only
    refine ⟨pure_imp_eq (affine_pure _), ?_⟩
    rw [pure_imp_eq (affine_pure _)]
    have h0 : compactPoincare (affinePavingTable (N := 2 * d) (fun _ : Fin 1 => d))
        ⟨2 * d - 2 * d, by omega⟩ = 0 := by
      unfold compactPoincare
      refine Finset.sum_eq_zero fun j _ => ?_
      unfold affinePavingTable
      rw [Finset.sum_eq_zero]
      · rfl
      · intro i _
        rw [if_neg]
        simp only
        omega
    have h1 : compactPoincare (affinePavingTable (N := 2 * d) (fun _ : Fin 1 => d))
        ⟨2 * d, by omega⟩ = 1 := by
      unfold compactPoincare
      rw [Finset.sum_eq_single (⟨2 * d, by omega⟩ : Fin (2 * d + 1))]
      · simp [affinePavingTable]
      · intro b _ hb
        unfold affinePavingTable
        rw [Finset.sum_eq_zero]
        · rfl
        · intro i _
          rw [if_neg]
          rintro ⟨_, h2⟩
          exact hb (Fin.ext h2)
      · intro hn; exact absurd (Finset.mem_univ _) hn
    rw [h0, h1]
    norm_num
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro k j hkj
      unfold gmTable
      rw [if_neg]
      omega
    · intro hp
      have := hp ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
      simp [gmTable] at this
    · intro he
      have := congrFun he 0
      simp [virtPoincare, compactPoincare, gmTable, Fin.sum_univ_succ] at this
    · simp [virtPoincare, gmTable, Fin.sum_univ_succ]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k j hkj
      unfold nodalCubicTable
      rw [if_neg]
      omega
    · intro hp
      have := hp ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
      simp [nodalCubicTable] at this
    · intro he
      have := congrFun he 0
      simp [virtPoincare, compactPoincare, nodalCubicTable, Fin.sum_univ_succ] at this
    · simp [virtPoincare, nodalCubicTable, Fin.sum_univ_succ]
    · simp [compactPoincare, nodalCubicTable]
