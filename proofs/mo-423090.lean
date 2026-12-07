import OMAStatements.S_mo_423090

open Finset
open OMA.S_mo_423090
open OMA.S_mo_423090.PermEntries OMA.S_mo_423090.PermTensor OMA.S_mo_423090.PermJoint
  OMA.S_mo_423090.PermSupport OMA.S_mo_423090.PermModel

namespace OMA.S_mo_423090_Proof

private lemma card_perm_pos (n : ℕ) : (0 : ℝ) < (Fintype.card (Perm n) : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := Perm n)

private lemma sum_perm_ite (n : ℕ) (hn : 1 ≤ n) (i l : Fin n) :
    (∑ σ : Perm n, if σ i = l then (1 : ℝ) else 0) = (Fintype.card (Perm n) : ℝ) / (n : ℝ) := by
  have hconst : ∀ l' : Fin n,
      (∑ σ : Perm n, if σ i = l' then (1 : ℝ) else 0) =
        ∑ σ : Perm n, if σ i = l then (1 : ℝ) else 0 := by
    intro l'
    let e : Perm n ≃ Perm n := Equiv.mulLeft (Equiv.swap l l')
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hiff : (Equiv.swap l l' * σ) i = l' ↔ σ i = l := by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      constructor
      · intro h
        have := congr_arg (Equiv.swap l l') h
        simpa [Equiv.swap_apply_right] using this
      · intro h; rw [h, Equiv.swap_apply_left]
    exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
  have htot : (∑ l' : Fin n, ∑ σ : Perm n, if σ i = l' then (1 : ℝ) else 0) =
      (Fintype.card (Perm n) : ℝ) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
  have hmul : (n : ℝ) * (∑ σ : Perm n, if σ i = l then (1 : ℝ) else 0) =
      (Fintype.card (Perm n) : ℝ) := by
    rw [← htot]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn0]
  linarith

private lemma exists_perm_map_pair {n : ℕ} {l₁ b₁ l₂ b₂ : Fin n} (h1 : l₁ ≠ b₁) (h2 : l₂ ≠ b₂) :
    ∃ τ : Perm n, τ l₁ = l₂ ∧ τ b₁ = b₂ := by
  let τ₁ : Perm n := Equiv.swap l₁ l₂
  have hne : τ₁ b₁ ≠ l₂ := by
    intro heq
    have : b₁ = l₁ := τ₁.injective (heq.trans (Equiv.swap_apply_left l₁ l₂).symm)
    exact h1 this.symm
  let τ₂ : Perm n := Equiv.swap (τ₁ b₁) b₂
  refine ⟨τ₂ * τ₁, ?_, ?_⟩
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, τ₁, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hne.symm h2
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, τ₂, Equiv.swap_apply_left]

private lemma sum_perm_ite_two (n : ℕ) (hn : 2 ≤ n) {i j l b : Fin n} (hij : i ≠ j) (hlb : l ≠ b) :
    (∑ σ : Perm n, if σ i = l ∧ σ j = b then (1 : ℝ) else 0) =
      (Fintype.card (Perm n) : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hconst : ∀ l' b' : Fin n, l' ≠ b' →
      (∑ σ : Perm n, if σ i = l' ∧ σ j = b' then (1 : ℝ) else 0) =
        ∑ σ : Perm n, if σ i = l ∧ σ j = b then (1 : ℝ) else 0 := by
    intro l' b' hlb'
    obtain ⟨τ, hτl, hτb⟩ := exists_perm_map_pair hlb hlb'
    let e : Perm n ≃ Perm n := Equiv.mulLeft τ
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hiff : (τ * σ) i = l' ∧ (τ * σ) j = b' ↔ σ i = l ∧ σ j = b := by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨τ.injective (h1.trans hτl.symm), τ.injective (h2.trans hτb.symm)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [h1, hτl], by rw [h2, hτb]⟩
    exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
  have htot : (∑ l' : Fin n, ∑ b' : Fin n,
      if l' ≠ b' then (∑ σ : Perm n, if σ i = l' ∧ σ j = b' then (1 : ℝ) else 0) else 0) =
      (Fintype.card (Perm n) : ℝ) := by
    have hswap : (∑ l' : Fin n, ∑ b' : Fin n,
        if l' ≠ b' then (∑ σ : Perm n, if σ i = l' ∧ σ j = b' then (1 : ℝ) else 0) else 0) =
        ∑ σ : Perm n, ∑ l' : Fin n, ∑ b' : Fin n,
          if l' ≠ b' then (if σ i = l' ∧ σ j = b' then (1 : ℝ) else 0) else 0 := by
      calc _ = ∑ l' : Fin n, ∑ σ : Perm n, ∑ b' : Fin n,
                if l' ≠ b' then (if σ i = l' ∧ σ j = b' then (1 : ℝ) else 0) else 0 := by
              refine Finset.sum_congr rfl fun l' _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b' _ => ?_
              split_ifs <;> simp
        _ = _ := Finset.sum_comm
    rw [hswap]
    have h1 : ∀ σ : Perm n, (∑ l' : Fin n, ∑ b' : Fin n,
        if l' ≠ b' then (if σ i = l' ∧ σ j = b' then (1 : ℝ) else 0) else 0) = 1 := by
      intro σ
      rw [Finset.sum_eq_single (σ i)]
      · rw [Finset.sum_eq_single (σ j)]
        · rw [if_pos (fun h => hij (σ.injective h)), if_pos ⟨rfl, rfl⟩]
        · intro b' _ hb'; split_ifs with h1 h2
          · exact absurd h2.2.symm hb'
          · rfl
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro l' _ hl'
        refine Finset.sum_eq_zero fun b' _ => ?_
        split_ifs with h1 h2
        · exact absurd h2.1.symm hl'
        · rfl
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hmul : (n : ℝ) * ((n : ℝ) - 1) *
      (∑ σ : Perm n, if σ i = l ∧ σ j = b then (1 : ℝ) else 0) = (Fintype.card (Perm n) : ℝ) := by
    rw [← htot]
    have hinner : ∀ l' : Fin n,
        (∑ b' : Fin n, if l' ≠ b' then
          (∑ σ : Perm n, if σ i = l' ∧ σ j = b' then (1 : ℝ) else 0) else 0) =
        ((n : ℝ) - 1) * (∑ σ : Perm n, if σ i = l ∧ σ j = b then (1 : ℝ) else 0) := by
      intro l'
      have hcongr : ∀ b' : Fin n, (if l' ≠ b' then
          (∑ σ : Perm n, if σ i = l' ∧ σ j = b' then (1 : ℝ) else 0) else 0) =
          if l' ≠ b' then (∑ σ : Perm n, if σ i = l ∧ σ j = b then (1 : ℝ) else 0) else 0 :=
        fun b' => by split_ifs with h <;> [exact hconst l' b' h; rfl]
      simp_rw [hcongr]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun b' : Fin n => l' ≠ b')).card = n - 1 := by
        have hcomp : Finset.univ.filter (fun b' : Fin n => l' ≠ b') = Finset.univ.erase l' := by
          ext b'; simp [ne_comm]
        rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [hcard, Nat.cast_sub (by omega), Nat.cast_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hn0, hn1]
  linarith

private lemma sum_perm_score_eq_zero (n : ℕ) (hn : 1 ≤ n) (H : Square n)
    (hrow : ∀ i, ∑ l, H i l = 0) :
    (∑ σ : Perm n, score H σ) = 0 := by
  unfold score
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hsplit : (∑ σ : Perm n, H i (σ i)) =
      ∑ l : Fin n, H i l * (∑ σ : Perm n, if σ i = l then (1 : ℝ) else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro l _ hl; simp [Ne.symm hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsplit]
  simp_rw [sum_perm_ite n hn i]
  rw [← Finset.sum_mul, hrow i, zero_mul]

private lemma sum_perm_ite_score (n : ℕ) (hn : 2 ≤ n) (H : Square n)
    (hrow : ∀ i, ∑ l, H i l = 0) (hcol : ∀ l, ∑ i, H i l = 0) (i l : Fin n) :
    (∑ σ : Perm n, if σ i = l then score H σ else 0) =
      (Fintype.card (Perm n) : ℝ) / ((n : ℝ) - 1) * H i l := by
  have h1 : (∑ σ : Perm n, if σ i = l then score H σ else 0) =
      ∑ j : Fin n, ∑ b : Fin n, H j b * (∑ σ : Perm n, if σ i = l ∧ σ j = b then (1 : ℝ) else 0) := by
    have hstep : ∀ σ : Perm n, (if σ i = l then score H σ else 0) =
        ∑ j : Fin n, ∑ b : Fin n, H j b * (if σ i = l ∧ σ j = b then (1 : ℝ) else 0) := by
      intro σ
      by_cases hσ : σ i = l
      · rw [if_pos hσ]
        unfold score
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single (σ j)]
        · simp [hσ]
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hσ]
        symm
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b _ => ?_
        simp [hσ]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
  rw [h1]
  have hdiag : (∑ b : Fin n, H i b * (∑ σ : Perm n, if σ i = l ∧ σ i = b then (1 : ℝ) else 0)) =
      H i l * ((Fintype.card (Perm n) : ℝ) / (n : ℝ)) := by
    rw [Finset.sum_eq_single l]
    · congr 1
      have : ∀ σ : Perm n, (if σ i = l ∧ σ i = l then (1 : ℝ) else 0) = if σ i = l then 1 else 0 :=
        fun σ => by simp
      simp_rw [this]
      exact sum_perm_ite n (by omega) i l
    · intro b _ hb
      have h0 : ∀ σ : Perm n, (if σ i = l ∧ σ i = b then (1 : ℝ) else 0) = 0 := fun σ => by
        rw [if_neg (fun ⟨h1, h2⟩ => hb (h2.symm.trans h1))]
      simp [h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hoff : ∀ j : Fin n, j ≠ i →
      (∑ b : Fin n, H j b * (∑ σ : Perm n, if σ i = l ∧ σ j = b then (1 : ℝ) else 0)) =
      (-H j l) * ((Fintype.card (Perm n) : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) := by
    intro j hji
    have hterm : ∀ b : Fin n,
        H j b * (∑ σ : Perm n, if σ i = l ∧ σ j = b then (1 : ℝ) else 0) =
        (if b = l then 0 else H j b) * ((Fintype.card (Perm n) : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) := by
      intro b
      by_cases hbl : b = l
      · subst hbl
        rw [if_pos rfl, zero_mul]
        have h0 : ∀ σ : Perm n, (if σ i = b ∧ σ j = b then (1 : ℝ) else 0) = 0 := fun σ => by
          rw [if_neg (fun ⟨h1, h2⟩ => hji (σ.injective (h2.trans h1.symm)))]
        simp [h0]
      · rw [if_neg hbl, sum_perm_ite_two n hn (Ne.symm hji) (Ne.symm hbl)]
    simp_rw [hterm, ← Finset.sum_mul]
    congr 1
    have hsum : (∑ b : Fin n, if b = l then 0 else H j b) + H j l = ∑ b : Fin n, H j b := by
      rw [← Finset.sum_erase_add _ (fun b => if b = l then 0 else H j b) (Finset.mem_univ l),
        if_pos rfl, add_zero, ← Finset.sum_erase_add _ (fun b => H j b) (Finset.mem_univ l)]
      congr 1
      refine Finset.sum_congr rfl fun b hb => if_neg (Finset.mem_erase.mp hb).1
    linarith [hrow j]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hdiag]
  have hoff_sum : (∑ j ∈ Finset.univ.erase i,
      ∑ b : Fin n, H j b * (∑ σ : Perm n, if σ i = l ∧ σ j = b then (1 : ℝ) else 0)) =
      H i l * ((Fintype.card (Perm n) : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) := by
    have hcongr : ∀ j ∈ Finset.univ.erase i,
        (∑ b : Fin n, H j b * (∑ σ : Perm n, if σ i = l ∧ σ j = b then (1 : ℝ) else 0)) =
        (-H j l) * ((Fintype.card (Perm n) : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) :=
      fun j hj => hoff j (Finset.mem_erase.mp hj).1
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
    congr 1
    have hcol_split : (∑ j ∈ Finset.univ.erase i, H j l) + H i l = 0 := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ i), hcol l]
    rw [Finset.sum_neg_distrib]
    linarith
  rw [hoff_sum]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hn0, hn1]
  ring

private lemma center_balanced_row {n : ℕ} (hn : 1 ≤ n) (A : Square n) (hA : Balanced A) (i : Fin n) :
    (∑ l : Fin n, PermTensor.center A i l) = 0 := by
  unfold PermTensor.center
  rw [Finset.sum_sub_distrib, hA.row i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn0]
  ring

private lemma center_balanced_col {n : ℕ} (hn : 1 ≤ n) (A : Square n) (hA : Balanced A) (l : Fin n) :
    (∑ i : Fin n, PermTensor.center A i l) = 0 := by
  unfold PermTensor.center
  rw [Finset.sum_sub_distrib, hA.col l, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn0]
  ring

private lemma kernel_sum_right {n : ℕ} (hn : 1 ≤ n) (l : Fin n) :
    (∑ b : Fin n, kernel l b) = 0 := by
  unfold kernel
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ l),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn0]
  ring

private lemma kernel_sum_left {n : ℕ} (hn : 1 ≤ n) (b : Fin n) :
    (∑ l : Fin n, kernel l b) = 0 := by
  unfold kernel
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ b),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn0]
  ring

private lemma canonical_hasMargins {n : ℕ} (hn : 2 ≤ n) (A B C : Square n)
    (hA : Balanced A) (hB : Balanced B) (hC : Balanced C) :
    HasMargins A B C (canonical A B C) := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnm1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  constructor
  · intro l j b
    unfold canonical
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    rw [center_balanced_col hn1 A hA l, center_balanced_col hn1 C hC j]
    simp only [zero_mul, zero_div, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    unfold PermTensor.center
    field_simp [hn0]
    ring
  · intro i j b
    unfold canonical
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [center_balanced_row hn1 A hA i, kernel_sum_left hn1 b]
    simp only [zero_mul, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    unfold PermTensor.center
    field_simp [hn0]
    ring
  · intro i l b
    unfold canonical
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    rw [center_balanced_col hn1 B hB b, center_balanced_row hn1 C hC i]
    simp only [zero_mul, zero_div, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    unfold PermTensor.center
    field_simp [hn0]
    ring
  · intro i l j
    unfold canonical
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [center_balanced_row hn1 B hB j, kernel_sum_right hn1 l]
    simp only [zero_mul, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    unfold PermTensor.center
    field_simp [hn0]
    ring
  · intro i j
    unfold canonical
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [center_balanced_row hn1 A hA i, center_balanced_row hn1 B hB j]
    simp only [zero_mul, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hdiag : (∑ l : Fin n, kernel l l) = (n : ℝ) - 1 := by
      unfold kernel
      simp only [↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp [hn0]
    rw [hdiag]
    unfold PermTensor.center
    field_simp [hn0, hnm1]
    ring

private lemma energy_min_canonical {n : ℕ} (hn : 2 ≤ n) (A B C : Square n)
    (hA : Balanced A) (hB : Balanced B) (hC : Balanced C)
    (U : Tensor n) (hU : HasMargins A B C U) :
    let Q := canonical A B C
    energy Q ≤ energy U ∧ (energy U = energy Q ↔ U = Q) := by
  intro Q
  have hQ : HasMargins A B C Q := canonical_hasMargins hn A B C hA hB hC
  let D : Tensor n := fun i l j b => U i l j b - Q i l j b
  have hD1 : ∀ l j b, (∑ i, D i l j b) = 0 := fun l j b => by
    simp only [D, Finset.sum_sub_distrib, hU.sum_first, hQ.sum_first, sub_self]
  have hD2 : ∀ i j b, (∑ l, D i l j b) = 0 := fun i j b => by
    simp only [D, Finset.sum_sub_distrib, hU.sum_second, hQ.sum_second, sub_self]
  have hD3 : ∀ i l b, (∑ j, D i l j b) = 0 := fun i l b => by
    simp only [D, Finset.sum_sub_distrib, hU.sum_third, hQ.sum_third, sub_self]
  have hD4 : ∀ i l j, (∑ b, D i l j b) = 0 := fun i l j => by
    simp only [D, Finset.sum_sub_distrib, hU.sum_fourth, hQ.sum_fourth, sub_self]
  have hDdiag : ∀ i j, (∑ l, D i l j l) = 0 := fun i j => by
    simp only [D, Finset.sum_sub_distrib, hU.diagonal, hQ.diagonal, sub_self]
  have horth : (∑ i, ∑ j, ∑ l, ∑ b, Q i l j b * D i l j b) = 0 := by
    have hterm : ∀ i j l b, Q i l j b * D i l j b =
        ((n : ℝ)⁻¹ ^ 2) * D i l j b +
        (PermTensor.center A i l * (n : ℝ)⁻¹) * D i l j b +
        (PermTensor.center B j b * (n : ℝ)⁻¹) * D i l j b +
        (PermTensor.center C i j / ((n : ℝ) - 1)) * (if l = b then D i l j b else 0) -
        (PermTensor.center C i j / ((n : ℝ) - 1) * (n : ℝ)⁻¹) * D i l j b := by
      intro i j l b
      change (((n : ℝ)⁻¹ ^ 2 + PermTensor.center A i l * (n : ℝ)⁻¹ +
        PermTensor.center B j b * (n : ℝ)⁻¹ +
        PermTensor.center C i j / ((n : ℝ) - 1) * ((if l = b then (1 : ℝ) else 0) - (n : ℝ)⁻¹)) *
        D i l j b) = _
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have s1 : (∑ i, ∑ j, ∑ l, ∑ b, ((n : ℝ)⁻¹ ^ 2) * D i l j b) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun l _ => ?_
      rw [← Finset.mul_sum, hD4, mul_zero]
    have s2 : (∑ i, ∑ j, ∑ l, ∑ b, (PermTensor.center A i l * (n : ℝ)⁻¹) * D i l j b) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun l _ => ?_
      rw [← Finset.mul_sum, hD4, mul_zero]
    have s3 : (∑ i, ∑ j, ∑ l, ∑ b, (PermTensor.center B j b * (n : ℝ)⁻¹) * D i l j b) = 0 := by
      have : ∀ j b, (∑ i, ∑ l, (PermTensor.center B j b * (n : ℝ)⁻¹) * D i l j b) = 0 := fun j b => by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Finset.mul_sum, hD2, mul_zero]
      calc _ = ∑ i, ∑ j, ∑ b, ∑ l, (PermTensor.center B j b * (n : ℝ)⁻¹) * D i l j b := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
              Finset.sum_eq_zero fun b _ => by rw [← Finset.mul_sum, hD2, mul_zero]
    have s4 : (∑ i, ∑ j, ∑ l, ∑ b, (PermTensor.center C i j / ((n : ℝ) - 1)) * (if l = b then D i l j b else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have : ∀ l : Fin n, (∑ b : Fin n, (PermTensor.center C i j / ((n : ℝ) - 1)) * (if l = b then D i l j b else 0)) =
          (PermTensor.center C i j / ((n : ℝ) - 1)) * D i l j l := fun l => by
        rw [← Finset.mul_sum, Finset.sum_ite_eq, if_pos (Finset.mem_univ l)]
      simp_rw [this, ← Finset.mul_sum, hDdiag, mul_zero]
    have s5 : (∑ i, ∑ j, ∑ l, ∑ b, (PermTensor.center C i j / ((n : ℝ) - 1) * (n : ℝ)⁻¹) * D i l j b) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun l _ => ?_
      rw [← Finset.mul_sum, hD4, mul_zero]
    rw [s1, s2, s3, s4, s5]
    ring
  have hpyth : energy U = energy Q + energy D := by
    unfold energy
    have hterm : ∀ i j l b, U i l j b ^ 2 = Q i l j b ^ 2 + D i l j b ^ 2 + 2 * (Q i l j b * D i l j b) := by
      intro i j l b; dsimp [D]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [horth, mul_zero, add_zero]
  have hD_nonneg : 0 ≤ energy D :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hD0 : energy D = 0 := by linarith
    funext i l j b
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hD0 i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h1 j (Finset.mem_univ j)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h2 l (Finset.mem_univ l)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h3 b (Finset.mem_univ b)
    have hsq : D i l j b = 0 := sq_eq_zero_iff.mp h4
    dsimp [D] at hsq
    linarith
  · intro heq; subst heq; rfl

private lemma sum_pair_channel_prod {n : ℕ} (c₁ c₂ : Fin 3) (hne : c₁ ≠ c₂)
    (f g : Perm n → ℝ) :
    (∑ u : Perm n × Perm n, f (channel c₁ u) * g (channel c₂ u)) =
      (∑ σ : Perm n, f σ) * (∑ τ : Perm n, g τ) := by
  have hequiv : ∃ e : (Perm n × Perm n) ≃ (Perm n × Perm n),
      ∀ u, channel c₁ (e u) = u.1 ∧ channel c₂ (e u) = u.2 := by
    fin_cases c₁ <;> fin_cases c₂
    · exact absurd rfl hne
    · exact ⟨Equiv.refl _, fun u => ⟨rfl, rfl⟩⟩
    · refine ⟨{ toFun := fun u => (u.1, u.1 * u.2⁻¹)
                invFun := fun v => (v.1, v.2⁻¹ * v.1)
                left_inv := fun u => by ext <;> simp
                right_inv := fun v => by ext <;> simp }, fun u => ?_⟩
      simp [channel]
    · exact ⟨Equiv.prodComm _ _, fun u => ⟨rfl, rfl⟩⟩
    · exact absurd rfl hne
    · refine ⟨{ toFun := fun u => (u.1 * u.2, u.1)
                invFun := fun v => (v.2, v.2⁻¹ * v.1)
                left_inv := fun u => by ext <;> simp
                right_inv := fun v => by ext <;> simp }, fun u => ?_⟩
      simp [channel]
    · refine ⟨{ toFun := fun u => (u.2, u.2 * u.1⁻¹)
                invFun := fun v => (v.2⁻¹ * v.1, v.1)
                left_inv := fun u => by ext <;> simp
                right_inv := fun v => by ext <;> simp }, fun u => ?_⟩
      simp [channel]
    · refine ⟨{ toFun := fun u => (u.2 * u.1, u.2)
                invFun := fun v => (v.2⁻¹ * v.1, v.2)
                left_inv := fun u => by ext <;> simp
                right_inv := fun v => by ext <;> simp }, fun u => ?_⟩
      simp [channel]
    · exact absurd rfl hne
  obtain ⟨e, he⟩ := hequiv
  rw [← Equiv.sum_comp e]
  have hterm : ∀ u : Perm n × Perm n, f (channel c₁ (e u)) * g (channel c₂ (e u)) = f u.1 * g u.2 :=
    fun u => by rw [(he u).1, (he u).2]
  simp_rw [hterm, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma sum_pair_channel {n : ℕ} (c : Fin 3) (f : Perm n → ℝ) :
    (∑ u : Perm n × Perm n, f (channel c u)) = (Fintype.card (Perm n) : ℝ) * ∑ σ : Perm n, f σ := by
  let c' : Fin 3 := if c = 0 then 1 else 0
  have hne : c ≠ c' := by fin_cases c <;> decide
  have h := sum_pair_channel_prod c c' hne f (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  linarith

private lemma weight_fits {n : ℕ} (hn : 2 ≤ n) (A : Fin 3 → Square n)
    (hA : ∀ c, Balanced (A c)) :
    Fits feature (rhs A) (weight A) := by
  have hn1 : 1 ≤ n := by omega
  have hNpos : (0 : ℝ) < (Fintype.card (Perm n) : ℝ) := card_perm_pos n
  have hN0 : (Fintype.card (Perm n) : ℝ) ≠ 0 := ne_of_gt hNpos
  have hcard : (Fintype.card (Perm n × Perm n) : ℝ) = (Fintype.card (Perm n) : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, sq]
  have hrow : ∀ c i, ∑ l, PermJoint.center A c i l = 0 := fun c i => by
    simpa [PermJoint.center, PermTensor.center, one_div] using center_balanced_row hn1 (A c) (hA c) i
  have hcol : ∀ c l, ∑ i, PermJoint.center A c i l = 0 := fun c l => by
    simpa [PermJoint.center, PermTensor.center, one_div] using center_balanced_col hn1 (A c) (hA c) l
  constructor
  · unfold weight PermJoint.density
    rw [← Finset.sum_div, hcard]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum0 : (∑ u : Perm n × Perm n, ∑ c : Fin 3, score (PermJoint.center A c) (channel c u)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [sum_pair_channel c (score (PermJoint.center A c)),
        sum_perm_score_eq_zero n hn1 _ (hrow c), mul_zero]
    rw [hsum0, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
    exact div_self (pow_ne_zero 2 hN0)
  · rintro ⟨c₀, i, l⟩
    unfold weight PermJoint.density feature rhs
    dsimp only
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, hcard]
    have hsplit : (∑ u : Perm n × Perm n,
        (1 + ((n : ℝ) - 1) * ∑ c : Fin 3, score (PermJoint.center A c) (channel c u)) *
        (if channel c₀ u i = l then (1 : ℝ) else 0)) =
        (∑ u : Perm n × Perm n, if channel c₀ u i = l then (1 : ℝ) else 0) +
        ((n : ℝ) - 1) * ∑ c : Fin 3,
          ∑ u : Perm n × Perm n,
            (if channel c₀ u i = l then (1 : ℝ) else 0) * score (PermJoint.center A c) (channel c u) := by
      have hterm : ∀ u : Perm n × Perm n,
          (1 + ((n : ℝ) - 1) * ∑ c : Fin 3, score (PermJoint.center A c) (channel c u)) *
          (if channel c₀ u i = l then (1 : ℝ) else 0) =
          (if channel c₀ u i = l then (1 : ℝ) else 0) +
          ((n : ℝ) - 1) * ∑ c : Fin 3,
            (if channel c₀ u i = l then (1 : ℝ) else 0) * score (PermJoint.center A c) (channel c u) := by
        intro u
        rw [add_mul, one_mul, mul_assoc, Finset.sum_mul]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun c _ => mul_comm _ _
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    rw [hsplit]
    have h1 : (∑ u : Perm n × Perm n, if channel c₀ u i = l then (1 : ℝ) else 0) =
        (Fintype.card (Perm n) : ℝ) ^ 2 / (n : ℝ) := by
      rw [sum_pair_channel c₀ (fun σ => if σ i = l then (1 : ℝ) else 0),
        sum_perm_ite n hn1 i l]
      ring
    have h2 : (∑ c : Fin 3, ∑ u : Perm n × Perm n,
        (if channel c₀ u i = l then (1 : ℝ) else 0) * score (PermJoint.center A c) (channel c u)) =
        (Fintype.card (Perm n) : ℝ) ^ 2 / ((n : ℝ) - 1) * PermJoint.center A c₀ i l := by
      rw [Finset.sum_eq_single c₀]
      · have hsimp : (fun σ : Perm n => (if σ i = l then (1 : ℝ) else 0) * score (PermJoint.center A c₀) σ) =
            (fun σ : Perm n => if σ i = l then score (PermJoint.center A c₀) σ else 0) := by
          ext σ; split_ifs <;> simp
        rw [sum_pair_channel c₀ (fun σ => (if σ i = l then (1 : ℝ) else 0) * score (PermJoint.center A c₀) σ),
          hsimp, sum_perm_ite_score n hn _ (hrow c₀) (hcol c₀) i l]
        ring
      · intro c _ hc
        rw [sum_pair_channel_prod c₀ c (Ne.symm hc) (fun σ => if σ i = l then 1 else 0)
            (score (PermJoint.center A c)),
          sum_perm_score_eq_zero n hn1 _ (hrow c), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]
    have hnm1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    unfold PermJoint.center
    field_simp [hN0, hnm1, hn0]
    ring

private lemma weight_two_point {n : ℕ} (hn : 2 ≤ n) (A : Fin 3 → Square n)
    (hA : ∀ c, Balanced (A c)) (i l j b : Fin n) :
    (∑ u : Perm n × Perm n, if u.1 i = l ∧ u.2 j = b then weight A u else 0) =
      canonical (A 0) (A 1) (A 2) i l j b := by
  have hn1 : 1 ≤ n := by omega
  have hN0 : (Fintype.card (Perm n) : ℝ) ≠ 0 := ne_of_gt (card_perm_pos n)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnm1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcard : (Fintype.card (Perm n × Perm n) : ℝ) = (Fintype.card (Perm n) : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, sq]
  have hrow : ∀ c r, ∑ s, PermJoint.center A c r s = 0 := fun c r => by
    simpa [PermJoint.center, PermTensor.center, one_div] using center_balanced_row hn1 (A c) (hA c) r
  have hcol : ∀ c s, ∑ r, PermJoint.center A c r s = 0 := fun c s => by
    simpa [PermJoint.center, PermTensor.center, one_div] using center_balanced_col hn1 (A c) (hA c) s
  have hpull : (∑ u : Perm n × Perm n, if u.1 i = l ∧ u.2 j = b then weight A u else 0) =
      (∑ u : Perm n × Perm n, if u.1 i = l ∧ u.2 j = b then PermJoint.density A u else 0) /
        (Fintype.card (Perm n) : ℝ) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> [simp [weight, sq]; simp]
  rw [hpull]
  have hexpand : ∀ u : Perm n × Perm n, PermJoint.density A u =
      1 + ((n : ℝ) - 1) * score (PermJoint.center A 0) u.1 +
          ((n : ℝ) - 1) * score (PermJoint.center A 1) u.2 +
          ((n : ℝ) - 1) * score (PermJoint.center A 2) (u.2⁻¹ * u.1) := by
    intro u
    unfold PermJoint.density
    rw [Fin.sum_univ_three]
    simp only [channel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    ring
  have hsplit : (∑ u : Perm n × Perm n, if u.1 i = l ∧ u.2 j = b then PermJoint.density A u else 0) =
      (∑ u : Perm n × Perm n, if u.1 i = l ∧ u.2 j = b then (1 : ℝ) else 0) +
      ((n : ℝ) - 1) * (∑ u : Perm n × Perm n, if u.1 i = l ∧ u.2 j = b then score (PermJoint.center A 0) u.1 else 0) +
      ((n : ℝ) - 1) * (∑ u : Perm n × Perm n, if u.1 i = l ∧ u.2 j = b then score (PermJoint.center A 1) u.2 else 0) +
      ((n : ℝ) - 1) * (∑ u : Perm n × Perm n, if u.1 i = l ∧ u.2 j = b then score (PermJoint.center A 2) (u.2⁻¹ * u.1) else 0) := by
    have hterm : ∀ u : Perm n × Perm n,
        (if u.1 i = l ∧ u.2 j = b then PermJoint.density A u else 0) =
        (if u.1 i = l ∧ u.2 j = b then (1 : ℝ) else 0) +
        ((n : ℝ) - 1) * (if u.1 i = l ∧ u.2 j = b then score (PermJoint.center A 0) u.1 else 0) +
        ((n : ℝ) - 1) * (if u.1 i = l ∧ u.2 j = b then score (PermJoint.center A 1) u.2 else 0) +
        ((n : ℝ) - 1) * (if u.1 i = l ∧ u.2 j = b then score (PermJoint.center A 2) (u.2⁻¹ * u.1) else 0) := by
      intro u; split_ifs <;> [exact hexpand u; ring]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit]
  have t0 : (∑ u : Perm n × Perm n, if u.1 i = l ∧ u.2 j = b then (1 : ℝ) else 0) =
      ((Fintype.card (Perm n) : ℝ) / (n : ℝ)) ^ 2 := by
    rw [Fintype.sum_prod_type]
    have : ∀ σ₁ : Perm n, (∑ σ₂ : Perm n, if σ₁ i = l ∧ σ₂ j = b then (1 : ℝ) else 0) =
        (if σ₁ i = l then (1 : ℝ) else 0) * (∑ σ₂ : Perm n, if σ₂ j = b then (1 : ℝ) else 0) := by
      intro σ₁; by_cases h : σ₁ i = l <;> simp [h]
    simp_rw [this, ← Finset.sum_mul, sum_perm_ite n hn1, sq]
  have t1 : (∑ u : Perm n × Perm n, if u.1 i = l ∧ u.2 j = b then score (PermJoint.center A 0) u.1 else 0) =
      ((Fintype.card (Perm n) : ℝ) / ((n : ℝ) - 1) * PermJoint.center A 0 i l) *
        ((Fintype.card (Perm n) : ℝ) / (n : ℝ)) := by
    rw [Fintype.sum_prod_type]
    have : ∀ σ₁ : Perm n, (∑ σ₂ : Perm n, if σ₁ i = l ∧ σ₂ j = b then score (PermJoint.center A 0) σ₁ else 0) =
        (if σ₁ i = l then score (PermJoint.center A 0) σ₁ else 0) *
          (∑ σ₂ : Perm n, if σ₂ j = b then (1 : ℝ) else 0) := by
      intro σ₁
      by_cases h : σ₁ i = l
      · simp only [h, true_and, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ₂ _ => by split_ifs <;> ring
      · simp [h]
    simp_rw [this, ← Finset.sum_mul, sum_perm_ite_score n hn _ (hrow 0) (hcol 0),
      sum_perm_ite n hn1]
  have t2 : (∑ u : Perm n × Perm n, if u.1 i = l ∧ u.2 j = b then score (PermJoint.center A 1) u.2 else 0) =
      ((Fintype.card (Perm n) : ℝ) / (n : ℝ)) *
        ((Fintype.card (Perm n) : ℝ) / ((n : ℝ) - 1) * PermJoint.center A 1 j b) := by
    rw [Fintype.sum_prod_type]
    have : ∀ σ₁ : Perm n, (∑ σ₂ : Perm n, if σ₁ i = l ∧ σ₂ j = b then score (PermJoint.center A 1) σ₂ else 0) =
        (if σ₁ i = l then (1 : ℝ) else 0) *
          (∑ σ₂ : Perm n, if σ₂ j = b then score (PermJoint.center A 1) σ₂ else 0) := by
      intro σ₁; by_cases h : σ₁ i = l <;> simp [h]
    simp_rw [this, ← Finset.sum_mul, sum_perm_ite n hn1,
      sum_perm_ite_score n hn _ (hrow 1) (hcol 1)]
  have t3 : (∑ u : Perm n × Perm n, if u.1 i = l ∧ u.2 j = b then score (PermJoint.center A 2) (u.2⁻¹ * u.1) else 0) =
      (Fintype.card (Perm n) : ℝ) ^ 2 / ((n : ℝ) - 1) ^ 2 *
        PermJoint.center A 2 i j * kernel l b := by
    let e : (Perm n × Perm n) ≃ (Perm n × Perm n) :=
      { toFun := fun v => (v.1 * v.2, v.1)
        invFun := fun u => (u.2, u.2⁻¹ * u.1)
        left_inv := fun v => by ext <;> simp
        right_inv := fun u => by ext <;> simp }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    have hsimp : ∀ τ σ₂ : Perm n,
        (if (σ₂ * τ) i = l ∧ σ₂ j = b then score (PermJoint.center A 2) (σ₂⁻¹ * (σ₂ * τ)) else 0) =
        (if σ₂ (τ i) = l ∧ σ₂ j = b then (1 : ℝ) else 0) * score (PermJoint.center A 2) τ := by
      intro τ σ₂
      simp only [inv_mul_cancel_left, Equiv.Perm.coe_mul, Function.comp_apply]
      split_ifs <;> simp
    change (∑ τ : Perm n, ∑ σ₂ : Perm n,
      if (σ₂ * τ) i = l ∧ σ₂ j = b then score (PermJoint.center A 2) (σ₂⁻¹ * (σ₂ * τ)) else 0) = _
    simp_rw [hsimp, ← Finset.sum_mul]
    by_cases hlb : l = b
    · subst hlb
      have hinner : ∀ τ : Perm n,
          (∑ σ₂ : Perm n, if σ₂ (τ i) = l ∧ σ₂ j = l then (1 : ℝ) else 0) * score (PermJoint.center A 2) τ =
          ((Fintype.card (Perm n) : ℝ) / (n : ℝ)) * (if τ i = j then score (PermJoint.center A 2) τ else 0) := by
        intro τ
        by_cases hτ : τ i = j
        · rw [hτ, if_pos rfl]
          have : ∀ σ₂ : Perm n, (if σ₂ j = l ∧ σ₂ j = l then (1 : ℝ) else 0) = if σ₂ j = l then 1 else 0 :=
            fun σ₂ => by simp
          simp_rw [this, sum_perm_ite n hn1 j l]
        · rw [if_neg hτ, mul_zero]
          have h0 : ∀ σ₂ : Perm n, (if σ₂ (τ i) = l ∧ σ₂ j = l then (1 : ℝ) else 0) = 0 := fun σ₂ => by
            rw [if_neg (fun ⟨h1, h2⟩ => hτ (σ₂.injective (h1.trans h2.symm)))]
          simp [h0]
      simp_rw [hinner, ← Finset.mul_sum, sum_perm_ite_score n hn _ (hrow 2) (hcol 2)]
      unfold kernel
      rw [if_pos rfl]
      field_simp [hN0, hn0, hnm1]
    · have hinner : ∀ τ : Perm n,
          (∑ σ₂ : Perm n, if σ₂ (τ i) = l ∧ σ₂ j = b then (1 : ℝ) else 0) * score (PermJoint.center A 2) τ =
          ((Fintype.card (Perm n) : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
            (if τ i = j then 0 else score (PermJoint.center A 2) τ) := by
        intro τ
        by_cases hτ : τ i = j
        · rw [hτ, if_pos rfl, mul_zero]
          have h0 : ∀ σ₂ : Perm n, (if σ₂ j = l ∧ σ₂ j = b then (1 : ℝ) else 0) = 0 := fun σ₂ => by
            rw [if_neg (fun ⟨h1, h2⟩ => hlb (h1.symm.trans h2))]
          simp [h0]
        · rw [if_neg hτ, sum_perm_ite_two n hn hτ hlb]
      simp_rw [hinner, ← Finset.mul_sum]
      have hcompl : (∑ τ : Perm n, if τ i = j then 0 else score (PermJoint.center A 2) τ) =
          -((Fintype.card (Perm n) : ℝ) / ((n : ℝ) - 1) * PermJoint.center A 2 i j) := by
        have hsum : (∑ τ : Perm n, if τ i = j then 0 else score (PermJoint.center A 2) τ) +
            (∑ τ : Perm n, if τ i = j then score (PermJoint.center A 2) τ else 0) =
            ∑ τ : Perm n, score (PermJoint.center A 2) τ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
        rw [sum_perm_ite_score n hn _ (hrow 2) (hcol 2),
          sum_perm_score_eq_zero n hn1 _ (hrow 2)] at hsum
        linarith
      rw [hcompl]
      unfold kernel
      rw [if_neg hlb]
      field_simp [hN0, hn0, hnm1]
      ring
  rw [t0, t1, t2, t3]
  unfold canonical PermTensor.center PermJoint.center
  field_simp [hN0, hn0, hnm1]

private lemma weight_min_l2 {n : ℕ} (hn : 2 ≤ n) (A : Fin 3 → Square n)
    (hA : ∀ c, Balanced (A c)) (p : Perm n × Perm n → ℝ) (hp : Fits feature (rhs A) p) :
    (∑ u, weight A u ^ 2) ≤ ∑ u, p u ^ 2 ∧ ((∑ u, weight A u ^ 2) = ∑ u, p u ^ 2 ↔ p = weight A) := by
  have hw : Fits feature (rhs A) (weight A) := weight_fits hn A hA
  let d : Perm n × Perm n → ℝ := fun u => p u - weight A u
  have hd_sum : (∑ u, d u) = 0 := by
    simp only [d, Finset.sum_sub_distrib, hp.1, hw.1, sub_self]
  have hd_feat : ∀ s : Ind n, (∑ u, d u * feature u s) = 0 := fun s => by
    have : ∀ u, d u * feature u s = p u * feature u s - weight A u * feature u s := fun u => by
      dsimp [d]; ring
    simp_rw [this, Finset.sum_sub_distrib, hp.2 s, hw.2 s, sub_self]
  have horth : (∑ u, weight A u * d u) = 0 := by
    have hcard : (Fintype.card (Perm n × Perm n) : ℝ) ≠ 0 := by
      rw [Fintype.card_prod, Nat.cast_mul]
      exact mul_ne_zero (ne_of_gt (card_perm_pos n)) (ne_of_gt (card_perm_pos n))
    have hterm : ∀ u, weight A u * d u =
        (d u + ((n : ℝ) - 1) * ∑ c : Fin 3, ∑ i : Fin n, ∑ l : Fin n,
          PermJoint.center A c i l * (d u * feature u (c, i, l))) /
        (Fintype.card (Perm n × Perm n) : ℝ) := by
      intro u
      unfold weight PermJoint.density score
      rw [div_mul_eq_mul_div]
      congr 1
      have hsc : ∀ c : Fin 3, (∑ i : Fin n, PermJoint.center A c i (channel c u i)) * d u =
          ∑ i : Fin n, ∑ l : Fin n, PermJoint.center A c i l * (d u * feature u (c, i, l)) := by
        intro c
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single (channel c u i)]
        · simp [feature]
        · intro l _ hl; simp [feature, Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [add_mul, one_mul, mul_assoc, Finset.sum_mul]
      simp_rw [hsc]
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hd_sum, zero_add]
    have h0 : (∑ u : Perm n × Perm n, ∑ c : Fin 3, ∑ i : Fin n, ∑ l : Fin n,
        PermJoint.center A c i l * (d u * feature u (c, i, l))) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [← Finset.mul_sum, hd_feat (c, i, l), mul_zero]
    rw [h0, mul_zero, zero_div]
  have hpyth : (∑ u, p u ^ 2) = (∑ u, weight A u ^ 2) + ∑ u, d u ^ 2 := by
    have hterm : ∀ u, p u ^ 2 = weight A u ^ 2 + d u ^ 2 + 2 * (weight A u * d u) := fun u => by
      dsimp [d]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [horth, mul_zero, add_zero]
  have hd_nonneg : 0 ≤ ∑ u, d u ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hd0 : (∑ u, d u ^ 2) = 0 := by linarith
    funext u
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hd0 u (Finset.mem_univ u)
    have hdu : d u = 0 := sq_eq_zero_iff.mp hsq
    dsimp [d] at hdu
    linarith
  · intro heq; subst heq; rfl

private lemma part1 (n : ℕ) (hn : 2 ≤ n) (A : Fin 3 → Square n) (hA : ∀ c, Balanced (A c)) :
    let Q := canonical (A 0) (A 1) (A 2)
    HasMargins (A 0) (A 1) (A 2) Q ∧
    (∀ U, HasMargins (A 0) (A 1) (A 2) U → energy Q ≤ energy U ∧ (energy U = energy Q ↔ U = Q)) ∧
    Fits feature (rhs A) (weight A) ∧
    (∀ i l j b, (∑ u : Perm n × Perm n, if u.1 i = l ∧ u.2 j = b then weight A u else 0) = Q i l j b) ∧
    (∀ p, Fits feature (rhs A) p →
      (∑ u, weight A u ^ 2) ≤ ∑ u, p u ^ 2 ∧ ((∑ u, weight A u ^ 2) = ∑ u, p u ^ 2 ↔ p = weight A)) ∧
    (∀ ε : ℝ, ((n : ℝ) - 1) * 3 * n * ε < 1 → (∀ c i l, -ε ≤ PermJoint.center A c i l) →
      ∀ u, 0 < weight A u) ∧
    (∀ ε : ℝ, Balanced (thin n ε) ∧
      PermJoint.density (fun _ => thin n ε) ((1, 1) : Perm n × Perm n) = 1 - ((n : ℝ) - 1) * 3 * n * ε) := by
  intro Q
  refine ⟨canonical_hasMargins hn (A 0) (A 1) (A 2) (hA 0) (hA 1) (hA 2),
    energy_min_canonical hn (A 0) (A 1) (A 2) (hA 0) (hA 1) (hA 2),
    weight_fits hn A hA,
    weight_two_point hn A hA,
    weight_min_l2 hn A hA,
    ?_, ?_⟩
  · intro ε hε hlow u
    unfold weight
    refine div_pos ?_ (by
      rw [Fintype.card_prod, Nat.cast_mul]
      exact mul_pos (card_perm_pos n) (card_perm_pos n))
    unfold PermJoint.density
    have hsc : ∀ c : Fin 3, -(n : ℝ) * ε ≤ score (PermJoint.center A c) (channel c u) := fun c => by
      unfold score
      calc -(n : ℝ) * ε = ∑ _i : Fin n, (-ε) := by
            simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin n, PermJoint.center A c i (channel c u i) :=
            Finset.sum_le_sum fun i _ => hlow c i _
    have hsum : -3 * (n : ℝ) * ε ≤ ∑ c : Fin 3, score (PermJoint.center A c) (channel c u) := by
      rw [Fin.sum_univ_three]
      linarith [hsc 0, hsc 1, hsc 2]
    have hnm1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    nlinarith
  · intro ε
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hnm1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    constructor
    · constructor
      · intro i
        unfold thin
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]
        field_simp [hn0, hnm1]
        ring
      · intro l
        unfold thin
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.sum_ite_eq', if_pos (Finset.mem_univ l)]
        field_simp [hn0, hnm1]
        ring
    · unfold PermJoint.density score PermJoint.center thin
      have hch : ∀ c : Fin 3, channel c ((1, 1) : Perm n × Perm n) = 1 := by
        intro c; fin_cases c <;> simp [channel]
      simp only [hch, Equiv.Perm.one_apply, ↓reduceIte]
      have hterm : (1 / (n : ℝ) + ε / ((n : ℝ) - 1) - (ε + ε / ((n : ℝ) - 1)) - 1 / (n : ℝ)) = -ε := by ring
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

private lemma part2 {Ω J : Type*} [Fintype Ω] (D : Ω → J → ℝ) (b : J → ℝ)
    (hfeas : ∃ p, Law D b p) :
    (∃ x z t, Lift D b x z t ∧
      (∀ w, (z w = 1 ↔ viable D b w) ∧ (z w = 0 ↔ ¬ viable D b w)) ∧
      ∀ x' z' t', Lift D b x' z' t' → ∀ w, z' w ≤ z w) ∧
    (∀ x z t, Lift D b x z t →
      (∀ x' z' t', Lift D b x' z' t' → (∑ w, z' w) ≤ ∑ w, z w) →
      Law D b (fun w => x w / t) ∧
        ∀ w, (0 < x w / t ↔ viable D b w) ∧ (z w = 1 ↔ viable D b w)) := by
  classical
  have hlaw_of_lift : ∀ x z t, Lift D b x z t → Law D b (fun w => x w / t) := by
    rintro x z t ⟨ht, hsum, hfit, hbound⟩
    have htpos : 0 < t := by linarith
    refine ⟨fun w => div_nonneg (le_trans (hbound w).1 (hbound w).2.2) (le_of_lt htpos), ?_, ?_⟩
    · rw [← Finset.sum_div, hsum, div_self (ne_of_gt htpos)]
    · intro j
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, hfit j]
      exact mul_div_cancel_left₀ (b j) (ne_of_gt htpos)
  let S : Finset Ω := Finset.univ.filter (fun w => viable D b w)
  have hS_ne : S.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hfeas
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hp0 : ∀ w, p₀ w = 0 := fun w => by
      have hnv : ¬ viable D b w := by
        intro hv
        have : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hv⟩
        rw [hne] at this
        exact Finset.notMem_empty w this
      have hle : p₀ w ≤ 0 := not_lt.mp fun hpos => hnv ⟨p₀, hp₀, hpos⟩
      linarith [hp₀.1 w]
    have h1 := hp₀.2.1
    simp_rw [hp0, Finset.sum_const_zero] at h1
    norm_num at h1
  let pw : ∀ w : Ω, Ω → ℝ := fun w =>
    if hv : viable D b w then Classical.choose hv else Classical.choose hfeas
  have hpw_law : ∀ w, Law D b (pw w) := fun w => by
    dsimp [pw]
    split_ifs with hv
    · exact (Classical.choose_spec hv).1
    · exact Classical.choose_spec hfeas
  have hpw_pos : ∀ w ∈ S, 0 < pw w w := fun w hw => by
    have hv : viable D b w := (Finset.mem_filter.mp hw).2
    dsimp [pw]
    rw [dif_pos hv]
    exact (Classical.choose_spec hv).2
  let pstar : Ω → ℝ := fun w => (∑ v ∈ S, pw v w) / (S.card : ℝ)
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_ne.card_pos
  have hpstar_law : Law D b pstar := by
    refine ⟨fun w => div_nonneg (Finset.sum_nonneg fun v _ => (hpw_law v).1 w) (le_of_lt hScard_pos), ?_, ?_⟩
    · simp_rw [pstar, ← Finset.sum_div]
      rw [Finset.sum_comm]
      have h1 : ∀ v ∈ S, ∑ w : Ω, pw v w = 1 := fun v _ => (hpw_law v).2.1
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
        div_self (ne_of_gt hScard_pos)]
    · intro j
      simp_rw [pstar, div_mul_eq_mul_div, ← Finset.sum_div]
      have hswap : (∑ w : Ω, (∑ v ∈ S, pw v w) * D w j) =
          ∑ v ∈ S, ∑ w : Ω, pw v w * D w j := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
      rw [hswap]
      have h1 : ∀ v ∈ S, ∑ w : Ω, pw v w * D w j = b j := fun v _ => (hpw_law v).2.2 j
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel_left₀ (b j) (ne_of_gt hScard_pos)]
  have hpstar_pos : ∀ w ∈ S, 0 < pstar w := fun w hw => by
    refine div_pos ?_ hScard_pos
    exact Finset.sum_pos' (fun v _ => (hpw_law v).1 w) ⟨w, hw, hpw_pos w hw⟩
  let t0 : ℝ := max 1 (∑ w ∈ S, (pstar w)⁻¹)
  let x0 : Ω → ℝ := fun w => t0 * pstar w
  let z0 : Ω → ℝ := fun w => if viable D b w then 1 else 0
  have ht0_ge1 : 1 ≤ t0 := le_max_left _ _
  have hlift0 : Lift D b x0 z0 t0 := by
    refine ⟨ht0_ge1, ?_, ?_, ?_⟩
    · simp_rw [x0, ← Finset.mul_sum, hpstar_law.2.1, mul_one]
    · intro j
      simp_rw [x0, mul_assoc, ← Finset.mul_sum, hpstar_law.2.2 j]
    · intro w
      by_cases hv : viable D b w
      · have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hv⟩
        have hpos := hpstar_pos w hwS
        have hinv_le : (pstar w)⁻¹ ≤ t0 :=
          le_trans (Finset.single_le_sum (fun v hv' => inv_nonneg.mpr (le_of_lt (hpstar_pos v hv'))) hwS)
            (le_max_right _ _)
        refine ⟨by simp [z0, hv], by simp [z0, hv], ?_⟩
        simp only [z0, hv, ↓reduceIte, x0]
        have := mul_le_mul_of_nonneg_right hinv_le (le_of_lt hpos)
        rwa [inv_mul_cancel₀ (ne_of_gt hpos)] at this
      · refine ⟨by simp [z0, hv], by simp [z0, hv], ?_⟩
        simp only [z0, hv, ↓reduceIte, x0]
        exact mul_nonneg (by linarith) (hpstar_law.1 w)
  have hdom : ∀ x' z' t', Lift D b x' z' t' → ∀ w, z' w ≤ z0 w := by
    intro x' z' t' hl' w
    by_cases hv : viable D b w
    · simp only [z0, hv, ↓reduceIte]; exact (hl'.2.2.2 w).2.1
    · simp only [z0, hv, ↓reduceIte]
      by_contra hpos
      push Not at hpos
      have hlaw' := hlaw_of_lift x' z' t' hl'
      have ht' : 0 < t' := by linarith [hl'.1]
      have hx' : 0 < x' w / t' := div_pos (lt_of_lt_of_le hpos (hl'.2.2.2 w).2.2) ht'
      exact hv ⟨fun u => x' u / t', hlaw', hx'⟩
  constructor
  · refine ⟨x0, z0, t0, hlift0, ?_, hdom⟩
    intro w
    by_cases hv : viable D b w <;> simp [z0, hv]
  · intro x z t hlift hmax
    have hlaw := hlaw_of_lift x z t hlift
    refine ⟨hlaw, fun w => ?_⟩
    have hle : ∀ u, z u ≤ z0 u := hdom x z t hlift
    have hsum_le : (∑ u, z0 u) ≤ ∑ u, z u := hmax x0 z0 t0 hlift0
    have hzeq : ∀ u, z u = z0 u := by
      have hdiff0 : (∑ u, (z0 u - z u)) = 0 := by
        rw [Finset.sum_sub_distrib]
        have hsum_ge : (∑ u, z u) ≤ ∑ u, z0 u := Finset.sum_le_sum fun u _ => hle u
        linarith
      intro u
      have hu := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => sub_nonneg.mpr (hle v))).mp hdiff0 u
        (Finset.mem_univ u)
      linarith
    have hzw : z w = 1 ↔ viable D b w := by
      rw [hzeq w]; by_cases hv : viable D b w <;> simp [z0, hv]
    refine ⟨?_, hzw⟩
    constructor
    · intro hpos; exact ⟨fun u => x u / t, hlaw, hpos⟩
    · intro hv
      have h1 : z w = 1 := hzw.mpr hv
      have hx1 : 1 ≤ x w := by linarith [(hlift.2.2.2 w).2.2]
      exact div_pos (by linarith) (by linarith [hlift.1])

private lemma part3 (v n : ℕ) (hn : 2 ≤ n) (S : Finset (PermNetwork.Edge v))
    (H : PermNetwork.Edge v → Square n)
    (hrow : ∀ e ∈ S, ∀ i, ∑ l, H e i l = 0)
    (hcol : ∀ e ∈ S, ∀ l, ∑ i, H e i l = 0) :
    mean (PermNetwork.density S H) = 1 ∧
    (∀ e ∈ S, ∀ i l, mean (fun g : Fin v → Perm n =>
      if (PermNetwork.relative g e) i = l then PermNetwork.density S H g else 0) =
      1 / (n : ℝ) + H e i l) ∧
    (∀ δ : PermNetwork.Edge v → ℝ, (∀ e ∈ S, ∀ i l, -δ e ≤ H e i l) →
      (n : ℝ) * ((n : ℝ) - 1) * (∑ e ∈ S, δ e) < 1 → ∀ g, 0 < PermNetwork.density S H g) := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnm1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin v → Perm n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin v → Perm n)
  have hcard_ne : (Fintype.card (Fin v → Perm n) : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hN0 : (Fintype.card (Perm n) : ℝ) ≠ 0 := ne_of_gt (card_perm_pos n)
  -- Helper: average of f (relative g e) equals mean of f over Perm n
  have hsingle : ∀ (e : PermNetwork.Edge v) (f : Perm n → ℝ),
      mean (fun g : Fin v → Perm n => f (PermNetwork.relative g e)) = mean f := by
    intro e f
    have hne_v : e.1.1 ≠ e.1.2 := ne_of_lt e.2
    -- Averaging over shifting g e.1.1 ↦ g e.1.1 * τ (while fixing all other vertices)
    have hshift : ∀ τ : Perm n,
        (∑ g : Fin v → Perm n, f (PermNetwork.relative g e)) =
          ∑ g : Fin v → Perm n, f (PermNetwork.relative g e * τ) := by
      intro τ
      let φ : (Fin v → Perm n) ≃ (Fin v → Perm n) :=
        { toFun := fun g w => if w = e.1.1 then g w * τ else g w
          invFun := fun g w => if w = e.1.1 then g w * τ⁻¹ else g w
          left_inv := fun g => by funext w; dsimp only; split_ifs <;> simp
          right_inv := fun g => by funext w; dsimp only; split_ifs <;> simp }
      rw [← Equiv.sum_comp φ]
      refine Finset.sum_congr rfl fun g _ => ?_
      congr 1
      unfold PermNetwork.relative
      simp only [φ, Equiv.coe_fn_mk, ↓reduceIte, if_neg hne_v.symm, mul_assoc]
    have hsum : (Fintype.card (Perm n) : ℝ) * (∑ g : Fin v → Perm n, f (PermNetwork.relative g e)) =
        (Fintype.card (Fin v → Perm n) : ℝ) * (∑ σ : Perm n, f σ) := by
      calc (Fintype.card (Perm n) : ℝ) * (∑ g : Fin v → Perm n, f (PermNetwork.relative g e))
          = ∑ τ : Perm n, ∑ g : Fin v → Perm n, f (PermNetwork.relative g e * τ) := by
            simp_rw [← hshift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ∑ g : Fin v → Perm n, ∑ τ : Perm n, f (PermNetwork.relative g e * τ) := Finset.sum_comm
        _ = ∑ g : Fin v → Perm n, ∑ σ : Perm n, f σ := by
            refine Finset.sum_congr rfl fun g _ => ?_
            exact Equiv.sum_comp (Equiv.mulLeft (PermNetwork.relative g e)) f
        _ = (Fintype.card (Fin v → Perm n) : ℝ) * (∑ σ : Perm n, f σ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold mean
    field_simp [hcard_ne, hN0]
    linarith
  -- Helper: for distinct edges e₁ ≠ e₂, f (relative g e₁) and h (relative g e₂) are independent
  have hindep : ∀ (e₁ e₂ : PermNetwork.Edge v), e₁ ≠ e₂ →
      ∀ (f h : Perm n → ℝ), (∑ σ : Perm n, h σ) = 0 →
        (∑ g : Fin v → Perm n, f (PermNetwork.relative g e₁) * h (PermNetwork.relative g e₂)) = 0 := by
    intro e₁ e₂ hne f h hh0
    have hv_ex : ∃ u : Fin v, (u = e₂.1.1 ∨ u = e₂.1.2) ∧ u ≠ e₁.1.1 ∧ u ≠ e₁.1.2 := by
      by_contra hall
      push Not at hall
      have h1 : e₂.1.1 = e₁.1.1 ∨ e₂.1.1 = e₁.1.2 := by
        by_contra hc; push Not at hc; exact hc.2 (hall e₂.1.1 (Or.inl rfl) hc.1)
      have h2 : e₂.1.2 = e₁.1.1 ∨ e₂.1.2 = e₁.1.2 := by
        by_contra hc; push Not at hc; exact hc.2 (hall e₂.1.2 (Or.inr rfl) hc.1)
      have hlt1 := e₁.2
      have hlt2 := e₂.2
      have heq : e₁.1 = e₂.1 := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exfalso; rw [h1, h2] at hlt2; exact lt_irrefl _ hlt2
        · exact Prod.ext h1.symm h2.symm
        · exfalso; rw [h1, h2] at hlt2; exact lt_asymm hlt1 hlt2
        · exfalso; rw [h1, h2] at hlt2; exact lt_irrefl _ hlt2
      exact hne (Subtype.ext heq)
    obtain ⟨u, hu2, hu1a, hu1b⟩ := hv_ex
    have hshift : ∀ τ : Perm n,
        (∑ g : Fin v → Perm n, f (PermNetwork.relative g e₁) * h (PermNetwork.relative g e₂)) =
          ∑ g : Fin v → Perm n, f (PermNetwork.relative g e₁) *
            h (if u = e₂.1.1 then PermNetwork.relative g e₂ * τ else τ⁻¹ * PermNetwork.relative g e₂) := by
      intro τ
      let φ : (Fin v → Perm n) ≃ (Fin v → Perm n) :=
        { toFun := fun g w => if w = u then g w * τ else g w
          invFun := fun g w => if w = u then g w * τ⁻¹ else g w
          left_inv := fun g => by funext w; dsimp only; split_ifs <;> simp
          right_inv := fun g => by funext w; dsimp only; split_ifs <;> simp }
      rw [← Equiv.sum_comp φ]
      refine Finset.sum_congr rfl fun g _ => ?_
      have he1 : PermNetwork.relative (φ g) e₁ = PermNetwork.relative g e₁ := by
        unfold PermNetwork.relative
        simp only [φ, Equiv.coe_fn_mk, if_neg hu1a.symm, if_neg hu1b.symm]
      rw [he1]
      congr 2
      unfold PermNetwork.relative
      rcases hu2 with rfl | rfl
      · have hne2 : e₂.1.2 ≠ e₂.1.1 := ne_of_gt e₂.2
        simp only [φ, Equiv.coe_fn_mk, ↓reduceIte, if_neg hne2, mul_assoc]
      · have hne2 : e₂.1.1 ≠ e₂.1.2 := ne_of_lt e₂.2
        simp only [φ, Equiv.coe_fn_mk, if_neg hne2, if_neg hne2.symm, ↓reduceIte, mul_inv_rev, mul_assoc]
    have htot : (Fintype.card (Perm n) : ℝ) *
        (∑ g : Fin v → Perm n, f (PermNetwork.relative g e₁) * h (PermNetwork.relative g e₂)) = 0 := by
      calc _ = ∑ τ : Perm n, ∑ g : Fin v → Perm n,
              f (PermNetwork.relative g e₁) *
                h (if u = e₂.1.1 then PermNetwork.relative g e₂ * τ else τ⁻¹ * PermNetwork.relative g e₂) := by
              simp_rw [← hshift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ∑ g : Fin v → Perm n, f (PermNetwork.relative g e₁) *
              ∑ τ : Perm n, h (if u = e₂.1.1 then PermNetwork.relative g e₂ * τ else τ⁻¹ * PermNetwork.relative g e₂) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm
        _ = 0 := by
              refine Finset.sum_eq_zero fun g _ => ?_
              have hinner : (∑ τ : Perm n,
                  h (if u = e₂.1.1 then PermNetwork.relative g e₂ * τ else τ⁻¹ * PermNetwork.relative g e₂)) = 0 := by
                split_ifs
                · exact (Equiv.sum_comp (Equiv.mulLeft (PermNetwork.relative g e₂)) h).trans hh0
                · let eτ : Perm n ≃ Perm n := (Equiv.inv (Perm n)).trans (Equiv.mulRight (PermNetwork.relative g e₂))
                  exact (Equiv.sum_comp eτ h).trans hh0
              rw [hinner, mul_zero]
    exact (mul_eq_zero.mp htot).resolve_left hN0
  refine ⟨?_, ?_, ?_⟩
  · -- mean (density S H) = 1
    unfold mean PermNetwork.density
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h0 : (∑ g : Fin v → Perm n, ∑ e ∈ S, score (H e) (PermNetwork.relative g e)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e he => ?_
      have hm := hsingle e (score (H e))
      unfold mean at hm
      rw [sum_perm_score_eq_zero n hn1 (H e) (hrow e he), zero_div] at hm
      exact (div_eq_zero_iff.mp hm).resolve_right hcard_ne
    rw [h0, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      div_self hcard_ne]
  · -- edge marginal
    intro e₀ he₀ i l
    unfold mean PermNetwork.density
    have hterm : ∀ g : Fin v → Perm n,
        (if PermNetwork.relative g e₀ i = l then
          1 + ((n : ℝ) - 1) * ∑ e ∈ S, score (H e) (PermNetwork.relative g e) else 0) =
        (if PermNetwork.relative g e₀ i = l then (1 : ℝ) else 0) +
        ((n : ℝ) - 1) * ∑ e ∈ S,
          (if PermNetwork.relative g e₀ i = l then (1 : ℝ) else 0) * score (H e) (PermNetwork.relative g e) := by
      intro g
      split_ifs with hg
      · simp_rw [one_mul]
      · simp
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : (∑ g : Fin v → Perm n, if PermNetwork.relative g e₀ i = l then (1 : ℝ) else 0) /
        (Fintype.card (Fin v → Perm n) : ℝ) = 1 / (n : ℝ) := by
      change mean (fun g : Fin v → Perm n => if PermNetwork.relative g e₀ i = l then (1 : ℝ) else 0) = _
      rw [hsingle e₀ (fun σ => if σ i = l then (1 : ℝ) else 0)]
      unfold mean
      rw [sum_perm_ite n hn1 i l]
      field_simp [hN0, hn0]
    have h2 : (∑ g : Fin v → Perm n, ∑ e ∈ S,
        (if PermNetwork.relative g e₀ i = l then (1 : ℝ) else 0) * score (H e) (PermNetwork.relative g e)) /
        (Fintype.card (Fin v → Perm n) : ℝ) = H e₀ i l / ((n : ℝ) - 1) := by
      rw [Finset.sum_comm, Finset.sum_eq_single e₀]
      · change mean (fun g : Fin v → Perm n => (if PermNetwork.relative g e₀ i = l then (1 : ℝ) else 0) *
            score (H e₀) (PermNetwork.relative g e₀)) = _
        rw [hsingle e₀ (fun σ => (if σ i = l then (1 : ℝ) else 0) * score (H e₀) σ)]
        unfold mean
        have hsimp : (fun σ : Perm n => (if σ i = l then (1 : ℝ) else 0) * score (H e₀) σ) =
            fun σ => if σ i = l then score (H e₀) σ else 0 := by ext σ; split_ifs <;> simp
        rw [hsimp, sum_perm_ite_score n hn (H e₀) (hrow e₀ he₀) (hcol e₀ he₀) i l]
        field_simp [hN0, hnm1]
      · intro e he hne
        exact hindep e₀ e (Ne.symm hne) (fun σ => if σ i = l then 1 else 0) (score (H e))
          (sum_perm_score_eq_zero n hn1 (H e) (hrow e he))
      · intro h; exact absurd he₀ h
    have h2' : (∑ g : Fin v → Perm n,
        (if PermNetwork.relative g e₀ i = l then (1 : ℝ) else 0) *
          ∑ e ∈ S, score (H e) (PermNetwork.relative g e)) /
        (Fintype.card (Fin v → Perm n) : ℝ) = H e₀ i l / ((n : ℝ) - 1) := by
      simp_rw [Finset.mul_sum]
      exact h2
    rw [add_div, mul_div_assoc, h1, h2']
    field_simp [hnm1]
  · -- positivity
    intro δ hδ hbound g
    unfold PermNetwork.density
    have hsc : ∀ e ∈ S, -(n : ℝ) * δ e ≤ score (H e) (PermNetwork.relative g e) := fun e he => by
      unfold score
      calc -(n : ℝ) * δ e = ∑ _i : Fin n, (-δ e) := by
            simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin n, H e i (PermNetwork.relative g e i) :=
            Finset.sum_le_sum fun i _ => hδ e he i _
    have hsum : -(n : ℝ) * (∑ e ∈ S, δ e) ≤ ∑ e ∈ S, score (H e) (PermNetwork.relative g e) := by
      calc -(n : ℝ) * (∑ e ∈ S, δ e) = ∑ e ∈ S, (-(n : ℝ) * δ e) := by rw [Finset.mul_sum]
        _ ≤ ∑ e ∈ S, score (H e) (PermNetwork.relative g e) := Finset.sum_le_sum hsc
    have hnm1_nonneg : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    nlinarith

private theorem main_proof : type_of% @OMA.S_mo_423090.main :=
  ⟨fun n hn A hA => part1 n hn A hA,
   fun _ A hfeas => part2 feature (rhs A) hfeas,
   fun v n hn S H hrow hcol => part3 v n hn S H hrow hcol⟩

end OMA.S_mo_423090_Proof

theorem OMA.solution : type_of% @OMA.S_mo_423090.main :=
  OMA.S_mo_423090_Proof.main_proof
