import OMAStatements.S_mo_423090

-- Problem: A system of linear equations with way too many unknowns
-- Upstream: formal-conjectures statements/mo-423090.lean:0 (declaration OMA.S_mo_423090.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Finset OMA.S_mo_423090 OMA.S_mo_423090.PermEntries OMA.S_mo_423090.PermTensor
open OMA.S_mo_423090.PermJoint OMA.S_mo_423090.PermSupport OMA.S_mo_423090.PermModel

namespace Mo423090Proof

section MeanHelpers

private lemma mean_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    mean (fun _ : α => c) = c := by
  unfold mean
  have hc : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

private lemma mean_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    mean (fun a => f a + g a) = mean f + mean g := by
  unfold mean
  rw [Finset.sum_add_distrib, add_div]

private lemma mean_mul_left {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    mean (fun a => c * f a) = c * mean f := by
  unfold mean
  rw [← Finset.mul_sum, mul_div_assoc]

private lemma mean_sum {α ι : Type*} [Fintype α] (s : Finset ι) (f : ι → α → ℝ) :
    mean (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, mean (f i) := by
  unfold mean
  rw [Finset.sum_comm, Finset.sum_div]

private lemma mean_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    mean (fun a => f (e a)) = mean f := by
  unfold mean
  rw [Fintype.sum_equiv e (fun a => f (e a)) f (fun _ => rfl), Fintype.card_congr e]

private lemma mean_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    mean f = mean (fun a => mean (fun b => f (a, b))) := by
  unfold mean
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm]

private lemma mean_prod_mul {α β : Type*} [Fintype α] [Fintype β] (f : α → ℝ) (g : β → ℝ) :
    mean (fun p : α × β => f p.1 * g p.2) = mean f * mean g := by
  rw [mean_prod]
  have h : (fun a => mean (fun b => f a * g b)) = (fun a => f a * mean g) := by
    funext a
    exact mean_mul_left (f a) g
  rw [h]
  unfold mean
  rw [← Finset.sum_mul, mul_div_right_comm]

end MeanHelpers

section PermMeans

private lemma perm_mean_eq_const {n : ℕ} (i₁ l₁ i₂ l₂ : Fin n) :
    mean (fun σ : Perm n => if σ i₁ = l₁ then (1 : ℝ) else 0) =
      mean (fun σ : Perm n => if σ i₂ = l₂ then (1 : ℝ) else 0) := by
  let e : Perm n ≃ Perm n :=
    (Equiv.mulRight (Equiv.swap i₁ i₂)).trans (Equiv.mulLeft (Equiv.swap l₁ l₂))
  conv_rhs => rw [← mean_equiv e]
  congr 1
  funext σ
  have hiff : (e σ) i₂ = l₂ ↔ σ i₁ = l₁ := by
    change Equiv.swap l₁ l₂ (σ (Equiv.swap i₁ i₂ i₂)) = l₂ ↔ σ i₁ = l₁
    rw [Equiv.swap_apply_right]
    constructor
    · intro h
      have h' := congrArg (Equiv.swap l₁ l₂) h
      simpa [Equiv.swap_apply_right] using h'
    · intro h
      rw [h, Equiv.swap_apply_left]
  exact if_congr hiff.symm rfl rfl

private lemma perm_mean_eq {n : ℕ} (hn : 1 ≤ n) (i l : Fin n) :
    mean (fun σ : Perm n => if σ i = l then (1 : ℝ) else 0) = 1 / (n : ℝ) := by
  have hsum : ∑ l' : Fin n, mean (fun σ : Perm n => if σ i = l' then (1 : ℝ) else 0) = 1 := by
    rw [← mean_sum]
    have h1 : (fun σ : Perm n => ∑ l' : Fin n, if σ i = l' then (1 : ℝ) else 0) = fun _ => 1 := by
      funext σ
      simp
    rw [h1]
    exact mean_const 1
  have heq : ∑ l' : Fin n, mean (fun σ : Perm n => if σ i = l' then (1 : ℝ) else 0) =
      (n : ℝ) * mean (fun σ : Perm n => if σ i = l then (1 : ℝ) else 0) := by
    calc ∑ l' : Fin n, mean (fun σ : Perm n => if σ i = l' then (1 : ℝ) else 0)
        = ∑ _l' : Fin n, mean (fun σ : Perm n => if σ i = l then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun l' _ => perm_mean_eq_const i l' i l
      _ = (n : ℝ) * mean (fun σ : Perm n => if σ i = l then (1 : ℝ) else 0) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [heq] at hsum
  field_simp
  linarith

private lemma exists_perm_pair {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ π : Perm n, π a = c ∧ π b = d := by
  let π₁ : Perm n := Equiv.swap a c
  have h1 : π₁ a = c := Equiv.swap_apply_left a c
  have hbc : π₁ b ≠ c := by
    intro h
    exact hab (π₁.injective (h1.trans h.symm))
  let π₂ : Perm n := Equiv.swap (π₁ b) d
  refine ⟨π₂ * π₁, ?_, ?_⟩
  · change π₂ (π₁ a) = c
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne hbc.symm hcd
  · change π₂ (π₁ b) = d
    exact Equiv.swap_apply_left (π₁ b) d

private lemma perm_mean_eq_two_const {n : ℕ} {i₁ i₂ l₁ l₂ i₁' i₂' l₁' l₂' : Fin n}
    (hi : i₁ ≠ i₂) (hl : l₁ ≠ l₂) (hi' : i₁' ≠ i₂') (hl' : l₁' ≠ l₂') :
    mean (fun σ : Perm n => if σ i₁ = l₁ ∧ σ i₂ = l₂ then (1 : ℝ) else 0) =
      mean (fun σ : Perm n => if σ i₁' = l₁' ∧ σ i₂' = l₂' then (1 : ℝ) else 0) := by
  rcases exists_perm_pair hi' hi with ⟨πR, hR1, hR2⟩
  rcases exists_perm_pair hl hl' with ⟨πL, hL1, hL2⟩
  let e : Perm n ≃ Perm n := (Equiv.mulRight πR).trans (Equiv.mulLeft πL)
  conv_rhs => rw [← mean_equiv e]
  congr 1
  funext σ
  have hiff : ((e σ) i₁' = l₁' ∧ (e σ) i₂' = l₂') ↔ (σ i₁ = l₁ ∧ σ i₂ = l₂) := by
    change (πL (σ (πR i₁')) = l₁' ∧ πL (σ (πR i₂')) = l₂') ↔ (σ i₁ = l₁ ∧ σ i₂ = l₂)
    rw [hR1, hR2]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨πL.injective (h1.trans hL1.symm), πL.injective (h2.trans hL2.symm)⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2, hL1, hL2]
      exact ⟨rfl, rfl⟩
  exact if_congr hiff.symm rfl rfl

private lemma perm_mean_eq_two {n : ℕ} (hn : 2 ≤ n) {i₁ i₂ l₁ l₂ : Fin n}
    (hi : i₁ ≠ i₂) (hl : l₁ ≠ l₂) :
    mean (fun σ : Perm n => if σ i₁ = l₁ ∧ σ i₂ = l₂ then (1 : ℝ) else 0) =
      1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hsum :
      ∑ l₁' : Fin n, ∑ l₂' ∈ Finset.univ.erase l₁',
        mean (fun σ : Perm n => if σ i₁ = l₁' ∧ σ i₂ = l₂' then (1 : ℝ) else 0) = 1 := by
    have hinner : ∀ l₁' : Fin n,
        ∑ l₂' ∈ Finset.univ.erase l₁',
          mean (fun σ : Perm n => if σ i₁ = l₁' ∧ σ i₂ = l₂' then (1 : ℝ) else 0) =
        mean (fun σ : Perm n => ∑ l₂' ∈ Finset.univ.erase l₁',
          if σ i₁ = l₁' ∧ σ i₂ = l₂' then (1 : ℝ) else 0) :=
      fun l₁' => (mean_sum _ _).symm
    simp_rw [hinner]
    rw [← mean_sum]
    have h1 : (fun σ : Perm n => ∑ l₁' : Fin n, ∑ l₂' ∈ Finset.univ.erase l₁',
        if σ i₁ = l₁' ∧ σ i₂ = l₂' then (1 : ℝ) else 0) = fun _ => 1 := by
      funext σ
      have hne : σ i₂ ≠ σ i₁ := fun h => hi (σ.injective h).symm
      rw [Finset.sum_eq_single (σ i₁)]
      · rw [Finset.sum_eq_single (σ i₂)]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro hmem; exact absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) hmem
      · intro a _ ha
        apply Finset.sum_eq_zero
        intro b _
        simp [ha.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [h1]
    exact mean_const 1
  have hconst :
      ∑ l₁' : Fin n, ∑ l₂' ∈ Finset.univ.erase l₁',
        mean (fun σ : Perm n => if σ i₁ = l₁' ∧ σ i₂ = l₂' then (1 : ℝ) else 0) =
      (n : ℝ) * ((n : ℝ) - 1) *
        mean (fun σ : Perm n => if σ i₁ = l₁ ∧ σ i₂ = l₂ then (1 : ℝ) else 0) := by
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    calc ∑ l₁' : Fin n, ∑ l₂' ∈ Finset.univ.erase l₁',
            mean (fun σ : Perm n => if σ i₁ = l₁' ∧ σ i₂ = l₂' then (1 : ℝ) else 0)
        = ∑ l₁' : Fin n, ∑ _l₂' ∈ Finset.univ.erase l₁',
            mean (fun σ : Perm n => if σ i₁ = l₁ ∧ σ i₂ = l₂ then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun l₁' _ => Finset.sum_congr rfl fun l₂' hl₂' => ?_
          have hne' : l₁' ≠ l₂' := (Finset.mem_erase.mp hl₂').1.symm
          exact perm_mean_eq_two_const hi hne' hi hl
      _ = ∑ _l₁' : Fin n, (((n - 1 : ℕ) : ℝ) *
            mean (fun σ : Perm n => if σ i₁ = l₁ ∧ σ i₂ = l₂ then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun l₁' _ => ?_
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ l₁'),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (n : ℝ) * ((n : ℝ) - 1) *
            mean (fun σ : Perm n => if σ i₁ = l₁ ∧ σ i₂ = l₂ then (1 : ℝ) else 0) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsub]
          ring
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [hconst] at hsum
  field_simp
  linarith

private lemma perm_mean_pair_formula {n : ℕ} (hn : 2 ≤ n) (a j l b : Fin n) :
    mean (fun τ : Perm n => if τ a = l ∧ τ j = b then (1 : ℝ) else 0) =
      (if l = b then (0 : ℝ) else 1 / ((n : ℝ) * ((n : ℝ) - 1))) +
        (PermTensor.kernel l b / ((n : ℝ) - 1)) * (if a = j then (1 : ℝ) else 0) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  by_cases haj : a = j
  · subst haj
    by_cases hlb : l = b
    · subst hlb
      simp only [and_self, ite_true, zero_add, mul_one, PermTensor.kernel]
      rw [perm_mean_eq (by omega) a l]
      field_simp
    · simp only [if_neg hlb, ite_true, mul_one, PermTensor.kernel]
      have hzero : (fun τ : Perm n => if τ a = l ∧ τ a = b then (1 : ℝ) else 0) = fun _ => 0 := by
        funext τ
        have : ¬ (τ a = l ∧ τ a = b) := fun ⟨h1, h2⟩ => hlb (h1.symm.trans h2)
        simp [this]
      rw [hzero, mean_const]
      field_simp
      ring
  · by_cases hlb : l = b
    · subst hlb
      simp only [ite_true, if_neg haj, mul_zero, add_zero]
      have hzero : (fun τ : Perm n => if τ a = l ∧ τ j = l then (1 : ℝ) else 0) = fun _ => 0 := by
        funext τ
        have : ¬ (τ a = l ∧ τ j = l) := fun ⟨h1, h2⟩ => haj (τ.injective (h1.trans h2.symm))
        simp [this]
      rw [hzero, mean_const]
    · simp only [if_neg hlb, if_neg haj, mul_zero, add_zero]
      exact perm_mean_eq_two hn haj hlb

private lemma mean_score_eq_zero {n : ℕ} (hn : 1 ≤ n) (H : Square n)
    (hrow : ∀ i, ∑ l, H i l = 0) :
    mean (score H) = 0 := by
  have hrew : (fun σ : Perm n => score H σ) =
      fun σ => ∑ j : Fin n, ∑ l : Fin n, H j l * (if σ j = l then (1 : ℝ) else 0) := by
    funext σ
    unfold score
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  change mean (fun σ : Perm n => score H σ) = 0
  rw [hrew, mean_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [mean_sum]
  have h1 : ∑ l : Fin n, mean (fun σ : Perm n => H j l * (if σ j = l then (1 : ℝ) else 0)) =
      (∑ l : Fin n, H j l) * (1 / (n : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mean_mul_left, perm_mean_eq hn j l]
  rw [h1, hrow j, zero_mul]

private lemma mean_ind_mul_score {n : ℕ} (hn : 2 ≤ n) (H : Square n)
    (hrow : ∀ i, ∑ l, H i l = 0) (hcol : ∀ l, ∑ i, H i l = 0) (i l : Fin n) :
    mean (fun σ : Perm n => if σ i = l then score H σ else 0) = H i l / ((n : ℝ) - 1) := by
  have hrew : (fun σ : Perm n => if σ i = l then score H σ else 0) =
      fun σ => ∑ j : Fin n, ∑ l' : Fin n,
        H j l' * (if σ i = l ∧ σ j = l' then (1 : ℝ) else 0) := by
    funext σ
    by_cases hσ : σ i = l
    · simp only [if_pos hσ]
      unfold score
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [hσ]
    · simp [hσ]
  rw [hrew, mean_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag :
      mean (fun σ : Perm n => ∑ l' : Fin n, H i l' * (if σ i = l ∧ σ i = l' then (1 : ℝ) else 0)) =
        H i l / (n : ℝ) := by
    have h1 : (fun σ : Perm n => ∑ l' : Fin n, H i l' * (if σ i = l ∧ σ i = l' then (1 : ℝ) else 0)) =
        fun σ => H i l * (if σ i = l then (1 : ℝ) else 0) := by
      funext σ
      rw [Finset.sum_eq_single l]
      · simp
      · intro l' _ hne
        have : ¬ (σ i = l ∧ σ i = l') := fun ⟨h1, h2⟩ => hne (h2.symm.trans h1)
        simp [this]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [h1, mean_mul_left, perm_mean_eq (by omega) i l]
    ring
  have hoff : ∀ j ∈ Finset.univ.erase i,
      mean (fun σ : Perm n => ∑ l' : Fin n, H j l' * (if σ i = l ∧ σ j = l' then (1 : ℝ) else 0)) =
        -H j l / ((n : ℝ) * ((n : ℝ) - 1)) := by
    intro j hj
    have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [mean_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    have h0 : mean (fun σ : Perm n => H j l * (if σ i = l ∧ σ j = l then (1 : ℝ) else 0)) = 0 := by
      have hz : (fun σ : Perm n => H j l * (if σ i = l ∧ σ j = l then (1 : ℝ) else 0)) = fun _ => 0 := by
        funext σ
        have : ¬ (σ i = l ∧ σ j = l) := fun ⟨h1, h2⟩ => hji (σ.injective (h1.trans h2.symm))
        simp [this]
      rw [hz, mean_const]
    rw [h0, zero_add]
    have h2 : ∑ l' ∈ Finset.univ.erase l,
          mean (fun σ : Perm n => H j l' * (if σ i = l ∧ σ j = l' then (1 : ℝ) else 0)) =
        (∑ l' ∈ Finset.univ.erase l, H j l') * (1 / ((n : ℝ) * ((n : ℝ) - 1))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l' hl' => ?_
      have hll' : l ≠ l' := (Finset.mem_erase.mp hl').1.symm
      rw [mean_mul_left, perm_mean_eq_two hn hji hll']
    have hsum_er : ∑ l' ∈ Finset.univ.erase l, H j l' = -H j l := by
      have := Finset.add_sum_erase Finset.univ (fun l' => H j l') (Finset.mem_univ l)
      linarith [hrow j]
    rw [h2, hsum_er]
    ring
  rw [hdiag, Finset.sum_congr rfl hoff]
  have hcol_er : ∑ j ∈ Finset.univ.erase i, H j l = -H i l := by
    have := Finset.add_sum_erase Finset.univ (fun j => H j l) (Finset.mem_univ i)
    linarith [hcol l]
  have hoff_sum : ∑ j ∈ Finset.univ.erase i, (-H j l / ((n : ℝ) * ((n : ℝ) - 1))) =
      H i l / ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib, hcol_er, neg_neg]
  rw [hoff_sum]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp
  ring

end PermMeans

section Part3

private def piSplit {α : Type*} {v : ℕ} (k : Fin v) :
    (Fin v → α) ≃ α × ({j : Fin v // j ≠ k} → α) where
  toFun g := (g k, fun j => g j.1)
  invFun p j := if h : j = k then p.1 else p.2 ⟨j, h⟩
  left_inv g := by
    funext j
    by_cases h : j = k <;> simp [h]
  right_inv p := by
    apply Prod.ext
    · simp
    · funext j; simp [j.2]

private lemma mean_pi_eval {α : Type*} [Fintype α] [Nonempty α] {v : ℕ}
    (k : Fin v) (F : α → ℝ) :
    mean (fun g : Fin v → α => F (g k)) = mean F := by
  let e := piSplit (α := α) k
  rw [← mean_equiv e.symm]
  have hfn : (fun p : α × ({j : Fin v // j ≠ k} → α) => F (e.symm p k)) = fun p => F p.1 := by
    funext p
    simp [e, piSplit]
  rw [hfn, mean_prod]
  have hconst : (fun a : α => mean (fun _ : {j : Fin v // j ≠ k} → α => F a)) = fun a => F a := by
    funext a
    exact mean_const (F a)
  rw [hconst]

private lemma mean_relative_single {v n : ℕ} (e : PermNetwork.Edge v) (F : Perm n → ℝ) :
    mean (fun g : Fin v → Perm n => F (PermNetwork.relative g e)) = mean F := by
  have hab : e.1.1 ≠ e.1.2 := ne_of_lt e.2
  let Φ : (Fin v → Perm n) ≃ (Fin v → Perm n) :=
    { toFun := fun g => Function.update g e.1.1 (g e.1.2 * g e.1.1)
      invFun := fun g => Function.update g e.1.1 ((g e.1.2)⁻¹ * g e.1.1)
      left_inv := fun g => by
        funext j
        by_cases hj : j = e.1.1
        · subst hj
          simp [Function.update_self, Function.update_of_ne hab.symm]
        · simp [Function.update_of_ne hj]
      right_inv := fun g => by
        funext j
        by_cases hj : j = e.1.1
        · subst hj
          simp [Function.update_self, Function.update_of_ne hab.symm]
        · simp [Function.update_of_ne hj] }
  rw [← mean_equiv Φ]
  have hrew : (fun g : Fin v → Perm n => F (PermNetwork.relative (Φ g) e)) =
      fun g => F (g e.1.1) := by
    funext g
    congr 1
    unfold PermNetwork.relative
    change (Φ g e.1.2)⁻¹ * (Φ g e.1.1) = g e.1.1
    simp [Φ, Function.update_self, Function.update_of_ne hab.symm]
  rw [hrew]
  exact mean_pi_eval e.1.1 F

private lemma mean_relative_pair {v n : ℕ} {e₁ e₂ : PermNetwork.Edge v} (hne : e₁ ≠ e₂)
    (F₁ F₂ : Perm n → ℝ) :
    mean (fun g : Fin v → Perm n =>
      F₁ (PermNetwork.relative g e₁) * F₂ (PermNetwork.relative g e₂)) =
      mean F₁ * mean F₂ := by
  have hdiff : (e₁.1.1 ≠ e₂.1.1 ∧ e₁.1.1 ≠ e₂.1.2) ∨ (e₁.1.2 ≠ e₂.1.1 ∧ e₁.1.2 ≠ e₂.1.2) := by
    by_contra h
    push Not at h
    have ha1 := e₁.2
    have ha2 := e₂.2
    have heq : e₁ = e₂ := by
      apply Subtype.ext
      apply Prod.ext
      · by_cases h1 : e₁.1.1 = e₂.1.1
        · exact h1
        · have h2 := h.1 h1
          by_cases h3 : e₁.1.2 = e₂.1.1
          · exact absurd (lt_trans ha1 (h3 ▸ ha2)) (by rw [h2]; exact lt_irrefl _)
          · have h4 := h.2 h3
            exact absurd (h2.trans h4.symm) (ne_of_lt ha1)
      · by_cases h3 : e₁.1.2 = e₂.1.2
        · exact h3
        · by_cases h1 : e₁.1.1 = e₂.1.1
          · have h4 : e₁.1.2 = e₂.1.1 := by
              by_contra h'
              exact h3 (h.2 h')
            exact absurd (h1.trans h4.symm) (ne_of_lt ha1)
          · have h2 := h.1 h1
            have h4 : e₁.1.2 = e₂.1.1 := by
              by_contra h'
              exact h3 (h.2 h')
            exact absurd (lt_trans ha1 (h4 ▸ ha2)) (by rw [h2]; exact lt_irrefl _)
    exact hne heq
  have h12 : e₁.1.1 ≠ e₁.1.2 := ne_of_lt e₁.2
  rcases hdiff with ⟨hn1, hn2⟩ | ⟨hn1, hn2⟩
  · let Φ : (Fin v → Perm n) ≃ (Fin v → Perm n) :=
      { toFun := fun g => Function.update g e₁.1.1 (g e₁.1.2 * g e₁.1.1)
        invFun := fun g => Function.update g e₁.1.1 ((g e₁.1.2)⁻¹ * g e₁.1.1)
        left_inv := fun g => by
          funext j
          by_cases hj : j = e₁.1.1
          · subst hj; simp [Function.update_self, Function.update_of_ne h12.symm]
          · simp [Function.update_of_ne hj]
        right_inv := fun g => by
          funext j
          by_cases hj : j = e₁.1.1
          · subst hj; simp [Function.update_self, Function.update_of_ne h12.symm]
          · simp [Function.update_of_ne hj] }
    rw [← mean_equiv Φ]
    have hrew : (fun g : Fin v → Perm n =>
          F₁ (PermNetwork.relative (Φ g) e₁) * F₂ (PermNetwork.relative (Φ g) e₂)) =
        fun g => F₁ (g e₁.1.1) * F₂ (PermNetwork.relative g e₂) := by
      funext g
      congr 1
      · congr 1
        unfold PermNetwork.relative
        change (Φ g e₁.1.2)⁻¹ * (Φ g e₁.1.1) = g e₁.1.1
        simp [Φ, Function.update_self, Function.update_of_ne h12.symm]
      · congr 1
        unfold PermNetwork.relative
        change (Φ g e₂.1.2)⁻¹ * (Φ g e₂.1.1) = (g e₂.1.2)⁻¹ * g e₂.1.1
        simp [Φ, Function.update_of_ne hn1.symm, Function.update_of_ne hn2.symm]
    rw [hrew]
    let sp := piSplit (α := Perm n) e₁.1.1
    rw [← mean_equiv sp.symm]
    let f₂ : ({j : Fin v // j ≠ e₁.1.1} → Perm n) → ℝ := fun r =>
      F₂ ((r ⟨e₂.1.2, hn2.symm⟩)⁻¹ * r ⟨e₂.1.1, hn1.symm⟩)
    have hsplit : (fun p : Perm n × ({j : Fin v // j ≠ e₁.1.1} → Perm n) =>
          F₁ (sp.symm p e₁.1.1) * F₂ (PermNetwork.relative (sp.symm p) e₂)) =
        fun p => F₁ p.1 * f₂ p.2 := by
      funext p
      have h1 : sp.symm p e₁.1.1 = p.1 := by simp [sp, piSplit]
      have h2 : sp.symm p e₂.1.1 = p.2 ⟨e₂.1.1, hn1.symm⟩ := by simp [sp, piSplit, dif_neg hn1.symm]
      have h3 : sp.symm p e₂.1.2 = p.2 ⟨e₂.1.2, hn2.symm⟩ := by simp [sp, piSplit, dif_neg hn2.symm]
      rw [h1]
      dsimp [PermNetwork.relative, f₂]
      rw [h2, h3]
    rw [hsplit, mean_prod_mul]
    congr 1
    have hback : mean (fun g : Fin v → Perm n => F₂ (PermNetwork.relative g e₂)) = mean f₂ := by
      rw [← mean_equiv sp.symm]
      have hf2 : (fun p : Perm n × ({j : Fin v // j ≠ e₁.1.1} → Perm n) =>
            F₂ (PermNetwork.relative (sp.symm p) e₂)) = fun p => f₂ p.2 := by
        funext p
        have h2 : sp.symm p e₂.1.1 = p.2 ⟨e₂.1.1, hn1.symm⟩ := by simp [sp, piSplit, dif_neg hn1.symm]
        have h3 : sp.symm p e₂.1.2 = p.2 ⟨e₂.1.2, hn2.symm⟩ := by simp [sp, piSplit, dif_neg hn2.symm]
        dsimp [PermNetwork.relative, f₂]
        rw [h2, h3]
      rw [hf2, mean_prod]
      exact mean_const (mean f₂)
    rw [← hback, mean_relative_single]
  · let Φ : (Fin v → Perm n) ≃ (Fin v → Perm n) :=
      { toFun := fun g => Function.update g e₁.1.2 (g e₁.1.1 * (g e₁.1.2)⁻¹)
        invFun := fun g => Function.update g e₁.1.2 ((g e₁.1.2)⁻¹ * g e₁.1.1)
        left_inv := fun g => by
          funext j
          by_cases hj : j = e₁.1.2
          · subst hj; simp [Function.update_self, Function.update_of_ne h12]
          · simp [Function.update_of_ne hj]
        right_inv := fun g => by
          funext j
          by_cases hj : j = e₁.1.2
          · subst hj; simp [Function.update_self, Function.update_of_ne h12]
          · simp [Function.update_of_ne hj] }
    rw [← mean_equiv Φ]
    have hrew : (fun g : Fin v → Perm n =>
          F₁ (PermNetwork.relative (Φ g) e₁) * F₂ (PermNetwork.relative (Φ g) e₂)) =
        fun g => F₁ (g e₁.1.2) * F₂ (PermNetwork.relative g e₂) := by
      funext g
      congr 1
      · congr 1
        unfold PermNetwork.relative
        change (Φ g e₁.1.2)⁻¹ * (Φ g e₁.1.1) = g e₁.1.2
        simp [Φ, Function.update_self, Function.update_of_ne h12]
      · congr 1
        unfold PermNetwork.relative
        change (Φ g e₂.1.2)⁻¹ * (Φ g e₂.1.1) = (g e₂.1.2)⁻¹ * g e₂.1.1
        simp [Φ, Function.update_of_ne hn1.symm, Function.update_of_ne hn2.symm]
    rw [hrew]
    let sp := piSplit (α := Perm n) e₁.1.2
    rw [← mean_equiv sp.symm]
    let f₂ : ({j : Fin v // j ≠ e₁.1.2} → Perm n) → ℝ := fun r =>
      F₂ ((r ⟨e₂.1.2, hn2.symm⟩)⁻¹ * r ⟨e₂.1.1, hn1.symm⟩)
    have hsplit : (fun p : Perm n × ({j : Fin v // j ≠ e₁.1.2} → Perm n) =>
          F₁ (sp.symm p e₁.1.2) * F₂ (PermNetwork.relative (sp.symm p) e₂)) =
        fun p => F₁ p.1 * f₂ p.2 := by
      funext p
      have h1 : sp.symm p e₁.1.2 = p.1 := by simp [sp, piSplit]
      have h2 : sp.symm p e₂.1.1 = p.2 ⟨e₂.1.1, hn1.symm⟩ := by simp [sp, piSplit, dif_neg hn1.symm]
      have h3 : sp.symm p e₂.1.2 = p.2 ⟨e₂.1.2, hn2.symm⟩ := by simp [sp, piSplit, dif_neg hn2.symm]
      rw [h1]
      dsimp [PermNetwork.relative, f₂]
      rw [h2, h3]
    rw [hsplit, mean_prod_mul]
    congr 1
    have hback : mean (fun g : Fin v → Perm n => F₂ (PermNetwork.relative g e₂)) = mean f₂ := by
      rw [← mean_equiv sp.symm]
      have hf2 : (fun p : Perm n × ({j : Fin v // j ≠ e₁.1.2} → Perm n) =>
            F₂ (PermNetwork.relative (sp.symm p) e₂)) = fun p => f₂ p.2 := by
        funext p
        have h2 : sp.symm p e₂.1.1 = p.2 ⟨e₂.1.1, hn1.symm⟩ := by simp [sp, piSplit, dif_neg hn1.symm]
        have h3 : sp.symm p e₂.1.2 = p.2 ⟨e₂.1.2, hn2.symm⟩ := by simp [sp, piSplit, dif_neg hn2.symm]
        dsimp [PermNetwork.relative, f₂]
        rw [h2, h3]
      rw [hf2, mean_prod]
      exact mean_const (mean f₂)
    rw [← hback, mean_relative_single]

private lemma part3_proof (v n : ℕ) (hn : 2 ≤ n)
    (S : Finset (PermNetwork.Edge v)) (H : PermNetwork.Edge v → Square n)
    (hrow : ∀ e ∈ S, ∀ i, ∑ l, H e i l = 0)
    (hcol : ∀ e ∈ S, ∀ l, ∑ i, H e i l = 0) :
    mean (PermNetwork.density S H) = 1 ∧
    (∀ e ∈ S, ∀ i l, mean (fun g : Fin v → Perm n =>
      if (PermNetwork.relative g e) i = l then PermNetwork.density S H g else 0) =
      1 / (n : ℝ) + H e i l) ∧
    (∀ δ : PermNetwork.Edge v → ℝ, (∀ e ∈ S, ∀ i l, -δ e ≤ H e i l) →
      (n : ℝ) * ((n : ℝ) - 1) * (∑ e ∈ S, δ e) < 1 → ∀ g, 0 < PermNetwork.density S H g) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold PermNetwork.density
    rw [mean_add, mean_const, mean_mul_left, mean_sum]
    have h0 : ∑ e ∈ S, mean (fun g : Fin v → Perm n => score (H e) (PermNetwork.relative g e)) = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      rw [mean_relative_single e (score (H e)), mean_score_eq_zero (by omega) (H e) (hrow e he)]
    rw [h0, mul_zero, add_zero]
  · intro e he i l
    have hrew :
        (fun g : Fin v → Perm n =>
          if (PermNetwork.relative g e) i = l then PermNetwork.density S H g else 0) =
        fun g =>
          (if (PermNetwork.relative g e) i = l then (1 : ℝ) else 0) +
          ((n : ℝ) - 1) * ∑ e' ∈ S,
            (if (PermNetwork.relative g e) i = l then (1 : ℝ) else 0) *
              score (H e') (PermNetwork.relative g e') := by
      funext g
      unfold PermNetwork.density
      by_cases h : (PermNetwork.relative g e) i = l
      · simp [h]
      · simp [h]
    rw [hrew, mean_add, mean_mul_left, mean_sum]
    have hfirst : mean (fun g : Fin v → Perm n =>
        if (PermNetwork.relative g e) i = l then (1 : ℝ) else 0) = 1 / (n : ℝ) := by
      rw [mean_relative_single e (fun σ => if σ i = l then (1 : ℝ) else 0),
        perm_mean_eq (by omega) i l]
    have hsum : ∑ e' ∈ S, mean (fun g : Fin v → Perm n =>
        (if (PermNetwork.relative g e) i = l then (1 : ℝ) else 0) *
          score (H e') (PermNetwork.relative g e')) = H e i l / ((n : ℝ) - 1) := by
      rw [Finset.sum_eq_single e]
      · have heq : (fun g : Fin v → Perm n =>
            (if (PermNetwork.relative g e) i = l then (1 : ℝ) else 0) *
              score (H e) (PermNetwork.relative g e)) =
            fun g => if (PermNetwork.relative g e) i = l then score (H e) (PermNetwork.relative g e) else 0 := by
          funext g; by_cases h : (PermNetwork.relative g e) i = l <;> simp [h]
        rw [heq, mean_relative_single e (fun σ => if σ i = l then score (H e) σ else 0),
          mean_ind_mul_score hn (H e) (hrow e he) (hcol e he) i l]
      · intro e' he' hne
        rw [mean_relative_pair hne.symm (fun σ => if σ i = l then (1 : ℝ) else 0) (score (H e')),
          mean_score_eq_zero (by omega) (H e') (hrow e' he'), mul_zero]
      · intro hne; exact absurd he hne
    rw [hfirst, hsum]
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    field_simp
  · intro δ hδ hlt g
    unfold PermNetwork.density
    have hsc : ∀ e ∈ S, -(n : ℝ) * δ e ≤ score (H e) (PermNetwork.relative g e) := by
      intro e he
      unfold score
      calc -(n : ℝ) * δ e = ∑ _j : Fin n, (-δ e) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ ∑ j : Fin n, H e j ((PermNetwork.relative g e) j) :=
            Finset.sum_le_sum fun j _ => hδ e he j _
    have hsum_ge : -(n : ℝ) * (∑ e ∈ S, δ e) ≤ ∑ e ∈ S, score (H e) (PermNetwork.relative g e) := by
      calc -(n : ℝ) * (∑ e ∈ S, δ e) = ∑ e ∈ S, (-(n : ℝ) * δ e) := by rw [Finset.mul_sum]
        _ ≤ ∑ e ∈ S, score (H e) (PermNetwork.relative g e) := Finset.sum_le_sum hsc
    have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hmul : ((n : ℝ) - 1) * (-(n : ℝ) * (∑ e ∈ S, δ e)) ≤
        ((n : ℝ) - 1) * ∑ e ∈ S, score (H e) (PermNetwork.relative g e) :=
      mul_le_mul_of_nonneg_left hsum_ge hn1_nn
    linarith

end Part3

section Part1

private lemma center_row_zero {n : ℕ} (hn : 1 ≤ n) {A : Square n} (hA : Balanced A) (i : Fin n) :
    ∑ l : Fin n, (A i l - 1 / (n : ℝ)) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_sub_distrib, hA.row i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

private lemma center_col_zero {n : ℕ} (hn : 1 ≤ n) {A : Square n} (hA : Balanced A) (l : Fin n) :
    ∑ i : Fin n, (A i l - 1 / (n : ℝ)) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_sub_distrib, hA.col l, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

private lemma mean_channel_single {n : ℕ} (c : Fin 3) (F : Perm n → ℝ) :
    mean (fun u : Perm n × Perm n => F (channel c u)) = mean F := by
  fin_cases c
  · change mean (fun u : Perm n × Perm n => F u.1) = mean F
    rw [mean_prod]
    have h : (fun a : Perm n => mean (fun _ : Perm n => F a)) = fun a => F a := by
      funext a; exact mean_const (F a)
    rw [h]
  · change mean (fun u : Perm n × Perm n => F u.2) = mean F
    rw [mean_prod]
    exact mean_const (mean F)
  · change mean (fun u : Perm n × Perm n => F (u.2⁻¹ * u.1)) = mean F
    let e : Perm n × Perm n ≃ Perm n × Perm n :=
      { toFun := fun p => (p.2 * p.1, p.2)
        invFun := fun u => (u.2⁻¹ * u.1, u.2)
        left_inv := fun p => by ext <;> simp
        right_inv := fun u => by ext <;> simp }
    rw [← mean_equiv e]
    have hrew : (fun p : Perm n × Perm n => F ((e p).2⁻¹ * (e p).1)) = fun p => F p.1 := by
      funext p; simp [e]
    rw [hrew, mean_prod]
    have h : (fun a : Perm n => mean (fun _ : Perm n => F a)) = fun a => F a := by
      funext a; exact mean_const (F a)
    rw [h]

private lemma mean_channel_pair {n : ℕ} {c₁ c₂ : Fin 3} (hne : c₁ ≠ c₂) (F₁ F₂ : Perm n → ℝ) :
    mean (fun u : Perm n × Perm n => F₁ (channel c₁ u) * F₂ (channel c₂ u)) =
      mean F₁ * mean F₂ := by
  fin_cases c₁ <;> fin_cases c₂ <;> dsimp only at hne ⊢
  · exact absurd rfl hne
  · exact mean_prod_mul F₁ F₂
  · let e : Perm n × Perm n ≃ Perm n × Perm n :=
      { toFun := fun p => (p.1, p.1 * p.2⁻¹)
        invFun := fun u => (u.1, u.2⁻¹ * u.1)
        left_inv := fun p => by
          apply Prod.ext
          · rfl
          · change (p.1 * p.2⁻¹)⁻¹ * p.1 = p.2; group
        right_inv := fun u => by
          apply Prod.ext
          · rfl
          · change u.1 * (u.2⁻¹ * u.1)⁻¹ = u.2; group }
    rw [← mean_equiv e]
    have hrew : (fun p : Perm n × Perm n =>
        F₁ (channel 0 (e p)) * F₂ (channel 2 (e p))) = fun p => F₁ p.1 * F₂ p.2 := by
      funext p
      change F₁ p.1 * F₂ ((p.1 * p.2⁻¹)⁻¹ * p.1) = F₁ p.1 * F₂ p.2
      congr 2; group
    exact (congrArg mean hrew).trans (mean_prod_mul F₁ F₂)
  · have hrew : (fun u : Perm n × Perm n => F₁ (channel 1 u) * F₂ (channel 0 u)) =
        fun u => F₂ u.1 * F₁ u.2 := by
      funext u; change F₁ u.2 * F₂ u.1 = F₂ u.1 * F₁ u.2; ring
    exact (congrArg mean hrew).trans ((mean_prod_mul F₂ F₁).trans (mul_comm _ _))
  · exact absurd rfl hne
  · let e : Perm n × Perm n ≃ Perm n × Perm n :=
      { toFun := fun p => (p.1 * p.2, p.1)
        invFun := fun u => (u.2, u.2⁻¹ * u.1)
        left_inv := fun p => by
          apply Prod.ext
          · rfl
          · change p.1⁻¹ * (p.1 * p.2) = p.2; group
        right_inv := fun u => by
          apply Prod.ext
          · change u.2 * (u.2⁻¹ * u.1) = u.1; group
          · rfl }
    rw [← mean_equiv e]
    have hrew : (fun p : Perm n × Perm n =>
        F₁ (channel 1 (e p)) * F₂ (channel 2 (e p))) = fun p => F₁ p.1 * F₂ p.2 := by
      funext p
      change F₁ p.1 * F₂ (p.1⁻¹ * (p.1 * p.2)) = F₁ p.1 * F₂ p.2
      congr 2; group
    exact (congrArg mean hrew).trans (mean_prod_mul F₁ F₂)
  · let e : Perm n × Perm n ≃ Perm n × Perm n :=
      { toFun := fun p => (p.2, p.2 * p.1⁻¹)
        invFun := fun u => (u.2⁻¹ * u.1, u.1)
        left_inv := fun p => by
          apply Prod.ext
          · change (p.2 * p.1⁻¹)⁻¹ * p.2 = p.1; group
          · rfl
        right_inv := fun u => by
          apply Prod.ext
          · rfl
          · change u.1 * (u.2⁻¹ * u.1)⁻¹ = u.2; group }
    rw [← mean_equiv e]
    have hrew : (fun p : Perm n × Perm n =>
        F₁ (channel 2 (e p)) * F₂ (channel 0 (e p))) = fun p => F₁ p.1 * F₂ p.2 := by
      funext p
      change F₁ ((p.2 * p.1⁻¹)⁻¹ * p.2) * F₂ p.2 = F₁ p.1 * F₂ p.2
      congr 2; group
    exact (congrArg mean hrew).trans (mean_prod_mul F₁ F₂)
  · let e : Perm n × Perm n ≃ Perm n × Perm n :=
      { toFun := fun p => (p.2 * p.1, p.2)
        invFun := fun u => (u.2⁻¹ * u.1, u.2)
        left_inv := fun p => by
          apply Prod.ext
          · change p.2⁻¹ * (p.2 * p.1) = p.1; group
          · rfl
        right_inv := fun u => by
          apply Prod.ext
          · change u.2 * (u.2⁻¹ * u.1) = u.1; group
          · rfl }
    rw [← mean_equiv e]
    have hrew : (fun p : Perm n × Perm n =>
        F₁ (channel 2 (e p)) * F₂ (channel 1 (e p))) = fun p => F₁ p.1 * F₂ p.2 := by
      funext p
      change F₁ (p.2⁻¹ * (p.2 * p.1)) * F₂ p.2 = F₁ p.1 * F₂ p.2
      congr 2; group
    exact (congrArg mean hrew).trans (mean_prod_mul F₁ F₂)
  · exact absurd rfl hne

private lemma weight_fits {n : ℕ} (hn : 2 ≤ n) (A : Fin 3 → Square n)
    (hbal : ∀ c, Balanced (A c)) :
    Fits feature (rhs A) (weight A) := by
  have hrow : ∀ c i, ∑ l, PermJoint.center A c i l = 0 :=
    fun c i => center_row_zero (by omega) (hbal c) i
  have hcol : ∀ c l, ∑ i, PermJoint.center A c i l = 0 :=
    fun c l => center_col_zero (by omega) (hbal c) l
  constructor
  · have hsum : (∑ u : Perm n × Perm n, weight A u) = mean (PermJoint.density A) := by
      unfold weight mean
      rw [← Finset.sum_div]
    rw [hsum]
    unfold PermJoint.density
    rw [mean_add, mean_const, mean_mul_left, mean_sum]
    have h0 : ∑ c : Fin 3, mean (fun u : Perm n × Perm n =>
        score (PermJoint.center A c) (channel c u)) = 0 := by
      apply Finset.sum_eq_zero
      intro c _
      rw [mean_channel_single c (score (PermJoint.center A c)),
        mean_score_eq_zero (by omega) _ (hrow c)]
    rw [h0, mul_zero, add_zero]
  · rintro ⟨c, i, l⟩
    have hsum : (∑ u : Perm n × Perm n, weight A u * feature u (c, i, l)) =
        mean (fun u : Perm n × Perm n => PermJoint.density A u * feature u (c, i, l)) := by
      unfold weight mean
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hsum]
    have hrew : (fun u : Perm n × Perm n => PermJoint.density A u * feature u (c, i, l)) =
        fun u =>
          (if channel c u i = l then (1 : ℝ) else 0) +
          ((n : ℝ) - 1) * ∑ c' : Fin 3,
            (if channel c u i = l then (1 : ℝ) else 0) *
              score (PermJoint.center A c') (channel c' u) := by
      funext u
      unfold PermJoint.density feature
      dsimp only
      by_cases h : channel c u i = l <;> simp [h]
    rw [hrew, mean_add, mean_mul_left, mean_sum]
    have hfirst : mean (fun u : Perm n × Perm n =>
        if channel c u i = l then (1 : ℝ) else 0) = 1 / (n : ℝ) := by
      rw [mean_channel_single c (fun σ => if σ i = l then (1 : ℝ) else 0),
        perm_mean_eq (by omega) i l]
    have hdiag : ∑ c' : Fin 3, mean (fun u : Perm n × Perm n =>
        (if channel c u i = l then (1 : ℝ) else 0) *
          score (PermJoint.center A c') (channel c' u)) =
        PermJoint.center A c i l / ((n : ℝ) - 1) := by
      rw [Finset.sum_eq_single c]
      · have heq : (fun u : Perm n × Perm n =>
            (if channel c u i = l then (1 : ℝ) else 0) *
              score (PermJoint.center A c) (channel c u)) =
            fun u => if channel c u i = l then score (PermJoint.center A c) (channel c u) else 0 := by
          funext u; by_cases h : channel c u i = l <;> simp [h]
        rw [heq, mean_channel_single c (fun σ => if σ i = l then score (PermJoint.center A c) σ else 0),
          mean_ind_mul_score hn _ (hrow c) (hcol c) i l]
      · intro c' _ hne
        rw [mean_channel_pair hne.symm (fun σ => if σ i = l then (1 : ℝ) else 0)
            (score (PermJoint.center A c')),
          mean_score_eq_zero (by omega) _ (hrow c'), mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hfirst, hdiag]
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    unfold rhs PermJoint.center
    dsimp only
    field_simp
    ring

private lemma weight_marginal_eq_canonical {n : ℕ} (hn : 2 ≤ n) (A : Fin 3 → Square n)
    (hbal : ∀ c, Balanced (A c)) (i l j b : Fin n) :
    (∑ u : Perm n × Perm n, if u.1 i = l ∧ u.2 j = b then weight A u else 0) =
      canonical (A 0) (A 1) (A 2) i l j b := by
  have hrow : ∀ c r, ∑ s, PermJoint.center A c r s = 0 :=
    fun c r => center_row_zero (by omega) (hbal c) r
  have hcol : ∀ c s, ∑ r, PermJoint.center A c r s = 0 :=
    fun c s => center_col_zero (by omega) (hbal c) s
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsum : (∑ u : Perm n × Perm n, if u.1 i = l ∧ u.2 j = b then weight A u else 0) =
      mean (fun u : Perm n × Perm n =>
        if u.1 i = l ∧ u.2 j = b then PermJoint.density A u else 0) := by
    unfold weight mean
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : u.1 i = l ∧ u.2 j = b <;> simp [h]
  rw [hsum]
  have hrew : (fun u : Perm n × Perm n =>
        if u.1 i = l ∧ u.2 j = b then PermJoint.density A u else 0) =
      fun u =>
        (if u.1 i = l ∧ u.2 j = b then (1 : ℝ) else 0) +
        ((n : ℝ) - 1) *
          ((if u.1 i = l ∧ u.2 j = b then score (PermJoint.center A 0) u.1 else 0) +
           (if u.1 i = l ∧ u.2 j = b then score (PermJoint.center A 1) u.2 else 0) +
           (if u.1 i = l ∧ u.2 j = b then score (PermJoint.center A 2) (u.2⁻¹ * u.1) else 0)) := by
    funext u
    unfold PermJoint.density
    rw [Fin.sum_univ_three]
    change (if u.1 i = l ∧ u.2 j = b then
        1 + ((n : ℝ) - 1) * (score (PermJoint.center A 0) u.1 +
          score (PermJoint.center A 1) u.2 + score (PermJoint.center A 2) (u.2⁻¹ * u.1))
      else 0) = _
    by_cases h : u.1 i = l ∧ u.2 j = b <;> simp [h]
  rw [hrew, mean_add, mean_mul_left, mean_add, mean_add]
  have ht0 : mean (fun u : Perm n × Perm n => if u.1 i = l ∧ u.2 j = b then (1 : ℝ) else 0) =
      ((n : ℝ)⁻¹) ^ 2 := by
    have hsplit : (fun u : Perm n × Perm n => if u.1 i = l ∧ u.2 j = b then (1 : ℝ) else 0) =
        fun u => (if u.1 i = l then (1 : ℝ) else 0) * (if u.2 j = b then (1 : ℝ) else 0) := by
      funext u
      by_cases h1 : u.1 i = l <;> by_cases h2 : u.2 j = b <;> simp [h1, h2]
    rw [hsplit, mean_prod_mul (f := fun σ : Perm n => if σ i = l then (1 : ℝ) else 0)
        (g := fun τ : Perm n => if τ j = b then (1 : ℝ) else 0),
      perm_mean_eq (by omega) i l, perm_mean_eq (by omega) j b]
    ring
  have ht1 : mean (fun u : Perm n × Perm n =>
        if u.1 i = l ∧ u.2 j = b then score (PermJoint.center A 0) u.1 else 0) =
      PermJoint.center A 0 i l / ((n : ℝ) - 1) * (n : ℝ)⁻¹ := by
    have hsplit : (fun u : Perm n × Perm n =>
          if u.1 i = l ∧ u.2 j = b then score (PermJoint.center A 0) u.1 else 0) =
        fun u => (if u.1 i = l then score (PermJoint.center A 0) u.1 else 0) *
          (if u.2 j = b then (1 : ℝ) else 0) := by
      funext u
      by_cases h1 : u.1 i = l <;> by_cases h2 : u.2 j = b <;> simp [h1, h2]
    rw [hsplit, mean_prod_mul (f := fun σ : Perm n => if σ i = l then score (PermJoint.center A 0) σ else 0)
        (g := fun τ : Perm n => if τ j = b then (1 : ℝ) else 0),
      mean_ind_mul_score hn _ (hrow 0) (hcol 0) i l, perm_mean_eq (by omega) j b, one_div]
  have ht2 : mean (fun u : Perm n × Perm n =>
        if u.1 i = l ∧ u.2 j = b then score (PermJoint.center A 1) u.2 else 0) =
      PermJoint.center A 1 j b / ((n : ℝ) - 1) * (n : ℝ)⁻¹ := by
    have hsplit : (fun u : Perm n × Perm n =>
          if u.1 i = l ∧ u.2 j = b then score (PermJoint.center A 1) u.2 else 0) =
        fun u => (if u.1 i = l then (1 : ℝ) else 0) *
          (if u.2 j = b then score (PermJoint.center A 1) u.2 else 0) := by
      funext u
      by_cases h1 : u.1 i = l <;> by_cases h2 : u.2 j = b <;> simp [h1, h2]
    rw [hsplit, mean_prod_mul (f := fun σ : Perm n => if σ i = l then (1 : ℝ) else 0)
        (g := fun τ : Perm n => if τ j = b then score (PermJoint.center A 1) τ else 0),
      perm_mean_eq (by omega) i l, mean_ind_mul_score hn _ (hrow 1) (hcol 1) j b, one_div, mul_comm]
  have ht3 : mean (fun u : Perm n × Perm n =>
        if u.1 i = l ∧ u.2 j = b then score (PermJoint.center A 2) (u.2⁻¹ * u.1) else 0) =
      (PermTensor.kernel l b / ((n : ℝ) - 1)) * (PermJoint.center A 2 i j / ((n : ℝ) - 1)) := by
    let e : Perm n × Perm n ≃ Perm n × Perm n :=
      { toFun := fun p => (p.2 * p.1, p.2)
        invFun := fun u => (u.2⁻¹ * u.1, u.2)
        left_inv := fun p => by
          apply Prod.ext
          · change p.2⁻¹ * (p.2 * p.1) = p.1; group
          · rfl
        right_inv := fun u => by
          apply Prod.ext
          · change u.2 * (u.2⁻¹ * u.1) = u.1; group
          · rfl }
    rw [← mean_equiv e]
    have hrew3 : (fun p : Perm n × Perm n =>
          if (e p).1 i = l ∧ (e p).2 j = b then score (PermJoint.center A 2) ((e p).2⁻¹ * (e p).1)
          else 0) =
        fun p => score (PermJoint.center A 2) p.1 *
          (if p.2 (p.1 i) = l ∧ p.2 j = b then (1 : ℝ) else 0) := by
      funext p
      have hmul : (e p).2⁻¹ * (e p).1 = p.1 := by change p.2⁻¹ * (p.2 * p.1) = p.1; group
      rw [hmul]
      change (if p.2 (p.1 i) = l ∧ p.2 j = b then score (PermJoint.center A 2) p.1 else 0) = _
      by_cases h : p.2 (p.1 i) = l ∧ p.2 j = b <;> simp [h]
    rw [hrew3, mean_prod]
    have hinner : (fun ρ : Perm n =>
          mean (fun τ : Perm n => score (PermJoint.center A 2) ρ *
            (if τ (ρ i) = l ∧ τ j = b then (1 : ℝ) else 0))) =
        fun ρ =>
          (if l = b then (0 : ℝ) else 1 / ((n : ℝ) * ((n : ℝ) - 1))) *
            score (PermJoint.center A 2) ρ +
          (PermTensor.kernel l b / ((n : ℝ) - 1)) *
            (if ρ i = j then score (PermJoint.center A 2) ρ else 0) := by
      funext ρ
      rw [mean_mul_left, perm_mean_pair_formula hn (ρ i) j l b]
      by_cases hρ : ρ i = j <;> by_cases hlb : l = b <;> simp [hρ, hlb] <;> ring
    rw [hinner, mean_add, mean_mul_left, mean_mul_left,
      mean_score_eq_zero (by omega) _ (hrow 2),
      mean_ind_mul_score hn _ (hrow 2) (hcol 2) i j]
    ring
  rw [ht0, ht1, ht2, ht3]
  unfold canonical PermTensor.center PermJoint.center
  simp only [one_div]
  field_simp
  ring

private lemma canonical_hasMargins {n : ℕ} (hn : 2 ≤ n) (A : Fin 3 → Square n)
    (hbal : ∀ c, Balanced (A c)) :
    HasMargins (A 0) (A 1) (A 2) (canonical (A 0) (A 1) (A 2)) := by
  have hfits := (weight_fits hn A hbal).2
  have hmarg := weight_marginal_eq_canonical hn A hbal
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l j b
    simp_rw [← hmarg]
    rw [Finset.sum_comm]
    have h1 : ∀ u : Perm n × Perm n,
        (∑ i : Fin n, if u.1 i = l ∧ u.2 j = b then weight A u else 0) =
          weight A u * feature u (1, j, b) := by
      intro u
      rw [Finset.sum_eq_single (u.1⁻¹ l)]
      · unfold feature channel
        by_cases h2 : u.2 j = b <;> simp [h2]
      · intro i _ hi
        have hne : u.1 i ≠ l := fun h => hi (by rw [← h]; simp)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [h1]
    exact hfits (1, j, b)
  · intro i j b
    simp_rw [← hmarg]
    rw [Finset.sum_comm]
    have h1 : ∀ u : Perm n × Perm n,
        (∑ l : Fin n, if u.1 i = l ∧ u.2 j = b then weight A u else 0) =
          weight A u * feature u (1, j, b) := by
      intro u
      rw [Finset.sum_eq_single (u.1 i)]
      · unfold feature channel
        by_cases h2 : u.2 j = b <;> simp [h2]
      · intro l _ hl; simp [hl.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [h1]
    exact hfits (1, j, b)
  · intro i l b
    simp_rw [← hmarg]
    rw [Finset.sum_comm]
    have h1 : ∀ u : Perm n × Perm n,
        (∑ j : Fin n, if u.1 i = l ∧ u.2 j = b then weight A u else 0) =
          weight A u * feature u (0, i, l) := by
      intro u
      rw [Finset.sum_eq_single (u.2⁻¹ b)]
      · unfold feature channel
        by_cases h1 : u.1 i = l <;> simp [h1]
      · intro j _ hj
        have hne : u.2 j ≠ b := fun h => hj (by rw [← h]; simp)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [h1]
    exact hfits (0, i, l)
  · intro i l j
    simp_rw [← hmarg]
    rw [Finset.sum_comm]
    have h1 : ∀ u : Perm n × Perm n,
        (∑ b : Fin n, if u.1 i = l ∧ u.2 j = b then weight A u else 0) =
          weight A u * feature u (0, i, l) := by
      intro u
      rw [Finset.sum_eq_single (u.2 j)]
      · unfold feature channel
        by_cases h1 : u.1 i = l <;> simp [h1]
      · intro b _ hb; simp [hb.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [h1]
    exact hfits (0, i, l)
  · intro i j
    simp_rw [← hmarg]
    rw [Finset.sum_comm]
    have h1 : ∀ u : Perm n × Perm n,
        (∑ l : Fin n, if u.1 i = l ∧ u.2 j = l then weight A u else 0) =
          weight A u * feature u (2, i, j) := by
      intro u
      rw [Finset.sum_eq_single (u.1 i)]
      · have hiff : u.2 j = u.1 i ↔ (u.2⁻¹ * u.1) i = j := by
          change u.2 j = u.1 i ↔ u.2⁻¹ (u.1 i) = j
          constructor
          · intro h; rw [← h]; simp
          · intro h; rw [← h]; simp
        change (if u.1 i = u.1 i ∧ u.2 j = u.1 i then weight A u else 0) =
          weight A u * (if (u.2⁻¹ * u.1) i = j then (1 : ℝ) else 0)
        simp only [true_and, hiff]
        split_ifs <;> ring
      · intro l _ hl; simp [hl.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [h1]
    exact hfits (2, i, j)

private lemma canonical_energy_min {n : ℕ} (A B C : Square n)
    (hQ : HasMargins A B C (canonical A B C)) (U : Tensor n) (hU : HasMargins A B C U) :
    energy (canonical A B C) ≤ energy U ∧ (energy U = energy (canonical A B C) ↔ U = canonical A B C) := by
  let Q := canonical A B C
  let D : Tensor n := fun i l j b => U i l j b - Q i l j b
  have hD_first : ∀ l j b, ∑ i, D i l j b = 0 := fun l j b => by
    simp [D, Q, Finset.sum_sub_distrib, hU.sum_first, hQ.sum_first]
  have hD_second : ∀ i j b, ∑ l, D i l j b = 0 := fun i j b => by
    simp [D, Q, Finset.sum_sub_distrib, hU.sum_second, hQ.sum_second]
  have hD_third : ∀ i l b, ∑ j, D i l j b = 0 := fun i l b => by
    simp [D, Q, Finset.sum_sub_distrib, hU.sum_third, hQ.sum_third]
  have hD_diag : ∀ i j, ∑ l, D i l j l = 0 := fun i j => by
    simp [D, Q, Finset.sum_sub_distrib, hU.diagonal, hQ.diagonal]
  have horth : ∑ i, ∑ j, ∑ l, ∑ b, Q i l j b * D i l j b = 0 := by
    have hsplit : ∀ i j l b,
        Q i l j b * D i l j b =
          (((n : ℝ)⁻¹) ^ 2 * D i l j b) +
          (PermTensor.center A i l * (n : ℝ)⁻¹ * D i l j b) +
          (PermTensor.center B j b * (n : ℝ)⁻¹ * D i l j b) +
          (PermTensor.center C i j / ((n : ℝ) - 1) * (if l = b then (1 : ℝ) else 0) * D i l j b) +
          (-(PermTensor.center C i j / ((n : ℝ) - 1) * (n : ℝ)⁻¹) * D i l j b) := by
      intro i j l b
      dsimp [Q, canonical, PermTensor.kernel]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have s1 : ∑ i, ∑ j, ∑ l, ∑ b, ((n : ℝ)⁻¹) ^ 2 * D i l j b = 0 := by
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro b _
      rw [← Finset.mul_sum, hD_second i j b, mul_zero]
    have s2 : ∑ i, ∑ j, ∑ l, ∑ b, PermTensor.center A i l * (n : ℝ)⁻¹ * D i l j b = 0 := by
      apply Finset.sum_eq_zero; intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro l _
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro b _
      rw [← Finset.mul_sum, hD_third i l b, mul_zero]
    have s3 : ∑ i, ∑ j, ∑ l, ∑ b, PermTensor.center B j b * (n : ℝ)⁻¹ * D i l j b = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro l _
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro b _
      rw [← Finset.mul_sum, hD_first l j b, mul_zero]
    have s4 : ∑ i, ∑ j, ∑ l, ∑ b,
        PermTensor.center C i j / ((n : ℝ) - 1) * (if l = b then (1 : ℝ) else 0) * D i l j b = 0 := by
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      have hin : ∑ l, ∑ b, PermTensor.center C i j / ((n : ℝ) - 1) *
          (if l = b then (1 : ℝ) else 0) * D i l j b =
          PermTensor.center C i j / ((n : ℝ) - 1) * ∑ l, D i l j l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_eq_single l]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hin, hD_diag i j, mul_zero]
    have s5 : ∑ i, ∑ j, ∑ l, ∑ b,
        -(PermTensor.center C i j / ((n : ℝ) - 1) * (n : ℝ)⁻¹) * D i l j b = 0 := by
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro b _
      rw [← Finset.mul_sum, hD_second i j b, mul_zero]
    rw [s1, s2, s3, s4, s5]
    ring
  have hexp : energy U = energy Q + energy D := by
    unfold energy
    have hpt : ∀ i j l b, U i l j b ^ 2 = Q i l j b ^ 2 + 2 * (Q i l j b * D i l j b) + D i l j b ^ 2 := by
      intro i j l b; dsimp [D]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [horth, mul_zero, add_zero]
  have hD_nn : 0 ≤ energy D := by
    unfold energy
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hD0 : energy D = 0 := by linarith
    unfold energy at hD0
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hD0
    funext i l j b
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
      (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h2 l (Finset.mem_univ l)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
      h3 b (Finset.mem_univ b)
    have hsq : D i l j b = 0 := sq_eq_zero_iff.mp h4
    dsimp [D] at hsq
    linarith
  · intro heq
    rw [heq]

private lemma weight_l2_min {n : ℕ} (A : Fin 3 → Square n)
    (hW : Fits feature (rhs A) (weight A)) (p : Perm n × Perm n → ℝ)
    (hp : Fits feature (rhs A) p) :
    (∑ u, weight A u ^ 2) ≤ ∑ u, p u ^ 2 ∧ ((∑ u, weight A u ^ 2) = ∑ u, p u ^ 2 ↔ p = weight A) := by
  let δ : Perm n × Perm n → ℝ := fun u => p u - weight A u
  have hδ_sum : ∑ u, δ u = 0 := by
    simp [δ, Finset.sum_sub_distrib, hp.1, hW.1]
  have hδ_feat : ∀ s : Ind n, ∑ u, δ u * feature u s = 0 := by
    intro s
    have h1 : ∑ u, δ u * feature u s =
        (∑ u, p u * feature u s) - (∑ u, weight A u * feature u s) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp [δ]; ring
    rw [h1, hp.2 s, hW.2 s, sub_self]
  have horth : ∑ u, weight A u * δ u = 0 := by
    have hrew : ∀ u : Perm n × Perm n,
        weight A u * δ u =
          (Fintype.card (Perm n × Perm n) : ℝ)⁻¹ *
            (δ u + ((n : ℝ) - 1) * ∑ c : Fin 3, ∑ i : Fin n, ∑ l : Fin n,
              PermJoint.center A c i l * (δ u * feature u (c, i, l))) := by
      intro u
      unfold weight PermJoint.density score
      have hsc : ∀ c : Fin 3,
          ∑ i : Fin n, PermJoint.center A c i (channel c u i) =
            ∑ i : Fin n, ∑ l : Fin n, PermJoint.center A c i l * feature u (c, i, l) := by
        intro c
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold feature
        dsimp only
        simp
      simp_rw [hsc]
      rw [div_eq_inv_mul]
      have hmul : ∀ c : Fin 3,
          (∑ i : Fin n, ∑ l : Fin n, PermJoint.center A c i l * feature u (c, i, l)) * δ u =
            ∑ i : Fin n, ∑ l : Fin n, PermJoint.center A c i l * (δ u * feature u (c, i, l)) := by
        intro c
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
      have hmul3 :
          (∑ c : Fin 3, ∑ i : Fin n, ∑ l : Fin n, PermJoint.center A c i l * feature u (c, i, l)) * δ u =
            ∑ c : Fin 3, ∑ i : Fin n, ∑ l : Fin n, PermJoint.center A c i l * (δ u * feature u (c, i, l)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => hmul c
      calc (Fintype.card (Perm n × Perm n) : ℝ)⁻¹ *
              (1 + ((n : ℝ) - 1) * ∑ c : Fin 3, ∑ i : Fin n, ∑ l : Fin n,
                PermJoint.center A c i l * feature u (c, i, l)) * δ u
          = (Fintype.card (Perm n × Perm n) : ℝ)⁻¹ *
              (δ u + ((n : ℝ) - 1) *
                ((∑ c : Fin 3, ∑ i : Fin n, ∑ l : Fin n,
                  PermJoint.center A c i l * feature u (c, i, l)) * δ u)) := by ring
        _ = _ := by rw [hmul3]
    simp_rw [hrew]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hδ_sum, zero_add, ← Finset.mul_sum]
    have h0 : ∑ u : Perm n × Perm n, ∑ c : Fin 3, ∑ i : Fin n, ∑ l : Fin n,
        PermJoint.center A c i l * (δ u * feature u (c, i, l)) = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro c _
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro l _
      rw [← Finset.mul_sum, hδ_feat (c, i, l), mul_zero]
    rw [h0, mul_zero, mul_zero]
  have hexp : (∑ u, p u ^ 2) = (∑ u, weight A u ^ 2) + ∑ u, δ u ^ 2 := by
    have hpt : ∀ u, p u ^ 2 = weight A u ^ 2 + 2 * (weight A u * δ u) + δ u ^ 2 := by
      intro u; dsimp [δ]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [horth, mul_zero, add_zero]
  have hδ_nn : 0 ≤ ∑ u, δ u ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have h0 : ∑ u, δ u ^ 2 = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0
    funext u
    have hsq := sq_eq_zero_iff.mp (hall u (Finset.mem_univ u))
    dsimp [δ] at hsq
    linarith
  · intro heq
    rw [heq]

private lemma weight_pos_of_bound {n : ℕ} (hn : 2 ≤ n) (A : Fin 3 → Square n)
    (ε : ℝ) (hlt : ((n : ℝ) - 1) * 3 * (n : ℝ) * ε < 1)
    (hbd : ∀ c i l, -ε ≤ PermJoint.center A c i l) (u : Perm n × Perm n) :
    0 < weight A u := by
  unfold weight PermJoint.density
  apply div_pos _ (Nat.cast_pos.mpr Fintype.card_pos)
  have hsc : ∀ c : Fin 3, -(n : ℝ) * ε ≤ score (PermJoint.center A c) (channel c u) := by
    intro c
    unfold score
    calc -(n : ℝ) * ε = ∑ _j : Fin n, (-ε) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ j : Fin n, PermJoint.center A c j (channel c u j) :=
          Finset.sum_le_sum fun j _ => hbd c j _
  have hsum : -3 * (n : ℝ) * ε ≤ ∑ c : Fin 3, score (PermJoint.center A c) (channel c u) := by
    calc -3 * (n : ℝ) * ε = ∑ _c : Fin 3, (-(n : ℝ) * ε) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ c : Fin 3, score (PermJoint.center A c) (channel c u) :=
          Finset.sum_le_sum fun c _ => hsc c
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum hn1
  linarith

private lemma thin_props {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) :
    Balanced (thin n ε) ∧
      PermJoint.density (fun _ => thin n ε) ((1, 1) : Perm n × Perm n) =
        1 - ((n : ℝ) - 1) * 3 * (n : ℝ) * ε := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  constructor
  · constructor
    · intro i
      unfold thin
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_ite_eq Finset.univ i]
      simp only [Finset.mem_univ, ite_true]
      field_simp
      ring
    · intro l
      unfold thin
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ l]
      simp only [Finset.mem_univ, ite_true]
      field_simp
      ring
  · unfold PermJoint.density score PermJoint.center thin
    have hch : ∀ c : Fin 3, channel c ((1, 1) : Perm n × Perm n) = 1 := by
      intro c; fin_cases c <;> simp [channel]
    simp_rw [hch]
    have hdiag : ∀ j : Fin n,
        (1 / (n : ℝ) + ε / ((n : ℝ) - 1) - (if j = (1 : Perm n) j then ε + ε / ((n : ℝ) - 1) else 0)) -
          1 / (n : ℝ) = -ε := by
      intro j
      simp only [Equiv.Perm.one_apply, ite_true]
      ring
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

end Part1

section Part2

private lemma law_of_lift {Ω J : Type*} [Fintype Ω] (D : Ω → J → ℝ) (b : J → ℝ)
    {x z : Ω → ℝ} {t : ℝ} (hL : Lift D b x z t) :
    Law D b (fun w => x w / t) := by
  rcases hL with ⟨ht1, hsumx, hDx, hzx⟩
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have htne : t ≠ 0 := ne_of_gt ht0
  refine ⟨fun w => div_nonneg ((hzx w).1.trans (hzx w).2.2) (le_of_lt ht0), ?_, ?_⟩
  · rw [← Finset.sum_div, hsumx, div_self htne]
  · intro j
    have hrew : (∑ w, x w / t * D w j) = (∑ w, x w * D w j) / t := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun w _ => by ring
    rw [hrew, hDx j, mul_div_cancel_left₀ _ htne]

private lemma part2_generic {Ω J : Type*} [Fintype Ω] (D : Ω → J → ℝ) (b : J → ℝ)
    (hfeas : ∃ p, Law D b p) :
    (∃ x z t, Lift D b x z t ∧
      (∀ w, (z w = 1 ↔ viable D b w) ∧ (z w = 0 ↔ ¬ viable D b w)) ∧
      ∀ x' z' t', Lift D b x' z' t' → ∀ w, z' w ≤ z w) ∧
    (∀ x z t, Lift D b x z t →
      (∀ x' z' t', Lift D b x' z' t' → (∑ w, z' w) ≤ ∑ w, z w) →
      Law D b (fun w => x w / t) ∧
        ∀ w, (0 < x w / t ↔ viable D b w) ∧ (z w = 1 ↔ viable D b w)) := by
  classical
  rcases hfeas with ⟨p₀, hp₀⟩
  let V : Finset Ω := Finset.univ.filter (fun w => viable D b w)
  have hV_ne : V.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ w : Ω, p₀ w = 0 := by
      intro w
      have hnn := hp₀.1 w
      by_contra hne
      have hpos : 0 < p₀ w := lt_of_le_of_ne hnn (Ne.symm hne)
      have hmem : w ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p₀, hp₀, hpos⟩⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty w hmem
    have hsum0 : ∑ w : Ω, p₀ w = 0 := Finset.sum_eq_zero fun w _ => hall0 w
    linarith [hp₀.2.1]
  let pw : Ω → Ω → ℝ := fun w => if h : viable D b w then Classical.choose h else p₀
  have hpw_law : ∀ w, Law D b (pw w) := by
    intro w
    by_cases h : viable D b w
    · simp only [pw, dif_pos h]
      exact (Classical.choose_spec h).1
    · simp only [pw, dif_neg h]
      exact hp₀
  have hpw_pos : ∀ w, viable D b w → 0 < pw w w := by
    intro w h
    simp only [pw, dif_pos h]
    exact (Classical.choose_spec h).2
  have hVcard_pos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hV_ne.card_pos
  have hVcard_ne : (V.card : ℝ) ≠ 0 := ne_of_gt hVcard_pos
  let pStar : Ω → ℝ := fun w' => (∑ w ∈ V, pw w w') / (V.card : ℝ)
  have hpStar_law : Law D b pStar := by
    refine ⟨?_, ?_, ?_⟩
    · intro w'
      exact div_nonneg (Finset.sum_nonneg fun w _ => (hpw_law w).1 w') (le_of_lt hVcard_pos)
    · simp only [pStar]
      rw [← Finset.sum_div, Finset.sum_comm]
      have h1 : ∑ w ∈ V, ∑ w' : Ω, pw w w' = (V.card : ℝ) := by
        calc ∑ w ∈ V, ∑ w' : Ω, pw w w' = ∑ _w ∈ V, (1 : ℝ) :=
              Finset.sum_congr rfl fun w _ => (hpw_law w).2.1
          _ = (V.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1, div_self hVcard_ne]
    · intro j
      have hrew : ∑ w' : Ω, pStar w' * D w' j =
          (∑ w ∈ V, ∑ w' : Ω, pw w w' * D w' j) / (V.card : ℝ) := by
        calc ∑ w' : Ω, pStar w' * D w' j
            = ∑ w' : Ω, ∑ w ∈ V, (pw w w' * D w' j) / (V.card : ℝ) := by
              refine Finset.sum_congr rfl fun w' _ => ?_
              simp only [pStar, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
          _ = ∑ w ∈ V, ∑ w' : Ω, (pw w w' * D w' j) / (V.card : ℝ) := Finset.sum_comm
          _ = (∑ w ∈ V, ∑ w' : Ω, pw w w' * D w' j) / (V.card : ℝ) := by
              simp_rw [← Finset.sum_div]
      rw [hrew]
      have h1 : ∑ w ∈ V, ∑ w' : Ω, pw w w' * D w' j = (V.card : ℝ) * b j := by
        calc ∑ w ∈ V, ∑ w' : Ω, pw w w' * D w' j = ∑ _w ∈ V, b j :=
              Finset.sum_congr rfl fun w _ => (hpw_law w).2.2 j
          _ = (V.card : ℝ) * b j := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [h1, mul_div_cancel_left₀ _ hVcard_ne]
  have hpStar_pos : ∀ w', 0 < pStar w' ↔ viable D b w' := by
    intro w'
    constructor
    · intro hpos
      exact ⟨pStar, hpStar_law, hpos⟩
    · intro hviab
      have hmem : w' ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hviab⟩
      apply div_pos _ hVcard_pos
      have hle : pw w' w' ≤ ∑ w ∈ V, pw w w' :=
        Finset.single_le_sum (fun w _ => (hpw_law w).1 w') hmem
      exact lt_of_lt_of_le (hpw_pos w' hviab) hle
  let m : ℝ := V.inf' hV_ne pStar
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff hV_ne).mpr fun w hw =>
      (hpStar_pos w).mpr (Finset.mem_filter.mp hw).2
  let tStar : ℝ := max 1 m⁻¹
  let xStar : Ω → ℝ := fun w => tStar * pStar w
  let zStar : Ω → ℝ := fun w => if viable D b w then 1 else 0
  have htStar_ge : 1 ≤ tStar := le_max_left 1 m⁻¹
  have hLiftStar : Lift D b xStar zStar tStar := by
    refine ⟨htStar_ge, ?_, ?_, ?_⟩
    · simp only [xStar]
      rw [← Finset.mul_sum, hpStar_law.2.1, mul_one]
    · intro j
      simp only [xStar]
      have hrew : (∑ w : Ω, tStar * pStar w * D w j) = tStar * ∑ w : Ω, pStar w * D w j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by ring
      rw [hrew, hpStar_law.2.2 j]
    · intro w
      by_cases hviab : viable D b w
      · simp only [zStar, if_pos hviab]
        refine ⟨by norm_num, le_rfl, ?_⟩
        have hmem : w ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hviab⟩
        have hm_le : m ≤ pStar w := Finset.inf'_le pStar hmem
        have ht_ge_inv : m⁻¹ ≤ tStar := le_max_right 1 m⁻¹
        calc (1 : ℝ) = m⁻¹ * m := (inv_mul_cancel₀ (ne_of_gt hm_pos)).symm
          _ ≤ tStar * pStar w :=
              mul_le_mul ht_ge_inv hm_le (le_of_lt hm_pos) (by linarith)
      · simp only [zStar, if_neg hviab]
        exact ⟨le_rfl, by norm_num, mul_nonneg (by linarith) (hpStar_law.1 w)⟩
  have hzStar_ub : ∀ x' z' t', Lift D b x' z' t' → ∀ w, z' w ≤ zStar w := by
    intro x' z' t' hL' w
    have hlaw' := law_of_lift D b hL'
    by_cases hviab : viable D b w
    · simp only [zStar, if_pos hviab]
      exact (hL'.2.2.2 w).2.1
    · simp only [zStar, if_neg hviab]
      have hx0 : x' w / t' = 0 := by
        by_contra hne
        have hpos : 0 < x' w / t' := lt_of_le_of_ne (hlaw'.1 w) (Ne.symm hne)
        exact hviab ⟨fun u => x' u / t', hlaw', hpos⟩
      have ht0 : 0 < t' := lt_of_lt_of_le zero_lt_one hL'.1
      have hxw0 : x' w = 0 := (div_eq_zero_iff.mp hx0).resolve_right (ne_of_gt ht0)
      linarith [(hL'.2.2.2 w).2.2]
  refine ⟨⟨xStar, zStar, tStar, hLiftStar, ?_, hzStar_ub⟩, ?_⟩
  · intro w
    by_cases h : viable D b w <;> simp [zStar, h]
  · intro x z t hL hmax
    have hlaw := law_of_lift D b hL
    have hle_pt : ∀ w ∈ (Finset.univ : Finset Ω), z w ≤ zStar w :=
      fun w _ => hzStar_ub x z t hL w
    have hsum_le : ∑ w : Ω, z w ≤ ∑ w : Ω, zStar w := Finset.sum_le_sum hle_pt
    have hsum_ge : ∑ w : Ω, zStar w ≤ ∑ w : Ω, z w := hmax xStar zStar tStar hLiftStar
    have hsum_eq : ∑ w : Ω, z w = ∑ w : Ω, zStar w := le_antisymm hsum_le hsum_ge
    have hz_eq : ∀ w : Ω, z w = zStar w := fun w =>
      (Finset.sum_eq_sum_iff_of_le hle_pt).mp hsum_eq w (Finset.mem_univ w)
    refine ⟨hlaw, fun w => ⟨?_, ?_⟩⟩
    · constructor
      · intro hpos
        exact ⟨fun u => x u / t, hlaw, hpos⟩
      · intro hviab
        have hzw : z w = 1 := by rw [hz_eq w]; simp [zStar, hviab]
        have hxw : 1 ≤ x w := by linarith [(hL.2.2.2 w).2.2]
        have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one hL.1
        exact div_pos (by linarith) ht0
    · rw [hz_eq w]
      by_cases h : viable D b w <;> simp [zStar, h]

end Part2

end Mo423090Proof

theorem OMA.solution : type_of% @OMA.S_mo_423090.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn A hbal
    have hmarg := Mo423090Proof.canonical_hasMargins hn A hbal
    have hfits := Mo423090Proof.weight_fits hn A hbal
    exact ⟨hmarg,
      Mo423090Proof.canonical_energy_min (A 0) (A 1) (A 2) hmarg,
      hfits,
      Mo423090Proof.weight_marginal_eq_canonical hn A hbal,
      Mo423090Proof.weight_l2_min A hfits,
      Mo423090Proof.weight_pos_of_bound hn A,
      Mo423090Proof.thin_props hn⟩
  · intro n A hfeas
    exact Mo423090Proof.part2_generic feature (rhs A) hfeas
  · intro v n hn S H hrow hcol
    exact Mo423090Proof.part3_proof v n hn S H hrow hcol
