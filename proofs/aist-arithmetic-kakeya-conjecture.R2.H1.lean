import OMAReductions.R_aist_arithmetic_kakeya_conjecture_R2

-- Step aist-arithmetic-kakeya-conjecture.R2.H1: hypothesis H1 of reduction aist-arithmetic-kakeya-conjecture.R2
-- Credit: @markgoho

namespace OMA.Proof_aist_arithmetic_kakeya_conjecture_R2_H1

open scoped BigOperators
open Finset OMA.S_aist_arithmetic_kakeya_conjecture

/-- Fiber mass of a finite weighted sample. -/
private noncomputable def fmass {n : ℕ} {α : Type*} [DecidableEq α]
    (w : Fin n → ℝ) (f : Fin n → α) (z : α) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => f i = z), w i

/-- Generalized discrete Shannon entropy for any output type with decidable equality. -/
private noncomputable def H {n : ℕ} {α : Type*} [DecidableEq α]
    (w : Fin n → ℝ) (f : Fin n → α) : ℝ :=
  -∑ z ∈ Finset.univ.image f, fmass w f z * Real.log (fmass w f z)

private lemma H_eq_entropy {n : ℕ} [DecidableEq ℝ] (w f : Fin n → ℝ) :
    H w f = entropy w f := by
  unfold H fmass entropy
  congr 1
  convert rfl

private lemma fmass_nonneg {n : ℕ} {α : Type*} [DecidableEq α]
    {w : Fin n → ℝ} (hw : ∀ a, 0 ≤ w a) (f : Fin n → α) (z : α) : 0 ≤ fmass w f z :=
  Finset.sum_nonneg (fun i _ => hw i)

private lemma H_const {n : ℕ} {w : Fin n → ℝ} (hm : ∑ a, w a = 1) (c : Unit) :
    H w (fun _ => c) = 0 := by
  by_cases hn : n = 0
  · subst hn
    simp at hm
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    unfold H
    have himg : Finset.univ.image (fun _ : Fin n => c) = {c} := by
      ext x
      cases x; cases c
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ => trivial, fun _ => ⟨⟨0, Nat.pos_of_ne_zero hn⟩, trivial⟩⟩
    rw [himg, Finset.sum_singleton]
    have hmass : fmass w (fun _ => c) c = 1 := by
      simp [fmass, hm]
    simp [hmass]

/-- Entropy depends only on the equivalence relation of fibers. -/
private lemma H_congr_fibers {n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : Fin n → ℝ) (f : Fin n → α) (g : Fin n → β)
    (hfg : ∀ i j, f i = f j ↔ g i = g j) :
    H w f = H w g := by
  classical
  unfold H
  congr 1
  by_cases hn : n = 0
  · subst hn; simp
  · have i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    refine Finset.sum_nbij'
      (fun a => if h : ∃ i, f i = a then g h.choose else g i0)
      (fun b => if h : ∃ i, g i = b then f h.choose else f i0)
      ?_ ?_ ?_ ?_ ?_
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      have hex : ∃ j, f j = f i := ⟨i, rfl⟩
      rw [dif_pos hex]
      exact Finset.mem_image_of_mem g (Finset.mem_univ _)
    · intro b hb
      rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩
      have hex : ∃ j, g j = g i := ⟨i, rfl⟩
      rw [dif_pos hex]
      exact Finset.mem_image_of_mem f (Finset.mem_univ _)
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      have hex1 : ∃ j, f j = f i := ⟨i, rfl⟩
      rw [dif_pos hex1]
      have hex2 : ∃ j, g j = g hex1.choose := ⟨hex1.choose, rfl⟩
      rw [dif_pos hex2]
      have hg : g hex2.choose = g hex1.choose := hex2.choose_spec
      have hf : f hex2.choose = f hex1.choose := (hfg _ _).mpr hg
      exact hf.trans hex1.choose_spec
    · intro b hb
      rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩
      have hex1 : ∃ j, g j = g i := ⟨i, rfl⟩
      rw [dif_pos hex1]
      have hex2 : ∃ j, f j = f hex1.choose := ⟨hex1.choose, rfl⟩
      rw [dif_pos hex2]
      have hf : f hex2.choose = f hex1.choose := hex2.choose_spec
      have hg : g hex2.choose = g hex1.choose := (hfg _ _).mp hf
      exact hg.trans hex1.choose_spec
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      have hex : ∃ j, f j = f i := ⟨i, rfl⟩
      rw [dif_pos hex]
      have hmf : fmass w f (f i) = fmass w g (g hex.choose) := by
        simp only [fmass]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hspec : f hex.choose = f i := hex.choose_spec
        rw [← hfg j hex.choose, hspec]
      rw [hmf]

/-- Data processing inequality: coarsening fibers cannot increase entropy. -/
private lemma H_le_of_factor {n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : Fin n → ℝ} (hw : ∀ a, 0 ≤ w a) (f : Fin n → α) (g : Fin n → β)
    (hfg : ∀ i j, f i = f j → g i = g j) :
    H w g ≤ H w f := by
  classical
  unfold H
  rw [neg_le_neg_iff]
  by_cases hn : n = 0
  · subst hn; simp
  · have i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let φ : α → β := fun a => if h : ∃ i, f i = a then g h.choose else g i0
    have hmap : ∀ a ∈ Finset.univ.image f, φ a ∈ Finset.univ.image g := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      have hex : ∃ j, f j = f i := ⟨i, rfl⟩
      simp only [φ, dif_pos hex]
      exact Finset.mem_image_of_mem g (Finset.mem_univ _)
    rw [← Finset.sum_fiberwise_of_maps_to (g := φ) hmap]
    refine Finset.sum_le_sum fun b _ => ?_
    have hsum_mass : ∑ a ∈ (Finset.univ.image f).filter (fun a => φ a = b), fmass w f a =
        fmass w g b := by
      simp only [fmass]
      rw [← Finset.sum_biUnion]
      · congr 1
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨a, ⟨⟨j, rfl⟩, hφ⟩, hfi⟩
          have hex : ∃ k, f k = f j := ⟨j, rfl⟩
          have hφ' : g hex.choose = b := by simpa [φ, dif_pos hex] using hφ
          have : g i = g hex.choose := hfg i hex.choose (hfi.trans hex.choose_spec.symm)
          exact this.trans hφ'
        · intro hgi
          refine ⟨f i, ⟨⟨i, rfl⟩, ?_⟩, rfl⟩
          have hex : ∃ k, f k = f i := ⟨i, rfl⟩
          simp only [φ, dif_pos hex]
          exact (hfg hex.choose i hex.choose_spec).trans hgi
      · intro a₁ _ a₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
        exact hne (hi1.symm.trans hi2)
    have hle : ∑ a ∈ (Finset.univ.image f).filter (fun a => φ a = b),
        fmass w f a * Real.log (fmass w f a) ≤
        ∑ a ∈ (Finset.univ.image f).filter (fun a => φ a = b),
        fmass w f a * Real.log (fmass w g b) := by
      refine Finset.sum_le_sum fun a ha => ?_
      have h0 : 0 ≤ fmass w f a := fmass_nonneg hw f a
      have hle_b : fmass w f a ≤ fmass w g b := by
        rw [← hsum_mass]
        exact Finset.single_le_sum (fun x _ => fmass_nonneg hw f x) ha
      rcases eq_or_lt_of_le h0 with hzero | hpos
      · simp [← hzero]
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle_b) h0
    rw [← Finset.sum_mul, hsum_mass] at hle
    exact hle

/-- Marginal identities for joint fiber masses. -/
private lemma sum_fmass_pair_left {n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : Fin n → ℝ) (A : Fin n → α) (B : Fin n → β) (b : β) :
    ∑ a ∈ Finset.univ.image A, fmass w (fun i => (A i, B i)) (a, b) = fmass w B b := by
  simp only [fmass]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨_, ⟨_, rfl⟩, _, hB⟩; exact hB
    · intro hB; exact ⟨A i, ⟨i, rfl⟩, rfl, hB⟩
  · intro a₁ _ a₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hi1 hi2
    exact hne (hi1.1.symm.trans hi2.1)

private lemma sum_fmass_pair_right {n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : Fin n → ℝ) (A : Fin n → α) (B : Fin n → β) (a : α) :
    ∑ b ∈ Finset.univ.image B, fmass w (fun i => (A i, B i)) (a, b) = fmass w A a := by
  simp only [fmass]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨_, ⟨_, rfl⟩, hA, _⟩; exact hA
    · intro hA; exact ⟨B i, ⟨i, rfl⟩, hA, rfl⟩
  · intro b₁ _ b₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hi1 hi2
    exact hne (hi1.2.symm.trans hi2.2)

private lemma fmass_eq_zero_of_not_mem_image {n : ℕ} {α : Type*} [DecidableEq α]
    (w : Fin n → ℝ) (f : Fin n → α) {z : α} (hz : z ∉ Finset.univ.image f) :
    fmass w f z = 0 := by
  simp only [fmass]
  apply Finset.sum_eq_zero
  intro i hi
  exfalso
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact hz (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)

/-- Strong subadditivity of discrete Shannon entropy:
    H(A, B, C) + H(B) ≤ H(A, B) + H(B, C). -/
private lemma H_submodular {n : ℕ} {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {w : Fin n → ℝ} (hw : ∀ a, 0 ≤ w a)
    (A : Fin n → α) (B : Fin n → β) (C : Fin n → γ) :
    H w (fun i => ((A i, B i), C i)) + H w B ≤
      H w (fun i => (A i, B i)) + H w (fun i => (B i, C i)) := by
  let SA := Finset.univ.image A
  let SB := Finset.univ.image B
  let SC := Finset.univ.image C
  let pABC := fmass w (fun i => ((A i, B i), C i))
  let pAB := fmass w (fun i => (A i, B i))
  let pBC := fmass w (fun i => (B i, C i))
  let pB := fmass w B
  have hABC_sum : H w (fun i => ((A i, B i), C i)) =
      -∑ a ∈ SA, ∑ b ∈ SB, ∑ c ∈ SC, pABC ((a, b), c) * Real.log (pABC ((a, b), c)) := by
    unfold H
    congr 1
    rw [← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_subset ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem A (Finset.mem_univ i),
         Finset.mem_image_of_mem B (Finset.mem_univ i)⟩,
        Finset.mem_image_of_mem C (Finset.mem_univ i)⟩
    · intro x _ hx
      simp [fmass_eq_zero_of_not_mem_image w _ hx]
  have hAB_sum : H w (fun i => (A i, B i)) =
      -∑ a ∈ SA, ∑ b ∈ SB, ∑ c ∈ SC, pABC ((a, b), c) * Real.log (pAB (a, b)) := by
    unfold H
    congr 1
    have h1 : ∑ x ∈ Finset.univ.image (fun i => (A i, B i)), pAB x * Real.log (pAB x) =
        ∑ a ∈ SA, ∑ b ∈ SB, pAB (a, b) * Real.log (pAB (a, b)) := by
      rw [← Finset.sum_product']
      refine Finset.sum_subset ?_ ?_
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem A (Finset.mem_univ i),
          Finset.mem_image_of_mem B (Finset.mem_univ i)⟩
      · intro x _ hx
        simp [pAB, fmass_eq_zero_of_not_mem_image w _ hx]
    change ∑ x ∈ Finset.univ.image (fun i => (A i, B i)), pAB x * Real.log (pAB x) = _
    rw [h1]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    exact (sum_fmass_pair_right w (fun i => (A i, B i)) C (a, b)).symm
  have hBC_sum : H w (fun i => (B i, C i)) =
      -∑ a ∈ SA, ∑ b ∈ SB, ∑ c ∈ SC, pABC ((a, b), c) * Real.log (pBC (b, c)) := by
    unfold H
    congr 1
    have h1 : ∑ x ∈ Finset.univ.image (fun i => (B i, C i)), pBC x * Real.log (pBC x) =
        ∑ b ∈ SB, ∑ c ∈ SC, pBC (b, c) * Real.log (pBC (b, c)) := by
      rw [← Finset.sum_product']
      refine Finset.sum_subset ?_ ?_
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem B (Finset.mem_univ i),
          Finset.mem_image_of_mem C (Finset.mem_univ i)⟩
      · intro x _ hx
        simp [pBC, fmass_eq_zero_of_not_mem_image w _ hx]
    change ∑ x ∈ Finset.univ.image (fun i => (B i, C i)), pBC x * Real.log (pBC x) = _
    rw [h1]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    have hpair : ∑ a ∈ SA, pABC ((a, b), c) = pBC (b, c) := by
      have hcomm : ∀ a, pABC ((a, b), c) = fmass w (fun i => (A i, (B i, C i))) (a, (b, c)) := by
        intro a
        simp only [pABC, fmass]
        congr 1; ext i; simp [Prod.mk.injEq, and_assoc]
      simp_rw [hcomm]
      exact sum_fmass_pair_left w A (fun i => (B i, C i)) (b, c)
    exact hpair.symm
  have hB_sum : H w B =
      -∑ a ∈ SA, ∑ b ∈ SB, ∑ c ∈ SC, pABC ((a, b), c) * Real.log (pB b) := by
    unfold H
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hsum_ac : ∑ a ∈ SA, ∑ c ∈ SC, pABC ((a, b), c) = pB b := by
      have h1 : ∀ a ∈ SA, ∑ c ∈ SC, pABC ((a, b), c) = pAB (a, b) := fun a _ =>
        sum_fmass_pair_right w (fun i => (A i, B i)) C (a, b)
      rw [Finset.sum_congr rfl h1]
      exact sum_fmass_pair_left w A B b
    have : ∑ a ∈ SA, ∑ c ∈ SC, pABC ((a, b), c) * Real.log (pB b) =
        (∑ a ∈ SA, ∑ c ∈ SC, pABC ((a, b), c)) * Real.log (pB b) := by
      simp_rw [Finset.sum_mul]
    rw [this, hsum_ac]
  rw [hABC_sum, hB_sum, hAB_sum, hBC_sum]
  have hpointwise : ∀ a ∈ SA, ∀ b ∈ SB, ∀ c ∈ SC,
      pABC ((a, b), c) * Real.log (pAB (a, b)) + pABC ((a, b), c) * Real.log (pBC (b, c)) -
      pABC ((a, b), c) * Real.log (pABC ((a, b), c)) - pABC ((a, b), c) * Real.log (pB b) ≤
      (if pB b = 0 then 0 else pAB (a, b) * pBC (b, c) / pB b) - pABC ((a, b), c) := by
    intro a ha b _ c hc
    have h0 : 0 ≤ pABC ((a, b), c) := fmass_nonneg hw _ _
    rcases eq_or_lt_of_le h0 with hzero | hpos
    · rw [← hzero]
      simp only [zero_mul, sub_zero, add_zero, sub_self]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (fmass_nonneg hw _ _) (fmass_nonneg hw _ _))
          (fmass_nonneg hw _ _)
    · have hle_AB : pABC ((a, b), c) ≤ pAB (a, b) := by
        dsimp only [pAB]
        rw [← sum_fmass_pair_right w (fun i => (A i, B i)) C (a, b)]
        exact Finset.single_le_sum (fun x _ => fmass_nonneg hw _ _) hc
      have hle_BC : pABC ((a, b), c) ≤ pBC (b, c) := by
        have hcomm : ∀ x, pABC ((x, b), c) = fmass w (fun i => (A i, (B i, C i))) (x, (b, c)) := by
          intro x; simp only [pABC, fmass]; congr 1; ext i; simp [Prod.mk.injEq, and_assoc]
        have hsum := sum_fmass_pair_left w A (fun i => (B i, C i)) (b, c)
        dsimp only [pBC]
        rw [← hsum, hcomm a]
        exact Finset.single_le_sum (fun x _ => fmass_nonneg hw (fun i => (A i, (B i, C i))) (x, (b, c))) ha
      have hle_B : pAB (a, b) ≤ pB b := by
        dsimp only [pAB, pB]
        rw [← sum_fmass_pair_left w A B b]
        exact Finset.single_le_sum (fun x _ => fmass_nonneg hw (fun i => (A i, B i)) (x, b)) ha
      have hpos_AB : 0 < pAB (a, b) := lt_of_lt_of_le hpos hle_AB
      have hpos_BC : 0 < pBC (b, c) := lt_of_lt_of_le hpos hle_BC
      have hpos_B : 0 < pB b := lt_of_lt_of_le hpos_AB hle_B
      rw [if_neg hpos_B.ne']
      have hratio_pos : 0 < pAB (a, b) * pBC (b, c) / (pABC ((a, b), c) * pB b) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hratio_pos
      have hlog_eq : Real.log (pAB (a, b) * pBC (b, c) / (pABC ((a, b), c) * pB b)) =
          Real.log (pAB (a, b)) + Real.log (pBC (b, c)) -
          Real.log (pABC ((a, b), c)) - Real.log (pB b) := by
        rw [Real.log_div (mul_pos hpos_AB hpos_BC).ne' (mul_pos hpos hpos_B).ne',
          Real.log_mul hpos_AB.ne' hpos_BC.ne', Real.log_mul hpos.ne' hpos_B.ne']
        ring
      rw [hlog_eq] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hrhs : pABC ((a, b), c) * (pAB (a, b) * pBC (b, c) / (pABC ((a, b), c) * pB b) - 1) =
          pAB (a, b) * pBC (b, c) / pB b - pABC ((a, b), c) := by
        field_simp [hpos.ne', hpos_B.ne']
      linarith
  have hsum_le :
      ∑ a ∈ SA, ∑ b ∈ SB, ∑ c ∈ SC,
        (pABC ((a, b), c) * Real.log (pAB (a, b)) + pABC ((a, b), c) * Real.log (pBC (b, c)) -
         pABC ((a, b), c) * Real.log (pABC ((a, b), c)) - pABC ((a, b), c) * Real.log (pB b)) ≤
      ∑ a ∈ SA, ∑ b ∈ SB, ∑ c ∈ SC,
        ((if pB b = 0 then 0 else pAB (a, b) * pBC (b, c) / pB b) - pABC ((a, b), c)) :=
    Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
      Finset.sum_le_sum fun c hc => hpointwise a ha b hb c hc
  have hrhs_eq :
      ∑ a ∈ SA, ∑ b ∈ SB, ∑ c ∈ SC,
        ((if pB b = 0 then 0 else pAB (a, b) * pBC (b, c) / pB b) - pABC ((a, b), c)) = 0 := by
    simp only [Finset.sum_sub_distrib]
    have h1 : ∑ a ∈ SA, ∑ b ∈ SB, ∑ c ∈ SC,
        (if pB b = 0 then 0 else pAB (a, b) * pBC (b, c) / pB b) = ∑ b ∈ SB, pB b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb0 : pB b = 0
      · simp [hb0]
      · simp only [if_neg hb0]
        have hinner : ∀ a ∈ SA, ∑ c ∈ SC, pAB (a, b) * pBC (b, c) / pB b =
            pAB (a, b) * (∑ c ∈ SC, pBC (b, c)) / pB b := by
          intro a _
          rw [← Finset.sum_div, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl hinner]
        have hsumC : ∑ c ∈ SC, pBC (b, c) = pB b := sum_fmass_pair_right w B C b
        rw [hsumC]
        have hsimp : ∀ a ∈ SA, pAB (a, b) * pB b / pB b = pAB (a, b) := fun a _ =>
          mul_div_cancel_right₀ _ hb0
        rw [Finset.sum_congr rfl hsimp]
        exact sum_fmass_pair_left w A B b
    have h2 : ∑ a ∈ SA, ∑ b ∈ SB, ∑ c ∈ SC, pABC ((a, b), c) = ∑ b ∈ SB, pB b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h1' : ∀ a ∈ SA, ∑ c ∈ SC, pABC ((a, b), c) = pAB (a, b) := fun a _ =>
        sum_fmass_pair_right w (fun i => (A i, B i)) C (a, b)
      rw [Finset.sum_congr rfl h1']
      exact sum_fmass_pair_left w A B b
    rw [h1, h2, sub_self]
  rw [hrhs_eq] at hsum_le
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_le
  linarith

/-- Subadditivity: H(A, B) ≤ H(A) + H(B). -/
private lemma H_pair_le {n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : Fin n → ℝ} (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (A : Fin n → α) (B : Fin n → β) :
    H w (fun i => (A i, B i)) ≤ H w A + H w B := by
  have hsub := H_submodular hw A (fun _ => ()) B
  have hconst : H w (fun _ : Fin n => ()) = 0 := H_const hm ()
  have h1 : H w (fun i => ((A i, ()), B i)) = H w (fun i => (A i, B i)) :=
    H_congr_fibers w _ _ (fun i j => by simp)
  have h2 : H w (fun i => (A i, ())) = H w A :=
    H_congr_fibers w _ _ (fun i j => by simp)
  have h3 : H w (fun i => ((), B i)) = H w B :=
    H_congr_fibers w _ _ (fun i j => by simp)
  linarith

/-- Han's inequality for any submodular function on finsets with f ∅ ≥ 0. -/
private lemma han_submodular {ι : Type*} [DecidableEq ι] (f : Finset ι → ℝ)
    (h0 : 0 ≤ f ∅)
    (hsub : ∀ S T : Finset ι, f (S ∪ T) + f (S ∩ T) ≤ f S + f T)
    (S : Finset ι) (hS : S.Nonempty) :
    ((S.card : ℝ) - 1) * f S ≤ ∑ i ∈ S, f (S.erase i) := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a T ha ih =>
    by_cases hT : T.Nonempty
    · have ihT := ih hT
      have hcard : ((insert a T).card : ℝ) = (T.card : ℝ) + 1 := by
        rw [Finset.card_insert_of_notMem ha]; push_cast; ring
      rw [hcard, Finset.sum_insert ha, Finset.erase_insert ha]
      have hsum_sub :
          ∑ i ∈ T, (f (insert a T) + f (T.erase i)) ≤
          ∑ i ∈ T, (f (insert a (T.erase i)) + f T) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hunion : insert a (T.erase i) ∪ T = insert a T := by
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ((rfl | ⟨_, hx⟩) | hx)
            · left; rfl
            · right; exact hx
            · right; exact hx
          · rintro (rfl | hx)
            · left; left; rfl
            · right; exact hx
        have hinter : insert a (T.erase i) ∩ T = T.erase i := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hne', hx⟩, hxT⟩
            · exact absurd hxT ha
            · exact ⟨hne', hx⟩
          · rintro ⟨hne', hx⟩
            exact ⟨Or.inr ⟨hne', hx⟩, hx⟩
        have hst := hsub (insert a (T.erase i)) T
        rw [hunion, hinter] at hst
        exact hst
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_sub
      have herase : ∑ i ∈ T, f ((insert a T).erase i) = ∑ i ∈ T, f (insert a (T.erase i)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ a := fun h => ha (h ▸ hi)
        rw [Finset.erase_insert_of_ne hne.symm]
      rw [herase]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      simp [h0]

/-- Eigenspace direct-sum decomposition of ℝ over ℚ for a rational-linear map T. -/
private lemma eigenspace_decomp {k : ℕ} (r : Fin k → ℚ) (hr : Function.Injective r)
    (hs : ∀ i, r i ≠ -1) (T : ℝ →ₗ[ℚ] ℝ) :
    ∃ (proj0 : ℝ → ℝ) (proj : Fin k → ℝ → ℝ),
      (∀ z, z = proj0 z + ∑ i : Fin k, proj i z) ∧
      (∀ i z₁ z₂,
        z₁ + (1 + (r i : ℝ)) * T z₁ = z₂ + (1 + (r i : ℝ)) * T z₂ ↔
        proj0 z₁ = proj0 z₂ ∧ ∀ j : Fin k, j ≠ i → proj j z₁ = proj j z₂) := by
  let μ : Fin k → ℚ := fun i => -(1 + r i)⁻¹
  have hμ_inj : Function.Injective μ := by
    intro i j hij
    have h1 : (1 + r i)⁻¹ = (1 + r j)⁻¹ := neg_inj.mp hij
    have h2 : 1 + r i = 1 + r j := inv_injective h1
    exact hr (add_left_cancel h2)
  let V : Fin k → Submodule ℚ ℝ := fun i => Module.End.eigenspace T (μ i)
  have hmem_V : ∀ i (z : ℝ), z ∈ V i ↔ z + (1 + (r i : ℝ)) * T z = 0 := by
    intro i z
    have hne : (1 + r i : ℚ) ≠ 0 := by
      intro h0
      exact hs i (by linarith)
    have hneR : (1 + (r i : ℝ)) ≠ 0 := by exact_mod_cast hne
    rw [Module.End.mem_eigenspace_iff]
    change (T z = (μ i) • z) ↔ z + (1 + (r i : ℝ)) * T z = 0
    rw [Rat.smul_def]
    have hμR : (μ i : ℝ) = -(1 + (r i : ℝ))⁻¹ := by
      simp only [μ]; push_cast; rfl
    rw [hμR]
    constructor
    · intro h
      rw [h]
      field_simp [hneR]
      ring
    · intro h
      have h1 : (1 + (r i : ℝ)) * T z = -z := by linarith
      apply mul_left_cancel₀ hneR
      rw [h1]
      field_simp [hneR]
  -- Linear independence of distinct eigenspaces by Finset induction
  have hlin_indep : ∀ (s : Finset (Fin k)) (zi : Fin k → ℝ),
      (∀ i ∈ s, zi i ∈ V i) → ∑ i ∈ s, zi i = 0 → ∀ i ∈ s, zi i = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _ _ _ hi; exact absurd hi (Finset.notMem_empty _)
    | @insert a t ha ih =>
      intro zi hzi hsum
      have hsum' : zi a + ∑ i ∈ t, zi i = 0 := by rwa [Finset.sum_insert ha] at hsum
      have hTsum : T (zi a) + ∑ i ∈ t, T (zi i) = 0 := by
        have := congrArg T hsum'
        simpa [map_add, map_sum] using this
      have hscaled : ∑ i ∈ t, (μ i - μ a) • zi i = 0 := by
        have hTa : T (zi a) = μ a • zi a :=
          Module.End.mem_eigenspace_iff.mp (hzi a (Finset.mem_insert_self a t))
        have hTt : ∑ i ∈ t, T (zi i) = ∑ i ∈ t, μ i • zi i :=
          Finset.sum_congr rfl fun i hi =>
            Module.End.mem_eigenspace_iff.mp (hzi i (Finset.mem_insert_of_mem hi))
        have h1 : μ a • zi a + ∑ i ∈ t, μ a • zi i = 0 := by
          rw [← Finset.smul_sum, ← smul_add, hsum', smul_zero]
        rw [hTa, hTt] at hTsum
        have h2 : ∑ i ∈ t, (μ i • zi i - μ a • zi i) = 0 := by
          rw [Finset.sum_sub_distrib]
          linarith
        simpa [sub_smul] using h2
      have hmem_scaled : ∀ i ∈ t, (μ i - μ a) • zi i ∈ V i := fun i hi =>
        Submodule.smul_mem _ _ (hzi i (Finset.mem_insert_of_mem hi))
      have hzero_t : ∀ i ∈ t, zi i = 0 := by
        intro i hi
        have h0 := ih (fun j => (μ j - μ a) • zi j) hmem_scaled hscaled i hi
        have hne : μ i - μ a ≠ 0 := sub_ne_zero.mpr (fun heq => ha (hμ_inj heq ▸ hi))
        exact (smul_eq_zero.mp h0).resolve_left hne
      have hzero_a : zi a = 0 := by
        have : ∑ i ∈ t, zi i = 0 := Finset.sum_eq_zero hzero_t
        linarith
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hit
      · exact hzero_a
      · exact hzero_t i hit
  -- Membership in a finite sup of submodules gives a sum representation
  have hmem_sup : ∀ (s : Finset (Fin k)) (u : ℝ), u ∈ s.sup V →
      ∃ zi : Fin k → ℝ, (∀ i ∈ s, zi i ∈ V i) ∧ u = ∑ i ∈ s, zi i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro u hu
      simp only [Finset.sup_empty, Submodule.mem_bot] at hu
      exact ⟨fun _ => 0, fun _ hi => absurd hi (Finset.notMem_empty _), by simp [hu]⟩
    | @insert a t ha ih =>
      intro u hu
      rw [Finset.sup_insert] at hu
      obtain ⟨ua, hua, ut, hut, rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨zi, hzi, rfl⟩ := ih ut hut
      refine ⟨fun i => if i = a then ua else zi i, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hit
        · simpa using hua
        · have hne : i ≠ a := fun h => ha (h ▸ hit)
          simpa [hne] using hzi i hit
      · rw [Finset.sum_insert ha]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ a := fun h => ha (h ▸ hi)
        simp [hne]
  obtain ⟨V0, hcompl⟩ := Submodule.exists_isCompl (Finset.univ.sup V)
  have hexists : ∀ z : ℝ, ∃ (z0 : ℝ) (zi : Fin k → ℝ),
      z0 ∈ V0 ∧ (∀ i, zi i ∈ V i) ∧ z = z0 + ∑ i, zi i := by
    intro z
    have hmem : z ∈ Finset.univ.sup V ⊔ V0 := by
      rw [hcompl.sup_eq_top]; trivial
    obtain ⟨u, hu, z0, hz0, huz⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨zi, hzi, rfl⟩ := hmem_sup Finset.univ u hu
    exact ⟨z0, zi, hz0, fun i => hzi i (Finset.mem_univ i), by rw [← huz, add_comm]⟩
  have hunique : ∀ (z0 : ℝ) (zi : Fin k → ℝ),
      z0 ∈ V0 → (∀ i, zi i ∈ V i) → z0 + ∑ i, zi i = 0 →
      z0 = 0 ∧ ∀ i, zi i = 0 := by
    intro z0 zi hz0 hzi hsum
    have hsum_mem : (∑ i, zi i) ∈ Finset.univ.sup V :=
      Submodule.sum_mem _ fun i _ =>
        (Finset.le_sup (f := V) (Finset.mem_univ i)) (hzi i)
    have hz0_eq : z0 = -(∑ i, zi i) := eq_neg_of_add_eq_zero_left hsum
    have hz0_in_sup : z0 ∈ Finset.univ.sup V := by
      rw [hz0_eq]; exact Submodule.neg_mem _ hsum_mem
    have hz0_zero : z0 = 0 := by
      have : z0 ∈ Finset.univ.sup V ⊓ V0 := ⟨hz0_in_sup, hz0⟩
      rw [hcompl.inf_eq_bot] at this
      exact this
    have hzi_sum : ∑ i, zi i = 0 := by linarith
    exact ⟨hz0_zero, fun i => hlin_indep Finset.univ zi (fun j _ => hzi j) hzi_sum i (Finset.mem_univ i)⟩
  let proj0 : ℝ → ℝ := fun z => (hexists z).choose
  let proj : Fin k → ℝ → ℝ := fun i z => (hexists z).choose_spec.choose i
  have hspec0 : ∀ z, proj0 z ∈ V0 := fun z => (hexists z).choose_spec.choose_spec.1
  have hspeci : ∀ z i, proj i z ∈ V i := fun z i => (hexists z).choose_spec.choose_spec.2.1 i
  have hspec_eq : ∀ z, z = proj0 z + ∑ i, proj i z := fun z =>
    (hexists z).choose_spec.choose_spec.2.2
  refine ⟨proj0, proj, hspec_eq, fun i z₁ z₂ => ?_⟩
  have hdiff_iff : z₁ + (1 + (r i : ℝ)) * T z₁ = z₂ + (1 + (r i : ℝ)) * T z₂ ↔
      z₁ - z₂ ∈ V i := by
    rw [hmem_V i (z₁ - z₂), map_sub]
    constructor <;> intro h <;> linarith
  rw [hdiff_iff]
  constructor
  · intro hmem
    let d0 := proj0 z₁ - proj0 z₂
    let di : Fin k → ℝ := fun j => if j = i then proj j z₁ - proj j z₂ - (z₁ - z₂)
      else proj j z₁ - proj j z₂
    have hd0 : d0 ∈ V0 := Submodule.sub_mem _ (hspec0 z₁) (hspec0 z₂)
    have hdi : ∀ j, di j ∈ V j := by
      intro j
      dsimp only [di]
      split_ifs with hji
      · subst hji
        exact Submodule.sub_mem _ (Submodule.sub_mem _ (hspeci z₁ j) (hspeci z₂ j)) hmem
      · exact Submodule.sub_mem _ (hspeci z₁ j) (hspeci z₂ j)
    have hdsum : d0 + ∑ j, di j = 0 := by
      have h1 := hspec_eq z₁
      have h2 := hspec_eq z₂
      have hsum_di : ∑ j, di j = (∑ j, (proj j z₁ - proj j z₂)) - (z₁ - z₂) := by
        rw [← Finset.add_sum_erase Finset.univ di (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ (fun j => proj j z₁ - proj j z₂) (Finset.mem_univ i)]
        have hrest : ∑ j ∈ Finset.univ.erase i, di j =
            ∑ j ∈ Finset.univ.erase i, (proj j z₁ - proj j z₂) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          simp [di, (Finset.mem_erase.mp hj).1]
        rw [hrest]
        simp only [di, ↓reduceIte]
        ring
      rw [hsum_di, Finset.sum_sub_distrib]
      dsimp only [d0]
      linarith
    obtain ⟨hd0_zero, hdi_zero⟩ := hunique d0 di hd0 hdi hdsum
    refine ⟨sub_eq_zero.mp hd0_zero, fun j hji => ?_⟩
    have := hdi_zero j
    simp only [di, if_neg hji] at this
    exact sub_eq_zero.mp this
  · rintro ⟨h0, hj⟩
    have h1 := hspec_eq z₁
    have h2 := hspec_eq z₂
    have hdiff : z₁ - z₂ = proj i z₁ - proj i z₂ := by
      have hsum : ∑ j, (proj j z₁ - proj j z₂) = proj i z₁ - proj i z₂ := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hzero : ∑ j ∈ Finset.univ.erase i, (proj j z₁ - proj j z₂) = 0 := by
          apply Finset.sum_eq_zero
          intro j hje
          rw [hj j (Finset.mem_erase.mp hje).1, sub_self]
        rw [hzero, add_zero]
      rw [Finset.sum_sub_distrib] at hsum
      linarith
    rw [hdiff]
    exact Submodule.sub_mem _ (hspeci z₁ i) (hspeci z₂ i)

end OMA.Proof_aist_arithmetic_kakeya_conjecture_R2_H1

theorem OMA.solution : OMA.R_aist_arithmetic_kakeya_conjecture_R2.H1 := by
  classical
  intro n k hk r hr hs w x y hw hm T
  open OMA.Proof_aist_arithmetic_kakeya_conjecture_R2_H1 in
  let Z : Fin n → ℝ := fun j => x j - y j
  let U : Fin n → ℝ := fun j => y j - T (Z j)
  obtain ⟨proj0, proj, hdecomp, hL_iff⟩ := eigenspace_decomp r hr hs T
  let tup (S : Finset (Fin k)) (a : Fin n) : ℝ × ℝ × (S → ℝ) :=
    (U a, proj0 (Z a), fun j => proj j.1 (Z a))
  let f : Finset (Fin k) → ℝ := fun S => H w (tup S) - H w U
  have hf0 : 0 ≤ f ∅ := by
    dsimp only [f]
    have := H_le_of_factor hw (tup ∅) U (fun i j hij => (Prod.mk.inj hij).1)
    linarith
  have hfsub : ∀ S₁ S₂ : Finset (Fin k), f (S₁ ∪ S₂) + f (S₁ ∩ S₂) ≤ f S₁ + f S₂ := by
    intro S₁ S₂
    dsimp only [f]
    have hsm := H_submodular hw
      (fun a => (fun j : S₁ => proj j.1 (Z a)))
      (tup (S₁ ∩ S₂))
      (fun a => (fun j : S₂ => proj j.1 (Z a)))
    have h1 : H w (fun a => (((fun j : S₁ => proj j.1 (Z a)), tup (S₁ ∩ S₂) a),
        (fun j : S₂ => proj j.1 (Z a)))) = H w (tup (S₁ ∪ S₂)) := by
      refine H_congr_fibers w _ _ fun a b => ?_
      simp only [tup, Prod.mk.injEq, funext_iff, Subtype.forall, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ⟨⟨hS1, hU, h0, _⟩, hS2⟩
        refine ⟨hU, h0, fun j hj => ?_⟩
        rcases hj with hj1 | hj2
        · exact hS1 j hj1
        · exact hS2 j hj2
      · rintro ⟨hU, h0, hU12⟩
        exact ⟨⟨fun j hj => hU12 j (Or.inl hj), hU, h0, fun j hj => hU12 j (Or.inl hj.1)⟩,
          fun j hj => hU12 j (Or.inr hj)⟩
    have h2 : H w (fun a => ((fun j : S₁ => proj j.1 (Z a)), tup (S₁ ∩ S₂) a)) =
        H w (tup S₁) := by
      refine H_congr_fibers w _ _ fun a b => ?_
      simp only [tup, Prod.mk.injEq, funext_iff, Subtype.forall, Finset.mem_inter]
      constructor
      · rintro ⟨hS1, hU, h0, _⟩; exact ⟨hU, h0, hS1⟩
      · rintro ⟨hU, h0, hS1⟩; exact ⟨hS1, hU, h0, fun j hj => hS1 j hj.1⟩
    have h3 : H w (fun a => (tup (S₁ ∩ S₂) a, (fun j : S₂ => proj j.1 (Z a)))) =
        H w (tup S₂) := by
      refine H_congr_fibers w _ _ fun a b => ?_
      simp only [tup, Prod.mk.injEq, funext_iff, Subtype.forall, Finset.mem_inter]
      constructor
      · rintro ⟨⟨hU, h0, _⟩, hS2⟩; exact ⟨hU, h0, hS2⟩
      · rintro ⟨hU, h0, hS2⟩; exact ⟨⟨hU, h0, fun j hj => hS2 j hj.2⟩, hS2⟩
    linarith
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hhan := han_submodular f hf0 hfsub Finset.univ hne
  rw [Finset.card_univ, Fintype.card_fin] at hhan
  have hf_univ : H w Z - H w U ≤ f Finset.univ := by
    dsimp only [f]
    have hle : H w Z ≤ H w (tup Finset.univ) := by
      refine H_le_of_factor hw (tup Finset.univ) Z fun a b hab => ?_
      simp only [tup, Prod.mk.injEq, funext_iff, Subtype.forall] at hab
      rw [hdecomp (Z a), hdecomp (Z b), hab.2.1]
      congr 1
      refine Finset.sum_congr rfl fun j _ => hab.2.2 j (Finset.mem_univ j)
    linarith
  have hf_erase : ∀ i : Fin k, f (Finset.univ.erase i) ≤
      H w (fun a => x a + (r i : ℝ) * y a) := by
    intro i
    dsimp only [f]
    let W : Fin n → ℝ := fun a => x a + (r i : ℝ) * y a
    have hW_eq : ∀ a, W a = (1 + (r i : ℝ)) * U a + (Z a + (1 + (r i : ℝ)) * T (Z a)) := by
      intro a
      simp only [W, U, Z]
      ring
    have heq_ent : H w (tup (Finset.univ.erase i)) = H w (fun a => (U a, W a)) := by
      refine H_congr_fibers w _ _ fun a b => ?_
      simp only [tup, Prod.mk.injEq, funext_iff, Subtype.forall, Finset.mem_erase,
        Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hU, h0, hj⟩
        refine ⟨hU, ?_⟩
        rw [hW_eq a, hW_eq b, hU, (hL_iff i (Z a) (Z b)).mpr ⟨h0, hj⟩]
      · rintro ⟨hU, hW⟩
        have hL : Z a + (1 + (r i : ℝ)) * T (Z a) = Z b + (1 + (r i : ℝ)) * T (Z b) := by
          rw [hW_eq a, hW_eq b, hU] at hW
          linarith
        obtain ⟨h0, hj⟩ := (hL_iff i (Z a) (Z b)).mp hL
        exact ⟨hU, h0, hj⟩
    rw [heq_ent]
    have hpair := H_pair_le hw hm U W
    linarith
  have hk1_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h1 : ((k : ℝ) - 1) * (H w Z - H w U) ≤ ((k : ℝ) - 1) * f Finset.univ :=
    mul_le_mul_of_nonneg_left hf_univ hk1_nonneg
  have h2 : ∑ i : Fin k, f (Finset.univ.erase i) ≤
      ∑ i : Fin k, H w (fun a => x a + (r i : ℝ) * y a) :=
    Finset.sum_le_sum fun i _ => hf_erase i
  simp only [← H_eq_entropy]
  exact le_trans h1 (le_trans hhan h2)
