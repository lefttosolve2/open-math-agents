import OMAStatements.S_mo_420301
import Mathlib

/-!
# Proof of MO 420301: Maximum number of cycles on regular graphs

We prove the Bregman-Minc permanent inequality via Radhakrishnan's (1997) random-order
entropy argument formulated purely with finite sums and `Real.log`, then double-count
pairs `(π, S)` of a directed `k`-cycle `π ∈ cycles G k` and an `L`-subset `S ⊆ Fin n`
of loop-allowed vertices containing all `n - k` fixed points of `π`.
-/

namespace OMA_Proof_mo_420301

open scoped Classical
open OMA.S_mo_420301

noncomputable section

/-- Sum of `Real.log m` for `m ∈ Icc 1 k` equals `Real.log (k!)`. -/
private lemma sum_Icc_log_eq_log_factorial (k : ℕ) :
    ∑ m ∈ Finset.Icc 1 k, Real.log (m : ℝ) = Real.log (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnot, ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]

/-- Number of elements of `R` at or after `u` in the ordering `τ`. -/
private def rankAfter {n : ℕ} (R : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) (u : Fin n) : ℕ :=
  (R.filter (fun w => τ.symm u ≤ τ.symm w)).card

private lemma rankAfter_pos {n : ℕ} {R : Finset (Fin n)} (τ : Equiv.Perm (Fin n))
    {u : Fin n} (hu : u ∈ R) : 1 ≤ rankAfter R τ u := by
  unfold rankAfter
  exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, le_rfl⟩⟩

private lemma rankAfter_le_card {n : ℕ} (R : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) (u : Fin n) :
    rankAfter R τ u ≤ R.card :=
  Finset.card_filter_le R _

/-- For fixed `τ`, `u ↦ rankAfter R τ u` is injective on `R`. -/
private lemma rankAfter_injOn {n : ℕ} (R : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) :
    Set.InjOn (rankAfter R τ) (R : Set (Fin n)) := by
  intro u hu v hv heq
  by_contra hne
  have hne' : τ.symm u ≠ τ.symm v := fun h => hne (τ.symm.injective h)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have hss : R.filter (fun w => τ.symm v ≤ τ.symm w) ⊂ R.filter (fun w => τ.symm u ≤ τ.symm w) := by
      rw [Finset.ssubset_iff_of_subset (fun w hw => by
        simp only [Finset.mem_filter] at hw ⊢
        exact ⟨hw.1, hlt.le.trans hw.2⟩)]
      refine ⟨u, Finset.mem_filter.mpr ⟨hu, le_rfl⟩, ?_⟩
      simp only [Finset.mem_filter, not_and, not_le]
      intro _; exact hlt
    have hlt_card : rankAfter R τ v < rankAfter R τ u := Finset.card_lt_card hss
    omega
  · have hss : R.filter (fun w => τ.symm u ≤ τ.symm w) ⊂ R.filter (fun w => τ.symm v ≤ τ.symm w) := by
      rw [Finset.ssubset_iff_of_subset (fun w hw => by
        simp only [Finset.mem_filter] at hw ⊢
        exact ⟨hw.1, hgt.le.trans hw.2⟩)]
      refine ⟨v, Finset.mem_filter.mpr ⟨hv, le_rfl⟩, ?_⟩
      simp only [Finset.mem_filter, not_and, not_le]
      intro _; exact hgt
    have hlt_card : rankAfter R τ u < rankAfter R τ v := Finset.card_lt_card hss
    omega

/-- Summing `Real.log (rankAfter R τ u)` over `u ∈ R` yields `Real.log (R.card!)`. -/
private lemma sum_log_rankAfter_eq_log_factorial {n : ℕ} (R : Finset (Fin n))
    (τ : Equiv.Perm (Fin n)) :
    ∑ u ∈ R, Real.log (rankAfter R τ u : ℝ) = Real.log (R.card.factorial : ℝ) := by
  have himg_sub : R.image (rankAfter R τ) ⊆ Finset.Icc 1 R.card := by
    intro m hm
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_Icc.mpr ⟨rankAfter_pos τ hu, rankAfter_le_card R τ u⟩
  have himg_card : (R.image (rankAfter R τ)).card = R.card :=
    Finset.card_image_of_injOn (rankAfter_injOn R τ)
  have himg_eq : R.image (rankAfter R τ) = Finset.Icc 1 R.card := by
    refine Finset.eq_of_subset_of_card_le himg_sub ?_
    rw [himg_card, Nat.card_Icc]
    omega
  calc ∑ u ∈ R, Real.log (rankAfter R τ u : ℝ)
      = ∑ m ∈ R.image (rankAfter R τ), Real.log (m : ℝ) := by
          rw [Finset.sum_image (fun a ha b hb h => rankAfter_injOn R τ ha hb h)]
    _ = ∑ m ∈ Finset.Icc 1 R.card, Real.log (m : ℝ) := by rw [himg_eq]
    _ = Real.log (R.card.factorial : ℝ) := sum_Icc_log_eq_log_factorial R.card

/-- By `Equiv.swap i u` symmetry, averaging `Real.log (rankAfter R τ i)` over all `τ`
equals `(1 / R.card) * Real.log (R.card!)`. -/
private lemma sum_perm_log_rankAfter {n : ℕ} {R : Finset (Fin n)} {i : Fin n} (hi : i ∈ R) :
    (R.card : ℝ) * ∑ τ : Equiv.Perm (Fin n), Real.log (rankAfter R τ i : ℝ) =
      (n.factorial : ℝ) * Real.log (R.card.factorial : ℝ) := by
  have hsymm : ∀ u ∈ R,
      ∑ τ : Equiv.Perm (Fin n), Real.log (rankAfter R τ u : ℝ) =
        ∑ τ : Equiv.Perm (Fin n), Real.log (rankAfter R τ i : ℝ) := by
    intro u hu
    let φ : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.mulRight (Equiv.swap i u)
    refine Finset.sum_bij (fun τ _ => τ.trans (Equiv.swap i u)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro τ₁ _ τ₂ _ h
      refine Equiv.ext (fun x => ?_)
      have hx := congrArg (fun e : Equiv.Perm (Fin n) => e x) h
      simp only [Equiv.trans_apply] at hx
      exact (Equiv.swap i u).injective hx
    · intro τ _
      refine ⟨τ.trans (Equiv.swap i u), Finset.mem_univ _, Equiv.ext (fun x => ?_)⟩
      simp [Equiv.trans_apply]
    · intro τ _
      congr 1
      have hcard : rankAfter R τ u = rankAfter R (τ.trans (Equiv.swap i u)) i := by
        unfold rankAfter
        refine Finset.card_bij (fun w _ => Equiv.swap i u w) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter] at hw ⊢
          have hmem : Equiv.swap i u w ∈ R := by
            by_cases hwi : w = i
            · subst hwi; simpa using hu
            · by_cases hwu : w = u
              · subst hwu; simpa using hi
              · rw [Equiv.swap_apply_of_ne_of_ne hwi hwu]; exact hw.1
          refine ⟨hmem, ?_⟩
          simp only [Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_left,
            Equiv.swap_apply_self]
          exact hw.2
        · intro w₁ _ w₂ _ h
          exact (Equiv.swap i u).injective h
        · intro w' hw'
          simp only [Finset.mem_filter] at hw'
          refine ⟨Equiv.swap i u w', ?_, by simp⟩
          simp only [Finset.mem_filter]
          have hmem : Equiv.swap i u w' ∈ R := by
            by_cases hwi : w' = i
            · subst hwi; simpa using hu
            · by_cases hwu : w' = u
              · subst hwu; simpa using hi
              · rw [Equiv.swap_apply_of_ne_of_ne hwi hwu]; exact hw'.1
          refine ⟨hmem, ?_⟩
          have hle := hw'.2
          simp only [Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_left] at hle
          exact hle
      exact congrArg (Nat.cast (R := ℝ)) hcard
  calc (R.card : ℝ) * ∑ τ : Equiv.Perm (Fin n), Real.log (rankAfter R τ i : ℝ)
      = ∑ u ∈ R, ∑ τ : Equiv.Perm (Fin n), Real.log (rankAfter R τ i : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ u ∈ R, ∑ τ : Equiv.Perm (Fin n), Real.log (rankAfter R τ u : ℝ) := by
          refine Finset.sum_congr rfl (fun u hu => (hsymm u hu).symm)
    _ = ∑ τ : Equiv.Perm (Fin n), ∑ u ∈ R, Real.log (rankAfter R τ u : ℝ) := Finset.sum_comm
    _ = ∑ τ : Equiv.Perm (Fin n), Real.log (R.card.factorial : ℝ) := by
          refine Finset.sum_congr rfl (fun τ _ => sum_log_rankAfter_eq_log_factorial R τ)
    _ = (n.factorial : ℝ) * Real.log (R.card.factorial : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm,
            Fintype.card_fin]

/-- Prefix class of `σ` in `Ω` under row order `τ` up to step `t`. -/
private def prefSet {n : ℕ} (Ω : Finset (Equiv.Perm (Fin n))) (τ : Equiv.Perm (Fin n))
    (t : ℕ) (σ : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Ω.filter (fun σ' => ∀ s : Fin n, s.val < t → σ' (τ s) = σ (τ s))

private lemma mem_prefSet_self {n : ℕ} {Ω : Finset (Equiv.Perm (Fin n))} (τ : Equiv.Perm (Fin n))
    (t : ℕ) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Ω) : σ ∈ prefSet Ω τ t σ :=
  Finset.mem_filter.mpr ⟨hσ, fun _ _ => rfl⟩

private lemma prefSet_eq_of_mem {n : ℕ} {Ω : Finset (Equiv.Perm (Fin n))} (τ : Equiv.Perm (Fin n))
    (t : ℕ) {σ₁ σ₂ : Equiv.Perm (Fin n)} (h : σ₁ ∈ prefSet Ω τ t σ₂) :
    prefSet Ω τ t σ₁ = prefSet Ω τ t σ₂ := by
  have hagree := (Finset.mem_filter.mp h).2
  ext σ'
  simp only [prefSet, Finset.mem_filter]
  constructor
  · rintro ⟨hmem, h1⟩; exact ⟨hmem, fun s hs => (h1 s hs).trans (hagree s hs)⟩
  · rintro ⟨hmem, h2⟩; exact ⟨hmem, fun s hs => (h2 s hs).trans (hagree s hs).symm⟩

private lemma prefSet_zero {n : ℕ} (Ω : Finset (Equiv.Perm (Fin n))) (τ : Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin n)) : prefSet Ω τ 0 σ = Ω := by
  ext σ'
  simp [prefSet]

private lemma prefSet_full {n : ℕ} {Ω : Finset (Equiv.Perm (Fin n))} (τ : Equiv.Perm (Fin n))
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Ω) : prefSet Ω τ n σ = {σ} := by
  ext σ'
  simp only [prefSet, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨_, h⟩
    refine Equiv.ext (fun x => ?_)
    have := h (τ.symm x) (τ.symm x).isLt
    simpa using this
  · rintro rfl
    exact ⟨hσ, fun _ _ => rfl⟩

private lemma prefSet_succ {n : ℕ} (Ω : Finset (Equiv.Perm (Fin n))) (τ : Equiv.Perm (Fin n))
    (k : Fin n) (σ : Equiv.Perm (Fin n)) :
    prefSet Ω τ (k.val + 1) σ = (prefSet Ω τ k.val σ).filter (fun σ' => σ' (τ k) = σ (τ k)) := by
  ext σ'
  simp only [prefSet, Finset.mem_filter]
  constructor
  · rintro ⟨hmem, h⟩
    exact ⟨⟨hmem, fun s hs => h s (Nat.lt_succ_of_lt hs)⟩, h k (Nat.lt_succ_self _)⟩
  · rintro ⟨⟨hmem, hlt⟩, heq⟩
    refine ⟨hmem, fun s hs => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h1 | h2
    · exact hlt s h1
    · have : s = k := Fin.ext h2
      subst this; exact heq

/-- Single-step entropy bound for fixed row ordering `τ` and step `k : Fin n`. -/
private lemma step_entropy_bound {n : ℕ} (M : Fin n → Fin n → Prop)
    (Ω : Finset (Equiv.Perm (Fin n))) (hΩ : ∀ σ ∈ Ω, ∀ i, M i (σ i))
    (τ : Equiv.Perm (Fin n)) (k : Fin n) :
    ∑ σ ∈ Ω, Real.log (((prefSet Ω τ k.val σ).card : ℝ) / ((prefSet Ω τ (k.val + 1) σ).card : ℝ)) ≤
      ∑ σ ∈ Ω, Real.log ((Finset.univ.filter (fun j => M (τ k) j ∧
        ∀ s : Fin n, s.val < k.val → j ≠ σ (τ s))).card : ℝ) := by
  let C : Equiv.Perm (Fin n) → Finset (Fin n) := fun σ =>
    (prefSet Ω τ k.val σ).image (fun σ' => σ' (τ k))
  let Avail : Equiv.Perm (Fin n) → Finset (Fin n) := fun σ =>
    Finset.univ.filter (fun j => M (τ k) j ∧ ∀ s : Fin n, s.val < k.val → j ≠ σ (τ s))
  -- Step 1: C σ ⊆ Avail σ for every σ ∈ Ω
  have hC_sub : ∀ σ ∈ Ω, C σ ⊆ Avail σ := by
    intro σ hσ j hj
    obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hσ'_Ω, hagree⟩ := Finset.mem_filter.mp hσ'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΩ σ' hσ'_Ω (τ k), fun s hs heq => ?_⟩
    have h1 : σ' (τ k) = σ' (τ s) := heq.trans (hagree s hs).symm
    have h2 : k = s := τ.injective (σ'.injective h1)
    omega
  have hC_pos : ∀ σ ∈ Ω, 0 < (C σ).card := fun σ hσ =>
    Finset.card_pos.mpr ⟨σ (τ k), Finset.mem_image_of_mem _ (mem_prefSet_self τ k.val hσ)⟩
  have hp1_pos : ∀ σ ∈ Ω, 0 < (prefSet Ω τ (k.val + 1) σ).card := fun σ hσ =>
    Finset.card_pos.mpr ⟨σ, mem_prefSet_self τ (k.val + 1) hσ⟩
  have hp0_pos : ∀ σ ∈ Ω, 0 < (prefSet Ω τ k.val σ).card := fun σ hσ =>
    Finset.card_pos.mpr ⟨σ, mem_prefSet_self τ k.val hσ⟩
  -- Step 2: ∑ σ ∈ Ω, |E(σ)| / (|F(σ)| * |C(σ)|) = |Ω|
  have hsum_ratio : ∑ σ ∈ Ω,
      ((prefSet Ω τ k.val σ).card : ℝ) /
        (((prefSet Ω τ (k.val + 1) σ).card : ℝ) * ((C σ).card : ℝ)) = (Ω.card : ℝ) := by
    have hfib1 := Finset.sum_fiberwise_of_maps_to
      (s := Ω) (t := Ω.image (prefSet Ω τ k.val)) (g := prefSet Ω τ k.val)
      (fun σ hσ => Finset.mem_image_of_mem _ hσ)
      (fun σ => ((prefSet Ω τ k.val σ).card : ℝ) /
        (((prefSet Ω τ (k.val + 1) σ).card : ℝ) * ((C σ).card : ℝ)))
    rw [← hfib1]
    have hEachE : ∀ E ∈ Ω.image (prefSet Ω τ k.val),
        ∑ σ ∈ Ω.filter (fun σ => prefSet Ω τ k.val σ = E),
          ((prefSet Ω τ k.val σ).card : ℝ) /
            (((prefSet Ω τ (k.val + 1) σ).card : ℝ) * ((C σ).card : ℝ)) = (E.card : ℝ) := by
      intro E hE
      obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.mp hE
      have hfil_eq : Ω.filter (fun σ => prefSet Ω τ k.val σ = prefSet Ω τ k.val σ₀) =
          prefSet Ω τ k.val σ₀ := by
        ext σ
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hσ, heq⟩; rw [← heq]; exact mem_prefSet_self τ k.val hσ
        · intro hmem
          exact ⟨(Finset.mem_filter.mp hmem).1, prefSet_eq_of_mem τ k.val hmem⟩
      rw [hfil_eq]
      let E0 := prefSet Ω τ k.val σ₀
      let CE := E0.image (fun σ' => σ' (τ k))
      have hCE_pos : (0 : ℝ) < (CE.card : ℝ) := by
        exact_mod_cast hC_pos σ₀ hσ₀
      have hfib2 := Finset.sum_fiberwise_of_maps_to
        (s := E0) (t := CE) (g := fun σ => σ (τ k))
        (fun σ hσ => Finset.mem_image_of_mem _ hσ)
        (fun σ => ((prefSet Ω τ k.val σ).card : ℝ) /
          (((prefSet Ω τ (k.val + 1) σ).card : ℝ) * ((C σ).card : ℝ)))
      rw [← hfib2]
      have hEachJ : ∀ j ∈ CE,
          ∑ σ ∈ E0.filter (fun σ => σ (τ k) = j),
            ((prefSet Ω τ k.val σ).card : ℝ) /
              (((prefSet Ω τ (k.val + 1) σ).card : ℝ) * ((C σ).card : ℝ)) =
            (E0.card : ℝ) / (CE.card : ℝ) := by
        intro j hj
        obtain ⟨σj, hσj, rfl⟩ := Finset.mem_image.mp hj
        let Fj := E0.filter (fun σ => σ (τ k) = σj (τ k))
        have hFj_pos : (0 : ℝ) < (Fj.card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨σj, Finset.mem_filter.mpr ⟨hσj, rfl⟩⟩)
        have hconst : ∀ σ ∈ Fj,
            ((prefSet Ω τ k.val σ).card : ℝ) /
              (((prefSet Ω τ (k.val + 1) σ).card : ℝ) * ((C σ).card : ℝ)) =
            (E0.card : ℝ) / ((Fj.card : ℝ) * (CE.card : ℝ)) := by
          intro σ hσ
          obtain ⟨hσ_E0, hσ_j⟩ := Finset.mem_filter.mp hσ
          have hEeq : prefSet Ω τ k.val σ = E0 := prefSet_eq_of_mem τ k.val hσ_E0
          have hFeq : prefSet Ω τ (k.val + 1) σ = Fj := by
            rw [prefSet_succ, hEeq]
            ext σ'; simp [Fj, hσ_j]
          have hCeq : C σ = CE := by dsimp only [C, CE]; rw [hEeq]
          rw [hEeq, hFeq, hCeq]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        field_simp [hFj_pos.ne', hCE_pos.ne']
      rw [Finset.sum_congr rfl hEachJ, Finset.sum_const, nsmul_eq_mul]
      field_simp [hCE_pos.ne']
      rfl
    rw [Finset.sum_congr rfl hEachE]
    have hcard_sum := Finset.sum_fiberwise_of_maps_to
      (s := Ω) (t := Ω.image (prefSet Ω τ k.val)) (g := prefSet Ω τ k.val)
      (fun σ hσ => Finset.mem_image_of_mem _ hσ) (fun _ => (1 : ℝ))
    have hEach1 : ∀ E ∈ Ω.image (prefSet Ω τ k.val),
        ∑ _σ ∈ Ω.filter (fun σ => prefSet Ω τ k.val σ = E), (1 : ℝ) = (E.card : ℝ) := by
      intro E hE
      obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.mp hE
      have hfil_eq : Ω.filter (fun σ => prefSet Ω τ k.val σ = prefSet Ω τ k.val σ₀) =
          prefSet Ω τ k.val σ₀ := by
        ext σ
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hσ, heq⟩; rw [← heq]; exact mem_prefSet_self τ k.val hσ
        · intro hmem
          exact ⟨(Finset.mem_filter.mp hmem).1, prefSet_eq_of_mem τ k.val hmem⟩
      rw [hfil_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← Finset.sum_congr rfl hEach1, hcard_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Step 3: apply log x ≤ x - 1 pointwise and sum
  have hlog_le : ∑ σ ∈ Ω,
      (Real.log (((prefSet Ω τ k.val σ).card : ℝ) / ((prefSet Ω τ (k.val + 1) σ).card : ℝ)) -
        Real.log ((C σ).card : ℝ)) ≤ 0 := by
    have hpt : ∀ σ ∈ Ω,
        Real.log (((prefSet Ω τ k.val σ).card : ℝ) / ((prefSet Ω τ (k.val + 1) σ).card : ℝ)) -
          Real.log ((C σ).card : ℝ) ≤
        ((prefSet Ω τ k.val σ).card : ℝ) /
          (((prefSet Ω τ (k.val + 1) σ).card : ℝ) * ((C σ).card : ℝ)) - 1 := by
      intro σ hσ
      have h0 : (0 : ℝ) < (prefSet Ω τ k.val σ).card := by exact_mod_cast hp0_pos σ hσ
      have h1 : (0 : ℝ) < (prefSet Ω τ (k.val + 1) σ).card := by exact_mod_cast hp1_pos σ hσ
      have hc : (0 : ℝ) < (C σ).card := by exact_mod_cast hC_pos σ hσ
      rw [← Real.log_div (div_pos h0 h1).ne' hc.ne', div_div]
      exact Real.log_le_sub_one_of_pos (div_pos h0 (mul_pos h1 hc))
    calc ∑ σ ∈ Ω, (Real.log (((prefSet Ω τ k.val σ).card : ℝ) / ((prefSet Ω τ (k.val + 1) σ).card : ℝ)) -
            Real.log ((C σ).card : ℝ))
        ≤ ∑ σ ∈ Ω, (((prefSet Ω τ k.val σ).card : ℝ) /
            (((prefSet Ω τ (k.val + 1) σ).card : ℝ) * ((C σ).card : ℝ)) - 1) :=
          Finset.sum_le_sum hpt
      _ = (∑ σ ∈ Ω, ((prefSet Ω τ k.val σ).card : ℝ) /
            (((prefSet Ω τ (k.val + 1) σ).card : ℝ) * ((C σ).card : ℝ))) -
          ∑ _σ ∈ Ω, (1 : ℝ) := Finset.sum_sub_distrib _ _
      _ = (Ω.card : ℝ) - (Ω.card : ℝ) := by rw [hsum_ratio, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = 0 := sub_self _
  rw [Finset.sum_sub_distrib, sub_nonpos] at hlog_le
  refine hlog_le.trans (Finset.sum_le_sum fun σ hσ => ?_)
  refine Real.log_le_log (by exact_mod_cast hC_pos σ hσ) ?_
  exact_mod_cast Finset.card_le_card (hC_sub σ hσ)

/-- Telescoping sum of log ratios over all steps `k : Fin n` equals `Real.log (Ω.card)`. -/
private lemma sum_step_log_ratio {n : ℕ} {Ω : Finset (Equiv.Perm (Fin n))} (τ : Equiv.Perm (Fin n))
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Ω) :
    ∑ k : Fin n, Real.log (((prefSet Ω τ k.val σ).card : ℝ) / ((prefSet Ω τ (k.val + 1) σ).card : ℝ)) =
      Real.log (Ω.card : ℝ) := by
  have hrew : ∀ k : Fin n,
      Real.log (((prefSet Ω τ k.val σ).card : ℝ) / ((prefSet Ω τ (k.val + 1) σ).card : ℝ)) =
        Real.log ((prefSet Ω τ k.val σ).card : ℝ) - Real.log ((prefSet Ω τ (k.val + 1) σ).card : ℝ) := by
    intro k
    have h0 : (0 : ℝ) < (prefSet Ω τ k.val σ).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨σ, mem_prefSet_self τ k.val hσ⟩
    have h1 : (0 : ℝ) < (prefSet Ω τ (k.val + 1) σ).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨σ, mem_prefSet_self τ (k.val + 1) hσ⟩
    exact Real.log_div h0.ne' h1.ne'
  simp_rw [hrew]
  rw [Fin.sum_univ_eq_sum_range (fun t => Real.log ((prefSet Ω τ t σ).card : ℝ) -
    Real.log ((prefSet Ω τ (t + 1) σ).card : ℝ)) n]
  have htel : ∀ m : ℕ,
      ∑ t ∈ Finset.range m, (Real.log ((prefSet Ω τ t σ).card : ℝ) -
        Real.log ((prefSet Ω τ (t + 1) σ).card : ℝ)) =
      Real.log ((prefSet Ω τ 0 σ).card : ℝ) - Real.log ((prefSet Ω τ m σ).card : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [htel n, prefSet_zero, prefSet_full τ hσ]
  simp

/-- The Bregman-Minc permanent inequality for a `0-1` matrix `M : Fin n → Fin n → Prop`. -/
private theorem bregman_minc {n : ℕ} (M : Fin n → Fin n → Prop) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, M i (σ i))).card : ℝ) ≤
      ∏ i : Fin n, rowFactor ((Finset.univ.filter (M i)).card) := by
  let Ω := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, M i (σ i))
  have hΩ_mem : ∀ σ ∈ Ω, ∀ i, M i (σ i) := fun σ hσ => (Finset.mem_filter.mp hσ).2
  by_cases hΩ_empty : Ω.card = 0
  · rw [hΩ_empty, Nat.cast_zero]
    refine Finset.prod_nonneg (fun i _ => ?_)
    unfold rowFactor
    positivity
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hΩ_empty)
  obtain ⟨σ₀, hσ₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hΩ_empty)
  let r : Fin n → ℕ := fun i => (Finset.univ.filter (M i)).card
  have hr_pos : ∀ i : Fin n, 0 < r i := fun i =>
    Finset.card_pos.mpr ⟨σ₀ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΩ_mem σ₀ hσ₀ i⟩⟩
  -- For every τ, |Ω| * log |Ω| ≤ ∑ σ ∈ Ω, ∑ i, log (rankAfter R_{σ, i} τ i)
  have hfixed_τ : ∀ τ : Equiv.Perm (Fin n),
      (Ω.card : ℝ) * Real.log (Ω.card : ℝ) ≤
        ∑ σ ∈ Ω, ∑ i : Fin n,
          Real.log (rankAfter ((Finset.univ.filter (M i)).image σ.symm) τ i : ℝ) := by
    intro τ
    have hstep_sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (fun k _ => step_entropy_bound M Ω hΩ_mem τ k)
    have hlhs_eq : ∑ k : Fin n, ∑ σ ∈ Ω,
        Real.log (((prefSet Ω τ k.val σ).card : ℝ) / ((prefSet Ω τ (k.val + 1) σ).card : ℝ)) =
        (Ω.card : ℝ) * Real.log (Ω.card : ℝ) := by
      rw [Finset.sum_comm]
      have hinner : ∀ σ ∈ Ω,
          ∑ k : Fin n, Real.log (((prefSet Ω τ k.val σ).card : ℝ) / ((prefSet Ω τ (k.val + 1) σ).card : ℝ)) =
            Real.log (Ω.card : ℝ) := fun σ hσ => sum_step_log_ratio τ hσ
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    rw [hlhs_eq, Finset.sum_comm] at hstep_sum
    refine hstep_sum.trans (le_of_eq (Finset.sum_congr rfl fun σ hσ => ?_))
    -- Re-index k ↦ i = τ k and match Avail with rankAfter
    refine Equiv.sum_comp τ (fun i =>
      Real.log (rankAfter ((Finset.univ.filter (M i)).image σ.symm) τ i : ℝ)) |>.symm.trans ?_ |> Eq.symm
    refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 1
    have hcard_eq : (Finset.univ.filter (fun j => M (τ k) j ∧
        ∀ s : Fin n, s.val < k.val → j ≠ σ (τ s))).card =
      rankAfter ((Finset.univ.filter (M (τ k))).image σ.symm) τ (τ k) := by
      unfold rankAfter
      refine Finset.card_bij (fun j _ => σ.symm j) ?_ ?_ ?_
      · intro j hj
        obtain ⟨_, hMj, hnot⟩ := Finset.mem_filter.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMj⟩), ?_⟩
        rw [Equiv.symm_apply_apply]
        by_contra hlt
        push Not at hlt
        have := hnot (τ.symm (σ.symm j)) hlt
        simp at this
      · intro j₁ _ j₂ _ h; exact σ.symm.injective h
      · intro w hw
        obtain ⟨hw_img, hle⟩ := Finset.mem_filter.mp hw
        obtain ⟨j, hj_M, rfl⟩ := Finset.mem_image.mp hw_img
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj_M).2, ?_⟩, rfl⟩
        intro s hs heq
        rw [Equiv.symm_apply_apply] at hle
        subst heq
        simp only [Equiv.symm_apply_apply] at hle
        exact not_lt_of_ge hle hs
    exact congrArg (Nat.cast (R := ℝ)) hcard_eq.symm
  -- Sum over all τ : Equiv.Perm (Fin n)
  have havg : (n.factorial : ℝ) * ((Ω.card : ℝ) * Real.log (Ω.card : ℝ)) ≤
      (n.factorial : ℝ) * ((Ω.card : ℝ) * ∑ i : Fin n, (1 / (r i : ℝ)) * Real.log ((r i).factorial : ℝ)) := by
    have hsum_τ := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (fun τ _ => hfixed_τ τ)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsum_τ
    refine hsum_τ.trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    have hinner_σ : ∀ σ ∈ Ω,
        ∑ τ : Equiv.Perm (Fin n), ∑ i : Fin n,
            Real.log (rankAfter ((Finset.univ.filter (M i)).image σ.symm) τ i : ℝ) =
          (n.factorial : ℝ) * ∑ i : Fin n, (1 / (r i : ℝ)) * Real.log ((r i).factorial : ℝ) := by
      intro σ hσ
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      let R := (Finset.univ.filter (M i)).image σ.symm
      have hiR : i ∈ R := by
        refine Finset.mem_image.mpr ⟨σ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΩ_mem σ hσ i⟩, ?_⟩
        simp
      have hRcard : R.card = r i := by
        dsimp only [R, r]
        exact Finset.card_image_of_injective _ σ.symm.injective
      have hrank := sum_perm_log_rankAfter hiR
      rw [hRcard] at hrank
      have hr_ne : (r i : ℝ) ≠ 0 := by exact_mod_cast (hr_pos i).ne'
      calc ∑ τ : Equiv.Perm (Fin n), Real.log (rankAfter R τ i : ℝ)
          = ((r i : ℝ) * ∑ τ : Equiv.Perm (Fin n), Real.log (rankAfter R τ i : ℝ)) / (r i : ℝ) := by
              field_simp [hr_ne]
        _ = ((n.factorial : ℝ) * Real.log ((r i).factorial : ℝ)) / (r i : ℝ) := by rw [hrank]
        _ = (n.factorial : ℝ) * (1 / (r i : ℝ) * Real.log ((r i).factorial : ℝ)) := by ring
    rw [Finset.sum_congr rfl hinner_σ, Finset.sum_const, nsmul_eq_mul]
    ring
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hlog_bound : Real.log (Ω.card : ℝ) ≤
      ∑ i : Fin n, (1 / (r i : ℝ)) * Real.log ((r i).factorial : ℝ) := by
    have h1 : (Ω.card : ℝ) * Real.log (Ω.card : ℝ) ≤
        (Ω.card : ℝ) * ∑ i : Fin n, (1 / (r i : ℝ)) * Real.log ((r i).factorial : ℝ) :=
      le_of_mul_le_mul_left havg hfac_pos
    exact le_of_mul_le_mul_left h1 hΩ_pos
  calc (Ω.card : ℝ) = Real.exp (Real.log (Ω.card : ℝ)) := (Real.exp_log hΩ_pos).symm
    _ ≤ Real.exp (∑ i : Fin n, (1 / (r i : ℝ)) * Real.log ((r i).factorial : ℝ)) :=
        Real.exp_le_exp.mpr hlog_bound
    _ = ∏ i : Fin n, Real.exp ((1 / (r i : ℝ)) * Real.log ((r i).factorial : ℝ)) :=
        Real.exp_sum _ _
    _ = ∏ i : Fin n, rowFactor (r i) := by
        refine Finset.prod_congr rfl (fun i _ => ?_)
        unfold rowFactor
        rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < ((r i).factorial : ℝ))]
        congr 1
        ring

/-- Main theorem of MO 420301 via Bregman-Minc and double-counting loop-augmented matrices. -/
private theorem main_proof :
    ∀ (n d k L : ℕ) (G : SimpleGraph (Fin n)), regular G d →
      3 ≤ k → k ≤ n → n - k ≤ L → L ≤ n →
      ((cycles G k).card : ℝ) * (k.choose (L - (n - k)) : ℝ) ≤
        (n.choose L : ℝ) * rowFactor d ^ (n - L) * rowFactor (d + 1) ^ L := by
  intro n d k L G hreg hk3 hkn hnkL hLn
  -- Double count pairs (π, S) where π ∈ cycles G k, S ∈ powersetCard L, and π uses edges of G ∪ loops(S)
  let powL : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard L
  let M : Finset (Fin n) → Fin n → Fin n → Prop := fun S i j => G.Adj i j ∨ (i ∈ S ∧ i = j)
  let permS : Finset (Fin n) → Finset (Equiv.Perm (Fin n)) := fun S =>
    Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, M S i (σ i))
  -- Lower bound: each π ∈ cycles G k belongs to permS S for at least k.choose (L - (n - k)) sets S ∈ powL
  have hlower : (cycles G k).card * k.choose (L - (n - k)) ≤
      ∑ S ∈ powL, (permS S).card := by
    have hcyc_count : ∀ π ∈ cycles G k,
        k.choose (L - (n - k)) ≤ (powL.filter (fun S => π ∈ permS S)).card := by
      intro π hπ
      have hπ_prop := (Finset.mem_filter.mp hπ).2
      have hsupp_card : π.support.card = k := hπ_prop.2.1
      have hadj : ∀ v ∈ π.support, G.Adj v (π v) := hπ_prop.2.2
      let F : Finset (Fin n) := Finset.univ \ π.support
      have hF_card : F.card = n - k := by
        dsimp only [F]
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hsupp_card]
      have hmap : ∀ T ∈ π.support.powersetCard (L - (n - k)),
          F ∪ T ∈ powL.filter (fun S => π ∈ permS S) := by
        intro T hT
        obtain ⟨hT_sub, hT_card⟩ := Finset.mem_powersetCard.mp hT
        have hdisj : Disjoint F T := by
          rw [Finset.disjoint_left]
          intro x hxF hxT
          exact (Finset.mem_sdiff.mp hxF).2 (hT_sub hxT)
        have hcard_union : (F ∪ T).card = L := by
          rw [Finset.card_union_of_disjoint hdisj, hF_card, hT_card]
          omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard_union⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
        by_cases hi : i ∈ π.support
        · exact Or.inl (hadj i hi)
        · refine Or.inr ⟨Finset.mem_union_left T (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩), ?_⟩
          have hfix : π i = i := by
            by_contra hne
            exact hi (Equiv.Perm.mem_support.mpr hne)
          exact hfix.symm
      have hinj : Set.InjOn (fun T => F ∪ T) (π.support.powersetCard (L - (n - k)) : Set (Finset (Fin n))) := by
        intro T₁ hT₁ T₂ hT₂ heq
        have hsub1 := (Finset.mem_powersetCard.mp hT₁).1
        have hsub2 := (Finset.mem_powersetCard.mp hT₂).1
        ext x
        have hx := Finset.ext_iff.mp heq x
        simp only [Finset.mem_union] at hx
        constructor
        · intro hx1
          have hnotF : x ∉ F := fun hF => (Finset.mem_sdiff.mp hF).2 (hsub1 hx1)
          exact (hx.mp (Or.inr hx1)).resolve_left hnotF
        · intro hx2
          have hnotF : x ∉ F := fun hF => (Finset.mem_sdiff.mp hF).2 (hsub2 hx2)
          exact (hx.mpr (Or.inr hx2)).resolve_left hnotF
      calc k.choose (L - (n - k))
          = (π.support.powersetCard (L - (n - k))).card := by
              rw [Finset.card_powersetCard, hsupp_card]
        _ = ((π.support.powersetCard (L - (n - k))).image (fun T => F ∪ T)).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ (powL.filter (fun S => π ∈ permS S)).card := by
              refine Finset.card_le_card (fun S hS => ?_)
              obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
              exact hmap T hT
    calc (cycles G k).card * k.choose (L - (n - k))
        = ∑ _π ∈ cycles G k, k.choose (L - (n - k)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ π ∈ cycles G k, (powL.filter (fun S => π ∈ permS S)).card :=
          Finset.sum_le_sum hcyc_count
      _ = ∑ π ∈ cycles G k, ∑ S ∈ powL, if π ∈ permS S then 1 else 0 := by
          refine Finset.sum_congr rfl (fun π _ => by rw [Finset.card_filter])
      _ = ∑ S ∈ powL, ∑ π ∈ cycles G k, if π ∈ permS S then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ S ∈ powL, ∑ π ∈ permS S, (1 : ℕ) := by
          refine Finset.sum_le_sum (fun S _ => ?_)
          rw [← Finset.card_filter, Finset.sum_const, smul_eq_mul, mul_one]
          exact Finset.card_le_card (fun π hπ => (Finset.mem_filter.mp hπ).2)
      _ = ∑ S ∈ powL, (permS S).card := by
          refine Finset.sum_congr rfl (fun S _ => by rw [Finset.sum_const, smul_eq_mul, mul_one])
  -- Upper bound: for each S ∈ powL, (permS S).card ≤ rowFactor d ^ (n - L) * rowFactor (d + 1) ^ L
  have hupper : ∀ S ∈ powL,
      ((permS S).card : ℝ) ≤ rowFactor d ^ (n - L) * rowFactor (d + 1) ^ L := by
    intro S hS
    have hScard : S.card = L := (Finset.mem_powersetCard.mp hS).2
    have hbreg : ((permS S).card : ℝ) ≤
        ∏ i : Fin n, rowFactor ((Finset.univ.filter (M S i)).card) := by
      have h1 := bregman_minc (M S)
      convert h1
    have hprod : ∏ i : Fin n, rowFactor ((Finset.univ.filter (M S i)).card) =
        rowFactor d ^ (n - L) * rowFactor (d + 1) ^ L := by
      have hdeg : ∀ i : Fin n,
          (Finset.univ.filter (M S i)).card = if i ∈ S then d + 1 else d := by
        intro i
        by_cases hi : i ∈ S
        · rw [if_pos hi]
          have hset : Finset.univ.filter (M S i) = insert i (Finset.univ.filter (G.Adj i)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, M, hi, true_and]
            tauto
          have hnot : i ∉ Finset.univ.filter (G.Adj i) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact G.loopless.irrefl i
          rw [hset, Finset.card_insert_of_notMem hnot, hreg i]
        · rw [if_neg hi]
          have hset : Finset.univ.filter (M S i) = Finset.univ.filter (G.Adj i) := by
            ext j
            simp [M, hi]
          rw [hset, hreg i]
      have hprod_eq : ∏ i : Fin n, rowFactor ((Finset.univ.filter (M S i)).card) =
          (∏ i ∈ Finset.univ \ S, rowFactor d) * (∏ i ∈ S, rowFactor (d + 1)) := by
        have hdisj : Disjoint (Finset.univ \ S) S := disjoint_sdiff_self_left
        have hsplit : (Finset.univ \ S) ∪ S = (Finset.univ : Finset (Fin n)) := by
          ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and]; tauto
        have hmul : (∏ i ∈ (Finset.univ \ S) ∪ S, rowFactor ((Finset.univ.filter (M S i)).card)) =
            (∏ i ∈ Finset.univ \ S, rowFactor ((Finset.univ.filter (M S i)).card)) *
              (∏ i ∈ S, rowFactor ((Finset.univ.filter (M S i)).card)) :=
          Finset.prod_union hdisj
        rw [hsplit] at hmul
        rw [hmul]
        congr 1
        · refine Finset.prod_congr rfl (fun i hi => ?_)
          have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
          rw [hdeg i, if_neg hnot]
        · refine Finset.prod_congr rfl (fun i hi => ?_)
          rw [hdeg i, if_pos hi]
      rw [hprod_eq, Finset.prod_const, Finset.prod_const,
        Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]
    exact hbreg.trans_eq hprod
  have hlower_real : ((cycles G k).card : ℝ) * (k.choose (L - (n - k)) : ℝ) ≤
      ∑ S ∈ powL, ((permS S).card : ℝ) := by
    exact_mod_cast hlower
  calc ((cycles G k).card : ℝ) * (k.choose (L - (n - k)) : ℝ)
      ≤ ∑ S ∈ powL, ((permS S).card : ℝ) := hlower_real
    _ ≤ ∑ _S ∈ powL, (rowFactor d ^ (n - L) * rowFactor (d + 1) ^ L) :=
        Finset.sum_le_sum hupper
    _ = (powL.card : ℝ) * (rowFactor d ^ (n - L) * rowFactor (d + 1) ^ L) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (n.choose L : ℝ) * rowFactor d ^ (n - L) * rowFactor (d + 1) ^ L := by
        dsimp only [powL]
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        ring

end

end OMA_Proof_mo_420301

theorem OMA.solution : type_of% @OMA.S_mo_420301.main :=
  OMA_Proof_mo_420301.main_proof
