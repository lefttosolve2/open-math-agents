import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R21.H3.R1.H2.R1.H1
-/

namespace OMA.Proof_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1_H2_R1_H1

private lemma greedy_step {N : ℕ} (hN : 0 < N) {A U : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hU : U ⊆ Finset.Icc 1 N) :
    ∃ s ∈ Finset.Icc 1 (2 * N),
      ((U.filter (fun x => ¬ ∃ b ∈ A, x + s = b + N)).card : ℝ) ≤
        (U.card : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) := by
  classical
  let T : Finset ℕ := Finset.Icc 1 (2 * N)
  have hTcard : T.card = 2 * N := by simp [T, Nat.card_Icc]
  have hsum : ∑ s ∈ T, (U.filter (fun x => ∃ b ∈ A, x + s = b + N)).card = U.card * A.card := by
    have h1 : ∑ s ∈ T, (U.filter (fun x => ∃ b ∈ A, x + s = b + N)).card =
        ∑ s ∈ T, ∑ x ∈ U, if (∃ b ∈ A, x + s = b + N) then 1 else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.card_filter]
    rw [h1, Finset.sum_comm]
    have hinner : ∀ x ∈ U, (∑ s ∈ T, if (∃ b ∈ A, x + s = b + N) then 1 else 0) = A.card := by
      intro x hx
      rw [← Finset.card_filter]
      have hxI := Finset.mem_Icc.mp (hU hx)
      refine Finset.card_bij (fun s _ => x + s - N) ?_ ?_ ?_
      · intro s hs
        rcases (Finset.mem_filter.mp hs).2 with ⟨b, hb, hbeq⟩
        have : x + s - N = b := by omega
        rwa [this]
      · intro s₁ hs₁ s₂ hs₂ heq
        rcases (Finset.mem_filter.mp hs₁).2 with ⟨b₁, _, hb₁⟩
        rcases (Finset.mem_filter.mp hs₂).2 with ⟨b₂, _, hb₂⟩
        omega
      · intro b hb
        have hbI := Finset.mem_Icc.mp (hA hb)
        refine ⟨b + N - x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          ⟨b, hb, by omega⟩⟩, by omega⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  have hTne : T.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨s₀, hs₀, hmax⟩ := Finset.exists_max_image T
    (fun s => (U.filter (fun x => ∃ b ∈ A, x + s = b + N)).card) hTne
  have hcov : U.card * A.card ≤ (2 * N) * (U.filter (fun x => ∃ b ∈ A, x + s₀ = b + N)).card := by
    calc
      U.card * A.card = ∑ s ∈ T, (U.filter (fun x => ∃ b ∈ A, x + s = b + N)).card := hsum.symm
      _ ≤ ∑ _s ∈ T, (U.filter (fun x => ∃ b ∈ A, x + s₀ = b + N)).card :=
          Finset.sum_le_sum fun s hs => hmax s hs
      _ = (2 * N) * (U.filter (fun x => ∃ b ∈ A, x + s₀ = b + N)).card := by
          rw [Finset.sum_const, smul_eq_mul, hTcard]
  have hpart : (U.filter (fun x => ∃ b ∈ A, x + s₀ = b + N)).card +
      (U.filter (fun x => ¬ ∃ b ∈ A, x + s₀ = b + N)).card = U.card :=
    Finset.card_filter_add_card_filter_not _
  refine ⟨s₀, hs₀, ?_⟩
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hcovR : (U.card : ℝ) * (A.card : ℝ) ≤
      (2 * (N : ℝ)) * ((U.filter (fun x => ∃ b ∈ A, x + s₀ = b + N)).card : ℝ) := by
    exact_mod_cast hcov
  have hpartR : ((U.filter (fun x => ∃ b ∈ A, x + s₀ = b + N)).card : ℝ) +
      ((U.filter (fun x => ¬ ∃ b ∈ A, x + s₀ = b + N)).card : ℝ) = (U.card : ℝ) := by
    exact_mod_cast hpart
  have hdiv : (U.card : ℝ) * ((A.card : ℝ) / (2 * (N : ℝ))) ≤
      ((U.filter (fun x => ∃ b ∈ A, x + s₀ = b + N)).card : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ h2Npos]
    linarith
  linarith

private lemma greedy_iter {N : ℕ} (hN : 0 < N) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    ∀ m : ℕ, ∃ shift : Fin m → ℕ,
      (((Finset.Icc 1 N).filter (fun x => ¬ ∃ j : Fin m, ∃ b ∈ A, x + shift j = b + N)).card : ℝ) ≤
        (N : ℝ) * Real.exp (-((m : ℝ) * (A.card : ℝ)) / (2 * (N : ℝ))) := by
  classical
  intro m
  induction m with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp [Nat.card_Icc]
  | succ m ih =>
    obtain ⟨sh, hsh⟩ := ih
    let U : Finset ℕ := (Finset.Icc 1 N).filter (fun x => ¬ ∃ j : Fin m, ∃ b ∈ A, x + sh j = b + N)
    obtain ⟨s₀, _, hs₀⟩ := greedy_step hN hA
      (Finset.filter_subset (fun x => ¬ ∃ j : Fin m, ∃ b ∈ A, x + sh j = b + N) (Finset.Icc 1 N))
    let sh' : Fin (m + 1) → ℕ := Fin.snoc sh s₀
    refine ⟨sh', ?_⟩
    have hfilt_eq : (Finset.Icc 1 N).filter (fun x => ¬ ∃ j : Fin (m + 1), ∃ b ∈ A, x + sh' j = b + N) =
        U.filter (fun x => ¬ ∃ b ∈ A, x + s₀ = b + N) := by
      ext x
      simp only [U, Finset.mem_filter]
      constructor
      · rintro ⟨hx, hnot⟩
        refine ⟨⟨hx, fun ⟨j, hb⟩ => hnot ⟨j.castSucc, by simpa [sh'] using hb⟩⟩,
          fun hb => hnot ⟨Fin.last m, by simpa [sh'] using hb⟩⟩
      · rintro ⟨⟨hx, hnot1⟩, hnot2⟩
        refine ⟨hx, fun ⟨j, hb⟩ => ?_⟩
        refine Fin.lastCases ?_ ?_ j hb
        · intro hb'; exact hnot2 (by simpa [sh'] using hb')
        · intro k hb'; exact hnot1 ⟨k, by simpa [sh'] using hb'⟩
    rw [hfilt_eq]
    have hexp1 : 1 - (A.card : ℝ) / (2 * (N : ℝ)) ≤ Real.exp (-(A.card : ℝ) / (2 * (N : ℝ))) := by
      have h := Real.add_one_le_exp (-(A.card : ℝ) / (2 * (N : ℝ)))
      linarith [show 1 - (A.card : ℝ) / (2 * (N : ℝ)) = -(A.card : ℝ) / (2 * (N : ℝ)) + 1 by ring]
    have hexp_nn : 0 ≤ Real.exp (-(A.card : ℝ) / (2 * (N : ℝ))) := (Real.exp_pos _).le
    have hU_nn : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
    have hstep1 : ((U.filter (fun x => ¬ ∃ b ∈ A, x + s₀ = b + N)).card : ℝ) ≤
        (U.card : ℝ) * Real.exp (-(A.card : ℝ) / (2 * (N : ℝ))) :=
      hs₀.trans (mul_le_mul_of_nonneg_left hexp1 hU_nn)
    have hstep2 : (U.card : ℝ) * Real.exp (-(A.card : ℝ) / (2 * (N : ℝ))) ≤
        ((N : ℝ) * Real.exp (-((m : ℝ) * (A.card : ℝ)) / (2 * (N : ℝ)))) *
          Real.exp (-(A.card : ℝ) / (2 * (N : ℝ))) :=
      mul_le_mul_of_nonneg_right hsh hexp_nn
    have hcomb : ((N : ℝ) * Real.exp (-((m : ℝ) * (A.card : ℝ)) / (2 * (N : ℝ)))) *
        Real.exp (-(A.card : ℝ) / (2 * (N : ℝ))) =
        (N : ℝ) * Real.exp (-(((m + 1 : ℕ) : ℝ) * (A.card : ℝ)) / (2 * (N : ℝ))) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2; push_cast; ring
    exact hstep1.trans (hstep2.trans hcomb.le)

private lemma main_proof : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1_H2_R1.H1 := by
  classical
  intro N R hR hRne
  have hNpos : 0 < N := by
    obtain ⟨b, hb⟩ := hRne
    have := Finset.mem_Icc.mp (hR hb)
    omega
  have hRpos : 0 < R.card := Finset.card_pos.mpr hRne
  have hRleN : R.card ≤ N := (Finset.card_le_card hR).trans (by simp [Nat.card_Icc])
  set L : ℕ := Nat.log 2 N + 1
  have hN_lt_2L : N < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) N
  have hlog_lt : Real.log (N : ℝ) < (L : ℝ) := by
    have hNposR : (0 : ℝ) < (N : ℝ) := by positivity
    have hltR : (N : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast hN_lt_2L
    have h1 : Real.log (N : ℝ) < Real.log ((2 : ℝ) ^ L) := Real.log_lt_log hNposR hltR
    rw [Real.log_pow] at h1
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    nlinarith
  set m : ℕ := (2 * N * L) / R.card + 1
  have hmR_gt : 2 * N * L < m * R.card := by
    have := Nat.lt_div_mul_add hRpos (a := 2 * N * L)
    dsimp [m]
    linarith [show (2 * N * L / R.card + 1) * R.card = 2 * N * L / R.card * R.card + R.card by ring]
  have hmR_le : m * R.card ≤ 4 * N * L := by
    have h1 : 2 * N * L / R.card * R.card ≤ 2 * N * L := Nat.div_mul_le_self _ _
    have h2 : R.card ≤ 2 * N * L := by
      have : 1 ≤ L := by omega
      nlinarith
    dsimp [m]
    nlinarith
  obtain ⟨shift, hshift⟩ := greedy_iter hNpos hR m
  have hexp_lt : (N : ℝ) * Real.exp (-((m : ℝ) * (R.card : ℝ)) / (2 * (N : ℝ))) < 1 := by
    have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    have hmR_gtR : 2 * (N : ℝ) * (L : ℝ) < (m : ℝ) * (R.card : ℝ) := by exact_mod_cast hmR_gt
    have harg : -((m : ℝ) * (R.card : ℝ)) / (2 * (N : ℝ)) < -Real.log (N : ℝ) := by
      rw [div_lt_iff₀ h2Npos]
      nlinarith
    have h1 : Real.exp (-((m : ℝ) * (R.card : ℝ)) / (2 * (N : ℝ))) < Real.exp (-Real.log (N : ℝ)) :=
      Real.exp_lt_exp.mpr harg
    have hNposR : (0 : ℝ) < (N : ℝ) := by positivity
    have h2 : (N : ℝ) * Real.exp (-Real.log (N : ℝ)) = 1 := by
      rw [Real.exp_neg, Real.exp_log hNposR, mul_inv_cancel₀ hNposR.ne']
    calc
      (N : ℝ) * Real.exp (-((m : ℝ) * (R.card : ℝ)) / (2 * (N : ℝ)))
          < (N : ℝ) * Real.exp (-Real.log (N : ℝ)) := mul_lt_mul_of_pos_left h1 hNposR
      _ = 1 := h2
  have hcard0 : ((Finset.Icc 1 N).filter (fun x => ¬ ∃ j : Fin m, ∃ b ∈ R, x + shift j = b + N)).card = 0 := by
    have hlt1 : (((Finset.Icc 1 N).filter (fun x => ¬ ∃ j : Fin m, ∃ b ∈ R, x + shift j = b + N)).card : ℝ) < 1 :=
      lt_of_le_of_lt hshift hexp_lt
    have hlt1N : ((Finset.Icc 1 N).filter (fun x => ¬ ∃ j : Fin m, ∃ b ∈ R, x + shift j = b + N)).card < 1 := by
      exact_mod_cast hlt1
    omega
  let S : Finset ℤ := Finset.univ.image (fun j : Fin m => (shift j : ℤ) - (N : ℤ))
  have hScard : S.card ≤ m := (Finset.card_image_le).trans (by simp)
  refine ⟨S, (Nat.mul_le_mul_right _ hScard).trans hmR_le, fun x hx => ?_⟩
  have hcov : ∃ j : Fin m, ∃ b ∈ R, x + shift j = b + N := by
    by_contra hnot
    have hmem : x ∈ (Finset.Icc 1 N).filter (fun x => ¬ ∃ j : Fin m, ∃ b ∈ R, x + shift j = b + N) :=
      Finset.mem_filter.mpr ⟨hx, hnot⟩
    have hpos := Finset.card_pos.mpr ⟨x, hmem⟩
    omega
  obtain ⟨j, b, hb, hbeq⟩ := hcov
  refine ⟨(shift j : ℤ) - (N : ℤ), Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, b, hb, ?_⟩
  omega

end OMA.Proof_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1_H2_R1.H1 := OMA.Proof_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1_H2_R1_H1.main_proof
