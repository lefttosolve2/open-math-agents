import OMAStatements.S_arxiv_2206_04235
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OMA.S_arxiv_2206_04235

private lemma bernoulli_true (q : unitInterval) :
    bernoulliMeasure true false q {true} = ENNReal.ofReal (q : ℝ) := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem q (MeasurableSet.singleton true) rfl (by decide)]
  exact (ENNReal.ofReal_eq_coe_nnreal q.2.1).symm

private lemma bernoulli_false (q : unitInterval) :
    bernoulliMeasure true false q {false} = ENNReal.ofReal (1 - (q : ℝ)) := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem q (MeasurableSet.singleton false) (by decide) rfl]
  have h1 : ((unitInterval.symm q : unitInterval) : ℝ) = 1 - (q : ℝ) := rfl
  rw [← h1]
  exact (ENNReal.ofReal_eq_coe_nnreal (unitInterval.symm q).2.1).symm

private def tieD (x t : ℤ) (d : ℕ) : Set (ℤ × ℤ → Bool) :=
  {ω | ω (x, t) = true ∧ ω (x + (d : ℤ), t + 1) = true ∧ ω (x - (d : ℤ), t + 1) = true ∧
    ∀ y : ℤ, |y| < (d : ℤ) → ω (x + y, t + 1) = false}

private lemma tieD_as_pi (x t : ℤ) {d : ℕ} (hd : 0 < d) :
    let mid : Finset (ℤ × ℤ) := (Finset.Ioo (-(d : ℤ)) (d : ℤ)).image (fun y => (x + y, t + 1))
    let S : Finset (ℤ × ℤ) := insert (x, t) (insert (x + (d : ℤ), t + 1) (insert (x - (d : ℤ), t + 1) mid))
    let F : ℤ × ℤ → Set Bool := fun z =>
      if z = (x, t) ∨ z = (x + (d : ℤ), t + 1) ∨ z = (x - (d : ℤ), t + 1) then {true} else {false}
    tieD x t d = Set.pi (S : Set (ℤ × ℤ)) F := by
  intro mid S F
  ext ω
  simp only [tieD, Set.mem_setOf_eq, Set.mem_pi, Finset.mem_coe, S, mid, F,
    Finset.mem_insert, Finset.mem_image, Finset.mem_Ioo]
  constructor
  · rintro ⟨h0, hp, hm, hmid⟩ z hz
    rcases hz with rfl | rfl | rfl | ⟨y, ⟨hylo, hyhi⟩, rfl⟩
    · simp [h0]
    · simp [hp]
    · simp [hm]
    · have hne1 : (x + y, t + 1) ≠ (x, t) := by intro h; rcases Prod.mk.inj h with ⟨_, h2⟩; omega
      have hne2 : (x + y, t + 1) ≠ (x + (d : ℤ), t + 1) := by intro h; rcases Prod.mk.inj h with ⟨h1, _⟩; omega
      have hne3 : (x + y, t + 1) ≠ (x - (d : ℤ), t + 1) := by intro h; rcases Prod.mk.inj h with ⟨h1, _⟩; omega
      simp only [hne1, hne2, hne3, or_self, ↓reduceIte, Set.mem_singleton_iff]
      exact hmid y (abs_lt.mpr ⟨hylo, hyhi⟩)
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using h (x, t) (Or.inl rfl)
    · simpa using h (x + (d : ℤ), t + 1) (Or.inr (Or.inl rfl))
    · simpa using h (x - (d : ℤ), t + 1) (Or.inr (Or.inr (Or.inl rfl)))
    · intro y hy
      rcases abs_lt.mp hy with ⟨hylo, hyhi⟩
      have hz := h (x + y, t + 1) (Or.inr (Or.inr (Or.inr ⟨y, ⟨hylo, hyhi⟩, rfl⟩)))
      have hne1 : (x + y, t + 1) ≠ (x, t) := by intro h'; rcases Prod.mk.inj h' with ⟨_, h2⟩; omega
      have hne2 : (x + y, t + 1) ≠ (x + (d : ℤ), t + 1) := by intro h'; rcases Prod.mk.inj h' with ⟨h1, _⟩; omega
      have hne3 : (x + y, t + 1) ≠ (x - (d : ℤ), t + 1) := by intro h'; rcases Prod.mk.inj h' with ⟨h1, _⟩; omega
      simpa [hne1, hne2, hne3] using hz

private lemma measurableSet_tieD (x t : ℤ) {d : ℕ} (hd : 0 < d) :
    MeasurableSet (tieD x t d) := by
  rw [tieD_as_pi x t hd]
  exact MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => trivial)

private lemma measure_tieD (p : unitInterval) (x t : ℤ) {d : ℕ} (hd : 0 < d) :
    Measure.infinitePi (fun _ : ℤ × ℤ => bernoulliMeasure true false p) (tieD x t d) =
      ENNReal.ofReal (p : ℝ) ^ 3 * ENNReal.ofReal (1 - (p : ℝ)) ^ (2 * d - 1) := by
  rw [tieD_as_pi x t hd]
  set mid : Finset (ℤ × ℤ) := (Finset.Ioo (-(d : ℤ)) (d : ℤ)).image (fun y => (x + y, t + 1))
  set S : Finset (ℤ × ℤ) := insert (x, t) (insert (x + (d : ℤ), t + 1) (insert (x - (d : ℤ), t + 1) mid))
  set F : ℤ × ℤ → Set Bool := fun z =>
    if z = (x, t) ∨ z = (x + (d : ℤ), t + 1) ∨ z = (x - (d : ℤ), t + 1) then {true} else {false}
  have hpi := Measure.infinitePi_pi (μ := fun _ : ℤ × ℤ => bernoulliMeasure true false p)
    (s := S) (t := F) (fun _ _ => trivial)
  rw [hpi]
  have h1 : (x, t) ∉ insert (x + (d : ℤ), t + 1) (insert (x - (d : ℤ), t + 1) mid) := by
    simp only [Finset.mem_insert, mid, Finset.mem_image]
    rintro (h | h | ⟨y, _, h⟩) <;> rcases Prod.mk.inj h with ⟨_, h2⟩ <;> omega
  have h2 : (x + (d : ℤ), t + 1) ∉ insert (x - (d : ℤ), t + 1) mid := by
    simp only [Finset.mem_insert, mid, Finset.mem_image, Finset.mem_Ioo]
    rintro (h | ⟨y, ⟨hlo, hhi⟩, h⟩) <;> rcases Prod.mk.inj h with ⟨h1, _⟩ <;> omega
  have h3 : (x - (d : ℤ), t + 1) ∉ mid := by
    simp only [mid, Finset.mem_image, Finset.mem_Ioo]
    rintro ⟨y, ⟨hlo, hhi⟩, h⟩
    rcases Prod.mk.inj h with ⟨h1, _⟩
    omega
  dsimp only [S]
  rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3]
  have hmid_prod :
      ∏ z ∈ mid, bernoulliMeasure true false p (F z) =
      ENNReal.ofReal (1 - (p : ℝ)) ^ (2 * d - 1) := by
    have hcongr : ∀ z ∈ mid,
        bernoulliMeasure true false p (F z) = ENNReal.ofReal (1 - (p : ℝ)) := by
      intro z hz
      simp only [mid, Finset.mem_image, Finset.mem_Ioo] at hz
      rcases hz with ⟨y, ⟨hlo, hhi⟩, rfl⟩
      have hne1 : (x + y, t + 1) ≠ (x, t) := by intro h; rcases Prod.mk.inj h with ⟨_, h2⟩; omega
      have hne2 : (x + y, t + 1) ≠ (x + (d : ℤ), t + 1) := by intro h; rcases Prod.mk.inj h with ⟨h1, _⟩; omega
      have hne3 : (x + y, t + 1) ≠ (x - (d : ℤ), t + 1) := by intro h; rcases Prod.mk.inj h with ⟨h1, _⟩; omega
      dsimp only [F]
      simp only [hne1, hne2, hne3, or_self, ↓reduceIte]
      exact bernoulli_false p
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
    congr 1
    rw [Finset.card_image_of_injective]
    · rw [Int.card_Ioo]
      omega
    · intro a b hab
      rcases Prod.mk.inj hab with ⟨h1, _⟩
      omega
  rw [hmid_prod]
  dsimp only [F]
  simp only [true_or, or_true, ↓reduceIte, bernoulli_true p]
  ring

private lemma pairwise_disjoint_tieD (x t : ℤ) :
    Pairwise (Function.onFun Disjoint fun k : ℕ => tieD x t (k + 1)) := by
  intro k1 k2 hne
  rw [Function.onFun, Set.disjoint_left]
  intro ω h1 h2
  rcases h1 with ⟨_, hp1, _, hm1⟩
  rcases h2 with ⟨_, hp2, _, hm2⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' : |((k1 + 1 : ℕ) : ℤ)| < ((k2 + 1 : ℕ) : ℤ) := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast Nat.succ_lt_succ hlt
    have hf := hm2 ((k1 + 1 : ℕ) : ℤ) hlt'
    rw [hp1] at hf
    exact Bool.noConfusion hf
  · have hlt' : |((k2 + 1 : ℕ) : ℤ)| < ((k1 + 1 : ℕ) : ℤ) := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast Nat.succ_lt_succ hgt
    have hf := hm1 ((k2 + 1 : ℕ) : ℤ) hlt'
    rw [hp2] at hf
    exact Bool.noConfusion hf

private lemma measure_open_and_tie (p : unitInterval) (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1)
    (x t : ℤ) :
    let μω := Measure.infinitePi (fun _ : ℤ × ℤ => bernoulliMeasure true false p)
    μω {ω | ω (x, t) = true ∧ ∃ d : ℕ, 0 < d ∧ ω (x + (d : ℤ), t + 1) = true ∧
      ω (x - (d : ℤ), t + 1) = true ∧ ∀ y : ℤ, |y| < (d : ℤ) → ω (x + y, t + 1) = false} =
    ENNReal.ofReal ((p : ℝ) ^ 2 * (1 - (p : ℝ)) / (2 - (p : ℝ))) := by
  intro μω
  have hunion : {ω | ω (x, t) = true ∧ ∃ d : ℕ, 0 < d ∧ ω (x + (d : ℤ), t + 1) = true ∧
      ω (x - (d : ℤ), t + 1) = true ∧ ∀ y : ℤ, |y| < (d : ℤ) → ω (x + y, t + 1) = false} =
      ⋃ k : ℕ, tieD x t (k + 1) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, tieD]
    constructor
    · rintro ⟨h0, d, hd, hp, hm, hmid⟩
      refine ⟨d - 1, ?_⟩
      have hd' : d - 1 + 1 = d := Nat.sub_add_cancel hd
      rw [hd']
      exact ⟨h0, hp, hm, hmid⟩
    · rintro ⟨k, h0, hp, hm, hmid⟩
      exact ⟨h0, k + 1, Nat.succ_pos k, hp, hm, hmid⟩
  rw [hunion, measure_iUnion (pairwise_disjoint_tieD x t) (fun k => measurableSet_tieD x t (Nat.succ_pos k))]
  have hterm : ∀ k : ℕ, μω (tieD x t (k + 1)) =
      (ENNReal.ofReal (p : ℝ) ^ 3 * ENNReal.ofReal (1 - (p : ℝ))) *
        (ENNReal.ofReal ((1 - (p : ℝ)) ^ 2)) ^ k := by
    intro k
    rw [measure_tieD p x t (Nat.succ_pos k)]
    have hexp : 2 * (k + 1) - 1 = 1 + 2 * k := by omega
    rw [hexp, pow_add, pow_one, pow_mul, ENNReal.ofReal_pow (by linarith)]
    ring
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have h1p_nonneg : 0 ≤ 1 - (p : ℝ) := by linarith
  have hden_pos : 0 < (p : ℝ) * (2 - (p : ℝ)) := by nlinarith
  have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal ((1 - (p : ℝ)) ^ 2) =
      ENNReal.ofReal ((p : ℝ) * (2 - (p : ℝ))) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1
    ring
  rw [hsub, ← ENNReal.ofReal_inv_of_pos hden_pos,
    ← ENNReal.ofReal_pow hp0.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hpne : (p : ℝ) ≠ 0 := hp0.ne'
  have h2pne : 2 - (p : ℝ) ≠ 0 := by linarith
  field_simp [hpne, h2pne]

private lemma measure_open_single (q : unitInterval) (z : ℤ × ℤ) :
    Measure.infinitePi (fun _ : ℤ × ℤ => bernoulliMeasure true false q) {ω | ω z = true} =
      ENNReal.ofReal (q : ℝ) := by
  have heq : ({ω : ℤ × ℤ → Bool | ω z = true} : Set (ℤ × ℤ → Bool)) =
      Set.pi (({z} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) (fun _ => {true}) := by
    ext ω; simp
  rw [heq]
  have hpi := Measure.infinitePi_pi (μ := fun _ : ℤ × ℤ => bernoulliMeasure true false q)
    (s := {z}) (t := fun _ => {true}) (fun _ _ => trivial)
  rw [hpi, Finset.prod_singleton]
  exact bernoulli_true q

private lemma solution_aux : type_of% @OMA.S_arxiv_2206_04235.main := by
  intro p ε hp0 hp1 x t
  set μω := Measure.infinitePi (fun _ : ℤ × ℤ => bernoulliMeasure true false p)
  set μk := Measure.infinitePi (fun _ : ℤ × ℤ => bernoulliMeasure true false ε)
  set μs := Measure.infinitePi (fun _ : ℤ × ℤ => bernoulliMeasure true false halfI)
  set B : Set Env := {e | e.1 (x, t) = true}
  set Bω : Set (ℤ × ℤ → Bool) := {ω | ω (x, t) = true}
  have hB_prod : B = Bω ×ˢ Set.univ := by ext e; simp [B, Bω]
  have hμB : envLaw p ε B = ENNReal.ofReal (p : ℝ) := by
    rw [envLaw, hB_prod, Measure.prod_prod, measure_univ, mul_one]
    exact measure_open_single p (x, t)
  have hB_meas : MeasurableSet B := by
    rw [hB_prod]
    have hBω : MeasurableSet Bω := by
      have : Bω = Set.pi ({(x, t)} : Finset (ℤ × ℤ)) (fun _ => {true}) := by ext ω; simp [Bω]
      rw [this]
      exact MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => trivial)
    exact hBω.prod MeasurableSet.univ
  have hratio : (ENNReal.ofReal (p : ℝ))⁻¹ * ENNReal.ofReal ((p : ℝ) ^ 2 * (1 - (p : ℝ)) / (2 - (p : ℝ))) =
      ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ)) / (2 - (p : ℝ))) := by
    rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpne : (p : ℝ) ≠ 0 := hp0.ne'
    have h2pne : 2 - (p : ℝ) ≠ 0 := by linarith
    field_simp [hpne, h2pne]
  constructor
  · rw [cond_apply hB_meas]
    set Tω : Set (ℤ × ℤ → Bool) :=
      {ω | ω (x, t) = true ∧ ∃ d : ℕ, 0 < d ∧ ω (x + (d : ℤ), t + 1) = true ∧
        ω (x - (d : ℤ), t + 1) = true ∧ ∀ y : ℤ, |y| < (d : ℤ) → ω (x + y, t + 1) = false}
    have hinter : B ∩ {e | tie e x t} = Tω ×ˢ Set.univ := by
      ext e
      simp [B, Tω, tie]
    rw [hμB, hinter, envLaw, Measure.prod_prod, measure_univ, mul_one,
      measure_open_and_tie p hp0 hp1 x t, hratio]
  · rw [cond_apply hB_meas]
    set Tω : Set (ℤ × ℤ → Bool) :=
      {ω | ω (x, t) = true ∧ ∃ d : ℕ, 0 < d ∧ ω (x + (d : ℤ), t + 1) = true ∧
        ω (x - (d : ℤ), t + 1) = true ∧ ∀ y : ℤ, |y| < (d : ℤ) → ω (x + y, t + 1) = false}
    set Kset : Set (ℤ × ℤ → Bool) := {k | k (x, t) = true}
    have htheta : ∀ e : Env, theta e (x, t) = 0 ↔ e.2.1 (x, t) = true := by
      intro e
      unfold theta
      cases e.2.1 (x, t) <;> cases e.2.2 (x, t) <;> decide
    have hinter : B ∩ {e | tie e x t ∧ theta e (x, t) = 0} = Tω ×ˢ (Kset ×ˢ Set.univ) := by
      ext e
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, Set.mem_setOf_eq,
        B, Tω, Kset, tie, htheta]
      tauto
    rw [hμB, hinter, envLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
      measure_open_and_tie p hp0 hp1 x t, measure_open_single ε (x, t), ← mul_assoc, hratio,
      ← ENNReal.ofReal_mul (by
        have h1 : 0 ≤ (p : ℝ) * (1 - (p : ℝ)) := by nlinarith
        have h2 : 0 ≤ 2 - (p : ℝ) := by linarith
        exact div_nonneg h1 h2)]

end OMA.S_arxiv_2206_04235

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_04235.main :=
  OMA.S_arxiv_2206_04235.solution_aux
