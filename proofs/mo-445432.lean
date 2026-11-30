import OMAStatements.S_mo_445432
import Mathlib

namespace OMA.Aux445432

open OMA.S_mo_445432 Cardinal

/-- The bounded sequences as a `ℚ`-subspace. -/
def Hs : Submodule ℚ (ℕ → ℝ) where
  carrier := {a | ∃ C : ℝ, ∀ n, |a n| ≤ C}
  add_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun n => (abs_add_le _ _).trans (add_le_add (hC n) (hD n))⟩
  zero_mem' := ⟨0, fun n => by simp⟩
  smul_mem' := by
    rintro c a ⟨C, hC⟩
    refine ⟨|(c : ℝ)| * C, fun n => ?_⟩
    rw [Pi.smul_apply, Rat.smul_def, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC n) (abs_nonneg _)

lemma mem_Hs (a : ℕ → ℝ) : a ∈ Hs ↔ ∃ C : ℝ, ∀ n, |a n| ≤ C := Iff.rfl

lemma mem_bounded (a : ℕ → ℝ) : a ∈ bounded ↔ ∃ C : ℝ, ∀ n, |a n| ≤ C := Iff.rfl

/-- The linear sequences `n ↦ t n` give continuum many classes. -/
noncomputable def g (t : ℝ) : (ℕ → ℝ) ⧸ Hs := Submodule.Quotient.mk (fun n : ℕ => t * n)

lemma g_inj : Function.Injective g := by
  intro t s h
  unfold g at h
  rw [Submodule.Quotient.eq, mem_Hs] at h
  obtain ⟨C, hC⟩ := h
  by_contra hne
  have hpos : 0 < |t - s| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (C / |t - s|)
  have h1 := hC n
  simp only [Pi.sub_apply] at h1
  rw [← sub_mul, abs_mul, Nat.abs_cast] at h1
  rw [div_lt_iff₀ hpos] at hn
  nlinarith

lemma card_quot : #((ℕ → ℝ) ⧸ Hs) = 𝔠 := by
  apply le_antisymm
  · have h1 : #((ℕ → ℝ) ⧸ Hs) ≤ #(ℕ → ℝ) :=
      Cardinal.mk_le_of_surjective (Submodule.Quotient.mk_surjective Hs)
    have h2 : #(ℕ → ℝ) = 𝔠 := by
      rw [Cardinal.mk_arrow]
      simp [Cardinal.mk_real]
    rw [h2] at h1
    exact h1
  · have h1 : #ℝ ≤ #((ℕ → ℝ) ⧸ Hs) := Cardinal.mk_le_of_injective g_inj
    rwa [Cardinal.mk_real] at h1

lemma rank_quot : Module.rank ℚ ((ℕ → ℝ) ⧸ Hs) = 𝔠 := by
  refine (Module.Free.rank_eq_mk_of_infinite_lt ℚ ((ℕ → ℝ) ⧸ Hs) ?_).trans card_quot
  rw [card_quot]
  simp [Cardinal.aleph0_lt_continuum]

/-- Comparison map between the two quotients. -/
noncomputable def cmp : (ℕ → ℝ) ⧸ bounded →+ (ℕ → ℝ) ⧸ Hs :=
  QuotientAddGroup.lift bounded (Hs.mkQ : (ℕ → ℝ) →+ (ℕ → ℝ) ⧸ Hs) (by
    intro a ha
    rw [AddMonoidHom.mem_ker]
    change Hs.mkQ a = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ha)

lemma cmp_mk (a : ℕ → ℝ) : cmp (QuotientAddGroup.mk a) = Submodule.Quotient.mk a := rfl

lemma cmp_bij : Function.Bijective cmp := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H a =>
      intro h
      rw [cmp_mk, Submodule.Quotient.mk_eq_zero] at h
      exact (QuotientAddGroup.eq_zero_iff a).2 h
  · intro y
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective Hs y
    exact ⟨QuotientAddGroup.mk a, cmp_mk a⟩

end OMA.Aux445432

open OMA.Aux445432 in
theorem OMA.solution : type_of% @OMA.S_mo_445432.main := by
  have hr : Module.rank ℚ ((ℕ → ℝ) ⧸ Hs) = Module.rank ℚ ℝ := by
    rw [rank_quot, Real.rank_rat_real]
  obtain ⟨e⟩ := nonempty_linearEquiv_of_rank_eq hr
  exact ⟨(AddEquiv.ofBijective cmp cmp_bij).trans e.toAddEquiv⟩
