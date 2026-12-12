import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1_H2_R1

-- Credit: @NathanNT
open Erdos142 Finset

-- The extremal function uses 1 through L, whereas a sample starts at zero.
private lemma four_indices (L : ℕ) (S : Finset ℕ) (sub : S ⊆ range L)
    (large : r 4 L < S.card) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i*d ∈ S := by
  let T := S.image (fun i => i + 1)
  have incl : T ⊆ Icc 1 L := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have := mem_range.mp (sub hi)
    exact mem_Icc.mpr (by omega)
  have notfree : ¬ (T : Set ℕ).IsAPOfLengthFree (4 : ℕ) := by
    intro free
    apply large.not_ge
    rw [← show T.card = S.card from card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)]
    exact le_csSup (s := {Finset.card U | (U) (_ : U ⊆ Icc 1 L)
      (_ : (U : Set ℕ).IsAPOfLengthFree (4 : ℕ))}) (by
        refine ⟨(Icc 1 L).card, ?_⟩
        rintro _ ⟨U, hU, _, rfl⟩
        exact card_le_card hU) ⟨T, incl, free, rfl⟩
  unfold Set.IsAPOfLengthFree at notfree
  push Not at notfree
  obtain ⟨U, hU, ⟨a, d, cardU, eq⟩, _⟩ := notfree
  have term (i : ℕ) (hi : i < 4) : a + i * d ∈ T := by
    apply hU
    rw [eq]
    exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
  have ha : 1 ≤ a := by
    have h := term 0 (by decide)
    simp only [zero_mul, add_zero] at h
    exact (mem_Icc.mp (incl h)).1
  have pos : 0 < d := by
    by_contra! h
    have hd : d = 0 := by omega
    have sing : U = {a} := by
      rw [eq, hd]
      ext x
      constructor
      · rintro ⟨i, _, rfl⟩
        simp
      · rintro rfl
        exact ⟨0, by norm_num, by simp⟩
    rw [sing, ENat.card_coe_set_eq, Set.encard_singleton] at cardU
    norm_num at cardU
  refine ⟨a-1, d, pos, ?_⟩
  intro i hi
  obtain ⟨j, hj, eqj⟩ := mem_image.mp (term i hi)
  rwa [show a - 1 + i*d = j by omega]

private lemma midpoint_mod (m a b c : ℕ) (h : a+c = 2*b) :
    Nat.ModEq m (a%m+c%m) (2*(b%m)) := by
  apply ((Nat.mod_modEq a m).add (Nat.mod_modEq c m)).trans
  rw [h]
  exact ((Nat.mod_modEq b m).mul_left 2).symm

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1_H2_R1.H2 := by
  intro m L x y A size
  obtain ⟨a, d, pos, all⟩ := four_indices L _ (filter_subset _ _) size
  have hit (i : ℕ) (hi : i < 4) := mem_filter.mp (all i hi)
  have h0 := hit 0 (by decide)
  have h1 := hit 1 (by decide)
  simp only [zero_mul, add_zero, one_mul] at h0 h1
  refine ⟨a, a+d, by omega, mem_range.mp h1.1, h0.2, h1.2,
    _, (hit 2 (by decide)).2, _, (hit 3 (by decide)).2, ?_, ?_⟩
  · apply midpoint_mod
    ring
  · apply midpoint_mod
    ring
