import OMAStatements.S_arxiv_2002_03615
import Mathlib

open OMA.S_arxiv_2002_03615 Dynamics

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_03615.main := by
  intro X _ _ f hpoly ε hε
  rcases hpoly with ⟨b, hb0, hb1, hcov⟩
  rcases hcov (ε / 2) (half_pos hε) with ⟨C, hC, hS⟩
  have h1b : 0 < 1 - b := sub_pos.mpr hb1
  let n : ℕ := max 1 (Nat.ceil ((C + 1) ^ (1 / (1 - b))) + 1)
  have hn_pos : 0 < n := by positivity
  have hn_r_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hCnb_lt : C * (n : ℝ) ^ b < (n : ℝ) := by
    have h1 : (C + 1) ^ (1 / (1 - b)) < (n : ℝ) := by
      have hle : (C + 1) ^ (1 / (1 - b)) ≤ (Nat.ceil ((C + 1) ^ (1 / (1 - b))) : ℝ) :=
        Nat.le_ceil _
      have hlt : (Nat.ceil ((C + 1) ^ (1 / (1 - b))) : ℝ) < (n : ℝ) := by
        have : Nat.ceil ((C + 1) ^ (1 / (1 - b))) < n := by omega
        exact_mod_cast this
      linarith
    have h2 : ((C + 1) ^ (1 / (1 - b))) ^ (1 - b) < (n : ℝ) ^ (1 - b) :=
      Real.rpow_lt_rpow (by positivity) h1 h1b
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1b.ne', Real.rpow_one] at h2
    have h3 : C < (n : ℝ) ^ (1 - b) := by linarith
    have h4 : C * (n : ℝ) ^ b < (n : ℝ) ^ (1 - b) * (n : ℝ) ^ b :=
      mul_lt_mul_of_pos_right h3 (Real.rpow_pos_of_pos hn_r_pos b)
    rwa [← Real.rpow_add hn_r_pos, sub_add_cancel, Real.rpow_one] at h4
  obtain ⟨S, hScov, hScard⟩ := hS n hn_pos
  have hcard_lt : S.card < n := by
    have : (S.card : ℝ) < (n : ℝ) := lt_of_le_of_lt hScard hCnb_lt
    exact_mod_cast this
  refine ⟨n, hn_pos, fun x => ?_⟩
  have hpick : ∀ r : Fin n, ∃ s : S,
      ∀ m : ℕ, m < n → dist (f^[m] ((f.symm)^[r.val] x)) (f^[m] s.1) < ε / 2 := by
    intro r
    have hmem := hScov (Set.mem_univ ((f.symm)^[r.val] x))
    rcases hmem with ⟨s, hs, hrel⟩
    refine ⟨⟨s, hs⟩, fun m hm => ?_⟩
    simp only [dynEntourage, Set.mem_iInter, Set.mem_preimage] at hrel
    have hrm := hrel m hm
    simpa [Prod.map_iterate] using hrm
  choose g hg using hpick
  have hlt : Fintype.card S < Fintype.card (Fin n) := by
    simpa [Fintype.card_coe] using hcard_lt
  obtain ⟨r1, r2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hlt
  have haux : ∀ (a b : Fin n), a.val < b.val → g a = g b →
      ∃ j : ℕ, 0 < j ∧ j ≤ n ∧ dist x (f^[j] x) ≤ ε := by
    intro a b hab hgab
    refine ⟨b.val - a.val, by omega, by omega, ?_⟩
    have h1 := hg b b.val b.isLt
    have h2 := hg a b.val b.isLt
    rw [hgab] at h2
    have hiter : ∀ k : ℕ, ∀ y : X, f^[k] ((f.symm)^[k] y) = y := by
      intro k
      induction k with
      | zero => intro y; rfl
      | succ k ih =>
        intro y
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih (f.symm y),
          f.apply_symm_apply]
    have hfb : f^[b.val] ((f.symm)^[b.val] x) = x := hiter b.val x
    have hfa : f^[b.val] ((f.symm)^[a.val] x) = f^[b.val - a.val] x := by
      have hsplit : b.val = (b.val - a.val) + a.val := by omega
      conv_lhs => rw [hsplit]
      rw [Function.iterate_add_apply, hiter a.val x]
    rw [hfb] at h1
    rw [hfa] at h2
    calc dist x (f^[b.val - a.val] x)
        ≤ dist x (f^[b.val] (g b).1) + dist (f^[b.val] (g b).1) (f^[b.val - a.val] x) :=
          dist_triangle _ _ _
      _ = dist x (f^[b.val] (g b).1) + dist (f^[b.val - a.val] x) (f^[b.val] (g b).1) := by
          rw [dist_comm (f^[b.val] (g b).1)]
      _ ≤ ε / 2 + ε / 2 := add_le_add h1.le h2.le
      _ = ε := add_halves ε
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
  · exact haux r1 r2 hlt' heq
  · exact haux r2 r1 hgt' heq.symm
