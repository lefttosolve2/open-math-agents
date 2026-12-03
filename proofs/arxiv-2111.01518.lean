import OMAStatements.S_arxiv_2111_01518
import Mathlib

namespace Ax211101518

open Polynomial

theorem coeff_comp_eq (Q : ℝ[X]) (p : ℤ[X]) (i : ℕ) :
    (Q.comp (p.map (Int.castRingHom ℝ))).coeff i
      = ∑ l ∈ Finset.range (Q.natDegree + 1), Q.coeff l * (((p ^ l).coeff i : ℤ) : ℝ) := by
  rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Polynomial.coeff_C_mul, ← Polynomial.map_pow, Polynomial.coeff_map]
  rfl

theorem key (P Q : ℝ[X]) (p : ℤ[X]) (S : Submodule ℚ ℝ) (h1 : (1 : ℝ) ∈ S) (J : ℕ)
    (hJ : P.natDegree < (J + 1) * p.natDegree) (he : 2 ≤ p.natDegree)
    (hgen : ∀ l, 1 ≤ l → l ≤ J → Q.coeff l ∈ S)
    (hrat : ∀ i, 1 ≤ i → ∃ r : ℚ, (r : ℝ) = P.coeff i
      + ∑ l ∈ Finset.range (Q.natDegree + 1), Q.coeff l * (((p ^ l).coeff i : ℤ) : ℝ)) :
    ∀ i, 1 ≤ i → P.coeff i ∈ S := by
  have hratS : ∀ r : ℚ, (r : ℝ) ∈ S := by
    intro r
    have h2 : (r : ℝ) = r • (1 : ℝ) := by rw [Rat.smul_def, mul_one]
    rw [h2]
    exact S.smul_mem r h1
  have hintS : ∀ (z : ℤ) (x : ℝ), x ∈ S → x * (z : ℝ) ∈ S := by
    intro z x hx
    have h2 : x * (z : ℝ) = (z : ℚ) • x := by
      rw [Rat.smul_def]
      push_cast
      ring
    rw [h2]
    exact S.smul_mem _ hx
  have hp0 : p ≠ 0 := by
    intro h
    rw [h] at he
    simp at he
  have hc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hcR : ((p.coeff p.natDegree : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hc
  have hepos : 0 < p.natDegree := by omega
  have claim : ∀ n j, Q.natDegree < j + n → J < j → Q.coeff j ∈ S := by
    intro n
    induction n with
    | zero =>
      intro j hj _
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact S.zero_mem
    | succ n ih =>
      intro j hj hJj
      by_cases hjm : Q.natDegree < j
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hjm]
        exact S.zero_mem
      · have hN : P.natDegree < j * p.natDegree :=
          lt_of_lt_of_le hJ (Nat.mul_le_mul_right _ hJj)
        have hPN : P.coeff (j * p.natDegree) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hN
        have hpos : 1 ≤ j * p.natDegree := Nat.mul_pos (by omega) hepos
        obtain ⟨r, hr⟩ := hrat (j * p.natDegree) hpos
        rw [hPN, zero_add] at hr
        have hjmem : j ∈ Finset.range (Q.natDegree + 1) := Finset.mem_range.mpr (by omega)
        have hsplit := Finset.add_sum_erase (Finset.range (Q.natDegree + 1))
          (fun l => Q.coeff l * (((p ^ l).coeff (j * p.natDegree) : ℤ) : ℝ)) hjmem
        beta_reduce at hsplit
        have hrest : (∑ l ∈ (Finset.range (Q.natDegree + 1)).erase j,
            Q.coeff l * (((p ^ l).coeff (j * p.natDegree) : ℤ) : ℝ)) ∈ S := by
          apply S.sum_mem
          intro l hl
          rw [Finset.mem_erase, Finset.mem_range] at hl
          rcases lt_or_gt_of_ne hl.1 with hlt | hgt
          · have h0 : (p ^ l).coeff (j * p.natDegree) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt
                (lt_of_le_of_lt Polynomial.natDegree_pow_le (by nlinarith))
            rw [h0, Int.cast_zero, mul_zero]
            exact S.zero_mem
          · exact hintS _ _ (ih l (by omega) (by omega))
        have hlead : (p ^ j).coeff (j * p.natDegree) = p.coeff p.natDegree ^ j :=
          Polynomial.coeff_pow_of_natDegree_le (le_refl _)
        rw [hlead] at hsplit
        have hprod : Q.coeff j * ((p.coeff p.natDegree ^ j : ℤ) : ℝ) ∈ S := by
          have h3 : Q.coeff j * ((p.coeff p.natDegree ^ j : ℤ) : ℝ) = (r : ℝ)
              - ∑ l ∈ (Finset.range (Q.natDegree + 1)).erase j,
                Q.coeff l * (((p ^ l).coeff (j * p.natDegree) : ℤ) : ℝ) := by linarith
          rw [h3]
          exact S.sub_mem (hratS r) hrest
        have h4 : Q.coeff j = (((p.coeff p.natDegree ^ j : ℤ) : ℚ))⁻¹
            • (Q.coeff j * ((p.coeff p.natDegree ^ j : ℤ) : ℝ)) := by
          rw [Rat.smul_def]
          push_cast
          rw [mul_comm (Q.coeff j), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero j hcR), one_mul]
        rw [h4]
        exact S.smul_mem _ hprod
  have hQS : ∀ l, 1 ≤ l → Q.coeff l ∈ S := by
    intro l hl
    by_cases h : l ≤ J
    · exact hgen l hl h
    · exact claim (Q.natDegree + 1) l (by omega) (by omega)
  intro i hi
  obtain ⟨r, hr⟩ := hrat i hi
  have hsum : (∑ l ∈ Finset.range (Q.natDegree + 1),
      Q.coeff l * (((p ^ l).coeff i : ℤ) : ℝ)) ∈ S := by
    apply S.sum_mem
    intro l _
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · have h0 : (p ^ 0).coeff i = 0 := by
        rw [pow_zero, Polynomial.coeff_one, if_neg (by omega)]
      rw [h0, Int.cast_zero, mul_zero]
      exact S.zero_mem
    · exact hintS _ _ (hQS l hl)
  have h5 : P.coeff i = (r : ℝ) - ∑ l ∈ Finset.range (Q.natDegree + 1),
      Q.coeff l * (((p ^ l).coeff i : ℤ) : ℝ) := by linarith
  rw [h5]
  exact S.sub_mem (hratS r) hsum

theorem card_bound (Q : ℝ[X]) (J : ℕ) :
    (insert (1 : ℝ) ((Finset.Icc 1 J).image (fun l => Q.coeff l))).card ≤ J + 1 := by
  refine (Finset.card_insert_le _ _).trans ?_
  have h2 := Finset.card_image_le (s := Finset.Icc 1 J) (f := fun l => Q.coeff l)
  rw [Nat.card_Icc] at h2
  omega

theorem main' (P Q : ℝ[X]) (p : ℤ[X]) (hP : 0 < P.natDegree) (hp : 2 ≤ p.natDegree)
    (hli : LinearIndependent ℚ (fun i : Fin (P.natDegree + 1) =>
      if (i : ℕ) = 0 then (1 : ℝ) else P.coeff i)) :
    ∃ i : ℕ, 1 ≤ i ∧ Irrational ((P + Q.comp (p.map (Int.castRingHom ℝ))).coeff i) := by
  classical
  by_contra hcon
  push_neg at hcon
  have hrat : ∀ i, 1 ≤ i → ∃ r : ℚ, (r : ℝ) = P.coeff i
      + ∑ l ∈ Finset.range (Q.natDegree + 1), Q.coeff l * (((p ^ l).coeff i : ℤ) : ℝ) := by
    intro i hi
    have h := hcon i hi
    rw [Irrational, not_not] at h
    obtain ⟨r, hr⟩ := h
    exact ⟨r, by rw [hr, Polynomial.coeff_add, coeff_comp_eq]⟩
  obtain ⟨G, hGdef⟩ : ∃ G : Finset ℝ, G = insert 1
      ((Finset.Icc 1 (P.natDegree / p.natDegree)).image (fun l => Q.coeff l)) := ⟨_, rfl⟩
  have h1G : (1 : ℝ) ∈ G := by
    rw [hGdef]
    exact Finset.mem_insert_self _ _
  have hgenG : ∀ l, 1 ≤ l → l ≤ P.natDegree / p.natDegree → Q.coeff l ∈ G := by
    intro l h1 h2
    rw [hGdef]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨l, Finset.mem_Icc.mpr ⟨h1, h2⟩, rfl⟩)
  have hGcard : G.card ≤ P.natDegree / p.natDegree + 1 := by
    rw [hGdef]
    exact card_bound Q _
  have hJ : P.natDegree < (P.natDegree / p.natDegree + 1) * p.natDegree := by
    have h1 := Nat.div_add_mod P.natDegree p.natDegree
    have h2 := Nat.mod_lt P.natDegree (show 0 < p.natDegree by omega)
    nlinarith
  have hPS := key P Q p (Submodule.span ℚ (G : Set ℝ)) (Submodule.subset_span h1G)
    (P.natDegree / p.natDegree) hJ hp
    (fun l h1 h2 => Submodule.subset_span (hgenG l h1 h2)) hrat
  have hrange : Set.range (fun i : Fin (P.natDegree + 1) =>
      if (i : ℕ) = 0 then (1 : ℝ) else P.coeff i) ≤ Submodule.span ℚ (G : Set ℝ) := by
    rintro _ ⟨i, rfl⟩
    show (if (i : ℕ) = 0 then (1 : ℝ) else P.coeff i) ∈ Submodule.span ℚ (G : Set ℝ)
    split_ifs with h
    · exact Submodule.subset_span h1G
    · exact hPS i (by omega)
  have hcard := linearIndependent_le_span' _ hli (G : Set ℝ) hrange
  rw [Cardinal.mk_fin] at hcard
  have h2 : P.natDegree + 1 ≤ Fintype.card ↥(G : Set ℝ) := by exact_mod_cast hcard
  have h3 : P.natDegree + 1 ≤ G.card := by simpa using h2
  have h4 : P.natDegree / p.natDegree ≤ P.natDegree / 2 := Nat.div_le_div_left hp (by norm_num)
  have h5 : P.natDegree + 1 ≤ P.natDegree / 2 + 1 :=
    h3.trans (hGcard.trans (Nat.add_le_add_right h4 1))
  clear h4 hGcard h3 h2 hcard hrange hPS hJ hgenG h1G hGdef hrat hcon hli
  omega

end Ax211101518

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_01518.main := fun P Q p hP hp hli => Ax211101518.main' P Q p hP hp hli
