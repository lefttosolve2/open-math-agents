import OMAStatements.S_arxiv_2111_01518

/-!
Proof (Doğa Özden and Claude) of Lemma 5.1 of arXiv:2111.01518 (Frantzikinakis–Host).

Write `D = deg P`, `m = deg p ≥ 2`, `q_j` for the coefficients of `Q`, and let `J` be the largest
`j ≥ 1` with `q_j` irrational (`J = 0` if there is none). The coefficient of index `i` of
`Q ∘ p` is `∑_j q_j c_{ij}` with integers `c_{ij} = [tⁱ] p^j`, and `c_{i0} = 0` for `i ≥ 1`.
* If `J ≥ 1` and `J m > D`: at index `J m` the polynomial `P` contributes `0`, the terms `j < J`
  vanish (`deg p^j < J m`), the terms `j > J` are rational, and the `j = J` term is
  `q_J · lc(p)^J` with `lc(p)^J ≠ 0` an integer; so that coefficient is irrational (this is the
  paper's case `deg Q ≥ deg P` after its reduction to an irrational leading coefficient).
* Otherwise `J < D`. If all non-constant coefficients of `P + Q ∘ p` were rational, then every
  `P.coeff i` (`1 ≤ i ≤ D`) would lie in `span_ℚ {1, q_1, …, q_J}`, a space of dimension at
  most `J + 1 < D + 1`, contradicting the `ℚ`-independence of `1, P.coeff 1, …, P.coeff D` (the
  paper's dimension count).
-/

namespace OMA.P2111_01518

open Polynomial

theorem main_proof : type_of% @OMA.S_arxiv_2111_01518.main := by
  classical
  intro P Q p hP hp hli
  set D := P.natDegree with hD
  set m := p.natDegree with hm
  set p' := p.map (Int.castRingHom ℝ) with hp'
  let Ri : Subring ℝ := (Rat.castHom ℝ).range
  have hmem : ∀ x : ℝ, x ∈ Ri ↔ ∃ r : ℚ, (r : ℝ) = x := fun x => by
    rw [show x ∈ Ri ↔ x ∈ (Rat.castHom ℝ).range from Iff.rfl, RingHom.mem_range]; rfl
  have hirr : ∀ x : ℝ, Irrational x ↔ x ∉ Ri := fun x => by
    rw [hmem]; exact Iff.rfl
  have hp0 : p ≠ 0 := by intro h; rw [hm, h, Polynomial.natDegree_zero] at hp; omega
  -- coefficient formula
  have hcoeff : ∀ i, (Q.comp p').coeff i =
      ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * (((p ^ j).coeff i : ℤ) : ℝ) := by
    intro i
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_over_range]
    · rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.coeff_C_mul, hp', ← Polynomial.map_pow, Polynomial.coeff_map]
      simp
    · intro n; simp
  -- J
  let S := (Finset.range (Q.natDegree + 1)).filter (fun j => 1 ≤ j ∧ Q.coeff j ∉ Ri)
  set J := S.sup id with hJ
  have hle : ∀ j ∈ S, j ≤ J := fun j hj => Finset.le_sup (f := id) hj
  have hrat : ∀ j, J < j → Q.coeff j ∈ Ri := by
    intro j hj
    by_cases hjd : j ≤ Q.natDegree
    · by_contra hc
      have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hc⟩
      have := hle j this; omega
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; exact Ri.zero_mem
  by_cases hcase : 1 ≤ J ∧ D < J * m
  · -- the coefficient of degree J*m is irrational
    obtain ⟨hJ1, hJm⟩ := hcase
    have hSne : S.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hJ, hne] at hJ1; simp at hJ1
    obtain ⟨J', hJ'S, hJ'eq⟩ := Finset.exists_mem_eq_sup S hSne id
    have hJS : J ∈ S := by rw [hJ, hJ'eq]; exact hJ'S
    obtain ⟨hJr, -, hqJ⟩ := Finset.mem_filter.mp hJS
    refine ⟨J * m, by nlinarith, ?_⟩
    rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt hJm, zero_add, hcoeff,
      ← Finset.add_sum_erase _ _ hJr]
    have hrest : ∑ j ∈ (Finset.range (Q.natDegree + 1)).erase J,
        Q.coeff j * (((p ^ j).coeff (J * m) : ℤ) : ℝ) ∈ Ri := by
      refine Ri.sum_mem fun j hj => ?_
      have hjJ : j ≠ J := Finset.ne_of_mem_erase hj
      rcases lt_or_gt_of_ne hjJ with hlt | hgt
      · have : (p ^ j).coeff (J * m) = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          calc (p ^ j).natDegree ≤ j * m := Polynomial.natDegree_pow_le
            _ < J * m := Nat.mul_lt_mul_of_pos_right hlt (by omega)
        rw [this]; simp
      · exact Ri.mul_mem (hrat j hgt) (intCast_mem Ri _)
    obtain ⟨r, hr⟩ := (hmem _).mp hrest
    rw [← hr, hm, Polynomial.coeff_pow_mul_natDegree]
    have hL : p.leadingCoeff ^ J ≠ 0 := pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hp0)
    exact Irrational.add_ratCast r (Irrational.mul_intCast ((hirr _).mpr hqJ) hL)
  · -- dimension count
    have hJD : J < D := by
      rcases Nat.eq_zero_or_pos J with h0 | hpos
      · omega
      · push Not at hcase
        have := hcase hpos
        nlinarith
    by_contra hall
    push Not at hall
    have hRi : ∀ i, 1 ≤ i → (P + Q.comp p').coeff i ∈ Ri := fun i hi => by
      have := hall i hi
      rw [hirr] at this; push Not at this; exact this
    let g : Fin (J + 1) → ℝ := fun k => if (k : ℕ) = 0 then 1 else Q.coeff k
    let W := Submodule.span ℚ (Set.range g)
    have h1W : (1 : ℝ) ∈ W := Submodule.subset_span ⟨0, by simp [g]⟩
    have hRiW : ∀ x ∈ Ri, x ∈ W := by
      intro x hx
      obtain ⟨r, rfl⟩ := (hmem x).mp hx
      have := W.smul_mem r h1W
      rwa [Rat.smul_def, mul_one] at this
    have hqW : ∀ j, 1 ≤ j → j ≤ J → Q.coeff j ∈ W := fun j h1 h2 =>
      Submodule.subset_span ⟨⟨j, by omega⟩, by simp [g]; omega⟩
    let f : Fin (D + 1) → ℝ := fun i => if (i : ℕ) = 0 then (1 : ℝ) else P.coeff i
    have hfW : ∀ i, f i ∈ W := by
      intro i
      simp only [f]
      split_ifs with hi0
      · exact h1W
      · have hi1 : 1 ≤ (i : ℕ) := by omega
        have hsplit : P.coeff i = (P + Q.comp p').coeff i - (Q.comp p').coeff i := by
          rw [Polynomial.coeff_add]; ring
        rw [hsplit]
        refine W.sub_mem (hRiW _ (hRi _ hi1)) ?_
        rw [hcoeff]
        refine W.sum_mem fun j _ => ?_
        rcases Nat.eq_zero_or_pos j with hj0 | hjpos
        · have hi0' : (i : ℕ) ≠ 0 := hi0
          have : (p ^ j).coeff (i : ℕ) = 0 := by
            simp [hj0, Polynomial.coeff_one, hi0', Ne.symm hi0']
          rw [this]; simp
        · by_cases hjJ : j ≤ J
          · have := W.smul_mem (((p ^ j).coeff (i : ℕ) : ℤ) : ℚ) (hqW j hjpos hjJ)
            rw [Rat.smul_def] at this
            rw [mul_comm]; simpa using this
          · exact hRiW _ (Ri.mul_mem (hrat j (by omega)) (intCast_mem Ri _))
    let f' : Fin (D + 1) → W := fun i => ⟨f i, hfW i⟩
    have hli' : LinearIndependent ℚ f' := by
      apply LinearIndependent.of_comp W.subtype
      exact hli
    haveI : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (Set.finite_range g)
    have h1 := hli'.fintype_card_le_finrank
    have h2 : Module.finrank ℚ W ≤ Fintype.card (Fin (J + 1)) := finrank_range_le_card g
    simp at h1 h2
    omega

end OMA.P2111_01518

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_01518.main := OMA.P2111_01518.main_proof
