import OMAStatements.S_arxiv_1910_03037

namespace OMA.P_arxiv_1910_03037

open OMA.S_arxiv_1910_03037

-- Construct square root of a power series f whose constant coeff is c^2 (char ≠ 2)!
private noncomputable def sqrtCoeffs {k : Type*} [Field k] (f : PowerSeries k) (c : k) : ℕ → k
  | 0 => c
  | n + 1 =>
    (2 * c)⁻¹ * (PowerSeries.coeff (n + 1) f -
      ∑ i ∈ (Finset.Ioo 0 (n + 1)).attach,
        sqrtCoeffs f c i.1 * sqrtCoeffs f c (n + 1 - i.1))
termination_by n => n
decreasing_by
  all_goals
    have hmem := Finset.mem_Ioo.mp i.2
    omega

theorem solution : type_of% @OMA.S_arxiv_1910_03037.main := by
  intro k _ _ hchar2
  dsimp only
  have h2ne : (2 : k) ≠ 0 := by
    intro h2
    have hdvd : ringChar k ∣ 2 := by
      rw [← CharP.cast_eq_zero_iff k (ringChar k) 2]
      simpa using h2
    have hprime_or_zero : (ringChar k).Prime ∨ ringChar k = 0 := CharP.char_is_prime_or_zero k (ringChar k)
    rcases hprime_or_zero with hp | h0
    · have : ringChar k = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd
      exact hchar2 this
    · rw [h0] at hdvd; norm_num at hdvd
  let squares := (powMonoidHom 2 : kˣ →* kˣ).range
  let seriesSquares := (powMonoidHom 2 : (PowerSeries k)ˣ →* (PowerSeries k)ˣ).range
  let reduction := Units.map ((PowerSeries.constantCoeff (R := k)).toMonoidHom)
  have heq : seriesSquares = squares.comap reduction := by
    ext u
    simp only [seriesSquares, squares, Subgroup.mem_comap, MonoidHom.mem_range, powMonoidHom_apply]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨reduction v, by rw [map_pow]⟩
    · rintro ⟨c, hc⟩
      have hc0 : (c : k) ≠ 0 := c.ne_zero
      have h2c : 2 * (c : k) ≠ 0 := mul_ne_zero h2ne hc0
      let g : PowerSeries k := PowerSeries.mk (sqrtCoeffs u.1 c)
      have hg_sq : g * g = u.1 := by
        ext n
        rw [PowerSeries.coeff_mul]
        cases n with
        | zero =>
          rw [← PowerSeries.coeff_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
            ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, sqrtCoeffs]
          have hval : ((c : k) ^ 2) = PowerSeries.constantCoeff u.1 := by
            have := congrArg Units.val hc
            simpa [reduction, Units.val_pow_eq_pow_val] using this
          rw [← sq, hval, PowerSeries.coeff_zero_eq_constantCoeff]
        | succ m =>
          -- Split antidiagonal (m + 1) into (0, m+1), (m+1, 0), and inner pairs (i, m+1-i) with 0 < i < m+1!
          have hsplit : (∑ x ∈ Finset.antidiagonal (m + 1),
              PowerSeries.coeff x.1 g * PowerSeries.coeff x.2 g) =
              2 * (c : k) * sqrtCoeffs u.1 c (m + 1) +
                ∑ i ∈ Finset.Ioo 0 (m + 1), sqrtCoeffs u.1 c i * sqrtCoeffs u.1 c (m + 1 - i) := by
            rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
              PowerSeries.coeff i g * PowerSeries.coeff j g)]
            rw [Finset.sum_range_succ, Finset.sum_range_succ']
            simp only [g, PowerSeries.coeff_mk, Nat.sub_zero, Nat.sub_self]
            rw [show sqrtCoeffs u.1 c 0 = (c : k) by unfold sqrtCoeffs; rfl]
            have hmid : (∑ i ∈ Finset.range m,
                sqrtCoeffs u.1 c (i + 1) * sqrtCoeffs u.1 c (m + 1 - (i + 1))) =
                ∑ i ∈ Finset.Ioo 0 (m + 1), sqrtCoeffs u.1 c i * sqrtCoeffs u.1 c (m + 1 - i) := by
              refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
              · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ioo]; omega
              · intro i₁ _ i₂ _ h; omega
              · intro j hj; rw [Finset.mem_Ioo] at hj
                exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
              · intro i _; rfl
            rw [hmid]
            ring
          rw [hsplit]
          have hrec : sqrtCoeffs u.1 c (m + 1) =
              (2 * (c : k))⁻¹ * (PowerSeries.coeff (m + 1) u.1 -
                ∑ i ∈ Finset.Ioo 0 (m + 1), sqrtCoeffs u.1 c i * sqrtCoeffs u.1 c (m + 1 - i)) := by
            conv_lhs => unfold sqrtCoeffs
            congr 2
            exact Finset.sum_attach (Finset.Ioo 0 (m + 1))
              (fun i => sqrtCoeffs u.1 c i * sqrtCoeffs u.1 c (m + 1 - i))
          rw [hrec, mul_inv_cancel_left₀ h2c]
          ring
      have hg_unit : IsUnit g := by
        rw [PowerSeries.isUnit_iff_constantCoeff]
        have : PowerSeries.constantCoeff g = (c : k) := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, sqrtCoeffs]
        rw [this]
        exact c.isUnit
      obtain ⟨v, hv⟩ := hg_unit
      refine ⟨v, ?_⟩
      ext1
      simpa [sq, hv] using hg_sq
  refine ⟨heq, ?_⟩
  change seriesSquares.index = 2
  rw [heq]
  -- reduction is surjective (C c has constantCoeff c)!
  have hred_surj : Function.Surjective reduction := fun c => by
    let v : (PowerSeries k)ˣ := Units.map PowerSeries.C.toMonoidHom c
    refine ⟨v, ?_⟩
    ext
    simp [reduction, v]
  rw [Subgroup.index_comap_of_surjective squares hred_surj]
  -- |kˣ| = |squares| * squares.index and |kˣ| = |squares| * |ker (powMonoidHom 2)|
  have hker_card : Nat.card (powMonoidHom 2 : kˣ →* kˣ).ker = 2 := by
    have hset : ((powMonoidHom 2 : kˣ →* kˣ).ker : Set kˣ) = {1, -1} := by
      ext x
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, powMonoidHom_apply, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · intro h
        have h1 : (x : k) ^ 2 = 1 := by
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h
        rcases sq_eq_one_iff.mp h1 with h2 | h2
        · exact Or.inl (Units.ext h2)
        · exact Or.inr (Units.ext h2)
      · rintro (rfl | rfl) <;> simp
    have hne : (1 : kˣ) ≠ -1 := by
      intro h
      have h1 : (1 : k) = -1 := congrArg Units.val h
      apply h2ne
      linear_combination h1
    have hcard_set : Nat.card ((powMonoidHom 2 : kˣ →* kˣ).ker : Set kˣ) = 2 := by
      rw [hset, Nat.card_coe_set_eq, Set.ncard_pair hne]
    exact hcard_set
  have h1 := Subgroup.card_mul_index squares
  have h2 := Subgroup.card_mul_index (powMonoidHom 2 : kˣ →* kˣ).ker
  have hidx_ker : (powMonoidHom 2 : kˣ →* kˣ).ker.index = Nat.card squares := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange (powMonoidHom 2 : kˣ →* kˣ)).toEquiv
  rw [hidx_ker, hker_card] at h2
  have hsq_pos : 0 < Nat.card squares := Nat.card_pos
  nlinarith

end OMA.P_arxiv_1910_03037

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_03037.main :=
  OMA.P_arxiv_1910_03037.solution
