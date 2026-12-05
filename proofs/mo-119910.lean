import OMAStatements.S_mo_119910

/-!
Proof of `OMA.S_mo_119910.main`:
Take `Γ = AddSubgroup.zmultiples (↑√2 : AddCircle (1 : ℝ))` and `Λ = range (ℚ →+ AddCircle (1 : ℝ))`.
- `↑√2` has additive order `0` because `√2` is irrational (`irrational_sqrt_two`), making `Γ` cyclic infinite and countable, and dense in `AddCircle 1` by Dirichlet/pigeonhole approximation on fractional parts of `k * √2`.
- `Λ` is the image of `ℚ` in `ℝ ⧸ ℤ • 1`, hence countable, dense (from `Rat.denseRange_cast`), infinite (via `1 / (n + 2)`), and purely torsion (`r.den • ↑r = ↑r.num = 0`).
-/

namespace OMA.Proof_mo_119910

private noncomputable def mkCircle : ℝ →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))

private noncomputable def ratToCircle : ℚ →+ AddCircle (1 : ℝ) :=
  mkCircle.comp (Rat.castHom ℝ)

private lemma coe_eq_zero_iff_int (x : ℝ) :
    mkCircle x = 0 ↔ ∃ k : ℤ, (k : ℝ) = x := by
  change (x : AddCircle (1 : ℝ)) = 0 ↔ _
  rw [AddCircle.coe_eq_zero_iff]
  simp [zsmul_eq_mul]

private def SReal : Set ℝ :=
  {y : ℝ | ∃ n m : ℤ, y = (n : ℝ) * Real.sqrt 2 + (m : ℝ)}

private lemma SReal_neg {x : ℝ} (hx : x ∈ SReal) : -x ∈ SReal := by
  rcases hx with ⟨n, m, rfl⟩
  exact ⟨-n, -m, by push_cast; ring⟩

private lemma SReal_zsmul {x : ℝ} (hx : x ∈ SReal) (k : ℤ) : (k : ℝ) * x ∈ SReal := by
  rcases hx with ⟨n, m, rfl⟩
  exact ⟨k * n, k * m, by push_cast; ring⟩

private lemma dense_SReal : Dense SReal := by
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
  set M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < M := by positivity
  have hN' : 1 / (M : ℝ) < r := by simpa [M] using hN
  let f : Fin (M + 1) → Fin M := fun k =>
    ⟨Nat.floor ((M : ℝ) * Int.fract ((k : ℝ) * Real.sqrt 2)), by
      rw [Nat.floor_lt (by positivity)]
      have hfr := Int.fract_lt_one ((k : ℝ) * Real.sqrt 2)
      nlinarith⟩
  obtain ⟨i, j, hij, hfeq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hfl_eq :
      Nat.floor ((M : ℝ) * Int.fract ((i : ℝ) * Real.sqrt 2)) =
        Nat.floor ((M : ℝ) * Int.fract ((j : ℝ) * Real.sqrt 2)) :=
    congrArg Fin.val hfeq
  let d : ℝ := Int.fract ((i : ℝ) * Real.sqrt 2) - Int.fract ((j : ℝ) * Real.sqrt 2)
  have hd_mem : d ∈ SReal := by
    refine ⟨(i : ℤ) - (j : ℤ), Int.floor ((j : ℝ) * Real.sqrt 2) - Int.floor ((i : ℝ) * Real.sqrt 2), ?_⟩
    simp only [d, Int.fract]
    push_cast
    ring
  have hd_ne : d ≠ 0 := by
    intro hd0
    have h1 : ((i : ℝ) - (j : ℝ)) * Real.sqrt 2 =
        ((Int.floor ((i : ℝ) * Real.sqrt 2) - Int.floor ((j : ℝ) * Real.sqrt 2) : ℤ) : ℝ) := by
      have : Int.fract ((i : ℝ) * Real.sqrt 2) = Int.fract ((j : ℝ) * Real.sqrt 2) := sub_eq_zero.mp hd0
      simp only [Int.fract] at this
      push_cast
      linarith
    have hij_r : (i : ℝ) - (j : ℝ) ≠ 0 := by
      have hnat : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      exact sub_ne_zero.mpr (Nat.cast_injective.ne hnat)
    apply irrational_sqrt_two
    refine ⟨(Int.floor ((i : ℝ) * Real.sqrt 2) - Int.floor ((j : ℝ) * Real.sqrt 2)) /
        ((i : ℤ) - (j : ℤ)), ?_⟩
    push_cast
    rw [div_eq_iff hij_r]
    push_cast at h1
    linarith
  have hd_abs_lt : |d| < r := by
    set b := Nat.floor ((M : ℝ) * Int.fract ((i : ℝ) * Real.sqrt 2))
    have hi_lo : (b : ℝ) ≤ (M : ℝ) * Int.fract ((i : ℝ) * Real.sqrt 2) :=
      Nat.floor_le (by positivity)
    have hi_hi : (M : ℝ) * Int.fract ((i : ℝ) * Real.sqrt 2) < (b : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hj_lo : (b : ℝ) ≤ (M : ℝ) * Int.fract ((j : ℝ) * Real.sqrt 2) := by
      rw [hfl_eq]; exact Nat.floor_le (by positivity)
    have hj_hi : (M : ℝ) * Int.fract ((j : ℝ) * Real.sqrt 2) < (b : ℝ) + 1 := by
      rw [hfl_eq]; exact Nat.lt_floor_add_one _
    have hM_bound : |(M : ℝ) * d| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [show d = Int.fract ((i : ℝ) * Real.sqrt 2) - Int.fract ((j : ℝ) * Real.sqrt 2) from rfl]
    have hM_abs : (M : ℝ) * |d| < 1 := by
      rwa [abs_mul, abs_of_pos hM_pos] at hM_bound
    have h_div : |d| < 1 / (M : ℝ) := (lt_div_iff₀' hM_pos).mpr hM_abs
    exact h_div.trans hN'
  let δ : ℝ := |d|
  have hδ_pos : 0 < δ := abs_pos.mpr hd_ne
  have hδ_mem : δ ∈ SReal := by
    rcases abs_choice d with h | h <;> simp only [δ, h]
    · exact hd_mem
    · exact SReal_neg hd_mem
  let k : ℤ := Int.floor (x / δ)
  refine ⟨(k : ℝ) * δ, ?_, SReal_zsmul hδ_mem k⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
  have hk_le : (k : ℝ) ≤ x / δ := Int.floor_le (x / δ)
  have hk_lt : x / δ < (k : ℝ) + 1 := Int.lt_floor_add_one (x / δ)
  have h1 : (k : ℝ) * δ ≤ x := (le_div_iff₀ hδ_pos).mp hk_le
  have h2 : x < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp hk_lt
  constructor <;> linarith

end OMA.Proof_mo_119910

theorem OMA.solution : type_of% @OMA.S_mo_119910.main := by
  let a : AddCircle (1 : ℝ) := OMA.Proof_mo_119910.mkCircle (Real.sqrt 2)
  let Γ : AddSubgroup (AddCircle (1 : ℝ)) := AddSubgroup.zmultiples a
  let Λ : AddSubgroup (AddCircle (1 : ℝ)) := OMA.Proof_mo_119910.ratToCircle.range
  have ha_ord : addOrderOf a = 0 := by
    by_contra hne
    have h0 : addOrderOf a • a = 0 := addOrderOf_nsmul_eq_zero a
    have hmk : OMA.Proof_mo_119910.mkCircle ((addOrderOf a : ℝ) * Real.sqrt 2) = 0 := by
      have : OMA.Proof_mo_119910.mkCircle ((addOrderOf a : ℕ) • Real.sqrt 2) = 0 := by
        simpa [a] using (map_nsmul OMA.Proof_mo_119910.mkCircle (addOrderOf a) (Real.sqrt 2)).trans h0
      simpa [nsmul_eq_mul] using this
    obtain ⟨k, hk⟩ := (OMA.Proof_mo_119910.coe_eq_zero_iff_int _).mp hmk
    have hne_r : (addOrderOf a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne
    apply irrational_sqrt_two
    refine ⟨(k : ℚ) / (addOrderOf a : ℚ), ?_⟩
    push_cast
    rw [div_eq_iff hne_r]
    linarith
  have hΓ_dense : Dense (Γ : Set (AddCircle (1 : ℝ))) := by
    rw [dense_iff_inter_open]
    intro U hU hUne
    have hcont : Continuous OMA.Proof_mo_119910.mkCircle := QuotientAddGroup.continuous_mk
    have hVopen : IsOpen (OMA.Proof_mo_119910.mkCircle ⁻¹' U) := hU.preimage hcont
    obtain ⟨u, hu⟩ := hUne
    obtain ⟨y0, rfl⟩ := QuotientAddGroup.mk_surjective u
    have hVne : (OMA.Proof_mo_119910.mkCircle ⁻¹' U).Nonempty := ⟨y0, hu⟩
    obtain ⟨y, hyU, n, m, rfl⟩ :=
      OMA.Proof_mo_119910.dense_SReal.inter_open_nonempty _ hVopen hVne
    refine ⟨OMA.Proof_mo_119910.mkCircle ((n : ℝ) * Real.sqrt 2 + (m : ℝ)), hyU, ?_⟩
    have hm0 : OMA.Proof_mo_119910.mkCircle (m : ℝ) = 0 :=
      (OMA.Proof_mo_119910.coe_eq_zero_iff_int _).mpr ⟨m, rfl⟩
    have heq : OMA.Proof_mo_119910.mkCircle ((n : ℝ) * Real.sqrt 2 + (m : ℝ)) = n • a := by
      rw [map_add, hm0, add_zero]
      have : (n : ℝ) * Real.sqrt 2 = n • Real.sqrt 2 := by simp [zsmul_eq_mul]
      rw [this, map_zsmul]
    rw [heq]
    exact ⟨n, rfl⟩
  have hΛ_dense : Dense (Λ : Set (AddCircle (1 : ℝ))) := by
    have hcoe : (Λ : Set (AddCircle (1 : ℝ))) = Set.range OMA.Proof_mo_119910.ratToCircle := rfl
    rw [hcoe]
    change DenseRange (OMA.Proof_mo_119910.mkCircle ∘ ((↑) : ℚ → ℝ))
    exact DenseRange.comp QuotientAddGroup.mk_surjective.denseRange
      Rat.denseRange_cast QuotientAddGroup.continuous_mk
  have hΓ_cnt : Countable Γ := by
    have hset : (Γ : Set (AddCircle (1 : ℝ))) = Set.range (fun n : ℤ => n • a) := by
      ext x; rfl
    have hsub : Set.Countable (Γ : Set (AddCircle (1 : ℝ))) := by
      rw [hset]
      exact Set.countable_range _
    exact hsub.to_subtype
  have hΓ_inf : Infinite Γ := by
    refine Infinite.of_injective (fun n : ℕ => (⟨(n : ℤ) • a, ⟨n, rfl⟩⟩ : Γ)) ?_
    intro m n hmn
    have h0 : ((m : ℤ) - (n : ℤ)) • a = 0 := by
      have := congrArg Subtype.val hmn
      simp only at this
      rw [sub_zsmul, this, add_neg_cancel]
    rcases le_total m n with hle | hle
    · have h0' : (n - m) • a = 0 := by
        have : ((n - m : ℕ) : ℤ) • a = -(((m : ℤ) - (n : ℤ)) • a) := by
          rw [← neg_zsmul]; congr 1; omega
        rw [natCast_zsmul] at this
        rw [this, h0, neg_zero]
      have hdvd : addOrderOf a ∣ n - m := addOrderOf_dvd_of_nsmul_eq_zero h0'
      rw [ha_ord, zero_dvd_iff] at hdvd
      omega
    · have h0' : (m - n) • a = 0 := by
        have : ((m - n : ℕ) : ℤ) • a = ((m : ℤ) - (n : ℤ)) • a := by
          congr 1; omega
        rw [natCast_zsmul] at this
        rw [this, h0]
      have hdvd : addOrderOf a ∣ m - n := addOrderOf_dvd_of_nsmul_eq_zero h0'
      rw [ha_ord, zero_dvd_iff] at hdvd
      omega
  have hΛ_cnt : Countable Λ := by
    have hsub : Set.Countable (Λ : Set (AddCircle (1 : ℝ))) := by
      change Set.Countable (Set.range OMA.Proof_mo_119910.ratToCircle)
      exact Set.countable_range _
    exact hsub.to_subtype
  have hΛ_inf : Infinite Λ := by
    refine Infinite.of_injective
      (fun n : ℕ => (⟨OMA.Proof_mo_119910.ratToCircle (1 / ((n : ℚ) + 2)),
        ⟨1 / ((n : ℚ) + 2), rfl⟩⟩ : Λ)) ?_
    intro m n hmn
    have hval := congrArg Subtype.val hmn
    simp only [OMA.Proof_mo_119910.ratToCircle, AddMonoidHom.coe_comp,
      Function.comp_apply] at hval
    have hsub0 : OMA.Proof_mo_119910.mkCircle
        (((1 / ((m : ℚ) + 2) : ℚ) : ℝ) - ((1 / ((n : ℚ) + 2) : ℚ) : ℝ)) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hval
    obtain ⟨k, hk⟩ := (OMA.Proof_mo_119910.coe_eq_zero_iff_int _).mp hsub0
    push_cast at hk
    have hm1 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hn1 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hm_bound : (1 : ℝ) / ((m : ℝ) + 2) < 1 := by
      rw [div_lt_one hm1]; linarith
    have hn_bound : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one hn1]; linarith
    have hk_lt : (k : ℝ) < 1 := by linarith
    have hk_gt : (-1 : ℝ) < k := by linarith
    have hk0 : k = 0 := by
      have : k < 1 := by exact_mod_cast hk_lt
      have : -1 < k := by exact_mod_cast hk_gt
      omega
    rw [hk0, Int.cast_zero] at hk
    have heq : (1 : ℝ) / ((m : ℝ) + 2) = 1 / ((n : ℝ) + 2) := by linarith
    rw [one_div, one_div, inv_inj] at heq
    have : (m : ℝ) = (n : ℝ) := by linarith
    exact_mod_cast this
  have hΛ_tor : ∀ x ∈ Λ, IsOfFinAddOrder x := by
    rintro _ ⟨r, rfl⟩
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨r.den, r.pos, ?_⟩
    rw [← map_nsmul, nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num]
    have hmk : OMA.Proof_mo_119910.ratToCircle (r.num : ℚ) =
        OMA.Proof_mo_119910.mkCircle (r.num : ℝ) := by
      simp [OMA.Proof_mo_119910.ratToCircle]
    rw [hmk]
    exact (OMA.Proof_mo_119910.coe_eq_zero_iff_int _).mpr ⟨r.num, rfl⟩
  exact ⟨Γ, Λ, hΓ_dense, hΛ_dense, hΓ_cnt, hΓ_inf, hΛ_cnt, hΛ_inf,
    ⟨a, AddSubgroup.mem_zmultiples a, ha_ord, rfl⟩, hΛ_tor⟩
