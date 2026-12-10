import OMAStatements.S_arxiv_2004_04553

open OMA.S_arxiv_2004_04553
open Matrix
open scoped BigOperators

namespace OMA.P_arxiv_2004_04553

private lemma rpow_neg_natCast_eq (r : ℝ) (hr : 0 < r) (k : ℕ) :
    inversePower (k : ℝ) r = r⁻¹ ^ k := by
  unfold inversePower
  rw [Real.rpow_neg hr.le, Real.rpow_natCast, inv_pow]

private lemma summable_one_div_sq_add_one :
    Summable (fun a : ℤ => (1 : ℝ) / ((a : ℝ) ^ 2 + 1)) := by
  have h1 : Summable (fun a : ℤ => (if a = 0 then (1 : ℝ) else 0) + 1 / (a : ℝ) ^ 2) :=
    (summable_of_ne_finset_zero (s := {0}) (by intro b hb; simp at hb; simp [hb])).add
      (Real.summable_one_div_int_pow.mpr (by norm_num))
  refine Summable.of_nonneg_of_le (fun a => by positivity) (fun a => ?_) h1
  by_cases ha : a = 0
  · subst ha; norm_num
  · simp only [ha, ↓reduceIte, zero_add]
    have hpos : (0 : ℝ) < (a : ℝ) ^ 2 := by positivity
    exact one_div_le_one_div_of_le hpos (by linarith)

private lemma tsum_one_div_sq_add_one_le :
    (∑' a : ℤ, (1 : ℝ) / ((a : ℝ) ^ 2 + 1)) ≤ 7 := by
  have hsum := summable_one_div_sq_add_one
  have heven : Function.Even (fun a : ℤ => (1 : ℝ) / ((a : ℝ) ^ 2 + 1)) := by
    intro a; simp
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven hsum]
  have hzeta : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
  have hzeta_eq : (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
  have hpi : Real.pi ^ 2 / 6 < 3 := by
    have hp : Real.pi < 4 := Real.pi_lt_four
    have hp0 : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hpnat_sum : Summable (fun n : ℕ+ => (1 : ℝ) / ((n : ℕ) : ℝ) ^ 2) :=
    hzeta.comp_injective PNat.coe_injective
  have hpnat_sum1 : Summable (fun n : ℕ+ => (1 : ℝ) / (((n : ℤ) : ℝ) ^ 2 + 1)) :=
    hsum.comp_injective (fun a b h => PNat.coe_injective (Int.ofNat.inj h))
  have hle1 : (∑' n : ℕ+, (1 : ℝ) / (((n : ℤ) : ℝ) ^ 2 + 1)) ≤
      ∑' n : ℕ+, (1 : ℝ) / ((n : ℕ) : ℝ) ^ 2 := by
    refine hpnat_sum1.tsum_le_tsum (fun n => ?_) hpnat_sum
    have hcast : ((n : ℤ) : ℝ) = ((n : ℕ) : ℝ) := by norm_cast
    rw [hcast]
    have hpos : (0 : ℝ) < ((n : ℕ) : ℝ) ^ 2 := by positivity
    exact one_div_le_one_div_of_le hpos (by linarith)
  have hle2 : (∑' n : ℕ+, (1 : ℝ) / ((n : ℕ) : ℝ) ^ 2) ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 :=
    tsum_comp_le_tsum_of_inj hzeta (fun _ => by positivity) PNat.coe_injective
  have h0 : (1 : ℝ) / (((0 : ℤ) : ℝ) ^ 2 + 1) = 1 := by norm_num
  rw [h0, two_nsmul]
  linarith

private noncomputable def W (z : Coordinates 3) : ℝ :=
  8 * ((1 / ((z 0 : ℝ) ^ 2 + 1)) * ((1 / ((z 1 : ℝ) ^ 2 + 1)) * (1 / ((z 2 : ℝ) ^ 2 + 1))))

private lemma W_nonneg (z : Coordinates 3) : 0 ≤ W z := by
  unfold W; positivity

private def coordEquiv : Coordinates 3 ≃ ℤ × (ℤ × ℤ) where
  toFun z := (z 0, (z 1, z 2))
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv z := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨a, b, c⟩
    rfl

private lemma summable_W : Summable W := by
  have h1 := summable_one_div_sq_add_one
  have h2 : Summable (fun p : ℤ × ℤ => (1 : ℝ) / ((p.1 : ℝ) ^ 2 + 1) * (1 / ((p.2 : ℝ) ^ 2 + 1))) :=
    h1.mul_of_nonneg h1 (fun _ => by positivity) (fun _ => by positivity)
  have h3 : Summable (fun p : ℤ × (ℤ × ℤ) =>
      (1 : ℝ) / ((p.1 : ℝ) ^ 2 + 1) * ((1 / ((p.2.1 : ℝ) ^ 2 + 1)) * (1 / ((p.2.2 : ℝ) ^ 2 + 1)))) :=
    h1.mul_of_nonneg h2 (fun _ => by positivity) (fun _ => by positivity)
  exact ((h3.mul_left 8).comp_injective coordEquiv.injective).congr (fun _ => rfl)

private lemma tsum_W_le : (∑' z : Coordinates 3, W z) ≤ 3000 := by
  have h1 := summable_one_div_sq_add_one
  have h1_nonneg : ∀ a : ℤ, 0 ≤ (1 : ℝ) / ((a : ℝ) ^ 2 + 1) := fun _ => by positivity
  have h2 : Summable (fun p : ℤ × ℤ => (1 : ℝ) / ((p.1 : ℝ) ^ 2 + 1) * (1 / ((p.2 : ℝ) ^ 2 + 1))) :=
    h1.mul_of_nonneg h1 h1_nonneg h1_nonneg
  have h3 : Summable (fun p : ℤ × (ℤ × ℤ) =>
      (1 : ℝ) / ((p.1 : ℝ) ^ 2 + 1) * ((1 / ((p.2.1 : ℝ) ^ 2 + 1)) * (1 / ((p.2.2 : ℝ) ^ 2 + 1)))) :=
    h1.mul_of_nonneg h2 h1_nonneg (fun _ => by positivity)
  have heq : (∑' z : Coordinates 3, W z) =
      8 * (∑' p : ℤ × (ℤ × ℤ),
        (1 : ℝ) / ((p.1 : ℝ) ^ 2 + 1) * ((1 / ((p.2.1 : ℝ) ^ 2 + 1)) * (1 / ((p.2.2 : ℝ) ^ 2 + 1)))) := by
    rw [← tsum_mul_left]
    exact coordEquiv.tsum_eq (fun p =>
      8 * ((1 : ℝ) / ((p.1 : ℝ) ^ 2 + 1) * ((1 / ((p.2.1 : ℝ) ^ 2 + 1)) * (1 / ((p.2.2 : ℝ) ^ 2 + 1)))))
  rw [heq]
  have hprod1 : (∑' p : ℤ × (ℤ × ℤ),
      (1 : ℝ) / ((p.1 : ℝ) ^ 2 + 1) * ((1 / ((p.2.1 : ℝ) ^ 2 + 1)) * (1 / ((p.2.2 : ℝ) ^ 2 + 1)))) =
      (∑' a : ℤ, (1 : ℝ) / ((a : ℝ) ^ 2 + 1)) *
      (∑' q : ℤ × ℤ, (1 : ℝ) / ((q.1 : ℝ) ^ 2 + 1) * (1 / ((q.2 : ℝ) ^ 2 + 1))) := by
    rw [h3.tsum_prod]
    simp_rw [tsum_mul_left, tsum_mul_right]
  have hprod2 : (∑' q : ℤ × ℤ, (1 : ℝ) / ((q.1 : ℝ) ^ 2 + 1) * (1 / ((q.2 : ℝ) ^ 2 + 1))) =
      (∑' a : ℤ, (1 : ℝ) / ((a : ℝ) ^ 2 + 1)) * (∑' b : ℤ, (1 : ℝ) / ((b : ℝ) ^ 2 + 1)) := by
    rw [h2.tsum_prod]
    simp_rw [tsum_mul_left, tsum_mul_right]
  rw [hprod1, hprod2]
  have hS : (∑' a : ℤ, (1 : ℝ) / ((a : ℝ) ^ 2 + 1)) ≤ 7 := tsum_one_div_sq_add_one_le
  have hS0 : 0 ≤ ∑' a : ℤ, (1 : ℝ) / ((a : ℝ) ^ 2 + 1) := tsum_nonneg h1_nonneg
  nlinarith

private lemma sqDistance_nonneg {d : ℕ} (B : BasisMatrix d) (z : Coordinates d) :
    0 ≤ sqDistance B z :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private lemma tsum_ite_finset_const {α : Type*} [DecidableEq α] (s : Finset α) (c : ℝ) :
    (∑' x : α, if x ∈ s then c else 0) = (s.card : ℝ) * c := by
  rw [tsum_eq_sum (s := s) (fun b hb => by simp [hb])]
  have : (∑ x ∈ s, if x ∈ s then c else 0) = ∑ _x ∈ s, c :=
    Finset.sum_congr rfl (fun x hx => by simp [hx])
  rw [this, Finset.sum_const, nsmul_eq_mul]

private lemma sqDistance_one_eq (z : Coordinates 3) :
    sqDistance 1 z = (z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2 + (z 2 : ℝ) ^ 2 := by
  simp [sqDistance, Fin.sum_univ_three]

private lemma one_le_sqDistance_one {z : Coordinates 3} (hz : z ≠ 0) :
    1 ≤ sqDistance 1 z := by
  rw [sqDistance_one_eq]
  have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 ∨ z 2 ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hz
    ext i
    fin_cases i <;> simp [hall]
  rcases hne with h0 | h1 | h2
  · have : (1 : ℤ) ≤ z 0 ^ 2 := by
      have : z 0 ≤ -1 ∨ 1 ≤ z 0 := by omega
      rcases this with h | h <;> nlinarith
    have : (1 : ℝ) ≤ (z 0 : ℝ) ^ 2 := by exact_mod_cast this
    nlinarith [sq_nonneg (z 1 : ℝ), sq_nonneg (z 2 : ℝ)]
  · have : (1 : ℤ) ≤ z 1 ^ 2 := by
      have : z 1 ≤ -1 ∨ 1 ≤ z 1 := by omega
      rcases this with h | h <;> nlinarith
    have : (1 : ℝ) ≤ (z 1 : ℝ) ^ 2 := by exact_mod_cast this
    nlinarith [sq_nonneg (z 0 : ℝ), sq_nonneg (z 2 : ℝ)]
  · have : (1 : ℤ) ≤ z 2 ^ 2 := by
      have : z 2 ≤ -1 ∨ 1 ≤ z 2 := by omega
      rcases this with h | h <;> nlinarith
    have : (1 : ℝ) ≤ (z 2 : ℝ) ^ 2 := by exact_mod_cast this
    nlinarith [sq_nonneg (z 0 : ℝ), sq_nonneg (z 1 : ℝ)]

private lemma inv_cube_le_W {z : Coordinates 3} (hz : z ≠ 0) :
    (sqDistance 1 z)⁻¹ ^ 3 ≤ W z := by
  have h1 : 1 ≤ sqDistance 1 z := one_le_sqDistance_one hz
  have hsq : sqDistance 1 z = (z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2 + (z 2 : ℝ) ^ 2 := sqDistance_one_eq z
  have ha : (z 0 : ℝ) ^ 2 + 1 ≤ 2 * sqDistance 1 z := by nlinarith [sq_nonneg (z 1 : ℝ), sq_nonneg (z 2 : ℝ)]
  have hb : (z 1 : ℝ) ^ 2 + 1 ≤ 2 * sqDistance 1 z := by nlinarith [sq_nonneg (z 0 : ℝ), sq_nonneg (z 2 : ℝ)]
  have hc : (z 2 : ℝ) ^ 2 + 1 ≤ 2 * sqDistance 1 z := by nlinarith [sq_nonneg (z 0 : ℝ), sq_nonneg (z 1 : ℝ)]
  have hmul : ((z 0 : ℝ) ^ 2 + 1) * (((z 1 : ℝ) ^ 2 + 1) * ((z 2 : ℝ) ^ 2 + 1)) ≤
      8 * sqDistance 1 z ^ 3 := by
    have h01 : ((z 0 : ℝ) ^ 2 + 1) * ((z 1 : ℝ) ^ 2 + 1) ≤ (2 * sqDistance 1 z) * (2 * sqDistance 1 z) :=
      mul_le_mul ha hb (by positivity) (by positivity)
    have h012 : ((z 0 : ℝ) ^ 2 + 1) * ((z 1 : ℝ) ^ 2 + 1) * ((z 2 : ℝ) ^ 2 + 1) ≤
        (2 * sqDistance 1 z) * (2 * sqDistance 1 z) * (2 * sqDistance 1 z) :=
      mul_le_mul h01 hc (by positivity) (by positivity)
    linarith
  unfold W
  have hpos1 : 0 < sqDistance 1 z ^ 3 := by positivity
  have hpos2 : 0 < ((z 0 : ℝ) ^ 2 + 1) * (((z 1 : ℝ) ^ 2 + 1) * ((z 2 : ℝ) ^ 2 + 1)) := by positivity
  rw [inv_pow]
  have hrew : 8 * (1 / ((z 0 : ℝ) ^ 2 + 1) * (1 / ((z 1 : ℝ) ^ 2 + 1) * (1 / ((z 2 : ℝ) ^ 2 + 1)))) =
      8 / (((z 0 : ℝ) ^ 2 + 1) * (((z 1 : ℝ) ^ 2 + 1) * ((z 2 : ℝ) ^ 2 + 1))) := by
    field_simp
  rw [hrew, inv_eq_one_div, div_le_div_iff₀ hpos1 hpos2]
  linarith

private lemma inv_pow_le_W {z : Coordinates 3} (hz : z ≠ 0) {k : ℕ} (hk : 3 ≤ k)
    {M : ℝ} (hM : 0 < M) (hsq : M ≤ sqDistance 1 z) :
    (sqDistance 1 z)⁻¹ ^ k ≤ M⁻¹ ^ (k - 3) * W z := by
  have hpos : 0 < sqDistance 1 z := lt_of_lt_of_le hM hsq
  have hk_eq : k = k - 3 + 3 := (Nat.sub_add_cancel hk).symm
  conv_lhs => rw [hk_eq, pow_add]
  have h1 : (sqDistance 1 z)⁻¹ ^ (k - 3) ≤ M⁻¹ ^ (k - 3) := by
    gcongr
  exact mul_le_mul h1 (inv_cube_le_W hz) (by positivity) (by positivity)

private lemma summable_std_inv (k : ℕ) (hk : 3 ≤ k) :
    Summable (fun z : Coordinates 3 => if z = 0 then (0 : ℝ) else inversePower (k : ℝ) (sqDistance 1 z)) := by
  refine Summable.of_nonneg_of_le (fun z => ?_) (fun z => ?_) summable_W
  · split_ifs with hz
    · exact le_rfl
    · have hpos : 0 < sqDistance 1 z := by linarith [one_le_sqDistance_one hz]
      rw [rpow_neg_natCast_eq _ hpos k]; positivity
  · split_ifs with hz
    · exact W_nonneg z
    · have hpos : 0 < sqDistance 1 z := by linarith [one_le_sqDistance_one hz]
      rw [rpow_neg_natCast_eq _ hpos k]
      have h := inv_pow_le_W hz hk (M := 1) one_pos (one_le_sqDistance_one hz)
      simpa using h

private lemma summable_std_alt (k : ℕ) (hk : 3 ≤ k) :
    Summable (fun z : Coordinates 3 => if z = 0 then (0 : ℝ) else alternate z * inversePower (k : ℝ) (sqDistance 1 z)) := by
  refine Summable.of_norm_bounded (g := fun z => if z = 0 then (0 : ℝ) else inversePower (k : ℝ) (sqDistance 1 z))
    (summable_std_inv k hk) (fun z => ?_)
  split_ifs with hz
  · simp
  · rw [norm_mul]
    have halt : ‖alternate z‖ = 1 := by unfold alternate; split_ifs <;> norm_num
    have hpos : 0 < sqDistance 1 z := by linarith [one_le_sqDistance_one hz]
    rw [halt, one_mul, Real.norm_of_nonneg]
    rw [rpow_neg_natCast_eq _ hpos k]; positivity

private def stdNeighbors : Finset (Coordinates 3) :=
  {![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]}

private lemma card_stdNeighbors : stdNeighbors.card = 6 := by decide

private lemma mem_stdNeighbors_props {z : Coordinates 3} (hz : z ∈ stdNeighbors) :
    z ≠ 0 ∧ sqDistance 1 z = 1 ∧ alternate z = -1 := by
  simp only [stdNeighbors, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨?_, ?_, ?_⟩
    · intro h; have h0 := congr_fun h 0; have h1 := congr_fun h 1; have h2 := congr_fun h 2; simp at h0 h1 h2
    · simp [sqDistance, Fin.sum_univ_three]
    · simp [alternate, Fin.sum_univ_three]

private lemma two_le_sqDistance_of_not_mem {z : Coordinates 3} (hz : z ≠ 0) (hnot : z ∉ stdNeighbors) :
    2 ≤ sqDistance 1 z := by
  rw [sqDistance_one_eq]
  have h1 : (1 : ℤ) ≤ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
    have := one_le_sqDistance_one hz
    rw [sqDistance_one_eq] at this
    exact_mod_cast this
  by_contra hlt
  have hlt_int : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 < 2 := by
    have : ((z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 : ℤ) : ℝ) < 2 := by push_cast; linarith
    exact_mod_cast this
  have heq : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1 := by omega
  have h0l : -1 ≤ z 0 := by nlinarith [sq_nonneg (z 1), sq_nonneg (z 2)]
  have h0u : z 0 ≤ 1 := by nlinarith [sq_nonneg (z 1), sq_nonneg (z 2)]
  have h1l : -1 ≤ z 1 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 2)]
  have h1u : z 1 ≤ 1 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 2)]
  have h2l : -1 ≤ z 2 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  have h2u : z 2 ≤ 1 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  apply hnot
  have hvec : z = ![z 0, z 1, z 2] := by ext i; fin_cases i <;> rfl
  rw [hvec]
  simp only [stdNeighbors, Finset.mem_insert, Finset.mem_singleton]
  interval_cases (z 0) <;> interval_cases (z 1) <;> interval_cases (z 2) <;> simp_all

private lemma Z_std_ge (k : ℕ) (hk : 3 ≤ k) :
    (6 : ℝ) ≤ ∑' z : Coordinates 3, if z = 0 then (0 : ℝ) else inversePower (k : ℝ) (sqDistance 1 z) := by
  have hsum := summable_std_inv k hk
  have hle := hsum.sum_le_tsum stdNeighbors (fun z _ => by
    split_ifs with hz
    · exact le_rfl
    · have hpos : 0 < sqDistance 1 z := by linarith [one_le_sqDistance_one hz]
      rw [rpow_neg_natCast_eq _ hpos k]; positivity)
  have hval : (∑ z ∈ stdNeighbors, if z = 0 then (0 : ℝ) else inversePower (k : ℝ) (sqDistance 1 z)) = 6 := by
    have : ∀ z ∈ stdNeighbors, (if z = 0 then (0 : ℝ) else inversePower (k : ℝ) (sqDistance 1 z)) = 1 := by
      intro z hz
      obtain ⟨hne, hsq, _⟩ := mem_stdNeighbors_props hz
      simp [hne, hsq, inversePower]
    rw [Finset.sum_congr rfl this, Finset.sum_const, card_stdNeighbors, nsmul_eq_mul]
    norm_num
  linarith

private lemma A_std_ge :
    (-6.5 : ℝ) ≤ ∑' z : Coordinates 3, if z = 0 then (0 : ℝ) else alternate z * inversePower ((60 : ℕ) : ℝ) (sqDistance 1 z) := by
  let f : Coordinates 3 → ℝ := fun z => if z = 0 then 0 else alternate z * inversePower ((60 : ℕ) : ℝ) (sqDistance 1 z)
  let g : Coordinates 3 → ℝ := fun z => if z ∈ stdNeighbors then (-1 : ℝ) else -((2 : ℝ)⁻¹ ^ 57 * W z)
  have hfg : ∀ z, g z ≤ f z := by
    intro z
    by_cases hz : z ∈ stdNeighbors
    · obtain ⟨hne, hsq, halt⟩ := mem_stdNeighbors_props hz
      simp [f, g, hz, hne, hsq, halt, inversePower]
    · simp only [g, hz, ↓reduceIte, f]
      split_ifs with hz0
      · have hW0 : 0 ≤ (2 : ℝ)⁻¹ ^ 57 * W z := by have := W_nonneg z; positivity
        linarith
      · have hsq2 : 2 ≤ sqDistance 1 z := two_le_sqDistance_of_not_mem hz0 hz
        have hr : inversePower ((60 : ℕ) : ℝ) (sqDistance 1 z) = (sqDistance 1 z)⁻¹ ^ 60 :=
          rpow_neg_natCast_eq _ (by linarith) 60
        rw [hr]
        have hbound : (sqDistance 1 z)⁻¹ ^ 60 ≤ (2 : ℝ)⁻¹ ^ 57 * W z :=
          inv_pow_le_W hz0 (by norm_num) (M := 2) (by norm_num) hsq2
        have halt : -1 ≤ alternate z := by unfold alternate; split_ifs <;> norm_num
        have hpos : 0 ≤ (sqDistance 1 z)⁻¹ ^ 60 := by have := sqDistance_nonneg 1 z; positivity
        nlinarith
  have hg_sum : Summable g := by
    have h1 : Summable (fun z : Coordinates 3 => if z ∈ stdNeighbors then (-1 : ℝ) + (2 : ℝ)⁻¹ ^ 57 * W z else 0) :=
      summable_of_ne_finset_zero (s := stdNeighbors) (by intro b hb; simp [hb])
    have h2 : Summable (fun z : Coordinates 3 => -((2 : ℝ)⁻¹ ^ 57 * W z)) :=
      (summable_W.mul_left ((2 : ℝ)⁻¹ ^ 57)).neg
    exact (h1.add h2).congr (fun z => by by_cases hz : z ∈ stdNeighbors <;> simp [g, hz])
  have hle : (∑' z, g z) ≤ ∑' z, f z := hg_sum.tsum_le_tsum hfg (summable_std_alt 60 (by norm_num))
  have hg_ge : (-6.5 : ℝ) ≤ ∑' z, g z := by
    have h1 : Summable (fun z : Coordinates 3 => if z ∈ stdNeighbors then (-1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := stdNeighbors) (by intro b hb; simp [hb])
    have h2 : Summable (fun z : Coordinates 3 => -((2 : ℝ)⁻¹ ^ 57 * W z)) :=
      (summable_W.mul_left ((2 : ℝ)⁻¹ ^ 57)).neg
    have hge : (∑' z, ((if z ∈ stdNeighbors then (-1 : ℝ) else 0) + -((2 : ℝ)⁻¹ ^ 57 * W z))) ≤ ∑' z, g z := by
      refine (h1.add h2).tsum_le_tsum (fun z => ?_) hg_sum
      by_cases hz : z ∈ stdNeighbors
      · simp only [g, hz, ↓reduceIte]
        have hW0 : 0 ≤ (2 : ℝ)⁻¹ ^ 57 * W z := by have := W_nonneg z; positivity
        linarith
      · simp [g, hz]
    rw [h1.tsum_add h2, tsum_ite_finset_const stdNeighbors, card_stdNeighbors,
      tsum_neg, tsum_mul_left] at hge
    have hW := tsum_W_le
    have hpow : (2 : ℝ)⁻¹ ^ 57 * 3000 ≤ 0.5 := by norm_num
    norm_num at hge
    nlinarith
  exact hg_ge.trans hle

private lemma correlation_alternate (z : Coordinates 3) :
    correlation 2 alternate z = alternate z := by
  unfold correlation
  have hterm : ∀ a : Fin 3 → Fin 2,
      alternate (representative a) * alternate (representative a + z) = alternate z := by
    intro a
    unfold alternate
    have hsum : (∑ i : Fin 3, (representative a + z) i) =
        (∑ i : Fin 3, representative a i) + (∑ i : Fin 3, z i) := by
      simp [Finset.sum_add_distrib]
    rw [hsum]
    set s1 := ∑ i : Fin 3, representative a i
    set s2 := ∑ i : Fin 3, z i
    by_cases h1 : s1 % 2 = 0 <;> by_cases h2 : s2 % 2 = 0
    · have h3 : (s1 + s2) % 2 = 0 := by omega
      rw [if_pos h1, if_pos h3, if_pos h2]; norm_num
    · have h3 : (s1 + s2) % 2 ≠ 0 := by omega
      rw [if_pos h1, if_neg h3, if_neg h2]; norm_num
    · have h3 : (s1 + s2) % 2 ≠ 0 := by omega
      rw [if_neg h1, if_neg h3, if_pos h2]; norm_num
    · have h3 : (s1 + s2) % 2 = 0 := by omega
      rw [if_neg h1, if_pos h3, if_neg h2]; norm_num
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  norm_num

private lemma sqDistance_smul {d : ℕ} (c : ℝ) (B : BasisMatrix d) (z : Coordinates d) :
    sqDistance (c • B) z = c ^ 2 * sqDistance B z := by
  simp only [sqDistance, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private lemma energy_std_ge (s : ℝ) (hs : 0 < s) (p : ℕ) (hp : 120 ≤ p) :
    (-6.5 : ℝ) ≤ energy (s • (1 : BasisMatrix 3)) 2 alternate (inversePower (p : ℝ)) (inversePower ((60 : ℕ) : ℝ)) := by
  unfold energy
  have hs2 : 0 < s ^ 2 := by positivity
  have hterm : ∀ z : Coordinates 3,
      (if z = 0 then (0 : ℝ) else
        inversePower (p : ℝ) (sqDistance (s • (1 : BasisMatrix 3)) z) +
        correlation 2 alternate z * inversePower ((60 : ℕ) : ℝ) (sqDistance (s • (1 : BasisMatrix 3)) z)) =
      (s ^ 2)⁻¹ ^ p * (if z = 0 then 0 else inversePower (p : ℝ) (sqDistance 1 z)) +
      (s ^ 2)⁻¹ ^ 60 * (if z = 0 then 0 else alternate z * inversePower ((60 : ℕ) : ℝ) (sqDistance 1 z)) := by
    intro z
    split_ifs with hz
    · ring
    · rw [correlation_alternate, sqDistance_smul]
      have hsq : 0 < sqDistance 1 z := by linarith [one_le_sqDistance_one hz]
      rw [rpow_neg_natCast_eq _ (mul_pos hs2 hsq) p, rpow_neg_natCast_eq _ hsq p,
        rpow_neg_natCast_eq _ (mul_pos hs2 hsq) 60, rpow_neg_natCast_eq _ hsq 60,
        mul_inv, mul_pow, mul_pow]
      ring
  simp_rw [hterm]
  have h1 := (summable_std_inv p (by omega)).mul_left ((s ^ 2)⁻¹ ^ p)
  have h2 := (summable_std_alt 60 (by norm_num)).mul_left ((s ^ 2)⁻¹ ^ 60)
  rw [h1.tsum_add h2, tsum_mul_left, tsum_mul_left]
  have hZ : (6 : ℝ) ≤ ∑' z : Coordinates 3, if z = 0 then 0 else inversePower (p : ℝ) (sqDistance 1 z) :=
    Z_std_ge p (by omega)
  have hA : (-6.5 : ℝ) ≤ ∑' z : Coordinates 3, if z = 0 then 0 else alternate z * inversePower ((60 : ℕ) : ℝ) (sqDistance 1 z) :=
    A_std_ge
  set u : ℝ := (s ^ 2)⁻¹
  have hu : 0 < u := inv_pos.mpr hs2
  have hcomb : u ^ p * 6 + u ^ 60 * (-6.5) ≤
      u ^ p * (∑' z : Coordinates 3, if z = 0 then 0 else inversePower (p : ℝ) (sqDistance 1 z)) +
      u ^ 60 * (∑' z : Coordinates 3, if z = 0 then 0 else alternate z * inversePower ((60 : ℕ) : ℝ) (sqDistance 1 z)) := by
    gcongr
  by_cases hu1 : u ≤ 1
  · have hu60 : u ^ 60 ≤ 1 := pow_le_one₀ hu.le hu1
    have hup : 0 ≤ u ^ p := by positivity
    nlinarith
  · push_neg at hu1
    have hup : u ^ 120 ≤ u ^ p := pow_le_pow_right₀ hu1.le hp
    have hu120 : u ^ 120 = (u ^ 60) ^ 2 := by ring
    nlinarith [sq_nonneg (u ^ 60 - 13 / 24)]

private def B0 : BasisMatrix 3 := !![2, 0, 1; 0, 2, 1; 0, 0, 1]

private noncomputable def cB : ℝ := Real.sqrt (1001 / 3000)

private noncomputable def Cmat : BasisMatrix 3 := cB • B0

private lemma cB_sq : cB ^ 2 = 1001 / 3000 :=
  Real.sq_sqrt (by norm_num)

private lemma Cmat_det_ne_zero : Cmat.det ≠ 0 := by
  unfold Cmat
  rw [Matrix.det_smul, Fintype.card_fin]
  have hB0 : B0.det = 4 := by
    simp [B0, Matrix.det_fin_three]
    norm_num
  rw [hB0]
  have hc : cB ≠ 0 := by
    unfold cB
    positivity
  positivity

private noncomputable def psi (z : Coordinates 3) : ℝ :=
  if z 2 % 2 = 0 then 1 else -1

private lemma admissible_psi : Admissible 2 psi := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · simp [psi]
  · intro x i
    unfold psi
    fin_cases i
    · simp
    · simp
    · have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
      simp only [Pi.add_apply, h2, Pi.single_eq_same]
      have : (x 2 + ((2 : ℕ) : ℤ)) % 2 = x 2 % 2 := by omega
      rw [this]
  · have hsq : ∀ a : Fin 3 → Fin 2, psi (representative a) ^ 2 = 1 := by
      intro a; unfold psi; split_ifs <;> norm_num
    simp_rw [hsq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_num

private lemma correlation_psi (z : Coordinates 3) :
    correlation 2 psi z = psi z := by
  unfold correlation
  have hterm : ∀ a : Fin 3 → Fin 2,
      psi (representative a) * psi (representative a + z) = psi z := by
    intro a
    unfold psi
    simp only [Pi.add_apply]
    set s1 := representative a 2
    set s2 := z 2
    by_cases h1 : s1 % 2 = 0 <;> by_cases h2 : s2 % 2 = 0
    · have h3 : (s1 + s2) % 2 = 0 := by omega
      rw [if_pos h1, if_pos h3, if_pos h2]; norm_num
    · have h3 : (s1 + s2) % 2 ≠ 0 := by omega
      rw [if_pos h1, if_neg h3, if_neg h2]; norm_num
    · have h3 : (s1 + s2) % 2 ≠ 0 := by omega
      rw [if_neg h1, if_neg h3, if_pos h2]; norm_num
    · have h3 : (s1 + s2) % 2 = 0 := by omega
      rw [if_neg h1, if_pos h3, if_neg h2]; norm_num
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  norm_num

private def bccMap (z : Coordinates 3) : Coordinates 3 :=
  ![2 * z 0 + z 2, 2 * z 1 + z 2, z 2]

private lemma bccMap_injective : Function.Injective bccMap := by
  intro x y h
  have h0 : 2 * x 0 + x 2 = 2 * y 0 + y 2 := congr_fun h 0
  have h1 : 2 * x 1 + x 2 = 2 * y 1 + y 2 := congr_fun h 1
  have h2 : x 2 = y 2 := congr_fun h 2
  ext i
  fin_cases i
  · dsimp; omega
  · dsimp; omega
  · dsimp; omega

private lemma bccMap_eq_zero_iff (z : Coordinates 3) : bccMap z = 0 ↔ z = 0 := by
  constructor
  · intro h
    apply bccMap_injective
    rw [h]
    ext i; fin_cases i <;> simp [bccMap]
  · rintro rfl
    ext i; fin_cases i <;> simp [bccMap]

private lemma sqDistance_B0 (z : Coordinates 3) :
    sqDistance B0 z = sqDistance 1 (bccMap z) := by
  simp [sqDistance, B0, bccMap, Fin.sum_univ_three, Matrix.mulVec, dotProduct]

private lemma sqDistance_Cmat (z : Coordinates 3) :
    sqDistance Cmat z = (1001 / 3000) * sqDistance 1 (bccMap z) := by
  unfold Cmat
  rw [sqDistance_smul, cB_sq, sqDistance_B0]

private def bccNeighbors : Finset (Coordinates 3) :=
  {![0, 0, 1], ![-1, 0, 1], ![0, -1, 1], ![-1, -1, 1],
   ![0, 0, -1], ![1, 0, -1], ![0, 1, -1], ![1, 1, -1]}

private lemma card_bccNeighbors : bccNeighbors.card = 8 := by decide

private lemma mem_bccNeighbors_props {z : Coordinates 3} (hz : z ∈ bccNeighbors) :
    z ≠ 0 ∧ sqDistance 1 (bccMap z) = 3 ∧ psi z = -1 := by
  simp only [bccNeighbors, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨?_, ?_, ?_⟩
    · intro h; have h2 := congr_fun h 2; simp at h2
    · simp [sqDistance, bccMap, Fin.sum_univ_three]; norm_num
    · simp [psi]

private lemma four_le_sqDistance_bcc_of_not_mem {z : Coordinates 3} (hz : z ≠ 0) (hnot : z ∉ bccNeighbors) :
    4 ≤ sqDistance 1 (bccMap z) := by
  rw [sqDistance_one_eq]
  set a := 2 * z 0 + z 2
  set b := 2 * z 1 + z 2
  set c := z 2
  have hb0 : bccMap z 0 = a := rfl
  have hb1 : bccMap z 1 = b := rfl
  have hb2 : bccMap z 2 = c := rfl
  rw [hb0, hb1, hb2]
  by_cases hc : c % 2 = 0
  · have ha2 : a % 2 = 0 := by omega
    have hb2' : b % 2 = 0 := by omega
    have hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hz
      ext i; fin_cases i
      · dsimp; omega
      · dsimp; omega
      · dsimp; omega
    rcases hne with ha0 | hb0' | hc0
    · have : (4 : ℤ) ≤ a ^ 2 := by
        have : a ≤ -2 ∨ 2 ≤ a := by omega
        rcases this with h | h <;> nlinarith
      have : (4 : ℝ) ≤ (a : ℝ) ^ 2 := by exact_mod_cast this
      nlinarith [sq_nonneg (b : ℝ), sq_nonneg (c : ℝ)]
    · have : (4 : ℤ) ≤ b ^ 2 := by
        have : b ≤ -2 ∨ 2 ≤ b := by omega
        rcases this with h | h <;> nlinarith
      have : (4 : ℝ) ≤ (b : ℝ) ^ 2 := by exact_mod_cast this
      nlinarith [sq_nonneg (a : ℝ), sq_nonneg (c : ℝ)]
    · have : (4 : ℤ) ≤ c ^ 2 := by
        have : c ≤ -2 ∨ 2 ≤ c := by omega
        rcases this with h | h <;> nlinarith
      have : (4 : ℝ) ≤ (c : ℝ) ^ 2 := by exact_mod_cast this
      nlinarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ)]
  · by_contra hlt
    have hlt_int : a ^ 2 + b ^ 2 + c ^ 2 < 4 := by
      have : ((a ^ 2 + b ^ 2 + c ^ 2 : ℤ) : ℝ) < 4 := by push_cast; linarith
      exact_mod_cast this
    have ha_odd : a % 2 ≠ 0 := by omega
    have hb_odd : b % 2 ≠ 0 := by omega
    have ha_b : a = 1 ∨ a = -1 := by
      have : -1 ≤ a ∧ a ≤ 1 := by
        constructor <;> nlinarith [sq_nonneg b, sq_nonneg c]
      omega
    have hb_b : b = 1 ∨ b = -1 := by
      have : -1 ≤ b ∧ b ≤ 1 := by
        constructor <;> nlinarith [sq_nonneg a, sq_nonneg c]
      omega
    have hc_b : c = 1 ∨ c = -1 := by
      have : -1 ≤ c ∧ c ≤ 1 := by
        constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
      omega
    apply hnot
    have hvec : z = ![z 0, z 1, z 2] := by ext i; fin_cases i <;> rfl
    rw [hvec]
    simp only [bccNeighbors, Finset.mem_insert, Finset.mem_singleton]
    rcases ha_b with ha1 | ha1 <;> rcases hb_b with hb1 | hb1 <;> rcases hc_b with hc1 | hc1
    all_goals
      have hz0 : z 0 = (a - c) / 2 := by omega
      have hz1 : z 1 = (b - c) / 2 := by omega
      have hz2 : z 2 = c := rfl
      rw [hz0, hz1, hz2, ha1, hb1, hc1]
      norm_num

private lemma summable_W_bcc : Summable (fun z => W (bccMap z)) :=
  summable_W.comp_injective bccMap_injective

private lemma tsum_W_bcc_le : (∑' z : Coordinates 3, W (bccMap z)) ≤ 3000 := by
  have hle : (∑' z : Coordinates 3, W (bccMap z)) ≤ ∑' w : Coordinates 3, W w :=
    tsum_comp_le_tsum_of_inj summable_W W_nonneg bccMap_injective
  linarith [tsum_W_le]

private lemma summable_bcc_inv (k : ℕ) (hk : 3 ≤ k) :
    Summable (fun z : Coordinates 3 =>
      if z = 0 then (0 : ℝ) else ((1 / 3 : ℝ) * sqDistance 1 (bccMap z))⁻¹ ^ k) := by
  refine Summable.of_nonneg_of_le (fun z => ?_) (fun z => ?_) (summable_W_bcc.mul_left ((3 : ℝ) ^ k))
  · split_ifs
    · exact le_rfl
    · have := sqDistance_nonneg 1 (bccMap z); positivity
  · split_ifs with hz
    · have := W_nonneg (bccMap z); positivity
    · have hne : bccMap z ≠ 0 := by rwa [ne_eq, bccMap_eq_zero_iff]
      have h1 : 1 ≤ sqDistance 1 (bccMap z) := one_le_sqDistance_one hne
      have hmul : ((1 / 3 : ℝ) * sqDistance 1 (bccMap z))⁻¹ ^ k = (3 : ℝ) ^ k * (sqDistance 1 (bccMap z))⁻¹ ^ k := by
        rw [mul_inv, mul_pow]; norm_num
      rw [hmul]
      have hle := inv_pow_le_W hne hk (M := 1) one_pos h1
      simp only [inv_one, one_pow, one_mul] at hle
      gcongr

private lemma summable_bcc_psi (k : ℕ) (hk : 3 ≤ k) :
    Summable (fun z : Coordinates 3 =>
      if z = 0 then (0 : ℝ) else psi z * ((1 / 3 : ℝ) * sqDistance 1 (bccMap z))⁻¹ ^ k) := by
  refine Summable.of_norm_bounded (summable_bcc_inv k hk) (fun z => ?_)
  split_ifs with hz
  · simp
  · rw [norm_mul]
    have hpsi : ‖psi z‖ = 1 := by unfold psi; split_ifs <;> norm_num
    rw [hpsi, one_mul, Real.norm_of_nonneg]
    have := sqDistance_nonneg 1 (bccMap z); positivity

private lemma bcc_tail_bound (k : ℕ) (hk : 60 ≤ k) :
    ∀ z : Coordinates 3, z ≠ 0 → z ∉ bccNeighbors →
      ((1 / 3 : ℝ) * sqDistance 1 (bccMap z))⁻¹ ^ k ≤ 27 * ((3 / 4 : ℝ) ^ 57) * W (bccMap z) := by
  intro z hz hnot
  have hne : bccMap z ≠ 0 := by rwa [ne_eq, bccMap_eq_zero_iff]
  have h4 : 4 ≤ sqDistance 1 (bccMap z) := four_le_sqDistance_bcc_of_not_mem hz hnot
  have hmul : ((1 / 3 : ℝ) * sqDistance 1 (bccMap z))⁻¹ ^ k =
      (3 : ℝ) ^ k * (sqDistance 1 (bccMap z))⁻¹ ^ k := by
    rw [mul_inv, mul_pow]; norm_num
  rw [hmul]
  have hle := inv_pow_le_W hne (k := k) (by omega) (M := 4) (by norm_num) h4
  have hpow : (3 : ℝ) ^ k * ((4 : ℝ)⁻¹ ^ (k - 3) * W (bccMap z)) =
      27 * ((3 / 4 : ℝ) ^ (k - 3)) * W (bccMap z) := by
    have hk3 : k = 3 + (k - 3) := by omega
    conv_lhs => rw [hk3, pow_add]
    rw [div_eq_mul_inv, mul_pow]
    norm_num
    ring
  have hmono : (3 / 4 : ℝ) ^ (k - 3) ≤ (3 / 4 : ℝ) ^ 57 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h1 : (3 : ℝ) ^ k * (sqDistance 1 (bccMap z))⁻¹ ^ k ≤
      (3 : ℝ) ^ k * ((4 : ℝ)⁻¹ ^ (k - 3) * W (bccMap z)) := by gcongr
  rw [hpow] at h1
  have hW0 := W_nonneg (bccMap z)
  nlinarith

private lemma Z_bcc_le (k : ℕ) (hk : 60 ≤ k) :
    (∑' z : Coordinates 3, if z = 0 then (0 : ℝ) else ((1 / 3 : ℝ) * sqDistance 1 (bccMap z))⁻¹ ^ k) ≤ 8.01 := by
  let f : Coordinates 3 → ℝ := fun z => if z = 0 then 0 else ((1 / 3 : ℝ) * sqDistance 1 (bccMap z))⁻¹ ^ k
  let g : Coordinates 3 → ℝ := fun z =>
    (if z ∈ bccNeighbors then (1 : ℝ) else 0) + 27 * ((3 / 4 : ℝ) ^ 57) * W (bccMap z)
  have h1 : Summable (fun z : Coordinates 3 => if z ∈ bccNeighbors then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := bccNeighbors) (by intro b hb; simp [hb])
  have h2 : Summable (fun z : Coordinates 3 => 27 * ((3 / 4 : ℝ) ^ 57) * W (bccMap z)) :=
    summable_W_bcc.mul_left _
  have hfg : ∀ z, f z ≤ g z := by
    intro z
    by_cases hz : z ∈ bccNeighbors
    · obtain ⟨hne, hsq, _⟩ := mem_bccNeighbors_props hz
      simp only [f, g, hz, hne, ↓reduceIte, hsq]
      have h1' : ((1 / 3 : ℝ) * 3)⁻¹ ^ k = 1 := by norm_num
      rw [h1']
      have hW0 : 0 ≤ 27 * ((3 / 4 : ℝ) ^ 57) * W (bccMap z) := by
        have := W_nonneg (bccMap z); positivity
      linarith
    · simp only [f, g, hz, ↓reduceIte, zero_add]
      split_ifs with hz0
      · have := W_nonneg (bccMap z); positivity
      · exact bcc_tail_bound k hk z hz0 hz
  have hle : (∑' z, f z) ≤ ∑' z, g z := (summable_bcc_inv k (by omega)).tsum_le_tsum hfg (h1.add h2)
  have hg_eq : (∑' z, g z) = 8 + 27 * ((3 / 4 : ℝ) ^ 57) * (∑' z, W (bccMap z)) := by
    change (∑' z, ((if z ∈ bccNeighbors then (1 : ℝ) else 0) + 27 * ((3 / 4 : ℝ) ^ 57) * W (bccMap z))) = _
    rw [h1.tsum_add h2, tsum_ite_finset_const bccNeighbors, card_bccNeighbors, tsum_mul_left]
    norm_num
  rw [hg_eq] at hle
  have hW := tsum_W_bcc_le
  have hnum : 27 * ((3 / 4 : ℝ) ^ 57) * 3000 ≤ 0.01 := by norm_num
  nlinarith

private lemma A_bcc_le :
    (∑' z : Coordinates 3, if z = 0 then (0 : ℝ) else psi z * ((1 / 3 : ℝ) * sqDistance 1 (bccMap z))⁻¹ ^ 60) ≤ -7.99 := by
  let f : Coordinates 3 → ℝ := fun z => if z = 0 then 0 else psi z * ((1 / 3 : ℝ) * sqDistance 1 (bccMap z))⁻¹ ^ 60
  let g : Coordinates 3 → ℝ := fun z =>
    (if z ∈ bccNeighbors then (-1 : ℝ) else 0) + 27 * ((3 / 4 : ℝ) ^ 57) * W (bccMap z)
  have h1 : Summable (fun z : Coordinates 3 => if z ∈ bccNeighbors then (-1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := bccNeighbors) (by intro b hb; simp [hb])
  have h2 : Summable (fun z : Coordinates 3 => 27 * ((3 / 4 : ℝ) ^ 57) * W (bccMap z)) :=
    summable_W_bcc.mul_left _
  have hfg : ∀ z, f z ≤ g z := by
    intro z
    by_cases hz : z ∈ bccNeighbors
    · obtain ⟨hne, hsq, hpsi⟩ := mem_bccNeighbors_props hz
      simp only [f, g, hz, hne, ↓reduceIte, hsq, hpsi]
      have h1' : -1 * ((1 / 3 : ℝ) * 3)⁻¹ ^ 60 = -1 := by norm_num
      rw [h1']
      have hW0 : 0 ≤ 27 * ((3 / 4 : ℝ) ^ 57) * W (bccMap z) := by
        have := W_nonneg (bccMap z); positivity
      linarith
    · simp only [f, g, hz, ↓reduceIte, zero_add]
      split_ifs with hz0
      · have := W_nonneg (bccMap z); positivity
      · have hle := bcc_tail_bound 60 (by norm_num) z hz0 hz
        have hpsi : psi z ≤ 1 := by unfold psi; split_ifs <;> norm_num
        have hpos : 0 ≤ ((1 / 3 : ℝ) * sqDistance 1 (bccMap z))⁻¹ ^ 60 := by
          have := sqDistance_nonneg 1 (bccMap z); positivity
        nlinarith
  have hle : (∑' z, f z) ≤ ∑' z, g z := (summable_bcc_psi 60 (by norm_num)).tsum_le_tsum hfg (h1.add h2)
  have hg_eq : (∑' z, g z) = -8 + 27 * ((3 / 4 : ℝ) ^ 57) * (∑' z, W (bccMap z)) := by
    change (∑' z, ((if z ∈ bccNeighbors then (-1 : ℝ) else 0) + 27 * ((3 / 4 : ℝ) ^ 57) * W (bccMap z))) = _
    rw [h1.tsum_add h2, tsum_ite_finset_const bccNeighbors, card_bccNeighbors, tsum_mul_left]
    norm_num
  rw [hg_eq] at hle
  have hW := tsum_W_bcc_le
  have hnum : 27 * ((3 / 4 : ℝ) ^ 57) * 3000 ≤ 0.01 := by norm_num
  nlinarith

private lemma energy_Cmat_lt (p : ℕ) (hp : 50000 ≤ p) :
    energy Cmat 2 psi (inversePower (p : ℝ)) (inversePower ((60 : ℕ) : ℝ)) < -6.5 := by
  unfold energy
  have hterm : ∀ z : Coordinates 3,
      (if z = 0 then (0 : ℝ) else
        inversePower (p : ℝ) (sqDistance Cmat z) +
        correlation 2 psi z * inversePower ((60 : ℕ) : ℝ) (sqDistance Cmat z)) =
      (1001 / 1000 : ℝ)⁻¹ ^ p * (if z = 0 then 0 else ((1 / 3 : ℝ) * sqDistance 1 (bccMap z))⁻¹ ^ p) +
      (1001 / 1000 : ℝ)⁻¹ ^ 60 * (if z = 0 then 0 else psi z * ((1 / 3 : ℝ) * sqDistance 1 (bccMap z))⁻¹ ^ 60) := by
    intro z
    split_ifs with hz
    · ring
    · rw [correlation_psi, sqDistance_Cmat]
      have hne : bccMap z ≠ 0 := by rwa [ne_eq, bccMap_eq_zero_iff]
      have hsq : 0 < sqDistance 1 (bccMap z) := by linarith [one_le_sqDistance_one hne]
      have hrew : (1001 / 3000 : ℝ) * sqDistance 1 (bccMap z) =
          (1001 / 1000 : ℝ) * ((1 / 3 : ℝ) * sqDistance 1 (bccMap z)) := by ring
      rw [hrew, rpow_neg_natCast_eq _ (by positivity) p, rpow_neg_natCast_eq _ (by positivity) 60,
        mul_inv, mul_pow, mul_pow]
      ring
  simp_rw [hterm]
  have h1 := (summable_bcc_inv p (by omega)).mul_left ((1001 / 1000 : ℝ)⁻¹ ^ p)
  have h2 := (summable_bcc_psi 60 (by norm_num)).mul_left ((1001 / 1000 : ℝ)⁻¹ ^ 60)
  rw [h1.tsum_add h2, tsum_mul_left, tsum_mul_left]
  have hZ := Z_bcc_le p (by omega)
  have hA := A_bcc_le
  have hpow_p : (1001 / 1000 : ℝ)⁻¹ ^ p ≤ 1 / 50 := by
    have hbern : (50 : ℝ) ≤ (1001 / 1000 : ℝ) ^ p := by
      have h := one_add_mul_le_pow (a := (1 / 1000 : ℝ)) (by norm_num) p
      have h1001 : (1 : ℝ) + 1 / 1000 = 1001 / 1000 := by norm_num
      rw [h1001] at h
      have hp' : (50000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    rw [inv_pow, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hbern
  have hpow_60 : (10 / 11 : ℝ) ≤ (1001 / 1000 : ℝ)⁻¹ ^ 60 := by
    rw [inv_pow]
    have h11 : (1001 / 1000 : ℝ) ^ 60 ≤ 11 / 10 := by norm_num
    rw [inv_eq_one_div]
    have : (10 / 11 : ℝ) = 1 / (11 / 10 : ℝ) := by norm_num
    rw [this]
    exact one_div_le_one_div_of_le (by positivity) h11
  have hZ0 : 0 ≤ ∑' z : Coordinates 3, if z = 0 then (0 : ℝ) else ((1 / 3 : ℝ) * sqDistance 1 (bccMap z))⁻¹ ^ p :=
    tsum_nonneg (fun z => by split_ifs; exact le_rfl; have := sqDistance_nonneg 1 (bccMap z); positivity)
  have hstep1 : (1001 / 1000 : ℝ)⁻¹ ^ p * (∑' z : Coordinates 3, if z = 0 then 0 else ((1 / 3 : ℝ) * sqDistance 1 (bccMap z))⁻¹ ^ p) ≤ (1 / 50 : ℝ) * 8.01 :=
    mul_le_mul hpow_p hZ hZ0 (by norm_num)
  have hstep2 : (1001 / 1000 : ℝ)⁻¹ ^ 60 * (∑' z : Coordinates 3, if z = 0 then 0 else psi z * ((1 / 3 : ℝ) * sqDistance 1 (bccMap z))⁻¹ ^ 60) ≤ (10 / 11 : ℝ) * (-7.99) := by
    have hneg : (∑' z : Coordinates 3, if z = 0 then 0 else psi z * ((1 / 3 : ℝ) * sqDistance 1 (bccMap z))⁻¹ ^ 60) ≤ -7.99 := hA
    nlinarith
  linarith

end OMA.P_arxiv_2004_04553

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2004_04553.main) := by
  intro h
  obtain ⟨δ₀, _, _, _, hpow, _⟩ := h 3 (by norm_num)
  set p : ℕ := max 50000 (Nat.ceil (60 + δ₀) + 1)
  have hp50000 : 50000 ≤ p := le_max_left _ _
  have hp120 : 120 ≤ p := by omega
  have hp_gt : (3 : ℝ) / 2 < (p : ℝ) := by
    have : (50000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp50000
    linarith
  have hq_gt : (3 : ℝ) / 2 < ((60 : ℕ) : ℝ) := by norm_num
  have hdiff : δ₀ < (p : ℝ) - ((60 : ℕ) : ℝ) := by
    have h1 : Nat.ceil (60 + δ₀) + 1 ≤ p := le_max_right _ _
    have h2 : (Nat.ceil (60 + δ₀) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h1
    have h3 : 60 + δ₀ ≤ (Nat.ceil (60 + δ₀) : ℝ) := Nat.le_ceil _
    norm_num at *
    linarith
  obtain ⟨s, hs, _, _, _, hmin⟩ := hpow (p : ℝ) ((60 : ℕ) : ℝ) hp_gt hq_gt hdiff
  have hle := hmin OMA.P_arxiv_2004_04553.Cmat 2 OMA.P_arxiv_2004_04553.psi
    OMA.P_arxiv_2004_04553.Cmat_det_ne_zero OMA.P_arxiv_2004_04553.admissible_psi
  have hstd := OMA.P_arxiv_2004_04553.energy_std_ge s hs p hp120
  have hbcc := OMA.P_arxiv_2004_04553.energy_Cmat_lt p hp50000
  exact not_lt_of_ge (hstd.trans hle) hbcc
