import OMAStatements.S_mo_288164
import Mathlib

namespace OMA.MO288164

open OMA.S_mo_288164

noncomputable def α0 : ℝ := Real.sqrt 2 / 10

lemma sqrt2_lo : (1.4 : ℝ) < Real.sqrt 2 := by
  rw [show (1.4:ℝ) = Real.sqrt (1.4^2) by rw [Real.sqrt_sq]; norm_num]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma sqrt2_hi : Real.sqrt 2 < 1.42 := by
  rw [show (1.42:ℝ) = Real.sqrt (1.42^2) by rw [Real.sqrt_sq]; norm_num]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma α0_pos : 0 < α0 := by unfold α0; have := sqrt2_lo; linarith

lemma α0_seven : 7 * α0 < 1 := by unfold α0; have := sqrt2_hi; linarith

lemma α0_le_one : α0 ≤ 1 := by unfold α0; have := sqrt2_hi; linarith

lemma div_α0_le (x : ℝ) (hx : 0 ≤ x) : x / α0 ≤ 8 * x := by
  rw [div_le_iff₀ α0_pos]
  unfold α0; have := sqrt2_lo; nlinarith

lemma irr_α0 : Irrational α0 := by
  have := irrational_sqrt_two.div_natCast (m := 10) (by norm_num)
  simpa [α0] using this

/-- the value `(j+1)^2 + 1` -/
def v (j : ℕ) : ℕ := (j + 1) ^ 2 + 1

noncomputable def cc (j : ℕ) : ℤ := ⌈((v j : ℕ) : ℝ) / α0⌉

lemma cc_ge (j : ℕ) : ((v j : ℕ) : ℝ) / α0 ≤ cc j := Int.le_ceil _

lemma cc_lt (j : ℕ) : (cc j : ℝ) < ((v j : ℕ) : ℝ) / α0 + 1 := Int.ceil_lt_add_one _

lemma v_ge (j : ℕ) : (2 : ℝ) ≤ ((v j : ℕ) : ℝ) := by
  have : 2 ≤ v j := by
    unfold v; have : 1 ≤ (j+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos j); omega
  exact_mod_cast this

lemma cc_ge2 (j : ℕ) : 2 ≤ cc j := by
  have h1 := cc_ge j
  have h2 := v_ge j
  have h3 : ((v j : ℕ) : ℝ) ≤ ((v j : ℕ) : ℝ) / α0 := by
    rw [le_div_iff₀ α0_pos]; have := α0_le_one; nlinarith
  have : (2 : ℝ) ≤ cc j := by linarith
  exact_mod_cast this

noncomputable def g (p : ℕ × ℕ) : ℕ := (cc p.1 + p.2 - 1).toNat

lemma g_cast (j i : ℕ) : ((g (j, i) : ℕ) : ℤ) = cc j + i - 1 := by
  unfold g
  have := cc_ge2 j
  simp only
  rw [Int.toNat_of_nonneg (by omega)]

lemma floor_g (j i : ℕ) (hi : i < 7) :
    ⌊((((g (j, i) : ℕ) : ℤ) + 1 : ℤ) : ℝ) * α0⌋ = ((j + 1 : ℕ) : ℤ) ^ 2 + 1 := by
  rw [g_cast]
  have hc : (((cc j + i - 1 + 1 : ℤ)) : ℝ) = (cc j : ℝ) + i := by push_cast; ring
  rw [hc, Int.floor_eq_iff]
  have hv : ((((j + 1 : ℕ) : ℤ) ^ 2 + 1 : ℤ) : ℝ) = ((v j : ℕ) : ℝ) := by
    unfold v; push_cast; ring
  rw [hv]
  have h1 := cc_ge j
  have h2 := cc_lt j
  have hp := α0_pos
  have h7 := α0_seven
  have hi' : (i : ℝ) ≤ 6 := by exact_mod_cast (by omega : i ≤ 6)
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have key : ((v j : ℕ) : ℝ) / α0 * α0 = ((v j : ℕ) : ℝ) := div_mul_cancel₀ _ hp.ne'
  constructor
  · nlinarith
  · nlinarith


lemma inj_g (M : ℕ) : Set.InjOn g ↑(Finset.range M ×ˢ Finset.range 7) := by
  rintro ⟨j, i⟩ hji ⟨j', i'⟩ hji' heq
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at hji hji'
  have e1 := floor_g j i hji.2
  have e2 := floor_g j' i' hji'.2
  rw [heq] at e1
  rw [e1] at e2
  have hjj : j = j' := by
    have : ((j + 1 : ℕ) : ℤ) ^ 2 = ((j' + 1 : ℕ) : ℤ) ^ 2 := by linarith
    have h3 : (j + 1) ^ 2 = (j' + 1) ^ 2 := by exact_mod_cast this
    have := Nat.pow_left_injective (n := 2) (by norm_num) h3
    omega
  subst hjj
  have c1 := g_cast j i
  have c2 := g_cast j i'
  rw [heq] at c1
  have : (i : ℤ) = i' := by linarith
  have : i = i' := by exact_mod_cast this
  rw [this]

lemma count_ge (N M : ℕ) (hM : 8 * ((M : ℝ) ^ 2 + 1) + 7 ≤ N) :
    7 * M ≤ count α0 (Polynomial.X + 1) 2 N := by
  classical
  set S : Set ℕ := {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ m : ℕ,
    ⌊((((Polynomial.X + 1 : Polynomial ℤ)).eval (n : ℤ) : ℤ) : ℝ) * α0⌋ = (m : ℤ) ^ 2 + 1} with hS
  have hsub : (↑((Finset.range M ×ˢ Finset.range 7).image g) : Set ℕ) ⊆ S := by
    intro n hn
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_range] at hn
    obtain ⟨⟨j, i⟩, ⟨hj, hi⟩, rfl⟩ := hn
    have h1 := g_cast j i
    have h2 := cc_ge2 j
    refine ⟨?_, ?_, j + 1, ?_⟩
    · omega
    · have hvle : ((v j : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 + 1 := by
        have : v j ≤ M ^ 2 + 1 := by
          unfold v
          have : (j + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
          omega
        exact_mod_cast this
      have h3 := cc_lt j
      have h4 := div_α0_le ((v j : ℕ) : ℝ) (by positivity)
      have h5 : (cc j : ℝ) + 6 < N := by linarith
      have h6 : cc j + 6 < (N : ℤ) := by exact_mod_cast h5
      omega
    · have := floor_g j i hi
      simpa [Polynomial.eval_add] using this
  have hfin : S.Finite := (Set.finite_Icc 1 N).subset (fun n hn => ⟨hn.1, hn.2.1⟩)
  calc 7 * M = ((Finset.range M ×ˢ Finset.range 7).image g).card := by
        rw [Finset.card_image_of_injOn (inj_g M), Finset.card_product, Finset.card_range,
          Finset.card_range]; ring
    _ = (↑((Finset.range M ×ˢ Finset.range 7).image g) : Set ℕ).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ S.ncard := Set.ncard_le_ncard hsub hfin
    _ = count α0 (Polynomial.X + 1) 2 N := rfl

lemma ratio_ge (N : ℕ) (hN : 441 ≤ N) :
    2 ≤ (count α0 (Polynomial.X + 1) 2 N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) := by
  have hr : (N : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) = Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]; norm_num
  rw [hr]
  set s := Nat.sqrt N with hs
  set M := s / 3 with hMdef
  have hs1 : s * s ≤ N := Nat.sqrt_le N
  have hs2 : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
  have hs21 : 21 ≤ s := by rw [hs]; exact Nat.le_sqrt.2 (by omega)
  have hM3 : s ≤ 3 * M + 2 := by omega
  have hM3' : 3 * M ≤ s := by omega
  have hsR1 : (s : ℝ) * s ≤ N := by exact_mod_cast hs1
  have hsR2 : (N : ℝ) + 1 ≤ ((s : ℝ) + 1) * ((s : ℝ) + 1) := by exact_mod_cast hs2
  have hs21R : (21 : ℝ) ≤ s := by exact_mod_cast hs21
  have hM3R : (s : ℝ) ≤ 3 * M + 2 := by exact_mod_cast hM3
  have hM3R' : 3 * (M : ℝ) ≤ s := by exact_mod_cast hM3'
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hcond : 8 * ((M : ℝ) ^ 2 + 1) + 7 ≤ N := by nlinarith
  have hc := count_ge N M hcond
  have hcR : (7 * M : ℝ) ≤ count α0 (Polynomial.X + 1) 2 N := by exact_mod_cast hc
  have hsq : Real.sqrt N ≤ 7 * M / 2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith
  have hN' : (441 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < Real.sqrt N := Real.sqrt_pos.2 (by linarith)
  rw [le_div_iff₀ hpos]
  linarith

end OMA.MO288164

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288164.main) := by
  intro h
  have ht := h OMA.MO288164.α0 OMA.MO288164.irr_α0 (Polynomial.X + 1) 2 (by norm_num)
  have h1 := ht.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2))
  have h2 : ∀ᶠ N : ℕ in Filter.atTop, (2 : ℝ) ≤
      (OMA.S_mo_288164.count OMA.MO288164.α0 (Polynomial.X + 1) 2 N : ℝ) /
        (N : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) :=
    Filter.eventually_atTop.2 ⟨441, fun N hN => OMA.MO288164.ratio_ge N hN⟩
  obtain ⟨N, hN1, hN2⟩ := (h1.and h2).exists
  linarith
