import OMAStatements.S_mo_138866
import Mathlib

namespace OMA.P_mo_138866

open OMA.S_mo_138866

theorem solution : type_of% @OMA.S_mo_138866.main := by
  intro S d hd hmin
  -- Strong induction on S.card!
  suffices h : ∀ n : ℕ, ∀ T : Finset ℂ, T.card = n →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → d ≤ dist x y) →
      ∃ c : ℂ → Fin 4, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c x = c y → d < dist x y by
    exact h S.card S rfl hmin
  intro n
  induction n with
  | zero =>
    intro T hcard _
    have hT : T = ∅ := Finset.card_eq_zero.mp hcard
    subst hT
    exact ⟨fun _ => 0, by simp⟩
  | succ n ih =>
    intro T hcard hTmin
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    -- Pick lexicographically smallest point x in T!
    let toLex : ℂ → ℝ ×ₗ ℝ := fun z => toLex (z.re, z.im)
    obtain ⟨x, hxT, hx_min⟩ := T.exists_min_image toLex hne
    have hx_le : ∀ y ∈ T, x.re < y.re ∨ (x.re = y.re ∧ x.im ≤ y.im) := by
      intro y hy
      have h := hx_min y hy
      rcases lt_or_eq_of_le h with hlt | heq
      · rw [Prod.Lex.lt_iff] at hlt
        rcases hlt with hre | ⟨hre, him⟩
        · exact Or.inl hre
        · exact Or.inr ⟨hre, le_of_lt him⟩
      · have h1 : x.re = y.re := congrArg (fun p : ℝ ×ₗ ℝ => (ofLex p).1) heq
        have h2 : x.im = y.im := congrArg (fun p : ℝ ×ₗ ℝ => (ofLex p).2) heq
        exact Or.inr ⟨h1, le_of_eq h2⟩
    -- Neighbors of x at exact distance d
    let N : Finset ℂ := T.filter fun y => y ≠ x ∧ dist x y = d
    -- Every neighbor y ∈ N has (y - x).arg ∈ (-π/2, π/2]
    have harg_bounds : ∀ y ∈ N, -(Real.pi / 2) < (y - x).arg ∧ (y - x).arg ≤ Real.pi / 2 := by
      intro y hy
      simp only [N, Finset.mem_filter] at hy
      rcases hy with ⟨hyT, hyx, hdist⟩
      have hv_ne : y - x ≠ 0 := sub_ne_zero.mpr hyx
      have hv_norm : ‖y - x‖ = d := by rw [← dist_eq_norm, dist_comm]; exact hdist
      rcases hx_le y hyT with hre | ⟨hre, him⟩
      · have hre_pos : 0 < (y - x).re := by simp; linarith
        have hcos : 0 < Real.cos (y - x).arg := by
          rw [Complex.cos_arg hv_ne, hv_norm]
          exact div_pos hre_pos hd
        have habs : |(y - x).arg| < Real.pi / 2 := by
          by_contra hge
          push Not at hge
          have hcos_le : Real.cos (y - x).arg ≤ 0 := by
            rw [← Real.cos_abs]
            exact Real.cos_nonpos_of_pi_div_two_le_of_le hge
              (by linarith [abs_le.mpr ⟨(Complex.neg_pi_lt_arg (y - x)).le, Complex.arg_le_pi (y - x)⟩])
          linarith
        rw [abs_lt] at habs
        exact ⟨habs.1, habs.2.le⟩
      · have hre_zero : (y - x).re = 0 := by simp [hre]
        have him_pos : 0 < (y - x).im := by
          have him_ne : y.im ≠ x.im := fun h => hyx (Complex.ext hre.symm h)
          have : x.im < y.im := lt_of_le_of_ne him him_ne.symm
          simp; linarith
        have harg : (y - x).arg = Real.pi / 2 :=
          Complex.arg_eq_pi_div_two_iff.mpr ⟨hre_zero, him_pos⟩
        rw [harg]
        exact ⟨by linarith [Real.pi_pos], le_rfl⟩
    -- Distinct neighbors have argument difference ≥ π / 3!
    have harg_sep : ∀ y₁ ∈ N, ∀ y₂ ∈ N, y₁ ≠ y₂ → Real.pi / 3 ≤ |(y₁ - x).arg - (y₂ - x).arg| := by
      intro y₁ hy₁ y₂ hy₂ hne12
      have h1 := (Finset.mem_filter.mp hy₁)
      have h2 := (Finset.mem_filter.mp hy₂)
      have hv1_ne : y₁ - x ≠ 0 := sub_ne_zero.mpr h1.2.1
      have hv2_ne : y₂ - x ≠ 0 := sub_ne_zero.mpr h2.2.1
      have hn1 : ‖y₁ - x‖ = d := by rw [← dist_eq_norm, dist_comm]; exact h1.2.2
      have hn2 : ‖y₂ - x‖ = d := by rw [← dist_eq_norm, dist_comm]; exact h2.2.2
      have hdist12 : d ≤ ‖(y₁ - x) - (y₂ - x)‖ := by
        have : (y₁ - x) - (y₂ - x) = y₁ - y₂ := by ring
        rw [this, ← dist_eq_norm]
        exact hTmin y₁ h1.1 y₂ h2.1 hne12
      set θ₁ := (y₁ - x).arg
      set θ₂ := (y₂ - x).arg
      have hre1 : (y₁ - x).re = d * Real.cos θ₁ := by
        rw [Complex.cos_arg hv1_ne, hn1, mul_div_cancel₀ _ hd.ne']
      have him1 : (y₁ - x).im = d * Real.sin θ₁ := by
        rw [Complex.sin_arg, hn1, mul_div_cancel₀ _ hd.ne']
      have hre2 : (y₂ - x).re = d * Real.cos θ₂ := by
        rw [Complex.cos_arg hv2_ne, hn2, mul_div_cancel₀ _ hd.ne']
      have him2 : (y₂ - x).im = d * Real.sin θ₂ := by
        rw [Complex.sin_arg, hn2, mul_div_cancel₀ _ hd.ne']
      have hsq : d ^ 2 ≤ d ^ 2 * (2 - 2 * Real.cos (θ₁ - θ₂)) := by
        have hnsq : ‖(y₁ - x) - (y₂ - x)‖ ^ 2 =
            ((y₁ - x).re - (y₂ - x).re) ^ 2 + ((y₁ - x).im - (y₂ - x).im) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp [sq]
        have hd2 : d ^ 2 ≤ ‖(y₁ - x) - (y₂ - x)‖ ^ 2 := by nlinarith
        rw [hnsq, hre1, hre2, him1, him2] at hd2
        have htrig : (d * Real.cos θ₁ - d * Real.cos θ₂) ^ 2 +
            (d * Real.sin θ₁ - d * Real.sin θ₂) ^ 2 = d ^ 2 * (2 - 2 * Real.cos (θ₁ - θ₂)) := by
          rw [Real.cos_sub]
          nlinarith [Real.sin_sq_add_cos_sq θ₁, Real.sin_sq_add_cos_sq θ₂]
        linarith
      have hcos_le : Real.cos (θ₁ - θ₂) ≤ 1 / 2 := by
        have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd
        nlinarith
      have hb1 := harg_bounds y₁ hy₁
      have hb2 := harg_bounds y₂ hy₂
      have habs_le : |θ₁ - θ₂| ≤ Real.pi := by
        rw [abs_le]
        constructor <;> linarith
      by_contra hlt
      push Not at hlt
      have hcos_gt : Real.cos (Real.pi / 3) < Real.cos |θ₁ - θ₂| :=
        Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨abs_nonneg _, habs_le⟩)
          (Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩) hlt
      rw [Real.cos_pi_div_three, Real.cos_abs] at hcos_gt
      linarith
    -- Therefore N.card ≤ 3!
    have hN_card : N.card ≤ 3 := by
      by_contra hge
      push Not at hge
      have hcard_ge4 : 4 ≤ N.card := by omega
      let f : ℂ → ℝ := fun y => (y - x).arg
      have hf_inj : Set.InjOn f N := by
        intro y₁ hy₁ y₂ hy₂ heq
        by_contra hne12
        have hsep := harg_sep y₁ hy₁ y₂ hy₂ hne12
        have h0 : f y₁ - f y₂ = 0 := sub_eq_zero.mpr heq
        rw [show (y₁ - x).arg - (y₂ - x).arg = 0 from h0, abs_zero] at hsep
        linarith [Real.pi_pos]
      let A : Finset ℝ := N.image f
      have hA_card : 4 ≤ A.card := by
        rw [Finset.card_image_of_injOn hf_inj]
        exact hcard_ge4
      let L : List ℝ := A.sort (· ≤ ·)
      have hL_len : 4 ≤ L.length := by
        rw [Finset.length_sort]
        exact hA_card
      have hL_sorted : L.Pairwise (· < ·) := A.pairwise_sort (· ≤ ·) |> fun hpw => by
        have hnd := A.sort_nodup (· ≤ ·)
        exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
          have hle := List.pairwise_iff_getElem.mp hpw i j hi hj hij
          have hne : L[i] ≠ L[j] := fun heq =>
            Nat.ne_of_lt hij (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
              (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
          exact lt_of_le_of_ne hle hne
      have hL_mem : ∀ k (hk : k < L.length), L[k] ∈ A := fun k hk =>
        (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk)
      have hL_gap : ∀ k (hk : k + 1 < L.length), Real.pi / 3 ≤ L[k + 1] - L[k] := by
        intro k hk
        obtain ⟨y₁, hy₁, hfy₁⟩ := Finset.mem_image.mp (hL_mem k (by omega))
        obtain ⟨y₂, hy₂, hfy₂⟩ := Finset.mem_image.mp (hL_mem (k + 1) hk)
        have hlt : L[k] < L[k + 1] := List.pairwise_iff_getElem.mp hL_sorted k (k + 1) (by omega) hk (by omega)
        have hne12 : y₁ ≠ y₂ := fun heq => by subst heq; linarith
        have hsep := harg_sep y₁ hy₁ y₂ hy₂ hne12
        rw [show (y₁ - x).arg = L[k] from hfy₁, show (y₂ - x).arg = L[k + 1] from hfy₂] at hsep
        rw [abs_of_neg (by linarith)] at hsep
        linarith
      have hg0 := hL_gap 0 (by omega)
      have hg1 := hL_gap 1 (by omega)
      have hg2 := hL_gap 2 (by omega)
      obtain ⟨y0, hy0, hfy0⟩ := Finset.mem_image.mp (hL_mem 0 (by omega))
      obtain ⟨y3, hy3, hfy3⟩ := Finset.mem_image.mp (hL_mem 3 (by omega))
      have hb0 := harg_bounds y0 hy0
      have hb3 := harg_bounds y3 hy3
      rw [show (y0 - x).arg = L[0] from hfy0] at hb0
      rw [show (y3 - x).arg = L[3] from hfy3] at hb3
      linarith
    -- Color T.erase x by IH and pick a free color in Fin 4!
    have herase_card : (T.erase x).card = n := by
      rw [Finset.card_erase_of_mem hxT, hcard]
      omega
    obtain ⟨c, hc⟩ := ih (T.erase x) herase_card fun u hu v hv huv =>
      hTmin u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) huv
    have hused_lt : (N.image c).card < (Finset.univ : Finset (Fin 4)).card := by
      calc (N.image c).card ≤ N.card := Finset.card_image_le
        _ ≤ 3 := hN_card
        _ < 4 := by norm_num
        _ = (Finset.univ : Finset (Fin 4)).card := by simp
    obtain ⟨k, _, hk_unused⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
    refine ⟨Function.update c x k, ?_⟩
    intro u hu v hv huv hcol
    by_cases hux : u = x
    · subst hux
      have hvx : v ≠ u := huv.symm
      rw [Function.update_self, Function.update_of_ne hvx] at hcol
      have hge := hTmin u hu v hv huv
      refine lt_of_le_of_ne hge fun heq => ?_
      have hvN : v ∈ N := Finset.mem_filter.mpr ⟨hv, hvx, heq.symm⟩
      exact hk_unused (Finset.mem_image.mpr ⟨v, hvN, hcol.symm⟩)
    · by_cases hvx : v = x
      · subst hvx
        rw [Function.update_of_ne hux, Function.update_self] at hcol
        have hge := hTmin u hu v hv huv
        refine lt_of_le_of_ne hge fun heq => ?_
        have huN : u ∈ N := Finset.mem_filter.mpr ⟨hu, hux, by rw [dist_comm]; exact heq.symm⟩
        exact hk_unused (Finset.mem_image.mpr ⟨u, huN, hcol⟩)
      · rw [Function.update_of_ne hux, Function.update_of_ne hvx] at hcol
        exact hc u (Finset.mem_erase.mpr ⟨hux, hu⟩) v (Finset.mem_erase.mpr ⟨hvx, hv⟩) huv hcol

end OMA.P_mo_138866

theorem OMA.solution : type_of% @OMA.S_mo_138866.main :=
  OMA.P_mo_138866.solution
