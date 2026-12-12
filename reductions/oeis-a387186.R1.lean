import OMAStatements.S_oeis_a387186

-- Reduction oeis-a387186.R1 of A387186: Numbers k such that m!*k is a perfect square for some m < k-1.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a387186_R1

open OMA.S_oeis_a387186
open Filter

private theorem square_mul_cancel {a w : ℕ} (hw : w ≠ 0)
    (h : IsSquare (a * w ^ 2)) : IsSquare a := by
  obtain ⟨z, hz⟩ := h
  have hpower : a * w ^ 2 = z ^ 2 := hz.trans (pow_two z).symm
  have hd : w ^ 2 ∣ z ^ 2 := by
    rw [← hpower]
    exact dvd_mul_left _ _
  obtain ⟨t, ht⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd
  rw [ht, mul_pow, mul_comm (w ^ 2)] at hpower
  exact ⟨t, (mul_right_cancel₀ (pow_ne_zero _ hw) hpower).trans (pow_two t)⟩

private theorem adjacent_included {k : ℕ} : AdjacentTop k → AnyThree k := by
  rintro ⟨a, ha, hak, hsq⟩
  refine ⟨a, k - 1, ha, hak, by omega, ?_⟩
  have hk : k - 1 + 1 = k := by omega
  have hfact : k.factorial = k * (k - 1).factorial := by
    simpa only [hk] using Nat.factorial_succ (k - 1)
  rw [hfact, show a.factorial * (k - 1).factorial * (k * (k - 1).factorial) =
    (a.factorial * k) * ((k - 1).factorial * (k - 1).factorial) by ring]
  exact hsq.mul (IsSquare.mul_self _)

private theorem count_mono {P Q : ℕ → Prop} (h : ∀ k, P k → Q k) (N : ℕ) :
    count P N ≤ count Q N := by
  classical
  unfold count
  apply Finset.card_le_card
  intro k hk
  rcases Finset.mem_filter.mp hk with ⟨hk, hp⟩
  exact Finset.mem_filter.mpr ⟨hk, h k hp⟩

private theorem count_cover {P A B C : ℕ → Prop} (h : ∀ k, P k → A k ∨ B k ∨ C k)
    (N : ℕ) : count P N ≤ count A N + count B N + count C N := by
  classical
  unfold count
  let s := Finset.Icc 1 N
  have hsub : s.filter P ⊆ (s.filter A ∪ s.filter B) ∪ s.filter C := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hk, hp⟩
    rcases h k hp with ha | hb | hc
    · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hk, ha⟩))))
    · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hk, hb⟩))))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hk, hc⟩))
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))

private theorem square_count_le (N : ℕ) : N.sqrt - 1 ≤ count AdjacentTop N := by
  classical
  have hcard : (Finset.Icc 2 N.sqrt).card ≤ count AdjacentTop N := by
    unfold count
    apply Finset.card_le_card_of_injOn (fun r : ℕ => r ^ 2)
    · intro r hr
      have ⟨hrlo, hrhi⟩ := Finset.mem_Icc.mp hr
      have hrN : r ^ 2 ≤ N := Nat.le_sqrt'.mp hrhi
      have hr4 : 4 ≤ r ^ 2 := by nlinarith
      change r ^ 2 ∈ (Finset.Icc 1 N).filter AdjacentTop
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hrN⟩,
        ⟨1, by decide, by omega, ⟨r, by simp [pow_two]⟩⟩⟩
    · intro r _ s _ hrs
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) hrs
  rw [Nat.card_Icc] at hcard
  omega

/-- Exceptional endpoints with an upper gap of two have density zero on the square-root scale. -/
def H1 : Prop :=
  Tendsto (fun N : ℕ =>
    (count (fun k => ¬ AdjacentTop k ∧
      ∃ a : ℕ, 1 ≤ a ∧ a + 2 < k ∧ IsSquare (a.factorial * k.descFactorial 2)) N : ℝ) /
      ((N.sqrt - 1 : ℕ) : ℝ)) atTop (nhds 0)

/-- The count of exceptional endpoints with an upper gap at least three is also sub-square-root. -/
def H2 : Prop :=
  Tendsto (fun N : ℕ =>
    (count (fun k => ¬ AdjacentTop k ∧
      ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b + 3 ≤ k ∧
        IsSquare (a.factorial * k.descFactorial (k - b))) N : ℝ) /
      ((N.sqrt - 1 : ℕ) : ℝ)) atTop (nhds 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387186.main := by
  intro hshort hlong
  let Short : ℕ → Prop := fun k => ¬ AdjacentTop k ∧
    ∃ a : ℕ, 1 ≤ a ∧ a + 2 < k ∧ IsSquare (a.factorial * k.descFactorial 2)
  let Long : ℕ → Prop := fun k => ¬ AdjacentTop k ∧
    ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b + 3 ≤ k ∧ IsSquare (a.factorial * k.descFactorial (k - b))
  have hcover : ∀ k, AnyThree k → AdjacentTop k ∨ Short k ∨ Long k := by
    intro k hany
    by_cases hadj : AdjacentTop k
    · exact .inl hadj
    · obtain ⟨a, b, ha, hab, hbk, hsq⟩ := hany
      have hpart : b.factorial * k.descFactorial (k - b) = k.factorial := by
        have h := Nat.factorial_mul_descFactorial (Nat.sub_le k b)
        rwa [show k - (k - b) = b by omega] at h
      rw [← hpart, show a.factorial * b.factorial * (b.factorial * k.descFactorial (k - b)) =
        (a.factorial * k.descFactorial (k - b)) * b.factorial ^ 2 by ring] at hsq
      have hblock := square_mul_cancel (Nat.factorial_ne_zero b) hsq
      have hgap : b + 2 ≤ k := by
        by_contra h
        have hb : b + 1 = k := by omega
        have hstep : k.descFactorial (k - b) = k := by
          rw [show k - b = 1 by omega, Nat.descFactorial_one]
        exact hadj ⟨a, ha, by omega, hstep ▸ hblock⟩
      by_cases heq : b + 2 = k
      · rw [show k - b = 2 by omega] at hblock
        exact .inr (.inl ⟨hadj, a, ha, by omega, hblock⟩)
      · exact .inr (.inr ⟨hadj, a, b, ha, hab, by omega, hblock⟩)
  change Tendsto (fun N : ℕ => (count Short N : ℝ) / ((N.sqrt - 1 : ℕ) : ℝ)) atTop (nhds 0) at hshort
  change Tendsto (fun N : ℕ => (count Long N : ℝ) / ((N.sqrt - 1 : ℕ) : ℝ)) atTop (nhds 0) at hlong
  have hupper : Tendsto (fun N : ℕ => 1 + (count Short N : ℝ) / ((N.sqrt - 1 : ℕ) : ℝ) +
      (count Long N : ℝ) / ((N.sqrt - 1 : ℕ) : ℝ)) atTop (nhds 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hshort |>.add hlong
  have hden : ∀ᶠ N : ℕ in atTop, 0 < N.sqrt - 1 := by
    filter_upwards [eventually_ge_atTop (4 : ℕ)] with N hN
    have hs : 2 ≤ N.sqrt := Nat.le_sqrt.mpr hN
    omega
  change Tendsto (fun N : ℕ => (count AnyThree N : ℝ) / (count AdjacentTop N : ℝ)) atTop (nhds 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hden] with N hN
    have hpos : 0 < (count AdjacentTop N : ℝ) := by
      exact_mod_cast hN.trans_le (square_count_le N)
    exact (le_div_iff₀ hpos).mpr (by
      rw [one_mul]
      exact_mod_cast count_mono (fun _ => adjacent_included) N)
  · filter_upwards [hden] with N hN
    have hpos : 0 < ((N.sqrt - 1 : ℕ) : ℝ) := by exact_mod_cast hN
    have hle : ((N.sqrt - 1 : ℕ) : ℝ) ≤ count AdjacentTop N := by
      exact_mod_cast square_count_le N
    have hadj := hpos.trans_le hle
    have hc : (count AnyThree N : ℝ) ≤ (count AdjacentTop N : ℝ) + count Short N + count Long N := by
      exact_mod_cast count_cover hcover N
    calc
      _ ≤ ((count AdjacentTop N : ℝ) + count Short N + count Long N) / count AdjacentTop N :=
        div_le_div_of_nonneg_right hc hadj.le
      _ = 1 + (count Short N : ℝ) / count AdjacentTop N + (count Long N : ℝ) / count AdjacentTop N := by
        rw [add_div, add_div, div_self hadj.ne']
      _ ≤ _ := by
        have hs : (count Short N : ℝ) / count AdjacentTop N ≤
            (count Short N : ℝ) / ((N.sqrt - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hle
        have hl : (count Long N : ℝ) / count AdjacentTop N ≤
            (count Long N : ℝ) / ((N.sqrt - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hle
        exact add_le_add (add_le_add_right hs 1) hl

end OMA.R_oeis_a387186_R1
