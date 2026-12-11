import OMAStatements.S_mo_455518

/-!
Credit: @bigdegenenergy

Write `B = [1, ⌊n/2⌋]` and `T = (⌊n/2⌋, n]`. On a family with fixed
intersection with `B`, restriction to `T` reflects inclusion, so Boolean
Sperner gives the central binomial bound `C` for `|T|` (H1). This covers all
fixed-trace families, not just those whose trace is all of `B`.

Every proper divisor of an element of `T` lies in `B`. Thus adjoining `B`
to the middle layer of the Boolean lattice on `T` gives `C` ideals of the
same rank. This rank handles every family of size at most `C`, even when
its traces differ. The remaining claim (H2) concerns only mixed-trace
antichains larger than `C`.
-/

namespace OMA.R_mo_455518_R1

open OMA.S_mo_455518 (IsIdeal ideals)

/-- Fixed lower-half trace: the antichain is bounded by the Boolean middle layer. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Finset (Finset ℕ)), A ⊆ ideals n →
    IsAntichain (· ⊆ ·) (A : Set (Finset ℕ)) →
    (∀ D ∈ A, ∀ E ∈ A, D ∩ Finset.Icc 1 (n / 2) = E ∩ Finset.Icc 1 (n / 2)) →
    A.card ≤ (n - n / 2).choose ((n - n / 2) / 2)

/-- Open remainder: antichains crossing lower-half traces and exceeding the Boolean bound. -/
def H2 : Prop :=
  ∀ (n : ℕ) (A : Finset (Finset ℕ)), A ⊆ ideals n →
    IsAntichain (· ⊆ ·) (A : Set (Finset ℕ)) →
    (∃ D ∈ A, ∃ E ∈ A, D ∩ Finset.Icc 1 (n / 2) ≠ E ∩ Finset.Icc 1 (n / 2)) →
    (n - n / 2).choose ((n - n / 2) / 2) < A.card →
    ∃ k : ℕ, A.card ≤ ((ideals n).filter (fun D => D.card = k)).card

lemma single_trace_bound : H1 := by
  classical
  intro n A hA hac htrace
  let T := Finset.Ioc (n / 2) n
  let f (D : Finset ℕ) : Finset ↥T := D.subtype (· ∈ T)
  have hreflect {D E : Finset ℕ} (hD : D ∈ A) (hE : E ∈ A)
      (h : f D ⊆ f E) : D ⊆ E := by
    have hi : D ∈ ideals n := hA hD
    unfold ideals at hi
    have hDn := Finset.mem_powerset.mp (Finset.mem_filter.mp hi).1
    intro x hx
    obtain ⟨hx₁, hxn⟩ := Finset.mem_Icc.mp (hDn hx)
    by_cases hlow : x ≤ n / 2
    · have hB : x ∈ Finset.Icc 1 (n / 2) := Finset.mem_Icc.mpr ⟨hx₁, hlow⟩
      have hxD : x ∈ D ∩ Finset.Icc 1 (n / 2) := Finset.mem_inter.mpr ⟨hx, hB⟩
      rw [htrace D hD E hE] at hxD
      exact (Finset.mem_inter.mp hxD).1
    · have hxT : x ∈ T := Finset.mem_Ioc.mpr ⟨lt_of_not_ge hlow, hxn⟩
      let a : ↥T := ⟨x, hxT⟩
      have ha : a ∈ f D := Finset.mem_subtype.mpr hx
      exact Finset.mem_subtype.mp (h ha)
  have hinj : (A : Set (Finset ℕ)).InjOn f := by
    intro D hD E hE heq
    exact Finset.Subset.antisymm
      (hreflect hD hE (by rw [heq])) (hreflect hE hD (by rw [heq]))
  have hanti : IsAntichain (· ⊆ ·) (A.image f : Set (Finset ↥T)) := by
    intro X hX Y hY hne hsub
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hX)
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hY)
    exact hac hD hE (fun heq => hne (congrArg f heq)) (hreflect hD hE hsub)
  calc
    A.card = (A.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Fintype.card ↥T).choose (Fintype.card ↥T / 2) := hanti.sperner
    _ = (n - n / 2).choose ((n - n / 2) / 2) := by
      rw [Fintype.card_coe, Nat.card_Ioc]

/-- The full lower half extends every subset of the upper half to an ideal. -/
private lemma union_lower_half_ideal {n : ℕ} {U : Finset ℕ}
    (hU : U ⊆ Finset.Ioc (n / 2) n) : U ∪ Finset.Icc 1 (n / 2) ∈ ideals n := by
  classical
  have hsub : U ∪ Finset.Icc 1 (n / 2) ⊆ Finset.Icc 1 n := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨h₁, h₂⟩ := Finset.mem_Ioc.mp (hU hx)
      exact Finset.mem_Icc.mpr ⟨by omega, h₂⟩
    · obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hx
      exact Finset.mem_Icc.mpr ⟨h₁, by omega⟩
  have hi : IsIdeal n (U ∪ Finset.Icc 1 (n / 2)) := by
    refine ⟨hsub, ?_⟩
    intro x hx d hd
    by_cases he : d = x
    · simpa only [he] using hx
    obtain ⟨hx₁, hxn⟩ := Finset.mem_Icc.mp (hsub hx)
    obtain ⟨c, hc⟩ := hd
    have hc₂ : 2 ≤ c := by
      by_contra! h
      have hcases : c = 0 ∨ c = 1 := by omega
      rcases hcases with rfl | rfl
      · simp at hc
        omega
      · simp at hc
        exact he hc.symm
    have hd₁ : 1 ≤ d := by
      by_contra! h
      have hz : d = 0 := by omega
      simp [hz] at hc
      omega
    have hmul := Nat.mul_le_mul_left d hc₂
    exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hd₁, by omega⟩)
  unfold ideals
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hi⟩

private lemma boolean_middle_rank (n : ℕ) :
    (n - n / 2).choose ((n - n / 2) / 2) ≤
      ((ideals n).filter (fun D => D.card = n / 2 + (n - n / 2) / 2)).card := by
  let B := Finset.Icc 1 (n / 2)
  let T := Finset.Ioc (n / 2) n
  let r := (n - n / 2) / 2
  have hdis {U : Finset ℕ} (hU : U ⊆ T) : Disjoint U B := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxU hxB
    exact (not_lt_of_ge (Finset.mem_Icc.mp hxB).2) (Finset.mem_Ioc.mp (hU hxU)).1
  have hB : B.card = n / 2 := by simp [B, Nat.card_Icc]
  calc
    (n - n / 2).choose r = (T.powersetCard r).card := by
      rw [Finset.card_powersetCard, Nat.card_Ioc]
    _ ≤ _ := by
      apply Finset.card_le_card_of_injOn (fun U : Finset ℕ => U ∪ B)
      · intro U hU
        obtain ⟨hUT, hUr⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hU)
        apply Finset.mem_coe.mpr
        exact Finset.mem_filter.mpr ⟨union_lower_half_ideal hUT, by
          rw [Finset.card_union_of_disjoint (hdis hUT), hUr, hB, Nat.add_comm]⟩
      · intro U hU V hV he
        exact Finset.disjoint_injOn_union_left B
          (hdis (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hU)).1).symm
          (hdis (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hV)).1).symm he

theorem main : H1 → H2 → type_of% @OMA.S_mo_455518.main := by
  intro h1 h2 n A hA hac
  have hcovered (h : A.card ≤ (n - n / 2).choose ((n - n / 2) / 2)) :
      ∃ k : ℕ, A.card ≤ ((ideals n).filter (fun D => D.card = k)).card :=
    ⟨n / 2 + (n - n / 2) / 2, h.trans (boolean_middle_rank n)⟩
  by_cases hmix : ∃ D ∈ A, ∃ E ∈ A,
      D ∩ Finset.Icc 1 (n / 2) ≠ E ∩ Finset.Icc 1 (n / 2)
  · by_cases hbig : (n - n / 2).choose ((n - n / 2) / 2) < A.card
    · exact h2 n A hA hac hmix hbig
    · exact hcovered (Nat.le_of_not_lt hbig)
  · apply hcovered (h1 n A hA hac ?_)
    intro D hD E hE
    by_contra hne
    exact hmix ⟨D, hD, E, hE, hne⟩

end OMA.R_mo_455518_R1
