import OMAReductions.R_Erdos143_erdos_143_parts_ii_R3

-- Proof of Erdos143.erdos_143.parts.ii.R3.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos143.erdos_143.parts.ii.R3.H1`

Proves the 1-separation finiteness and dyadic partial-sum dominance bridge for any
`WellSeparatedSet A`:
1. `A ∩ (1, 2)` has at most one element (by `|1 * x - y| ≥ 1`).
2. Every dyadic block `A ∩ [2^(k+1), 2^(k+2))` is finite because `x ↦ ⌊x⌋₊` is injective on `A`
   into `Finset.range (2^(k+2))`.
3. Grouping any `F : Finset A` by `k(x) = Nat.log 2 ⌊x⌋₊ - 1` yields the uniform dyadic
   dominance inequality `∑ x ∈ F, 1 / (x * log x) ≤ C0 + (1 / log 2) * ∑_{k < K} |B_k| / ((k+1) * 2^(k+1))`.
-/

namespace OMA.P_Erdos143_erdos_143_parts_ii_R3_H1

open Finset Real
open scoped Classical

lemma one_sep {A : Set ℝ} (hA : Erdos143.WellSeparatedSet A) {x y : ℝ}
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) : (1 : ℝ) ≤ |x - y| := by
  have h := hA.2.2.2 x hx y hy hne 1 le_rfl
  simpa using h

lemma floor_injOn {A : Set ℝ} (hA : Erdos143.WellSeparatedSet A) :
    Set.InjOn (fun x : ℝ => Nat.floor x) A := by
  intro x hx y hy hfl
  by_contra hne
  have hx0 : 0 ≤ x := (zero_lt_one.trans (hA.1 hx)).le
  have hy0 : 0 ≤ y := (zero_lt_one.trans (hA.1 hy)).le
  have hxlo : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx0
  have hxhi : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
  have hylo : (Nat.floor y : ℝ) ≤ y := Nat.floor_le hy0
  have hyhi : y < (Nat.floor y : ℝ) + 1 := Nat.lt_floor_add_one y
  dsimp only at hfl
  rw [hfl] at hxlo hxhi
  have habs : |x - y| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hge := one_sep hA hx hy hne
  linarith

lemma dyadic_finite {A : Set ℝ} (hA : Erdos143.WellSeparatedSet A) (k : ℕ) :
    (A ∩ Set.Ico ((2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ (k + 2))).Finite := by
  have hmaps : Set.MapsTo (fun x : ℝ => Nat.floor x)
      (A ∩ Set.Ico ((2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ (k + 2)))
      ((Finset.range (2 ^ (k + 2)) : Finset ℕ) : Set ℕ) := by
    intro x hx
    simp only [Finset.coe_range, Set.mem_Iio]
    have hlt : x < ((2 ^ (k + 2) : ℕ) : ℝ) := by exact_mod_cast hx.2.2
    exact Nat.floor_lt ((zero_lt_one.trans (hA.1 hx.1)).le) |>.mpr hlt
  have hinj : Set.InjOn (fun x : ℝ => Nat.floor x)
      (A ∩ Set.Ico ((2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ (k + 2))) :=
    (floor_injOn hA).mono Set.inter_subset_left
  exact ((Finset.finite_toSet (Finset.range (2 ^ (k + 2)))).subset
    (Set.image_subset_iff.mpr hmaps)).of_finite_image hinj

lemma at_most_one_lt_two {A : Set ℝ} (hA : Erdos143.WellSeparatedSet A)
    {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) (hx2 : x < 2) (hy2 : y < 2) : x = y := by
  by_contra hne
  have hx1 : (1 : ℝ) < x := hA.1 hx
  have hy1 : (1 : ℝ) < y := hA.1 hy
  have hge := one_sep hA hx hy hne
  have hlt : |x - y| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith

end OMA.P_Erdos143_erdos_143_parts_ii_R3_H1

theorem OMA.solution : OMA.R_Erdos143_erdos_143_parts_ii_R3.H1 := by
  intro A hA
  classical
  let C0 : ℝ := if h : ∃ x ∈ A, x < (2 : ℝ) then
    1 / (h.choose * Real.log h.choose) else 0
  have hC0 : 0 ≤ C0 := by
    dsimp only [C0]
    split_ifs with h
    · have h1 : (1 : ℝ) < h.choose := hA.1 h.choose_spec.1
      have hlog : 0 < Real.log h.choose := Real.log_pos h1
      positivity
    · exact le_rfl
  refine ⟨C0, hC0, fun F => ?_⟩
  let F0 : Finset A := F.filter (fun x => (x : ℝ) < 2)
  let F1 : Finset A := F.filter (fun x => 2 ≤ (x : ℝ))
  have hF_split : ∑ x ∈ F, 1 / ((x : ℝ) * Real.log (x : ℝ)) =
      (∑ x ∈ F0, 1 / ((x : ℝ) * Real.log (x : ℝ))) +
      (∑ x ∈ F1, 1 / ((x : ℝ) * Real.log (x : ℝ))) := by
    have hdisj : Disjoint F0 F1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      have h0 := (Finset.mem_filter.mp hx0).2
      have h1 := (Finset.mem_filter.mp hx1).2
      linarith
    have hunion : F0 ∪ F1 = F := by
      ext x
      simp only [F0, F1, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hx
        rcases lt_or_ge (x : ℝ) 2 with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
    rw [← Finset.sum_union hdisj, hunion]
  have hF0_le : ∑ x ∈ F0, 1 / ((x : ℝ) * Real.log (x : ℝ)) ≤ C0 := by
    by_cases hne : F0.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have hx0_lt : (x0 : ℝ) < 2 := (Finset.mem_filter.mp hx0).2
      have hex : ∃ x ∈ A, x < (2 : ℝ) := ⟨x0.1, x0.2, hx0_lt⟩
      have hF0_eq : F0 = {x0} := by
        ext y
        simp only [Finset.mem_singleton]
        constructor
        · intro hy
          have hy_lt : (y : ℝ) < 2 := (Finset.mem_filter.mp hy).2
          exact Subtype.ext (OMA.P_Erdos143_erdos_143_parts_ii_R3_H1.at_most_one_lt_two
            hA y.2 x0.2 hy_lt hx0_lt)
        · rintro rfl; exact hx0
      have hch_eq : hex.choose = x0.1 :=
        OMA.P_Erdos143_erdos_143_parts_ii_R3_H1.at_most_one_lt_two
          hA hex.choose_spec.1 x0.2 hex.choose_spec.2 hx0_lt
      rw [hF0_eq, Finset.sum_singleton]
      dsimp only [C0]
      rw [dif_pos hex, hch_eq]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact hC0
  let idx : A → ℕ := fun x => Nat.log 2 (Nat.floor (x : ℝ)) - 1
  let K : ℕ := (F1.sup idx) + 1
  refine ⟨K, ?_⟩
  rw [hF_split]
  have hF1_maps : ∀ x ∈ F1, idx x ∈ Finset.range K := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := idx) hx))
  have hF1_group : ∑ x ∈ F1, 1 / ((x : ℝ) * Real.log (x : ℝ)) =
      ∑ k ∈ Finset.range K, ∑ x ∈ F1.filter (fun y => idx y = k),
        1 / ((x : ℝ) * Real.log (x : ℝ)) :=
    (Finset.sum_fiberwise_of_maps_to hF1_maps _).symm
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hfiber_le : ∀ k ∈ Finset.range K,
      ∑ x ∈ F1.filter (fun y => idx y = k), 1 / ((x : ℝ) * Real.log (x : ℝ)) ≤
      (1 / Real.log 2) *
        (((A ∩ Set.Ico ((2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ (k + 2))).ncard : ℝ) /
          (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1))) := by
    intro k _
    let Gk : Finset A := F1.filter (fun y => idx y = k)
    have hmem_block : ∀ x ∈ Gk, (x : ℝ) ∈ A ∩ Set.Ico ((2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ (k + 2)) := by
      intro x hx
      have hxF1 : x ∈ F1 := (Finset.mem_filter.mp hx).1
      have hidx : idx x = k := (Finset.mem_filter.mp hx).2
      have hx2 : (2 : ℝ) ≤ (x : ℝ) := (Finset.mem_filter.mp hxF1).2
      have hfl2 : 2 ≤ Nat.floor (x : ℝ) := Nat.le_floor hx2
      have hlog_ge1 : 1 ≤ Nat.log 2 (Nat.floor (x : ℝ)) :=
        Nat.le_log_of_pow_le (by decide) (by simpa using hfl2)
      have hlog_eq : Nat.log 2 (Nat.floor (x : ℝ)) = k + 1 := by
        dsimp only [idx] at hidx
        omega
      have hlo_nat : 2 ^ (k + 1) ≤ Nat.floor (x : ℝ) := by
        rw [← hlog_eq]
        exact Nat.pow_log_le_self 2 (by omega)
      have hhi_nat : Nat.floor (x : ℝ) < 2 ^ (k + 2) := by
        have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.floor (x : ℝ))
        rwa [hlog_eq] at h
      have hlo : (2 : ℝ) ^ (k + 1) ≤ (x : ℝ) := by
        calc (2 : ℝ) ^ (k + 1) = ((2 ^ (k + 1) : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (Nat.floor (x : ℝ) : ℝ) := by exact_mod_cast hlo_nat
          _ ≤ (x : ℝ) := Nat.floor_le (by linarith)
      have hhi : (x : ℝ) < (2 : ℝ) ^ (k + 2) := by
        have h1 : (x : ℝ) < (Nat.floor (x : ℝ) : ℝ) + 1 := Nat.lt_floor_add_one (x : ℝ)
        have h2 : (Nat.floor (x : ℝ) : ℝ) + 1 ≤ ((2 ^ (k + 2) : ℕ) : ℝ) := by exact_mod_cast hhi_nat
        have h3 : ((2 ^ (k + 2) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 2) := by push_cast; rfl
        linarith
      exact ⟨x.2, hlo, hhi⟩
    have hterm_le : ∀ x ∈ Gk,
        1 / ((x : ℝ) * Real.log (x : ℝ)) ≤
          1 / (Real.log 2 * (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1))) := by
      intro x hx
      have hblk := hmem_block x hx
      have hlo : (2 : ℝ) ^ (k + 1) ≤ (x : ℝ) := hblk.2.1
      have hlog_ge : ((k + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hlo
      have hprod_ge : Real.log 2 * (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1)) ≤
          (x : ℝ) * Real.log (x : ℝ) := by
        calc Real.log 2 * (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1))
            = (2 : ℝ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) * Real.log 2) := by ring
          _ ≤ (x : ℝ) * Real.log (x : ℝ) :=
              mul_le_mul hlo hlog_ge (by positivity) (by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (k + 1)])
      exact one_div_le_one_div_of_le (by positivity) hprod_ge
    have hcard_le : Gk.card ≤ (A ∩ Set.Ico ((2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ (k + 2))).ncard := by
      have himg_sub : ((Gk.image Subtype.val : Finset ℝ) : Set ℝ) ⊆
          A ∩ Set.Ico ((2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ (k + 2)) := by
        intro y hy
        simp only [Finset.coe_image, Set.mem_image] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact hmem_block x hx
      calc Gk.card = (Gk.image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ = (((Gk.image Subtype.val : Finset ℝ) : Set ℝ)).ncard := (Set.ncard_coe_finset _).symm
        _ ≤ (A ∩ Set.Ico ((2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ (k + 2))).ncard :=
              Set.ncard_le_ncard himg_sub
                (OMA.P_Erdos143_erdos_143_parts_ii_R3_H1.dyadic_finite hA k)
    calc ∑ x ∈ Gk, 1 / ((x : ℝ) * Real.log (x : ℝ))
        ≤ ∑ _x ∈ Gk, (1 / (Real.log 2 * (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1)))) :=
          Finset.sum_le_sum hterm_le
      _ = (Gk.card : ℝ) * (1 / (Real.log 2 * (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1)))) := by
          simp
      _ ≤ ((A ∩ Set.Ico ((2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ (k + 2))).ncard : ℝ) *
            (1 / (Real.log 2 * (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1)))) := by
          gcongr
      _ = (1 / Real.log 2) *
            (((A ∩ Set.Ico ((2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ (k + 2))).ncard : ℝ) /
              (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1))) := by ring
  have hF1_le : ∑ x ∈ F1, 1 / ((x : ℝ) * Real.log (x : ℝ)) ≤
      (1 / Real.log 2) * ∑ k ∈ Finset.range K,
        ((A ∩ Set.Ico ((2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ (k + 2))).ncard : ℝ) /
          (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1)) := by
    rw [hF1_group, Finset.mul_sum]
    exact Finset.sum_le_sum hfiber_le
  exact add_le_add hF0_le hF1_le
