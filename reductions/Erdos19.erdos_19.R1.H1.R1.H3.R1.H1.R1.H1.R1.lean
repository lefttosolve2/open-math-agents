import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R1.H1.R1` — `(|b| - 1)`-Core Extraction, `11/17` No-`s=2` Closure & `2/3` No-External-Triple Closure

Unconditionally proves and closes inside `main` (for ALL `n ≥ 14` in the upper band `3n ≤ 5|b| + 5`):
1. **`(|b| - 1)`-Coloring Closure & `(|b| - 1)`-Core Extraction**:
   Using `E19AsympBlock.color_of_small_outside` with `I₀ = ∅`, closes every space where `L_U(b)`
   admits a proper `(|b| - 1)`-coloring, and otherwise extracts for every `b ∈ L` a nonempty
   `(|b| - 1)`-core `C ⊆ L_U(b)` (`|b| ≤ |C|` and every `a ∈ C` intersects at least `|b| - 1`
   other blocks of `C`).
2. **`11/17` All-`n` Closure without `s = 2` Outside Blocks (`(11 * (n - |b| - 3)) / 6 + 2 ≤ |b|`)**:
   Proves the sharp minimum-`|a ∩ U|` degree bound `s * ((u - s) / (s - 1)) + (u - s) / s ≤ (11 * (u - 3)) / 6`
   for all `3 ≤ s ≤ u`, forcing every `(|b| - 1)`-core `C ⊆ L_U(b)` in the `11/17` band to contain
   a block `a ∈ C` with `(a ∩ U).card = 2`.
3. **`2/3` All-`n` Closure without External Triples (`2 * (n - |b|) - 2 ≤ |b|`, i.e. `3|b| + 2 ≥ 2n`)**:
   Proves `s * ((u - s) / (s - 1)) + (u - s) / s ≤ 2 * u - 4` for all `3 ≤ s ≤ u`, while any `s = 2`
   block disjoint from `b` has degree at most `2 * (u - 2) = 2 * u - 4`. Hence in the `2/3` band,
   every `(|b| - 1)`-core `C ⊆ L_U(b)` must contain an external triple `a ∈ C` with
   `(a ∩ U).card = 2 ∧ (a ∩ b).Nonempty` (closing all external-triple-free spaces from `5/7` down to `2/3`).

Splits the remaining `3n ≤ 5|b| + 5` band cleanly at `2/3`:
- `H1`: Upper `2/3` band `∃ b ∈ L, 2 * (n - b.card) - 2 ≤ b.card` with explicit `(|b| - 1)`-core `C ⊆ L_U(b)`
  containing an external triple `(a ∩ U).card = 2 ∧ (a ∩ b).Nonempty`;
- `H2`: Lower `[3/5, 2/3)` band `∀ b ∈ L, b.card + 2 < 2 * (n - b.card)` with `(|b| - 1)`-core `C ⊆ L_U(b)`
  for the witness block `b` (and an `s = 2` core block whenever `(11 * (n - b.card - 3)) / 6 + 2 ≤ b.card`).
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H1_R1

open Finset
open scoped Classical

/-- H1: Upper `2/3` band `2 * (n - |b|) - 2 ≤ |b|` (i.e. `3|b| + 2 ≥ 2n`) with `(|b| - 1)`-core
`C ⊆ L_U(b)` containing an external triple `a ∈ C` (`|a ∩ U| = 2`, `(a ∩ b).Nonempty`). -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    14 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    3 ≤ (L.filter fun a => 3 ≤ a.card).card →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∀ b ∈ L, b.card < (5 * (n - b.card) - 10) / 2) →
    (∃ b ∈ L, n ≤ 2 * b.card ∧ 2 * (n - b.card) - 2 ≤ b.card ∧
      ∃ C ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
        b.card ≤ C.card ∧
        (∀ a ∈ C, b.card - 1 ≤ ((C.erase a).filter fun e => (a ∩ e).Nonempty).card) ∧
        ∃ a ∈ C, (a ∩ (Finset.univ \ b)).card = 2 ∧ (a ∩ b).Nonempty) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: Lower `[3/5, 2/3)` band `3n ≤ 5|b| + 5` with `∀ b ∈ L, |b| + 2 < 2(n - |b|)`,
`(|b| - 1)`-core `C ⊆ L_U(b)`, and an `s = 2` core block in the `11/17` sub-band. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    14 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    3 ≤ (L.filter fun a => 3 ≤ a.card).card →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∀ b ∈ L, b.card < (5 * (n - b.card) - 10) / 2) →
    (∀ b ∈ L, b.card + 2 < 2 * (n - b.card)) →
    (∃ b ∈ L, n ≤ 2 * b.card ∧ 3 * n ≤ 5 * b.card + 5 ∧
      ∃ C ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
        b.card ≤ C.card ∧
        (∀ a ∈ C, b.card - 1 ≤ ((C.erase a).filter fun e => (a ∩ e).Nonempty).card) ∧
        ((11 * (n - b.card - 3)) / 6 + 2 ≤ b.card →
          ∃ a ∈ C, (a ∩ (Finset.univ \ b)).card = 2)) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

section Helpers

private lemma min_outside_deg_le {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (S : Finset (Finset (Fin n)))
    (hSsub : S ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card))
    (a : Finset (Fin n)) (haS : a ∈ S)
    (hmin : ∀ e ∈ S, (a ∩ (Finset.univ \ b)).card ≤ (e ∩ (Finset.univ \ b)).card) :
    let U := Finset.univ \ b
    let u := U.card
    let s := (a ∩ U).card
    ((S.erase a).filter (fun e => (a ∩ e).Nonempty)).card ≤
      s * ((u - s) / (s - 1)) + (if (a ∩ b).Nonempty then (u - s) / s else 0) := by
  intro U u s
  have haLU := hSsub haS
  have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).1
  have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
  have hs2 : 2 ≤ s := (Finset.mem_filter.mp haLU).2
  have hsubU : a ∩ U ⊆ U := Finset.inter_subset_right
  have hUrem : (U \ (a ∩ U)).card = u - s := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsubU]
  let N := (S.erase a).filter (fun e => (a ∩ e).Nonempty)
  let N_U (v : Fin n) := N.filter (fun e => v ∈ e)
  let N_b := N.filter (fun e => (e ∩ (a ∩ b)).Nonempty)
  have hNcover : N ⊆ (a ∩ U).biUnion N_U ∪ N_b := by
    intro e he
    obtain ⟨_, ⟨z, hz⟩⟩ := Finset.mem_filter.mp he
    obtain ⟨hza, hze⟩ := Finset.mem_inter.mp hz
    by_cases hzb : z ∈ b
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨he, ⟨z, Finset.mem_inter.mpr ⟨hze, Finset.mem_inter.mpr ⟨hza, hzb⟩⟩⟩⟩)
    · have hzU : z ∈ a ∩ U := Finset.mem_inter.mpr ⟨hza, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzb⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨z, hzU, Finset.mem_filter.mpr ⟨he, hze⟩⟩)
  have hNU_le : ∀ v ∈ a ∩ U, (N_U v).card ≤ (u - s) / (s - 1) := by
    intro v hv
    have hdisj : ((N_U v) : Set (Finset (Fin n))).PairwiseDisjoint (fun e => (e ∩ U) \ (a ∩ U)) := by
      intro e₁ h₁ e₂ h₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      have he₁S : e₁ ∈ S := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2
      have he₂S : e₂ ∈ S := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2
      have he₁L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hSsub he₁S)).1).2
      have he₂L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hSsub he₂S)).1).2
      have hve₁ : v ∈ e₁ := (Finset.mem_filter.mp h₁).2
      have hve₂ : v ∈ e₂ := (Finset.mem_filter.mp h₂).2
      have hwe₁ : w ∈ e₁ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hw₁).1).1
      have hwe₂ : w ∈ e₂ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hw₂).1).1
      have hwv : w ≠ v := fun h => (Finset.mem_sdiff.mp hw₁).2 (h ▸ hv)
      have hsub : ({w, v} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hwe₁, hwe₂⟩
        · exact Finset.mem_inter.mpr ⟨hve₁, hve₂⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hwv] at h2
      have h1 := hlin e₁ he₁L e₂ he₂L hne
      omega
    have hlow : ∀ e ∈ N_U v, s - 1 ≤ ((e ∩ U) \ (a ∩ U)).card := by
      intro e he
      have heN := (Finset.mem_filter.mp he).1
      have hea : e ≠ a := (Finset.mem_erase.mp (Finset.mem_filter.mp heN).1).1
      have heS : e ∈ S := (Finset.mem_erase.mp (Finset.mem_filter.mp heN).1).2
      have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hSsub heS)).1).2
      have hle_inter : ((e ∩ U) ∩ (a ∩ U)).card ≤ 1 :=
        (Finset.card_le_card fun z hz => Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1,
           (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1⟩).trans (hlin e heL a haL hea)
      have hmin_e : s ≤ (e ∩ U).card := hmin e heS
      have hsd := Finset.card_sdiff_add_card_inter (e ∩ U) (a ∩ U)
      omega
    have hsub_rem : (N_U v).biUnion (fun e => (e ∩ U) \ (a ∩ U)) ⊆ U \ (a ∩ U) := by
      intro w hw
      obtain ⟨_, _, hwe⟩ := Finset.mem_biUnion.mp hw
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hwe).1).2,
        (Finset.mem_sdiff.mp hwe).2⟩
    have hmul : (N_U v).card * (s - 1) ≤ u - s := by
      calc (N_U v).card * (s - 1)
          = ∑ _e ∈ N_U v, (s - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ e ∈ N_U v, ((e ∩ U) \ (a ∩ U)).card := Finset.sum_le_sum hlow
        _ = ((N_U v).biUnion (fun e => (e ∩ U) \ (a ∩ U))).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (U \ (a ∩ U)).card := Finset.card_le_card hsub_rem
        _ = u - s := hUrem
    exact Nat.le_div_iff_mul_le (by omega : 0 < s - 1) |>.mpr hmul
  have hNb_le : N_b.card ≤ if (a ∩ b).Nonempty then (u - s) / s else 0 := by
    by_cases hab_ne : (a ∩ b).Nonempty
    · rw [if_pos hab_ne]
      obtain ⟨z₀, hz₀⟩ := hab_ne
      have hz₀a : z₀ ∈ a := (Finset.mem_inter.mp hz₀).1
      have hz₀b : z₀ ∈ b := (Finset.mem_inter.mp hz₀).2
      have hz₀_in : ∀ e ∈ N_b, z₀ ∈ e := by
        intro e he
        obtain ⟨z, hz⟩ := (Finset.mem_filter.mp he).2
        obtain ⟨hze, hzab⟩ := Finset.mem_inter.mp hz
        have heq : z = z₀ := by
          by_contra hne
          have hsub : ({z, z₀} : Finset (Fin n)) ⊆ a ∩ b := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact hzab
            · exact hz₀
          have h2 := Finset.card_le_card hsub
          rw [Finset.card_pair hne] at h2
          have h1 := hlin a haL b hb hab
          omega
        exact heq ▸ hze
      have hdisj : (N_b : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e ∩ U) := by
        intro e₁ h₁ e₂ h₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        have he₁S : e₁ ∈ S := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2
        have he₂S : e₂ ∈ S := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2
        have he₁L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hSsub he₁S)).1).2
        have he₂L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hSsub he₂S)).1).2
        have hwU : w ∈ U := (Finset.mem_inter.mp hw₁).2
        have hwz₀ : w ≠ z₀ := fun h => (Finset.mem_sdiff.mp hwU).2 (h ▸ hz₀b)
        have hsub : ({w, z₀} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw₁).1, (Finset.mem_inter.mp hw₂).1⟩
          · exact Finset.mem_inter.mpr ⟨hz₀_in e₁ h₁, hz₀_in e₂ h₂⟩
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair hwz₀] at h2
        have h1 := hlin e₁ he₁L e₂ he₂L hne
        omega
      have hsub_rem : N_b.biUnion (fun e => e ∩ U) ⊆ U \ (a ∩ U) := by
        intro w hw
        obtain ⟨e, heNb, hweU⟩ := Finset.mem_biUnion.mp hw
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hweU).2, ?_⟩
        intro hwaU
        have hea : e ≠ a := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp heNb).1).1).1
        have heS : e ∈ S := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp heNb).1).1).2
        have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hSsub heS)).1).2
        have hwz₀ : w ≠ z₀ := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hweU).2).2 (h ▸ hz₀b)
        have hsub : ({w, z₀} : Finset (Fin n)) ⊆ e ∩ a := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hweU).1, (Finset.mem_inter.mp hwaU).1⟩
          · exact Finset.mem_inter.mpr ⟨hz₀_in e heNb, hz₀a⟩
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair hwz₀] at h2
        have h1 := hlin e heL a haL hea
        omega
      have hmul : N_b.card * s ≤ u - s := by
        calc N_b.card * s
            = ∑ _e ∈ N_b, s := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ e ∈ N_b, (e ∩ U).card := Finset.sum_le_sum fun e he =>
                hmin e (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2
          _ = (N_b.biUnion (fun e => e ∩ U)).card := (Finset.card_biUnion hdisj).symm
          _ ≤ (U \ (a ∩ U)).card := Finset.card_le_card hsub_rem
          _ = u - s := hUrem
      exact Nat.le_div_iff_mul_le (by omega : 0 < s) |>.mpr hmul
    · rw [if_neg hab_ne]
      have hemp : N_b = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨z, hz⟩ := (Finset.mem_filter.mp he).2
        exact hab_ne ⟨z, (Finset.mem_inter.mp hz).2⟩
      rw [hemp]; simp
  have hcard : N.card ≤ ((a ∩ U).biUnion N_U).card + N_b.card :=
    (Finset.card_le_card hNcover).trans (Finset.card_union_le _ _)
  have hbiU : ((a ∩ U).biUnion N_U).card ≤ s * ((u - s) / (s - 1)) := by
    calc ((a ∩ U).biUnion N_U).card
        ≤ ∑ v ∈ a ∩ U, (N_U v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ a ∩ U, ((u - s) / (s - 1)) := Finset.sum_le_sum hNU_le
      _ = s * ((u - s) / (s - 1)) := by rw [Finset.sum_const, smul_eq_mul]
  change N.card ≤ _
  omega

private lemma deg_bound_ge3_le_11_6 (u s : ℕ) (hu : 3 ≤ u) (hs : 3 ≤ s) :
    s * ((u - s) / (s - 1)) + (u - s) / s ≤ (11 * (u - 3)) / 6 := by
  by_cases hs3 : s = 3
  · subst hs3
    have h1 : 2 * ((u - 3) / 2) ≤ u - 3 := Nat.mul_div_le (u - 3) 2
    have h2 : 3 * ((u - 3) / 3) ≤ u - 3 := Nat.mul_div_le (u - 3) 3
    omega
  · have hs4 : 4 ≤ s := by omega
    have hq1 : (s - 1) * ((u - s) / (s - 1)) ≤ u - s := Nat.mul_div_le (u - s) (s - 1)
    have hq2 : s * ((u - s) / s) ≤ u - s := Nat.mul_div_le (u - s) s
    -- Prove 6 * (s * q1 + q2) ≤ 11 * (u - 3) via 3 * q1 ≤ u - s and 4 * q2 ≤ u - s!
    have h3q1 : 3 * ((u - s) / (s - 1)) ≤ u - s :=
      le_trans (Nat.mul_le_mul_right _ (by omega : 3 ≤ s - 1)) hq1
    have h4q2 : 4 * ((u - s) / s) ≤ u - s :=
      le_trans (Nat.mul_le_mul_right _ hs4) hq2
    have hsq1 : s * ((u - s) / (s - 1)) = (s - 1) * ((u - s) / (s - 1)) + (u - s) / (s - 1) := by
      calc s * ((u - s) / (s - 1))
          = ((s - 1) + 1) * ((u - s) / (s - 1)) := by congr 1; omega
        _ = (s - 1) * ((u - s) / (s - 1)) + (u - s) / (s - 1) := by rw [Nat.add_mul, Nat.one_mul]
    have h6 : 6 * (s * ((u - s) / (s - 1)) + (u - s) / s) ≤ 11 * (u - 3) := by
      have hus : u - s ≤ u - 3 := by omega
      omega
    omega

private lemma deg_bound_ge3_le_2u4 (u s : ℕ) (hu : 7 ≤ u) (hs : 3 ≤ s) :
    s * ((u - s) / (s - 1)) + (u - s) / s ≤ 2 * u - 4 := by
  have h1 := deg_bound_ge3_le_11_6 u s (by omega) hs
  omega

private lemma exists_core_of_not_colorable {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (k : ℕ)
    (hnotk : ¬ ∃ c : ↑F → Fin k, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ C ⊆ F, k + 1 ≤ C.card ∧
      ∀ a ∈ C, k ≤ ((C.erase a).filter fun e => (a ∩ e).Nonempty).card := by
  by_contra hno
  push Not at hno
  have hdeg : ∀ S ⊆ F, S.Nonempty →
      ∃ a ∈ S, ((S.erase a).filter fun e => (a ∩ e).Nonempty).card < k := by
    intro S hSF hSne
    by_cases hk1 : k + 1 ≤ S.card
    · exact hno S hSF hk1
    · obtain ⟨a, haS⟩ := hSne
      refine ⟨a, haS, ?_⟩
      have h1 : ((S.erase a).filter fun e => (a ∩ e).Nonempty).card ≤ (S.erase a).card :=
        Finset.card_filter_le _ _
      rw [Finset.card_erase_of_mem haS] at h1
      have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, haS⟩
      omega
  have hcol : ∀ m : ℕ, ∀ S ⊆ F, S.card = m →
      ∃ f : ↑S → Fin k, ∀ A B : ↑S, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B := by
    intro m
    induction m with
    | zero =>
      intro S _ h0
      have hemp : ∀ A : ↑S, False := fun A =>
        Finset.notMem_empty A.1 (Finset.card_eq_zero.mp h0 ▸ A.2)
      exact ⟨fun A => (hemp A).elim, fun A => (hemp A).elim⟩
    | succ r ih =>
      intro S hSF hcard
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, haS, halt⟩ := hdeg S hSF hSne
      have hS'sub : S.erase a ⊆ F := (Finset.erase_subset a S).trans hSF
      have hS'card : (S.erase a).card = r := by rw [Finset.card_erase_of_mem haS]; omega
      obtain ⟨f', hf'⟩ := ih (S.erase a) hS'sub hS'card
      let Nbr := (S.erase a).filter fun e => (a ∩ e).Nonempty
      let used : Finset (Fin k) := Nbr.attach.image fun A =>
        f' ⟨A.1, (Finset.mem_filter.mp A.2).1⟩
      have hused_lt : used.card < k := by
        calc used.card ≤ Nbr.attach.card := Finset.card_image_le
          _ = Nbr.card := Finset.card_attach
          _ < k := halt
      have hfree_pos : 0 < (Finset.univ \ used).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨ca, hca⟩ := Finset.card_pos.mp hfree_pos
      have hca_not : ca ∉ used := (Finset.mem_sdiff.mp hca).2
      refine ⟨fun A => if h : A.1 = a then ca else f' ⟨A.1, Finset.mem_erase.mpr ⟨h, A.2⟩⟩, ?_⟩
      intro A B hAB hne
      dsimp only
      by_cases hA : A.1 = a
      · by_cases hB : B.1 = a
        · exact (hAB (Subtype.ext (hA.trans hB.symm))).elim
        · rw [dif_pos hA, dif_neg hB]
          intro hEq
          have hB_nbr : B.1 ∈ Nbr := Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hB, B.2⟩, hA ▸ hne⟩
          exact hca_not (Finset.mem_image.mpr ⟨⟨B.1, hB_nbr⟩, Finset.mem_attach _ _, hEq.symm⟩)
      · by_cases hB : B.1 = a
        · rw [dif_neg hA, dif_pos hB]
          intro hEq
          have hA_nbr : A.1 ∈ Nbr := Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hA, A.2⟩, by rw [Finset.inter_comm]; exact hB ▸ hne⟩
          exact hca_not (Finset.mem_image.mpr ⟨⟨A.1, hA_nbr⟩, Finset.mem_attach _ _, hEq⟩)
        · rw [dif_neg hA, dif_neg hB]
          exact hf' ⟨A.1, Finset.mem_erase.mpr ⟨hA, A.2⟩⟩ ⟨B.1, Finset.mem_erase.mpr ⟨hB, B.2⟩⟩
            (fun h => hAB (Subtype.ext (congrArg (fun x : ↑(S.erase a) => x.1) h))) hne
  exact hnotk (hcol F.card F Subset.rfl rfl)

private lemma exists_min_outside_in_core {n : ℕ} (b : Finset (Fin n))
    (C : Finset (Finset (Fin n))) (hCne : C.Nonempty) :
    ∃ a ∈ C, ∀ e ∈ C, (a ∩ (Finset.univ \ b)).card ≤ (e ∩ (Finset.univ \ b)).card := by
  obtain ⟨a, haC, hmin⟩ := Finset.exists_min_image C (fun e => (e ∩ (Finset.univ \ b)).card) hCne
  exact ⟨a, haC, hmin⟩

private lemma core_has_s2_of_11_17 {n : ℕ} {L : Finset (Finset (Fin n))} {b : Finset (Fin n)}
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hu7 : 7 ≤ n - b.card)
    (hband : (11 * (n - b.card - 3)) / 6 + 2 ≤ b.card)
    (C : Finset (Finset (Fin n)))
    (hCsub : C ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card))
    (hCcard : b.card ≤ C.card)
    (hCdeg : ∀ a ∈ C, b.card - 1 ≤ ((C.erase a).filter fun e => (a ∩ e).Nonempty).card) :
    ∃ a ∈ C, (a ∩ (Finset.univ \ b)).card = 2 := by
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, haC, hmin⟩ := exists_min_outside_in_core b C hCne
  have hs2 : 2 ≤ (a ∩ (Finset.univ \ b)).card := (Finset.mem_filter.mp (hCsub haC)).2
  by_cases h2 : (a ∩ (Finset.univ \ b)).card = 2
  · exact ⟨a, haC, h2⟩
  · exfalso
    have hs3 : 3 ≤ (a ∩ (Finset.univ \ b)).card := by omega
    have hu_eq : (Finset.univ \ b : Finset (Fin n)).card = n - b.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
    have hdeg_ub := min_outside_deg_le L b hb hlin C hCsub a haC hmin
    have hdeg_lb := hCdeg a haC
    have h11 := deg_bound_ge3_le_11_6 (n - b.card) (a ∩ (Finset.univ \ b)).card (by omega) hs3
    dsimp only at hdeg_ub
    rw [hu_eq] at hdeg_ub
    have hdeg_ub2 : ((C.erase a).filter fun e => (a ∩ e).Nonempty).card ≤
        (a ∩ (Finset.univ \ b)).card * ((n - b.card - (a ∩ (Finset.univ \ b)).card) / ((a ∩ (Finset.univ \ b)).card - 1)) +
        (n - b.card - (a ∩ (Finset.univ \ b)).card) / (a ∩ (Finset.univ \ b)).card := by
      split_ifs at hdeg_ub
      · exact hdeg_ub
      · exact hdeg_ub.trans (by simp)
    omega

private lemma core_has_ext_triple_of_two_thirds {n : ℕ} {L : Finset (Finset (Fin n))} {b : Finset (Fin n)}
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hu7 : 7 ≤ n - b.card)
    (hband : 2 * (n - b.card) - 2 ≤ b.card)
    (C : Finset (Finset (Fin n)))
    (hCsub : C ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card))
    (hCcard : b.card ≤ C.card)
    (hCdeg : ∀ a ∈ C, b.card - 1 ≤ ((C.erase a).filter fun e => (a ∩ e).Nonempty).card) :
    ∃ a ∈ C, (a ∩ (Finset.univ \ b)).card = 2 ∧ (a ∩ b).Nonempty := by
  by_contra hno
  push Not at hno
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, haC, hmin⟩ := exists_min_outside_in_core b C hCne
  have hs2 : 2 ≤ (a ∩ (Finset.univ \ b)).card := (Finset.mem_filter.mp (hCsub haC)).2
  have hu_eq : (Finset.univ \ b : Finset (Fin n)).card = n - b.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hdeg_ub := min_outside_deg_le L b hb hlin C hCsub a haC hmin
  have hdeg_lb := hCdeg a haC
  dsimp only at hdeg_ub
  rw [hu_eq] at hdeg_ub
  by_cases h2 : (a ∩ (Finset.univ \ b)).card = 2
  · have hdisj : ¬ (a ∩ b).Nonempty := fun h => by
      have hempty := hno a haC h2
      exact Finset.not_nonempty_iff_eq_empty.mpr hempty h
    rw [if_neg hdisj, h2] at hdeg_ub
    omega
  · have hs3 : 3 ≤ (a ∩ (Finset.univ \ b)).card := by omega
    have h2u4 := deg_bound_ge3_le_2u4 (n - b.card) (a ∩ (Finset.univ \ b)).card hu7 hs3
    have hdeg_ub2 : ((C.erase a).filter fun e => (a ∩ e).Nonempty).card ≤
        (a ∩ (Finset.univ \ b)).card * ((n - b.card - (a ∩ (Finset.univ \ b)).card) / ((a ∩ (Finset.univ \ b)).card - 1)) +
        (n - b.card - (a ∩ (Finset.univ \ b)).card) / (a ∩ (Finset.univ \ b)).card := by
      split_ifs at hdeg_ub
      · exact hdeg_ub
      · exact hdeg_ub.trans (by simp)
    omega

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 n L hn14 hsize hlin hcov hcore hlarge3 hnoNear hnoLin _ _ _ hupper
  -- Helper: either L is n-colorable, or L_U(b) has a (|b|-1)-core!
  have hcore_or_col : ∀ b ∈ L,
      (∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) ∨
      (∃ C ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
        b.card ≤ C.card ∧
        ∀ a ∈ C, b.card - 1 ≤ ((C.erase a).filter fun e => (a ∩ e).Nonempty).card) := by
    intro b hb
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)
    by_cases hcol : ∃ cU : ↑LU → Fin (b.card - 1),
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B
    · left
      have hb2 := hsize b hb
      have hcU' : ∃ cU : ↑(LU \ ∅) → Fin (b.card - 1),
          ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B := by
        obtain ⟨cU, hcU⟩ := hcol
        exact ⟨fun A => cU ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩, fun A B hAB hne =>
          hcU ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩ ⟨B.1, (Finset.mem_sdiff.mp B.2).1⟩
            (fun h => hAB (Subtype.ext (congrArg (fun x : ↑LU => x.1) h))) hne⟩
      exact E19AsympBlock.color_of_small_outside L b hb hsize hlin hcov ∅
        (Finset.empty_subset _) (fun _ h => (Finset.notMem_empty _ h).elim)
        (fun _ h => (Finset.notMem_empty _ h).elim) hcU' (by omega)
    · right
      obtain ⟨C, hCsub, hCcard, hCdeg⟩ := exists_core_of_not_colorable LU (b.card - 1) hcol
      have hb2 := hsize b hb
      exact ⟨C, hCsub, by omega, hCdeg⟩
  by_cases h23 : ∃ b ∈ L, 2 * (n - b.card) - 2 ≤ b.card
  · obtain ⟨b, hb, h23b⟩ := h23
    have hu7 : 7 ≤ n - b.card := by
      have : ¬ n ≤ b.card + 6 := fun h => hnoNear ⟨b, hb, h⟩
      omega
    have h2b : n ≤ 2 * b.card := by omega
    rcases hcore_or_col b hb with hcol | ⟨C, hCsub, hCcard, hCdeg⟩
    · exact hcol
    · have htr := core_has_ext_triple_of_two_thirds hb hlin hu7 h23b C hCsub hCcard hCdeg
      exact h1 n L hn14 hsize hlin hcov hcore hlarge3 hnoNear hnoLin
        ⟨b, hb, h2b, h23b, C, hCsub, hCcard, hCdeg, htr⟩
  · push Not at h23
    have hlt23 : ∀ b ∈ L, b.card + 2 < 2 * (n - b.card) := by
      intro b hb
      have hu7 : 7 ≤ n - b.card := by
        have : ¬ n ≤ b.card + 6 := fun h => hnoNear ⟨b, hb, h⟩
        omega
      have hnot := h23 b hb
      omega
    obtain ⟨b, hb, h2b, h5b⟩ := hupper
    have hu7 : 7 ≤ n - b.card := by
      have : ¬ n ≤ b.card + 6 := fun h => hnoNear ⟨b, hb, h⟩
      omega
    rcases hcore_or_col b hb with hcol | ⟨C, hCsub, hCcard, hCdeg⟩
    · exact hcol
    · exact h2 n L hn14 hsize hlin hcov hcore hlarge3 hnoNear hnoLin hlt23
        ⟨b, hb, h2b, h5b, C, hCsub, hCcard, hCdeg,
          fun h11 => core_has_s2_of_11_17 hb hlin hu7 h11 C hCsub hCcard hCdeg⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H1_R1
