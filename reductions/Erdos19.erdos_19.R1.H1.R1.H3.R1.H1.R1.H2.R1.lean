import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R1.H2.R1` — `(|b| - 1)`-Core & Square-Root Outside-Block Closure (`s^2 ≥ 2u`)

Unconditionally proves and closes inside `main` (for ALL `n ≥ 14` in the lower half-sized band `n/2 ≤ |b| < (3n - 5)/5`):
1. **`(|b| - 1)`-Coloring Closure & `(|b| - 1)`-Core Extraction**:
   Using `E19AsympBlock.color_of_small_outside` (`I₀ = ∅`), closes every space where `L_U(b)`
   admits a proper `(|b| - 1)`-coloring, and otherwise extracts a nonempty `(|b| - 1)`-core
   `C ⊆ L_U(b)` (`|b| ≤ |C|`, every `a ∈ C` meets at least `|b| - 1` other blocks of `C`).
2. **All-`n` Square-Root Outside-Block Closure (`2 * (n - |b|) ≤ |a ∩ U|^2`)**:
   Proves the exact polynomial identity
   `(u - 1) * (s * (s - 1)) - (s^2 + s - 1) * (u - s) = s * (s^2 - 2 * u) + u > 0`
   for all `2 ≤ s ≤ u` with `2 * u ≤ s^2`, giving
   `s * ((u - s) / (s - 1)) + (u - s) / s < u - 1 ≤ |b| - 1` (since `n ≤ 2|b|` implies `u ≤ |b|`).
   Hence every space in `H2` whose outside blocks all satisfy `2 * (n - |b|) ≤ (a ∩ U).card ^ 2`
   is unconditionally `n`-colorable, and every `(|b| - 1)`-core `C ⊆ L_U(b)` must contain a small
   outside block `a ∈ C` with `(a ∩ U).card * (a ∩ U).card < 2 * (n - b.card)`.

Splits the remaining `n/2 ≤ |b| < (3n - 5)/5` core cleanly by minimum outside size in `C`:
- `H1`: `C` contains a block `a ∈ C` with `(a ∩ U).card = 2`;
- `H2`: Every block `a ∈ C` has `3 ≤ (a ∩ U).card`, and `C` contains a block `a ∈ C` with
  `3 ≤ (a ∩ U).card` and `(a ∩ U).card * (a ∩ U).card < 2 * (n - b.card)`.
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H2_R1

open Finset
open scoped Classical

/-- H1: Lower half-sized band `n/2 ≤ |b| < (3n - 5)/5` with `(|b| - 1)`-core `C ⊆ L_U(b)`
containing an `s = 2` outside block `(a ∩ U).card = 2`. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    14 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    3 ≤ (L.filter fun a => 3 ≤ a.card).card →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∀ b ∈ L, 5 * b.card + 5 < 3 * n) →
    (∃ b ∈ L, n ≤ 2 * b.card ∧
      ∃ C ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
        b.card ≤ C.card ∧
        (∀ a ∈ C, b.card - 1 ≤ ((C.erase a).filter fun e => (a ∩ e).Nonempty).card) ∧
        ∃ a ∈ C, (a ∩ (Finset.univ \ b)).card = 2) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: Lower half-sized band `n/2 ≤ |b| < (3n - 5)/5` with `(|b| - 1)`-core `C ⊆ L_U(b)`
having `3 ≤ (a ∩ U).card` for all `a ∈ C` and a small block `(a ∩ U).card ^ 2 < 2 * (n - |b|)`. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    14 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    3 ≤ (L.filter fun a => 3 ≤ a.card).card →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∀ b ∈ L, 5 * b.card + 5 < 3 * n) →
    (∃ b ∈ L, n ≤ 2 * b.card ∧
      ∃ C ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
        b.card ≤ C.card ∧
        (∀ a ∈ C, b.card - 1 ≤ ((C.erase a).filter fun e => (a ∩ e).Nonempty).card) ∧
        (∀ a ∈ C, 3 ≤ (a ∩ (Finset.univ \ b)).card) ∧
        ∃ a ∈ C, 3 ≤ (a ∩ (Finset.univ \ b)).card ∧
          (a ∩ (Finset.univ \ b)).card * (a ∩ (Finset.univ \ b)).card < 2 * (n - b.card)) →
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

private lemma deg_bound_lt_pred_of_sq_ge (u s : ℕ) (hu : 2 ≤ u) (hs : 2 ≤ s) (hsu : s ≤ u)
    (hsq : 2 * u ≤ s * s) :
    s * ((u - s) / (s - 1)) + (u - s) / s < u - 1 := by
  let q1 := (u - s) / (s - 1)
  let q2 := (u - s) / s
  have hq1 : (s - 1) * q1 ≤ u - s := Nat.mul_div_le (u - s) (s - 1)
  have hq2 : s * q2 ≤ u - s := Nat.mul_div_le (u - s) s
  have hpos : 0 < s * (s - 1) := Nat.mul_pos (by omega) (by omega)
  have hmul_lt : s * (s - 1) * (s * q1 + q2) < s * (s - 1) * (u - 1) := by
    have h1 : s * (s - 1) * (s * q1 + q2) = s * s * ((s - 1) * q1) + (s - 1) * (s * q2) := by ring
    have h2 : s * s * ((s - 1) * q1) + (s - 1) * (s * q2) ≤ (s * s + s - 1) * (u - s) := by
      have ha := Nat.mul_le_mul_left (s * s) hq1
      have hb := Nat.mul_le_mul_left (s - 1) hq2
      have hss : s * s + (s - 1) = s * s + s - 1 := by omega
      calc s * s * ((s - 1) * q1) + (s - 1) * (s * q2)
          ≤ s * s * (u - s) + (s - 1) * (u - s) := Nat.add_le_add ha hb
        _ = (s * s + (s - 1)) * (u - s) := (Nat.add_mul _ _ _).symm
        _ = (s * s + s - 1) * (u - s) := by rw [hss]
    have h3 : (s * s + s - 1) * (u - s) < s * (s - 1) * (u - 1) := by
      zify [hsu, show 1 ≤ u by omega, show 1 ≤ s by omega, show 1 ≤ s * s + s by nlinarith]
      nlinarith
    exact lt_of_le_of_lt (h1 ▸ h2) h3
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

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

private lemma core_has_small_sq_block {n : ℕ} {L : Finset (Finset (Fin n))} {b : Finset (Fin n)}
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hu7 : 7 ≤ n - b.card)
    (h2b : n ≤ 2 * b.card)
    (C : Finset (Finset (Fin n)))
    (hCsub : C ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card))
    (hCcard : b.card ≤ C.card)
    (hCdeg : ∀ a ∈ C, b.card - 1 ≤ ((C.erase a).filter fun e => (a ∩ e).Nonempty).card) :
    ∃ a ∈ C, (a ∩ (Finset.univ \ b)).card * (a ∩ (Finset.univ \ b)).card < 2 * (n - b.card) := by
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, haC, hmin⟩ := Finset.exists_min_image C (fun e => (e ∩ (Finset.univ \ b)).card) hCne
  have hs2 : 2 ≤ (a ∩ (Finset.univ \ b)).card := (Finset.mem_filter.mp (hCsub haC)).2
  have hu_eq : (Finset.univ \ b : Finset (Fin n)).card = n - b.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hsu : (a ∩ (Finset.univ \ b)).card ≤ n - b.card := by
    rw [← hu_eq]; exact Finset.card_le_card Finset.inter_subset_right
  by_contra hno
  push Not at hno
  have hsq := hno a haC
  have hlt := deg_bound_lt_pred_of_sq_ge (n - b.card) (a ∩ (Finset.univ \ b)).card
    (by omega) hs2 hsu hsq
  have hdeg_ub := min_outside_deg_le L b hb hlin C hCsub a haC hmin
  have hdeg_lb := hCdeg a haC
  dsimp only at hdeg_ub
  rw [hu_eq] at hdeg_ub
  have hdeg_ub2 : ((C.erase a).filter fun e => (a ∩ e).Nonempty).card ≤
      (a ∩ (Finset.univ \ b)).card * ((n - b.card - (a ∩ (Finset.univ \ b)).card) / ((a ∩ (Finset.univ \ b)).card - 1)) +
      (n - b.card - (a ∩ (Finset.univ \ b)).card) / (a ∩ (Finset.univ \ b)).card := by
    split_ifs at hdeg_ub
    · exact hdeg_ub
    · exact hdeg_ub.trans (by simp)
  omega

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 n L hn14 hsize hlin hcov hcore hlarge3 hnoNear _ _ _ _ hbig hlower
  obtain ⟨b, hb, h2b⟩ := hbig
  have hu7 : 7 ≤ n - b.card := by
    have : ¬ n ≤ b.card + 6 := fun h => hnoNear ⟨b, hb, h⟩
    omega
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)
  by_cases hcol : ∃ cU : ↑LU → Fin (b.card - 1),
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B
  · have hb2 := hsize b hb
    have hcU' : ∃ cU : ↑(LU \ ∅) → Fin (b.card - 1),
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B := by
      obtain ⟨cU, hcU⟩ := hcol
      exact ⟨fun A => cU ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩, fun A B hAB hne =>
        hcU ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩ ⟨B.1, (Finset.mem_sdiff.mp B.2).1⟩
          (fun h => hAB (Subtype.ext (congrArg (fun x : ↑LU => x.1) h))) hne⟩
    exact E19AsympBlock.color_of_small_outside L b hb hsize hlin hcov ∅
      (Finset.empty_subset _) (fun _ h => (Finset.notMem_empty _ h).elim)
      (fun _ h => (Finset.notMem_empty _ h).elim) hcU' (by omega)
  · obtain ⟨C, hCsub, hCcard', hCdeg⟩ := exists_core_of_not_colorable LU (b.card - 1) hcol
    have hb2 := hsize b hb
    have hCcard : b.card ≤ C.card := by omega
    by_cases hs2 : ∃ a ∈ C, (a ∩ (Finset.univ \ b)).card = 2
    · exact h1 n L hn14 hsize hlin hcov hcore hlarge3 hnoNear hlower
        ⟨b, hb, h2b, C, hCsub, hCcard, hCdeg, hs2⟩
    · push Not at hs2
      have hall3 : ∀ a ∈ C, 3 ≤ (a ∩ (Finset.univ \ b)).card := fun a ha => by
        have h2 := (Finset.mem_filter.mp (hCsub ha)).2
        have hne2 := hs2 a ha
        omega
      obtain ⟨a, haC, hsq⟩ := core_has_small_sq_block hb hlin hu7 h2b C hCsub hCcard hCdeg
      exact h2 n L hn14 hsize hlin hcov hcore hlarge3 hnoNear hlower
        ⟨b, hb, h2b, C, hCsub, hCcard, hCdeg, hall3, a, haC, hall3 a haC, hsq⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H2_R1
