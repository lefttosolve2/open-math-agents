import OMAStatements.S_oeis_a200434
import Mathlib

-- Problem: OEIS A200434: `-n..n` arrays of 7 elements with zero sum, no two or three adjacent summing to zero
-- Upstream: formal-conjectures statements/oeis-a200434.lean:0 (declaration OMA.S_oeis_a200434.main)
-- Credit: @rgoldman73-dev

namespace A200434Proof

open OMA.S_oeis_a200434 PowerSeries

/-! ### Part 1: Prefix-sum bijection -/

def ValidS (n : ℕ) (s : Fin 7 → ℤ) : Prop :=
  s 0 = 0 ∧
  |s 1 - s 0| ≤ n ∧ |s 2 - s 1| ≤ n ∧ |s 3 - s 2| ≤ n ∧
  |s 4 - s 3| ≤ n ∧ |s 5 - s 4| ≤ n ∧ |s 6 - s 5| ≤ n ∧ |s 0 - s 6| ≤ n ∧
  s 2 ≠ s 0 ∧ s 3 ≠ s 1 ∧ s 4 ≠ s 2 ∧ s 5 ≠ s 3 ∧ s 6 ≠ s 4 ∧ s 0 ≠ s 5 ∧
  s 3 ≠ s 0 ∧ s 4 ≠ s 1 ∧ s 5 ≠ s 2 ∧ s 6 ≠ s 3 ∧ s 0 ≠ s 4

instance (n : ℕ) (s : Fin 7 → ℤ) : Decidable (ValidS n s) := by
  unfold ValidS; infer_instance

noncomputable def boxS (n : ℕ) : Finset (Fin 7 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 7 => Finset.Icc (-(3 * (n : ℤ))) (3 * (n : ℤ)))

noncomputable def validSFinset (n : ℕ) : Finset (Fin 7 → ℤ) :=
  (boxS n).filter (ValidS n)

lemma validS_mem_box {n : ℕ} {s : Fin 7 → ℤ} (hs : ValidS n s) : s ∈ boxS n := by
  rcases hs with ⟨h0, h01, h12, h23, h34, h45, h56, h60, _⟩
  rw [boxS, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  rw [abs_le] at h01 h12 h23 h34 h45 h56 h60
  fin_cases i <;> dsimp <;> omega

def toPrefix (x : Fin 7 → ℤ) : Fin 7 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => x 0
  | ⟨2, _⟩ => x 0 + x 1
  | ⟨3, _⟩ => x 0 + x 1 + x 2
  | ⟨4, _⟩ => x 0 + x 1 + x 2 + x 3
  | ⟨5, _⟩ => x 0 + x 1 + x 2 + x 3 + x 4
  | ⟨6, _⟩ => x 0 + x 1 + x 2 + x 3 + x 4 + x 5

def fromPrefix (s : Fin 7 → ℤ) : Fin 7 → ℤ
  | ⟨0, _⟩ => s 1 - s 0
  | ⟨1, _⟩ => s 2 - s 1
  | ⟨2, _⟩ => s 3 - s 2
  | ⟨3, _⟩ => s 4 - s 3
  | ⟨4, _⟩ => s 5 - s 4
  | ⟨5, _⟩ => s 6 - s 5
  | ⟨6, _⟩ => s 0 - s 6

lemma a_eq_validS_card (n : ℕ) : a n = (validSFinset n).card := by
  unfold a
  let Xset : Set (Fin 7 → ℤ) := {x : Fin 7 → ℤ |
    (∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n) ∧ ∑ i, x i = 0 ∧
      (∀ (i : ℕ) (h : i + 1 < 7), x ⟨i, by omega⟩ + x ⟨i + 1, h⟩ ≠ 0) ∧
      (∀ (i : ℕ) (h : i + 2 < 7), x ⟨i, by omega⟩ + x ⟨i + 1, by omega⟩ + x ⟨i + 2, h⟩ ≠ 0)}
  change Xset.ncard = (validSFinset n).card
  let Xfin : Finset (Fin 7 → ℤ) :=
    (validSFinset n).image fromPrefix
  have hXset : Xset = (Xfin : Set (Fin 7 → ℤ)) := by
    ext x
    simp only [Xset, Xfin, Finset.mem_coe, Finset.mem_image, validSFinset, Finset.mem_filter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hbnd, hsum, h2, h3⟩
      rw [Fin.sum_univ_seven] at hsum
      have hvs : ValidS n (toPrefix x) := by
        have hb0 := hbnd 0; have hb1 := hbnd 1; have hb2 := hbnd 2
        have hb3 := hbnd 3; have hb4 := hbnd 4; have hb5 := hbnd 5; have hb6 := hbnd 6
        have hp0 : x 0 + x 1 ≠ 0 := h2 0 (by omega)
        have hp1 : x 1 + x 2 ≠ 0 := h2 1 (by omega)
        have hp2 : x 2 + x 3 ≠ 0 := h2 2 (by omega)
        have hp3 : x 3 + x 4 ≠ 0 := h2 3 (by omega)
        have hp4 : x 4 + x 5 ≠ 0 := h2 4 (by omega)
        have hp5 : x 5 + x 6 ≠ 0 := h2 5 (by omega)
        have ht0 : x 0 + x 1 + x 2 ≠ 0 := h3 0 (by omega)
        have ht1 : x 1 + x 2 + x 3 ≠ 0 := h3 1 (by omega)
        have ht2 : x 2 + x 3 + x 4 ≠ 0 := h3 2 (by omega)
        have ht3 : x 3 + x 4 + x 5 ≠ 0 := h3 3 (by omega)
        have ht4 : x 4 + x 5 + x 6 ≠ 0 := h3 4 (by omega)
        refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals (try rw [abs_le]); dsimp [toPrefix]; omega
      refine ⟨toPrefix x, ⟨validS_mem_box hvs, hvs⟩, ?_⟩
      funext i
      fin_cases i <;> dsimp [fromPrefix, toPrefix] <;> omega
    · rintro ⟨s, ⟨_, hvs⟩, rfl⟩
      rcases hvs with ⟨h0, h01, h12, h23, h34, h45, h56, h60,
        hn02, hn13, hn24, hn35, hn46, hn50, hn03, hn14, hn25, hn36, hn40⟩
      rw [abs_le] at h01 h12 h23 h34 h45 h56 h60
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> dsimp [fromPrefix] <;> omega
      · rw [Fin.sum_univ_seven]; dsimp [fromPrefix]; ring
      · intro i hi
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [fromPrefix] <;> omega
      · intro i hi
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> dsimp [fromPrefix] <;> omega
  rw [hXset, Set.ncard_coe_finset]
  apply Finset.card_image_of_injOn
  intro s1 hs1 s2 hs2 heq
  simp only [Finset.mem_coe, validSFinset, Finset.mem_filter] at hs1 hs2
  have h01 : s1 0 = 0 := hs1.2.1
  have h02 : s2 0 = 0 := hs2.2.1
  have hf0 := congrFun heq 0; have hf1 := congrFun heq 1; have hf2 := congrFun heq 2
  have hf3 := congrFun heq 3; have hf4 := congrFun heq 4; have hf5 := congrFun heq 5
  dsimp [fromPrefix] at hf0 hf1 hf2 hf3 hf4 hf5
  funext i
  fin_cases i <;> dsimp <;> omega

/-! ### Part 2: Quotient-Remainder universal polynomiality -/

def ValidQR {α : Type} [LinearOrder α] (q : Fin 7 → Fin 7) (r : Fin 7 → α) (z0 : α) : Prop :=
  q 0 = 3 ∧ r 0 = z0 ∧
  (∀ i j : Fin 7, j.val = (i.val + 1) % 7 →
    |(q j : ℤ) - (q i : ℤ)| ≤ 1 ∧
    ((q j : ℤ) = (q i : ℤ) + 1 → r j ≤ r i) ∧
    ((q j : ℤ) = (q i : ℤ) - 1 → r i ≤ r j)) ∧
  (q 2 ≠ q 0 ∨ r 2 ≠ r 0) ∧ (q 3 ≠ q 1 ∨ r 3 ≠ r 1) ∧ (q 4 ≠ q 2 ∨ r 4 ≠ r 2) ∧
  (q 5 ≠ q 3 ∨ r 5 ≠ r 3) ∧ (q 6 ≠ q 4 ∨ r 6 ≠ r 4) ∧ (q 0 ≠ q 5 ∨ r 0 ≠ r 5) ∧
  (q 3 ≠ q 0 ∨ r 3 ≠ r 0) ∧ (q 4 ≠ q 1 ∨ r 4 ≠ r 1) ∧ (q 5 ≠ q 2 ∨ r 5 ≠ r 2) ∧
  (q 6 ≠ q 3 ∨ r 6 ≠ r 3) ∧ (q 0 ≠ q 4 ∨ r 0 ≠ r 4)

lemma validQR_comp_orderEmb {α β : Type} [LinearOrder α] [LinearOrder β]
    (e : α ↪o β) (q : Fin 7 → Fin 7) (r : Fin 7 → α) (z0 : α) :
    ValidQR q (e ∘ r) (e z0) ↔ ValidQR q r z0 := by
  simp only [ValidQR, Function.comp_apply, ne_eq, e.injective.eq_iff, e.le_iff_le]

lemma ediv_emod_abs_le {n : ℕ} (hn : 1 ≤ n) (a b : ℤ) :
    |b - a| ≤ n ↔
      |b / (n : ℤ) - a / (n : ℤ)| ≤ 1 ∧
      (b / (n : ℤ) = a / (n : ℤ) + 1 → b % (n : ℤ) ≤ a % (n : ℤ)) ∧
      (b / (n : ℤ) = a / (n : ℤ) - 1 → a % (n : ℤ) ≤ b % (n : ℤ)) := by
  have hn0 : (0 : ℤ) < (n : ℤ) := by omega
  have ha := Int.mul_ediv_add_emod a n
  have hb := Int.mul_ediv_add_emod b n
  have hra1 := Int.emod_nonneg a (by omega : (n : ℤ) ≠ 0)
  have hra2 := Int.emod_lt_of_pos a hn0
  have hrb1 := Int.emod_nonneg b (by omega : (n : ℤ) ≠ 0)
  have hrb2 := Int.emod_lt_of_pos b hn0
  constructor
  · intro h
    rw [abs_le] at h
    have hqle : |b / (n : ℤ) - a / (n : ℤ)| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith
    refine ⟨hqle, ?_, ?_⟩
    · intro h1; nlinarith
    · intro h2; nlinarith
  · rintro ⟨hqle, h1, h2⟩
    rw [abs_le] at hqle ⊢
    have hcase : b / (n : ℤ) = a / (n : ℤ) - 1 ∨ b / (n : ℤ) = a / (n : ℤ) ∨ b / (n : ℤ) = a / (n : ℤ) + 1 := by
      omega
    rcases hcase with hc | hc | hc
    · have := h2 hc; constructor <;> nlinarith
    · constructor <;> nlinarith
    · have := h1 hc; constructor <;> nlinarith

noncomputable def C_coeff (m : Fin 7) : ℕ :=
  Nat.card {p : (Fin 7 → Fin 7) × (Fin 7 → Fin (m.val + 1)) //
    Function.Surjective p.2 ∧ ValidQR p.1 p.2 ⟨0, Nat.succ_pos _⟩}

noncomputable def validS_equiv_QR {n : ℕ} (hn : 1 ≤ n) :
    {s : Fin 7 → ℤ // s ∈ validSFinset n} ≃
      {p : (Fin 7 → Fin 7) × (Fin 7 → Fin n) // ValidQR p.1 p.2 ⟨0, hn⟩} :=
  have hn0 : (0 : ℤ) < (n : ℤ) := by omega
  let z0 : Fin n := ⟨0, hn⟩
  { toFun := fun ⟨s, hs⟩ =>
      have hbox : s ∈ boxS n := (Finset.mem_filter.mp hs).1
      have hvs : ValidS n s := (Finset.mem_filter.mp hs).2
      have hqbnd : ∀ i : Fin 7, -(3 : ℤ) ≤ s i / (n : ℤ) ∧ s i / (n : ℤ) ≤ 3 := by
        intro i
        have hmem := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hbox) i)
        have h1 := Int.mul_ediv_add_emod (s i) n
        have h2 := Int.emod_nonneg (s i) (by omega : (n : ℤ) ≠ 0)
        have h3 := Int.emod_lt_of_pos (s i) hn0
        constructor <;> nlinarith
      let q : Fin 7 → Fin 7 := fun i => ⟨(s i / (n : ℤ) + 3).toNat, by
        have := hqbnd i; omega⟩
      let r : Fin 7 → Fin n := fun i => ⟨(s i % (n : ℤ)).toNat, by
        have h2 := Int.emod_nonneg (s i) (by omega : (n : ℤ) ≠ 0)
        have h3 := Int.emod_lt_of_pos (s i) hn0
        omega⟩
      have hq_val : ∀ i, (q i : ℤ) = s i / (n : ℤ) + 3 := by
        intro i; have := hqbnd i; dsimp [q]; omega
      have hr_val : ∀ i, (r i : ℤ) = s i % (n : ℤ) := by
        intro i
        have h2 := Int.emod_nonneg (s i) (by omega : (n : ℤ) ≠ 0)
        dsimp [r]; omega
      have hqr : ValidQR q r z0 := by
        rcases hvs with ⟨h0, h01, h12, h23, h34, h45, h56, h60,
          hn02, hn13, hn24, hn35, hn46, hn50, hn03, hn14, hn25, hn36, hn40⟩
        have hpair : ∀ a b : Fin 7, |s b - s a| ≤ n →
            |(q b : ℤ) - (q a : ℤ)| ≤ 1 ∧
            ((q b : ℤ) = (q a : ℤ) + 1 → r b ≤ r a) ∧
            ((q b : ℤ) = (q a : ℤ) - 1 → r a ≤ r b) := by
          intro a b hab
          have h := (ediv_emod_abs_le hn (s a) (s b)).mp hab
          have hsub : (q b : ℤ) - (q a : ℤ) = s b / (n : ℤ) - s a / (n : ℤ) := by
            rw [hq_val b, hq_val a]; ring
          refine ⟨by rw [hsub]; exact h.1, ?_, ?_⟩
          · intro h1
            have h1' : s b / (n : ℤ) = s a / (n : ℤ) + 1 := by omega
            have hle := h.2.1 h1'
            change (r b).val ≤ (r a).val
            have := hr_val a; have := hr_val b; omega
          · intro h2
            have h2' : s b / (n : ℤ) = s a / (n : ℤ) - 1 := by omega
            have hle := h.2.2 h2'
            change (r a).val ≤ (r b).val
            have := hr_val a; have := hr_val b; omega
        have hne : ∀ a b : Fin 7, s a ≠ s b → q a ≠ q b ∨ r a ≠ r b := by
          intro a b hab
          by_contra hcon
          push Not at hcon
          have hqeq : s a / (n : ℤ) = s b / (n : ℤ) := by
            have := congrArg (fun x : Fin 7 => (x : ℤ)) hcon.1
            rw [hq_val a, hq_val b] at this; omega
          have hreq : s a % (n : ℤ) = s b % (n : ℤ) := by
            have := congrArg (fun x : Fin n => (x : ℤ)) hcon.2
            rw [hr_val a, hr_val b] at this; exact this
          have ha := Int.mul_ediv_add_emod (s a) n
          have hb := Int.mul_ediv_add_emod (s b) n
          exact hab (by nlinarith)
        refine ⟨?_, ?_, ?_, hne 2 0 hn02, hne 3 1 hn13, hne 4 2 hn24, hne 5 3 hn35,
          hne 6 4 hn46, hne 0 5 hn50, hne 3 0 hn03, hne 4 1 hn14, hne 5 2 hn25,
          hne 6 3 hn36, hne 0 4 hn40⟩
        · apply Fin.ext; dsimp [q]; rw [h0]; simp
        · apply Fin.ext; dsimp [r, z0]; rw [h0]; simp
        · intro i j hij
          fin_cases i <;> fin_cases j <;> simp at hij
          · exact hpair 0 1 h01
          · exact hpair 1 2 h12
          · exact hpair 2 3 h23
          · exact hpair 3 4 h34
          · exact hpair 4 5 h45
          · exact hpair 5 6 h56
          · exact hpair 6 0 h60
      ⟨(q, r), hqr⟩
    invFun := fun ⟨(q, r), hqr⟩ =>
      let s : Fin 7 → ℤ := fun i => ((q i : ℤ) - 3) * (n : ℤ) + (r i : ℤ)
      have hdiv : ∀ i, s i / (n : ℤ) = (q i : ℤ) - 3 := by
        intro i
        dsimp [s]
        rw [mul_comm ((q i : ℤ) - 3) (n : ℤ), Int.mul_add_ediv_left _ _ (by omega : (n : ℤ) ≠ 0),
            Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (r i).isLt), add_zero]
      have hmod : ∀ i, s i % (n : ℤ) = (r i : ℤ) := by
        intro i
        dsimp [s]
        rw [mul_comm ((q i : ℤ) - 3) (n : ℤ), Int.mul_add_emod_self_left,
            Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (r i).isLt)]
      have hvs : ValidS n s := by
        dsimp only at hqr
        rcases hqr with ⟨hq0, hr0, hadj, hn02, hn13, hn24, hn35, hn46, hn50,
          hn03, hn14, hn25, hn36, hn40⟩
        have hpair : ∀ i j : Fin 7, j.val = (i.val + 1) % 7 → |s j - s i| ≤ n := by
          intro i j hij
          have h := hadj i j hij
          rw [ediv_emod_abs_le hn (s i) (s j), hdiv i, hdiv j, hmod i, hmod j]
          refine ⟨by simpa using h.1, ?_, ?_⟩
          · intro h1; exact Int.ofNat_le.mpr (h.2.1 (by omega))
          · intro h2; exact Int.ofNat_le.mpr (h.2.2 (by omega))
        have hne : ∀ a b : Fin 7, (q a ≠ q b ∨ r a ≠ r b) → s a ≠ s b := by
          intro a b h hab
          rcases h with hq | hr
          · apply hq; apply Fin.ext
            have := congrArg (· / (n : ℤ)) hab
            rw [hdiv a, hdiv b] at this; omega
          · apply hr; apply Fin.ext
            have := congrArg (· % (n : ℤ)) hab
            rw [hmod a, hmod b] at this; omega
        refine ⟨by dsimp [s]; rw [hq0, hr0]; simp,
          hpair 0 1 (by decide), hpair 1 2 (by decide), hpair 2 3 (by decide),
          hpair 3 4 (by decide), hpair 4 5 (by decide), hpair 5 6 (by decide),
          hpair 6 0 (by decide),
          hne 2 0 hn02, hne 3 1 hn13, hne 4 2 hn24, hne 5 3 hn35, hne 6 4 hn46, hne 0 5 hn50,
          hne 3 0 hn03, hne 4 1 hn14, hne 5 2 hn25, hne 6 3 hn36, hne 0 4 hn40⟩
      ⟨s, Finset.mem_filter.mpr ⟨validS_mem_box hvs, hvs⟩⟩
    left_inv := fun ⟨s, hs⟩ => by
      apply Subtype.ext; funext i; dsimp
      have hbox : s ∈ boxS n := (Finset.mem_filter.mp hs).1
      have hmem := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hbox) i)
      have h1 := Int.mul_ediv_add_emod (s i) n
      have h2 := Int.emod_nonneg (s i) (by omega : (n : ℤ) ≠ 0)
      have h3 := Int.emod_lt_of_pos (s i) hn0
      have hqge : -(3 : ℤ) ≤ s i / (n : ℤ) := by nlinarith
      have hq1 : ((s i / (n : ℤ) + 3).toNat : ℤ) = s i / (n : ℤ) + 3 := Int.toNat_of_nonneg (by omega)
      have hr1 : ((s i % (n : ℤ)).toNat : ℤ) = s i % (n : ℤ) := Int.toNat_of_nonneg h2
      rw [hq1, hr1]; nlinarith
    right_inv := fun ⟨(q, r), hqr⟩ => by
      apply Subtype.ext; apply Prod.ext <;> funext i <;> apply Fin.ext <;> dsimp
      · rw [mul_comm ((q i : ℤ) - 3) (n : ℤ), Int.mul_add_ediv_left _ _ (by omega : (n : ℤ) ≠ 0),
            Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (r i).isLt), add_zero]
        omega
      · rw [mul_comm ((q i : ℤ) - 3) (n : ℤ), Int.mul_add_emod_self_left,
            Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (r i).isLt)]
        exact Int.toNat_natCast (r i).val }

noncomputable def liftS {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin (n - 1))) : Finset (Fin n) :=
  insert ⟨0, hn⟩ (S.image (fun y : Fin (n - 1) => ⟨y.val + 1, by omega⟩))

lemma liftS_card {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin (n - 1))) :
    (liftS hn S).card = S.card + 1 := by
  rw [liftS, Finset.card_insert_of_notMem]
  · rw [Finset.card_image_of_injective]
    intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
  · simp only [Finset.mem_image, not_exists, not_and]
    intro y _ h; have := congrArg Fin.val h; dsimp at this; omega

lemma liftS_emb0 {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin (n - 1))) (m : Fin 7)
    (hc : (liftS hn S).card = m.val + 1) :
    (liftS hn S).orderEmbOfFin hc ⟨0, Nat.succ_pos _⟩ = ⟨0, hn⟩ := by
  have hmem0 : (⟨0, hn⟩ : Fin n) ∈ liftS hn S := Finset.mem_insert_self _ _
  have hle : (⟨0, hn⟩ : Fin n) ≤ (liftS hn S).orderEmbOfFin hc ⟨0, Nat.succ_pos _⟩ := Nat.zero_le _
  have hge : (liftS hn S).orderEmbOfFin hc ⟨0, Nat.succ_pos _⟩ ≤ ⟨0, hn⟩ := by
    have hrange := Finset.range_orderEmbOfFin (liftS hn S) hc
    have : (⟨0, hn⟩ : Fin n) ∈ Set.range ((liftS hn S).orderEmbOfFin hc) := by rw [hrange]; exact hmem0
    rcases this with ⟨k, hk⟩
    rw [← hk]
    exact ((liftS hn S).orderEmbOfFin hc).monotone (Fin.zero_le k)
  exact le_antisymm hge hle

noncomputable def eraseZeroShift {n : ℕ} (hn : 1 ≤ n) (img : Finset (Fin n)) : Finset (Fin (n - 1)) :=
  (img.erase ⟨0, hn⟩).attach.image (fun ⟨x, hx⟩ =>
    ⟨x.val - 1, by
      have hne : x ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hx).1
      have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hne (Fin.ext h0))
      omega⟩)

lemma liftS_eraseZeroShift {n : ℕ} (hn : 1 ≤ n) (img : Finset (Fin n)) (h0 : (⟨0, hn⟩ : Fin n) ∈ img) :
    liftS hn (eraseZeroShift hn img) = img := by
  ext x
  simp only [liftS, eraseZeroShift, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
             Subtype.exists, Finset.mem_erase]
  constructor
  · rintro (rfl | ⟨y, ⟨z, ⟨hzne, hzimg⟩, hy⟩, hxy⟩)
    · exact h0
    · have hz0 : 0 < z.val := Nat.pos_of_ne_zero (fun h0' => hzne (Fin.ext h0'))
      have h1 := congrArg Fin.val hy; dsimp at h1
      have h2 := congrArg Fin.val hxy; dsimp at h2
      have hxz : x = z := Fin.ext (by omega)
      rwa [hxz]
  · intro hx
    by_cases hx0 : x = ⟨0, hn⟩
    · exact Or.inl hx0
    · right
      have hxp : 0 < x.val := Nat.pos_of_ne_zero (fun h0' => hx0 (Fin.ext h0'))
      exact ⟨⟨x.val - 1, by omega⟩, ⟨x, ⟨hx0, hx⟩, rfl⟩, Fin.ext (by dsimp; omega)⟩

lemma eraseZeroShift_liftS {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin (n - 1))) :
    eraseZeroShift hn (liftS hn S) = S := by
  ext y
  simp only [eraseZeroShift, liftS, Finset.mem_image, Finset.mem_attach, true_and,
             Subtype.exists, Finset.mem_erase, Finset.mem_insert]
  constructor
  · rintro ⟨x, ⟨hxne, rfl | ⟨y', hy'S, rfl⟩⟩, hy⟩
    · exact (hxne rfl).elim
    · have h1 := congrArg Fin.val hy; dsimp at h1
      have hy' : y = y' := Fin.ext (by omega)
      rwa [hy']
  · intro hyS
    refine ⟨⟨y.val + 1, by omega⟩, ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
      Or.inr ⟨y, hyS, rfl⟩⟩, by apply Fin.ext; simp⟩

lemma eraseZeroShift_card {n : ℕ} (hn : 1 ≤ n) (img : Finset (Fin n)) (h0 : (⟨0, hn⟩ : Fin n) ∈ img) :
    (eraseZeroShift hn img).card = img.card - 1 := by
  rw [eraseZeroShift, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_erase_of_mem h0]
  · intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    apply Subtype.ext; apply Fin.ext; dsimp only
    have h1 : a.val - 1 = b.val - 1 := congrArg Fin.val heq
    have ha0 : 0 < a.val := Nat.pos_of_ne_zero (fun h0' => (Finset.mem_erase.mp ha).1 (Fin.ext h0'))
    have hb0 : 0 < b.val := Nat.pos_of_ne_zero (fun h0' => (Finset.mem_erase.mp hb).1 (Fin.ext h0'))
    omega

noncomputable def sigmaToQR {n : ℕ} (hn : 1 ≤ n) :
    (Σ m : Fin 7,
        {p : (Fin 7 → Fin 7) × (Fin 7 → Fin (m.val + 1)) //
          Function.Surjective p.2 ∧ ValidQR p.1 p.2 ⟨0, Nat.succ_pos _⟩} ×
        {S : Finset (Fin (n - 1)) // S.card = m.val}) →
      {p : (Fin 7 → Fin 7) × (Fin 7 → Fin n) // ValidQR p.1 p.2 ⟨0, hn⟩} :=
  fun ⟨m, ⟨(q, rk), _, hqr'⟩, ⟨S, hScard⟩⟩ =>
    have hc : (liftS hn S).card = m.val + 1 := by rw [liftS_card, hScard]
    let emb := (liftS hn S).orderEmbOfFin hc
    have hqr : ValidQR q (emb ∘ rk) ⟨0, hn⟩ := by
      rw [← liftS_emb0 hn S m hc, validQR_comp_orderEmb]
      exact hqr'
    ⟨(q, emb ∘ rk), hqr⟩

lemma sigmaToQR_bijective {n : ℕ} (hn : 1 ≤ n) :
    Function.Bijective (sigmaToQR hn) := by
  constructor
  · rintro ⟨m1, ⟨⟨q1, rk1⟩, hsurj1, hqr1⟩, ⟨S1, hS1⟩⟩ ⟨m2, ⟨⟨q2, rk2⟩, hsurj2, hqr2⟩, ⟨S2, hS2⟩⟩ heq
    have hpair : (q1, (liftS hn S1).orderEmbOfFin (by rw [liftS_card, hS1]) ∘ rk1) =
                 (q2, (liftS hn S2).orderEmbOfFin (by rw [liftS_card, hS2]) ∘ rk2) :=
      congrArg Subtype.val heq
    have hq : q1 = q2 := congrArg Prod.fst hpair
    have hr : (liftS hn S1).orderEmbOfFin (by rw [liftS_card, hS1]) ∘ rk1 =
              (liftS hn S2).orderEmbOfFin (by rw [liftS_card, hS2]) ∘ rk2 :=
      congrArg Prod.snd hpair
    have himg : ∀ (m : Fin 7) (S : Finset (Fin (n - 1))) (hS : S.card = m.val)
        (rk : Fin 7 → Fin (m.val + 1)), Function.Surjective rk →
        Finset.univ.image ((liftS hn S).orderEmbOfFin (by rw [liftS_card, hS]) ∘ rk) = liftS hn S := by
      intro m S hS rk hsurj
      have hc : (liftS hn S).card = m.val + 1 := by rw [liftS_card, hS]
      ext x
      rw [Finset.mem_image]
      constructor
      · rintro ⟨i, _, rfl⟩
        rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (liftS hn S) hc]
        exact Set.mem_range_self _
      · intro hx
        have : x ∈ Set.range ((liftS hn S).orderEmbOfFin hc) := by rw [Finset.range_orderEmbOfFin]; exact hx
        rcases this with ⟨k, rfl⟩
        rcases hsurj k with ⟨i, rfl⟩
        exact ⟨i, Finset.mem_univ _, rfl⟩
    have hlift : liftS hn S1 = liftS hn S2 := by
      rw [← himg m1 S1 hS1 rk1 hsurj1, ← himg m2 S2 hS2 rk2 hsurj2, hr]
    have hS : S1 = S2 := by
      have := congrArg (eraseZeroShift hn) hlift
      rwa [eraseZeroShift_liftS, eraseZeroShift_liftS] at this
    have hm : m1 = m2 := by
      apply Fin.ext; rw [← hS1, ← hS2, hS]
    subst hm; subst hS; subst hq
    have hrk : rk1 = rk2 := by
      funext i
      exact ((liftS hn S1).orderEmbOfFin (by rw [liftS_card, hS1])).injective (congrFun hr i)
    subst hrk
    rfl
  · rintro ⟨⟨q, r⟩, hqr⟩
    let z0 : Fin n := ⟨0, hn⟩
    let img : Finset (Fin n) := Finset.univ.image r
    have h0img : z0 ∈ img := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hqr.2.1⟩
    let S : Finset (Fin (n - 1)) := eraseZeroShift hn img
    have hlift_eq : liftS hn S = img := liftS_eraseZeroShift hn img h0img
    have hcard_pos : 1 ≤ img.card := Finset.one_le_card.mpr ⟨z0, h0img⟩
    have hcard_le : img.card ≤ 7 := by
      calc img.card ≤ (Finset.univ : Finset (Fin 7)).card := Finset.card_image_le
      _ = 7 := by simp
    let m : Fin 7 := ⟨img.card - 1, by omega⟩
    have hScard : S.card = m.val := eraseZeroShift_card hn img h0img
    have hc : (liftS hn S).card = m.val + 1 := by rw [liftS_card, hScard]
    let emb : Fin (m.val + 1) ↪o Fin n := (liftS hn S).orderEmbOfFin hc
    have hmem_range : ∀ i : Fin 7, ∃ k : Fin (m.val + 1), emb k = r i := by
      intro i
      rw [← Set.mem_range, Finset.range_orderEmbOfFin, hlift_eq]
      exact Finset.mem_image_of_mem r (Finset.mem_univ i)
    let rk : Fin 7 → Fin (m.val + 1) := fun i => Classical.choose (hmem_range i)
    have hrk_spec : ∀ i, emb (rk i) = r i := fun i => Classical.choose_spec (hmem_range i)
    have hr_eq : emb ∘ rk = r := funext hrk_spec
    have hsurj : Function.Surjective rk := by
      intro k
      have hkmem : emb k ∈ img := by
        rw [← hlift_eq, ← Finset.mem_coe, ← Finset.range_orderEmbOfFin (liftS hn S) hc]
        exact Set.mem_range_self k
      rcases Finset.mem_image.mp hkmem with ⟨i, _, hi⟩
      exact ⟨i, emb.injective ((hrk_spec i).trans hi)⟩
    have hqr' : ValidQR q rk ⟨0, Nat.succ_pos _⟩ := by
      rw [← validQR_comp_orderEmb emb q rk ⟨0, Nat.succ_pos _⟩, hr_eq, liftS_emb0 hn S m hc]
      exact hqr
    refine ⟨⟨m, ⟨(q, rk), hsurj, hqr'⟩, ⟨S, hScard⟩⟩, ?_⟩
    apply Subtype.ext; apply Prod.ext
    · rfl
    · exact hr_eq

noncomputable def QR_equiv_sigma {n : ℕ} (hn : 1 ≤ n) :
    {p : (Fin 7 → Fin 7) × (Fin 7 → Fin n) // ValidQR p.1 p.2 ⟨0, hn⟩} ≃
      Σ m : Fin 7,
        {p : (Fin 7 → Fin 7) × (Fin 7 → Fin (m.val + 1)) //
          Function.Surjective p.2 ∧ ValidQR p.1 p.2 ⟨0, Nat.succ_pos _⟩} ×
        {S : Finset (Fin (n - 1)) // S.card = m.val} :=
  (Equiv.ofBijective (sigmaToQR hn) (sigmaToQR_bijective hn)).symm

lemma a_eq_sum_choose {n : ℕ} (hn : 1 ≤ n) :
    a n = ∑ m : Fin 7, C_coeff m * (n - 1).choose m.val := by
  classical
  rw [a_eq_validS_card]
  have hcard : (validSFinset n).card =
      Nat.card (Σ m : Fin 7,
        {p : (Fin 7 → Fin 7) × (Fin 7 → Fin (m.val + 1)) //
          Function.Surjective p.2 ∧ ValidQR p.1 p.2 ⟨0, Nat.succ_pos _⟩} ×
        {S : Finset (Fin (n - 1)) // S.card = m.val}) := by
    rw [← Fintype.card_coe (validSFinset n), ← Nat.card_eq_fintype_card,
        Nat.card_congr ((validS_equiv_QR hn).trans (QR_equiv_sigma hn))]
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, C_coeff]
  congr 1
  have hpow : (Finset.univ.filter fun S : Finset (Fin (n - 1)) => S.card = m.val) =
      Finset.powersetCard m.val Finset.univ := by
    ext S; simp [Finset.mem_powersetCard]
  rw [Fintype.card_subtype, hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### Part 3: Fast exact evaluation for `n = 1..7` via `decide +kernel` -/

def intervalCardMinus2 (lo hi f1 f2 : ℕ) : ℕ :=
  if hi < lo then 0
  else
    let c := hi + 1 - lo
    let d1 := if lo ≤ f1 && f1 ≤ hi then 1 else 0
    let d2 := if lo ≤ f2 && f2 ≤ hi && f2 != f1 then 1 else 0
    c - d1 - d2

def sumIccNat (lo hi : ℕ) (f : ℕ → ℕ) : ℕ :=
  if hi < lo then 0
  else
    let rec go : ℕ → ℕ → ℕ → ℕ
      | 0, _, acc => acc
      | k + 1, cur, acc => go k (cur + 1) (acc + f cur)
    go (hi + 1 - lo) lo 0

def fast7Nat (t : ℕ) : ℕ :=
  let z := 3 * t
  sumIccNat t (5 * t) fun u2 =>
    if u2 == z then 0
    else
      let lo1 := max (2 * t) (u2 - t)
      let hi1 := min (4 * t) (u2 + t)
      sumIccNat (u2 - t) (u2 + t) fun u3 =>
        if u3 == z then 0
        else
          let lo4 := max 0 (u3 - t)
          let hi4 := min (6 * t) (u3 + t)
          sumIccNat lo4 hi4 fun u4 =>
            if u4 == z || u4 == u2 then 0
            else
              let L := intervalCardMinus2 lo1 hi1 u3 u4
              if L == 0 then 0
              else
                let lo5 := max t (u4 - t)
                let hi5 := min (5 * t) (u4 + t)
                let R := sumIccNat lo5 hi5 fun u5 =>
                  if u5 == z || u5 == u2 || u5 == u3 then 0
                  else intervalCardMinus2 (max (2 * t) (u5 - t)) (min (4 * t) (u5 + t)) u3 u4
                L * R

lemma sumIccNat_go_eq (f : ℕ → ℕ) :
    ∀ len cur acc, sumIccNat.go f len cur acc = acc + ∑ i ∈ Finset.Ico cur (cur + len), f i
  | 0, cur, acc => by simp [sumIccNat.go]
  | k + 1, cur, acc => by
    simp only [sumIccNat.go]
    rw [sumIccNat_go_eq f k (cur + 1) (acc + f cur)]
    have hsplit : Finset.Ico cur (cur + (k + 1)) = insert cur (Finset.Ico (cur + 1) (cur + 1 + k)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    ring

lemma sumIccNat_eq_sum (lo hi : ℕ) (f : ℕ → ℕ) :
    sumIccNat lo hi f = ∑ i ∈ Finset.Icc lo hi, f i := by
  unfold sumIccNat
  split_ifs with h
  · rw [Finset.Icc_eq_empty (by omega)]; simp
  · rw [sumIccNat_go_eq, zero_add]
    have heq : Finset.Ico lo (lo + (hi + 1 - lo)) = Finset.Icc lo hi := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [heq]

lemma intervalCardMinus2_eq (lo hi f1 f2 : ℕ) :
    intervalCardMinus2 lo hi f1 f2 =
      ((Finset.Icc lo hi).filter (fun u => u ≠ f1 ∧ u ≠ f2)).card := by
  unfold intervalCardMinus2
  by_cases h : hi < lo
  · rw [if_pos h, Finset.Icc_eq_empty (by omega)]; simp
  · rw [if_neg h]
    have hsub : ((Finset.Icc lo hi).filter (fun u => u ≠ f1 ∧ u ≠ f2)) =
        ((Finset.Icc lo hi).erase f1).erase f2 := by
      ext u; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [hsub]
    have hcard0 : (Finset.Icc lo hi).card = hi + 1 - lo := Nat.card_Icc lo hi
    dsimp only
    by_cases h1 : lo ≤ f1 ∧ f1 ≤ hi
    · have hf1 : f1 ∈ Finset.Icc lo hi := Finset.mem_Icc.mpr h1
      have hcard1 : ((Finset.Icc lo hi).erase f1).card = (Finset.Icc lo hi).card - 1 :=
        Finset.card_erase_of_mem hf1
      have hb1 : (decide (lo ≤ f1) && decide (f1 ≤ hi)) = true := by simp [h1.1, h1.2]
      rw [if_pos hb1]
      by_cases h2 : lo ≤ f2 ∧ f2 ≤ hi ∧ f2 ≠ f1
      · have hf2 : f2 ∈ (Finset.Icc lo hi).erase f1 :=
          Finset.mem_erase.mpr ⟨h2.2.2, Finset.mem_Icc.mpr ⟨h2.1, h2.2.1⟩⟩
        have hb2 : (decide (lo ≤ f2) && decide (f2 ≤ hi) && (f2 != f1)) = true := by
          simp [h2.1, h2.2.1, h2.2.2]
        rw [if_pos hb2, Finset.card_erase_of_mem hf2, hcard1, hcard0]
      · have hf2 : f2 ∉ (Finset.Icc lo hi).erase f1 := by
          simp only [Finset.mem_erase, Finset.mem_Icc]; omega
        have hb2 : (decide (lo ≤ f2) && decide (f2 ≤ hi) && (f2 != f1)) = false := by
          cases hb : (decide (lo ≤ f2) && decide (f2 ≤ hi) && (f2 != f1))
          · rfl
          · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hb; omega
        rw [if_neg (by simp [hb2]), Finset.erase_eq_of_notMem hf2, hcard1, hcard0]; omega
    · have hf1 : f1 ∉ Finset.Icc lo hi := by simp only [Finset.mem_Icc]; omega
      rw [Finset.erase_eq_of_notMem hf1]
      have hb1 : (decide (lo ≤ f1) && decide (f1 ≤ hi)) = false := by
        cases hb : (decide (lo ≤ f1) && decide (f1 ≤ hi))
        · rfl
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb; omega
      rw [if_neg (by simp [hb1])]
      by_cases h2 : lo ≤ f2 ∧ f2 ≤ hi
      · have hne21 : f2 ≠ f1 := fun heq => h1 (by subst heq; exact h2)
        have hf2 : f2 ∈ Finset.Icc lo hi := Finset.mem_Icc.mpr h2
        have hb2 : (decide (lo ≤ f2) && decide (f2 ≤ hi) && (f2 != f1)) = true := by
          simp [h2.1, h2.2, hne21]
        rw [if_pos hb2, Finset.card_erase_of_mem hf2, hcard0]; omega
      · have hf2 : f2 ∉ Finset.Icc lo hi := by simp only [Finset.mem_Icc]; omega
        have hb2 : (decide (lo ≤ f2) && decide (f2 ≤ hi) && (f2 != f1)) = false := by
          cases hb : (decide (lo ≤ f2) && decide (f2 ≤ hi) && (f2 != f1))
          · rfl
          · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hb; omega
        rw [if_neg (by simp [hb2]), Finset.erase_eq_of_notMem hf2, hcard0]; omega

def mkS (z u1 u2 u3 u4 u5 u6 : ℕ) : Fin 7 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (u1 : ℤ) - z
  | ⟨2, _⟩ => (u2 : ℤ) - z
  | ⟨3, _⟩ => (u3 : ℤ) - z
  | ⟨4, _⟩ => (u4 : ℤ) - z
  | ⟨5, _⟩ => (u5 : ℤ) - z
  | ⟨6, _⟩ => (u6 : ℤ) - z

lemma mkS_validS (t u1 u2 u3 u4 u5 u6 : ℕ)
    (hu2a : t ≤ u2) (hu2b : u2 ≤ 5 * t) (hu2z : u2 ≠ 3 * t)
    (hu3a : u2 - t ≤ u3) (hu3b : u3 ≤ u2 + t) (hu3z : u3 ≠ 3 * t)
    (hu4a : u3 - t ≤ u4) (hu4b : u4 ≤ u3 + t) (hu4z : u4 ≠ 3 * t) (hu42 : u4 ≠ u2)
    (hu1a1 : 2 * t ≤ u1) (hu1a2 : u2 - t ≤ u1) (hu1b1 : u1 ≤ 4 * t) (hu1b2 : u1 ≤ u2 + t)
    (hu13 : u1 ≠ u3) (hu14 : u1 ≠ u4)
    (hu5a1 : t ≤ u5) (hu5a2 : u4 - t ≤ u5) (_hu5b1 : u5 ≤ 5 * t) (hu5b2 : u5 ≤ u4 + t)
    (hu5z : u5 ≠ 3 * t) (hu52 : u5 ≠ u2) (hu53 : u5 ≠ u3)
    (hu6a1 : 2 * t ≤ u6) (hu6a2 : u5 - t ≤ u6) (hu6b1 : u6 ≤ 4 * t) (hu6b2 : u6 ≤ u5 + t)
    (hu63 : u6 ≠ u3) (hu64 : u6 ≠ u4) :
    ValidS t (mkS (3 * t) u1 u2 u3 u4 u5 u6) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (try rw [abs_le]); dsimp [mkS]; omega

lemma mkS_toNat (z u1 u2 u3 u4 u5 u6 : ℕ) :
    let s := mkS z u1 u2 u3 u4 u5 u6
    ((s 2 + z).toNat, (s 3 + z).toNat, (s 4 + z).toNat,
     (s 1 + z).toNat, (s 5 + z).toNat, (s 6 + z).toNat) = (u2, u3, u4, u1, u5, u6) := by
  dsimp [mkS]
  simp only [Prod.mk.injEq]
  omega

lemma sum_filter_ne_ite {α : Type} (s : Finset α) (p : α → Bool) (f : α → ℕ) :
    (∑ a ∈ s, if p a = true then 0 else f a) = ∑ a ∈ s.filter (fun a => p a = false), f a := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases p a <;> simp

lemma a_eq_fast7Nat (t : ℕ) : a t = fast7Nat t := by
  rw [a_eq_validS_card]
  -- Map validSFinset t bijectively to shifted Nat 6-tuples (u2, u3, u4, u1, u5, u6)
  let z := 3 * t
  let U2 := (Finset.Icc t (5 * t)).filter (· ≠ z)
  let U3 (u2 : ℕ) := (Finset.Icc (u2 - t) (u2 + t)).filter (· ≠ z)
  let U4 (u2 u3 : ℕ) := (Finset.Icc (max 0 (u3 - t)) (min (6 * t) (u3 + t))).filter (fun u4 => u4 ≠ z ∧ u4 ≠ u2)
  let U1 (u2 u3 u4 : ℕ) := (Finset.Icc (max (2 * t) (u2 - t)) (min (4 * t) (u2 + t))).filter (fun u1 => u1 ≠ u3 ∧ u1 ≠ u4)
  let U5 (u2 u3 u4 : ℕ) := (Finset.Icc (max t (u4 - t)) (min (5 * t) (u4 + t))).filter (fun u5 => u5 ≠ z ∧ u5 ≠ u2 ∧ u5 ≠ u3)
  let U6 (u3 u4 u5 : ℕ) := (Finset.Icc (max (2 * t) (u5 - t)) (min (4 * t) (u5 + t))).filter (fun u6 => u6 ≠ u3 ∧ u6 ≠ u4)
  have hfast : fast7Nat t =
      ∑ u2 ∈ U2, ∑ u3 ∈ U3 u2, ∑ u4 ∈ U4 u2 u3,
        (U1 u2 u3 u4).card * ∑ u5 ∈ U5 u2 u3 u4, (U6 u3 u4 u5).card := by
    unfold fast7Nat
    simp only [sumIccNat_eq_sum]
    rw [sum_filter_ne_ite]
    refine Finset.sum_congr (by ext x; simp [U2, z]) fun u2 _ => ?_
    rw [sum_filter_ne_ite]
    refine Finset.sum_congr (by ext x; simp [U3, z]) fun u3 _ => ?_
    rw [sum_filter_ne_ite]
    refine Finset.sum_congr (by ext x; simp [U4, z, Bool.or_eq_false_iff]) fun u4 _ => ?_
    simp only [intervalCardMinus2_eq]
    by_cases hL : (U1 u2 u3 u4).card = 0
    · simp [U1, hL]
    · have hLf : ((U1 u2 u3 u4).card == 0) = false := beq_false_of_ne hL
      change (if ((U1 u2 u3 u4).card == 0) = true then 0 else
        (U1 u2 u3 u4).card * ∑ u5 ∈ Finset.Icc (max t (u4 - t)) (min (5 * t) (u4 + t)),
          if (u5 == z || u5 == u2 || u5 == u3) = true then 0 else (U6 u3 u4 u5).card) =
        (U1 u2 u3 u4).card * ∑ u5 ∈ U5 u2 u3 u4, (U6 u3 u4 u5).card
      rw [hLf, if_neg (by simp)]
      congr 1
      rw [sum_filter_ne_ite]
      refine Finset.sum_congr (by ext x; simp [U5, z, Bool.or_eq_false_iff, and_assoc]) fun _ _ => rfl
  rw [hfast]
  -- Rewrite RHS as card of a Finset of 6-tuples
  let Tset : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
    U2.biUnion fun u2 => (U3 u2).biUnion fun u3 => (U4 u2 u3).biUnion fun u4 =>
      (U1 u2 u3 u4).biUnion fun u1 => (U5 u2 u3 u4).biUnion fun u5 =>
        (U6 u3 u4 u5).image fun u6 => (u2, u3, u4, u1, u5, u6)
  have hTcard : Tset.card =
      ∑ u2 ∈ U2, ∑ u3 ∈ U3 u2, ∑ u4 ∈ U4 u2 u3,
        (U1 u2 u3 u4).card * ∑ u5 ∈ U5 u2 u3 u4, (U6 u3 u4 u5).card := by
    simp only [Tset]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u2 _ => ?_
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u3 _ => ?_
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun u4 _ => ?_
          rw [Finset.card_biUnion]
          · have hinner : ∀ u1 ∈ U1 u2 u3 u4,
                ((U5 u2 u3 u4).biUnion fun u5 =>
                  (U6 u3 u4 u5).image fun u6 => (u2, u3, u4, u1, u5, u6)).card =
                ∑ u5 ∈ U5 u2 u3 u4, (U6 u3 u4 u5).card := by
              intro u1 _
              rw [Finset.card_biUnion]
              · refine Finset.sum_congr rfl fun u5 _ => ?_
                rw [Finset.card_image_of_injective]
                intro a b h; injection h with _ h; injection h with _ h; injection h with _ h; injection h with _ h; injection h
              · intro a _ b _ hab; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p ha hb
                simp only [Finset.mem_image] at ha hb
                rcases ha with ⟨_, _, rfl⟩; rcases hb with ⟨_, _, h⟩
                injection h with _ h; injection h with _ h; injection h with _ h; injection h with _ h; injection h with h5 _
                exact hab h5.symm
            rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
          · intro a _ b _ hab; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p ha hb
            simp only [Finset.mem_biUnion, Finset.mem_image] at ha hb
            rcases ha with ⟨_, _, _, _, rfl⟩; rcases hb with ⟨_, _, _, _, h⟩
            injection h with _ h; injection h with _ h; injection h with _ h; injection h with h1 _
            exact hab h1.symm
        · intro a _ b _ hab; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p ha hb
          simp only [Finset.mem_biUnion, Finset.mem_image] at ha hb
          rcases ha with ⟨_, _, _, _, _, _, rfl⟩; rcases hb with ⟨_, _, _, _, _, _, h⟩
          injection h with _ h; injection h with _ h; injection h with h4 _
          exact hab h4.symm
      · intro a _ b _ hab; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p ha hb
        simp only [Finset.mem_biUnion, Finset.mem_image] at ha hb
        rcases ha with ⟨_, _, _, _, _, _, _, _, rfl⟩; rcases hb with ⟨_, _, _, _, _, _, _, _, h⟩
        injection h with _ h; injection h with h3 _
        exact hab h3.symm
    · intro a _ b _ hab; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p ha hb
      simp only [Finset.mem_biUnion, Finset.mem_image] at ha hb
      rcases ha with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩; rcases hb with ⟨_, _, _, _, _, _, _, _, _, _, h⟩
      injection h with h2 _
      exact hab h2.symm
  rw [← hTcard]
  -- Bijection between validSFinset t and Tset via u_i = (s i + 3*t).toNat
  refine Finset.card_bij
    (fun s _ => ((s 2 + z).toNat, (s 3 + z).toNat, (s 4 + z).toNat,
                 (s 1 + z).toNat, (s 5 + z).toNat, (s 6 + z).toNat))
    ?_ ?_ ?_
  · intro s hs
    have hbox := (Finset.mem_filter.mp hs).1
    have hvs := (Finset.mem_filter.mp hs).2
    rcases hvs with ⟨h0, h01, h12, h23, h34, h45, h56, h60,
      hn02, hn13, hn24, hn35, hn46, hn50, hn03, hn14, hn25, hn36, hn40⟩
    rw [abs_le] at h01 h12 h23 h34 h45 h56 h60
    simp only [Tset, Finset.mem_biUnion, Finset.mem_image, U2, U3, U4, U1, U5, U6, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨(s 2 + z).toNat, ⟨⟨by omega, by omega⟩, by omega⟩,
            (s 3 + z).toNat, ⟨⟨by omega, by omega⟩, by omega⟩,
            (s 4 + z).toNat, ⟨⟨by omega, by omega⟩, by omega, by omega⟩,
            (s 1 + z).toNat, ⟨⟨by omega, by omega⟩, by omega, by omega⟩,
            (s 5 + z).toNat, ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩,
            (s 6 + z).toNat, ⟨⟨by omega, by omega⟩, by omega, by omega⟩, rfl⟩
  · intro s1 hs1 s2 hs2 heq
    have hb1 := (Finset.mem_filter.mp hs1).1
    have hb2 := (Finset.mem_filter.mp hs2).1
    have h01 := (Finset.mem_filter.mp hs1).2.1
    have h02 := (Finset.mem_filter.mp hs2).2.1
    have hi1 : ∀ i, -(z : ℤ) ≤ s1 i := fun i => by
      have := (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hb1) i)).1; dsimp [z]; omega
    have hi2 : ∀ i, -(z : ℤ) ≤ s2 i := fun i => by
      have := (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hb2) i)).1; dsimp [z]; omega
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨e2, e3, e4, e1, e5, e6⟩
    have h1 := hi1 1; have h2 := hi1 2; have h3 := hi1 3; have h4 := hi1 4; have h5 := hi1 5; have h6 := hi1 6
    have k1 := hi2 1; have k2 := hi2 2; have k3 := hi2 3; have k4 := hi2 4; have k5 := hi2 5; have k6 := hi2 6
    funext i; fin_cases i <;> dsimp <;> omega
  · intro p hp
    simp only [Tset, Finset.mem_biUnion, Finset.mem_image, U2, U3, U4, U1, U5, U6, Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨u2, ⟨⟨hu2a, hu2b⟩, hu2z⟩, u3, ⟨⟨hu3a, hu3b⟩, hu3z⟩,
      u4, ⟨⟨hu4a, hu4b⟩, hu4z, hu42⟩, u1, ⟨⟨hu1a, hu1b⟩, hu13, hu14⟩,
      u5, ⟨⟨hu5a, hu5b⟩, hu5z, hu52, hu53⟩, u6, ⟨⟨hu6a, hu6b⟩, hu63, hu64⟩, rfl⟩
    have hu4a' : u3 - t ≤ u4 := le_trans (le_max_right _ _) hu4a
    have hu4b' : u4 ≤ u3 + t := le_trans hu4b (min_le_right _ _)
    have hu1a1 : 2 * t ≤ u1 := le_trans (le_max_left _ _) hu1a
    have hu1a2 : u2 - t ≤ u1 := le_trans (le_max_right _ _) hu1a
    have hu1b1 : u1 ≤ 4 * t := le_trans hu1b (min_le_left _ _)
    have hu1b2 : u1 ≤ u2 + t := le_trans hu1b (min_le_right _ _)
    have hu5a1 : t ≤ u5 := le_trans (le_max_left _ _) hu5a
    have hu5a2 : u4 - t ≤ u5 := le_trans (le_max_right _ _) hu5a
    have hu5b1 : u5 ≤ 5 * t := le_trans hu5b (min_le_left _ _)
    have hu5b2 : u5 ≤ u4 + t := le_trans hu5b (min_le_right _ _)
    have hu6a1 : 2 * t ≤ u6 := le_trans (le_max_left _ _) hu6a
    have hu6a2 : u5 - t ≤ u6 := le_trans (le_max_right _ _) hu6a
    have hu6b1 : u6 ≤ 4 * t := le_trans hu6b (min_le_left _ _)
    have hu6b2 : u6 ≤ u5 + t := le_trans hu6b (min_le_right _ _)
    have hvs : ValidS t (mkS (3 * t) u1 u2 u3 u4 u5 u6) :=
      mkS_validS t u1 u2 u3 u4 u5 u6 hu2a hu2b hu2z hu3a hu3b hu3z hu4a' hu4b' hu4z hu42
        hu1a1 hu1a2 hu1b1 hu1b2 hu13 hu14 hu5a1 hu5a2 hu5b1 hu5b2 hu5z hu52 hu53
        hu6a1 hu6a2 hu6b1 hu6b2 hu63 hu64
    exact ⟨mkS (3 * t) u1 u2 u3 u4 u5 u6, Finset.mem_filter.mpr ⟨validS_mem_box hvs, hvs⟩,
      mkS_toNat (3 * t) u1 u2 u3 u4 u5 u6⟩

theorem fast7_vals :
    fast7Nat 1 = 0 ∧ fast7Nat 2 = 594 ∧ fast7Nat 3 = 9898 ∧ fast7Nat 4 = 67852 ∧
    fast7Nat 5 = 293464 ∧ fast7Nat 6 = 955602 ∧ fast7Nat 7 = 2567334 := by
  decide +kernel

/-! ### Part 4: Polynomial, G.F., and recurrence -/

lemma choose_nat_rat (n : ℕ) (hn : 1 ≤ n) :
    (((n - 1).choose 0 : ℕ) : ℚ) = 1 ∧
    (((n - 1).choose 1 : ℕ) : ℚ) = (n : ℚ) - 1 ∧
    (((n - 1).choose 2 : ℕ) : ℚ) = ((n : ℚ) - 1) * ((n : ℚ) - 2) / 2 ∧
    (((n - 1).choose 3 : ℕ) : ℚ) = ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) / 6 ∧
    (((n - 1).choose 4 : ℕ) : ℚ) = ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) / 24 ∧
    (((n - 1).choose 5 : ℕ) : ℚ) = ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5) / 120 ∧
    (((n - 1).choose 6 : ℕ) : ℚ) = ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5) * ((n : ℚ) - 6) / 720 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · have hmul : (m.choose 2 : ℕ) * 2 = m * (m - 1) := by rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd
    cases m with
    | zero => simp
    | succ m' =>
      have hq : ((Nat.choose (m' + 1) 2 : ℕ) : ℚ) * 2 = ((m' + 1 : ℕ) : ℚ) * (m' : ℚ) := by
        exact_mod_cast (by simpa using hmul : (m' + 1).choose 2 * 2 = (m' + 1) * m')
      push_cast at hq ⊢; linarith
  · have hmul : m.choose 3 * 6 = m.descFactorial 3 := by
      have := Nat.descFactorial_eq_factorial_mul_choose m 3
      simpa [Nat.factorial] using (mul_comm (m.choose 3) 6).trans this.symm
    have hdf : (m.descFactorial 3 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) := by
      cases m with
      | zero => simp
      | succ m1 => cases m1 with
        | zero => simp
        | succ m2 => simp [Nat.descFactorial_succ]; ring
    have hq : (m.choose 3 : ℚ) * 6 = (m.descFactorial 3 : ℚ) := by exact_mod_cast hmul
    rw [hdf] at hq; linarith
  · have hmul : m.choose 4 * 24 = m.descFactorial 4 := by
      have := Nat.descFactorial_eq_factorial_mul_choose m 4
      simpa [Nat.factorial] using (mul_comm (m.choose 4) 24).trans this.symm
    have hdf : (m.descFactorial 4 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) * ((m : ℚ) - 3) := by
      cases m with
      | zero => simp
      | succ m1 => cases m1 with
        | zero => simp
        | succ m2 => cases m2 with
          | zero => simp
          | succ m3 => simp [Nat.descFactorial_succ]; ring
    have hq : (m.choose 4 : ℚ) * 24 = (m.descFactorial 4 : ℚ) := by exact_mod_cast hmul
    rw [hdf] at hq; linarith
  · have hmul : m.choose 5 * 120 = m.descFactorial 5 := by
      have := Nat.descFactorial_eq_factorial_mul_choose m 5
      simpa [Nat.factorial] using (mul_comm (m.choose 5) 120).trans this.symm
    have hdf : (m.descFactorial 5 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) * ((m : ℚ) - 3) * ((m : ℚ) - 4) := by
      cases m with
      | zero => simp
      | succ m1 => cases m1 with
        | zero => simp
        | succ m2 => cases m2 with
          | zero => simp
          | succ m3 => cases m3 with
            | zero => simp
            | succ m4 => simp [Nat.descFactorial_succ]; ring
    have hq : (m.choose 5 : ℚ) * 120 = (m.descFactorial 5 : ℚ) := by exact_mod_cast hmul
    rw [hdf] at hq; linarith
  · have hmul : m.choose 6 * 720 = m.descFactorial 6 := by
      have := Nat.descFactorial_eq_factorial_mul_choose m 6
      simpa [Nat.factorial] using (mul_comm (m.choose 6) 720).trans this.symm
    have hdf : (m.descFactorial 6 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) * ((m : ℚ) - 3) * ((m : ℚ) - 4) * ((m : ℚ) - 5) := by
      cases m with
      | zero => simp
      | succ m1 => cases m1 with
        | zero => simp
        | succ m2 => cases m2 with
          | zero => simp
          | succ m3 => cases m3 with
            | zero => simp
            | succ m4 => cases m4 with
              | zero => simp
              | succ m5 => simp [Nat.descFactorial_succ]; ring
    have hq : (m.choose 6 : ℚ) * 720 = (m.descFactorial 6 : ℚ) := by exact_mod_cast hmul
    rw [hdf] at hq; linarith

lemma C_coeff_vals :
    C_coeff 0 = 0 ∧ C_coeff 1 = 594 ∧ C_coeff 2 = 8710 ∧ C_coeff 3 = 39940 ∧
    C_coeff 4 = 79068 ∧ C_coeff 5 = 70792 ∧ C_coeff 6 = 23548 := by
  have h1 := (a_eq_sum_choose (n := 1) (by omega)).symm.trans ((a_eq_fast7Nat 1).trans fast7_vals.1)
  have h2 := (a_eq_sum_choose (n := 2) (by omega)).symm.trans ((a_eq_fast7Nat 2).trans fast7_vals.2.1)
  have h3 := (a_eq_sum_choose (n := 3) (by omega)).symm.trans ((a_eq_fast7Nat 3).trans fast7_vals.2.2.1)
  have h4 := (a_eq_sum_choose (n := 4) (by omega)).symm.trans ((a_eq_fast7Nat 4).trans fast7_vals.2.2.2.1)
  have h5 := (a_eq_sum_choose (n := 5) (by omega)).symm.trans ((a_eq_fast7Nat 5).trans fast7_vals.2.2.2.2.1)
  have h6 := (a_eq_sum_choose (n := 6) (by omega)).symm.trans ((a_eq_fast7Nat 6).trans fast7_vals.2.2.2.2.2.1)
  have h7 := (a_eq_sum_choose (n := 7) (by omega)).symm.trans ((a_eq_fast7Nat 7).trans fast7_vals.2.2.2.2.2.2)
  rw [Fin.sum_univ_seven] at h1 h2 h3 h4 h5 h6 h7
  norm_num [Nat.choose] at h1 h2 h3 h4 h5 h6 h7
  omega

theorem poly_identity :
    ∀ n : ℕ, 1 ≤ n →
      (a n : ℚ) = 5887 / 180 * n ^ 6 - 5813 / 60 * n ^ 5 + 6083 / 36 * n ^ 4 -
        2191 / 12 * n ^ 3 + 9119 / 90 * n ^ 2 - 353 / 15 * n := by
  intro n hn
  have hsum := a_eq_sum_choose hn
  rw [Fin.sum_univ_seven] at hsum
  have hC := C_coeff_vals
  have hq : (a n : ℚ) =
      (C_coeff 0 : ℚ) * ((n - 1).choose 0 : ℕ) + (C_coeff 1 : ℚ) * ((n - 1).choose 1 : ℕ) +
      (C_coeff 2 : ℚ) * ((n - 1).choose 2 : ℕ) + (C_coeff 3 : ℚ) * ((n - 1).choose 3 : ℕ) +
      (C_coeff 4 : ℚ) * ((n - 1).choose 4 : ℕ) + (C_coeff 5 : ℚ) * ((n - 1).choose 5 : ℕ) +
      (C_coeff 6 : ℚ) * ((n - 1).choose 6 : ℕ) := by
    exact_mod_cast hsum
  have hch := choose_nat_rat n hn
  rw [hq, hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.1, hC.2.2.2.2.2.2,
      hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2.1, hch.2.2.2.2.2.1, hch.2.2.2.2.2.2]
  push_cast
  ring

theorem recurrence_identity :
    ∀ n : ℕ, 7 < n →
      (a n : ℤ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) -
        35 * a (n - 4) + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7) := by
  intro n hn
  have h0 := poly_identity n (by omega)
  have h1 := poly_identity (n - 1) (by omega)
  have h2 := poly_identity (n - 2) (by omega)
  have h3 := poly_identity (n - 3) (by omega)
  have h4 := poly_identity (n - 4) (by omega)
  have h5 := poly_identity (n - 5) (by omega)
  have h6 := poly_identity (n - 6) (by omega)
  have h7 := poly_identity (n - 7) (by omega)
  have c1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have c2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  have c3 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
  have c4 : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := by rw [Nat.cast_sub (by omega)]; simp
  have c5 : ((n - 5 : ℕ) : ℚ) = (n : ℚ) - 5 := by rw [Nat.cast_sub (by omega)]; simp
  have c6 : ((n - 6 : ℕ) : ℚ) = (n : ℚ) - 6 := by rw [Nat.cast_sub (by omega)]; simp
  have c7 : ((n - 7 : ℕ) : ℚ) = (n : ℚ) - 7 := by rw [Nat.cast_sub (by omega)]; simp
  rw [c1] at h1; rw [c2] at h2; rw [c3] at h3; rw [c4] at h4
  rw [c5] at h5; rw [c6] at h6; rw [c7] at h7
  have hq : (a n : ℚ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) -
      35 * a (n - 4) + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7) := by
    rw [h0, h1, h2, h3, h4, h5, h6, h7]; ring
  exact_mod_cast hq

theorem gf_identity :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) * (1 - X) ^ 7 =
      2 * X ^ 2 * (297 + 2870 * X + 5520 * X ^ 2 + 2784 * X ^ 3 + 303 * X ^ 4) := by
  let F : PowerSeries ℤ := PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)
  change F * (1 - X) ^ 7 = 2 * X ^ 2 * (297 + 2870 * X + 5520 * X ^ 2 + 2784 * X ^ 3 + 303 * X ^ 4)
  have hexp : F * (1 - X) ^ 7 =
      F - PowerSeries.C 7 * (X * F) + PowerSeries.C 21 * (X ^ 2 * F) -
      PowerSeries.C 35 * (X ^ 3 * F) + PowerSeries.C 35 * (X ^ 4 * F) -
      PowerSeries.C 21 * (X ^ 5 * F) + PowerSeries.C 7 * (X ^ 6 * F) - X ^ 7 * F := by
    simp only [map_ofNat]; ring
  have hrhs : 2 * X ^ 2 * (297 + 2870 * X + 5520 * X ^ 2 + 2784 * X ^ 3 + 303 * X ^ 4 : PowerSeries ℤ) =
      PowerSeries.C 594 * X ^ 2 + PowerSeries.C 5740 * X ^ 3 + PowerSeries.C 11040 * X ^ 4 +
      PowerSeries.C 5568 * X ^ 5 + PowerSeries.C 606 * X ^ 6 := by
    simp only [map_ofNat]; ring
  rw [hexp, hrhs]
  have ha1 : a 1 = 0 := (a_eq_fast7Nat 1).trans fast7_vals.1
  have ha2 : a 2 = 594 := (a_eq_fast7Nat 2).trans fast7_vals.2.1
  have ha3 : a 3 = 9898 := (a_eq_fast7Nat 3).trans fast7_vals.2.2.1
  have ha4 : a 4 = 67852 := (a_eq_fast7Nat 4).trans fast7_vals.2.2.2.1
  have ha5 : a 5 = 293464 := (a_eq_fast7Nat 5).trans fast7_vals.2.2.2.2.1
  have ha6 : a 6 = 955602 := (a_eq_fast7Nat 6).trans fast7_vals.2.2.2.2.2.1
  have ha7 : a 7 = 2567334 := (a_eq_fast7Nat 7).trans fast7_vals.2.2.2.2.2.2
  ext k
  have hX1 : PowerSeries.coeff k (X * F) = if 1 ≤ k then PowerSeries.coeff (k - 1) F else 0 := by
    simpa [pow_one] using PowerSeries.coeff_X_pow_mul' F 1 k
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
             PowerSeries.coeff_X_pow_mul', hX1]
  by_cases hk : k < 8
  · interval_cases k <;> simp [F, ha1, ha2, ha3, ha4, ha5, ha6, ha7]
  · have hrec := recurrence_identity k (by omega)
    have hge : 1 ≤ k ∧ 2 ≤ k ∧ 3 ≤ k ∧ 4 ≤ k ∧ 5 ≤ k ∧ 6 ≤ k ∧ 7 ≤ k := by omega
    have hne : k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 4 ∧ k ≠ 5 ∧ k ≠ 6 := by omega
    have hne0 : k ≠ 0 ∧ k - 1 ≠ 0 ∧ k - 2 ≠ 0 ∧ k - 3 ≠ 0 ∧ k - 4 ≠ 0 ∧ k - 5 ≠ 0 ∧ k - 6 ≠ 0 ∧ k - 7 ≠ 0 := by omega
    simp only [hge.1, hge.2.1, hge.2.2.1, hge.2.2.2.1, hge.2.2.2.2.1, hge.2.2.2.2.2.1, hge.2.2.2.2.2.2,
               hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2, ↓reduceIte,
               F, PowerSeries.coeff_mk, hne0.1, hne0.2.1, hne0.2.2.1, hne0.2.2.2.1,
               hne0.2.2.2.2.1, hne0.2.2.2.2.2.1, hne0.2.2.2.2.2.2.1, hne0.2.2.2.2.2.2.2]
    omega

end A200434Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a200434.main :=
  ⟨A200434Proof.poly_identity, A200434Proof.gf_identity, A200434Proof.recurrence_identity⟩
