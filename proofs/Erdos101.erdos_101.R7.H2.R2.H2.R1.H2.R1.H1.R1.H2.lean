import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# A three-cut capture lemma for a linear family of windows

Let `X` be a finite set of reals and `E` a family of "windows" `x₁ < y < z < x₂` on `X`
in which any two windows share at most one point (a linear family).  If `|E| ≥ δ n²` with
`|X| ≤ n`, then there are cuts `a < b < c` such that at least `δ⁴/20000 · n²` of the windows
satisfy `x₁ < a ≤ y < b ≤ z < c ≤ x₂`.

The proof has three ingredients, all counting on the finite set `X`:

* the gap `gap X u v = #{t ∈ X | u < t ≤ v}` is strictly increasing in `v` on `X`, so for
  fixed `u` at most `g - 1` points `v` of `X` above `u` have `gap X u v < g` (`fibre_le`);
* linearity makes `e ↦ (e.1, y e)`, `e ↦ (y e, z e)` and `e ↦ (z e, e.2)` injective on `E`,
  so each of the three classes of windows with a gap below `g` has at most `|X| · g` members
  (`bad_le`).  Hence at least `|E| - 3|X|g` windows have all three gaps at least `g`;
* double counting the pairs `(cut triple, window)`: a good window with gaps `g₁, g₂, g₃` is
  captured by exactly `g₁g₂g₃ ≥ g³` of the `|X|³` cut triples, so some triple captures at
  least `|E'| g³ / |X|³` windows.

With `g = ⌈δ|X|/24⌉` this gives the stated constant.
-/

open Finset

namespace DLH

noncomputable def gap (X : Finset ℝ) (u v : ℝ) : ℕ := (X.filter (fun t => u < t ∧ t ≤ v)).card

lemma gap_pos {X : Finset ℝ} {u v : ℝ} (hv : v ∈ X) (h : u < v) : 0 < gap X u v := by
  apply Finset.card_pos.mpr
  exact ⟨v, Finset.mem_filter.mpr ⟨hv, h, le_rfl⟩⟩

lemma gap_strict_mono {X : Finset ℝ} {u v v' : ℝ} (huv : u < v) (h : v < v') (hv' : v' ∈ X) :
    gap X u v < gap X u v' := by
  have hsub : X.filter (fun t => u < t ∧ t ≤ v) ⊆ X.filter (fun t => u < t ∧ t ≤ v') := by
    intro t ht
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, ht.2.1, le_trans ht.2.2 h.le⟩
  have hne : X.filter (fun t => u < t ∧ t ≤ v) ≠ X.filter (fun t => u < t ∧ t ≤ v') := by
    intro hEq
    have : v' ∈ X.filter (fun t => u < t ∧ t ≤ v) := by
      rw [hEq]; exact Finset.mem_filter.mpr ⟨hv', lt_trans huv h, le_rfl⟩
    rw [Finset.mem_filter] at this
    exact absurd this.2.2 (not_le.mpr h)
  have hss := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  have := Finset.card_lt_card hss
  simpa [gap] using this

lemma gap_inj {X : Finset ℝ} {u v v' : ℝ} (hv : v ∈ X) (hv' : v' ∈ X) (huv : u < v)
    (huv' : u < v') (h : gap X u v = gap X u v') : v = v' := by
  rcases lt_trichotomy v v' with hlt | heq | hgt
  · exact absurd h (Nat.ne_of_lt (gap_strict_mono huv hlt hv'))
  · exact heq
  · exact absurd h (Ne.symm (Nat.ne_of_lt (gap_strict_mono huv' hgt hv)))

lemma fibre_le {X : Finset ℝ} (g : ℕ) (u : ℝ) :
    (X.filter (fun v => u < v ∧ gap X u v < g)).card ≤ g - 1 := by
  rcases Nat.eq_or_lt_of_le (Nat.zero_le g) with hg | hg
  · subst hg; simp
  set S := X.filter (fun v => u < v ∧ gap X u v < g) with hS
  have key : ∀ v ∈ S, gap X u v ∈ Finset.Icc 1 (g - 1) := by
    intro v hv
    rw [hS, Finset.mem_filter] at hv
    obtain ⟨hvX, huv, hlt⟩ := hv
    have h1 := gap_pos (X := X) hvX huv
    rw [Finset.mem_Icc]
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp h1), Nat.le_sub_one_of_lt hlt⟩
  have hinj : ∀ v ∈ S, ∀ v' ∈ S, gap X u v = gap X u v' → v = v' := by
    intro v hv v' hv' h_eq
    rw [hS, Finset.mem_filter] at hv hv'
    obtain ⟨hvX, huv, -⟩ := hv
    obtain ⟨hv'X, huv', -⟩ := hv'
    exact gap_inj hvX hv'X huv huv' h_eq
  have h := Finset.card_le_card_of_injOn (s := S) (t := Finset.Icc 1 (g - 1))
    (f := fun v => gap X u v) key hinj
  rwa [Nat.card_Icc] at h

lemma bad_le {X : Finset ℝ} {E : Finset (ℝ × ℝ)} {lo hi : ℝ × ℝ → ℝ}
    (hloX : ∀ e ∈ E, lo e ∈ X) (hhiX : ∀ e ∈ E, hi e ∈ X)
    (hlo_lt : ∀ e ∈ E, lo e < hi e)
    (hinj : ∀ e ∈ E, ∀ d ∈ E, lo e = lo d → hi e = hi d → e = d)
    (g : ℕ) :
    (E.filter (fun e => gap X (lo e) (hi e) < g)).card ≤ X.card * g := by
  set Bad := E.filter (fun e => gap X (lo e) (hi e) < g) with hBad
  have key : ∀ e ∈ Bad, (⟨lo e, gap X (lo e) (hi e)⟩ : Sigma fun _ : ℝ => ℕ) ∈
      X.sigma (fun u => Finset.Icc 1 (g - 1)) := by
    intro e he
    rw [hBad, Finset.mem_filter] at he
    obtain ⟨heE, hlt⟩ := he
    rw [Finset.mem_sigma, Finset.mem_Icc]
    have h1 := gap_pos (hhiX e heE) (hlo_lt e heE)
    exact ⟨hloX e heE, Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp h1),
      Nat.le_sub_one_of_lt hlt⟩
  have hinj' : ∀ e ∈ Bad, ∀ d ∈ Bad,
      (⟨lo e, gap X (lo e) (hi e)⟩ : Sigma fun _ : ℝ => ℕ) =
        (⟨lo d, gap X (lo d) (hi d)⟩ : Sigma fun _ : ℝ => ℕ) → e = d := by
    intro e he d hd hEq
    rw [hBad, Finset.mem_filter] at he hd
    have h1 : lo e = lo d := congrArg Sigma.fst hEq
    have h2 : gap X (lo e) (hi e) = gap X (lo d) (hi d) := congrArg Sigma.snd hEq
    rw [← h1] at h2
    refine hinj e he.1 d hd.1 h1 (gap_inj (hhiX e he.1) (hhiX d hd.1) (hlo_lt e he.1) ?_ h2)
    rw [h1]; exact hlo_lt d hd.1
  have h := Finset.card_le_card_of_injOn (s := Bad)
    (t := X.sigma (fun u => Finset.Icc 1 (g - 1)))
    (f := fun e => (⟨lo e, gap X (lo e) (hi e)⟩ : Sigma fun _ : ℝ => ℕ)) key hinj'
  rw [Finset.card_sigma] at h
  have h2 : (∑ u ∈ X, (Finset.Icc 1 (g - 1) : Finset ℕ).card) = X.card * (g - 1) := by
    rw [Finset.sum_congr rfl (fun u _ => Nat.card_Icc 1 (g - 1))]
    simp [Finset.sum_const]
  rw [h2] at h
  exact le_trans h (Nat.mul_le_mul_left X.card (Nat.sub_le g 1))

/-- Two windows sharing two points are equal (linearity). -/
lemma eq_of_two_common {E : Finset (ℝ × ℝ)} {y z : ℝ × ℝ → ℝ}
    (hlin : ∀ e ∈ E, ∀ d ∈ E, e ≠ d →
      (({e.1, y e, z e, e.2} : Finset ℝ) ∩ {d.1, y d, z d, d.2}).card ≤ 1)
    {e d : ℝ × ℝ} (he : e ∈ E) (hd : d ∈ E) {p q : ℝ} (hpq : p ≠ q)
    (hp : p ∈ ({e.1, y e, z e, e.2} : Finset ℝ))
    (hq : q ∈ ({e.1, y e, z e, e.2} : Finset ℝ))
    (hp' : p ∈ ({d.1, y d, z d, d.2} : Finset ℝ))
    (hq' : q ∈ ({d.1, y d, z d, d.2} : Finset ℝ)) : e = d := by
  by_contra hne
  have hsub2 : ({p, q} : Finset ℝ) ⊆
      ({e.1, y e, z e, e.2} : Finset ℝ) ∩ {d.1, y d, z d, d.2} := by
    intro t ht
    rw [Finset.mem_insert, Finset.mem_singleton] at ht
    rw [Finset.mem_inter]
    rcases ht with rfl | rfl
    · exact ⟨hp, hp'⟩
    · exact ⟨hq, hq'⟩
  have h2 := Finset.card_le_card hsub2
  rw [Finset.card_pair hpq] at h2
  have := hlin e he d hd hne
  omega


end DLH

open DLH

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro δ hδ
  refine ⟨δ ^ 4 / 20000, by positivity, Nat.ceil (48 / δ) + 1, ?_⟩
  intro n X E y z hn hXcard hsub hwin hlin hbig
  classical
  set m : ℕ := X.card with hm
  set g : ℕ := Nat.ceil (δ * (m : ℝ) / 24) with hg
  have hδne : δ ≠ 0 := ne_of_gt hδ
  -- n ≥ 1 and δ * n ≥ 48
  have hn1 : 1 ≤ n := by
    have := Nat.le_ceil (48 / δ)
    have : 0 < Nat.ceil (48 / δ) + 1 := Nat.succ_pos _
    omega
  have hn48 : (48 : ℝ) ≤ δ * (n : ℝ) := by
    have h1 : 48 / δ ≤ (Nat.ceil (48 / δ) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (48 / δ) : ℕ) : ℝ) ≤ (n : ℝ) := by
      have : Nat.ceil (48 / δ) ≤ n := by omega
      exact_mod_cast this
    have h3 : (48 : ℝ) / δ ≤ (n : ℝ) := le_trans h1 h2
    have h4 : δ * (48 / δ) ≤ δ * (n : ℝ) := by
      exact mul_le_mul_of_nonneg_left h3 hδ.le
    have h5 : δ * (48 / δ) = 48 := by field_simp
    linarith
  -- E is nonempty, so X is nonempty and m ≥ 1
  have hEcard : 0 < E.card := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have h1 : (0 : ℝ) < δ * (n : ℝ) ^ 2 := by positivity
    have h2 : (0 : ℝ) < (E.card : ℝ) := lt_of_lt_of_le h1 hbig
    exact_mod_cast h2
  obtain ⟨e0, he0⟩ := Finset.card_pos.mp hEcard
  have hm1 : 1 ≤ m := by
    have hx : e0.1 ∈ X := (Finset.mem_product.mp (hsub he0)).1
    have : 0 < X.card := Finset.card_pos.mpr ⟨e0.1, hx⟩
    omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  -- bounds on g
  have hgpos : (0 : ℝ) < δ * (m : ℝ) / 24 := by positivity
  have hg1 : 1 ≤ g := by
    have h2 : 0 < g := by rw [hg]; exact Nat.ceil_pos.mpr hgpos
    omega
  have hgge : δ * (m : ℝ) / 24 ≤ (g : ℝ) := by rw [hg]; exact Nat.le_ceil _
  have hgle : (g : ℝ) < δ * (m : ℝ) / 24 + 1 := by
    rw [hg]; exact Nat.ceil_lt_add_one hgpos.le
  have hmn : (m : ℝ) ≤ (n : ℝ) := by
    have : m ≤ n := by omega
    exact_mod_cast this
  -- injectivity of the three pairs of consecutive window points
  have hinj1 : ∀ e ∈ E, ∀ d ∈ E, e.1 = d.1 → y e = y d → e = d := by
    intro e he d hd h1 h2
    refine eq_of_two_common (p := e.1) (q := y e) hlin he hd ?_ ?_ ?_ ?_ ?_
    · exact ne_of_lt (hwin e he).2.2.1
    · simp
    · simp
    · rw [h1]; simp
    · rw [h2]; simp
  have hinj2 : ∀ e ∈ E, ∀ d ∈ E, y e = y d → z e = z d → e = d := by
    intro e he d hd h1 h2
    refine eq_of_two_common (p := y e) (q := z e) hlin he hd ?_ ?_ ?_ ?_ ?_
    · exact ne_of_lt (hwin e he).2.2.2.1
    · simp
    · simp
    · rw [h1]; simp
    · rw [h2]; simp
  have hinj3 : ∀ e ∈ E, ∀ d ∈ E, z e = z d → e.2 = d.2 → e = d := by
    intro e he d hd h1 h2
    refine eq_of_two_common (p := z e) (q := e.2) hlin he hd ?_ ?_ ?_ ?_ ?_
    · exact ne_of_lt (hwin e he).2.2.2.2
    · simp
    · simp
    · rw [h1]; simp
    · rw [h2]; simp
  have hyX : ∀ e ∈ E, y e ∈ X := fun e he => (hwin e he).1
  have hzX : ∀ e ∈ E, z e ∈ X := fun e he => (hwin e he).2.1
  have hxX : ∀ e ∈ E, e.1 ∈ X := fun e he => (Finset.mem_product.mp (hsub he)).1
  have hX2X : ∀ e ∈ E, e.2 ∈ X := fun e he => (Finset.mem_product.mp (hsub he)).2
  -- the three bad classes
  have hbad1 : (E.filter (fun e => gap X e.1 (y e) < g)).card ≤ m * g := by
    have := bad_le (X := X) (E := E) (lo := fun e => e.1) (hi := y) hxX hyX
      (fun e he => (hwin e he).2.2.1) hinj1 g
    rwa [← hm] at this
  have hbad2 : (E.filter (fun e => gap X (y e) (z e) < g)).card ≤ m * g := by
    have := bad_le (X := X) (E := E) (lo := y) (hi := z) hyX hzX
      (fun e he => (hwin e he).2.2.2.1) hinj2 g
    rwa [← hm] at this
  have hbad3 : (E.filter (fun e => gap X (z e) (e.2) < g)).card ≤ m * g := by
    have := bad_le (X := X) (E := E) (lo := z) (hi := fun e => e.2) hzX hX2X
      (fun e he => (hwin e he).2.2.2.2) hinj3 g
    rwa [← hm] at this
  -- the good class
  set good : ℝ × ℝ → Prop := fun e =>
    ¬ (gap X e.1 (y e) < g) ∧ ¬ (gap X (y e) (z e) < g) ∧ ¬ (gap X (z e) (e.2) < g) with hgood
  set E' : Finset (ℝ × ℝ) := E.filter good with hE'
  have hE'sub : E' ⊆ E := by rw [hE']; exact Finset.filter_subset _ _
  have hcov : E.card ≤ E'.card
      + (E.filter (fun e => gap X e.1 (y e) < g)).card
      + (E.filter (fun e => gap X (y e) (z e) < g)).card
      + (E.filter (fun e => gap X (z e) (e.2) < g)).card := by
    have hsubE : E ⊆ E' ∪ (E.filter (fun e => gap X e.1 (y e) < g))
        ∪ (E.filter (fun e => gap X (y e) (z e) < g))
        ∪ (E.filter (fun e => gap X (z e) (e.2) < g)) := by
      intro e he
      by_cases h : good e
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨he, h⟩)))
      · have h' : gap X e.1 (y e) < g ∨ gap X (y e) (z e) < g ∨ gap X (z e) (e.2) < g := by
          have hh : ¬ (¬ (gap X e.1 (y e) < g) ∧ ¬ (gap X (y e) (z e) < g)
              ∧ ¬ (gap X (z e) (e.2) < g)) := by simpa [hgood] using h
          tauto
        rcases h' with h1 | h2 | h3
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨he, h1⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h3⟩)
    have h2 := Finset.card_le_card hsubE
    have hu1 : (E' ∪ (E.filter (fun e => gap X e.1 (y e) < g))
        ∪ (E.filter (fun e => gap X (y e) (z e) < g))
        ∪ (E.filter (fun e => gap X (z e) (e.2) < g))).card
        ≤ (E' ∪ (E.filter (fun e => gap X e.1 (y e) < g))
          ∪ (E.filter (fun e => gap X (y e) (z e) < g))).card
          + (E.filter (fun e => gap X (z e) (e.2) < g)).card := Finset.card_union_le _ _
    have hu2 : (E' ∪ (E.filter (fun e => gap X e.1 (y e) < g))
        ∪ (E.filter (fun e => gap X (y e) (z e) < g))).card
        ≤ (E' ∪ (E.filter (fun e => gap X e.1 (y e) < g))).card
          + (E.filter (fun e => gap X (y e) (z e) < g)).card := Finset.card_union_le _ _
    have hu3 : (E' ∪ (E.filter (fun e => gap X e.1 (y e) < g))).card
        ≤ E'.card + (E.filter (fun e => gap X e.1 (y e) < g)).card := Finset.card_union_le _ _
    omega
  -- real-valued size bound for E'
  have hE'big : (3 : ℝ) / 4 * (δ * (n : ℝ) ^ 2) ≤ (E'.card : ℝ) := by
    have hcast : (E.card : ℝ) ≤ (E'.card : ℝ)
        + (E.filter (fun e => gap X e.1 (y e) < g)).card
        + (E.filter (fun e => gap X (y e) (z e) < g)).card
        + (E.filter (fun e => gap X (z e) (e.2) < g)).card := by exact_mod_cast hcov
    have hb1 : ((E.filter (fun e => gap X e.1 (y e) < g)).card : ℝ) ≤ (m : ℝ) * (g : ℝ) := by
      exact_mod_cast hbad1
    have hb2 : ((E.filter (fun e => gap X (y e) (z e) < g)).card : ℝ) ≤ (m : ℝ) * (g : ℝ) := by
      exact_mod_cast hbad2
    have hb3 : ((E.filter (fun e => gap X (z e) (e.2) < g)).card : ℝ) ≤ (m : ℝ) * (g : ℝ) := by
      exact_mod_cast hbad3
    have hmg : (m : ℝ) * (g : ℝ) ≤ δ * (m : ℝ) ^ 2 / 24 + (m : ℝ) := by
      have h1 : (g : ℝ) ≤ δ * (m : ℝ) / 24 + 1 := le_of_lt hgle
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := le_of_lt hmR
      nlinarith
    nlinarith [hbig, hcast, hb1, hb2, hb3, hmg, hmn, hn48, hδ, hmR]
  -- the triple family and the capture predicate
  set T : Finset ((ℝ × ℝ) × ℝ) := (X ×ˢ X) ×ˢ X with hT
  set cap : ((ℝ × ℝ) × ℝ) → (ℝ × ℝ) → Prop := fun t e =>
    e.1 < t.1.1 ∧ t.1.1 ≤ y e ∧ y e < t.1.2 ∧ t.1.2 ≤ z e ∧ z e < t.2 ∧ t.2 ≤ e.2 with hcap
  have hTcard : T.card = m * m * m := by
    rw [hT, Finset.card_product, Finset.card_product, ← hm]
  -- each good window is captured by exactly a product of its three gaps
  have hcount : ∀ e ∈ E', g ^ 3 ≤ (T.filter (fun t => cap t e)).card := by
    intro e he
    have hgood' : ¬ (gap X e.1 (y e) < g) ∧ ¬ (gap X (y e) (z e) < g)
        ∧ ¬ (gap X (z e) (e.2) < g) := by
      have hhe : e ∈ E.filter good := by rw [← hE']; exact he
      have hh := Finset.mem_filter.mp hhe
      simpa only [hgood] using hh.2
    obtain ⟨h1, h2, h3⟩ := hgood'
    have hSet : T.filter (fun t => cap t e)
        = ((X.filter (fun a => e.1 < a ∧ a ≤ y e))
            ×ˢ (X.filter (fun b => y e < b ∧ b ≤ z e)))
          ×ˢ (X.filter (fun c => z e < c ∧ c ≤ e.2)) := by
      rw [hT]
      ext t
      simp only [hcap, Finset.mem_filter, Finset.mem_product]
      tauto
    rw [hSet, Finset.card_product, Finset.card_product]
    have hA : g ≤ (X.filter (fun a => e.1 < a ∧ a ≤ y e)).card := by
      have := h1; simp only [gap] at this; omega
    have hB : g ≤ (X.filter (fun b => y e < b ∧ b ≤ z e)).card := by
      have := h2; simp only [gap] at this; omega
    have hC : g ≤ (X.filter (fun c => z e < c ∧ c ≤ e.2)).card := by
      have := h3; simp only [gap] at this; omega
    calc g ^ 3 = (g * g) * g := by ring
      _ ≤ ((X.filter (fun a => e.1 < a ∧ a ≤ y e)).card
            * (X.filter (fun b => y e < b ∧ b ≤ z e)).card)
            * (X.filter (fun c => z e < c ∧ c ≤ e.2)).card :=
          Nat.mul_le_mul (Nat.mul_le_mul hA hB) hC
  -- double counting
  have hswap : (∑ t ∈ T, (E'.filter (fun e => cap t e)).card)
      = ∑ e ∈ E', (T.filter (fun t => cap t e)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hstep : (E'.card) * g ^ 3 ≤ ∑ t ∈ T, (E.filter (fun e => cap t e)).card := by
    have h2 : (∑ e ∈ E', (g : ℕ) ^ 3) ≤ ∑ e ∈ E', (T.filter (fun t => cap t e)).card :=
      Finset.sum_le_sum hcount
    rw [Finset.sum_const, smul_eq_mul] at h2
    have h2' : (E'.card) * g ^ 3 ≤ ∑ t ∈ T, (E'.filter (fun e => cap t e)).card := by
      rw [hswap]; exact h2
    calc (E'.card) * g ^ 3 ≤ ∑ t ∈ T, (E'.filter (fun e => cap t e)).card := h2'
      _ ≤ ∑ t ∈ T, (E.filter (fun e => cap t e)).card := by
          apply Finset.sum_le_sum
          intro t _
          apply Finset.card_le_card
          intro e he
          rw [Finset.mem_filter] at he ⊢
          exact ⟨hE'sub he.1, he.2⟩
  -- cast to reals and find a triple
  have hstepR : (E'.card : ℝ) * (g : ℝ) ^ 3 ≤ ∑ t ∈ T, ((E.filter (fun e => cap t e)).card : ℝ) := by
    have := hstep
    exact_mod_cast this
  have hTcardR : (T.card : ℝ) = (m : ℝ) ^ 3 := by rw [hTcard]; push_cast; ring
  have hmain : (m : ℝ) ^ 3 * (δ ^ 4 / 20000 * (n : ℝ) ^ 2)
      ≤ ∑ t ∈ T, ((E.filter (fun e => cap t e)).card : ℝ) := by
    have h1 : (δ * (m : ℝ) / 24) ^ 3 ≤ (g : ℝ) ^ 3 := by
      apply pow_le_pow_left₀ (by positivity) hgge
    have h2 : (3 : ℝ) / 4 * (δ * (n : ℝ) ^ 2) * (δ * (m : ℝ) / 24) ^ 3
        ≤ (E'.card : ℝ) * (g : ℝ) ^ 3 :=
      mul_le_mul hE'big h1 (by positivity) (by positivity)
    have h3 : (m : ℝ) ^ 3 * (δ ^ 4 / 20000 * (n : ℝ) ^ 2)
        ≤ (3 : ℝ) / 4 * (δ * (n : ℝ) ^ 2) * (δ * (m : ℝ) / 24) ^ 3 := by
      have key : (3 : ℝ) / 4 * (δ * (n : ℝ) ^ 2) * (δ * (m : ℝ) / 24) ^ 3
          = (3 / 55296) * (δ ^ 4 * (n : ℝ) ^ 2 * (m : ℝ) ^ 3) := by ring
      rw [key]
      have key2 : (m : ℝ) ^ 3 * (δ ^ 4 / 20000 * (n : ℝ) ^ 2)
          = (1 / 20000) * (δ ^ 4 * (n : ℝ) ^ 2 * (m : ℝ) ^ 3) := by ring
      rw [key2]
      have hmono : (0 : ℝ) ≤ δ ^ 4 * (n : ℝ) ^ 2 * (m : ℝ) ^ 3 := by positivity
      nlinarith
    linarith
  have hTne : T.Nonempty := by
    rw [hT]
    exact Finset.Nonempty.product (Finset.Nonempty.product
      ⟨e0.1, (Finset.mem_product.mp (hsub he0)).1⟩
      ⟨e0.1, (Finset.mem_product.mp (hsub he0)).1⟩)
      ⟨e0.1, (Finset.mem_product.mp (hsub he0)).1⟩
  obtain ⟨t, htT, htk⟩ := Finset.exists_le_of_sum_le (s := T)
    (f := fun t => -((E.filter (fun e => cap t e)).card : ℝ))
    (g := fun _ => -(δ ^ 4 / 20000 * (n : ℝ) ^ 2)) hTne (by
      rw [Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul, hTcardR]
      nlinarith [hmain])
  have htk' : δ ^ 4 / 20000 * (n : ℝ) ^ 2 ≤ ((E.filter (fun e => cap t e)).card : ℝ) := by
    linarith
  obtain ⟨⟨a, b⟩, c⟩ := t
  refine ⟨a, b, c, ?_, ?_, ?_⟩
  · have hpos : (0 : ℝ) < δ ^ 4 / 20000 * (n : ℝ) ^ 2 := by
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      positivity
    have hpos2 : (0 : ℝ) < ((E.filter (fun e => cap ((a, b), c) e)).card : ℝ) := by linarith
    have hpos3 : 0 < (E.filter (fun e => cap ((a, b), c) e)).card := by exact_mod_cast hpos2
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos3
    rw [Finset.mem_filter, hcap] at he
    exact lt_of_le_of_lt he.2.2.1 he.2.2.2.1
  · have hpos : (0 : ℝ) < δ ^ 4 / 20000 * (n : ℝ) ^ 2 := by
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      positivity
    have hpos2 : (0 : ℝ) < ((E.filter (fun e => cap ((a, b), c) e)).card : ℝ) := by linarith
    have hpos3 : 0 < (E.filter (fun e => cap ((a, b), c) e)).card := by exact_mod_cast hpos2
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos3
    rw [Finset.mem_filter, hcap] at he
    exact lt_of_le_of_lt he.2.2.2.2.1 he.2.2.2.2.2.1
  · simpa only [hcap] using htk'
